#!/usr/bin/env python3
"""Serial, offline controls for admission guards; never edits the checkout under test."""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ACTION = HERE.parent / 'actions/self-hosted-job'
# Each replacement removes or corrupts one decision. A selected assertion must fail,
# rather than treating a syntax/import error or timeout as a detected mutation.
MUTATIONS = [
    ('night reserve branch', 'admit.py', "return policy['night_reserve_mb'] if night else policy['reserve_mb']", "return policy['reserve_mb']", 'PolicyTests.test_night_reserve_window_and_validation'),
    ('night window wrap', 'admit.py', '(hour >= start or hour < end)', '(hour >= start and hour < end)', 'PolicyTests.test_night_reserve_window_and_validation'),
    ('night window end exclusive', 'admit.py', 'start <= hour < end if', 'start <= hour <= end if', 'PolicyTests.test_night_reserve_window_and_validation'),
    ('night reserve in health check', 'admit.py', '>= reserve)', ">= policy['reserve_mb'])", 'PolicyTests.test_night_reserve_window_and_validation'),
    ('night inputs paired', 'admit.py', "if ('night_reserve_mb' in policy) != ('night_hours' in policy):", 'if False:', 'PolicyTests.test_night_reserve_window_and_validation'),
    ('night hours distinct', 'admit.py', 'or hours[0] == hours[1]', '', 'PolicyTests.test_night_reserve_window_and_validation'),
    ('waiting client admission guard', 'admit.py', 'if waiting:', 'if False:', 'test_admission_budget.WaitingClientTests.test_live_waiter_blocks_new_ci_only_and_removal_admits'),
    ('waiting client liveness', 'admit.py', 'since > now or not pid_alive(pid)', 'since > now', 'test_admission_budget.WaitingClientTests.test_dead_malformed_and_nonpositive_announcements_are_ignored_not_deleted'),
    ('waiting client future time', 'admit.py', 'since > now or not pid_alive(pid)', 'not pid_alive(pid)', 'test_admission_budget.WaitingClientTests.test_dead_malformed_and_nonpositive_announcements_are_ignored_not_deleted'),
    ('waiting client declared memory', 'admit.py', "amount = positive_integer(data.get('declared_mb'), 'declared_mb')", "amount = data.get('declared_mb')", 'test_admission_budget.WaitingClientTests.test_dead_malformed_and_nonpositive_announcements_are_ignored_not_deleted'),
    ('waiting client positive PID', 'admit.py', "pid = positive_integer(data.get('pid'), 'pid')", "pid = data.get('pid')", 'test_admission_budget.WaitingClientTests.test_invalid_pid_is_rejected_before_liveness_probe'),
    ('waiting client timestamp', 'admit.py', "since = positive_number(data.get('waiting_since'), 'waiting_since')", "since = data.get('waiting_since')", 'test_admission_budget.WaitingClientTests.test_dead_malformed_and_nonpositive_announcements_are_ignored_not_deleted'),
    ('waiting client malformed metadata', 'admit.py', "except (OSError, ValueError, TypeError, OverflowError):\n            continue", "except (OSError, ValueError, TypeError, OverflowError):\n            return 'local-client: malformed', []", 'test_admission_budget.WaitingClientTests.test_dead_malformed_and_nonpositive_announcements_are_ignored_not_deleted'),
    ('waiting client object metadata', 'admit.py', "if not isinstance(data, dict):\n                continue", "if not isinstance(data, dict):\n                return 'local-client: malformed', []", 'test_admission_budget.WaitingClientTests.test_dead_malformed_and_nonpositive_announcements_are_ignored_not_deleted'),
    ('waiting client filename', 'admit.py', "if not re.fullmatch(r'heavy-waiting\\.[0-9]+\\.json', path.name):", 'if False:', 'test_admission_budget.WaitingClientTests.test_multiple_waiters_and_unrelated_filenames'),
    ('waiting client expiry', 'admit.py', 'if waited >= maximum:', 'if False:', 'test_admission_budget.WaitingClientTests.test_default_expiry_and_configurable_boundary_are_logged'),
    ('waiting client expiry boundary', 'admit.py', 'if waited >= maximum:', 'if waited > maximum:', 'test_admission_budget.WaitingClientTests.test_default_expiry_and_configurable_boundary_are_logged'),
    ('client that cannot start', 'admit.py', 'or expected <= limit[0]', 'or True', 'test_admission_budget.WaitingClientTests.test_client_that_cannot_start_does_not_hold_ci_back'),
    ('client boundary', 'admit.py', 'or expected <= limit[0]', 'or expected < limit[0]', 'test_admission_budget.WaitingClientTests.test_client_that_cannot_start_does_not_hold_ci_back'),
    ('client later in the list', 'admit.py', '        elif reason is None:\n            limit', '        elif limit is None:\n            limit', 'test_admission_budget.WaitingClientTests.test_client_that_cannot_start_does_not_hold_ci_back'),
    ('client expected peak', 'admit.py', "expected = positive_number(data.get('expected_mb', amount), 'expected_mb')\n            since", 'expected = amount\n            since', 'test_admission_budget.WaitingClientTests.test_client_that_cannot_start_does_not_hold_ci_back'),
    ('client declaration fallback', 'admit.py', "data.get('expected_mb', amount), 'expected_mb')\n            since", "data.get('expected_mb', 1), 'expected_mb')\n            since", 'test_admission_budget.WaitingClientTests.test_client_without_expected_peak_is_judged_by_its_declaration'),
    ('client unknown memory', 'admit.py', 'limit[0] is None or', 'limit[0] is not None and', 'test_admission_budget.WaitingClientTests.test_unknown_attainable_memory_holds_ci_back'),
    ('attainable unaccounted holder', 'admit.py', 'total is None or unaccounted:', 'total is None:', 'test_admission_budget.WaitingClientTests.test_unknown_attainable_memory_holds_ci_back'),
    ('attainable running jobs', 'admit.py', 'free * total / 100 + freed', 'free * total / 100', 'test_admission_budget.WaitingClientTests.test_memory_of_running_jobs_counts_as_attainable'),
    ('attainable unmeasured job', 'admit.py', 'sum(peak if actual is None else actual for', 'sum(0 if actual is None else actual for', 'test_admission_budget.WaitingClientTests.test_memory_of_running_jobs_counts_as_attainable'),
    ('attainable physical bound', 'admit.py', 'min(total, free * total / 100 + freed)', '(free * total / 100 + freed)', 'test_admission_budget.WaitingClientTests.test_memory_of_running_jobs_counts_as_attainable'),
    ('attainable reserve', 'admit.py', '+ freed) - reserve_mb(policy)', '+ freed)', 'test_admission_budget.WaitingClientTests.test_client_that_cannot_start_does_not_hold_ci_back'),
    ('attainable night reserve', 'admit.py', '+ freed) - reserve_mb(policy)', "+ freed) - policy['reserve_mb']", 'test_admission_budget.WaitingClientTests.test_attainable_memory_uses_the_reserve_of_the_hour'),
    ('client memory probed once', 'admit.py', 'limit = limit or (attainable(),)', 'limit = (attainable(),)', 'test_admission_budget.WaitingClientTests.test_memory_is_probed_once_and_only_for_a_live_client'),
    ('claim end published', 'admit.py', ', priority_until=now + aged_priority_max_s(policy))', ')', 'test_admission_ageing.AgedPriorityTests.test_claim_carries_the_end_of_its_own_window'),
    ('claim end honored', 'admit.py', "record.get('priority_until') or ", '', 'test_admission_ageing.AgedPriorityTests.test_claim_carries_the_end_of_its_own_window'),
    ('claim end after its start', 'admit.py', "'priority_until') <= priority", "'priority_until') <= 0", 'test_admission_ageing.AgedPriorityTests.test_record_without_or_with_an_invalid_end'),
    ('claim end valid', 'admit.py', "positive_number(until, 'priority_until') <= priority", 'False', 'test_admission_ageing.AgedPriorityTests.test_record_without_or_with_an_invalid_end'),
    ('waiting client default cap', 'admit.py', 'DEFAULT_HEAVY_WAIT_MAX_S = 14400', 'DEFAULT_HEAVY_WAIT_MAX_S = 14401', 'test_admission_budget.WaitingClientTests.test_default_expiry_and_configurable_boundary_are_logged'),
    ('waiting client configured cap', 'admit.py', "waiting_local_clients(base.parent,\n            policy.get('heavy_wait_max_s', DEFAULT_HEAVY_WAIT_MAX_S), ", 'waiting_local_clients(base.parent, DEFAULT_HEAVY_WAIT_MAX_S, ', 'test_admission_budget.WaitingClientTests.test_default_expiry_and_configurable_boundary_are_logged'),
    ('waiting client expiry logging', 'admit.py', 'for message in passed_over:', 'for message in []:', 'test_admission_budget.WaitingClientTests.test_default_expiry_and_configurable_boundary_are_logged'),
    ('waiting client notice deduplication', 'admit.py', 'if message not in ignored:', 'if True:', 'test_admission_budget.WaitingClientTests.test_expiration_notice_is_not_repeated_while_waiting_for_memory'),
    ('waiting client policy validation', 'admit.py', "positive_number(policy.get('heavy_wait_max_s', DEFAULT_HEAVY_WAIT_MAX_S), 'heavy_wait_max_s')", 'pass', 'test_admission_budget.WaitingClientTests.test_maximum_is_positive_finite_and_waiting_uses_slot_poll'),
    ('waiting client polling', 'admit.py', "'unaccounted', 'local-client', ", "'unaccounted', ", 'test_admission_budget.WaitingClientTests.test_maximum_is_positive_finite_and_waiting_uses_slot_poll'),
    ('waiting client JS default', 'index.cjs', "heavy_wait_max_s: '14400'", "heavy_wait_max_s: '1'", 'js'),
    ('waiting client JS policy forwarding', 'index.cjs', 'policy[name] = value;', "if (name !== 'heavy_wait_max_s') policy[name] = value;", 'js'),
    ('waiting client input metadata', 'action.yml', "default: '14400'", "default: '1'", 'test_self_hosted_job.CapacityInputTests.test_waiting_input_metadata_has_four_hour_default'),
    ('reserve equality', 'admit.py', ">= reserve)", "> reserve)", 'HeadroomTests.test_exact_reserve_boundary_and_one_mib_below'),
    ('reserve deficit', 'admit.py', "available - expected_mb - outstanding_mb >= reserve", 'True', 'HeadroomTests.test_exact_reserve_boundary_and_one_mib_below'),
    ('critical pressure', 'admit.py', 'level in (1, 2)', 'level in (1, 2, 4)', 'HeadroomTests.test_normal_and_warn_admit_critical_and_unknown_refuse'),
    ('unknown pressure', 'admit.py', 'level in (1, 2)', 'True', 'HeadroomTests.test_normal_and_warn_admit_critical_and_unknown_refuse'),
    ('warn pressure', 'admit.py', 'level in (1, 2)', 'level == 1', 'HeadroomTests.test_normal_and_warn_admit_critical_and_unknown_refuse'),
    ('available units', 'admit.py', 'free * total / 100', 'free * total', 'HeadroomTests.test_each_missing_probe_refuses_and_percentage_is_scaled'),
    ('physical units', 'admit.py', 'int(text) / 1048576', 'int(text) / 1024', 'ProbeTests.test_commands_timeouts_units_and_parsing'),
    ('probe timeout', 'admit.py', 'text=True, timeout=timeout', 'text=True, timeout=999', 'ProbeTests.test_commands_timeouts_units_and_parsing'),
    ('failed probe', 'admit.py', 'if r.returncode == 0 else None', 'if True else None', 'ProbeTests.test_commands_timeouts_units_and_parsing'),
    ('free range', 'admit.py', '0 <= int(match[1]) <= 100', 'True', 'ProbeTests.test_commands_timeouts_units_and_parsing'),
    ('pressure parse', 'admit.py', "text in ('1', '2', '4')", "text in ('0', '1', '2', '3', '4')", 'ProbeTests.test_commands_timeouts_units_and_parsing'),
    ('positive policy', 'admit.py', 'or value <= 0:', 'or value < 0:', 'PolicyTests.test_positive_finite_numbers_and_integer_samples'),
    ('finite policy', 'admit.py', 'or not math.isfinite(value)', '', 'PolicyTests.test_positive_finite_numbers_and_integer_samples'),
    ('boolean policy', 'admit.py', 'type(value) not in (int, float)', 'not isinstance(value, (int, float))', 'PolicyTests.test_positive_finite_numbers_and_integer_samples'),
    ('sample integer', 'admit.py', 'positive_integer(value, name)', 'positive_number(value, name)', 'PolicyTests.test_positive_finite_numbers_and_integer_samples'),
    ('required policy', 'admit.py', 'for name in POLICY_KEYS:', 'for name in ():', 'PolicyTests.test_requires_every_policy_field'),
    ('caller priority', 'admit.py', 'if caller is not None:', 'if False:', 'PeakTests.test_caller_overrides_history_and_rejects_invalid_peak'),
    ('project group', 'admit.py', "if r.get('project') == project and r.get('kind') == kind", "if r.get('kind') == kind", 'PeakTests.test_project_kind_then_kind_across_projects'),
    ('kind fallback', 'admit.py', "elif project:", 'if project:', 'PeakTests.test_sparse_group_never_mixes_kinds_and_missing_history_uses_default'),
    ('sample minimum', 'admit.py', "len(values) >= policy['peak_min_samples']", 'len(values) >= 1', 'PeakTests.test_sparse_group_never_mixes_kinds_and_missing_history_uses_default'),
    ('quantile rounding', 'admit.py', 'round(0.95 * (len(values) - 1))', 'int(0.95 * (len(values) - 1))', 'PeakTests.test_dedup_rotations_and_round_to_even_quantile'),
    ('completed only', 'admit.py', "row.get('event') == 'end' and isinstance(", 'isinstance(', 'PeakTests.test_completed_positive_finite_recent_sampled_peaks_only'),
    ('history time', 'admit.py', 'since <= t <= now', 'True', 'PeakTests.test_completed_positive_finite_recent_sampled_peaks_only'),
    ('history samples', 'admit.py', 'samples > 0', 'True', 'PeakTests.test_completed_positive_finite_recent_sampled_peaks_only'),
    ('history positive', 'admit.py', 'math.isfinite(peak) and peak > 0', 'True', 'PeakTests.test_completed_positive_finite_recent_sampled_peaks_only'),
    ('history dedup', 'admit.py', "ended[row['key']] = row", "ended[str(len(ended))] = row", 'PeakTests.test_dedup_rotations_and_round_to_even_quantile'),
    ('history rotation order', 'admit.py', 'rotations + [path]', '[path] + rotations', 'PeakTests.test_current_file_wins_over_rotated_duplicate'),
    ('growth predicate', 'admit.py', 'available - expected_mb - outstanding_mb', 'available - expected_mb', 'HeadroomTests.test_two_low_rss_holders_refuse_third_despite_incoming_headroom'),
    ('growth admission consistency', 'admit.py', 'holders.append((amount, expected, actual))', 'holders.append((amount, max(amount, expected), actual))', 'HeadroomTests.test_growth_charges_the_same_peak_used_at_admission'),
    ('flock holder PID', 'admit.py', "data = {'pid': os.getpid(),", "data = {'pid': owner_pid,", 'test_admission_budget.ProcessTests.test_orphaned_keeper_records_worker_and_credits_worker_tree'),
    ('orphaned keeper owner', 'admit.py', "'owner_pid': owner_pid", "'owner_pid': os.getpid()", 'test_admission_budget.ProcessTests.test_orphaned_keeper_records_worker_and_credits_worker_tree'),
    ('RSS owner lookup', 'admit.py', 'process_tree_mb(owner, timeout)', "process_tree_mb(data['pid'], timeout)", 'HeadroomTests.test_sidecar_keeps_holder_pid_and_uses_owner_for_rss'),
    ('missing owner credit', 'admit.py', "owner = data.get('owner_pid')", "owner = data.get('owner_pid', data['pid'])", 'HeadroomTests.test_missing_dead_or_invalid_owner_charges_full_expected_peak'),
    ('dead owner credit', 'admit.py', 'and pid_alive(owner)', '', 'HeadroomTests.test_missing_dead_or_invalid_owner_charges_full_expected_peak'),
    ('reserve never acquired', 'admit.py', 'if not reserve:\n            probe = try_lock(path)', 'if True:\n            probe = try_lock(path)', 'HeadroomTests.test_scanning_reserve_never_acquires_it'),
    ('release gap polling', 'admit.py', "'mutex', 'unaccounted', 'local-client'", "'mutex', 'local-client'", 'HeadroomTests.test_release_gap_uses_slot_poll_instead_of_memory_backoff'),
    ('unknown RSS', 'admit.py', 'peak if actual is None', '0 if actual is None', 'HeadroomTests.test_growth_uses_expected_peak_unknown_tree_and_nonnegative_difference'),
    ('growth clamp', 'admit.py', 'max(0, peak - actual)', 'peak - actual', 'HeadroomTests.test_growth_uses_expected_peak_unknown_tree_and_nonnegative_difference'),
    ('expected sidecar', 'admit.py', "'expected_mb': expected_mb", "'expected_mb': amount", 'HeadroomTests.test_publishes_selected_peak_and_uses_runner_project'),
    ('RSS sibling tree', 'admit.py', 'root = ancestor', 'root = pid', 'ProbeTests.test_process_tree_includes_worker_siblings_but_excludes_unrelated'),
    ('RSS descendants', 'admit.py', 'descendants.update(added)', 'break', 'ProbeTests.test_process_tree_includes_worker_siblings_but_excludes_unrelated'),
    ('RSS units', 'admit.py', 'for p in descendants) / 1024', 'for p in descendants) / 1', 'ProbeTests.test_process_tree_includes_worker_siblings_but_excludes_unrelated'),
    ('backoff cap', 'admit.py', 'min(self.index + 1, len(delays) - 1)', '0', 'PolicyTests.test_backoff_caps_and_slot_or_mutex_wait_resets'),
    ('backoff reset', 'admit.py', 'self.index = 0\n            return', 'self.index = self.index\n            return', 'PolicyTests.test_backoff_caps_and_slot_or_mutex_wait_resets'),
    ('slot polling', 'admit.py', "return self.policy['slot_poll_s']", 'return 999', 'PolicyTests.test_backoff_caps_and_slot_or_mutex_wait_resets'),
    ('reason changes', 'admit.py', 'if reason != previous:', 'if previous is None:', 'HeadroomTests.test_repeated_reason_is_logged_again_after_it_changes'),
    ('history prefilter', 'admit.py', "if '\"end\"' not in line:", 'if False:', 'PeakTests.test_only_completed_records_are_parsed'),
    ('history prefilter inverted', 'admit.py', "if '\"end\"' not in line:", "if '\"end\"' in line:", 'PeakTests.test_only_completed_records_are_parsed'),
    ('peak never reused', 'admit.py', 'now - self.computed >= PEAK_REFRESH_SECONDS', 'True', 'PeakTests.test_waiting_estimate_is_reused_then_refreshed'),
    ('peak never refreshed', 'admit.py', 'now - self.computed >= PEAK_REFRESH_SECONDS', 'False', 'PeakTests.test_waiting_estimate_is_reused_then_refreshed'),
    ('peak refresh boundary', 'admit.py', '>= PEAK_REFRESH_SECONDS', '> PEAK_REFRESH_SECONDS', 'PeakTests.test_waiting_estimate_is_reused_then_refreshed'),
    ('peak ignores inputs', 'admit.py', 'or key != self.key', '', 'PeakTests.test_waiting_estimate_follows_changed_inputs'),
    ('peak ignores history path', 'admit.py', "key = (project, kind, caller, small, os.environ.get('ADMISSION_RSS_HISTORY'))", 'key = (project, kind, caller)', 'PeakTests.test_waiting_estimate_follows_changed_inputs'),
    ('peak not shared across attempts', 'admit.py', 'report_ignored=report_ignored, estimate=estimate,', 'report_ignored=report_ignored, estimate=RefreshedPeak(),', 'PeakTests.test_hold_shares_one_estimate_across_attempts'),
    ('given estimate ignored', 'admit.py', '(estimate or expected_peak)(', 'expected_peak(', 'PeakTests.test_try_admit_uses_the_given_estimate'),
    ('aged early yield', 'admit.py', 'if yielding:', 'if False:', 'test_admission_ageing.AgedPriorityTests.test_yielding_reads_no_history_and_takes_no_lock'),
    ('aged yield under mutex', 'admit.py', 'if yielding:\n            return refuse(yielding)', 'if False:\n            return refuse(yielding)', 'test_admission_ageing.AgedPriorityTests.test_claim_made_during_an_attempt_is_honored'),
    ('aged never claims', 'admit.py', '        place.claim(base.parent, policy)\n', '', 'test_admission_ageing.AgedPriorityTests.test_aged_large_job_is_admitted_before_later_small_ones'),
    ('aged bound', 'admit.py', 'now - since >= aged_wait_s(policy)', 'True', 'test_admission_ageing.AgedPriorityTests.test_job_not_yet_aged_blocks_nobody'),
    ('aged bound boundary', 'admit.py', 'now - since >= aged_wait_s(policy)', 'now - since > aged_wait_s(policy)', 'test_admission_ageing.AgedPriorityTests.test_job_not_yet_aged_blocks_nobody'),
    ('aged bound default', 'admit.py', 'DEFAULT_AGED_WAIT_S = 1800', 'DEFAULT_AGED_WAIT_S = 1801', 'test_self_hosted_job.CapacityInputTests.test_ageing_input_metadata_matches_the_keeper_defaults'),
    ('aged bound configured', 'admit.py', "policy.get('aged_wait_s', DEFAULT_AGED_WAIT_S)", 'DEFAULT_AGED_WAIT_S', 'test_admission_ageing.AgedPriorityTests.test_policy_values_move_the_bounds'),
    ('aged bound validation', 'admit.py', "positive_number(aged_wait_s(policy), 'aged_wait_s')", 'pass', 'test_admission_ageing.AgedPriorityTests.test_policy_values_move_the_bounds'),
    ('aged window unbounded', 'admit.py', 'is not None and now < since:', 'is not None:', 'test_admission_ageing.AgedPriorityTests.test_window_expires_and_others_run_before_the_next_claim'),
    ('aged window boundary', 'admit.py', 'now < since:', 'now <= since:', 'test_admission_ageing.AgedPriorityTests.test_window_expires_and_others_run_before_the_next_claim'),
    ('aged window default', 'admit.py', 'DEFAULT_AGED_PRIORITY_MAX_S = 3600', 'DEFAULT_AGED_PRIORITY_MAX_S = 3601', 'test_self_hosted_job.CapacityInputTests.test_ageing_input_metadata_matches_the_keeper_defaults'),
    ('aged window configured', 'admit.py', "policy.get('aged_priority_max_s', DEFAULT_AGED_PRIORITY_MAX_S)", 'DEFAULT_AGED_PRIORITY_MAX_S', 'test_admission_ageing.AgedPriorityTests.test_policy_values_move_the_bounds'),
    ('aged window validation', 'admit.py', "positive_number(aged_priority_max_s(policy), 'aged_priority_max_s')", 'pass', 'test_admission_ageing.AgedPriorityTests.test_policy_values_move_the_bounds'),
    ('aged pause between windows', 'admit.py', "state in ('priority', 'cooling')", "state in ('priority',)", 'test_admission_ageing.AgedPriorityTests.test_window_expires_and_others_run_before_the_next_claim'),
    ('aged afresh after window', 'admit.py', "return record.get('priority_until') or record['priority_since'] + aged_priority_max_s(policy)", "return record['waiting_since']", 'test_admission_ageing.AgedPriorityTests.test_window_expires_and_others_run_before_the_next_claim'),
    ('aged oldest first', 'admit.py', 'and order(record) < order(self.record))', 'and False)', 'test_admission_ageing.AgedPriorityTests.test_oldest_first_and_ties_go_to_the_lowest_pid'),
    ('aged tie by PID', 'admit.py', "(ages_from(record, policy), record['pid'])", "(ages_from(record, policy), -record['pid'])", 'test_admission_ageing.AgedPriorityTests.test_oldest_first_and_ties_go_to_the_lowest_pid'),
    ('aged first refusal kept', 'admit.py', "self.record or {'waiting_since': self.since,", "{'waiting_since': now,", 'test_admission_ageing.AgedPriorityTests.test_aged_large_job_is_admitted_before_later_small_ones'),
    ('aged dead waiter', 'admit.py', 'if not pid_alive(pid):\n                if sweep', 'if False:\n                if sweep', 'test_admission_ageing.AgedPriorityTests.test_dead_waiter_blocks_nobody_and_its_record_is_removed'),
    ('aged dead record sweep', 'admit.py', 'if sweep:', 'if False:', 'test_admission_ageing.AgedPriorityTests.test_dead_waiter_blocks_nobody_and_its_record_is_removed'),
    ('aged reused PID yields', 'admit.py', 'if self.same_process(record, policy):', 'if True:', 'test_admission_ageing.AgedPriorityTests.test_reused_pid_blocks_nobody'),
    ('aged reused PID claims', 'admit.py', '\n                    and self.same_process(record, policy)):', '):', 'test_admission_ageing.AgedPriorityTests.test_reused_pid_blocks_nobody'),
    ('owner death', 'admit.py', 'if not pid_alive(self.pid):', 'if False:', 'test_admission_ageing.OwnerTests.test_a_dead_job_is_noticed_at_once'),
    ('owner refresh', 'admit.py', 'now - self.checked >= IDENTITY_REFRESH_SECONDS', 'True', 'test_admission_ageing.OwnerTests.test_ps_runs_once_per_refresh_and_a_reused_pid_is_then_noticed'),
    ('owner reuse', 'admit.py', 'now - self.checked >= IDENTITY_REFRESH_SECONDS', 'False', 'test_admission_ageing.OwnerTests.test_ps_runs_once_per_refresh_and_a_reused_pid_is_then_noticed'),
    ('owner refresh boundary', 'admit.py', 'now - self.checked >= IDENTITY_REFRESH_SECONDS', 'now - self.checked > IDENTITY_REFRESH_SECONDS', 'test_admission_ageing.OwnerTests.test_ps_runs_once_per_refresh_and_a_reused_pid_is_then_noticed'),
    ('owner fresh', 'admit.py', 'if fresh or self.checked is None', 'if self.checked is None', 'test_admission_ageing.OwnerTests.test_a_job_replaced_before_the_first_check_or_before_admission_is_noticed'),
    ('owner fresh before admission', 'admit.py', 'owner.running(fresh=True)', 'owner.running()', 'test_admission_budget.BudgetTests.test_owner_lost_between_publication_and_ready_releases_reservation'),
    ('aged identity zone', 'admit.py', "'TZ=UTC0', ", '', 'test_admission_ageing.AgedProcessTests.test_real_keeper_publishes_and_removes_its_record_on_signals'),
    ('aged unfit holder', 'admit.py', "if record['fits'] and phase(record", 'if phase(record', 'test_admission_ageing.AgedPriorityTests.test_job_that_can_never_fit_gets_no_priority'),
    ('aged unfit claim', 'admit.py', "not self.record['fits'] or phase(self.record, policy, now) != 'aged'", "phase(self.record, policy, now) != 'aged'", 'test_admission_ageing.AgedPriorityTests.test_job_that_can_never_fit_gets_no_priority'),
    ('aged fit boundary', 'admit.py', 'self.total_mb - expected_mb >= reserve_mb', 'self.total_mb - expected_mb > reserve_mb', 'test_admission_ageing.AgedPriorityTests.test_job_that_can_never_fit_gets_no_priority'),
    ('aged fit without reserve', 'admit.py', '>= reserve_mb(policy, now)\n', '>= 0\n', 'test_admission_ageing.AgedPriorityTests.test_job_that_can_never_fit_gets_no_priority'),
    ('aged fit unknown memory', 'admit.py', 'fits = self.total_mb is not None and self.total_mb', 'fits = self.total_mb is None or self.total_mb', 'test_admission_ageing.AgedPriorityTests.test_job_that_can_never_fit_gets_no_priority'),
    ('aged unfit polling', 'admit.py', "if not self.record or not self.record['fits']:\n            return delay", 'if not self.record:\n            return delay', 'test_admission_ageing.AgedPriorityTests.test_job_that_can_never_fit_gets_no_priority'),
    ('aged own record', 'admit.py', 'or int(match[1]) == own_pid', '', 'test_admission_ageing.AgedPriorityTests.test_no_job_yields_to_itself'),
    ('aged PID matches name', 'admit.py', "positive_integer(data.get('pid'), 'pid') != pid", 'False', 'test_admission_ageing.AgedPriorityTests.test_malformed_and_future_records_are_ignored'),
    ('aged expected peak valid', 'admit.py', "            positive_number(data.get('expected_mb'), 'expected_mb')\n            waiting", '            waiting', 'test_admission_ageing.AgedPriorityTests.test_malformed_and_future_records_are_ignored'),
    ('aged wait time valid', 'admit.py', "positive_number(data.get('waiting_since'), 'waiting_since')\n            priority", "data.get('waiting_since') or 1\n            priority", 'test_admission_ageing.AgedPriorityTests.test_malformed_and_future_records_are_ignored'),
    ('aged claim time order', 'admit.py', 'not waiting <= priority <= now', 'not priority <= now', 'test_admission_ageing.AgedPriorityTests.test_malformed_and_future_records_are_ignored'),
    ('aged future claim', 'admit.py', 'not waiting <= priority <= now', 'not waiting <= priority', 'test_admission_ageing.AgedPriorityTests.test_malformed_and_future_records_are_ignored'),
    ('aged fits type', 'admit.py', "type(data.get('fits')) is not bool or", '', 'test_admission_ageing.AgedPriorityTests.test_malformed_and_future_records_are_ignored'),
    ('aged start type', 'admit.py', "or not isinstance(data.get('process_started'), str)", '', 'test_admission_ageing.AgedPriorityTests.test_unidentified_process_gets_no_priority'),
    ('aged two holders', 'admit.py', 'and order(self.record) < order(record)', 'and False', 'test_admission_ageing.AgedPriorityTests.test_of_two_holders_the_first_goes_on'),
    ('aged two holders order', 'admit.py', 'and order(self.record) < order(record)', '', 'test_admission_ageing.AgedPriorityTests.test_of_two_holders_the_first_goes_on'),
    ('aged removal on admission', 'admit.py', '        place.clear()\n', '', 'test_admission_ageing.AgedPriorityTests.test_aged_large_job_is_admitted_before_later_small_ones'),
    ('aged removal on exit', 'admit.py', '    finally:\n        waiter.clear()', '    finally:\n        pass', 'test_admission_ageing.AgedProcessTests.test_real_keeper_publishes_and_removes_its_record_on_signals'),
    ('aged keeper records', 'admit.py', 'estimate=estimate, waiter=waiter,', 'estimate=estimate,', 'test_admission_ageing.AgedProcessTests.test_real_keeper_publishes_and_removes_its_record_on_signals'),
    ('aged budget refusal recorded', 'admit.py', "return refuse('budget')", "return None, 'budget'", 'test_admission_ageing.AgedPriorityTests.test_every_refusal_starts_the_clock_and_none_restarts_it'),
    ('aged memory refusal recorded', 'admit.py', "return refuse('memory: ' + detail)", "return None, 'memory: ' + detail", 'test_admission_ageing.AgedPriorityTests.test_aged_large_job_is_admitted_before_later_small_ones'),
    ('aged slot refusal recorded', 'admit.py', "return refuse('slots')", "return None, 'slots'", 'test_admission_ageing.AgedPriorityTests.test_job_refused_only_for_slots_ages_and_goes_first'),
    ('aged local client refusal recorded', 'admit.py', 'return refuse(waiting)', 'return None, waiting', 'test_admission_ageing.AgedPriorityTests.test_job_behind_an_unbroken_stream_of_local_clients_claims'),
    ('aged unaccounted refusal recorded', 'admit.py', "return refuse('unaccounted: ' + ', '.join(Path(path).name for path in unaccounted))", "return None, 'unaccounted: ' + ', '.join(Path(path).name for path in unaccounted)", 'test_admission_ageing.AgedPriorityTests.test_every_refusal_starts_the_clock_and_none_restarts_it'),
    ('aged yield under mutex recorded', 'admit.py', 'return refuse(yielding)', 'return None, yielding', 'test_admission_ageing.AgedPriorityTests.test_every_refusal_starts_the_clock_and_none_restarts_it'),
    ('aged early yield starts the clock', 'admit.py', '        place.wait()  # Not published', '        pass  # Not published', 'test_admission_ageing.AgedPriorityTests.test_every_refusal_starts_the_clock_and_none_restarts_it'),
    ('aged mutex refusal starts the clock', 'admit.py', '    if mutex is None:\n        place.wait()\n', '    if mutex is None:\n', 'test_admission_ageing.AgedPriorityTests.test_every_refusal_starts_the_clock_and_none_restarts_it'),
    ('aged clock restarted', 'admit.py', 'self.since = self.since or time.time()', 'self.since = time.time()', 'test_admission_ageing.AgedPriorityTests.test_every_refusal_starts_the_clock_and_none_restarts_it'),
    ('aged clock kept after clear', 'admit.py', 'self.path = self.record = self.saved = self.since = None\n\n', 'self.path = self.record = self.saved = None\n\n', 'test_admission_ageing.AgedPriorityTests.test_every_refusal_starts_the_clock_and_none_restarts_it'),
    ('aged claim behind local clients', 'admit.py', "        place.claim(base.parent, policy)\n        waiting, passed_over = waiting_local_clients(base.parent,\n            policy.get('heavy_wait_max_s', DEFAULT_HEAVY_WAIT_MAX_S), lambda: attainable_mb(base.parent, policy))\n        for message in passed_over:\n            report_ignored(message, flush=True)\n        if waiting:\n            return refuse(waiting)\n", "        waiting, passed_over = waiting_local_clients(base.parent,\n            policy.get('heavy_wait_max_s', DEFAULT_HEAVY_WAIT_MAX_S), lambda: attainable_mb(base.parent, policy))\n        for message in passed_over:\n            report_ignored(message, flush=True)\n        if waiting:\n            return refuse(waiting)\n        place.claim(base.parent, policy)\n", 'test_admission_ageing.AgedPriorityTests.test_job_behind_an_unbroken_stream_of_local_clients_claims'),
    ('aged polling', 'admit.py', "phase(self.record, policy, now) == 'priority':\n            return policy", "False:\n            return policy", 'test_admission_ageing.AgedPriorityTests.test_aged_job_polls_at_the_slot_rate_and_wakes_to_claim'),
    ('aged wake to claim', 'admit.py', "return min(delay, max(policy['slot_poll_s'], until_aged))", 'return delay', 'test_admission_ageing.AgedPriorityTests.test_aged_job_polls_at_the_slot_rate_and_wakes_to_claim'),
    ('aged minimum poll', 'admit.py', "max(policy['slot_poll_s'], until_aged)", 'until_aged', 'test_admission_ageing.AgedPriorityTests.test_aged_job_polls_at_the_slot_rate_and_wakes_to_claim'),
    ('aged keeper polling', 'admit.py', 'waiter.next_delay(backoff.delay(reason), policy)', 'backoff.delay(reason)', 'test_admission_ageing.AgedPriorityTests.test_hold_uses_the_adjusted_delay_and_clears_on_error'),
    ('aged yield polling', 'admit.py', "'local-client', 'aged-waiter')", "'local-client')", 'test_admission_ageing.AgedPriorityTests.test_aged_job_polls_at_the_slot_rate_and_wakes_to_claim'),
    ('aged write failure', 'admit.py', '        except OSError:\n            pass  # Advisory', '        except ZeroDivisionError:\n            pass  # Advisory', 'test_admission_ageing.AgedPriorityTests.test_unwritable_record_does_not_fail_the_job'),
    ('JS aged wait default', 'index.cjs', "aged_wait_s: '1800'", "aged_wait_s: '1'", 'js'),
    ('JS aged window default', 'index.cjs', "aged_priority_max_s: '3600'", "aged_priority_max_s: '1'", 'js'),
    ('JS required policy', 'index.cjs', 'value = JSON.parse(input)', 'value = JSON.parse(input ?? "1")', 'js'),
    ('JS sample integer', 'index.cjs', "name === 'peak_min_samples' && !Number.isSafeInteger(value)", 'false', 'js'),
    ('JS positive numbers', 'index.cjs', 'Number.isFinite(v) && v > 0', 'Number.isFinite(v) && v >= 0', 'js'),
    ('JS caller positive', 'index.cjs', 'value <= 0', 'value < 0', 'js'),
    ('JS caller forwarding', 'index.cjs', "callerPeak(env),", "'',", 'js'),
    ('small job limit on the declaration', 'admit.py', 'if not small or caller > SMALL_JOB_MB:', 'if not small:', 'SmallJobTests.test_declaration_is_required_and_limited'),
    ('small job measured overrun', 'admit.py', 'if measured is None:', 'if True:', 'SmallJobTests.test_measured_overrun_disqualifies_the_job_and_its_declaration'),
    ('small job overrun limit', 'admit.py', "row['peak_mb'] > SMALL_JOB_MB", "row['peak_mb'] >= SMALL_JOB_MB", 'SmallJobTests.test_other_peaks_do_not_disqualify_it'),
    ('small job history window', 'admit.py', "row['t'] >= now - SMALL_JOB_HISTORY_DAYS * 86400", 'True', 'SmallJobTests.test_other_peaks_do_not_disqualify_it'),
    ('small job job name', 'admit.py', "job_name(row['key']) == name", 'True', 'SmallJobTests.test_other_peaks_do_not_disqualify_it'),
    ('small job whole job name', 'admit.py', 'ci:[^#]*#[^/]*/(.+)', 'ci:.*/(.+)', 'SmallJobTests.test_measured_overrun_disqualifies_the_job_and_its_declaration'),
    ('small job history project and kind', 'admit.py', "row.get('project') == project and row.get('kind') == kind\n             and isinstance", 'isinstance', 'SmallJobTests.test_other_peaks_do_not_disqualify_it'),
    ('small job completed job', 'admit.py', "row.get('event') == 'end' and row.get('project')", "row.get('project')", 'SmallJobTests.test_other_peaks_do_not_disqualify_it'),
    ('small job total cap', 'admit.py', 'reserved_mb + expected_mb > SMALL_JOBS_TOTAL_MB or ', '', 'SmallJobTests.test_small_jobs_together_are_capped'),
    ('small job total cap boundary', 'admit.py', 'expected_mb > SMALL_JOBS_TOTAL_MB', 'expected_mb >= SMALL_JOBS_TOTAL_MB', 'SmallJobTests.test_small_jobs_together_are_capped'),
    ('small job normal pressure', 'admit.py', "pressure_level(policy['probe_timeout_s']) != 1", 'False', 'SmallJobTests.test_only_normal_pressure_admits'),
    ('small job free memory', 'admit.py', 'return memory_healthy(policy, expected_mb, 0)', "return True, ''", 'SmallJobTests.test_free_memory_must_leave_the_reserve'),
    ('small job only small jobs', 'admit.py', 'if not healthy and is_small:', 'if not healthy:', 'SmallJobTests.test_small_job_passes_large_outstanding_growth_and_others_do_not'),
    ('small job sidecar mark', 'admit.py', "data['small'] = True", 'pass', 'SmallJobTests.test_small_job_admitted_normally_counts_towards_the_cap'),
    ('small job JS forwarding', 'index.cjs', "env['INPUT_SMALL-JOB'] || ''];", "''];", 'js'),
]


def main():
    if shutil.which('node') is None:
        print('Node is required for admission mutation controls', file=sys.stderr)
        return 2
    with tempfile.TemporaryDirectory(prefix='admission-mutations.') as directory:
        root = Path(directory)
        action = root / '.github/actions/self-hosted-job'
        tests = root / '.github/review'
        shutil.copytree(ACTION, action)
        tests.mkdir(parents=True)
        for name in ('test_admission_budget.py', 'test_admission_headroom.py', 'test_admission_ageing.py', 'test_self_hosted_job.py'):
            shutil.copy2(HERE / name, tests / name)
        for label, file, old, new, test in MUTATIONS:
            path = action / file
            original = path.read_text()
            if old not in original:
                raise AssertionError(f'Mutation site missing: {label}')
            path.write_text(original.replace(old, new, 1))
            selector = ('test_self_hosted_job.CapacityInputTests' if test == 'js'
                        else test if test.startswith('test_') else 'test_admission_headroom.' + test)
            try:
                result = subprocess.run([sys.executable, '-m', 'unittest', selector], cwd=tests,
                                        capture_output=True, text=True, timeout=15)
            finally:
                path.write_text(original)
            assertion = ('FAIL:' in result.stderr or (test == 'js' and 'AssertionError [ERR_ASSERTION]' in result.stderr))
            if result.returncode == 0 or not assertion:
                print(f'UNDETECTED or invalid control: {label}\n{result.stderr}', file=sys.stderr)
                return 1
            print(f'Detected: {label}')
    print(f'{len(MUTATIONS)} serial mutations detected')
    return 0


if __name__ == '__main__':
    sys.exit(main())
