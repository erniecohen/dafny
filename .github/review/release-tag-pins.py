#!/usr/bin/env python3
"""Refuse a release tag whose workflows pin another admission action than the shipped line does.

    release-tag-pins.py [COMMIT] [--line review/4.11.0] [--remote origin]

A tag's release build runs the workflows of the tagged commit, and with them the
self-hosted-job action that they pin. A tag is never moved, so an old pin cannot be
corrected afterwards (issue 1140). Run this before pushing a tag by hand; the task
release-tag of maintenance.yml runs it too. COMMIT defaults to HEAD.

The head of the line is read from the remote on each run. A commit that is not in the
clone is fetched by its full id. The last line printed on standard output is the verdict.
Exit 0: the pins agree. Exit 1: they do not, or the check could not be made.
"""
import argparse
import re
import subprocess
import sys
import time

RELEASE_WORKFLOW = 'review.yml'  # the workflow that a tag starts
USES = re.compile(r'''^\s*(?:-\s+)?["']?uses["']?\s*:\s*["']?([^\s"'#]*/self-hosted-job(?:@[^\s"'#]*)?)''', re.M)
PINNED = re.compile(r'[^@]+@[0-9a-f]{40}')
HELP = 'see "Release tags" in REVIEW.md'


class Refusal(Exception):
    pass


def git(*args, check=True):
    # Git's own messages go to standard error, so that standard output holds only the verdict.
    result = subprocess.run(['git', *args], stdout=subprocess.PIPE, text=True)
    if check and result.returncode:
        raise Refusal(f'git {args[0]} failed')
    return result.stdout if result.returncode == 0 else None


def present(commit):
    return subprocess.run(['git', 'cat-file', '-e', commit + '^{commit}'],
                          stderr=subprocess.DEVNULL).returncode == 0


def fetch(commit, remote, pauses):
    """Make a commit available, without cutting the history of a complete clone."""
    if present(commit):
        return
    depth = ['--depth=1'] if git('rev-parse', '--is-shallow-repository').strip() == 'true' else []
    for pause in [*pauses, None]:
        if git('fetch', '--quiet', '--no-tags', '--refmap=', *depth, remote, commit, check=False) is not None:
            return
        if pause is not None:
            time.sleep(pause)
    raise Refusal(f'commit {commit} cannot be fetched from {remote}')


def resolve(commit, remote, pauses):
    if re.fullmatch('[0-9a-f]{40}', commit):
        fetch(commit, remote, pauses)
    sha = git('rev-parse', '--verify', '--quiet', '--end-of-options', commit + '^{commit}', check=False)
    if not sha:
        raise Refusal(f"'{commit}' is not a commit of this clone; give its full id")
    return sha.strip()


def line_head(line, remote):
    out = git('ls-remote', '--exit-code', remote, f'refs/heads/{line}', check=False)
    if not out:
        raise Refusal(f'the head of {line} cannot be read from {remote}')
    return out.split()[0]


def pins(commit):
    """Map each pin of the admission action to the workflows of the commit that use it."""
    result = {}
    names = git('ls-tree', '-r', '--name-only', '--full-tree', commit, '.github/workflows/').splitlines()
    for name in names:
        if name.endswith(('.yml', '.yaml')):
            for pin in USES.findall(git('show', f'{commit}:{name}')):
                result.setdefault(pin, set()).add(name.rsplit('/', 1)[-1])
    return result


def where(names):
    first = RELEASE_WORKFLOW if RELEASE_WORKFLOW in names else min(names)
    return first if len(names) == 1 else f'{first} and {len(names) - 1} more'


def check(commit, head, line):
    wanted = pins(head)
    if len(wanted) != 1 or not all(map(PINNED.fullmatch, wanted)):
        raise Refusal(f'the workflows at the head of {line} do not pin one commit of the self-hosted-job action '
                      f'({", ".join(sorted(wanted)) or "no pin"}); correct that first')
    want, = wanted
    found = pins(commit)
    other = {pin: names for pin, names in found.items() if pin != want}
    if other:
        listed = '; '.join(f'{pin} in {where(names)}' for pin, names in sorted(other.items()))
        raise Refusal(f'commit {commit} does not pin the admission action of {line}, {want}, but {listed}. '
                      f'Its release build could never use the current one. Tag a later commit of {line} that has '
                      f'the same version, or update the pins on a branch from this commit; {HELP}')
    if RELEASE_WORKFLOW not in found.get(want, ()):
        raise Refusal(f'{RELEASE_WORKFLOW} of commit {commit} does not use the admission action that {line} pins, '
                      f'{want}; {HELP}')
    return f'commit {commit} pins the admission action of {line}, {want}'


def main(argv=None, pauses=(5, 15)):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('commit', nargs='?', default='HEAD')
    parser.add_argument('--line', default='review/4.11.0')
    parser.add_argument('--remote', default='origin')
    args = parser.parse_args(argv)
    try:
        head = line_head(args.line, args.remote)
        fetch(head, args.remote, pauses)
        print(check(resolve(args.commit, args.remote, pauses), head, args.line))
        return 0
    except Refusal as refusal:
        print(refusal)
        return 1


if __name__ == '__main__':
    sys.exit(main())
