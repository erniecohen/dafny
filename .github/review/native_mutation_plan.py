"""Record mutation inputs without running a verifier or claiming mutation kills.

The disposable AST replaces verification with input recorders and omits verdict
assertions. The original source-construction and selection loops still run.
Used only to compare site/input/option multisets, never to accept a proof.
"""
import ast
from collections import Counter
import hashlib
import inspect
import json
from pathlib import Path
import re
import sys
from unittest.mock import patch


class Planning(ast.NodeTransformer):
    def visit_Assert(self, node):
        return ast.copy_location(ast.Pass(), node)

    def visit_FunctionDef(self, node):
        if node.name == 'verify':
            node.body = ast.parse('r=_record(name,path,locals()); records.append(r); return r').body
        elif node.name == 'check':
            node.body = ast.parse("_record(site,source,locals(),raw=True); "
                                  "return (0 if site.startswith('clean-') else None), '', 1, out/(site+'.csv')").body
        elif node.name == 'invoke':
            node.body = ast.parse('return _invoke(command)').body
        else:
            return self.generic_visit(node)
        return node


def plan(root, family, widths, out):
    file = root/'.github/review'/('issue193-native-'+family+'.py')
    out.mkdir(parents=True, exist_ok=True)
    planned = []

    def fingerprint(text):
        text = text.replace(str(root), '<root>').replace(str(out), '<output>')
        text = re.sub(r'(include ")[^"\n]*/([^/"\n]+")', r'\1\2', text)
        return hashlib.sha256(text.encode()).hexdigest()

    def record(name, path, options, raw=False):
        if raw:
            text = path
        else:
            path = Path(path)
            text = path.read_text()
            if path.name == 'mutation-callers.dfy':
                text += '\n'+(out/'mutation.dfy').read_text()
        # Clean baselines are setup, rather than mutant inputs.
        if 'baseline' not in name and not name.startswith('clean-'):
            keys = ('options', 'extra', 'errors', 'expected_lines', 'mutation', 'guard',
                    'wellformed', 'wellformedness', 'lost', 'bodies', 'body_search', 'limit', 'symbol')
            flags = {k: options[k] for k in keys if k in options}
            encoded = json.dumps(flags, sort_keys=True,
                                 default=lambda v: sorted(v) if isinstance(v, set) else str(v))
            planned.append((name, fingerprint(text), encoded))
        return dict(name=name, elapsed=1, scopes=1, failed=1, outcome='passed', exit=4)

    def invoke(command):
        caller = inspect.currentframe().f_back.f_back.f_locals
        record(caller['site'], Path(command[command.index('verify')+1]), caller)
        return 0, '', 1

    tree = Planning().visit(ast.parse(file.read_text()))
    ast.fix_missing_locations(tree)
    env = {'__name__': 'planned_driver', '__file__': str(file), '_record': record, '_invoke': invoke}
    exec(compile(tree, str(file), 'exec'), env)
    argv = [str(file), '--dafny', 'unused.dll', '--z3', str(out/'unused-z3'),
            '--output', str(out), '--mutations-only']
    if widths is not None:
        argv += ['--widths', str(widths)]
    # Any execution path not explicitly instrumented must fail closed.
    with patch.object(sys, 'argv', argv), \
         patch('subprocess.run', side_effect=AssertionError('unrecorded subprocess')), \
         patch('subprocess.Popen', side_effect=AssertionError('unrecorded subprocess')):
        env['main']()
    return Counter(planned)
