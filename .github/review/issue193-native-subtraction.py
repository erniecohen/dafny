#!/usr/bin/env python3
"""Check modular subtraction bodies, clients, and live controls at four widths."""
import argparse
from native_test_shards import WidthShard, add_widths
import csv
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[2]
LIBRARY = ROOT / 'Source/DafnyStandardLibraries/optional/IntegerBitwiseNativeSubtraction.dfy'
WIDTHS = (8, 16, 32, 64)


def fixtures():
    prelude = [f'include "{LIBRARY.as_posix()}"',
               'import A = Std.Arithmetic.IntegerBitwiseNativeSubtractionArithmetic']
    positive, negative = prelude.copy(), prelude.copy()
    for w in WIDTHS:
        m = 2**w
        for lines in (positive, negative):
            lines += [f'import N{w} = Std.Arithmetic.IntegerBitwiseNativeSubtraction{w}',
                      f'import B{w} = Std.Arithmetic.IntegerBitwiseNative{w}']
        positive += [f'newtype U{w} = a:int | 0<=a<{m}',
                     f'lemma {{:induction false}} Symbolic{w}(x:bv{w},y:bv{w})',
                     f' ensures (x-y) as int==(x as int-y as int)%{m}',
                     f'{{ N{w}.Minus(x,y); }}',
                     f'lemma {{:induction false}} {{:isolate_assertions}} Composed{w}(a:U{w},b:U{w})',
                     f' ensures ((a as bv{w})-(b as bv{w})) as int==(a as int-b as int)%{m}',
                     f'{{ B{w}.RoundTrip(a as int); B{w}.RoundTrip(b as int);',
                     f' N{w}.Minus(a as bv{w},b as bv{w}); }}',
                     f'lemma Boundaries{w}(x:bv{w}) {{',
                     f' N{w}.Minus(x,x); assert (x-x) as int==0;']
        for x, y in ((5,3), (3,5), (0,1), (m-1,0), (0,0), (m-1,m-1)):
            positive += [f' N{w}.Minus({x},{y});',
                         f' assert (({x} as bv{w})-({y} as bv{w})) as int=={(x-y)%m};']
        positive += ['}', f'lemma Complement{w}(x:bv{w},y:bv{w})',
                     f' ensures x-y==(x+!y)+1 {{ N{w}.ComplementSum(x,y); }}']
        negative += [f'lemma FalseComplement{w}() {{ N{w}.ComplementSum(3,5); assert false; // ERROR', '}',
                     f'lemma FalseWitness{w}() {{ N{w}.MinusWitness(3,5,{m-2}); assert false; // ERROR', '}',
                     f'lemma BadWitness{w}() {{ N{w}.MinusWitness(3,5,7); // ERROR', '}',
                     f'lemma False{w}() {{ N{w}.Minus(3,5); assert false; // ERROR', '}',
                     f'lemma WrongWrap{w}() {{ N{w}.Minus(0,1);',
                     f' assert ((0 as bv{w})-1) as int == -1; // ERROR', '}',
                     f'lemma WrongResult{w}() {{ N{w}.Minus(5,3);',
                     f' assert ((5 as bv{w})-3) as int == 3; // ERROR', '}',
                     f'lemma BadBound{w}() {{ B{w}.RoundTrip({m}); // ERROR', '}',
                     f'lemma BadNegative{w}() {{ B{w}.RoundTrip(-1); // ERROR', '}',
                     f'lemma BadCast{w}() {{ var x:= {m} as bv{w}; // ERROR', '}']
    positive += ['lemma Arithmetic() { A.Reduce(3,5,253,254,256); A.Reduce(0,1,0,0,1); }']
    negative += ['lemma FalseArithmetic() { A.Reduce(3,5,253,254,256); assert false; // ERROR', '}',
                 'lemma BadPartial() { A.Reduce(3,5,7,8,256); // ERROR', '}',
                 'lemma BadResult() { A.Reduce(3,5,253,7,256); // ERROR', '}',
                 'lemma BadModulus() { A.Reduce(3,5,0,0,0); // ERROR', '}']
    return positive, negative


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--dafny', type=Path, required=True)
    parser.add_argument('--z3', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--mutations-only', action='store_true')
    parser.add_argument('--resolver', choices=('legacy','refreshed','both'), default='both')
    parser.add_argument('--additional-axioms', action='store_true')
    add_widths(parser)
    args = parser.parse_args()
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=True)
    shard = WidthShard(Path(__file__).stem, args.widths, out)
    exe = ['dotnet', str(args.dafny.resolve())] if args.dafny.suffix == '.dll' else [str(args.dafny.resolve())]
    common = ['--integer-bitwise', '--solver-path', str(args.z3.resolve()), '--cores', '2',
              '--standard-libraries:false', '--allow-warnings:false', '--show-snippets:false',
              '--verification-time-limit', '60', '--error-limit', '0',
              '--boogie', '/normalizeDeclarationOrder:0', '--boogie', '/restartProver']
    if args.additional_axioms:
        common += ['--additional-axioms']
    records = []

    def verify(name, path, options=(), errors=(), mutation=False, lost=False, wellformed=False, limit=2000000):
        options, errors = shard.prepare(name, path, options, errors)
        csv_path = out / (name + '.csv')
        result = subprocess.run(exe + ['verify', str(path), *common, '--resource-limit', str(limit),
                                      '--log-format', 'csv;LogFileName='+str(csv_path), *options],
                                capture_output=True, text=True, timeout=600)
        text = result.stdout + result.stderr
        (out / (name+'.log')).write_text(text)
        assert not re.search(r'out of resource|timed out|inconclusive|unknown|Warning:|internal error|Unhandled exception', text, re.I), (name,text)
        assert result.returncode == (4 if errors or mutation or wellformed else 0), (name,result.returncode,text)
        actual = {int(i) for i in re.findall(r'\((\d+),\d+\): Error:',text)}
        if lost:
            assert actual == set(errors)-set(lost), (name,actual,errors,lost,text)
        elif mutation:
            assert 'could not be proved' in text, (name,text)
        elif not wellformed:
            assert actual == set(errors), (name,actual,errors,text)
        with csv_path.open(encoding='utf-8-sig') as stream:
            rows = list(csv.DictReader(stream))
        shard.record(name, path, rows)
        assert rows and all(r['TestResult.Outcome'] in ('Passed','Failed') for r in rows), (name,rows)
        if wellformed:
            assert any('well-formedness' in r['TestResult.DisplayName'] and r['TestResult.Outcome']=='Failed' for r in rows), (name,rows)
        records.append(dict(name=name,exit=result.returncode,scopes=len(rows),
                            failed=sum(r['TestResult.Outcome']=='Failed' for r in rows)))

    if not args.mutations_only:
        if 8 in args.widths:
            disabled = subprocess.run(exe+['verify',str(LIBRARY),*common,'--integer-bitwise:false'],
                                      capture_output=True,text=True,timeout=600)
            disabled_text = disabled.stdout+disabled.stderr
            (out/'option-off.log').write_text(disabled_text)
            assert disabled.returncode==2 and 'unresolved identifier: IntegerBitwiseModel' in disabled_text, disabled_text
            records.append(dict(name='option-off',exit=2,scopes=0,failed=0))
        modes = ('legacy','refreshed') if args.resolver == 'both' else (args.resolver,)
        for mode in modes:
            options = ['--type-system-refresh:'+str(mode=='refreshed').lower()]
            verify(mode+'-bodies', LIBRARY, [*options,'--verify-included-files'])
            for kind, lines in zip(('clients','negative'), fixtures()):
                path = out / (mode+'-'+kind+'.dfy')
                path.write_text('\n'.join(lines)+'\n')
                errors = {i for i,line in enumerate(lines,1) if '// ERROR' in line}
                verify(mode+'-'+kind,path,options,errors,limit=200000 if errors else 2000000)
    else:
        original = LIBRARY.read_text().replace('include "IntegerBitwiseNativeShifts.dfy"',
                     'include "'+(LIBRARY.parent/'IntegerBitwiseNativeShifts.dfy').as_posix()+'"')
        headers = list(re.finditer(r'^  lemma (?:\{:[^}]+\}\s*)*(\w+)\((.*)\)',original,re.M))
        for i, header in enumerate(headers):
            module = re.findall(r'module Std.Arithmetic.(\w+) \{',original[:header.start()])[-1]
            name = header[1]
            if not shard.owns(module):
                continue
            end = headers[i+1].start() if i+1<len(headers) else len(original)
            section = original[header.end():end]
            for j, contract in enumerate(re.finditer(r'^    (ensures|requires) (.+)$',section,re.M)):
                start, finish = header.end()+contract.start(), header.end()+contract.end()
                fact = contract[1]=='ensures'
                replacement = '    ensures !('+contract[2]+')' if fact else ''
                mutated = original[:start]+replacement+original[finish:]
                if fact:
                    if name=='Reduce':
                        inhabited = 'a==3 && b==5 && p==253 && r==254 && m==256'
                    else:
                        w = int(re.search(r'(\d+)$',module)[1])
                        inhabited = 'x==3 && y==5'+(f' && r=={2**w-2}' if name=='MinusWitness' else '')
                    at = mutated.index('\n',header.start())
                    mutated = mutated[:at]+'\n    requires '+inhabited+mutated[at:]
                path = out / 'mutation.dfy'
                path.write_text(mutated)
                site = f'{module}.{name}.{contract[1]}.{j}'
                options = ['--type-system-refresh:true','--filter-symbol',f'{module}.{name}.']
                if fact:
                    verify(site,path,options,mutation=True)
                elif name=='Reduce' and j==0:
                    verify(site,path,options,wellformed=True)
                else:
                    lines = fixtures()[1]
                    lines[0] = f'include "{path.as_posix()}"'
                    caller = out/'mutation-callers.dfy'
                    caller.write_text('\n'.join(lines)+'\n')
                    errors = {i for i,line in enumerate(lines,1) if '// ERROR' in line}
                    target = ('BadPartial' if j==1 else 'BadResult') if name=='Reduce' else 'BadWitness'+re.search(r'(\d+)$',module)[1]
                    lost = {k+1 for k,line in enumerate(lines) if 'lemma '+target+'()' in line}
                    assert len(lost)==1, (site,lost)
                    verify(site,caller,['--type-system-refresh:true'],errors,lost=lost,limit=200000)
        assert len(records)==sum({8: 8, 16: 4, 32: 4, 64: 4}[w] for w in args.widths)
    (out/'summary.json').write_text(json.dumps(records,indent=2)+'\n')
    print('Native subtraction checks passed')


if __name__ == '__main__':
    main()
