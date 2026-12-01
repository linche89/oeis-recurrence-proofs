#!/usr/bin/env python3
"""[P10 copy: the three #14 checks were removed; otherwise unchanged]
Replay the frozen proof package without modifying its formal inputs.

Identity certificates, finite lower-bound certificates, and diagnostics are
separate categories. No discovery, interpolation, jet, or CRT program is run.
See REPRODUCE.md. Additional finalized global checks may be registered in
checks_extra.json using the same documented command/requirements schema.
"""
from __future__ import annotations
import argparse,ast,datetime,hashlib,importlib.util,json,os,re,shutil,subprocess,sys,tempfile,time
from pathlib import Path

ROOT=Path(__file__).resolve().parent
BASE='research/continuation_10_14/'
def rel(folder,name):return BASE+folder+'/'+name

def command_check(key,category,description,folder,script,args=(),inputs=(),compare_output=None):
    item={'id':key,'category':category,'description':description,
          'command':['{python}',rel(folder,script),*args],
          'requires':[rel(folder,script),*[rel(folder,name) for name in inputs]]}
    if compare_output:item['compare_output']=rel(folder,compare_output)
    return item

CHECKS=[
 command_check('type4_base','identity','Original type-4 amplitude, connection, and exact Hermite certificate',
  'recurrence10','verify_orbit4.py',inputs=['orbit4_connection.json','orbit4_operator.json','orbit4_certificate.json']),
 command_check('type4_optimized','identity','Stored integer Ore identity and order-5 Mellin coefficients',
  'recurrence10','verify_small_operator_fractionfree.py',args=['orbit4','24','5'],inputs=['orbit4_operator.json','orbit4_small_24_5.json','orbit4_small_24_5_multiplier.json','orbit4_recurrence_order5.json']),
 command_check('type22_base','identity','Original type-22 amplitude, full Jacobian, and exact Hermite certificate',
  'spectral22','verify_orbit22.py',inputs=['connection22.json','orbit22_operator.json','orbit22_certificate.json']),
 command_check('type22_optimized','identity','All frozen integer Ore multipliers, order-12 Mellin coefficients, and leading nonsingularity',
  'spectral22','verify_optimized22.py',inputs=['orbit22_operator.json','orbit22_small_54_12.json','orbit22_small_54_12_multiplier.json','orbit22_recurrence_order12.json','optimized_verification22.json','integer_poly_fast.py','integer_poly_fast.cpp']),
 command_check('type31_base','identity','Original type-31 amplitude, full Jacobian, and all 16 exact derivative identities',
  'spectral31','verify_orbit31.py',inputs=['verify_orbit31_connection.py','connection.json','poles.json','orbit31_operator.json','orbit31_certificate.json']),
 command_check('type31_mellin','identity','Exact conversion to the supplied order-253 recurrence',
  'spectral31','mellin31.py',inputs=['orbit31_operator.json','orbit31_recurrence_order253.json'],compare_output='orbit31_recurrence_order253.json'),
 command_check('type211_base','identity','Original type-211 amplitude, full Jacobian, and exact derivative certificate',
  'combinatorics10','verify_orbit211.py',inputs=['verify_orbit211_connection.py','orbit211_setup.json','orbit211_connection_fast.json','orbit211_operator.json','orbit211_certificate.json']),
 command_check('type211_mellin','identity','Exact conversion to the supplied order-145 recurrence',
  'combinatorics10','build_base_recurrence.py',inputs=['orbit211_operator.json','orbit211_recurrence_order145.json'],compare_output='orbit211_recurrence_order145.json'),
 command_check('shared_22_211','identity','Exact common fourth-order recurrence module and elementary shared modes',
  'combinatorics10','verify_common_factor.py',inputs=['verify_common_factor.cpp','common_22_211_order4.json','orbit211_recurrence_order145.json']),
 command_check('minor_numpy','lower_bound','Independent exact 961-by-961 finite-field exclusion minor',
  'root','verify_minor10.py',inputs=[]),
 command_check('minor_numpy_36_37','lower_bound','Independent exact 1406-by-1406 exclusion minor for order<=36, degree<=37',
  'root','verify_minor10.py',args=['--terms',rel('combinatorics10','terms_mod_65521_extended.txt'),'--prime','65521','--order','36','--degree','37','--expected','41887']),
 command_check('minor_numpy_37_36','lower_bound','Independent exact 1406-by-1406 exclusion minor for order<=37, degree<=36',
  'root','verify_minor10.py',args=['--terms',rel('combinatorics10','terms_mod_65521_extended.txt'),'--prime','65521','--order','37','--degree','36','--expected','33019']),
 {'id':'minor_cpp','category':'lower_bound','description':'All four supplied exact exclusion minors, with term-file hash verification',
  'action':'minor_cpp','requires':[rel('combinatorics10',x) for x in ['rank_minor.cpp','lower_bound_certificates.json','terms_mod_1000000007.txt','terms_mod_65521_extended.txt']]},
 {'id':'counting_prefix','category':'diagnostic','description':'Both direct counting implementations against supplied table prefixes through n=32',
  'action':'counting_prefix','requires':[rel('combinatorics10',x) for x in ['two_row_terms.cpp','two_row_terms_compact.cpp','terms_mod_1000000007.txt','terms_mod_65521_extended.txt']]},
 {'id':'regenerate_terms','category':'regeneration','description':'Recompute both full term tables from the counting definitions and compare every entry',
  'action':'regenerate_terms','requires':[rel('combinatorics10',x) for x in ['two_row_terms.cpp','two_row_terms_compact.cpp','terms_mod_1000000007.txt','terms_mod_65521_extended.txt']]},
]
for item in CHECKS:
    if item['id']=='minor_numpy':item['requires'].append(rel('combinatorics10','terms_mod_1000000007.txt'))
    if item['id'] in {'minor_numpy_36_37','minor_numpy_37_36'}:item['requires'].append(rel('combinatorics10','terms_mod_65521_extended.txt'))
    if item['id']=='shared_22_211':item['requires'].extend([rel('spectral22','orbit22_recurrence_order12.json'),rel('spectral31','orbit31_recurrence_order253.json')])


def inside(root,name):
    p=(root/name).resolve()
    if not p.is_relative_to(root.resolve()):raise ValueError('Path leaves the proof package: '+name)
    return p


def load_checks():
    items=CHECKS[:]
    extra=ROOT/'checks_extra.json'
    if extra.exists():
        data=json.loads(extra.read_text())
        for item in data['checks']:
            assert item['category'] in {'identity','lower_bound','diagnostic','regeneration'}
            assert 'command' in item and 'requires' in item
            items.append(item)
    assert len({x['id'] for x in items})==len(items),'Duplicate check IDs'
    return items


def audit_files(items):
    needed=sorted({name for item in items for name in item['requires']})
    for name in needed:
        p=inside(ROOT,name)
        if not p.is_file():raise FileNotFoundError(name)
    scripts=list(ROOT.rglob('*.py'))
    for p in scripts:
        if 'check_runs' not in p.parts:ast.parse(p.read_text(),filename=str(p))
    # These per-component manifests are byte-exact frozen proof inventories.
    for folder,name in [('recurrence10','FORMAL_FILES.json'),('spectral22','formal_manifest.json'),('global10','FORMAL_FILES.json')]:
        manifest=inside(ROOT,rel(folder,name))
        for f in json.loads(manifest.read_text())['files']:
            blob=(manifest.parent/f['file']).read_bytes()
            assert len(blob)==f['bytes'] and hashlib.sha256(blob).hexdigest()==f['sha256'],f['file']
    table_dir=inside(ROOT,rel('combinatorics10','lower_bound_certificates.json')).parent
    data=json.loads((table_dir/'lower_bound_certificates.json').read_text())
    for c in data['certificates']:
        assert hashlib.sha256((table_dir/c['term_file']).read_bytes()).hexdigest()==c['sha256']
    return {'required_files':len(needed),'python_files_parsed':len(scripts),'component_manifest_hashes':'PASS','lower_bound_table_hashes':'PASS'}


def run_process(command,cwd,log,env):
    print('  '+' '.join(str(x) for x in command),flush=True)
    result=subprocess.run(command,cwd=cwd,env=env,stdout=log,stderr=subprocess.STDOUT)
    log.flush()
    if result.returncode:raise RuntimeError('Command failed with exit code '+str(result.returncode))


def compile_cpp(source,output,work,log,env,extra=()):
    compiler=shutil.which('g++')
    if not compiler:raise RuntimeError('This selected check requires g++ with C++17 support.')
    run_process([compiler,'-O3','-std=c++17',*extra,str(source),'-o',str(output)],work,log,env)


def prepare_accelerator(work,log,env):
    folder=work/BASE/'spectral22';compiler=shutil.which('g++')
    if not compiler:
        log.write('Optional GMP compiler unavailable; using ordinary exact integer multiplication.\n');return
    cmd=[compiler,'-O3','-std=c++17','-shared','-fPIC',str(folder/'integer_poly_fast.cpp'),'-lgmpxx','-lgmp','-o',str(folder/'libinteger_poly_fast.so')]
    result=subprocess.run(cmd,cwd=work,env=env,stdout=log,stderr=subprocess.STDOUT)
    if result.returncode:log.write('Optional accelerator build failed; exact Python/SymPy fallback remains active.\n')


def verify_minors(work,log,env):
    folder=work/BASE/'combinatorics10';exe=work/'rank_minor_runtime'
    compile_cpp(folder/'rank_minor.cpp',exe,work,log,env)
    certs=json.loads((folder/'lower_bound_certificates.json').read_text())['certificates']
    for c in certs:
        cmd=[str(exe),str(folder/c['term_file']),str(c['prime']),str(c['order_bound']),str(c['degree_bound']),str(c['start_n'])]
        result=subprocess.run(cmd,cwd=work,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        log.write(result.stdout);log.flush()
        if result.returncode:raise RuntimeError('Minor checker failed: '+result.stdout)
        match=re.search(r'\bdeterminant (\d+)\b',result.stdout)
        assert match and int(match.group(1))==c['determinant_mod_prime']


def count_terms(work,log,env,full):
    folder=work/BASE/'combinatorics10';threads=2
    for source,p,table,flags in [('two_row_terms.cpp',1000000007,'terms_mod_1000000007.txt',()),
                               ('two_row_terms_compact.cpp',65521,'terms_mod_65521_extended.txt',('-DSMALL_STORAGE',))]:
        expected=[tuple(map(int,row.split())) for row in (folder/table).read_text().splitlines() if row.strip()]
        N=expected[-1][0] if full else min(32,expected[-1][0]);exe=work/('count_runtime_'+str(p));output=work/('regenerated_'+str(p)+'.txt')
        compile_cpp(folder/source,exe,work,log,env,extra=('-fopenmp',*flags))
        run_process([str(exe),str(N),str(p),str(output),str(threads)],work,log,env)
        got=[tuple(map(int,row.split())) for row in output.read_text().splitlines() if row.strip()]
        assert got==expected[:N+1],('counting mismatch',p,N)
        log.write(f'PASS exact definition table comparison: prime={p}, n=0..{N}\n');log.flush()


def main():
    if sys.flags.optimize:raise RuntimeError('Run without -O: formal verifiers require assertions to be enabled.')
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--list',action='store_true')
    parser.add_argument('--check-files',action='store_true',help='Audit package paths, Python syntax, and supplied file hashes; do not run mathematics.')
    parser.add_argument('--proofs',action='store_true',help='Run exact identity certificates and exact recurrence conversions.')
    parser.add_argument('--lower-bounds',action='store_true',help='Run exact finite-field exclusion-minor certificates.')
    parser.add_argument('--diagnostics',action='store_true',help='Run finite combinatorial comparisons; these do not prove the all-orders #14 formula.')
    parser.add_argument('--regenerate-terms',action='store_true',help='Recompute the full definition tables; explicitly opt in to the longer enumeration.')
    parser.add_argument('--all',action='store_true',help='Identities, lower bounds, and diagnostics; does not regenerate full term tables.')
    parser.add_argument('--check',action='append',default=[],help='Run one named check; may be repeated.')
    parser.add_argument('--dry-run',action='store_true')
    parser.add_argument('--output',type=Path,help='Directory for newly produced logs/report; default check_runs/<UTC timestamp>.')
    args=parser.parse_args();items=load_checks();byid={x['id']:x for x in items}
    if args.list or not any([args.check_files,args.proofs,args.lower_bounds,args.diagnostics,args.regenerate_terms,args.all,args.check]):
        for x in items:print(f"{x['id']:24} {x['category']:12} {x['description']}")
        if not any([args.check_files,args.proofs,args.lower_bounds,args.diagnostics,args.regenerate_terms,args.all,args.check]):return
    unknown=set(args.check)-set(byid)
    if unknown:parser.error('Unknown checks: '+', '.join(sorted(unknown)))
    categories=set()
    if args.proofs or args.all:categories.add('identity')
    if args.lower_bounds or args.all:categories.add('lower_bound')
    if args.diagnostics or args.all:categories.add('diagnostic')
    if args.regenerate_terms:categories.add('regeneration')
    selected=[x for x in items if x['category'] in categories or x['id'] in args.check]
    audited=audit_files(items if args.check_files or not selected else selected)
    print('PACKAGE FILE AUDIT PASS '+json.dumps(audited),flush=True)
    if args.check_files and not selected:return
    if args.dry_run:
        for x in selected:print(f"WOULD RUN {x['id']} [{x['category']}]: "+' '.join(x.get('command',[x.get('action','')])))
        return
    needed_modules={'sympy'}
    if any(x['id'].startswith('minor_numpy') for x in selected):needed_modules.add('numpy')
    for name in needed_modules:
        if importlib.util.find_spec(name) is None:raise RuntimeError(f'Required Python package is missing: {name}')
    if not selected:return
    stamp=datetime.datetime.now(datetime.timezone.utc).strftime('%Y%m%dT%H%M%SZ')
    output=(args.output or ROOT/'check_runs'/stamp).resolve();output.mkdir(parents=True,exist_ok=False)
    env=os.environ.copy();env.pop('PYTHONOPTIMIZE',None)
    report={'package':ROOT.name,'started_utc':stamp,'file_audit':audited,'checks':[],'notes':['Identity checks use exact algebra, not discovery data.','Lower-bound minors are exact finite certificates for their stated rectangles.','Diagnostic passes are not all-orders proofs.','Full term regeneration is opt-in and separate.']}
    all_ok=True
    with tempfile.TemporaryDirectory(prefix='oeis_10_14_replay_') as tmp:
        work=Path(tmp)/'package';shutil.copytree(ROOT,work,ignore=shutil.ignore_patterns('check_runs','__pycache__','*.so','*.zip'))
        if any(x['id']=='type22_optimized' for x in selected):
            with (output/'accelerator_build.log').open('w') as log:prepare_accelerator(work,log,env)
        for item in selected:
            tic=time.monotonic();entry={'id':item['id'],'category':item['category'],'description':item['description'],'result':'RUNNING'}
            print(f"RUN {item['id']} [{item['category']}]",flush=True)
            try:
                # Earlier independent checkers may regenerate a report with
                # a new elapsed time. Every check must consume the frozen
                # registered inputs, including byte-hashed proof reports.
                for name in item['requires']:
                    source=inside(ROOT,name);destination=inside(work,name)
                    destination.parent.mkdir(parents=True,exist_ok=True)
                    shutil.copy2(source,destination)
                with (output/(item['id']+'.log')).open('w') as log:
                    if 'command' in item:
                        expected=json.loads(inside(ROOT,item['compare_output']).read_text()) if item.get('compare_output') else None
                        command=[sys.executable if arg=='{python}' else arg for arg in item['command']]
                        run_process(command,work,log,env)
                        if expected is not None:
                            got=json.loads(inside(work,item['compare_output']).read_text())
                            for field in ['coefficients','order','degree']:assert got[field]==expected[field],field
                            log.write('PASS every frozen recurrence coefficient agrees with exact regeneration.\n')
                    elif item['action']=='minor_cpp':verify_minors(work,log,env)
                    else:count_terms(work,log,env,item['action']=='regenerate_terms')
                entry['result']='PASS'
            except Exception as exc:
                entry['result']='FAIL';entry['error']=str(exc);all_ok=False
            entry['seconds']=round(time.monotonic()-tic,3);report['checks'].append(entry)
            print(f"{entry['result']} {item['id']} ({entry['seconds']}s)",flush=True)
            (output/'report.json').write_text(json.dumps(report,indent=2)+'\n')
            if not all_ok:break
    report['result']='PASS' if all_ok else 'FAIL'
    (output/'report.json').write_text(json.dumps(report,indent=2)+'\n')
    print('New replay logs: '+str(output),flush=True)
    if not all_ok:raise SystemExit(1)

if __name__=='__main__':main()
