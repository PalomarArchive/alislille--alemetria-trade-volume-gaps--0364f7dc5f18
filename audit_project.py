"""Извлечение графа ссылок из термов загруженной среды Lean."""
from pathlib import Path as P
import json, re, subprocess, tomllib, sys, gzip
p=P('v8_logs/terms')
p.mkdir(exist_ok=True,parents=True)
ns='GapsVerification.'
mods=tomllib.loads(P('lakefile.toml').read_text())['defaultTargets']
namespaces={m:re.search(r'^namespace (\w+)',P(m+'.lean').read_text(),re.M)[1]+'.' for m in mods}
roots={namespaces[m]+n:m for m in mods for n in re.findall(r'^#print axioms (\w+)',P(m+'.lean').read_text(),re.M)}
src=''.join('import '+m+'\n' for m in mods)+'import AuditProject\nopen GapsVerification\n'
src+=''.join('#check '+x+'\n' for x in roots)
src+='set_option maxHeartbeats 0 in\nrun_cmd Lean.Elab.Command.liftCoreM <| GapsAudit.dumpTerms ['+', '.join(chr(96)+x for x in roots)+']\n'
(p/'AllTerms.lean').write_text(src)
if '--reuse' not in sys.argv:
 subprocess.run(['lake','env','lean','-o','.lake/build/lib/lean/AuditProject.olean','AuditProject.lean'],check=True)
 with (p/'signatures.txt').open('w') as f:
  subprocess.run(['lake','env','lean',str(p/'AllTerms.lean')],stdout=f,stderr=subprocess.STDOUT,check=True)
 with (p/'raw.txt').open() as f, gzip.open(p/'graph.jsonl.gz','wt',compresslevel=4) as g:
  for line in f:
   if line.startswith('NODE '):g.write(line[5:])
   else:raise ValueError(line[:120])
 (p/'raw.txt').unlink()
graph={}
with gzip.open(p/'graph.jsonl.gz','rt') as g:
 for line in g:
  x,a,t,v,b=json.loads(line)
  assert x not in graph, x
  graph[x]=(a,t,v,b)
if P('v8_logs/termfinal.log').exists():
 mirror={x.split('\t')[1]:int(x.split('\t')[2]) for x in P('v8_logs/termfinal.log').read_text().splitlines() if x.startswith('CLOSURE\t')}
else: mirror={}
assert len(roots)>0 and set(roots)<=set(graph)
allowed={'propext','Quot.sound','Classical.choice'}
danger={ns+x for x in ['KasamiTokuraStatement','KTNormalFormStatement','gaps_theorem_conditional','gaps_from_classical_normal_form','kasami_tokura','kasami_tokura_normal_form']}
critical={ns+x for x in ['gaps_reachability','gaps_reachability_constant_weight','gaps_theorem']}
assert critical<=set(roots)
prefix=lambda x:x.removeprefix(ns)
with (p/'direct.tsv').open('w') as d,(p/'closure.tsv').open('w') as c,(p/'summary.tsv').open('w') as s:
 d.write('source\tfield\ttarget\n')
 c.write('source\tproject_dependency\n')
 s.write('module\tdeclaration\tclosure_including_root\tproject_lemmas_excluding_root\taxioms\tclassical_terms\n')
 for name,(ax,t,v,b) in graph.items():
  if name.startswith(tuple(set(namespaces.values()))):
   for field,arr in [('type',t),('value',v),('constructors_or_recursor',b)]:
    for other in arr:d.write(f'{name}\t{field}\t{other}\n')
 for x,mod in roots.items():
  seen=set()
  todo=[x]
  axs=set()
  while todo:
   a=todo.pop()
   if a in seen:continue
   seen.add(a)
   isax,t,v,b=graph[a]
   if isax:axs.add(a)
   todo.extend(t)
   todo.extend(v)
   todo.extend(b)
  if x in mirror:assert len(seen)==mirror[x],(x,len(seen),mirror[x])
  assert axs<=allowed,(x,axs)
  assert 'sorryAx' not in seen
  if x in {ns+'kasami_tokura', ns+'kasami_tokura_normal_form'}:
   assert not ({ns+v for v in ['gaps_theorem','gaps_theorem_conditional','gaps_via_normal_form','gaps_via_kasami_tokura']} & seen)
  if x in {ns+'gaps_via_normal_form',ns+'gaps_via_kasami_tokura'}:
   assert {ns+'gaps_theorem_conditional',ns+'kasami_tokura'}<=seen
   assert ns+'gaps_theorem' not in seen
  if x==ns+'gaps_via_normal_form':assert ns+'kasami_tokura_normal_form' in seen
  if x in critical:
   assert not (danger & seen), (x,danger&seen)
   print(x,len(seen),'nodes',sorted(axs),'KT dependencies',sorted(danger&seen))
  for y in sorted((seen&roots.keys())-{x}):c.write(f'{x}\t{y}\n')
  s.write(f'{mod}\t{prefix(x)}\t{len(seen)}\t{len(seen&roots.keys())-1}\t{",".join(sorted(axs))}\t{",".join(sorted(map(prefix,seen&danger)))}\n')
print('checked',len(roots),'root theorems in',len(mods),'modules;',len(graph),'distinct constants')
