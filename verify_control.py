"""Sequential clean verification for an already provisioned pinned Mathlib tree."""
import argparse, csv, hashlib, json, os, re, shutil, subprocess, time, tomllib
from pathlib import Path
src=Path(__file__).resolve().parent
ap=argparse.ArgumentParser(description=__doc__)
ap.add_argument("--mathlib-root", required=True, type=Path)
ap.add_argument("--out", required=True, type=Path, help="New empty output directory")
args=ap.parse_args()
ml=args.mathlib_root.resolve(); work=args.out.resolve()
work.mkdir(parents=True,exist_ok=False)
out=work/"objects";out.mkdir()
logs=work/"logs";logs.mkdir()
project=json.loads((src/"lake-manifest.json").read_text())
manifest=json.loads((ml/"lake-manifest.json").read_text())
assert {p["name"]:p["rev"] for p in project["packages"] if p["name"]!="mathlib"}=={p["name"]:p["rev"] for p in manifest["packages"]}
assert project["packages"][0]["rev"]=="0df444a360eaa60ab8c11dca51a86af692955474"
assert (ml/"lean-toolchain").read_bytes()==(src/"lean-toolchain").read_bytes()
assert "version 4.33.1," in subprocess.check_output(["lean","--version"],text=True)
if (ml/".git").exists():
 assert subprocess.check_output(["git","-C",str(ml),"rev-parse","HEAD"],text=True).strip()==project["packages"][0]["rev"]
env=os.environ.copy()
env.pop("LEAN_SYSROOT",None);env.pop("LEAN_SRC_PATH",None);env["LEAN_NUM_THREADS"]="1"
env["LEAN_PATH"]=os.pathsep.join(map(str,[out,ml/".lake/build/lib/lean",*(ml/".lake/packages"/p["name"]/".lake/build/lib/lean" for p in manifest["packages"])]))
mods=tomllib.loads((src/"lakefile.toml").read_text())["defaultTargets"]
assert len(mods)==42 and len(set(mods))==42
ordered=[]
def visit(m):
 if m in ordered:return
 for l in (src/(m+".lean")).read_text().splitlines():
  if l.startswith("import "):
   for w in l.split()[1:]:
    if w in mods:visit(w)
 ordered.append(m)
for m in mods:visit(m)
def run(args,name):
 t=time.monotonic();print("RUN",name,flush=True)
 with (logs/(name+".log")).open("w") as f:
  f.write("COMMAND "+repr(args)+"\n");f.flush()
  p=subprocess.run(args,cwd=src,env=env,stdout=f,stderr=subprocess.STDOUT)
 with (logs/"status.tsv").open("a") as f:f.write(f"{name}\t{p.returncode}\t{time.monotonic()-t:.2f}\n")
 if p.returncode:raise SystemExit(p.returncode)
def compile(m):
 run(["lean","-j1","-M6500","-o",str(out/(m+".olean")),m+".lean"],m)
for m in ordered:compile(m)
compile("VerifyStatement")
targets=["gaps_theorem","gaps_reachability","gaps_reachability_constant_weight","kasami_tokura","kasami_tokura_normal_form","gaps_via_kasami_tokura","gaps_via_normal_form"]
f=logs/"ControlRoot.lean"
f.write_text("".join(f"import {m}\n" for m in ordered)+"import VerifyStatement\n"+"".join(f"#check GapsVerification.{m}\n#print axioms GapsVerification.{m}\n" for m in targets))
run(["lean","-j1","-M6500","--root="+str(logs),"-o",str(out/"ControlRoot.olean"),str(f)],"ControlRoot")
allowed={"propext","Classical.choice","Quot.sound"}
rows=[]
for m in mods:
 txt=(logs/(m+".log")).read_text()
 assert not re.search(r'declaration uses .sorry.',txt,re.I),m
 namespace=re.search(r"^namespace (\w+)",(src/(m+".lean")).read_text(),re.M)[1]
 for n in re.findall(r"^#print axioms (\w+)",(src/(m+".lean")).read_text(),re.M):
  qual=f"{namespace}.{n}"
  mt=re.search(r"'"+re.escape(qual)+r"' depends on axioms: \[([^\]]*)\]",txt)
  if mt:axs={x.strip() for x in mt[1].split(",") if x.strip()}
  elif f"'{qual}' does not depend on any axioms" in txt:axs=set()
  else:raise ValueError(qual)
  assert axs<=allowed,(m,qual,axs)
  rows.append([m,qual,",".join(sorted(axs))])
assert len(rows)==276
with (logs/"axioms.tsv").open("w") as f:
 w=csv.writer(f,delimiter="\t");w.writerow(["module","theorem","axioms"]);w.writerows(rows)
run(["leanchecker","-v","--fresh","ControlRoot"],"fresh")
print("ALL 42 + TARGETS + FRESH PASS",flush=True)
