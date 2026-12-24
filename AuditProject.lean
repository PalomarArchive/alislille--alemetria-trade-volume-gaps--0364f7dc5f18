import Lean
open Lean
namespace GapsAudit

/-- Каждая строка содержит имя, признак аксиомы и ссылки из типа и тела. -/
def dumpTerms (roots : List Name) : CoreM Unit := do
  let env ← getEnv
  let f ← IO.FS.Handle.mk "v8_logs/terms/raw.txt" .write
  let mut todo := roots.toArray
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let x := todo.back!
    todo := todo.pop
    if seen.contains x then continue
    seen := seen.insert x
    let some info := env.find? x | throwError "unresolved dependency {x}"
    let isAx := match info with
      | .axiomInfo _ => true
      | _ => false
    let tt := info.type.getUsedConstants
    let vv := match info.value? true with
      | some v => v.getUsedConstants
      | none => #[]
    let more := match info with
      | .inductInfo i => i.ctors.toArray
      | .ctorInfo i => #[i.name]
      | .recInfo i => i.all.toArray
      | _ => #[]
    f.putStrLn ("NODE " ++ (Json.arr #[toJson x.toString, toJson isAx,
      toJson (tt.map Name.toString), toJson (vv.map Name.toString), toJson (more.map Name.toString)]).compress)
    for y in info.getUsedConstantsAsSet do
      if !seen.contains y then todo := todo.push y
  f.flush
end GapsAudit
