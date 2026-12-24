import Lean
open Lean
namespace GapsAudit

def dependencies (env : Environment) (root : Name) : CoreM Unit := do
  let mut todo := #[root]
  let mut seen : NameSet := {}
  let mut project : NameSet := {}
  let mut axs : NameSet := {}
  let mut banned : NameSet := {}
  while !todo.isEmpty do
    let x := todo.back!
    todo := todo.pop
    if seen.contains x then continue
    seen := seen.insert x
    let some info := env.find? x | throwError "unknown dependency {x}"
    if let .axiomInfo _ := info then axs := axs.insert x
    if x == `GapsVerification.RMFullDifferences || x == `GapsVerification.RMThinGeometry || x == `GapsVerification.KasamiTokuraStatement || x == `GapsVerification.KTNormalFormStatement || x == `sorryAx then
      banned := banned.insert x
    if (`GapsVerification).isPrefixOf x then project := project.insert x
    for y in info.getUsedConstantsAsSet do
      if !seen.contains y then todo := todo.push y
  IO.println s!"CLOSURE\t{root}\t{seen.toList.length}\t{project.toList}\t{axs.toList}\t{banned.toList}"
  if banned.contains `sorryAx then throwError "unverified term"
  if root == `GapsVerification.gaps_reachability || root == `GapsVerification.gaps_reachability_constant_weight then
    unless banned.isEmpty do throwError "unexpected classification dependency"

def audit (roots : List Name) : CoreM Unit := do
  let env ← getEnv
  for (name,info) in env.constants do
    if !roots.contains name then continue
    for d in info.type.getUsedConstants do
      IO.println s!"EDGE\t{name}\ttype\t{d}"
    if let some v := info.value? true then
      for d in v.getUsedConstants do
        IO.println s!"EDGE\t{name}\tvalue\t{d}"
  for root in roots do dependencies env root

end GapsAudit
