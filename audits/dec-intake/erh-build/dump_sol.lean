import OAI.NumberTheory.ExtendedRiemannHypothesis.FormalConjectures
open Lean Elab Command Meta

def projRoot (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => let m := env.header.moduleNames[i.toNat]!; (m.getRoot == `OAI) || (m.getRoot == `ComparatorChallenges)
  | none => true

partial def collect (env : Environment) (todo : List Name) (seen : NameSet) : NameSet :=
  match todo with
  | [] => seen
  | n :: rest =>
    if seen.contains n || !projRoot env n then collect env rest seen else
    match env.find? n with
    | none => collect env rest seen
    | some ci =>
      let deps := ci.type.getUsedConstants.toList ++
        (match ci with
         | .defnInfo d => d.value.getUsedConstants.toList
         | .inductInfo i => i.ctors
         | .opaqueInfo d => d.value.getUsedConstants.toList
         | _ => [])
      collect env (deps ++ rest) (seen.insert n)

run_cmd do
  let env ← getEnv
  let roots := [`OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis, `OAI.NumberTheory.GRH.generalized_riemann_hypothesis, `OAI.NumberTheory.ERH.extended_riemann_hypothesis]
  let mut seen : NameSet := {}
  for r in roots do
    let some ci := env.find? r | throwError "missing {r}"
    IO.println s!"THEOREM {r} : {ci.type}"
    seen := collect env ci.type.getUsedConstants.toList seen
  let names := seen.toList.toArray.qsort (fun a b => a.toString < b.toString)
  for n in names do
    let some ci := env.find? n | continue
    let kind := match ci with | .defnInfo _ => "def" | .thmInfo _ => "thm" | .inductInfo _ => "ind" | .ctorInfo _ => "ctor" | .recInfo _ => "rec" | .axiomInfo _ => "AXIOM" | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot"
    let val := match ci with | .defnInfo d => toString d.value | .ctorInfo c => s!"ctor#{c.cidx} fields={c.numFields}" | .inductInfo i => s!"params={i.numParams} idx={i.numIndices} ctors={i.ctors}" | .recInfo r => s!"rules={r.rules.length}" | _ => "-"
    IO.println s!"CONST {kind} {n} lvl={ci.levelParams} : {ci.type} := {val}"
