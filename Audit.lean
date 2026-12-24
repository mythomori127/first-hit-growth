import GrowthProof

/-! Verify the exact statement, axiom set and reachability from the final proof. -/
open Lean

#check FirstHit.firstHit_growth_rate
#print axioms FirstHit.firstHit_growth_rate

set_option maxHeartbeats 4000000 in
run_cmd do
  let env ← getEnv
  let main := ``FirstHit.firstHit_growth_rate
  let some finalInfo := env.find? main | throwError "Missing result"
  unless finalInfo.type.isConstOf ``FirstHit.FirstHitGrowthRate do
    throwError "Unexpected result type {finalInfo.type}"
  for ax in ← collectAxioms main do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
  let mine := fun (n : Name) =>
    match env.getModuleIdxFor? n with
    | some i => (`GrowthProof).isPrefixOf env.header.moduleNames[i.toNat]!
    | none => false
  let mut seen : NameSet := {}
  let mut work := [main]
  while let name :: rest := work do
    work := rest
    if seen.contains name || !(mine name) then continue
    seen := seen.insert name
    let some ci := env.find? name | throwError "Missing declaration {name}"
    for sub in ci.getUsedConstantsAsSet do
      if mine sub && !seen.contains sub then work := sub :: work
  unless seen.contains main do throwError "Missing main module"
  let mut n : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if !(`GrowthProof).isPrefixOf mod then continue
    for ci in data.constants do
      let .thmInfo info := ci | continue
      let userName := privateToUserName info.name
      if userName.isInternal || !(`FirstHit).isPrefixOf userName then continue
      if seen.contains info.name then
        n := n + 1
      else
        logInfo m!"Check usage: {mod} {userName}"
  logInfo m!"Reached {n} named theorems in GrowthProof"
