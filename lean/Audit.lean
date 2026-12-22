/- Adapted from quadraticPST (Apache-2.0), commit 8f0e64b.
   Modified to audit the fixed-time theorems. See NOTICE.md. -/
import Paper
import Lean.Util.CollectAxioms

/-!
Inspect the mathematical statements, then check the transitive axiom
dependencies of the entire project, including private declarations.
-/
#print SimpleGraph.adjMatrix
#print PST.Layer.count
#print PST.Good
#print PST.Layer.w
#print PST.M
#print PST.Q
#print PST.beta
#print PST.NoEarly
#print PST.wave
#print PST.Extension
#print PST.Block
#eval PST.speed
#eval PST.fixedCost
#eval PST.firstCost
#check PST.extension
#check Paper.ternary_interface
#check PST.Certificate.fixed
#check PST.wave_box
#check PST.lift_noEarly
#check Paper.fixed_time
#check Paper.proposition_P
#check Paper.first_time

#print axioms PST.extension
#print axioms Paper.ternary_interface
#print axioms PST.Certificate.fixed
#print axioms PST.wave_box
#print axioms PST.lift_noEarly
#print axioms Paper.fixed_time
#print axioms Paper.proposition_P
#print axioms Paper.first_time

open Lean
run_cmd do
  let env ← getEnv
  let mut roots : Array Name := #[]
  let mut count := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`PST).isPrefixOf mod || mod == `Paper then
      count := count + 1
      for ci in data.constants do
        roots := roots.push ci.name
  for key in #[`PST.extension,
      `Paper.ternary_interface,
      `PST.Certificate.fixed,
      `PST.wave_box,
      `PST.lift_noEarly,
      `Paper.fixed_time,
      `Paper.proposition_P,
      `Paper.first_time] do
    unless roots.contains key do throwError "Missing theorem {key}"
  let collectAll : Lean.CollectAxioms.M Unit := do
    for n in roots do Lean.CollectAxioms.collect n
  let (_, s) := (collectAll.run env).run {}
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for ax in s.axioms do
    unless allowed.contains ax do throwError "Unexpected axiom: {ax}"
  logInfo m!"PASS: {count} project modules; {roots.size} declaration entries. Axioms: {s.axioms}"
