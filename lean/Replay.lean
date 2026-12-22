/- Adapted from quadraticPST (Apache-2.0), commit 8f0e64b.
   Modified to audit the fixed-time theorems. See NOTICE.md. -/
import Lean
import Lean.Replay

/-! Replay only the project against a fresh environment of its external dependencies.
This uses the same Lean kernel, with no dependency on the project's tactics. -/
open Lean

private def projectModule (m : Name) : Bool :=
  (`PST).isPrefixOf m || m == `Paper

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let src ← importModules #[{module := `Paper}] {}
  let mut imps : Array Import := #[]
  let mut cis : Std.HashMap Name ConstantInfo := {}
  let mut entries := 0
  let mut duplicates := 0
  for m in src.header.moduleNames, md in src.header.moduleData do
    if projectModule m then
      for i in md.imports do
        if !projectModule i.module && !imps.any (fun j => j.module == i.module) then
          imps := imps.push i
      for ci in md.constants do
        entries := entries + 1
        if cis.contains ci.name then
          duplicates := duplicates + 1
          IO.println s!"Repeated name {ci.name} in {m}"
        cis := cis.insert ci.name ci
  IO.println s!"Read {entries} declaration entries, {cis.size} distinct, {duplicates} repeated."
  let base ← importModules imps {}
  for (n, _) in cis do
    if base.contains n then throw <| IO.userError s!"Base already contains {n}"
  let dest ← base.replay cis
  let mut count := 0
  for (n, ci) in cis do
    if !ci.isUnsafe && !ci.isPartial then
      unless dest.contains n do throw <| IO.userError s!"Missing after replay: {n}"
      count := count + 1
    else
      throw <| IO.userError s!"Unexpected unsafe or partial constant {n}"
  for key in #[`PST.extension,
      `Paper.ternary_interface,
      `PST.Certificate.fixed,
      `PST.wave_box,
      `PST.lift_noEarly,
      `Paper.fixed_time,
      `Paper.proposition_P,
      `Paper.first_time] do
    unless dest.contains key do throw <| IO.userError s!"Missing theorem {key}"
  IO.println s!"PASS: kernel replay of {count} safe, non-partial constants against external imports."
