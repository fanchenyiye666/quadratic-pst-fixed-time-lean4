/- Adapted from quadraticPST (Apache-2.0), commit 8f0e64b.
   Modified for the ternary fixed-time construction. See NOTICE.md. -/
import PST.Layer
import PST.Weighted
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The rescaling factor between consecutive unreflected ranks is
s/9 = 59049. Endpoint links have multiplicity at most one. -/

namespace PST

structure Slice where
  n : ℕ
  w : Fin n → ℕ
  pos : ∀ x, 0 < w x

def pole (m : ℕ) : Slice := ⟨1, fun _ => 531441*59049^m, fun _ => by positivity⟩

def Link (d i : ℕ) (s t : Slice) : Prop :=
  ∃ B : Fin s.n → Fin t.n → ℕ,
    (∀ x y, B x y ≤ 27) ∧ (i = 1 ∨ i = d → ∀ x y, B x y ≤ 1) ∧
    (∀ y, ∑ x, B x y * s.w x = 531441 * i * t.w y) ∧
    (∀ x, ∑ y, B x y * t.w y = 531441 * (d+1-i) * s.w x)

end PST
