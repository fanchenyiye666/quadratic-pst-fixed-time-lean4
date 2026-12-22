/- Adapted from quadraticPST (Apache-2.0), commit 8f0e64b.
   Modified for the ternary fixed-time construction. See NOTICE.md. -/
import PST.Layer
import PST.Budgets
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! At the start of stage j, only blocks with k < j have been fixed.
The remaining row budget has unit 3^j, the remaining squared norm
has unit 9^j. The field mass relates these two descriptions. -/

namespace PST

structure Batch (f : Layer) where
  n : ℕ
  A : Fin f.n → Fin n → ℕ

def Batch.use {f : Layer} (b : Batch f) (x : Fin f.n) := ∑ y, b.A x y

def Batch.cost {f : Layer} (b : ℕ → Batch f) (x : Fin f.n) (j : ℕ) :=
  Budget.spent (fun k => (b k).use x) j

def forced (f : Layer) (P : Fin f.n → ℕ) := ∑ x, (P x % 3) * f.w x

structure History (d i : ℕ) (f : Layer) (j : ℕ) where
  b : ℕ → Batch f
  P : ℕ → Fin f.n → ℕ
  r : ℕ
  count : ∀ k < j, 531441 ≤ (b k).n ∧ (b k).n < 19*M d
  size : ∀ k < j, (b k).n * (9*i*3^k) < 531450 * (9*i*3^k) + 2 * forced f (P k)
  eligible_rem : ∀ k < j, ∀ x, P k x % 3 ≠ 0 → 27 * f.w x ≤ 9*i*3^k
  cap : ∀ k < j, ∀ x y, (b k).A x y ≤ 26
  col : ∀ k < j, ∀ y, ∑ x, (b k).A x y * f.w x = 9*i*3^k
  row : ∀ x, Batch.cost b x j + P j x * 3^j = beta d i * f.w x
  norm : (∑ k ∈ Finset.range j, (b k).n * (3^k)^2) + r * (3^j)^2 = Q d i
  mass : (∑ x, P j x * f.w x) = 9*i*3^j*r
  early : ∀ k < j, ∀ x, f.e x < f.K → 3^k ≤ f.w x → 1000 * (b k).use x ≤ M d
  late : ∀ k < j, ∀ x, f.e x < f.K → f.w x < 3^k → 27*3^k ≤ beta d i * f.w x → (b k).use x ≤ 8
  top : ∀ k < j, ∀ x, f.e x = f.K → (b k).use x < 500
  eligible : ∀ k < j, ∀ x, 9*i*3^k < 9*f.w x → (b k).use x = 0

end PST
