/- Adapted from quadraticPST (Apache-2.0), commit 8f0e64b.
   Modified for the ternary fixed-time construction. See NOTICE.md. -/
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Fintype.BigOperators

/-! The layer is the list of exponents, with repetitions. All arithmetic
is in ℕ. In particular the matrix in Block is entrywise nonnegative.
Here s = 3^12, M = s²d, Qᵢ = 81 (s/9)^(2i) choose(d,i). -/

namespace PST

def M (d : ℕ) := 282429536481 * d
def Q (d i : ℕ) := 81 * 59049 ^ (2*i) * d.choose i
def beta (d i : ℕ) := 31381059609 * (d + 1 - i)

structure Layer where
  n : ℕ
  e : Fin n → ℕ
  K : ℕ

def Layer.w (f : Layer) (x : Fin f.n) := 3 ^ f.e x
def Layer.count (f : Layer) (j : ℕ) := (Finset.univ.filter (fun x => f.e x = j)).card

structure Good (d i : ℕ) (f : Layer) : Prop where
  norm : (∑ x, (f.w x)^2) = Q d i
  cap : ∀ x, f.e x ≤ f.K
  low : ∀ j ≤ f.K, 531441 ≤ f.count j
  high : ∀ j ≤ f.K, f.count j ≤ 81 * M d
  top : M d ≤ f.count f.K

def Block (d i : ℕ) (f g : Layer) : Prop :=
  ∃ B : Fin f.n → Fin g.n → ℕ, (∀ x y, B x y ≤ 26) ∧
    (∀ y, ∑ x, B x y * f.w x = 9*i * g.w y) ∧
    (∀ x, ∑ y, B x y * g.w y = beta d i * f.w x)

def Extension : Prop :=
  ∀ (d i : ℕ), 2 ≤ i → 2*i ≤ d → ∀ f : Layer, Good d (i-1) f →
    ∃ g : Layer, Good d i g ∧ Block d i f g ∧
      g.n ≤ (2*f.n) / 9 + 531450 * g.K + 81 * M d

end PST
