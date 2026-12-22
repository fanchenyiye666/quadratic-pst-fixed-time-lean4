/- Adapted from quadraticPST (Apache-2.0), commit 8f0e64b.
   Modified for the ternary fixed-time construction. See NOTICE.md. -/
import PST.Layer

/-! The lower columns together with the stocks reserved for the top.
The residue is combined with a separate bound on the lower squared
mass in Join to avoid relying on truncated subtraction. -/

namespace PST
open Finset

structure LowerData (d i : ℕ) (f : Layer) (H : ℕ) where
  s : ℕ
  E : Fin s → ℕ
  A : Fin f.n → Fin s → ℕ
  P : Fin f.n → ℕ
  size : s ≤ (2*f.n) / 9 + 531450 * H
  below : ∀ j, E j < H
  low : ∀ k < H, 531441 ≤ (univ.filter fun j => E j = k).card
  high : ∀ k < H, (univ.filter fun j => E j = k).card ≤ 19 * M d
  cap : ∀ x j, A x j ≤ 26
  col : ∀ j, ∑ x, A x j * f.w x = 9 * i * 3 ^ E j
  row : ∀ x, (∑ j, A x j * 3 ^ E j) + P x * 3 ^ H = beta d i * f.w x
  rich : ∀ x, f.e x < f.K → 27 * 3 ^ H ≤ beta d i * f.w x →
      beta d i * f.w x ≤ 2 * P x * 3 ^ H
  residue : (3 ^ H)^2 ∣ Q d i - ∑ j, (3 ^ E j)^2

def LowerExtension : Prop :=
  ∀ (d i : ℕ), 2 ≤ i → 2*i ≤ d → ∀ f : Layer, Good d (i-1) f →
  ∀ H : ℕ, f.K < H →
    9*M d*(3^H)^2 ≤ Q d i → Q d i < 81*M d*(3^H)^2 →
    59049*3^f.K ≤ 9*i*3^H → 59049*(9*i*3^H) ≤ M d*3^f.K →
    59049*3^H ≤ beta d i*3^f.K → 59049*(beta d i*3^f.K) ≤ M d*3^H →
    Nonempty (LowerData d i f H)

end PST
