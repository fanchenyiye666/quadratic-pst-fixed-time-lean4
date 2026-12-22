/- Adapted from quadraticPST (Apache-2.0), commit 8f0e64b.
   Modified for the ternary fixed-time construction. See NOTICE.md. -/
import PST.Charge
import PST.Lower
import Mathlib.Logic.Equiv.Fin.Basic

/-! Concatenate the lower batches and identify the remaining stocks at
the top exponent. The price bound controls the number of columns. -/

namespace PST

open Finset

variable {d i H : ℕ} {f : Layer}

theorem Batch.cost_sum (b : ℕ → Batch f) (x : Fin f.n) (j : ℕ) :
    Batch.cost b x j = ∑ k ∈ range j, (b k).use x * 3^k := rfl

theorem History.rich (s : History d i f H) (hd : 2*i ≤ d)
    (x : Fin f.n) (h : f.e x < f.K) (hr : 27 * 3^H ≤ beta d i * f.w x) :
    beta d i * f.w x ≤ 2 * s.P H x * 3^H := by
  have hb : M d ≤ 18 * beta d i := by unfold M beta; omega
  have hv := Budget.rich_poor (U := fun k => (s.b k).use x) (P := s.P H x)
    (w := f.w x) (j := H) hb (fun k hk => s.early k hk x h)
      (fun k hk => s.late k hk x h) ((add_comm _ _).trans (s.row x))
  rw [mul_assoc]
  exact (hv.2.1 hr).1

theorem flatten (hi : 2 ≤ i) (hd : 2*i ≤ d) (s : History d i f H) :
    Nonempty (LowerData d i f H) := by
  let I := Σ k : Fin H, Fin (s.b k).n
  let π := (Fintype.equivFin I).symm
  let E : Fin (Fintype.card I) → ℕ := fun j => (π j).1.val
  let A : Fin f.n → Fin (Fintype.card I) → ℕ :=
    fun x j => (s.b (E j)).A x (π j).2
  have reindex (φ : (k : ℕ) → Fin (s.b k).n → ℕ) :
      (∑ j, φ (E j) (π j).2) = ∑ k ∈ range H, ∑ z, φ k z := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => ∑ z, φ k z)]
    refine Eq.trans (π.sum_comp (fun p : I => φ p.1 p.2)) ?_
    exact Fintype.sum_sigma _
  have counts (k : ℕ) (hk : k < H) :
      (univ.filter fun j => E j = k).card = (s.b k).n := by
    have count := reindex (fun a _ => if a = k then 1 else 0)
    rw [card_eq_sum_ones, sum_filter, count]
    rw [sum_eq_single_of_mem k (mem_range.mpr hk)]
    · simp
    · intro a _ hne
      simp [hne]
  refine ⟨⟨Fintype.card I, E, A, s.P H, ?_, fun j => (π j).1.isLt, ?_, ?_,
    fun x j => s.cap _ (π j).1.isLt x _, fun j => s.col _ (π j).1.isLt _,
    ?_, s.rich hd, ?_⟩⟩
  · have sz : Fintype.card I = ∑ k ∈ range H, (s.b k).n := by
      simpa using reindex (fun _ _ => 1)
    rw [sz]
    exact s.price hi
  · intro k hk
    rw [counts k hk]
    exact (s.count k hk).1
  · intro k hk
    rw [counts k hk]
    exact (s.count k hk).2.le
  · intro x
    have c := reindex (fun k z => (s.b k).A x z * 3^k)
    simp only [← sum_mul] at c
    unfold A
    rw [c]
    simpa only [Batch.cost_sum, Batch.use] using s.row x
  · have m := reindex (fun k _ => (3^k)^2)
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at m
    rw [m, ← s.norm, Nat.add_sub_cancel_left]
    exact dvd_mul_left _ _

end PST
