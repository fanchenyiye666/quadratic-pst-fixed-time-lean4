/- Adapted from quadraticPST (Apache-2.0), commit 8f0e64b.
   Modified for the ternary fixed-time construction. See NOTICE.md. -/
import PST.Lower
import PST.Exchange
import PST.Scale
import Mathlib.Logic.Equiv.Fin.Basic

/-! Bound the lower squared mass by a geometric sum, then count the
missing top columns. The row and column sums determine the residual
mass needed for the final application of Packing.top_boxes. -/

namespace PST
open Finset
namespace LowerData

variable {d i H n h : ℕ} {f : Layer} (L : LowerData d i f H)

theorem small_mass :
    (∑ j, (3 ^ L.E j)^2) ≤ 3 * M d * (3^H)^2 := by
  have hm : ∀ j ∈ univ, L.E j ∈ range H := fun j _ => mem_range.mpr (L.below j)
  have sq (k : ℕ) : ((3:ℕ)^k)^2 = 9^k := by
    rw [← pow_mul, mul_comm, pow_mul]
    rfl
  simp only [sq]
  rw [← sum_fiberwise_of_maps_to hm]
  calc
    _ ≤ ∑ k ∈ range H, 19 * M d * 9 ^ k := by
      refine sum_le_sum fun k hk => ?_
      calc
        _ = ∑ _j ∈ univ.filter (fun j => L.E j = k), 9^k := by
          refine sum_congr rfl fun j hj => ?_
          rw [(mem_filter.mp hj).2]
        _ ≤ _ := by
          simpa using Nat.mul_le_mul_right (9^k) (L.high k (mem_range.mp hk))
    _ ≤ _ := by
      rw [← mul_sum]
      have hg := Scale.geo H 9
      linarith only [congrArg (fun t => t * M d) hg, Nat.zero_le (M d),
        Nat.zero_le ((∑ k ∈ range H, 9 ^ k) * M d)]

theorem box_count (lo : 9 * M d * (3^H)^2 ≤ Q d i)
    (hi : Q d i < 81 * M d * (3^H)^2) :
    ∃ n, M d ≤ n ∧ n < 81 * M d ∧
      (∑ j, (3 ^ L.E j)^2) + n * (3^H)^2 = Q d i := by
  obtain ⟨n, hn⟩ := L.residue
  rw [mul_comm] at hn
  have h : (∑ j, (3 ^ L.E j)^2) + n * (3^H)^2 = Q d i := by
    have low := L.small_mass
    rw [mul_assoc] at low lo
    omega
  refine ⟨n, ?_, ?_, h⟩
  · apply Nat.le_of_mul_le_mul_right _ (show 0 < ((3:ℕ)^H)^2 by positivity)
    have low := L.small_mass
    rw [mul_assoc] at low lo
    omega
  · apply Nat.lt_of_mul_lt_mul_right (a := ((3:ℕ)^H)^2)
    omega

theorem remaining_mass (hf : Good d (i-1) f) (hi : 2 ≤ i)
    (defh : h * 3^f.K = 9*i*3^H)
    (count : (∑ j, (3 ^ L.E j)^2) + n * (3^H)^2 = Q d i) :
    (∑ x, L.P x * f.w x) = n*h*3^f.K := by
  have all : (∑ x, ((∑ j, L.A x j * 3 ^ L.E j) + L.P x * 3 ^ H) * f.w x)
      = 9*i * Q d i := by
    simp only [L.row, mul_assoc (beta d i), ← sq, ← mul_sum, hf.norm]
    exact (Q_step d i (by omega)).symm
  have cols : (∑ x, (∑ j, L.A x j * 3 ^ L.E j) * f.w x)
      = 9*i * ∑ j, (3 ^ L.E j)^2 := by
    simp only [sum_mul]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl (fun j _ => ?_)
    calc
      _ = (∑ x, L.A x j * f.w x) * 3 ^ L.E j := by
        rw [sum_mul]
        exact sum_congr rfl fun _ _ => Nat.mul_right_comm _ _ _
      _ = _ := by rw [L.col, sq, mul_assoc]
  simp only [add_mul, sum_add_distrib, cols] at all
  rw [← count, mul_add] at all
  have rem := Nat.add_left_cancel all
  apply Nat.eq_of_mul_eq_mul_right (show 0 < (3:ℕ)^H by positivity)
  calc
    _ = ∑ x, L.P x * 3 ^ H * f.w x := by
      rw [sum_mul]
      exact sum_congr rfl fun _ _ => Nat.mul_right_comm _ _ _
    _ = _ := by rw [rem, mul_assoc n, defh]; ring

def append (n : ℕ) : Layer :=
  ⟨L.s + n, (Sum.elim L.E (fun _ : Fin n => H)) ∘ finSumFinEquiv.symm, H⟩

theorem append_sum (n : ℕ) (φ : ℕ → ℕ) :
    (∑ j, φ ((L.append n).e j)) = (∑ j, φ (L.E j)) + n * φ H := by
  let F : Fin L.s ⊕ Fin n → ℕ := fun j => φ (Sum.elim L.E (fun _ => H) j)
  change (∑ j, F (finSumFinEquiv.symm j)) = _
  rw [Equiv.sum_comp, Fintype.sum_sum_type]
  simp [F]

theorem append_count (n k : ℕ) :
    (L.append n).count k =
    (univ.filter (fun j => L.E j = k)).card + (if H = k then n else 0) := by
  simpa [Layer.count, mul_ite] using L.append_sum n (fun a => if a = k then 1 else 0)

theorem append_good (lo : M d ≤ n) (hi : n < 81 * M d) (big : 531441 ≤ M d)
    (count : (∑ j, (3 ^ L.E j)^2) + n * (3^H)^2 = Q d i) :
    Good d i (L.append n) := by
  have top : (L.append n).count H = n := by
    rw [L.append_count]
    have empty : (univ.filter (fun j => L.E j = H)) = ∅ := by
      ext j
      simp [(L.below j).ne]
    simp [empty]
  refine ⟨(L.append_sum n (fun a => (3^a)^2)).trans count, ?_, ?_, ?_, lo.trans_eq top.symm⟩
  · intro j
    change Sum.elim L.E (fun _ : Fin n => H) (finSumFinEquiv.symm j) ≤ H
    cases finSumFinEquiv.symm j with
    | inl x => exact (L.below x).le
    | inr x => exact le_refl H
  · intro k hk
    rcases lt_or_eq_of_le (show k ≤ H from hk) with lt | rfl
    · rw [append_count, if_neg lt.ne', add_zero]
      exact L.low k lt
    · rw [top]
      exact big.trans lo
  · intro k hk
    rcases lt_or_eq_of_le (show k ≤ H from hk) with lt | rfl
    · rw [append_count, if_neg lt.ne', add_zero]
      exact (L.high k lt).trans (Nat.mul_le_mul_right _ (by decide))
    · rw [top]
      exact hi.le

theorem append_block (Y : Fin n → Fin f.n → ℕ)
    (mass : ∀ a, (∑ x, Y a x * f.w x) = 9 * i * 3 ^ H)
    (cap : ∀ a x, Y a x ≤ 26) (spent : ∀ x, ∑ a, Y a x = L.P x) :
    Block d i f (L.append n) := by
  let Z := fun x => Sum.elim (L.A x) (fun a => Y a x)
  let E := Sum.elim L.E (fun _ : Fin n => H)
  refine ⟨fun x j => Z x (finSumFinEquiv.symm j), ?_, ?_, ?_⟩
  · intro x j
    change Z x (finSumFinEquiv.symm j) ≤ 26
    cases finSumFinEquiv.symm j with
    | inl y => exact L.cap x y
    | inr a => exact cap a x
  · intro j
    change (∑ x, Z x (finSumFinEquiv.symm j) * f.w x) =
      9*i * 3 ^ E (finSumFinEquiv.symm j)
    cases finSumFinEquiv.symm j with
    | inl y => exact L.col y
    | inr a => exact mass a
  · intro x
    let W : Fin L.s ⊕ Fin n → ℕ := fun j => Z x j * 3 ^ E j
    change (∑ j, W (finSumFinEquiv.symm j)) = _
    rw [Equiv.sum_comp, Fintype.sum_sum_type]
    simp only [W, Z, E, Sum.elim_inl, Sum.elim_inr, ← sum_mul, spent, L.row]

end LowerData

theorem extension_of_lower (lower : LowerExtension) : Extension := by
  intro d i hi hid f hf
  obtain ⟨H, h, hs⟩ := Good.scale hf hi hid
  have big : 531441 ≤ M d := by unfold M; omega
  have hp : 0 < h := lt_of_lt_of_le (by decide) hs.hlo
  have bp : 0 < (3:ℕ)^H := Nat.pow_pos (by decide)
  have hlo : 59049 * 3^f.K ≤ 9*i*3^H := by
    rw [← hs.hdef]
    exact Nat.mul_le_mul_right _ hs.hlo
  have hhi : 59049*(9*i*3^H) ≤ M d*3^f.K := by
    rw [← hs.hdef, ← mul_assoc]
    exact Nat.mul_le_mul_right _ hs.hhi
  obtain ⟨L⟩ := lower d i hi hid f hf H hs.grows hs.lower hs.upper hlo hhi hs.plo hs.phi
  obtain ⟨n, lo, up, count⟩ := L.box_count hs.lower hs.upper
  have budget : ∀ x, 3^H * L.P x ≤ beta d i * 3^f.e x := by
    intro x
    change _ ≤ beta d i * f.w x
    rw [← L.row, mul_comm]
    exact Nat.le_add_left _ _
  have large : 2 * (beta d i * 3^f.K / 3^H) < n := by
    have p := Nat.mul_le_mul_left 59049 (Nat.div_mul_le_self (beta d i * 3^f.K) (3^H))
    rw [← mul_assoc] at p
    have := Nat.le_of_mul_le_mul_right (p.trans hs.phi) bp
    omega
  have many : ∀ j < f.K, 81 ≤ (univ.filter (fun x => f.e x = j)).card :=
    fun j hj => le_trans (by decide) (hf.low j hj.le)
  have total := L.remaining_mass hf hi hs.hdef count
  obtain ⟨Y, mass, cap, spent⟩ := Packing.top_boxes f.e L.P bp hp hf.cap budget
    many L.rich total large
  refine ⟨L.append n, L.append_good lo up big count, ?_, ?_⟩
  · exact L.append_block Y (fun a => (mass a).trans hs.hdef) cap spent
  · exact Nat.add_le_add L.size up.le

end PST
