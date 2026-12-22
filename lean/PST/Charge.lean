/- Adapted from quadraticPST (Apache-2.0), commit 8f0e64b.
   Modified for the ternary fixed-time construction. See NOTICE.md. -/
import PST.Scale
import PST.Stages

/-! Sum the cost of the residue correction across stages, one row at a
time. The factor 27 in the eligibility bound accounts for the first
stage at which a nonzero residue can occur. -/

namespace PST

open Finset

theorem forced_bounds {d i j : ℕ} {f : Layer} {P : Fin f.n → ℕ} (hi : 2 ≤ i)
    (hd : 2*i ≤ d) (hf : Good d (i-1) f)
    (h : ∀ x, P x % 3 ≠ 0 → 27 * f.w x ≤ 9*i*3^j) :
    forced f P < 9*M d*(9*i*3^j) ∧ forced f P < 243*M d*3^f.K := by
  constructor
  · let L := 9*i*3^j
    have pos : 0 < L := Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
    by_cases hsmall : L < 27
    · have hnone (x) : P x % 3 = 0 := by
        by_contra hn
        have h₁ : 27 * f.w x ≤ L := h x hn
        have h₂ : 0 < f.w x := Nat.pow_pos (by decide)
        omega
      change forced f P < 9*M d*L
      have pm : 0 < M d := by unfold M; omega
      simp only [forced, hnone, zero_mul, sum_const_zero]
      exact Nat.mul_pos (by omega) pos
    have hpos : 27 ≤ L := by omega
    let k := Nat.log 3 (L/27)
    let S := univ.filter (fun x => P x % 3 ≠ 0)
    have eq : forced f P ≤ 2 * ∑ x ∈ S, f.w x := by
      unfold S forced
      rw [sum_filter, mul_sum]
      refine sum_le_sum fun x _ => ?_
      by_cases he : P x % 3 = 0
      · simp [he]
      · rw [if_pos he]
        exact Nat.mul_le_mul_right _ (by omega)
    have hmaps : ∀ x ∈ S, f.e x ∈ range (k+1) := by
      intro x hx
      apply mem_range.mpr
      apply Nat.lt_succ_of_le
      apply (Nat.le_log_iff_pow_le (by decide : 1 < 3) (by omega : L/27 ≠ 0)).mpr
      rw [Nat.le_div_iff_mul_le (by decide), mul_comm]
      exact h x (mem_filter.mp hx).2
    have hbound : forced f P ≤ 2 * (81*M d * (∑ n ∈ range (k+1), 3^n)) := by
      refine eq.trans (Nat.mul_le_mul_left 2 ?_)
      rw [← sum_fiberwise_of_maps_to hmaps, mul_sum]
      refine sum_le_sum fun n _ => ?_
      let T := S.filter (fun x => f.e x = n)
      have card : T.card ≤ 81*M d := by
        by_cases ht : T.Nonempty
        · obtain ⟨x, hx⟩ := ht
          have hk : n ≤ f.K := (mem_filter.mp hx).2 ▸ hf.cap x
          exact le_trans (card_le_card (filter_subset_filter _ (subset_univ S))) (hf.high n hk)
        · simp [not_nonempty_iff_eq_empty.mp ht]
      calc
        _ = ∑ _x ∈ T, 3^n := by
          apply sum_congr rfl
          intro x hx
          rw [Layer.w, (mem_filter.mp hx).2]
        _ = T.card * 3^n := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ card
    have hgeo := Scale.geo (k+1) 3
    rw [pow_succ] at hgeo
    have hlog : 3^k ≤ L/27 := Nat.pow_log_le_self _ (by omega)
    have hM : 0 < M d := by unfold M; omega
    change forced f P < 9 * M d * L
    linarith only [hbound, congrArg (fun z => M d * z) hgeo, hM,
      Nat.mul_le_mul_left (M d) (show 27*3^k ≤ L by omega)]
  · refine lt_of_le_of_lt ?_ hf.totalWeight
    rw [mul_sum]
    exact sum_le_sum fun x _ => by
      exact Nat.mul_le_mul_right _ (show P x % 3 ≤ 2 by omega)

theorem charge_one {w a : ℕ} (P : ℕ → ℕ) (H : ℕ)
    (legal : ∀ k < H, P k % 3 ≠ 0 → 27*w ≤ a*3^k) :
    (∑ k ∈ range H, 9 * (P k % 3 * w) * 3^(H-k)) ≤ a*3^H := by
  suffices aux : (∑ k ∈ range H, 9 * (P k % 3 * w) * 3^(H-k)) = 0 ∨
      (∑ k ∈ range H, 9 * (P k % 3 * w) * 3^(H-k)) + 27*w ≤ a*3^H by omega
  induction H with
  | zero => simp
  | succ H ih =>
    specialize ih fun k hk => legal k (by omega)
    have rescale :
        (∑ k ∈ range H, 9 * (P k % 3 * w) * 3^(H+1-k)) =
          (∑ k ∈ range H, 9 * (P k % 3 * w) * 3^(H-k)) * 3 := by
      rw [sum_mul]
      refine sum_congr rfl fun k hk => ?_
      have := mem_range.mp hk
      rw [show H+1-k = H-k+1 by omega, pow_succ, ← mul_assoc _ _ 3]
    rw [sum_range_succ, rescale, pow_succ, ← mul_assoc a, Nat.add_sub_cancel_left,
      pow_one]
    by_cases he : P H % 3 = 0
    · rw [he, zero_mul]
      omega
    · have hl := legal H (by omega) he
      have hrem := Nat.mul_le_mul_right w (show P H % 3 ≤ 2 by omega)
      omega

theorem History.price {d i H : ℕ} {f : Layer} (s : History d i f H) (hi : 2 ≤ i) :
    (∑ k ∈ range H, (s.b k).n) ≤ (2*f.n)/9 + 531450*H := by
  let L := 9*i*3^H
  have pos : 0 < L := Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
  have hrow : (∑ k ∈ range H, 9 * forced f (s.P k) * 3^(H-k)) ≤ f.n * L := by
    unfold forced
    simp_rw [mul_sum, sum_mul]
    rw [sum_comm]
    have h := sum_le_sum (s := univ) (fun x _ =>
      charge_one (w := f.w x) (a := 9*i) (fun k => s.P k x) H
        (fun k hk => s.eligible_rem k hk x))
    simpa [L] using h
  have hcol :
      (∑ k ∈ range H, 9 * (s.b k).n * L) ≤
      ∑ k ∈ range H, (9*531450*L + 2 * (9 * forced f (s.P k) * 3^(H-k))) := by
    refine sum_le_sum fun k hk => ?_
    have hk' := mem_range.mp hk
    have hL : L = 9*i*3^k * 3^(H-k) := by
      rw [mul_assoc (9*i), ← pow_add, Nat.add_sub_of_le hk'.le]
    rw [hL]
    linarith only [Nat.mul_le_mul_right (3^(H-k)) (s.size k hk').le]
  rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, ← sum_mul, ← mul_sum] at hcol
  rw [← mul_sum] at hcol
  have hh : 9 * (∑ k ∈ range H, (s.b k).n) ≤ 2*f.n + 9*531450*H := by
    apply Nat.le_of_mul_le_mul_right _ pos
    linarith only [hrow, hcol]
  omega

end PST
