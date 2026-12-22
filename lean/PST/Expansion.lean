/- Adapted from quadraticPST (Apache-2.0), commit 8f0e64b.
   Modified for the ternary fixed-time construction. See NOTICE.md. -/
import PST.Budgets
import PST.Layer
import Mathlib.Data.Nat.Log

/-! Choose the largest permitted denomination up to F. Expand each
remaining column capacity in units of three tokens and distribute
the digits among rows of the corresponding denomination. -/

namespace PST
open Finset

private theorem class_count (f : Layer) (j : ℕ) :
    Budget.mult f.w (3^j) = f.count j := by
  unfold Budget.mult Layer.count Layer.w
  simp only [Fintype.card_subtype, Nat.pow_right_injective (by decide : 2 ≤ 3) |>.eq_iff]

private theorem choose_denomination {u F L : ℕ} (hu : 0 < u)
    (huF : u ≤ F) (huL : 9*u ≤ L) :
    ∃ m : ℕ, u * 3^m ≤ F ∧ 9*(u*3^m) ≤ L ∧
      (u*3^m < F → L < 27*(u*3^m) ∨ F < 3*(u*3^m)) := by
  let a := min (F/u) (L/(9*u))
  have hpos : 0 < a := by
    exact Nat.lt_min.mpr ⟨Nat.div_pos huF hu, Nat.div_pos huL (by omega)⟩
  let m := Nat.log 3 a
  have h₁ : 3^m ≤ a := Nat.pow_log_le_self _ hpos.ne'
  have h₂ : a < 3^(m+1) := Nat.lt_pow_succ_log_self (by decide) _
  have h₃ := Nat.le_min.mp h₁
  have ha := (Nat.le_div_iff_mul_le hu).mp h₃.1
  have hb := (Nat.le_div_iff_mul_le (show 0 < 9*u by omega)).mp h₃.2
  refine ⟨m, ?_, ?_, ?_⟩
  · rw [Nat.mul_comm]; exact ha
  · rw [← Nat.mul_assoc, Nat.mul_comm]; exact hb
  · intro _
    rcases (show F/u < 3^(m+1) ∨ L/(9*u) < 3^(m+1) from by unfold a at h₂; omega) with h | h
    · right
      rw [Nat.div_lt_iff_lt_mul hu] at h
      rw [show 3*(u*3^m) = 3^(m+1)*u by ring]
      exact h
    · left
      rw [Nat.div_lt_iff_lt_mul (show 0 < 9*u by omega)] at h
      rw [show 27*(u*3^m) = 3^(m+1)*(9*u) by ring]
      exact h

theorem expansion {d i H j L k T residue : ℕ} {f : Layer} (hf : Good d (i-1) f)
    (hi : 2 ≤ i) (hd : 2*i ≤ d) (_hH : f.K < H) (hh : 59049*(9*i*3^H) ≤ M d*3^f.K)
    (hj : j < H) (hL : L = 9*i*3^j) (hk : k = Budget.boxes T L residue)
    (hnum : k < 19*M d) (hT : T < 243*M d*3^f.K) (R : Fin k → ℕ)
    (hR : ∀ y, R y ≤ L) (hdiv : ∀ y, 3*3^(min j f.K) ∣ R y) :
    ∃ B : Fin f.n → Fin k → ℕ, (∀ y, ∑ x, 3* B x y * f.w x = R y) ∧
      (∀ x y, B x y ≠ 0 → 3^(min j f.K) ≤ f.w x ∧ 9*f.w x ≤ L) ∧
      (∀ x y, B x y ≤ 8) ∧
      (∀ x, f.e x < f.K → 1000*(2+3*(∑ y,B x y)) ≤ M d) ∧
      (∀ x, f.e x=f.K → 2+3*(∑ y,B x y) < 500) := by
  let u := 3^(min j f.K)
  have hu : 0 < u := Nat.pow_pos (by decide)
  have huF : u ≤ 3^f.K := Nat.pow_le_pow_right (by decide) (Nat.min_le_right _ _)
  have huL : 9*u ≤ L := by
    rw [hL]
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (Nat.min_le_left _ _))
  obtain ⟨m, hmax, hcap, hlargest⟩ := choose_denomination hu huF huL
  have he : u*3^m = 3^(min j f.K + m) := (Nat.pow_add _ _ _).symm
  have S : Budget.FillSetup f.w u m (3^f.K) L (M d) T residue R := by
    refine ⟨hu, hmax, ?_, hk, hR, hdiv, ?_, ?_, ?_, by omega, ?_, hnum, hT⟩
    · intro h
      rcases hlargest h with h' | h'
      · exact h'
      · rw [he] at h h'
        have h₁ := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp h
        have h₂ := Nat.pow_le_pow_right (by decide : 0 < 3) h₁
        rw [Nat.pow_succ, Nat.mul_comm] at h₂
        omega
    · intro a ha
      rw [show u*3^a = 3^(min j f.K + a) by rw [Nat.pow_add], class_count]
      apply hf.low
      rw [he] at hmax
      have := (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp hmax
      omega
    · rw [class_count]; exact hf.top
    · unfold M; omega
    · have h₁ := Nat.pow_le_pow_right (by decide : 0 < 3) hj
      have h₂ := Nat.mul_le_mul_left (9*i) h₁
      rw [Nat.pow_succ, ← Nat.mul_assoc, ← hL] at h₂
      omega
  refine ⟨Budget.fill f.w u m R, S.exact_fill, ?_, ?_, ?_, ?_⟩
  · intro x y hn
    rcases Budget.fill_row (m := m) (f := f.w) R x hu with hz | ⟨a, ha, _, hv, _⟩
    · exact False.elim (hn (hz y))
    · rw [hv]
      exact ⟨Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)),
        Nat.le_trans (Nat.mul_le_mul_left 9
          (Nat.mul_le_mul_left u (Nat.pow_le_pow_right (by decide) ha))) hcap⟩
  · intro x y
    rcases Nat.lt_or_eq_of_le (hf.cap x) with h | h
    · have h₁ := (S.minor x ((Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mpr h)).1 y
      omega
    · have h₁ := (S.major x (by unfold Layer.w; rw [h])).1 y
      omega
  · intro x h
    exact (S.minor x ((Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mpr h)).2
  · intro x h
    exact (S.major x (by unfold Layer.w; rw [h])).2

end PST
