/- Adapted from quadraticPST (Apache-2.0), commit 8f0e64b.
   Modified for the ternary fixed-time construction. See NOTICE.md. -/
import PST.Layer
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Choose the highest exponent by a logarithm to base 9. Bounds on the
two ratios are stated after cross multiplication. Only the column
ratio h must be integral. -/

namespace PST
namespace Scale

theorem chooseTop {m q : ℕ} (hm : 0 < m) (hq : 9*m ≤ q) :
    ∃ H : ℕ, 9*m*(3^H)^2 ≤ q ∧ q < 81*m*(3^H)^2 := by
  have hmc : 0 < 9*m := by omega
  have hpos := Nat.div_pos hq hmc
  let H := Nat.log 9 (q/(9*m))
  have lo : 9^H ≤ q/(9*m) := Nat.pow_log_le_self 9 hpos.ne'
  have hi : q/(9*m) < 9^(H+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 9) _
  rw [Nat.le_div_iff_mul_le hmc] at lo
  rw [Nat.div_lt_iff_lt_mul hmc, pow_succ] at hi
  have square_base : (3^H)^2 = (9:ℕ)^H := by
    rw [← pow_mul, mul_comm, pow_mul]
    rfl
  refine ⟨H, ?_, ?_⟩ <;> rw [square_base] <;> linarith only [lo, hi]

private theorem ratio {a b m x y : ℕ}
    (l : 81*59049^2 ≤ a*b) (r : 531441^2*(a*b) ≤ m^2)
    (h : b*x^2 ≤ 81*a*y^2) (k : a*y^2 ≤ 81*b*x^2) :
    59049*x ≤ a*y ∧ 59049*(a*y) ≤ m*x := by
  constructor
  · apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    have t := Nat.mul_le_mul_right (x^2) l
    have u := Nat.mul_le_mul_left a h
    linarith only [t, u]
  · apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    have t := Nat.mul_le_mul_right (x^2) r
    have u := Nat.mul_le_mul_left a k
    linarith only [t, u]

theorem bounds {m q R a b F B : ℕ} (hm : 0 < m)
    (hq : m*F^2 ≤ q) (hqt : q < 92*m*F^2)
    (hR : 9*m*B^2 ≤ R) (hRt : R < 81*m*B^2)
    (link : a*R = b*q) (l : 81*59049^2 ≤ a*b) (r : 531441^2*(a*b) ≤ m^2) :
    (59049*F ≤ a*B ∧ 59049*(a*B) ≤ m*F) ∧
    (59049*B ≤ b*F ∧ 59049*(b*F) ≤ m*B) := by
  have h : b*F^2 ≤ 81*a*B^2 := by
    apply Nat.le_of_mul_le_mul_left _ hm
    linarith only [Nat.mul_le_mul_left b hq, Nat.mul_le_mul_left a hRt.le, link]
  have k : a*B^2 ≤ 81*b*F^2 := by
    apply Nat.le_of_mul_le_mul_left _ hm
    linarith only [Nat.mul_le_mul_left b hqt.le, Nat.mul_le_mul_left a hR, link,
      Nat.zero_le (b*m*F^2)]
  refine ⟨ratio l r h k, ratio ?_ ?_ k h⟩ <;> rwa [mul_comm b a]

theorem geo (n r : ℕ) :
    r * (∑ k ∈ Finset.range n, r^k) + 1 =
      r^n + (∑ k ∈ Finset.range n, r^k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    linarith only [ih]

end Scale

theorem Q_one (d : ℕ) : Q d 1 = M d := by simp [Q, M]

theorem Q_step (d i : ℕ) (hi : 1 ≤ i) :
    9*i * Q d i = beta d i * Q d (i-1) := by
  cases i with
  | zero => omega
  | succ j =>
    have h := Nat.choose_succ_right_eq d j
    simp only [Q, beta, Nat.succ_sub_succ_eq_sub, Nat.sub_zero,
      mul_add, mul_one, pow_add]
    linarith only [congrArg (fun z => 59049^(2*j)*z) h]

theorem Q_le (d i : ℕ) (hi : 2*i ≤ d) : Q d i ≤ 3^(4 + 11*d) := by
  calc
    Q d i ≤ 81 * 59049^d * 3^d :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 81 (Nat.pow_le_pow_right (by decide) hi))
        ((Nat.choose_le_two_pow d i).trans (Nat.pow_le_pow_left (by decide) d))
    _ = 3^(4 + 11*d) := by
      rw [show 59049 = 3^10 by decide, show 81 = 3^4 by decide, ← pow_mul, ← pow_add,
        ← pow_add, show 4 + 10*d + d = 4 + 11*d by omega]

namespace Good

variable {d i : ℕ} {f : Layer} (h : Good d i f)
include h

theorem sum_by_level (φ : ℕ → ℕ) :
    (∑ x, φ (f.e x)) = ∑ j ∈ Finset.range (f.K + 1), f.count j * φ j := by
  have hm : ∀ x ∈ Finset.univ, f.e x ∈ Finset.range (f.K + 1) :=
    fun x _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (h.cap x))
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  calc
    _ = ∑ _x ∈ Finset.univ.filter (fun x => f.e x = j), φ j := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [(Finset.mem_filter.mp hx).2]
    _ = _ := by simp [Layer.count]

theorem lower_norm : M d * (3 ^ f.K)^2 ≤ Q d i := by
  rw [← h.norm]
  unfold Layer.w
  rw [h.sum_by_level (fun j => (3^j)^2)]
  exact (Nat.mul_le_mul_right _ h.top).trans
    (Finset.single_le_sum (fun j _ => Nat.zero_le (f.count j * (3^j)^2))
      (Finset.mem_range.mpr (Nat.lt_succ_self f.K)))

theorem height (hi : 1 ≤ i) (hid : 2*i ≤ d) : f.K ≤ 12*d := by
  have hm : 1 ≤ M d := by unfold M; omega
  have ht : 3^(2*f.K) ≤ 3^(4+11*d) := by
    rw [mul_comm 2 f.K, pow_mul]
    exact (Nat.le_mul_of_pos_left _ hm).trans (h.lower_norm.trans (Q_le d i hid))
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp ht
  omega

theorem largeM : 531441 ≤ M d := by
  have hl := h.low f.K le_rfl
  have hh := h.high f.K le_rfl
  unfold M at *
  omega

private theorem moment (r : ℕ) :
    (∑ x, r^(f.e x)) ≤ 81*M d * ∑ j ∈ Finset.range (f.K + 1), r^j := by
  rw [h.sum_by_level (fun j => r^j), Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => Nat.mul_le_mul_right _ (h.high j ?_)
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)

theorem totalWeight : 2 * (∑ x, f.w x) < 243*M d * 3^f.K := by
  have hg := Scale.geo (f.K + 1) 3
  rw [pow_succ] at hg
  unfold Layer.w
  have hpos := h.largeM
  linarith only [h.moment 3, congrArg (fun z => M d * z) hg, hpos]

theorem upper_norm : Q d i < 92*M d*(3^f.K)^2 := by
  have hg := Scale.geo (f.K + 1) 9
  rw [pow_succ] at hg
  have square_base (j : ℕ) : ((3:ℕ)^j)^2 = 9^j := by
    rw [← pow_mul, mul_comm, pow_mul]
    rfl
  rw [← h.norm]
  simp only [Layer.w, square_base]
  have hpos := h.largeM
  linarith only [h.moment 9, congrArg (fun z => M d * z) hg, hpos,
      Nat.zero_le (M d * 9^f.K)]

end Good

structure ScaleData (d i : ℕ) (f : Layer) (H h : ℕ) : Prop where
  lower : 9*M d*(3^H)^2 ≤ Q d i
  upper : Q d i < 81*M d*(3^H)^2
  grows : f.K < H
  hdef : h * 3^f.K = 9*i*3^H
  hlo : 59049 ≤ h
  hhi : 59049*h ≤ M d
  plo : 59049 * 3^H ≤ beta d i * 3^f.K
  phi : 59049*(beta d i * 3^f.K) ≤ M d * 3^H
  height : H ≤ 12*d

theorem Good.scale {d i : ℕ} {f : Layer} (hf : Good d (i-1) f)
    (hi : 2 ≤ i) (hid : 2*i ≤ d) : ∃ H h, ScaleData d i f H h := by
  have hm : 0 < M d := by unfold M; omega
  have hF : 0 < 3^f.K := Nat.pow_pos (by decide)
  have hp : 0 < M d * (3^f.K)^2 := Nat.mul_pos hm (Nat.pow_pos hF)
  have link := Q_step d i (by omega)
  have huge : 81*(9*i) < beta d i := by unfold beta; omega
  have new : 81*M d*(3^f.K)^2 < Q d i := by
    apply Nat.lt_of_mul_lt_mul_left (a := 9*i)
    linarith only [link, Nat.mul_lt_mul_of_pos_right huge hp,
      Nat.mul_le_mul_left (beta d i) hf.lower_norm]
  have hq : 9*M d ≤ Q d i := by
    have ht := Nat.le_mul_of_pos_right (M d) (Nat.pow_pos (n := 2) hF)
    linarith only [ht, new, Nat.zero_le (M d)]
  obtain ⟨H, hl, hu⟩ := Scale.chooseTop hm hq
  have grows : f.K < H := by
    by_contra! he
    have hb := Nat.pow_le_pow_right (by decide : 0 < 3) he
    exact (not_le_of_gt (new.trans hu))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb 2))
  have low : 81*59049^2 ≤ 9*i*beta d i := by
    unfold beta
    have val := Nat.mul_le_mul hi (show 2 ≤ d+1-i by omega)
    linarith only [val]
  have high : 531441^2*(9*i*beta d i) ≤ (M d)^2 := by
    unfold beta M
    have val := Nat.mul_le_mul (show i ≤ d by omega) (show d+1-i ≤ d by omega)
    linarith only [val]
  obtain ⟨⟨hh₁, hh₂⟩, hp₁, hp₂⟩ :=
    Scale.bounds hm hf.lower_norm hf.upper_norm hl hu link low high
  have hd : 3^f.K ∣ 9*i*3^H := dvd_mul_of_dvd_right (pow_dvd_pow 3 grows.le) _
  obtain ⟨h, hh⟩ := hd
  rw [mul_comm (3^f.K) h] at hh
  refine ⟨H, h, hl, hu, grows, hh.symm, ?_, ?_, hp₁, hp₂, ?_⟩
  · apply Nat.le_of_mul_le_mul_right _ hF
    rwa [← hh]
  · apply Nat.le_of_mul_le_mul_right _ hF
    rwa [mul_assoc 59049, ← hh]
  · have ht : 3^(2*H) ≤ 3^(4+11*d) := by
      rw [mul_comm 2 H, pow_mul]
      exact (Nat.le_mul_of_pos_left _ (by omega : 0 < 9*M d)).trans
        (hl.trans (Q_le d i hid))
    have := (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp ht
    omega

end PST
