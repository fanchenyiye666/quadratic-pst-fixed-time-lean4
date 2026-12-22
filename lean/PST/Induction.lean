/- Adapted from quadraticPST (Apache-2.0), commit 8f0e64b.
   Modified for the ternary fixed-time construction. See NOTICE.md. -/
import PST.Flatten
import PST.Pay
import PST.Make
import PST.Join
import PST.Request
import PST.Scale

/-! The dependency order is residue_bound, make_request, pay, carry_mass.
The row residue is modulo 3 while the column residue is modulo 9.
The recursion starts from the original layer at stage zero. -/

namespace PST
open Finset

variable {d i j : ℕ} {f : Layer}

theorem start_history (hi : 2 ≤ i) (hf : Good d (i-1) f) :
    Nonempty (History d i f 0) := by
  refine ⟨{ b := fun _ => ⟨0, fun _ _ => 0⟩
            P := fun _ x => beta d i * f.w x
            r := Q d i
            count := by simp
            size := by simp
            eligible_rem := by simp
            cap := by simp
            col := by simp
            row := by simp [Batch.cost, Budget.spent]
            norm := by simp
            mass := ?_
            early := by simp
            late := by simp
            top := by simp
            eligible := by simp }⟩
  simp only [pow_zero, mul_one, mul_assoc (beta d i), ← sq, ← mul_sum, hf.norm]
  exact (Q_step d i (by omega)).symm

theorem cost_zero (b : ℕ → Batch f) (x : Fin f.n)
    (h : ∀ k < j, (b k).use x = 0) : Batch.cost b x j = 0 := by
  rw [Batch.cost_sum]
  exact sum_eq_zero fun k hk => by rw [h k (mem_range.mp hk), zero_mul]

theorem History.residue_bound (s : History d i f j) (hi : 2 ≤ i)
    (x : Fin f.n) (ho : s.P j x % 3 ≠ 0) : 27 * f.w x ≤ 9*i*3^j := by
  by_contra! h
  have hzero : Batch.cost s.b x j = 0 := by
    apply cost_zero
    intro k hk
    apply s.eligible k hk x
    have hh := Nat.mul_le_mul_left (9*i)
      (Nat.pow_le_pow_right (by decide : 0 < 3) (show k + 1 ≤ j by omega))
    rw [pow_succ, ← mul_assoc] at hh
    omega
  have hrow := s.row x
  rw [hzero, zero_add] at hrow
  have hw : 3^j ≤ f.w x := by
    by_contra! hlt
    have e : f.e x < j := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp hlt
    have hl := Nat.pow_le_pow_right (by decide : 0 < 3) (show f.e x + 1 ≤ j from e)
    rw [pow_succ] at hl
    have := Nat.mul_le_mul_right (3^j) (show 18 ≤ 9*i by omega)
    unfold Layer.w at h
    omega
  have hle := (Nat.pow_le_pow_iff_right (show 1 < 3 by decide)).mp hw
  obtain ⟨k, hke⟩ := pow_dvd_pow 3 hle
  have eqw : f.w x = 3^j * k := hke
  rw [eqw, mul_left_comm, mul_comm (3^j)] at hrow
  have he := Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide : 0 < 3)) hrow
  rw [he, beta, mul_assoc] at ho
  omega

theorem carry_mass {a : Batch f} {s : History d i f j}
    (hi : 2 ≤ i) (ha : Request s a) (hp : ∀ x, a.use x ≤ s.P j x) :
    ∃ (p : Fin f.n → ℕ) (r : ℕ), (∀ x, s.P j x = a.use x + 3*p x) ∧
      s.r = a.n + 9*r ∧ (∑ x, p x * f.w x) = 9*i*3^(j+1)*r := by
  let p := fun x => (s.P j x - a.use x) / 3
  have hr (x) : s.P j x = a.use x + 3*p x := by
    have := hp x
    have := ha.sameRem x
    unfold p
    omega
  have hc : (∑ x, a.use x * f.w x) = a.n * (9*i*3^j) := by
    simp only [Batch.use, sum_mul]
    rw [sum_comm]
    simp [ha.col]
  have hm := s.mass
  conv_lhs at hm => arg 2; ext x; rw [hr x, add_mul, mul_assoc]
  rw [sum_add_distrib, ← mul_sum, hc] at hm
  have hL : 0 < 9*i*3^j := by positivity
  have hn : a.n ≤ s.r := by
    apply Nat.le_of_mul_le_mul_left _ hL
    rw [mul_comm _ a.n, ← hm]
    omega
  have hcng : a.n % 9 = s.r % 9 := by
    rw [ha.number]
    exact (Budget.boxes_spec hL).2.1
  let r := (s.r - a.n)/9
  have he : s.r = a.n + 9*r := by unfold r; omega
  refine ⟨p, r, hr, he, ?_⟩
  rw [he] at hm
  rw [pow_succ]
  linarith only [hm]

theorem next_history {H : ℕ} (hi : 2 ≤ i) (hd : 2*i ≤ d) (hf : Good d (i-1) f)
    (hH : f.K < H) (hh : 59049*(9*i*3^H) ≤ M d*3^f.K)
    (hp : 59049*3^H ≤ beta d i*3^f.K)
    (hj : j < H) (s : History d i f j) : Nonempty (History d i f (j+1)) := by
  have par := s.residue_bound hi
  have ht := forced_bounds hi hd hf par
  have hL : 0 < 9*i*3^j := by positivity
  have hu := Budget.boxes_lt (residue := s.r) (by unfold M; omega) hL ht.1
  obtain ⟨a, ha⟩ := make_request hf hi hd hH hh hj s par hu ht.2
  obtain ⟨p, r, he, hr, hm⟩ := carry_mass hi ha (pay s ha hf hd hj hp)
  let b := Function.update s.b j a
  let P := Function.update s.P (j+1) p
  have bs (k) (hk : k < j) : b k = s.b k := Function.update_of_ne hk.ne _ _
  have ps (k) (hk : k ≤ j) : P k = s.P k := Function.update_of_ne (by omega) _ _
  have bj : b j = a := Function.update_self _ _ _
  have pj : P (j+1) = p := Function.update_self _ _ _
  have box := Budget.boxes_spec (T := forced f (s.P j)) (residue := s.r) hL
  rw [← ha.number] at box hu
  refine ⟨{ b := b, P := P, r := r, count := ?_, size := ?_, eligible_rem := ?_,
            cap := ?_, col := ?_, row := ?_, norm := ?_, mass := ?_,
            early := ?_, late := ?_, top := ?_, eligible := ?_ }⟩
  · intro k hk
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h | rfl
    · rw [bs k h]; exact s.count k h
    · rw [bj]; exact ⟨box.1, hu⟩
  · intro k hk
    rw [ps k (by omega)]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h | rfl
    · rw [bs k h]; exact s.size k h
    · rw [bj]; exact box.2.2.2
  · intro k hk
    rw [ps k (by omega)]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h | rfl
    · exact s.eligible_rem k h
    · exact par
  · intro k hk
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h | rfl
    · rw [bs k h]; exact s.cap k h
    · rw [bj]; exact ha.cap
  · intro k hk
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h | rfl
    · rw [bs k h]; exact s.col k h
    · rw [bj]; exact ha.col
  · intro x
    have eq : Batch.cost b x j = Batch.cost s.b x j := by
      rw [Batch.cost_sum, Batch.cost_sum]
      exact sum_congr rfl fun k hk => by rw [bs k (mem_range.mp hk)]
    rw [Batch.cost_sum, sum_range_succ, ← Batch.cost_sum]
    rw [eq, bj, pj, ← s.row x, he, pow_succ]
    ring
  · have eq : (∑ k ∈ range j, (b k).n * (3^k)^2) =
        ∑ k ∈ range j, (s.b k).n * (3^k)^2 :=
      sum_congr rfl fun k hk => by rw [bs k (mem_range.mp hk)]
    rw [sum_range_succ, eq, bj, ← s.norm, hr, pow_succ]
    ring
  · rw [pj]; exact hm
  · intro k hk
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h | rfl
    · rw [bs k h]; exact s.early k h
    · rw [bj]; exact ha.early
  · intro k hk
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h | rfl
    · rw [bs k h]; exact s.late k h
    · rw [bj]; exact ha.late
  · intro k hk
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h | rfl
    · rw [bs k h]; exact s.top k h
    · rw [bj]; exact ha.top
  · intro k hk
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h | rfl
    · rw [bs k h]; exact s.eligible k h
    · rw [bj]; exact ha.eligible

theorem lower_extension : LowerExtension := by
  intro d i hi hd f hf H hH _ _ _ hh hp _
  have build (n : ℕ) (hn : n ≤ H) : Nonempty (History d i f n) := by
    induction n with
    | zero => exact start_history hi hf
    | succ n ih =>
      obtain ⟨s⟩ := ih (by omega)
      exact next_history hi hd hf hH hh hp (by omega) s
  obtain ⟨s⟩ := build H le_rfl
  exact flatten hi hd s

theorem extension : Extension := extension_of_lower lower_extension

end PST
