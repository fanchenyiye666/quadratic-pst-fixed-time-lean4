/- Adapted from quadraticPST (Apache-2.0), commit 8f0e64b.
   Modified for the ternary fixed-time construction. See NOTICE.md. -/
import PST.Request

/-! Affordability uses only earlier blocks and the current request.
No property of the next history is used in this argument. -/

namespace PST

theorem pay {d i j H : ℕ} {f : Layer} {a : Batch f} (s : History d i f j)
    (ha : Request s a) (hf : Good d (i-1) f) (hd : 2*i ≤ d) (hj : j < H)
    (hp : 59049*3^H ≤ beta d i*3^f.K) (x : Fin f.n) : a.use x ≤ s.P j x := by
  have hrow : s.P j x * 3^j + Budget.spent (fun k => (s.b k).use x) j =
      beta d i * f.w x := by
    rw [Nat.add_comm]
    exact s.row x
  have hβ : M d ≤ 18*beta d i := by unfold M beta; omega
  rcases Nat.lt_or_eq_of_le (hf.cap x) with he | he
  · by_cases hw : 3^j ≤ f.w x
    · have hs := Budget.spent_bound (U := fun k => (s.b k).use x)
        (a := 1000) (M := M d) (j := j)
        (fun k hk => s.early k hk x he ((Nat.pow_le_pow_right (by decide) hk.le).trans hw))
      have h₁ := Nat.mul_le_mul_right (3^j) (ha.early x he hw)
      have h₂ := Nat.mul_le_mul_left (M d) hw
      have h₃ := Nat.mul_le_mul_right (f.w x) hβ
      rw [Nat.mul_assoc] at h₁ h₃
      apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 3) (n := j))
      omega
    · have hlt := Nat.lt_of_not_le hw
      rcases Nat.lt_or_ge (beta d i * f.w x) (27 * 3^j) with hpoor | hr
      · exact ha.poor x he hlt hpoor
      · have h₁ := (Budget.rich_poor (U := fun k => (s.b k).use x) hβ
          (fun k hk => s.early k hk x he)
          (fun k hk => s.late k hk x he) hrow).2.1 hr
        exact (ha.late x he hlt hr).trans (Nat.le_trans (by decide : 8 ≤ 8) h₁.2)
  · rw [Layer.w, he] at hrow
    have htop := Budget.top_available (U := fun k => (s.b k).use x)
      (fun k hk => s.top k hk x he)
      ((Nat.mul_le_mul_left 59049 (Nat.pow_le_pow_right (by decide) hj.le)).trans hp) hrow
    have := ha.top x he
    omega

end PST
