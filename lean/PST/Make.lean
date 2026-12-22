/- Adapted from quadraticPST (Apache-2.0), commit 8f0e64b.
   Modified for the ternary fixed-time construction. See NOTICE.md. -/
import PST.Request
import PST.Coins
import PST.Expansion

/-! First pack the mandatory tokens and the correcting triples in A.
Fill the remaining capacity of each column with triples in B.
The one matrix A + 3B supplies all fields of Request. -/

namespace PST
open Finset

private theorem available_at {d i j : ℕ} {f : Layer} (hd : 2*i ≤ d)
    (s : History d i f j) (x : Fin f.n) (hx : f.e x < f.K) :
    (27 * 3^j ≤ beta d i * f.w x → 8 ≤ s.P j x) ∧
    (beta d i * f.w x < 27 * 3^j → s.P j x ≤ 26) := by
  have hβ : M d ≤ 18 * beta d i := by unfold M beta; omega
  have hrow := s.row x
  rw [Nat.add_comm] at hrow
  have h := Budget.rich_poor (U := fun k => (s.b k).use x) hβ
    (fun k hk => s.early k hk x hx) (fun k hk => s.late k hk x hx) hrow
  exact ⟨fun h' => (h.2.1 h').2, h.2.2⟩

private theorem rich_above {d i j : ℕ} {f : Layer} (hf : Good d (i-1) f) (hd : 2*i ≤ d)
    (s : History d i f j) (x : Fin f.n) (h : 27*3^j ≤ beta d i*f.w x) :
    Coins.RichAbove f.w (s.P j) (min j f.K) x := by
  intro p hp hp'
  have hpK := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp hp'
  have hlow := hf.low p (by omega)
  obtain ⟨z, hz⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 531441) hlow)
  have hz' := (mem_filter.mp hz).2
  have hw : f.w z = 3 ^ p := by unfold Layer.w; rw [hz']
  have hv : 27 * 3^j ≤ beta d i * f.w z :=
    h.trans (Nat.mul_le_mul_left _ (le_of_lt (hp.trans_eq hw.symm)))
  exact ⟨z, hw, (by decide : 6 ≤ 8).trans ((available_at hd s z (by omega)).1 hv)⟩

theorem make_request {d i H j : ℕ} {f : Layer} (hf : Good d (i-1) f)
    (hi : 2 ≤ i) (hd : 2*i ≤ d) (hH : f.K < H)
    (hh : 59049*(9*i*3^H) ≤ M d*3^f.K) (hj : j < H) (s : History d i f j)
    (par : ∀ x, s.P j x % 3 ≠ 0 → 27*f.w x ≤ 9*i*3^j)
    (hnum : Budget.boxes (forced f (s.P j)) (9*i*3^j) s.r < 19*M d)
    (hT : forced f (s.P j) < 243*M d*3^f.K) : ∃ a, Request s a := by
  let L := 9*i*3^j
  let u := 3^(min j f.K)
  let k := Budget.boxes (forced f (s.P j)) L s.r
  have hub : u ≤ 3^j := Nat.pow_le_pow_right (by decide) (min_le_left _ _)
  have huF : u ≤ 3^f.K := Nat.pow_le_pow_right (by decide) (min_le_right _ _)
  have hu : 0 < u := Nat.pow_pos (by decide)
  have hL9 : 9*u ≤ L := Nat.mul_le_mul (by omega) hub
  have hL : 6*u ≤ L := by omega
  have hdiv : 3*u ∣ L := by
    have div : u ∣ 3^j := pow_dvd_pow 3 (min_le_left _ _)
    exact Nat.mul_dvd_mul (by exact dvd_mul_of_dvd_left (by decide : 3 ∣ 9) i) div
  have htot : 3*u ∣ ∑ x, s.P j x * f.w x := by
    rw [s.mass]
    exact dvd_mul_of_dvd_left hdiv _
  have hspec := Budget.boxes_spec (T := forced f (s.P j)) (residue := s.r) (show 0 < L by omega)
  have hk : 0 < k := lt_of_lt_of_le (by decide : 0 < 531441) hspec.1
  have hvol : 6*u + 2 * forced f (s.P j) ≤ k * L := by
    have h := hspec.2.2.1
    unfold k
    omega
  have hpar (x) (h : s.P j x % 3 ≠ 0) : 2 * f.w x ≤ L := by
    have h' : 27 * f.w x ≤ L := par x h
    omega
  obtain ⟨A, R, hR, hA⟩ := Coins.correct_and_pack
    (fun x => ⟨f.e x, rfl⟩) hpar hk hL hdiv htot hvol
  obtain ⟨B, hB, hBpos, hBcap, hBmin, hBmax⟩ :=
    expansion hf hi hd hH hh hj (L := L) rfl (T := forced f (s.P j)) (residue := s.r)
      rfl hnum hT R (fun y => (hR y).1) (fun y => (hR y).2.1)
  let a : Batch f := ⟨k, fun x y => A x y + 3 * B x y⟩
  have use (x) : a.use x = (∑ y, A x y) + 3 * (∑ y, B x y) := by
    unfold Batch.use
    simp only [a, sum_add_distrib, mul_sum]
    rfl
  have low (x) (hx : f.w x < u) : a.use x = ∑ y, A x y := by
    have hz (y) : B x y = 0 := by
      by_contra hn
      exact not_le.mpr hx (hBpos x y hn).1
    simp [use, hz]
  have low_iff (x) (hx : f.e x < f.K) (hb : f.w x < 3^j) : f.w x < u := by
    have hxj := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp hb
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mpr (lt_min hxj hx)
  have low_bound (x) (hx : f.w x < u) : a.use x ≤ 26 := by
    rw [low x hx]
    have hxK : f.e x < f.K :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp (hx.trans_le huF)
    by_cases hr : 27*3^j ≤ beta d i*f.w x
    · exact ((hA x).2.2.2 hx (rich_above hf hd s x hr)).trans (by decide)
    exact (hA x).1.trans ((available_at hd s x hxK).2 (lt_of_not_ge hr))
  refine ⟨a, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    by_cases hx : f.w x < u
    · exact (single_le_sum_of_canonicallyOrdered (f := a.A x) (mem_univ y)).trans (low_bound x hx)
    have hle := single_le_sum_of_canonicallyOrdered (f := A x) (mem_univ y)
    rw [(hA x).2.2.1 (le_of_not_gt hx)] at hle
    change A x y + 3 * B x y ≤ 26
    have := hBcap x y
    omega
  · intro y
    change (∑ x, (A x y + 3 * B x y) * f.w x) = L
    simp only [Nat.add_mul, sum_add_distrib, hB]
    exact (hR y).2.2
  · intro x
    rw [use]
    have := (hA x).2.1
    omega
  · intro x hx hb
    rw [use, (hA x).2.2.1 (hub.trans hb)]
    have := hBmin x hx
    omega
  · intro x hx hb hr
    have hlow := low_iff x hx hb
    rw [low x hlow]
    exact (hA x).2.2.2 hlow (rich_above hf hd s x hr)
  · intro x hx hb _
    rw [low x (low_iff x hx hb)]
    exact (hA x).1
  · intro x hx
    have hxw : u ≤ f.w x := by unfold Layer.w; rwa [hx]
    rw [use, (hA x).2.2.1 hxw]
    have := hBmax x hx
    omega
  · intro x hx
    have hlt : L < 9 * f.w x := hx
    have hz (y) : B x y = 0 := by
      by_contra hn
      exact not_le.mpr hlt (hBpos x y hn).2
    have hp : s.P j x % 3 = 0 := by
      by_contra hn
      have : 27 * f.w x ≤ L := par x hn
      omega
    rw [use, (hA x).2.2.1 (show u ≤ f.w x by omega)]
    simp [hz, hp]

end PST
