/- Adapted from quadraticPST (Apache-2.0), commit 8f0e64b.
   Modified for the ternary fixed-time construction. See NOTICE.md. -/
import PST.Width
import PST.Slice

/-! Assemble the consecutive links on a dependent sum of the vertex
sets. The edge function is zero except across consecutive ranks. -/

namespace PST
namespace Assembly

variable {d m : ℕ} {a : ℕ → Slice}

private structure Panel (d i j : ℕ) (s t : Slice) where
  B : Fin s.n → Fin t.n → ℕ
  small : ∀ x y, B x y ≤ 27
  stars : j = 1 ∨ j = d → ∀ x y, B x y ≤ 1
  down : i+1 = j → ∀ y, ∑ x, B x y * s.w x = 531441 * j * t.w y
  up : i+1 = j → ∀ x, ∑ y, B x y * t.w y = 531441 * (d-i) * s.w x

private theorem panels (hl : ∀ i, 1 ≤ i → i ≤ d → Link d i (a (i-1)) (a i))
    (i j : Fin (d+1)) : Nonempty (Panel d i.val j.val (a i.val) (a j.val)) := by
  by_cases hij : i.val + 1 = j.val
  · have h := hl j.val (by omega) (by omega)
    rw [show j.val - 1 = i.val by omega] at h
    obtain ⟨B, hs, he, hd, hu⟩ := h
    rw [show d + 1 - j.val = d - i.val by omega] at hu
    exact ⟨B, hs, he, fun _ => hd, fun _ => hu⟩
  · exact ⟨fun _ _ => 0, fun _ _ => Nat.zero_le _, fun _ _ _ => Nat.zero_le _,
      fun h => (hij h).elim, fun h => (hij h).elim⟩

private abbrev Vert (d : ℕ) (a : ℕ → Slice) := Σ i : Fin (d + 1), Fin (a i.val).n
private abbrev Panels (d : ℕ) (a : ℕ → Slice) :=
  ∀ i j : Fin (d+1), Panel d i.val j.val (a i.val) (a j.val)

private def rank (x : Vert d a) := x.1.val
private def weight (x : Vert d a) := (a x.1.val).w x.2

private def edge (P : Panels d a) (x y : Vert d a) : ℕ :=
  if rank x + 1 = rank y then (P x.1 y.1).B x.2 y.2
  else if rank y + 1 = rank x then (P y.1 x.1).B y.2 x.2 else 0

private theorem symm (P : Panels d a) (x y : Vert d a) : edge P x y = edge P y x := by
  unfold edge
  split_ifs <;> first | rfl | omega

private theorem small (P : Panels d a) (x y : Vert d a) : edge P x y ≤ 27 := by
  unfold edge
  split_ifs
  · exact (P _ _).small _ _
  · exact (P _ _).small _ _
  · exact Nat.zero_le _

private theorem stars (P : Panels d a) (x y : Vert d a) (h : rank x = 0 ∨ rank x = d) :
    edge P x y ≤ 1 := by
  unfold edge
  have hy : rank y ≤ d := Nat.le_of_lt_succ y.1.isLt
  split_ifs with hx hy'
  · exact (P x.1 y.1).stars (Or.inl (show rank y = 1 by omega)) _ _
  · exact (P y.1 x.1).stars (Or.inr (show rank x = d by omega)) _ _
  · exact Nat.zero_le _

private theorem step (P : Panels d a) (x y : Vert d a) (h : 0 < edge P x y) :
    rank y + 1 = rank x ∨ rank x + 1 = rank y := by
  unfold edge at h
  split_ifs at h <;> omega

private theorem lower (P : Panels d a) (x : Vert d a) :
    (∑ y, edge P x y * (if rank y + 1 = rank x then weight y else 0)) =
      531441 * rank x * weight x := by
  rw [Fintype.sum_sigma]
  by_cases h : rank x = 0
  · simp [h]
  · let j : Fin (d+1) := ⟨rank x - 1, by unfold rank; omega⟩
    have hj : j.val + 1 = rank x := Nat.sub_add_cancel (by omega)
    have hk : rank x + 1 ≠ j.val := by omega
    rw [Finset.sum_eq_single j]
    · simp only [edge, rank, weight, if_pos (show j.val + 1 = x.1.val from hj),
        if_neg (show x.1.val + 1 ≠ j.val from hk)]
      exact (P j x.1).down hj x.2
    · intro k _ hkj
      have hh : k.val + 1 ≠ rank x := fun he => hkj (Fin.ext (by omega))
      apply Finset.sum_eq_zero
      intro y _
      rw [if_neg (show rank (a := a) (d := d) ⟨k,y⟩ + 1 ≠ rank x from hh), mul_zero]
    · simp

private theorem upper (P : Panels d a) (x : Vert d a) :
    (∑ y, edge P x y * (if rank x + 1 = rank y then weight y else 0)) =
      531441 * (d - rank x) * weight x := by
  rw [Fintype.sum_sigma]
  by_cases h : rank x = d
  · rw [h, Nat.sub_self, mul_zero, zero_mul]
    apply Finset.sum_eq_zero
    intro j _
    apply Finset.sum_eq_zero
    intro y _
    rw [if_neg (show d + 1 ≠ rank (a := a) (d := d) ⟨j,y⟩ from j.isLt.ne'), mul_zero]
  · let j : Fin (d+1) := ⟨rank x + 1, by unfold rank at *; omega⟩
    have hj : rank x + 1 = j.val := rfl
    rw [Finset.sum_eq_single j]
    · simp only [edge, rank, weight, if_pos (show x.1.val + 1 = j.val from hj)]
      exact (P x.1 j).up hj x.2
    · intro k _ hkj
      have hh : rank x + 1 ≠ k.val := fun he => hkj (Fin.ext he.symm)
      apply Finset.sum_eq_zero
      intro y _
      rw [if_neg (show rank x + 1 ≠ rank (a := a) (d := d) ⟨k,y⟩ from hh), mul_zero]
    · simp

private theorem unique_pole (j : Fin (d+1)) (h : a j.val = pole m) :
    ∃ z : Vert d a, rank z = j.val ∧ weight z = 531441 * 59049^m ∧
      ∀ x : Vert d a, rank x = j.val ↔ x = z := by
  have hc : (a j.val).n = 1 := congrArg Slice.n h
  let k : Fin (a j.val).n := ⟨0, by omega⟩
  have he : ∀ y, (a j.val).w y = 531441 * 59049^m := by rw [h]; exact fun _ => rfl
  refine ⟨⟨j, k⟩, rfl, he k, ?_⟩
  rintro ⟨i, p⟩
  constructor
  · intro h'
    have hij : i = j := Fin.ext h'
    subst i
    have hk : p = k := Fin.ext (by omega)
    rw [hk]
  · intro h'
    exact congrArg rank h'

private theorem size (N : ℕ) (hN : ∀ i, i ≤ d → (a i).n ≤ N) :
    Fintype.card (Vert d a) ≤ (d+1)*N := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : Fin (d+1), N := by
      apply Finset.sum_le_sum
      intro i _
      rw [Fintype.card_fin]
      exact hN i.val (Nat.le_of_lt_succ i.isLt)
    _ = _ := by simp

end Assembly

open Assembly in

theorem assemble {d m : ℕ} (hd : 2 ≤ d) (a : ℕ → Slice)
    (ha : a 0 = pole m) (hb : a d = pole m)
    (hl : ∀ i, 1 ≤ i → i ≤ d → Link d i (a (i-1)) (a i))
    (N : ℕ) (hN : ∀ i, i ≤ d → (a i).n ≤ N) :
    ∃ (V : Type) (_ : Fintype V) (A : V → V → ℕ) (u v : V),
      (∃ C : WeightedCertificate A u v d 531441, Width C.rank N) ∧ Fintype.card V ≤ (d+1)*N := by
  obtain ⟨u, hu, wu, lu⟩ := unique_pole (a := a) (d := d) ⟨0, by omega⟩ ha
  obtain ⟨v, hv, wv, rv⟩ := unique_pole (a := a) (d := d) ⟨d, by omega⟩ hb
  let P : Panels d a := fun i j => Classical.choice (panels hl i j)
  have hw : Width (rank (a := a) (d := d)) N := by
    refine ⟨fun x => x.2.val, fun x => x.2.isLt.trans_le (hN x.1.val (by omega)), ?_⟩
    rintro ⟨i,x⟩ ⟨k,y⟩ h e
    obtain rfl : i = k := Fin.ext h
    exact congrArg (Sigma.mk i) (Fin.ext e)
  refine ⟨Vert d a, inferInstance, edge P, u, v, ?_, size N hN⟩
  refine ⟨{
    rank := rank
    w := weight
    tpos := by decide
    pos := fun x => (a x.1.val).pos x.2
    bound := fun x => Nat.le_of_lt_succ x.1.isLt
    left := lu
    right := rv
    ends := wu.trans wv.symm
    step := step P
    lower := lower P
    upper := upper P
    symm := symm P
    small := small P
    stars := ?_
    dist := hd }, hw⟩
  intro x y h
  apply stars P
  exact h.imp (lu x).mpr (rv x).mpr

end PST
