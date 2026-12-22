import PST.Basic

namespace PST

/-- Distinct labels within each rank. This form of a width bound is
preserved by taking fibres and products without counting rank slices again. -/
def Width {V : Type*} (r : V → ℕ) (N : ℕ) : Prop :=
  ∃ label : V → ℕ, (∀ x, label x < N) ∧
    ∀ x y, r x = r y → label x = label y → x = y

theorem Width.mono {V : Type*} {r : V → ℕ} {m n : ℕ} (h : Width r m)
    (hm : m ≤ n) : Width r n := by
  obtain ⟨l, hl, inj⟩ := h
  exact ⟨l, fun x => (hl x).trans_le hm, inj⟩

theorem Width.card {V : Type*} [Fintype V] {r : V → ℕ} {n : ℕ} (h : Width r n) (k : ℕ) :
    (Finset.univ.filter fun x => r x = k).card ≤ n := by
  obtain ⟨l, hl, inj⟩ := h
  rw [← Finset.card_range n]
  exact Finset.card_le_card_of_injOn l
    (fun x _ => Finset.mem_range.mpr (hl x))
    (fun x hx y hy => inj x y ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm))

theorem Width.trivial {V : Type*} [Fintype V] (r : V → ℕ) :
    Width r (Fintype.card V) :=
  ⟨fun x => (Fintype.equivFin V x).val, fun x => (Fintype.equivFin V x).isLt,
   fun _ _ _ he => (Fintype.equivFin V).injective (Fin.ext he)⟩

theorem Width.product {X Y : Type*} [Fintype Y] {r : X → ℕ} {m : ℕ}
    (h : Width r m) (s : Y → ℕ) :
    Width (fun p : X × Y => r p.1 + s p.2) (m * Fintype.card Y) := by
  obtain ⟨l, hl, inj⟩ := h
  let L : X × Y → Fin m × Y := fun p => (⟨l p.1, hl p.1⟩, p.2)
  let e := Fintype.equivFin (Fin m × Y)
  refine ⟨fun p => (e (L p)).val, fun p => ?_, ?_⟩
  · simpa only [Fintype.card_prod, Fintype.card_fin] using (e (L p)).isLt
  · rintro ⟨x,y⟩ ⟨x',y'⟩ hr he
    have heq := e.injective (show e (L (x,y)) = e (L (x',y')) from Fin.ext he)
    obtain rfl : y = y' := congrArg Prod.snd heq
    exact Prod.ext (inj _ _ (Nat.add_right_cancel hr)
      (congrArg (fun a => a.1.val) heq)) rfl

end PST
