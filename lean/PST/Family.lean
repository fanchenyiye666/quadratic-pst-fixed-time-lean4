import PST.Lift

open scoped Matrix Matrix.Norms.Operator
open SimpleGraph

noncomputable section
namespace PST

def FixedAt (d n : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
    (G : SimpleGraph V) (_ : DecidableRel G.Adj) (u v : V),
    Fintype.card V ≤ n ∧ G.Connected ∧ G.dist u v = d ∧
    wave G u halfPi = (-Complex.I)^d • (Pi.single v 1 : V → ℂ)

def FirstAt (d n : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
    (G : SimpleGraph V) (_ : DecidableRel G.Adj) (u v : V),
    Fintype.card V ≤ n ∧ G.Connected ∧ G.dist u v = d ∧
    wave G u halfPi = (-Complex.I)^d • (Pi.single v 1 : V → ℂ) ∧ NoEarly G

def fixedCost : ℕ := 1 + 212 * speed^2
def firstCost : ℕ := 2 + 424 * speed^2

variable {d n : ℕ}

/-- The product uses one extra edge in the distance and two copies of the graph. -/
theorem FixedAt.lift (h : FixedAt d n) : FirstAt (d+1) (2*n) := by
  classical
  obtain ⟨V, _, _, G, _, u, v, hn, hc, hd, ht⟩ := h
  refine ⟨V × Bool, inferInstance, inferInstance, G □ bitGraph, inferInstance,
    (u,false), (v,true), ?_, hc.boxProd bit_connected, ?_,
    lift_fixed G ht, lift_noEarly G⟩
  · rw [Fintype.card_prod, Fintype.card_bool, Nat.mul_comm]
    exact Nat.mul_le_mul_left 2 hn
  · rw [box_distance G bitGraph hc bit_connected, bit_dist, hd]

theorem even_fixed {m : ℕ} (hm : 1 ≤ m) :
    FixedAt (2*m) (2 + (2*m-1) * (729 * (106 * M (2*m)))) := by
  classical
  obtain ⟨V, _, G, _, u, v, _, ⟨C, hw⟩⟩ := evenCertificate extension hm
  exact ⟨V, inferInstance, inferInstance, G, inferInstance, u, v,
    C.count (by omega) hw, C.connected, C.distance, C.fixed ⟨m, by omega⟩⟩

theorem fixed_family (d : ℕ) (hd : 2 ≤ d) : FixedAt d (fixedCost * d^2) := by
  by_cases he : d % 2 = 0
  · obtain ⟨m, hm, rfl⟩ : ∃ m : ℕ, 1 ≤ m ∧ d = 2*m := ⟨d/2, by omega, by omega⟩
    obtain ⟨V, _, _, G, _, u, v, hn, hc, hdist, ht⟩ := even_fixed hm
    refine ⟨V, inferInstance, inferInstance, G, inferInstance, u, v, hn.trans ?_, hc, hdist, ht⟩
    have le := Nat.mul_le_mul_right (729 * (106 * M (2*m))) (Nat.sub_le (2*m) 1)
    refine (Nat.add_le_add (le_refl 2) le).trans ?_
    unfold M fixedCost speed
    nlinarith
  · obtain ⟨m, hm, rfl⟩ : ∃ m : ℕ, 1 ≤ m ∧ d = 2*m+1 := ⟨d/2, by omega, by omega⟩
    obtain ⟨V, _, _, G, _, u, v, hn, hc, hdist, ht, _⟩ := (even_fixed hm).lift
    refine ⟨V, inferInstance, inferInstance, G, inferInstance, u, v, hn.trans ?_, hc, hdist, ht⟩
    have le := Nat.mul_le_mul_right (729 * (106 * M (2*m))) (Nat.sub_le (2*m) 1)
    refine (Nat.mul_le_mul_left 2 (Nat.add_le_add (le_refl 2) le)).trans ?_
    unfold M fixedCost speed
    nlinarith

/-- For d ≥ 3 lift the fixed-time family exactly once. For d = 2,
lift the single edge. Neither branch recurses on the first-time family. -/
theorem first_family (d : ℕ) (hd : 2 ≤ d) : FirstAt d (firstCost * d^2) := by
  by_cases h : d = 2
  · subst d
    have one : FixedAt 1 2 :=
      ⟨Bool, inferInstance, inferInstance, bitGraph, inferInstance, false, true,
        Fintype.card_bool.le, bit_connected, bit_dist, bit_fixed⟩
    obtain ⟨V, _, _, G, _, u, v, hn, hc, hdist, ht, hno⟩ := one.lift
    exact ⟨V, inferInstance, inferInstance, G, inferInstance, u, v,
      hn.trans (by unfold firstCost speed; norm_num), hc, hdist, ht, hno⟩
  · obtain ⟨V, _, _, G, _, u, v, hn, hc, hdist, ht, hno⟩ := (fixed_family (d-1) (by omega)).lift
    refine ⟨V, inferInstance, inferInstance, G, inferInstance, u, v, hn.trans ?_, hc,
      hdist.trans (by omega), ?_, hno⟩
    · rw [← Nat.mul_assoc, show 2 * fixedCost = firstCost by unfold fixedCost firstCost; ring]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le _ _) 2)
    · rwa [Nat.sub_add_cancel (by omega : 1 ≤ d)] at ht

end PST
