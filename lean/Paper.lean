import PST

/-! Public statements. Only the interface theorem uses the layer notation.
The graph theorems use the adjacency matrix and real times directly. -/

open scoped Matrix Matrix.Norms.Operator
open PST SimpleGraph

namespace Paper

/-- All input layers satisfying the multiplicity, exponent and norm bounds
are allowed. The two sums implement Dᵀ f and D g in natural numbers. -/
theorem ternary_interface (d i : ℕ) (hi : 2 ≤ i) (hd : 2*i ≤ d) (f : Layer)
    (hf : Good d (i-1) f) :
    ∃ (g : Layer) (D : Fin f.n → Fin g.n → ℕ),
      Good d i g ∧ g.K ≤ 12*d ∧
      g.n ≤ 2*f.n / 9 + 531450*g.K + 81*M d ∧
      (∀ x y, D x y ≤ 26) ∧
      (∀ y, ∑ x, D x y * f.w x = 9*i * g.w y) ∧
      (∀ x, ∑ y, D x y * g.w y = 31381059609*(d+1-i)*f.w x) := by
  obtain ⟨g, hg, ⟨D, cap, col, row⟩, size⟩ := PST.extension d i hi hd f hf
  exact ⟨g, D, hg, hg.height (by omega) hd, size, cap, col, row⟩

/-- Prescribed time and phase. The constant is independent of d. -/
theorem fixed_time (d : ℕ) (hd : 2 ≤ d) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj) (u v : V),
      Fintype.card V ≤ (1 + 212 * (3^15)^2) * d^2 ∧
      G.Connected ∧ G.dist u v = d ∧
      (NormedSpace.exp ℂ ((-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) •
        G.adjMatrix ℂ)).mulVec (Pi.single u 1) =
          (-Complex.I)^d • (Pi.single v 1 : V → ℂ) := by
  obtain ⟨V, _, _, G, _, u, v, hn, hc, hdist, ht⟩ := fixed_family d hd
  refine ⟨V, inferInstance, inferInstance, G, inferInstance, u, v, hn, hc, hdist, ?_⟩
  rw [← wave_eq]
  exact ht

/-- Proposition P with an explicit unit-modulus phase witness. -/
theorem proposition_P :
    ∃ C : ℕ, ∀ d : ℕ, 2 ≤ d →
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
        (G : SimpleGraph V) (_ : DecidableRel G.Adj) (u v : V) (γ : ℂ),
        Fintype.card V ≤ C*d^2 ∧ G.Connected ∧ G.dist u v = d ∧ ‖γ‖ = 1 ∧
        (NormedSpace.exp ℂ ((-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) •
          G.adjMatrix ℂ)).mulVec (Pi.single u 1) = γ • (Pi.single v 1 : V → ℂ) := by
  refine ⟨1 + 212 * (3^15)^2, fun d hd => ?_⟩
  obtain ⟨V, _, _, G, _, u, v, hn, hc, hdist, ht⟩ := fixed_time d hd
  exact ⟨V, inferInstance, inferInstance, G, inferInstance, u, v, (-Complex.I)^d,
    hn, hc, hdist, by simp [norm_pow], ht⟩

/-- The same time is the first positive transfer time in the whole graph.
The source, target and unit phase at an earlier time are all unrestricted. -/
theorem first_time (d : ℕ) (hd : 2 ≤ d) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj) (u v : V),
      Fintype.card V ≤ (2 + 424 * (3^15)^2) * d^2 ∧
      G.Connected ∧ G.dist u v = d ∧ 0 < Real.pi / 2 ∧ ‖(-Complex.I)^d‖ = 1 ∧
      (NormedSpace.exp ℂ ((-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) •
        G.adjMatrix ℂ)).mulVec (Pi.single u 1) =
          (-Complex.I)^d • (Pi.single v 1 : V → ℂ) ∧
      ∀ t : ℝ, 0 < t → t < Real.pi / 2 → ∀ (x y : V) (γ : ℂ), ‖γ‖ = 1 →
        (NormedSpace.exp ℂ ((-Complex.I * (t : ℂ)) •
          G.adjMatrix ℂ)).mulVec (Pi.single x 1) ≠ γ • (Pi.single y 1 : V → ℂ) := by
  obtain ⟨V, _, _, G, _, u, v, hn, hc, hdist, ht, hno⟩ := first_family d hd
  refine ⟨V, inferInstance, inferInstance, G, inferInstance, u, v,
    hn, hc, hdist, half_pos Real.pi_pos, by simp [norm_pow], ?_, ?_⟩
  · rw [← wave_eq]
    exact ht
  · intro t hpos hlt x y γ hγ
    rw [← wave_eq]
    exact hno t hpos hlt x y γ (by intro h; simp [h] at hγ)

end Paper
