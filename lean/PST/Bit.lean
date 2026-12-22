import PST.Fixed

/-! A K₂ factor allows the first transfer to be located globally. -/
open scoped Matrix Matrix.Norms.Operator
open SimpleGraph

noncomputable section
namespace PST

abbrev bitGraph := completeGraph Bool

theorem bit_connected : bitGraph.Connected := connected_top

theorem bit_dist : bitGraph.dist false true = 1 :=
  dist_eq_one_iff_adj.mpr (by decide)

theorem bit_neighbors (b : Bool) : bitGraph.neighborFinset b = {!b} := by
  ext a
  rw [mem_neighborFinset, Finset.mem_singleton]
  cases a <;> cases b <;> decide

def bitState (a : Bool) (z : ℂ) (b : Bool) :=
  if b = a then Complex.cos z else -Complex.I * Complex.sin z

theorem bit_wave (a b : Bool) (z : ℂ) : wave bitGraph a z b = bitState a z b := by
  have init : bitState a 0 = Pi.single a 1 := by
    funext x
    simp [bitState, Pi.single_apply]
  have step (s : ℂ) (x : Bool) : HasDerivAt (fun r => bitState a r x)
      (((-Complex.I • bitGraph.adjMatrix ℂ) *ᵥ bitState a s) x) s := by
    rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, adjMatrix_mulVec_apply,
        bit_neighbors, Finset.sum_singleton]
    have eq : -Complex.I * (-Complex.I * Complex.sin s) = -Complex.sin s := by
      rw [← mul_assoc, neg_mul_neg, Complex.I_mul_I, neg_one_mul]
    by_cases h : x = a
    · subst x
      simp only [bitState, if_pos, Bool.not_eq_self, if_false, eq]
      exact Complex.hasDerivAt_cos s
    · have h' : (!x) = a := by cases x <;> cases a <;> simp_all
      simp only [bitState, if_neg h, if_pos h']
      exact (Complex.hasDerivAt_sin s).const_mul (-Complex.I)
  have he := solution_eq_exp (-Complex.I • bitGraph.adjMatrix ℂ) _ step z
  rw [init] at he
  exact congrFun he b

theorem bit_fixed :
    wave bitGraph false halfPi = (-Complex.I)^1 • (Pi.single true 1 : Bool → ℂ) := by
  funext x
  cases x <;> simp [bit_wave, bitState, halfPi]

theorem bit_nonzero {t : ℝ} (ht : 0 < t) (hlt : t < Real.pi / 2) (a b : Bool) :
    wave bitGraph a t b ≠ 0 := by
  rw [bit_wave, bitState]
  split
  · rw [← Complex.ofReal_cos]
    exact Complex.ofReal_ne_zero.mpr (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos], hlt⟩).ne'
  · rw [← Complex.ofReal_sin]
    exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi ht
        (by linarith [Real.pi_pos])).ne')

end PST
