import PST.Upper
import PST.Induction
import PST.Walk

/-! The ternary construction has speed 3^15. At π/2 it has the desired
phase on even distances. This evaluation does not assert minimality. -/
open scoped Matrix Matrix.Norms.Operator
open SimpleGraph Finset
noncomputable section
namespace PST

def speed : ℕ := 3^15

def halfPi : ℂ := ((Real.pi / 2 : ℝ) : ℂ)

theorem speed_trig : Complex.cos (speed * halfPi) = 0 ∧
    Complex.sin (speed * halfPi) = -1 := by
  have ht : (speed : ℂ) * halfPi =
      -((Real.pi : ℂ) / 2) + (3587227 : ℕ) * (2 * (Real.pi : ℂ)) := by
    unfold speed halfPi
    push_cast
    ring
  rw [ht, Complex.cos_add_nat_mul_two_pi, Complex.sin_add_nat_mul_two_pi]
  simp

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {u v : V} {d N t : ℕ}

/-- Only the inner ranks need the full width bound. -/
theorem Certificate.count (C : Certificate G u v d t) (hd : 1 ≤ d)
    (hw : Width C.rank N) : Fintype.card V ≤ 2 + (d-1) * N := by
  classical
  let c (j : ℕ) := (univ.filter fun x => C.rank x = j).card
  have hf : ∀ x ∈ univ, C.rank x ∈ range (d+1) :=
    fun x _ => mem_range.mpr (Nat.lt_succ_of_le (C.bound x))
  have card : Fintype.card V = ∑ j ∈ range (d+1), c j := by
    simpa [c] using (sum_fiberwise_of_maps_to hf (fun _ => (1 : ℕ))).symm
  have left : c 0 = 1 := by
    have hu : univ.filter (fun x => C.rank x = 0) = {u} := by ext x; simp [C.left]
    simp only [c, hu, card_singleton]
  have right : c d = 1 := by
    have hv : univ.filter (fun x => C.rank x = d) = {v} := by ext x; simp [C.right]
    simp only [c, hv, card_singleton]
  have mid : (∑ j ∈ range (d-1), c (j+1)) ≤ (d-1)*N := by
    simpa using sum_le_sum (s := range (d-1)) (fun j _ => hw.card (j+1))
  have eq : (∑ j ∈ range d, c j) = (∑ j ∈ range (d-1), c (j+1)) + c 0 := by
    simpa [Nat.sub_add_cancel hd] using sum_range_succ' c (d-1)
  rw [card, sum_range_succ, eq, left, right]
  omega

variable [DecidableEq V]

theorem Certificate.fixed_state (C : Certificate G u v d speed) (he : Even d) :
    C.state halfPi = (C.w u : ℂ) • ((-Complex.I)^d • (Pi.single v 1 : V → ℂ)) := by
  funext x
  simp only [state, profile, speed_trig.1, speed_trig.2, mul_neg_one, neg_neg]
  by_cases hx : x = v
  · subst x
    simp [(C.right v).mpr rfl, C.ends, he.neg_pow]
  · have hne : d - C.rank x ≠ 0 := by
      have := C.bound x
      have := mt (C.right x).mp hx
      omega
    simp [zero_pow hne, Pi.single_eq_of_ne hx]

theorem Certificate.fixed (C : Certificate G u v d speed) (he : Even d) :
    wave G u halfPi = (-Complex.I)^d • (Pi.single v 1 : V → ℂ) := by
  have h := solution_eq_exp ((-Complex.I) • G.adjMatrix ℂ) C.state C.state_deriv halfPi
  rw [C.state_zero, C.fixed_state he, Matrix.mulVec_smul] at h
  exact smul_right_injective (V → ℂ) (Nat.cast_ne_zero.mpr (C.pos u).ne' : (C.w u : ℂ) ≠ 0) h

end PST
