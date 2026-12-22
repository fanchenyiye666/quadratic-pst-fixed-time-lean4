import PST.Bit

open scoped Matrix Matrix.Norms.Operator
open SimpleGraph

noncomputable section
namespace PST

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Every pair is excluded, even if the proposed phase is any nonzero scalar. -/
def NoEarly : Prop :=
  ∀ (t : ℝ), 0 < t → t < Real.pi / 2 → ∀ (x y : V) (γ : ℂ), γ ≠ 0 →
    wave G x t ≠ γ • (Pi.single y 1 : V → ℂ)

variable [DecidableRel (G □ bitGraph).Adj]

theorem lift_noEarly : NoEarly (G □ bitGraph) := by
  rintro t ht hlt ⟨x,a⟩ ⟨y,b⟩ γ hγ h
  have off := congrFun h (y,!b)
  have on := congrFun h (y,b)
  have neq : (y,!b) ≠ (y,b) := by cases b <;> simp
  rw [wave_box, Pi.smul_apply, Pi.single_eq_of_ne neq, smul_zero] at off
  have hz := (mul_eq_zero.mp off).resolve_right (bit_nonzero ht hlt a (!b))
  rw [wave_box, hz, zero_mul, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at on
  exact hγ on.symm

theorem lift_fixed {d : ℕ} {u v : V}
    (huv : wave G u halfPi = (-Complex.I)^d • (Pi.single v 1 : V → ℂ)) :
    wave (G □ bitGraph) (u,false) halfPi =
      (-Complex.I)^(d+1) • (Pi.single (v,true) 1 : V × Bool → ℂ) := by
  funext p
  rcases p with ⟨x,b⟩
  rw [wave_box, huv, bit_fixed]
  simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, Prod.mk.injEq, pow_succ]
  split_ifs <;> simp_all

end PST
