import PST.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Exact transfer from a local certificate

The two neighbour identities give the full trajectory, not just its value at
the transfer time. Differentiate a product of powers of sine and cosine and
identify the derivative with the adjacency action. To justify uniqueness
directly, differentiate the transported state exp((z-s)A) f(s).
-/

open scoped Matrix Matrix.Norms.Operator

noncomputable section
namespace PST

variable {V : Type*} [Fintype V]

/-- Matrix exponential solution formula, proved without diagonalization. -/
theorem solution_eq_exp [DecidableEq V] (A : Matrix V V ℂ) (f : ℂ → V → ℂ)
    (hf : ∀ s x, HasDerivAt (fun z => f z x) ((A *ᵥ f s) x) s) (z : ℂ) :
    NormedSpace.exp ℂ (z • A) *ᵥ f 0 = f z := by
  let M := fun s : ℂ => NormedSpace.exp ℂ ((z - s) • A)
  have hM (s : ℂ) (i j : V) :
      HasDerivAt (fun b => M b i j) (-(M s * A) i j) s := by
    let L : Matrix V V ℂ →L[ℂ] ℂ :=
      ⟨Matrix.entryLinearMap ℂ ℂ i j, continuous_id.matrix_elem i j⟩
    have h : HasDerivAt M (-(M s * A)) s := by
      have h' := (hasDerivAt_exp_smul_const A (z - s)).scomp s
        ((hasDerivAt_id' s).const_sub z)
      simpa only [neg_smul, one_smul, M, Function.comp_def] using h'
    exact L.hasFDerivAt.comp_hasDerivAt s h
  funext x
  let g := fun s : ℂ => (M s *ᵥ f s) x
  have hg (s : ℂ) : HasDerivAt g 0 s := by
    have hh := HasDerivAt.fun_sum (u := Finset.univ)
      (fun (i : V) _ => (hM s x i).fun_mul (hf s i))
    have hcancel : (∑ i : V, (-(M s * A) x i * f s i + M s x i * (A *ᵥ f s) i)) = 0 := by
      simp only [Finset.sum_add_distrib, neg_mul, Finset.sum_neg_distrib]
      change -((M s * A) *ᵥ f s) x + (M s *ᵥ (A *ᵥ f s)) x = 0
      rw [Matrix.mulVec_mulVec, neg_add_cancel]
    rw [hcancel] at hh
    exact hh
  have h := is_const_of_deriv_eq_zero (f := g) (fun s => (hg s).differentiableAt)
    (fun s => (hg s).deriv) 0 z
  simpa only [g, M, sub_zero, sub_self, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec] using h

namespace Certificate

variable {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} {d t : ℕ}
    (C : Certificate G u v d t)

/-- Rank and complementary rank are kept separate to simplify the boundary cases. -/
def profile (a b : ℕ) (X Y : ℂ) := X ^ a * Y ^ b

/-- Adjacency action on any weighted monomial in rank and complementary rank. -/
theorem adj_profile (x : V) (X Y : ℂ) :
    (G.adjMatrix ℂ *ᵥ (fun y => (C.w y : ℂ) * profile (C.rank y) (d - C.rank y) X Y)) x =
      ((t * C.rank x * C.w x : ℕ) : ℂ) * profile (C.rank x - 1) (d - C.rank x + 1) X Y +
      ((t * (d - C.rank x) * C.w x : ℕ) : ℂ) * profile (C.rank x + 1) (d - C.rank x - 1) X Y := by
  rw [SimpleGraph.adjMatrix_mulVec_apply, ← C.lower x, ← C.upper x, Nat.cast_sum, Nat.cast_sum,
      Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro y hy
  have hx := C.bound x
  rcases C.step x y ((G.mem_neighborFinset x y).mp hy) with h | h
  · rw [if_pos h, if_neg (show C.rank x + 1 ≠ C.rank y by omega),
        Nat.cast_zero, zero_mul, add_zero, show C.rank x - 1 = C.rank y by omega,
        show d - C.rank x + 1 = d - C.rank y by omega]
  · rw [if_pos h, if_neg (show C.rank y + 1 ≠ C.rank x by omega),
        Nat.cast_zero, zero_mul, zero_add, h, show d - C.rank x - 1 = d - C.rank y by omega]

/-- The candidate solution, scaled by the common endpoint weight. -/
def state (s : ℂ) (x : V) : ℂ :=
  (C.w x : ℂ) * profile (C.rank x) (d - C.rank x)
    (-Complex.I * Complex.sin (t * s)) (Complex.cos (t * s))

private theorem trig_pair (t : ℕ) (s : ℂ) :
    HasDerivAt (fun z : ℂ => -Complex.I * Complex.sin (t * z))
      ((-Complex.I) * t * Complex.cos (t * s)) s ∧
    HasDerivAt (fun z : ℂ => Complex.cos (t * z))
      ((-Complex.I) * t * (-Complex.I * Complex.sin (t * s))) s := by
  have h : HasDerivAt (fun z : ℂ => (t : ℂ) * z) t s := by
    simpa only [mul_one] using (hasDerivAt_id' s).const_mul (t : ℂ)
  constructor
  · convert h.csin.const_mul (-Complex.I) using 1
    ring
  · have e : (-Complex.I) * t * (-Complex.I * Complex.sin (t * s)) =
        -Complex.sin (t * s) * t := by
      calc
        _ = Complex.I * Complex.I * (t * Complex.sin (t * s)) := by ring
        _ = _ := by rw [Complex.I_mul_I]; ring
    rw [e]
    exact h.ccos

/-- The certificate gives the Schrödinger equation at every vertex. -/
theorem state_deriv (s : ℂ) (x : V) :
    HasDerivAt (fun z => C.state z x)
      ((((-Complex.I) • G.adjMatrix ℂ) *ᵥ C.state s) x) s := by
  obtain ⟨hs, hc⟩ := trig_pair t s
  rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  unfold state
  rw [C.adj_profile]
  unfold profile
  convert (((hs.fun_pow (C.rank x)).fun_mul (hc.fun_pow (d - C.rank x))).const_mul
    (C.w x : ℂ)) using 1
  simp only [Nat.cast_mul, pow_succ]
  ring

variable [DecidableEq V]

theorem state_zero : C.state 0 = (C.w u : ℂ) • (Pi.single u 1 : V → ℂ) := by
  funext x
  by_cases hx : x = u
  · subst x
    simp [state, profile, (C.left u).mpr rfl]
  · have h : C.rank x ≠ 0 := mt (C.left x).mp hx
    simp [state, profile, zero_pow h, Pi.single_eq_of_ne hx]

theorem state_final :
    C.state ((Real.pi / (2 * (t : ℝ)) : ℝ) : ℂ) =
      (C.w u : ℂ) • ((-Complex.I)^d • (Pi.single v 1 : V → ℂ)) := by
  have h : (t : ℂ) * ((Real.pi / (2 * (t : ℝ)) : ℝ) : ℂ) = (Real.pi : ℂ) / 2 := by
    have ht : (t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr C.tpos.ne'
    push_cast
    field_simp
  funext x
  simp only [state, profile, h, Complex.cos_pi_div_two, Complex.sin_pi_div_two, mul_one]
  by_cases hx : x = v
  · subst x
    simp [(C.right v).mpr rfl, C.ends]
  · have hne : d - C.rank x ≠ 0 := by
      have hle := C.bound x
      have hne' := mt (C.right x).mp hx
      omega
    simp [zero_pow hne, Pi.single_eq_of_ne hx]

include C in
/-- Exact perfect state transfer at time π/(2t), with the phase explicitly given. -/
theorem transfer :
    (NormedSpace.exp ℂ (((-Complex.I) * ((Real.pi / (2 * (t : ℝ)) : ℝ) : ℂ)) • G.adjMatrix ℂ)).mulVec
      (Pi.single u 1) = (-Complex.I)^d • (Pi.single v 1 : V → ℂ) := by
  have h := solution_eq_exp ((-Complex.I) • G.adjMatrix ℂ) C.state C.state_deriv
    ((Real.pi / (2 * (t : ℝ)) : ℝ) : ℂ)
  rw [C.state_zero, C.state_final, Matrix.mulVec_smul, smul_smul,
      mul_comm _ (-Complex.I)] at h
  exact smul_right_injective (V → ℂ) (Nat.cast_ne_zero.mpr (C.pos u).ne' : (C.w u : ℂ) ≠ 0) h

end Certificate

end PST
