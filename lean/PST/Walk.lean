import PST.Dynamics
import Mathlib.Combinatorics.SimpleGraph.Prod

/-! The evolution factors for arbitrary Cartesian products, even if the
two factors have different scales or no given certificates. -/
open scoped Matrix Matrix.Norms.Operator
open SimpleGraph

noncomputable section
namespace PST

theorem box_distance {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (hg : G.Connected) (hh : H.Connected)
    (u v : V) (a b : W) :
    (G □ H).dist (u,a) (v,b) = G.dist u v + H.dist a b := by
  unfold SimpleGraph.dist
  rw [edist_boxProd]
  exact ENat.toNat_add (edist_ne_top_iff_reachable.mpr (hg u v))
    (edist_ne_top_iff_reachable.mpr (hh a b))

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj]

def wave (u : V) (z : ℂ) : V → ℂ :=
  NormedSpace.exp ℂ (z • ((-Complex.I) • G.adjMatrix ℂ)) *ᵥ Pi.single u 1

theorem wave_eq (u : V) (z : ℂ) :
    wave G u z =
      NormedSpace.exp ℂ ((-Complex.I * z) • G.adjMatrix ℂ) *ᵥ Pi.single u 1 := by
  rw [wave, smul_smul, mul_comm z]

@[simp] theorem wave_zero (u : V) : wave G u 0 = Pi.single u 1 := by
  rw [wave, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec]

theorem wave_deriv (u : V) (s : ℂ) (x : V) :
    HasDerivAt (fun z => wave G u z x)
      (((-Complex.I • G.adjMatrix ℂ) *ᵥ wave G u s) x) s := by
  let A := -Complex.I • G.adjMatrix ℂ
  let L : Matrix V V ℂ →L[ℂ] ℂ :=
    ⟨Matrix.entryLinearMap ℂ ℂ x u, continuous_id.matrix_elem x u⟩
  unfold wave
  rw [Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec_single_one]
  exact L.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_exp_smul_const' A s)

variable [DecidableRel (G □ H).Adj]

theorem wave_box (u : V) (a : W) (z : ℂ) (x : V) (b : W) :
    wave (G □ H) (u,a) z (x,b) = wave G u z x * wave H a z b := by
  let f (s : ℂ) (p : V × W) := wave G u s p.1 * wave H a s p.2
  have init : f 0 = Pi.single (u,a) 1 := by
    funext p
    simp [f, Pi.single_apply, Prod.ext_iff, ite_and]
    split_ifs <;> rfl
  have step (s : ℂ) (p : V × W) :
      HasDerivAt (fun r => f r p) (((-Complex.I • (G □ H).adjMatrix ℂ) *ᵥ f s) p) s := by
    convert (wave_deriv G u s p.1).fun_mul (wave_deriv H a s p.2) using 1
    simp only [f, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
      adjMatrix_mulVec_apply, neighborFinset_boxProd, Finset.sum_disjUnion,
      Finset.sum_product, Finset.sum_singleton, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  have h := solution_eq_exp (-Complex.I • (G □ H).adjMatrix ℂ) f step z
  rw [init] at h
  exact congrFun h (x,b)

end PST
