import Paper

/-! Independent specification checks. The main statement below is solely in terms
of an integer distance, a finite matrix, matrix powers, and exponential entries. -/

open scoped Matrix Matrix.Norms.Operator
open SimpleGraph

namespace Review

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem counts (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) (r : ℕ) :
    (G.adjMatrix ℂ ^ r) x y ≠ 0 ↔ ∃ p : G.Walk x y, p.length = r := by
  rw [adjMatrix_pow_apply_eq_card_walk, Nat.cast_ne_zero, ← Nat.pos_iff_ne_zero,
    Fintype.card_pos_iff]
  exact ⟨fun ⟨⟨p,hp⟩⟩ => ⟨p,hp⟩, fun ⟨p,hp⟩ => ⟨⟨p,hp⟩⟩⟩

private theorem column (A : Matrix V V ℂ) (u v : V) (c : ℂ) :
    A.mulVec (Pi.single u 1) = c • (Pi.single v 1 : V → ℂ) ↔
      ∀ x, A x u = if x = v then c else 0 := by
  rw [Matrix.mulVec_single_one, funext_iff]
  apply forall_congr'
  intro x
  change A x u = _ ↔ _
  simp [Pi.single_apply]

theorem matrix_form :
    ∃ C : ℕ, 0 < C ∧ ∀ d : ℤ, 2 ≤ d →
      ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X) (A : Matrix X X ℂ) (u v : X),
        u ≠ v ∧ (Fintype.card X : ℤ) ≤ (C : ℤ) * d^2 ∧
        (∀ x, A x x = 0) ∧ (∀ x y, A x y = A y x) ∧
        (∀ x y, A x y = 0 ∨ A x y = 1) ∧
        (∀ x y, ∃ n : ℕ, (A^n) x y ≠ 0) ∧
        (A^d.toNat) u v ≠ 0 ∧ (∀ n : ℕ, (n : ℤ) < d → (A^n) u v = 0) ∧
        0 < Real.pi / 2 ∧ ‖(-Complex.I)^d.toNat‖ = 1 ∧
        (∀ x, NormedSpace.exp ℂ ((-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) • A) x u =
          if x = v then (-Complex.I)^d.toNat else 0) ∧
        ∀ t : ℝ, 0 < t → t < Real.pi / 2 → ∀ (x y : X) (c : ℂ), ‖c‖ = 1 →
          ∃ z, NormedSpace.exp ℂ ((-Complex.I * (t : ℂ)) • A) z x ≠
            if z = y then c else 0 := by
  refine ⟨2 + 424 * (3^15)^2, by positivity, ?_⟩
  intro d hd
  obtain ⟨X, _, _, G, _, u, v, size, conn, dist, time, phase, hit, early⟩ :=
    Paper.first_time d.toNat (by omega)
  refine ⟨X, inferInstance, inferInstance, G.adjMatrix ℂ, u, v,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, time, phase, (column _ _ _ _).mp hit, ?_⟩
  · intro h
    subst v
    rw [SimpleGraph.dist_self] at dist
    omega
  · have size' := Int.ofNat_le.mpr size
    push_cast at size' ⊢
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ d)] at size'
    exact size'
  · intro x
    simp [SimpleGraph.adjMatrix_apply]
  · intro x y
    by_cases h : G.Adj x y
    · simp [SimpleGraph.adjMatrix_apply, h, h.symm]
    · have h' : ¬ G.Adj y x := fun a => h a.symm
      simp [SimpleGraph.adjMatrix_apply, h, h']
  · intro x y
    rw [SimpleGraph.adjMatrix_apply]
    split <;> simp
  · intro x y
    exact ⟨G.dist x y, (counts G x y _).mpr (conn.exists_walk_length_eq_dist x y)⟩
  · rw [← dist]
    exact (counts G u v _).mpr (conn.exists_walk_length_eq_dist u v)
  · intro n hn
    by_contra h
    obtain ⟨p,hp⟩ := (counts G u v n).mp h
    have := SimpleGraph.dist_le p
    omega
  · intro t h0 ht x y c hc
    exact not_forall.mp (mt (column _ x y c).mpr (early t h0 ht x y c hc))

/-- The extension lemma has an input at each admissible pair of parameters. -/
theorem inputs (d i : ℕ) (hi : 2 ≤ i) (hd : 2*i ≤ d) :
    ∃ f : PST.Layer, PST.Good d (i-1) f := by
  obtain ⟨f, _, hg, _, _⟩ := PST.chain PST.extension (d := d) (k := i-1)
    (by omega) (by omega)
  exact ⟨f (i-1), hg⟩

/-- At the first nonstar link the input can have only the unit denomination. -/
theorem unit_case (d : ℕ) (hd : 4 ≤ d) :
    ∃ f g : PST.Layer, f.K = 0 ∧ PST.Good d 1 f ∧ PST.Good d 2 g ∧ PST.Block d 2 f g := by
  have hf := PST.leaves_good (d := d) (by omega)
  obtain ⟨g, hg, block, _⟩ := PST.extension d 2 (by decide) hd _ hf
  exact ⟨_, g, rfl, hf, hg, block⟩

/-- The exponential is the sum of the usual convergent matrix series. -/
theorem series (A : Matrix V V ℂ) (t : ℝ) :
    HasSum (fun n : ℕ => ((Nat.factorial n : ℂ)⁻¹) •
      ((-Complex.I * (t : ℂ)) • A)^n)
      (NormedSpace.exp ℂ ((-Complex.I * (t : ℂ)) • A)) :=
  NormedSpace.exp_series_hasSum_exp' _

/-- The input and output are plain lists of exponents with repetitions.
No rank certificate or reachability assumption is part of the hypothesis. -/
def legal (d i n K : ℕ) (e : Fin n → ℕ) : Prop :=
  (∑ x, ((3:ℕ) ^ e x)^2) = 3^4 * (3^10)^(2*i) * d.choose i ∧
  (∀ x, e x ≤ K) ∧
  (∀ j ≤ K, 3^12 ≤ (Finset.univ.filter fun x => e x = j).card) ∧
  (∀ j ≤ K, (Finset.univ.filter fun x => e x = j).card ≤ 81*(3^24*d)) ∧
  3^24*d ≤ (Finset.univ.filter fun x => e x = K).card

theorem raw_link (d i n K : ℕ) (e : Fin n → ℕ) (hi : 2 ≤ i)
    (hd : 2*i ≤ d) (h : legal d (i-1) n K e) :
    ∃ (m H : ℕ) (f : Fin m → ℕ) (D : Fin n → Fin m → ℕ),
      legal d i m H f ∧ H ≤ 12*d ∧
      9*m ≤ 2*n + 9*((3^12+9)*H + 81*(3^24*d)) ∧
      (∀ x y, D x y ≤ 26) ∧
      (∀ y, ∑ x, D x y * 3^(e x) = 9*i * 3^(f y)) ∧
      (∀ x, ∑ y, D x y * 3^(f y) = 3^22*(d+1-i)*3^(e x)) := by
  obtain ⟨a,b,c,g,k⟩ := h
  obtain ⟨s,D,hg,bound,size,cap,col,row⟩ :=
    Paper.ternary_interface d i hi hd ⟨n,e,K⟩ ⟨a,b,c,g,k⟩
  refine ⟨s.n,s.K,s.e,D,⟨hg.norm,hg.cap,hg.low,hg.high,hg.top⟩,bound,?_,cap,col,row⟩
  change s.n ≤ 2*n/9 + 531450*s.K + 81*(282429536481*d) at size
  norm_num
  omega

#check matrix_form
#check raw_link
#print axioms raw_link
#print axioms series
#print axioms matrix_form
#print axioms inputs
#print axioms unit_case

end Review
