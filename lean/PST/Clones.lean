/- Adapted from quadraticPST (Apache-2.0), commit 8f0e64b.
   Modified for the ternary fixed-time construction. See NOTICE.md. -/
import PST.Width
import PST.Weighted
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-! Keep the endpoints single and use 729 clones at every interior vertex.
A cyclic block gives degree 27c for multiplicity c. Multiplying the
endpoint weights by 27 yields a common speed multiplier of 27. -/

namespace PST.WeightedCertificate

universe a

theorem cyclic_sum (i : ℕ) (hi : i < 729) (c : ℕ) (hc : c ≤ 729) (z : ℕ) :
    (∑ j : Fin 729, if (i + j.val) % 729 < c then z else 0) = c * z := by
  have h : (Finset.univ.filter fun j : Fin 729 => j.val < c).card = c := by
    refine Eq.trans ?_ (Finset.card_range c)
    refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
    · exact fun _ _ _ _ h' => Fin.ext h'
    · intro k hk
      have hk' := Finset.mem_range.mp hk
      exact ⟨⟨k, lt_of_lt_of_le hk' hc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'⟩, rfl⟩
  calc
    _ = ∑ j : Fin 729, if j.val < c then z else 0 :=
      Fintype.sum_equiv (Equiv.addLeft (⟨i, hi⟩ : Fin 729)) _ _ (fun _ => rfl)
    _ = _ := by rw [← Finset.sum_filter, Finset.sum_const, h, smul_eq_mul]

variable {V : Type a} [Fintype V] {M : V → V → ℕ} {u v : V} {d t : ℕ}

theorem no_end_edge (C : WeightedCertificate M u v d t) {x y : V}
    (hx : x = u ∨ x = v) (hy : y = u ∨ y = v) (hm : 0 < M x y) : False := by
  have hs := C.step x y hm
  have hu := (C.left u).mpr rfl
  have hv := (C.right v).mpr rfl
  have hd := C.dist
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> omega

variable [DecidableEq V]

private def width (u v x : V) : ℕ := if x = u ∨ x = v then 1 else 729
private def factor (u v x : V) : ℕ := if x = u ∨ x = v then 27 else 1

private abbrev Fiber (u v : V) := Σ x : V, Fin (width u v x)

private def rel (M : V → V → ℕ) (u v : V) (x y : Fiber u v) : Prop :=
  0 < M x.1 y.1 ∧ ((x.1 = u ∨ x.1 = v) ∨ (y.1 = u ∨ y.1 = v) ∨
    (x.2.val + y.2.val) % 729 < 27 * M x.1 y.1)

private instance relDec (M : V → V → ℕ) (u v : V) : DecidableRel (rel M u v) :=
  fun _ _ => by unfold rel; infer_instance

private def cloneGraph (C : WeightedCertificate M u v d t) : SimpleGraph (Fiber u v) where
  Adj := rel M u v
  symm := by
    intro x y h
    unfold rel at *
    rw [C.symm y.1 x.1, Nat.add_comm y.2.val x.2.val]
    exact ⟨h.1, or_left_comm.mp h.2⟩
  loopless := by
    intro x h
    have := C.step x.1 x.1 h.1
    omega

private instance cloneDec (C : WeightedCertificate M u v d t) :
    DecidableRel (cloneGraph C).Adj := relDec M u v

private theorem block (C : WeightedCertificate M u v d t) (x : Fiber u v) (y : V) (z : ℕ) :
    (∑ j : Fin (width u v y), if rel M u v x ⟨y, j⟩ then factor u v y * z else 0) =
      (27 * factor u v x.1) * (M x.1 y * z) := by
  by_cases hm : 0 < M x.1 y
  · by_cases hx : x.1 = u ∨ x.1 = v
    · have hy : ¬(y = u ∨ y = v) := fun hy => C.no_end_edge hx hy hm
      have hm' := C.stars x.1 y hx
      have he : M x.1 y = 1 := by omega
      simp [rel, width, factor, hx, hy, he]
    · by_cases hy : y = u ∨ y = v
      · have hm' := C.stars y x.1 hy
        rw [C.symm] at hm'
        have he : M x.1 y = 1 := by omega
        simp [rel, width, factor, hx, hy, he]
      · have hi := x.2.isLt
        simp only [width, if_neg hx] at hi
        have hc := C.small x.1 y
        simp only [rel, hm, hx, hy, true_and, false_or, factor, if_false, one_mul, mul_one]
        change (∑ j : Fin (width u v y), if (x.2.val + j.val) % 729 < 27 * M x.1 y
          then z else 0) = 27 * (M x.1 y * z)
        rw [show width u v y = 729 from if_neg hy, cyclic_sum _ hi _ (by omega), Nat.mul_assoc]
  · have he : M x.1 y = 0 := by omega
    simp [rel, he]

private theorem clone_sum (C : WeightedCertificate M u v d t) (x : Fiber u v) (z : V → ℕ) :
    (∑ y ∈ (cloneGraph C).neighborFinset x, factor u v y.1 * z y.1) =
      (27 * factor u v x.1) * ∑ y, M x.1 y * z y := by
  rw [SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter, Fintype.sum_sigma, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun y _ => C.block x y (z y))

private def first (u v x : V) : Fiber u v :=
  ⟨x, 0, by unfold width; split <;> decide⟩

omit [Fintype V] in
private theorem only_end {a : V} (ha : a = u ∨ a = v) (x : Fiber u v) :
    x.1 = a ↔ x = first u v a := by
  constructor
  · rcases x with ⟨x, j⟩
    intro hx
    change x = a at hx
    subst x
    have hj := j.isLt
    simp only [width, if_pos ha] at hj
    have hz : j = ⟨0, by unfold width; split <;> decide⟩ := by
      apply Fin.ext
      exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)
    exact congrArg (Sigma.mk a) hz
  · rintro rfl
    rfl

private def lift (C : WeightedCertificate M u v d t) :
    Certificate (cloneGraph C) (first u v u) (first u v v) d (27*t) where
  rank x := C.rank x.1
  w x := factor u v x.1 * C.w x.1
  tpos := Nat.mul_pos (by decide) C.tpos
  pos x := Nat.mul_pos (by unfold factor; split <;> decide) (C.pos x.1)
  bound x := C.bound x.1
  left x := (C.left x.1).trans (only_end (Or.inl rfl) x)
  right x := (C.right x.1).trans (only_end (Or.inr rfl) x)
  ends := by simp [first, factor, C.ends]
  step x y h := C.step x.1 y.1 h.1
  lower x := by
    have h := C.clone_sum x (fun y => if C.rank y + 1 = C.rank x.1 then C.w y else 0)
    rw [C.lower] at h
    simp only [mul_ite, mul_zero] at h
    rw [h]
    ring
  upper x := by
    have h := C.clone_sum x (fun y => if C.rank x.1 + 1 = C.rank y then C.w y else 0)
    rw [C.upper] at h
    simp only [mul_ite, mul_zero] at h
    rw [h]
    ring

private theorem size (u v : V) :
    Fintype.card (Fiber u v) ≤ 729 * Fintype.card V := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _x : V, 729 := by
      apply Finset.sum_le_sum
      intro x _
      rw [Fintype.card_fin]
      unfold width
      split <;> decide
    _ = _ := by simp [Nat.mul_comm]

omit [DecidableEq V] in

theorem realize (C : WeightedCertificate M u v d t) {N : ℕ} (hw : Width C.rank N) :
    ∃ (V' : Type a) (_ : Fintype V') (G : SimpleGraph V') (_ : DecidableRel G.Adj)
      (u' v' : V'), (∃ D : Certificate G u' v' d (27*t), Width D.rank (729*N)) ∧
        Fintype.card V' ≤ 729 * Fintype.card V := by
  classical
  refine ⟨Fiber u v, inferInstance, cloneGraph C, cloneDec C, first u v u, first u v v,
    ⟨lift C, ?_⟩, size u v⟩
  obtain ⟨l, hl, inj⟩ := hw
  have lt (x : Fiber u v) : x.2.val < 729 := by
    have hx := x.2.isLt
    unfold width at hx
    split at hx <;> omega
  refine ⟨fun x => 729 * l x.1 + x.2.val, fun x => by have := hl x.1; have := lt x; dsimp only; omega, ?_⟩
  rintro ⟨x,p⟩ ⟨y,q⟩ hr he
  have h1 : p.val < 729 := lt ⟨x,p⟩
  have h2 : q.val < 729 := lt ⟨y,q⟩
  change 729 * l x + p.val = 729 * l y + q.val at he
  obtain rfl : x = y := inj x y hr (by omega)
  exact congrArg (Sigma.mk x) (Fin.ext (by omega))

end PST.WeightedCertificate
