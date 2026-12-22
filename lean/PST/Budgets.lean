/- Adapted from quadraticPST (Apache-2.0), commit 8f0e64b.
   Modified for the ternary fixed-time construction. See NOTICE.md. -/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Independent estimates for the lower columns. The number of columns
corrects a residue modulo 9. The fill uses groups of three allocated
cyclically within each denomination. For use below the top scale,
the entry bound is 2 + 3 · 8 = 26. -/

namespace PST.Budget
open Finset

def boxes (T L residue : Nat) : Nat :=
  let n := 531441 + (2*T + L - 1) / L
  n + (residue + 9 - n % 9) % 9

theorem boxes_spec {T L residue : Nat} (hL : 0 < L) :
    let n := boxes T L residue
    531441 ≤ n ∧ n % 9 = residue % 9 ∧ 531441 * L + 2*T ≤ n * L ∧
    n * L < 531450 * L + 2*T := by
  let q := (2*T + L - 1) / L
  let m := 531441 + q
  let a := (residue + 9 - m % 9) % 9
  have ha : a < 9 := by unfold a; omega
  have hq : 2*T ≤ q * L ∧ q * L < 2*T + L := by
    have h := Nat.div_add_mod' (2*T + L - 1) L
    have h' := Nat.mod_lt (2*T + L - 1) hL
    unfold q
    omega
  have hmul := Nat.mul_le_mul_right L (show a ≤ 8 by omega)
  change 531441 ≤ m+a ∧ (m+a) % 9 = residue % 9 ∧ 531441 * L + 2*T ≤ (m+a)*L ∧
    (m+a)*L < 531450*L + 2*T
  have hm : 531441 ≤ m := Nat.le_add_right _ _
  refine ⟨Nat.le_trans hm (Nat.le_add_right _ _), ?_, ?_, ?_⟩
  · unfold a; omega
  · unfold m; rw [Nat.add_mul, Nat.add_mul]; omega
  · unfold m; rw [Nat.add_mul, Nat.add_mul]; omega

theorem boxes_lt {M T L residue : Nat} (hM : 531450 ≤ M) (hL : 0 < L)
    (hT : T < 9*M*L) : boxes T L residue < 19*M := by
  have h := (boxes_spec (T := T) (residue := residue) hL).2.2.2
  have h₁ := Nat.mul_le_mul_right L hM
  apply Nat.lt_of_mul_lt_mul_right (a := L)
  rw [Nat.mul_assoc] at hT ⊢
  omega

def cyclic (c r s P : Nat) : Nat := (s + r + P) / c - (s + r) / c

theorem cyclic_add (c r s P Q : Nat) :
    cyclic c r s (P+Q) = cyclic c r s P + cyclic c r (s+P) Q := by
  have h₁ := Nat.div_le_div_right (show s+r ≤ s+r+P by omega) (c := c)
  have h₂ := Nat.div_le_div_right (show s+r+P ≤ s+r+P+Q by omega) (c := c)
  unfold cyclic
  rw [Nat.add_right_comm s P r, ← Nat.add_assoc]
  omega

theorem cyclic_le {c P k : Nat} (r s : Nat) (hc : 0 < c) (h : P ≤ k*c) :
    cyclic c r s P ≤ k := by
  have h₁ := Nat.div_le_div_right (Nat.add_le_add_left h (s+r)) (c := c)
  rw [Nat.add_mul_div_right _ _ hc] at h₁
  unfold cyclic
  omega

theorem entry_le_26 {c P forced : Nat} (r s : Nat) (hc : 0 < c)
    (hf : forced ≤ 2) (hP : P ≤ 8) :
    forced + 3 * cyclic c r s P ≤ 26 := by
  have h := cyclic_le (k := 8) (P := P) r s hc (by omega)
  omega

private theorem stair (c s : Nat) (hc : 0 < c) :
    (∑ r ∈ range c, (s+r) / c) = s := by
  have telescope : ∀ n a : Nat,
      (∑ r ∈ range n, (a+1+r)/c) + a / c =
        (∑ r ∈ range n, (a+r)/c) + (a+n) / c := by
    intro n a
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, sum_range_succ]
      rw [show a+1+n = a+(n+1) by omega]
      omega
  have init : ∀ n ≤ c, (∑ r ∈ range n, (0+r)/c) = 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      rw [sum_range_succ, ih (by omega)]
      simp [Nat.div_eq_of_lt (show n < c by omega)]
  induction s with
  | zero => exact init c (Nat.le_refl c)
  | succ s ih =>
    have h := telescope c s
    rw [ih, Nat.add_div_right _ hc] at h
    omega

theorem cyclic_sum {c : Nat} (s P : Nat) (hc : 0 < c) :
    (∑ r ∈ range c, cyclic c r s P) = P := by
  have telescope : ∀ n : Nat,
      (∑ r ∈ range n, cyclic c r s P) +
      (∑ r ∈ range n, (s+r)/c) =
      (∑ r ∈ range n, (s+P+r)/c) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, sum_range_succ, sum_range_succ]
      have h : cyclic c n s P + (s+n)/c = (s+P+n)/c := by
        rw [cyclic, Nat.add_right_comm s P n]
        exact Nat.sub_add_cancel (Nat.div_le_div_right (Nat.le_add_right _ _))
      omega
  have h := telescope c
  rw [stair c _ hc, stair c _ hc] at h
  omega

theorem early_usage {M c n P forced : Nat} (r s : Nat)
    (hM : 531450 ≤ M) (hc : 531441 ≤ c) (hn : n < 19*M) (hP : P ≤ 8*n)
    (hf : forced ≤ 2) :
    1000 * (forced + 3 * cyclic c r s P) ≤ M := by
  let k := (8*n + 531440) / 531441
  have h₁ : P ≤ k*531441 := by unfold k; omega
  have h₂ := Nat.le_trans h₁ (Nat.mul_le_mul_left k hc)
  have h₃ := cyclic_le r s (by omega) h₂
  unfold k at h₃
  omega

def spent (U : Nat → Nat) (j : ℕ) : ℕ := ∑ k ∈ range j, U k * 3^k

theorem spent_succ (U : Nat → Nat) (j : ℕ) :
    spent U (j+1) = spent U j + U j * 3^j := by
  rw [spent, spent, sum_range_succ]

theorem spent_bound {U : Nat → Nat} {a M j : Nat} (h : ∀ k < j, a * U k ≤ M) :
    a * spent U j ≤ M * 3^j := by
  induction j with
  | zero => simp [spent]
  | succ j ih =>
    specialize ih (fun k hk => h k (by omega))
    have h' := Nat.mul_le_mul_right (3^j) (h j (by omega))
    rw [spent_succ, Nat.mul_add, ← Nat.mul_assoc a (U j), Nat.pow_succ,
      ← Nat.mul_assoc]
    omega

theorem early_fits {U : Nat → Nat} {M β w j : Nat} (hb : 3^j ≤ w)
    (hβ : M ≤ 18*β) (h : ∀ k ≤ j, 1000 * U k ≤ M) :
    8 * spent U (j+1) ≤ β*w := by
  have h₁ := spent_bound (j := j+1) (fun k hk => h k (by omega))
  have h₂ := Nat.mul_le_mul_left M hb
  have h₃ := Nat.mul_le_mul_right w hβ
  rw [Nat.pow_succ, ← Nat.mul_assoc] at h₁
  rw [Nat.mul_assoc] at h₃
  omega

theorem top_available {U : Nat → Nat} {β F j P : Nat}
    (h : ∀ k < j, U k < 500) (hβ : 59049 * 3^j ≤ β*F)
    (hP : P * 3^j + spent U j = β*F) :
    58549 ≤ P := by
  have h₁ := spent_bound (U := U) (a := 1) (M := 500) (j := j)
    (fun k hk => show 1 * U k ≤ 500 from by have := h k hk; omega)
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (show 0 < 3 by decide) (n := j))
  omega

theorem late_charges {U : Nat → Nat} {M β w j : Nat}
    (hβ : M ≤ 18*β) (he : ∀ k < j, 3^k ≤ w → 1000 * U k ≤ M)
    (hl : ∀ k < j, w < 3^k → 27 * 3^k ≤ β*w → U k ≤ 8)
    (hr : 27 * 3^j ≤ β*w) :
    8 * spent U j ≤ β*w + 32 * 3^j := by
  induction j with
  | zero => simp [spent]
  | succ j ih =>
    by_cases hw : 3^j ≤ w
    · have h₁ := early_fits (U := U) hw hβ (fun k hk =>
        he k (by omega) (Nat.le_trans (Nat.pow_le_pow_right (by decide) hk) hw))
      omega
    · rw [Nat.pow_succ] at hr ⊢
      have hr' : 27 * 3^j ≤ β*w := by omega
      specialize ih (fun k hk => he k (by omega)) (fun k hk => hl k (by omega)) hr'
      have h₁ := Nat.mul_le_mul_right (3^j) (hl j (by omega) (by omega) hr')
      rw [spent_succ]
      omega

theorem rich_poor {U : Nat → Nat} {M β w j P : Nat}
    (hβ : M ≤ 18*β) (he : ∀ k < j, 3^k ≤ w → 1000 * U k ≤ M)
    (hl : ∀ k < j, w < 3^k → 27 * 3^k ≤ β*w → U k ≤ 8)
    (hP : P * 3^j + spent U j = β*w) :
    P * 3^j ≤ β*w ∧
    (27 * 3^j ≤ β*w → β*w ≤ 2 * (P * 3^j) ∧ 8 ≤ P) ∧
    (β*w < 27 * 3^j → P ≤ 26) := by
  have hpos := Nat.pow_pos (show 0 < 3 by decide) (n := j)
  refine ⟨by omega, ?_, ?_⟩
  · intro hr
    have h₁ := late_charges hβ he hl hr
    refine ⟨by omega, ?_⟩
    apply Nat.le_of_mul_le_mul_right _ hpos
    omega
  · intro hp
    have := Nat.lt_of_mul_lt_mul_right (show P * 3^j < 27 * 3^j by omega)
    omega

def digit (m a j : ℕ) : ℕ :=
  if j = m then a / 3^m else (a / 3^j) % 3

private theorem digits_telescoping (m a : ℕ) :
    (∑ j ∈ range m, (a / 3^j % 3) * 3^j) + (a/3^m)*3^m = a := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    have h := Nat.div_add_mod' (a / 3^m) 3
    calc
      _ = (∑ j ∈ range m, (a / 3^j % 3) * 3^j) +
          (a / 3^m / 3 * 3 + a / 3^m % 3) * 3^m := by ring
      _ = a := by rw [h, ih]

theorem digit_expansion (m a : ℕ) :
    (∑ j ∈ range (m+1), digit m a j * 3^j) = a := by
  rw [sum_range_succ, show digit m a m = a / 3^m by simp [digit]]
  refine Eq.trans ?_ (digits_telescoping m a)
  congr 1
  exact Finset.sum_congr rfl fun j hj => by
    rw [digit, if_neg (Nat.ne_of_lt (mem_range.mp hj))]

def triples (u m R j : ℕ) := digit m (R / (3*u)) j

theorem triple_expansion {u R : ℕ} (m : ℕ) (hR : 3*u ∣ R) :
    (∑ j ∈ range (m+1), triples u m R j * (3*(u*3^j))) = R := by
  calc
    _ = 3*u * (∑ j ∈ range (m+1), digit m (R / (3*u)) j * 3^j) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by unfold triples; ring
    _ = R := by rw [digit_expansion, Nat.mul_div_cancel' hR]

theorem triples_le_eight {u m R j : ℕ} (h : j = m → R < 27 * (u*3^j)) :
    triples u m R j ≤ 8 := by
  unfold triples digit
  split
  · rename_i hj
    subst j
    have h₁ := h rfl
    rw [Nat.div_div_eq_div_mul]
    have h₂ : R < 3*u*3^m*9 := by
      rw [show 3*u * 3^m * 9 = 27 * (u*3^m) by ring]
      exact h₁
    exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul h₂)
  · omega

theorem triples_volume (u m R j : ℕ) :
    triples u m R j * (3 * (u*3^j)) ≤ R := by
  unfold triples digit
  have aux : R / (3*u) / 3^j * (3 * (u*3^j)) ≤ R := by
    rw [Nat.div_div_eq_div_mul, ← Nat.mul_assoc 3 u]
    exact Nat.div_mul_le_self _ _
  split
  · rename_i h; subst j; exact aux
  · exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mod_le _ _)) aux

def assign {n : ℕ} (c : ℕ) (P : Fin n → ℕ) (r : Fin c) (i : Fin n) : ℕ :=
  cyclic c r.val (∑ k ∈ range i.val, if h : k < n then P ⟨k,h⟩ else 0) (P i)

theorem assign_col {c n : ℕ} (P : Fin n → ℕ) (hc : 0 < c) (i : Fin n) :
    (∑ r, assign c P r i) = P i := by
  unfold assign
  exact Eq.trans (Fin.sum_univ_eq_sum_range (fun r => cyclic c r _ (P i)) c)
    (cyclic_sum _ _ hc)

theorem assign_row {c n : ℕ} (P : Fin n → ℕ) (r : Fin c) :
    (∑ i, assign c P r i) = cyclic c r.val 0 (∑ i, P i) := by
  let f : ℕ → ℕ := fun k => if h : k < n then P ⟨k,h⟩ else 0
  have tel : ∀ m : ℕ, (∑ i ∈ range m, cyclic c r.val (∑ k ∈ range i, f k) (f i)) =
      cyclic c r.val 0 (∑ i ∈ range m, f i) := by
    intro m
    induction m with
    | zero => simp [cyclic]
    | succ m ih =>
      rw [sum_range_succ, sum_range_succ f, ih, cyclic_add, Nat.zero_add]
  have h := tel n
  rw [Finset.sum_range, Finset.sum_range f] at h
  simp only [f, dif_pos (Fin.isLt _)] at h
  exact h

section
variable {V : Type*} [Fintype V] {n : ℕ}

def mult (f : V → ℕ) (w : ℕ) := Fintype.card {v // f v = w}

noncomputable def fromClass (f : V → ℕ) (w : ℕ) (P : Fin n → ℕ) (v : V)
    (i : Fin n) : ℕ :=
  if h : f v = w then assign (mult f w) P
      ((Fintype.equivFin {v // f v = w}) ⟨v,h⟩) i else 0

theorem fromClass_column {f : V → ℕ} {w : ℕ} (P : Fin n → ℕ)
    (hc : 0 < mult f w) (i : Fin n) :
    (∑ v, 3 * fromClass f w P v i * f v) = P i * (3*w) := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun v => f v = w)]
  have hz : (∑ v : {v // ¬f v = w}, 3 * fromClass f w P v.val i * f v.val) = 0 := by
    apply Finset.sum_eq_zero
    intro v _
    simp only [fromClass, dif_neg v.property, Nat.mul_zero, Nat.zero_mul]
  rw [hz, Nat.add_zero]
  calc
    _ = (∑ v : {v // f v = w}, assign (mult f w) P
      ((Fintype.equivFin {v // f v = w}) v) i) * (3*w) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [fromClass, dif_pos v.property, v.property]
      ring
    _ = P i * (3*w) := by
      rw [Equiv.sum_comp (Fintype.equivFin {v // f v = w})
        (fun r => assign (mult f w) P r i)]
      exact congrArg (fun x => x * (3*w)) (assign_col P hc i)

noncomputable def fill (f : V → ℕ) (u m : ℕ) (R : Fin n → ℕ) (v : V) (i : Fin n) : ℕ :=
  ∑ j ∈ range (m+1), fromClass f (u*3^j) (fun k => triples u m (R k) j) v i

theorem fill_volume {f : V → ℕ} {u m : ℕ} {R : Fin n → ℕ}
    (hc : ∀ j ≤ m, 0 < mult f (u*3^j)) (hR : ∀ i, 3*u ∣ R i) (i : Fin n) :
    (∑ v, 3 * fill f u m R v i * f v) = R i := by
  unfold fill
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm, ← triple_expansion m (hR i)]
  exact Finset.sum_congr rfl (fun j hj =>
    fromClass_column (fun k => triples u m (R k) j) (hc j (by simpa [Nat.lt_succ_iff] using hj)) i)

theorem fill_row {f : V → ℕ} {u m : ℕ} (R : Fin n → ℕ) (v : V) (hu : 0 < u) :
    (∀ i, fill f u m R v i = 0) ∨
    ∃ (j : ℕ) (_ : j ≤ m) (r : Fin (mult f (f v))),
      f v = u*3^j ∧
      ∀ i, fill f u m R v i = assign (mult f (f v)) (fun k => triples u m (R k) j) r i := by
  by_cases h : ∃ j ≤ m, f v = u*3^j
  · obtain ⟨j, hj, he⟩ := h
    refine Or.inr ⟨j, hj, (Fintype.equivFin {a // f a = f v}) ⟨v,rfl⟩, he, ?_⟩
    intro i
    unfold fill
    rw [Finset.sum_eq_single_of_mem j (by simpa [Nat.lt_succ_iff] using hj)]
    · rw [← he, fromClass, dif_pos rfl]
    · intro j' _ hne
      have h' : f v ≠ u*3^j' := by
        intro hq
        exact hne (Nat.pow_right_injective (by decide : 2 ≤ 3)
          (Nat.eq_of_mul_eq_mul_left hu (hq.symm.trans he)))
      rw [fromClass, dif_neg h']
  · left
    intro i
    refine Finset.sum_eq_zero (fun j hj => ?_)
    rw [fromClass, dif_neg (show f v ≠ u*3^j from fun he => h ⟨j, by simpa [Nat.lt_succ_iff] using hj, he⟩)]

structure FillSetup (f : V → ℕ) (u m F L M T res : ℕ) (R : Fin n → ℕ) : Prop where
  base : 0 < u
  max : u * 3^m ≤ F
  maximal : u * 3^m < F → L < 27*(u*3^m)
  size : n = boxes T L res
  cap : ∀ i, R i ≤ L
  dvd : ∀ i, 3*u ∣ R i
  low : ∀ j ≤ m, 531441 ≤ mult f (u*3^j)
  high : M ≤ mult f F
  large : 531450 ≤ M
  pos : 0 < L
  limit : 177147*L ≤ M*F
  small : n < 19*M
  mass : T < 243*M*F

namespace FillSetup
variable {f : V → ℕ} {u m F L M T res : ℕ} {R : Fin n → ℕ}
    (S : FillSetup f u m F L M T res R)
include S

theorem exact_fill (i : Fin n) :
    (∑ v, 3 * fill f u m R v i * f v) = R i :=
  fill_volume (fun j hj => Nat.lt_of_lt_of_le (by decide) (S.low j hj)) S.dvd i

theorem below_base (v : V) (hv : f v < u) (i : Fin n) :
    fill f u m R v i = 0 := by
  rcases fill_row (f := f) (m := m) R v S.base with hz | ⟨j, _, _, h, _⟩
  · exact hz i
  · have h' := Nat.le_mul_of_pos_right u (Nat.pow_pos (n := j) (by decide : 0 < 3))
    omega

theorem minor (v : V) (hv : f v < F) :
    (∀ i, 2 + 3 * fill f u m R v i ≤ 26) ∧
    1000 * (2 + 3 * (∑ i, fill f u m R v i)) ≤ M := by
  have hM := S.large
  rcases fill_row (f := f) (m := m) R v S.base with hz | ⟨j, hj, r, h, a⟩
  · simp only [hz, sum_const_zero]
    exact ⟨fun _ => by decide, by omega⟩
  have c := S.low j hj
  rw [← h] at c
  have hq (i : Fin n) : triples u m (R i) j ≤ 8 := by
    apply triples_le_eight
    intro hm
    subst j
    exact Nat.lt_of_le_of_lt (S.cap i) (S.maximal (by omega))
  constructor
  · intro i
    rw [a]
    unfold assign
    exact entry_le_26 _ _ (by omega) (by decide) (hq i)
  · simp only [a]
    rw [assign_row]
    refine early_usage (n := n) _ _ hM c ?_ ?_ (by decide)
    · exact S.small
    · have h' := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hq i)
      simpa [Nat.mul_comm 8 n] using h'

theorem major (v : V) (hv : f v = F) :
    (∀ i, 2 + 3 * fill f u m R v i ≤ 5) ∧
    2 + 3 * (∑ i, fill f u m R v i) < 500 := by
  have hM := S.large
  have hF : 0 < F := Nat.lt_of_lt_of_le
    (Nat.mul_pos S.base (Nat.pow_pos (by decide))) S.max
  have c := S.high
  rw [← hv] at c
  rcases fill_row (f := f) (m := m) R v S.base with hz | ⟨j, hj, r, h, a⟩
  · simp only [hz, sum_const_zero]
    exact ⟨fun _ => by decide, by decide⟩
  have hq (i : Fin n) : triples u m (R i) j * (3*F) ≤ L := by
    have hh := triples_volume u m (R i) j
    rw [← h, hv] at hh
    exact Nat.le_trans hh (S.cap i)
  have lim := S.limit
  constructor
  · intro i
    rw [a]
    unfold assign
    have hp : triples u m (R i) j ≤ mult f (f v) := by
      apply Nat.le_of_mul_le_mul_right _ hF
      have h₁ := Nat.mul_le_mul_right F c
      have h₂ := hq i
      rw [Nat.mul_left_comm] at h₂
      omega
    have h₁ := cyclic_le (P := triples u m (R i) j) (k := 1) (c := mult f (f v))
      r.val (∑ k ∈ range i.val, if h : k < n then triples u m (R ⟨k,h⟩) j else 0)
      (by omega) (by omega)
    exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 3 h₁) 2) (by decide)
  · simp only [a]
    rw [assign_row]
    have h₁ := (boxes_spec (T := T) (residue := res) S.pos).2.2.2
    rw [← S.size] at h₁
    have h₂ := S.mass
    rw [Nat.mul_assoc] at h₂
    have h₃ := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hq i)
    rw [← Finset.sum_mul, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h₃
    rw [Nat.mul_left_comm] at h₃
    have hp : (∑ i, triples u m (R i) j) ≤ 164*mult f (f v) := by
      apply Nat.le_of_mul_le_mul_right _ hF
      have h₄ := Nat.mul_le_mul_right F c
      rw [Nat.mul_assoc]
      omega
    have h₄ := cyclic_le r.val 0 (by omega) hp
    omega

end FillSetup
end
end PST.Budget
