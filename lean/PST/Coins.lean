/- Adapted from quadraticPST (Apache-2.0), commit 8f0e64b.
   Modified for the ternary fixed-time construction. See NOTICE.md. -/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic

/-! Label individual copies before selecting or partitioning them.
For residue correction a copy denotes one triple. In the subsequent
packing step each copy denotes one token. All row totals are conserved. -/

namespace PST.Coins
open Finset

variable {α : Type*} {w : α → ℕ} {S T : Finset α} {n k y : ℕ}

def Greedy (w : α → ℕ) (S T : Finset α) : Prop :=
  ∀ a ∈ S, a ∉ T → (∑ b ∈ T.filter (fun b => w b < w a), w b) < w a

theorem select (hw : ∀ a ∈ S, w a ∣ 3 ^ n)
    (hle : y ≤ ∑ a ∈ S, w a) (hmod : y ≡ (∑ a ∈ S, w a) [MOD 3 ^ n]) :
    ∃ T ⊆ S, (∑ a ∈ T, w a) = y ∧ Greedy w S T := by
  classical
  induction S using Finset.strongInductionOn generalizing n y with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hS
    · have : y = 0 := by simpa using hle
      exact ⟨∅, Subset.rfl, by simp [this], by simp [Greedy]⟩
    obtain ⟨a, ha, hmax⟩ := S.exists_max_image w hS
    have he := S.sum_erase_add w ha
    have hss := erase_ssubset ha
    by_cases hfit : w a ≤ y
    · have hrest : y - w a ≤ ∑ b ∈ S.erase a, w b := by omega
      have hm : y - w a ≡ (∑ b ∈ S.erase a, w b) [MOD 3 ^ n] := by
        apply Nat.ModEq.add_right_cancel' (w a)
        rwa [Nat.sub_add_cancel hfit, he]
      obtain ⟨T, ht, hy, hg⟩ := ih _ hss
        (fun b hb => hw b (mem_of_mem_erase hb)) hrest hm
      have haT : a ∉ T := fun h => (notMem_erase _ _) (ht h)
      refine ⟨insert a T, insert_subset ha (ht.trans (erase_subset a S)), ?_, ?_⟩
      · rw [sum_insert haT, hy]; omega
      · intro b hb hbt
        have hba : b ≠ a := fun h => hbt (mem_insert.mpr (.inl h))
        have hbn : b ∉ T := fun h => hbt (mem_insert_of_mem h)
        rw [filter_insert, if_neg (not_lt.mpr (hmax b hb))]
        exact hg b (mem_erase.mpr ⟨hba, hb⟩) hbn
    · obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp (hw a ha)
      have hrest : ∀ b ∈ S.erase a, w b ∣ 3 ^ m := by
        intro b hb
        have hbS := mem_of_mem_erase hb
        obtain ⟨p, _, hp⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp (hw b hbS)
        have hpm := hmax b hbS
        rw [hp, hm] at hpm
        rw [hp]
        exact pow_dvd_pow 3 ((Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp hpm)
      have hsmall : y ≡ (∑ b ∈ S.erase a, w b) [MOD w a] := by
        have h := hmod.of_dvd (hw a ha)
        rw [← he] at h
        exact h.trans Nat.add_modEq_right
      have hle' := hsmall.le_of_lt_add (by omega)
      rw [hm] at hsmall
      obtain ⟨T, ht, hy, hg⟩ := ih _ hss hrest hle' hsmall
      refine ⟨T, ht.trans (erase_subset a S), hy, ?_⟩
      intro b hb hbt
      by_cases hba : b = a
      · subst b
        exact lt_of_le_of_lt (sum_le_sum_of_subset (filter_subset _ T)) (by omega)
      exact hg b (mem_erase.mpr ⟨hba, hb⟩) hbt

theorem residue (hw : ∀ a ∈ S, w a ∣ 3 ^ n) :
    ∃ T ⊆ S, (∑ a ∈ T, w a) = (∑ a ∈ S, w a) % 3 ^ n ∧ Greedy w S T :=
  select hw (Nat.mod_le _ _) (Nat.mod_modEq _ _)

theorem Greedy.tail_lt (hg : Greedy w S T)
    (hlt : (∑ b ∈ T, w b) < 3 ^ n) (hkn : k ≤ n)
    (hfull : ∀ j, k ≤ j → j < n → ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ w a = 3 ^ j ∧ w b = 3 ^ j) :
    (∑ b ∈ T.filter (fun b => w b < 3 ^ k), w b) < 3 ^ k := by
  classical
  refine Nat.decreasingInduction'
    (P := fun j => (∑ b ∈ T.filter (fun b => w b < 3 ^ j), w b) < 3 ^ j)
    ?_ hkn (lt_of_le_of_lt (sum_le_sum_of_subset (filter_subset _ T)) hlt)
  intro j hj hkj ih
  obtain ⟨a, ha, b, hb, hab, he, he'⟩ := hfull j hkj hj
  by_cases haT : a ∈ T
  · by_cases hbT : b ∈ T
    · have hpow : 0 < 3 ^ j := Nat.pow_pos (by decide)
      rw [pow_succ] at ih
      have hsub : insert a (insert b (T.filter (fun z => w z < 3 ^ j))) ⊆
          T.filter (fun z => w z < 3 ^ j * 3) := by
        intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact mem_filter.mpr ⟨haT, by omega⟩
        rcases mem_insert.mp hz with rfl | hz
        · exact mem_filter.mpr ⟨hbT, by omega⟩
        obtain ⟨hzT, hz'⟩ := mem_filter.mp hz
        exact mem_filter.mpr ⟨hzT, by omega⟩
      have hsum := lt_of_le_of_lt (sum_le_sum_of_subset (f := w) hsub) ih
      rw [sum_insert (by simp [hab, he]), sum_insert (by simp [he'])] at hsum
      omega
    · simpa only [he'] using hg b hb hbT
  · simpa only [he] using hg a ha haT

/-- Two distinct copies at every intermediate scale suffice to bound
the number selected at the current scale by the largest ternary digit. -/
theorem greedy_card_le_two (hg : Greedy w S T)
    (hlt : (∑ b ∈ T, w b) < 3 ^ n) (hkn : k < n)
    (hfull : ∀ j, k < j → j < n → ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ w a = 3 ^ j ∧ w b = 3 ^ j) :
    (T.filter (fun b => w b = 3 ^ k)).card ≤ 2 := by
  classical
  have htail := hg.tail_lt hlt (k := k + 1) hkn hfull
  rw [pow_succ] at htail
  let R := T.filter (fun b => w b = 3 ^ k)
  have hpow : 0 < 3 ^ k := Nat.pow_pos (by decide)
  have hsub : R ⊆ T.filter (fun z => w z < 3 ^ k * 3) := by
    intro b hb
    obtain ⟨hbT, he⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨hbT, by omega⟩
  have hsum := lt_of_le_of_lt (sum_le_sum_of_subset (f := w) hsub) htail
  have ht : (∑ b ∈ R, w b) = R.card * 3 ^ k := by
    rw [sum_congr rfl (g := fun _ => 3 ^ k) (fun b hb => (mem_filter.mp hb).2)]
    simp [R]
  rw [ht, Nat.mul_comm (3 ^ k)] at hsum
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right hsum)

theorem partition (hw : ∀ a ∈ S, w a ∣ 3 ^ n)
    (htotal : (∑ a ∈ S, w a) = k * 3 ^ n) :
    ∃ B : Fin k → Finset α, (∀ i, (∑ a ∈ B i, w a) = 3 ^ n) ∧
      (∀ a, a ∈ S ↔ ∃ i, a ∈ B i) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) := by
  classical
  induction k generalizing S with
  | zero =>
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, ?_, fun i => Fin.elim0 i⟩
    intro a
    constructor
    · intro ha
      have hpos := Nat.pos_of_dvd_of_pos (hw a ha) (Nat.pow_pos (by decide))
      have h := single_le_sum_of_canonicallyOrdered (f := w) ha
      rw [htotal, zero_mul] at h
      omega
    · rintro ⟨i, _⟩
      exact Fin.elim0 i
  | succ k ih =>
    rw [Nat.succ_mul] at htotal
    have hle : 3 ^ n ≤ ∑ a ∈ S, w a := by omega
    have hm : 3 ^ n ≡ (∑ a ∈ S, w a) [MOD 3 ^ n] := by
      rw [htotal]
      exact (dvd_refl _).modEq_zero_nat.trans
        ((Nat.dvd_add (Nat.dvd_mul_left _ _) (dvd_refl _)).zero_modEq_nat)
    obtain ⟨T, ht, hy, _⟩ := select hw hle hm
    have hrest : (∑ a ∈ S \ T, w a) = k * 3 ^ n := by
      have := sum_sdiff (f := w) ht
      omega
    obtain ⟨B, hB, hcov, hdis⟩ :=
      ih (S := S \ T) (fun a ha => hw a (mem_sdiff.mp ha).1) hrest
    have hsep (i : Fin k) : Disjoint T (B i) := by
      apply disjoint_left.mpr
      intro a ha hb
      exact (mem_sdiff.mp ((hcov a).mpr ⟨i, hb⟩)).2 ha
    refine ⟨Fin.cons T B, ?_, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using hy
      | succ i => simpa using hB i
    · intro a
      simp only [Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ, ← hcov, mem_sdiff]
      constructor
      · intro ha
        by_cases h : a ∈ T
        · exact .inl h
        exact .inr ⟨ha, h⟩
      · rintro (h | h)
        · exact ht h
        exact h.1
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp [hsep, fun i => (hsep i).symm]
      exact hdis _ _

variable {L : ℕ}

def load (S : Finset α) (w : α → ℕ) (B : α → Fin k) (i : Fin k) : ℕ :=
  ∑ a ∈ S, if B a = i then w a else 0

theorem sum_load (S : Finset α) (w : α → ℕ) (B : α → Fin k) :
    ∑ i, load S w B i = ∑ a ∈ S, w a := by
  unfold load
  rw [sum_comm]
  simp

private theorem package (hs : S.Nonempty)
    (hw : ∀ a ∈ S, 0 < w a ∧ 2*w a ≤ L ∧ (w a ∣ 3 ^ n ∨ 3 ^ n ∣ w a))
    (hl : 2 * 3 ^ n ≤ L) (hu : 3 ^ n ∣ ∑ a ∈ S, w a) :
    ∃ T ⊆ S, T.Nonempty ∧ 3 ^ n ∣ (∑ a ∈ T, w a) ∧ 2 * (∑ a ∈ T, w a) ≤ L := by
  by_cases h : ∀ a ∈ S, w a ∣ 3 ^ n
  · obtain ⟨a, ha⟩ := hs
    have hpos := lt_of_lt_of_le (hw a ha).1 (single_le_sum_of_canonicallyOrdered ha)
    have hle := Nat.le_of_dvd hpos hu
    obtain ⟨T, ht, hy, _⟩ := select h hle ((dvd_refl _).modEq_zero_nat.trans hu.zero_modEq_nat)
    refine ⟨T, ht, ?_, by rw [hy], by rwa [hy]⟩
    apply nonempty_iff_ne_empty.mpr
    intro he
    have hpow : 0 < 3 ^ n := Nat.pow_pos (by decide)
    rw [he, sum_empty] at hy
    omega
  · push_neg at h
    obtain ⟨a, ha, hn⟩ := h
    have hm := (hw a ha).2
    exact ⟨{a}, singleton_subset_iff.mpr ha, singleton_nonempty a,
      by simpa using hm.2.resolve_left hn, by simpa using hm.1⟩

theorem pack (hk : 0 < k)
    (hw : ∀ a ∈ S, 0 < w a ∧ 2*w a ≤ L ∧ (w a ∣ 3 ^ n ∨ 3 ^ n ∣ w a))
    (hl : 2 * 3 ^ n ≤ L) (hu : 3 ^ n ∣ ∑ a ∈ S, w a)
    (hvol : 2 * (∑ a ∈ S, w a) ≤ k * L) :
    ∃ B : α → Fin k, ∀ i, load S w B i ≤ L ∧ 3 ^ n ∣ load S w B i := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hS
    · exact ⟨fun _ => ⟨0, hk⟩, by simp [load]⟩
    obtain ⟨T, ht, hn, hmult, hsize⟩ := package hS hw hl hu
    have he := sum_sdiff (f := w) ht
    have hd : 3 ^ n ∣ ∑ a ∈ S \ T, w a := by
      rw [Nat.dvd_add_iff_left hmult, he]
      exact hu
    have hv : 2 * (∑ a ∈ S \ T, w a) ≤ k * L := by omega
    obtain ⟨B, hB⟩ := ih _ (sdiff_ssubset ht hn)
      (fun a ha => hw a (mem_sdiff.mp ha).1) hd hv
    have hlight : (∑ i, 2*load (S \ T) w B i) ≤ ∑ _ : Fin k, L := by
      rw [← mul_sum, sum_load]
      simpa using hv
    obtain ⟨j, _, hj⟩ := exists_le_of_sum_le ⟨⟨0, hk⟩, mem_univ _⟩ hlight
    let B' := fun a => if a ∈ T then j else B a
    refine ⟨B', fun i => ?_⟩
    have heq : load S w B' i = load (S \ T) w B i +
        (if j = i then (∑ a ∈ T, w a) else 0) := by
      unfold load
      rw [← sum_sdiff ht]
      congr 1
      · apply sum_congr rfl
        intro a ha
        simp [B', (mem_sdiff.mp ha).2]
      · by_cases hji : j = i
        · rw [if_pos hji]
          apply sum_congr rfl
          intro a ha
          simp [B', ha, hji]
        · rw [if_neg hji]
          apply sum_eq_zero
          intro a ha
          simp [B', ha, hji]
    rw [heq]
    by_cases hji : j = i
    · subst i
      rw [if_pos rfl]
      exact ⟨by omega, Nat.dvd_add (hB j).2 hmult⟩
    · rw [if_neg hji, add_zero]
      exact hB i

section Rows
variable {V : Type*} [Fintype V] {P f : V → ℕ}

abbrev Label (V : Type*) := Σ _ : V, ℕ

def copies (m : V → ℕ) : Finset (Label V) :=
  univ.sigma (fun v => range (m v))

@[simp] theorem mem_copies {m : V → ℕ} {z : Label V} :
    z ∈ copies m ↔ z.2 < m z.1 := by
  simp [copies]

theorem sum_copies (m f : V → ℕ) :
    (∑ z ∈ copies m, f z.1) = ∑ v, m v * f v := by
  simp [copies, sum_sigma]

theorem card_copies [DecidableEq V] (m : V → ℕ) (v : V) :
    ((copies m).filter (fun z => z.1 = v)).card = m v := by
  rw [card_filter, copies, sum_sigma]
  rw [sum_eq_single v]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

def available (f P : V → ℕ) (n : ℕ) (v : V) : ℕ :=
  if f v < 3 ^ n then P v / 3 else 0

def RichAbove (f P : V → ℕ) (n : ℕ) (v : V) : Prop :=
  ∀ j, f v < 3 ^ j → 3 ^ j < 3 ^ n → ∃ x, f x = 3 ^ j ∧ 6 ≤ P x

theorem take_triples (P : V → ℕ) (n : ℕ) (hf : ∀ v, ∃ j : ℕ, f v = 3 ^ j) :
    ∃ q : V → ℕ,
      (∑ v, q v * f v) = (∑ v, available f P n v * f v) % 3 ^ n ∧
      (∀ v, q v ≤ available f P n v) ∧
      ∀ v, f v < 3 ^ n → RichAbove f P n v → q v ≤ 2 := by
  classical
  let m := available f P n
  let w := fun z : Label V => f z.1
  have hw : ∀ z ∈ copies m, w z ∣ 3 ^ n := by
    intro z hz
    obtain ⟨j, hj⟩ := hf z.1
    have hlt : f z.1 < 3 ^ n := by
      by_contra h
      simp [m, available, h] at hz
    rw [hj] at hlt
    change f z.1 ∣ 3 ^ n
    rw [hj]
    exact pow_dvd_pow 3 ((Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp hlt.le)
  obtain ⟨T, ht, hy, hg⟩ := residue hw
  let q := fun v => (T.filter (fun z => z.1 = v)).card
  refine ⟨q, ?_, ?_, ?_⟩
  · have h := sum_fiberwise' T (fun z => z.1) f
    simp at h
    rw [show (∑ v, q v * f v) = (∑ z ∈ T, w z) from h, hy]
    exact congrArg (· % 3 ^ n) (sum_copies m f)
  · intro v
    have h := card_le_card (filter_subset_filter (p := fun z : Label V => z.1 = v) ht)
    exact le_trans h (card_copies m v).le
  · intro v hv hfull
    obtain ⟨j, hj⟩ := hf v
    rw [hj] at hv
    have hjn := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp hv
    have hlt : (∑ z ∈ T, w z) < 3 ^ n := by
      rw [hy]
      exact Nat.mod_lt _ (Nat.pow_pos (by decide))
    have hpres : ∀ p, j < p → p < n → ∃ a ∈ copies m, ∃ b ∈ copies m, a ≠ b ∧ w a = 3 ^ p ∧ w b = 3 ^ p := by
      intro p hjp hpn
      have hp : (3:ℕ) ^ p < 3 ^ n :=
        (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mpr hpn
      obtain ⟨x, hx, hxP⟩ := hfull p (by
        rw [hj]
        exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mpr hjp) hp
      refine ⟨⟨x, 0⟩, ?_, ⟨x, 1⟩, ?_, by simp, hx, hx⟩ <;>
        simp [m, available, hx, hp] <;> omega
    refine le_trans (card_le_card ?_) (greedy_card_le_two hg hlt hjn hpres)
    intro z hz
    obtain ⟨hzT, he⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hzT, (congrArg f he).trans hj⟩

theorem pack_rows {m : V → ℕ} (hk : 0 < k)
    (hf : ∀ v, ∃ j : ℕ, f v = 3 ^ j)
    (hw : ∀ v, 0 < m v → 2 * f v ≤ L)
    (hl : 2 * 3 ^ n ≤ L) (hu : 3 ^ n ∣ ∑ v, m v * f v)
    (hvol : 2 * (∑ v, m v * f v) ≤ k * L) :
    ∃ A : V → Fin k → ℕ,
      (∀ i, (∑ v, A v i * f v) ≤ L ∧ 3 ^ n ∣ ∑ v, A v i * f v) ∧
      ∀ v, ∑ i, A v i = m v := by
  classical
  let w := fun z : Label V => f z.1
  have hitem : ∀ z ∈ copies m, 0 < w z ∧ 2 * w z ≤ L ∧ (w z ∣ 3 ^ n ∨ 3 ^ n ∣ w z) := by
    intro z hz
    obtain ⟨j, hj⟩ := hf z.1
    have hm := mem_copies.mp hz
    refine ⟨?_, hw z.1 (by omega), ?_⟩
    · simp only [w, hj]
      exact Nat.pow_pos (by decide)
    · simp only [w, hj]
      rcases le_total j n with h | h
      · exact .inl (pow_dvd_pow 3 h)
      · exact .inr (pow_dvd_pow 3 h)
  rw [← sum_copies m f] at hu hvol
  obtain ⟨B, hB⟩ := pack hk hitem hl hu hvol
  let A := fun v i => load ((copies m).filter fun z => z.1 = v) (fun _ => 1) B i
  refine ⟨A, ?_, ?_⟩
  · intro i
    have he : (∑ v, A v i * f v) = load (copies m) w B i := by
      unfold load
      rw [← sum_fiberwise (copies m) (fun z => z.1)]
      apply sum_congr rfl
      intro v _
      unfold A load
      rw [sum_mul]
      apply sum_congr rfl
      intro z hz
      by_cases hzi : B z = i <;> simp [hzi, w, (mem_filter.mp hz).2]
    rw [he]
    exact hB i
  · intro v
    unfold A
    rw [sum_load]
    simpa using card_copies m v

private theorem corrected_dvd {q : V → ℕ}
    (hf : ∀ v, ∃ j : ℕ, f v = 3 ^ j)
    (htot : 3 * 3 ^ n ∣ ∑ v, P v * f v)
    (hq : (∑ v, q v * f v) = (∑ v, available f P n v * f v) % 3 ^ n) :
    3 * 3 ^ n ∣ ∑ v, (P v % 3 + 3*q v) * f v := by
  let high := fun v => if f v < 3 ^ n then 0 else P v / 3
  have hhigh : 3 ^ n ∣ ∑ v, high v * f v := by
    apply dvd_sum
    intro v _
    by_cases h : f v < 3 ^ n
    · simp [high, h]
    obtain ⟨j, hj⟩ := hf v
    have hle : 3 ^ n ≤ f v := le_of_not_gt h
    rw [hj] at hle
    exact dvd_mul_of_dvd_right (by
      rw [hj]
      exact pow_dvd_pow 3 ((Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp hle)) _
  have hsplit : (∑ v, P v * f v) =
      (∑ v, P v % 3 * f v) + 3 * (∑ v, available f P n v * f v) + 3 * (∑ v, high v * f v) := by
    simp only [mul_sum, ← sum_add_distrib, ← Nat.mul_assoc, ← Nat.add_mul]
    apply sum_congr rfl
    intro v _
    by_cases h : f v < 3 ^ n <;> simp [available, high, h, Nat.mod_add_div]
  rw [hsplit, ← Nat.dvd_add_iff_left (Nat.mul_dvd_mul_left 3 hhigh)] at htot
  simp only [Nat.add_mul, sum_add_distrib, Nat.mul_assoc, ← mul_sum, hq]
  have h := (Nat.mod_modEq (∑ v, available f P n v * f v) (3 ^ n)).mul_left' 3
  exact Nat.modEq_zero_iff_dvd.mp ((h.add_left _).trans htot.modEq_zero_nat)

theorem correct_and_pack
    (hf : ∀ v, ∃ j : ℕ, f v = 3 ^ j)
    (hw : ∀ v, P v % 3 ≠ 0 → 2 * f v ≤ L)
    (hk : 0 < k) (hl : 6 * 3 ^ n ≤ L)
    (hd : 3 * 3 ^ n ∣ L) (htot : 3 * 3 ^ n ∣ ∑ v, P v * f v)
    (hvol : 6 * 3 ^ n + 2 * (∑ v, P v % 3 * f v) ≤ k * L) :
    ∃ (A : V → Fin k → ℕ) (R : Fin k → ℕ),
      (∀ i, R i ≤ L ∧ 3 * 3 ^ n ∣ R i ∧ (∑ v, A v i * f v) + R i = L) ∧
      (∀ v, (∑ i, A v i) ≤ P v ∧ (∑ i, A v i) % 3 = P v % 3 ∧
        (3 ^ n ≤ f v → (∑ i, A v i) = P v % 3) ∧
        (f v < 3 ^ n → RichAbove f P n v → (∑ i, A v i) ≤ 8)) := by
  obtain ⟨q, hq, hqle, hqrich⟩ := take_triples P n hf
  let m := fun v => P v % 3 + 3 * q v
  have hsmall (v) (h : 3 ^ n ≤ f v) : q v = 0 := by
    simpa [available, not_lt.mpr h] using hqle v
  have hitem : ∀ v, 0 < m v → 2 * f v ≤ L := by
    intro v hm
    by_cases h : 3 ^ n ≤ f v
    · apply hw
      unfold m at hm
      have := hsmall v h
      omega
    · omega
  have hmass : 2 * (∑ v, m v * f v) ≤ k * L := by
    have hlt : (∑ v, q v * f v) < 3 ^ n :=
      hq.symm ▸ Nat.mod_lt _ (Nat.pow_pos (by decide))
    simp only [m, Nat.add_mul, sum_add_distrib, Nat.mul_assoc, ← mul_sum]
    omega
  have hdiv := corrected_dvd hf htot hq
  rw [← pow_succ'] at hdiv
  obtain ⟨A, hcol, hrow⟩ := pack_rows hk hf hitem (by rw [pow_succ']; omega) hdiv hmass
  refine ⟨A, fun i => L - ∑ v, A v i * f v, ?_, ?_⟩
  · intro i
    obtain ⟨hle, hdv⟩ := hcol i
    rw [pow_succ'] at hdv
    exact ⟨Nat.sub_le _ _, Nat.dvd_sub hd hdv, Nat.add_sub_of_le hle⟩
  · intro v
    rw [hrow]
    unfold m
    have h := hqle v
    by_cases hv : 3 ^ n ≤ f v
    · have := hsmall v hv
      refine ⟨by omega, by omega, fun _ => by omega, fun h _ => by omega⟩
    · simp only [available, if_pos (not_le.mp hv)] at h
      exact ⟨by omega, by omega, fun h => by omega, fun hlt hfull => by
        have := hqrich v hlt hfull
        omega⟩

end Rows
end PST.Coins
