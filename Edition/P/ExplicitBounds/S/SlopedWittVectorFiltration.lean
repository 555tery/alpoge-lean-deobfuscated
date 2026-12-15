/- Reading edition
Constructs a multiplicative filtration on Witt vectors in characteristic p using sloped
coefficient bounds and proves sharper filtration estimates for addition carries.
-/

import Q.AdditionalResults.S.ShiftedTeichmullerExpansions

noncomputable section

namespace ArithBounds

open WittAuxiliary

def CoeffFiltrationBound (p : ℕ) {S : Type} [CommRing S] (Φ : Filtration2 S) (α : ℕ) (γ : ℤ) (m : ℕ)
    (a : WittVector p S) : Prop :=
  ∀ j ≤ m, a.coeff j ∈ Φ.F ((γ + α * j) * (p : ℤ) ^ j)

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : Filtration2 S} {α m : ℕ} {γ δ : ℤ}
  {a b : WittVector p S}

omit [Fact p.Prime] in
private theorem CoeffFiltrationBound.hasWittDegreeBound (hΦ : Monotone Φ.F) (ha : CoeffFiltrationBound p Φ α γ m a) {j : ℕ} (hj : j ≤ m) :
    HasWittDegreeBound Φ (γ + α * j) j a := fun i hi =>
  hΦ (mul_le_mul_of_nonneg_right (by gcongr) (by positivity)) (ha i (hi.trans hj))

omit [Fact p.Prime] in
theorem CoeffFiltrationBound.mono (hΦ : Monotone Φ.F) (ha : CoeffFiltrationBound p Φ α γ m a) (h : γ ≤ δ) :
    CoeffFiltrationBound p Φ α δ m a :=
  fun j hj => hΦ (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (ha j hj)

theorem CoeffFiltrationBound.topPath : CoeffFiltrationBound p Φ α γ m (0 : WittVector p S) := fun j _ => by
  rw [WittVector.zero_coeff]
  exact zero_mem _

theorem CoeffFiltrationBound.add (hΦ : Monotone Φ.F) (ha : CoeffFiltrationBound p Φ α γ m a) (hb : CoeffFiltrationBound p Φ α γ m b) :
    CoeffFiltrationBound p Φ α γ m (a + b) :=
  fun j hj => (HasWittDegreeBound.add (ha.hasWittDegreeBound hΦ hj) (hb.hasWittDegreeBound hΦ hj)) j le_rfl

private theorem CoeffFiltrationBound.neg_of_monotone_filtration (hΦ : Monotone Φ.F) (ha : CoeffFiltrationBound p Φ α γ m a) :
    CoeffFiltrationBound p Φ α γ m (-a) :=
  fun j hj => (HasWittDegreeBound.neg2 (ha.hasWittDegreeBound hΦ hj)) j le_rfl

theorem CoeffFiltrationBound.sum2 (hΦ : Monotone Φ.F) {ι : Type} {t : Finset ι} {c : ι → WittVector p S}
    (h : ∀ i ∈ t, CoeffFiltrationBound p Φ α γ m (c i)) : CoeffFiltrationBound p Φ α γ m (∑ i ∈ t, c i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact CoeffFiltrationBound.topPath
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add hΦ
      (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

omit [Fact p.Prime] in
theorem CoeffFiltrationBound.of_hasWittDegreeBound (hΦ : Monotone Φ.F) (ha : HasWittDegreeBound Φ γ m a) :
    CoeffFiltrationBound p Φ α γ m a :=
  fun j hj => hΦ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
    (by positivity)) (ha j hj)

omit [Fact p.Prime] in
theorem CoeffFiltrationBound.of_hasWittDegreeBound_coeff_zero (hΦ : Monotone Φ.F) (ha : HasWittDegreeBound Φ γ m a) (h0 : a.coeff 0 = 0) :
    CoeffFiltrationBound p Φ α (γ - α) m a := by
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [h0]
    exact zero_mem _
  · refine hΦ (mul_le_mul_of_nonneg_right ?_ (by positivity)) (ha j hj)
    have h1 : (1 : ℤ) ≤ j := by exact_mod_cast hj0
    nlinarith [mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg α)]

private theorem CoeffFiltrationBound.shifted_teich {i : ℕ} {x : S}
    (hx : x ∈ Φ.F ((γ + α * i) * (p : ℤ) ^ i)) : CoeffFiltrationBound p Φ α γ m (WittVanishing.shiftedTeich p i x) := by
  intro j _
  rw [WittVanishing.shiftedTeich_coeff]
  split_ifs with h
  · exact h ▸ hx
  · exact zero_mem _

private theorem CoeffFiltrationBound.congr (ha : CoeffFiltrationBound p Φ α γ m a)
    (h : WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b) : CoeffFiltrationBound p Φ α γ m b := by
  intro j hj
  have := congrArg (fun x => x.coeff ⟨j, Nat.lt_succ_of_le hj⟩) h
  simp only [WittVector.coeff_truncate] at this
  exact this ▸ ha j hj

theorem CoeffFiltrationBound.mul [CharP S p] (hΦ : Monotone Φ.F) (ha : CoeffFiltrationBound p Φ α γ m a)
    (hb : CoeffFiltrationBound p Φ α δ m b) : CoeffFiltrationBound p Φ α (γ + δ) m (a * b) := by
  refine CoeffFiltrationBound.congr (a := (∑ i ∈ Finset.range (m + 1), WittVanishing.shiftedTeich p i (a.coeff i)) *
    (∑ i ∈ Finset.range (m + 1), WittVanishing.shiftedTeich p i (b.coeff i))) ?_ ?_
  · rw [Finset.sum_mul_sum]
    refine CoeffFiltrationBound.sum2 hΦ fun i hi => CoeffFiltrationBound.sum2 hΦ fun l hl => ?_
    rw [WittVanishing.shiftedTeich_mul_charP]
    apply CoeffFiltrationBound.shifted_teich
    have h1 := Φ.pow (ha i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) (p ^ l)
    have h2 := Φ.pow (hb l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))) (p ^ i)
    convert Φ.mul h1 h2 using 2
    push_cast
    ring
  · rw [map_mul, map_mul, ← WittVanishing.truncate_eq_sum_shiftedTeich, ← WittVanishing.truncate_eq_sum_shiftedTeich]

private theorem add_coeff_sub_eq_select (j : ℕ) (a b : WittVector p S) :
    (a + b).coeff j - a.coeff j - b.coeff j
      = (WittVector.select (· < j) a + WittVector.select (· < j) b).coeff j := by
  classical
  let P : ℕ → Prop := fun l => l < j
  have hSelectCoeff : ∀ (Q : ℕ → Prop) [DecidablePred Q] (x : WittVector p S) (l : ℕ),
      (WittVector.select Q x).coeff l = if Q l then x.coeff l else 0 := by
    intro Q _ x l
    simp [WittVector.select]
  set c := WittVector.select P a + WittVector.select P b with hc
  set a2 := WittVector.select (fun i => ¬P i) a
  set bRest := WittVector.select (fun i => ¬P i) b
  set c2 := WittVector.select (fun i => ¬P i) c
  have hi : ∀ x : WittVector p S, ∀ l < j, (WittVector.select (fun i => ¬P i) x).coeff l = 0 := by
    intro x l hl
    simp [hSelectCoeff, P, hl]
  have e : a + b = WittVector.select P c + (c2 + (a2 + bRest)) := by
    have haSplit : WittVector.select P a + a2 = a := WittVector.select_add_select_not P a
    have hbSplit : WittVector.select P b + bRest = b := WittVector.select_add_select_not P b
    rw [← add_assoc, WittVector.select_add_select_not, hc]
    linear_combination -haSplit - hbSplit
  have hab := EquivariantBasisChanges.add_coeff_of_low_zero (hi a) (hi b)
  have hcab := EquivariantBasisChanges.add_coeff_of_low_zero (x := c2) (hi c) hab.1
  rw [e, WittVector.coeff_add_of_disjoint j, hcab.2, hab.2]
  · simp only [c2, hSelectCoeff, P, lt_irrefl, not_false_eq_true, ↓reduceIte]
    ring
  · intro l
    by_cases hl : l < j
    · exact Or.inr (hcab.1 l hl)
    · left
      simp [hSelectCoeff, P, hl]

omit [Fact p.Prime] in
private theorem CoeffFiltrationBound.select_hasWittDegreeBound (hΦ : Monotone Φ.F) (ha : CoeffFiltrationBound p Φ α γ m a) {j : ℕ}
    (hj : j ≤ m) : HasWittDegreeBound Φ (γ - α + α * j) j (WittVector.select (· < j) a) := by
  intro l hl
  have hSelectCoeff : (WittVector.select (· < j) a).coeff l = if l < j then a.coeff l else 0 := by
    simp [WittVector.select]
  rw [hSelectCoeff]
  split_ifs with h
  · refine hΦ (mul_le_mul_of_nonneg_right ?_ (by positivity)) (ha l (hl.trans hj))
    have h1 : (l : ℤ) + 1 ≤ j := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg α)]
  · exact zero_mem _

private theorem CoeffFiltrationBound.add_coeff_sub_mem (hΦ : Monotone Φ.F) (ha : CoeffFiltrationBound p Φ α γ m a)
    (hb : CoeffFiltrationBound p Φ α γ m b) {j : ℕ} (hj : j ≤ m) :
    (a + b).coeff j - a.coeff j - b.coeff j ∈ Φ.F ((γ - α + α * j) * (p : ℤ) ^ j) := by
  rw [add_coeff_sub_eq_select]
  exact (HasWittDegreeBound.add (ha.select_hasWittDegreeBound hΦ hj) (hb.select_hasWittDegreeBound hΦ hj)) j le_rfl

theorem CoeffFiltrationBound.sum_coeff_sub_mem (hΦ : Monotone Φ.F) {ι : Type} (t : Finset ι) (c : ι → WittVector p S)
    (h : ∀ i ∈ t, CoeffFiltrationBound p Φ α γ m (c i)) {j : ℕ} (hj : j ≤ m) :
    (∑ i ∈ t, c i).coeff j - ∑ i ∈ t, (c i).coeff j ∈ Φ.F ((γ - α + α * j) * (p : ℤ) ^ j) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, WittVector.zero_coeff, sub_self]
    exact zero_mem _
  | insert i t hi ih =>
    have hmem : ∀ l ∈ t, CoeffFiltrationBound p Φ α γ m (c l) := fun l hl => h l (Finset.mem_insert_of_mem hl)
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have e : (c i + ∑ l ∈ t, c l).coeff j - ((c i).coeff j + ∑ l ∈ t, (c l).coeff j)
        = ((c i + ∑ l ∈ t, c l).coeff j - (c i).coeff j - (∑ l ∈ t, c l).coeff j)
          + ((∑ l ∈ t, c l).coeff j - ∑ l ∈ t, (c l).coeff j) := by ring
    rw [e]
    exact add_mem (CoeffFiltrationBound.add_coeff_sub_mem hΦ (h i (Finset.mem_insert_self _ _))
      (CoeffFiltrationBound.sum2 hΦ hmem) hj) (ih hmem)

variable (p) in
def slopedWittFiltration [CharP S p] (hΦ : Monotone Φ.F) (α m : ℕ) : Filtration2 (WittVector p S) where
  F γ :=
    { carrier := {a | CoeffFiltrationBound p Φ α γ m a}
      add_mem' := CoeffFiltrationBound.add hΦ
      zero_mem' := CoeffFiltrationBound.topPath
      neg_mem' := CoeffFiltrationBound.neg_of_monotone_filtration hΦ }
  one := CoeffFiltrationBound.of_hasWittDegreeBound hΦ HasWittDegreeBound.one2
  mul := CoeffFiltrationBound.mul hΦ

theorem mem_sloped_witt_filtration_iff [CharP S p] (hΦ : Monotone Φ.F) :
    a ∈ (slopedWittFiltration p hΦ α m).F γ ↔ CoeffFiltrationBound p Φ α γ m a :=
  Iff.rfl

theorem sloped_witt_filtration_mono [CharP S p] (hΦ : Monotone Φ.F) :
    Monotone (slopedWittFiltration p hΦ α m).F :=
  fun _ _ h _ ha => CoeffFiltrationBound.mono hΦ ha h

end ArithBounds
