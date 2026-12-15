/- Reading edition
Constructs a multiplicative Witt vector filtration with linearly varying coefficient
bounds and controls the carry terms in addition and finite sums.
-/

module
public import P.Arithmetic.A.AuxiliaryPolynomialChartRequirements
public import Q.AdditionalResults.S.ShiftedTeichmullerExpansions

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.AuxVar
open WittAuxiliary

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : Filtration2 S} {α m : ℕ} {γ δ : ℤ}
  {a b : WittVector p S}

omit [Fact p.Prime] in
theorem WittCoeffFiltrationBound2.degree_bound_through (hΦ : Monotone Φ.F) (ha : WittCoeffFiltrationBound2 p Φ α γ m a)
    {j : ℕ} (hj : j ≤ m) :
    HasWittDegreeBound Φ (γ + α * j) j a := fun i hi =>
  hΦ (mul_le_mul_of_nonneg_right (by gcongr) (by positivity)) (ha i (hi.trans hj))

omit [Fact p.Prime] in
theorem WittCoeffFiltrationBound2.mono (hΦ : Monotone Φ.F) (ha : WittCoeffFiltrationBound2 p Φ α γ m a) (h :
    γ ≤ δ) : WittCoeffFiltrationBound2 p Φ α δ m a :=
  fun j hj => hΦ (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (ha j hj)

theorem WittCoeffFiltrationBound2.topPath : WittCoeffFiltrationBound2 p Φ α γ m (0 : WittVector p S) := fun j _ => by
  rw [WittVector.zero_coeff]
  exact zero_mem _

theorem WittCoeffFiltrationBound2.add (hΦ : Monotone Φ.F) (ha : WittCoeffFiltrationBound2 p Φ α γ m a) (hb :
    WittCoeffFiltrationBound2 p Φ α γ m b) :
    WittCoeffFiltrationBound2 p Φ α γ m (a + b) :=
  fun j hj => (HasWittDegreeBound.add (ha.degree_bound_through hΦ hj) (hb.degree_bound_through hΦ hj)) j le_rfl

theorem WittCoeffFiltrationBound2.neg2 (hΦ : Monotone Φ.F) (ha : WittCoeffFiltrationBound2 p Φ α γ m a) :
    WittCoeffFiltrationBound2 p Φ α γ m (-a) :=
  fun j hj => (HasWittDegreeBound.neg2 (ha.degree_bound_through hΦ hj)) j le_rfl

theorem WittCoeffFiltrationBound2.sum2 (hΦ : Monotone Φ.F) {ι : Type} {t : Finset ι} {c : ι → WittVector p S}
    (h : ∀ i ∈ t, WittCoeffFiltrationBound2 p Φ α γ m (c i)) : WittCoeffFiltrationBound2 p Φ α γ m (∑ i ∈ t, c i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact WittCoeffFiltrationBound2.topPath
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add hΦ (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

omit [Fact p.Prime] in
theorem WittCoeffFiltrationBound2.of_witt_degree_bound (hΦ : Monotone Φ.F) (ha : HasWittDegreeBound Φ γ m a) :
    WittCoeffFiltrationBound2 p Φ α γ m a :=
  fun j hj => hΦ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity))
    (ha j hj)

omit [Fact p.Prime] in
theorem WittCoeffFiltrationBound2.of_degree_bound_coeff_zero (hΦ : Monotone Φ.F) (ha : HasWittDegreeBound Φ γ m a) (h0 : a.coeff 0 = 0) :
    WittCoeffFiltrationBound2 p Φ α (γ - α) m a := by
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [h0]
    exact zero_mem _
  · refine hΦ (mul_le_mul_of_nonneg_right ?_ (by positivity)) (ha j hj)
    have h1 : (1 : ℤ) ≤ j := by exact_mod_cast hj0
    have hα : (0 : ℤ) ≤ α := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 hα]

theorem WittCoeffFiltrationBound2.shiftedTeich {i : ℕ} {x : S} (hx : x ∈ Φ.F ((γ + α * i) * (p : ℤ) ^ i)) :
    WittCoeffFiltrationBound2 p Φ α γ m (WittVanishing.shiftedTeich p i x) := by
  intro j _
  rw [WittVanishing.shiftedTeich_coeff]
  split_ifs with h
  · subst h
    exact hx
  · exact zero_mem _

theorem WittCoeffFiltrationBound2.congr (ha : WittCoeffFiltrationBound2 p Φ α γ m a)
    (h : WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b) : WittCoeffFiltrationBound2 p Φ α γ m b := by
  intro j hj
  have := congrArg (fun x => x.coeff ⟨j, Nat.lt_succ_of_le hj⟩) h
  simp only [WittVector.coeff_truncate] at this
  rw [← this]
  exact ha j hj

theorem WittCoeffFiltrationBound2.mul [CharP S p] (hΦ : Monotone Φ.F) (ha : WittCoeffFiltrationBound2 p Φ α γ m a)
    (hb : WittCoeffFiltrationBound2 p Φ α δ m b) :
    WittCoeffFiltrationBound2 p Φ α (γ + δ) m (a * b) := by
  refine WittCoeffFiltrationBound2.congr (a := (∑ i ∈ Finset.range (m + 1), WittVanishing.shiftedTeich p i (a.coeff i)) *
    (∑ i ∈ Finset.range (m + 1), WittVanishing.shiftedTeich p i (b.coeff i))) ?_ ?_
  · rw [Finset.sum_mul_sum]
    refine WittCoeffFiltrationBound2.sum2 hΦ fun i hi => WittCoeffFiltrationBound2.sum2 hΦ fun l hl => ?_
    rw [WittVanishing.shiftedTeich_mul_charP]
    apply WittCoeffFiltrationBound2.shiftedTeich
    have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hl' : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have h1 := Φ.pow (ha i hi') (p ^ l)
    have h2 := Φ.pow (hb l hl') (p ^ i)
    convert Φ.mul h1 h2 using 2
    push_cast
    ring
  · rw [map_mul, map_mul, ← WittVanishing.truncate_eq_sum_shiftedTeich, ← WittVanishing.truncate_eq_sum_shiftedTeich]

def slopedWittSubgroup (hΦ : Monotone Φ.F) (α : ℕ) (γ : ℤ) (m : ℕ) : AddSubgroup (WittVector p S) where
  carrier := {a | WittCoeffFiltrationBound2 p Φ α γ m a}
  add_mem' ha hb := WittCoeffFiltrationBound2.add hΦ ha hb
  zero_mem' := WittCoeffFiltrationBound2.topPath
  neg_mem' ha := WittCoeffFiltrationBound2.neg2 hΦ ha

def slopedWittFiltration2 [CharP S p] (hΦ : Monotone Φ.F) (α m : ℕ) : Filtration2 (WittVector p S) where
  F γ := slopedWittSubgroup hΦ α γ m
  one := by
    show WittCoeffFiltrationBound2 p Φ α 0 m 1
    exact WittCoeffFiltrationBound2.of_witt_degree_bound hΦ HasWittDegreeBound.one2
  mul {x y u v} hu hWitness := by
    show WittCoeffFiltrationBound2 p Φ α (x + y) m (u * v)
    exact WittCoeffFiltrationBound2.mul hΦ hu hWitness

theorem add_carry_eq_lower_coeff_add (j : ℕ) (a b : WittVector p S) :
    (a + b).coeff j - a.coeff j - b.coeff j
      = (WittVector.select (· < j) a + WittVector.select (· < j) b).coeff j := by
  classical
  let P : ℕ → Prop := fun l => l < j
  have selectionMatrix : ∀ (Q : ℕ → Prop) [DecidablePred Q] (x : WittVector p S) (l : ℕ),
      (WittVector.select Q x).coeff l = if Q l then x.coeff l else 0 := by
    intro Q _ x l
    simp [WittVector.select]
  set c := WittVector.select P a + WittVector.select P b with hc
  set a2 := WittVector.select (fun i => ¬P i) a
  set bRest := WittVector.select (fun i => ¬P i) b
  set c2 := WittVector.select (fun i => ¬P i) c
  have hi : ∀ (x : WittVector p S), ∀ l < j, (WittVector.select (fun i => ¬P i) x).coeff l = 0 := by
    intro x l hl
    rw [selectionMatrix]
    simp [P, hl]
  have e : a + b = WittVector.select P c + (c2 + (a2 + bRest)) := by
    have haSplit : WittVector.select P a + a2 = a := WittVector.select_add_select_not P a
    have hbSplit : WittVector.select P b + bRest = b := WittVector.select_add_select_not P b
    rw [← add_assoc, WittVector.select_add_select_not, hc]
    linear_combination -haSplit - hbSplit
  have hab := EquivariantBasisChanges.add_coeff_of_low_zero (hi a) (hi b)
  have hcab := EquivariantBasisChanges.add_coeff_of_low_zero (x := c2) (hi c) hab.1
  rw [e, WittVector.coeff_add_of_disjoint j, hcab.2, hab.2]
  · rw [selectionMatrix]
    simp only [P, lt_irrefl, ↓reduceIte]
    have h1 : c2.coeff j = c.coeff j := by rw [selectionMatrix]; simp [P]
    have h2 : a2.coeff j = a.coeff j := by rw [selectionMatrix]; simp [P]
    have h3 : bRest.coeff j = b.coeff j := by rw [selectionMatrix]; simp [P]
    rw [h1, h2, h3]
    ring
  · intro l
    by_cases hl : l < j
    · exact Or.inr (hcab.1 l hl)
    · left
      rw [selectionMatrix]
      simp [P, hl]

omit [Fact p.Prime] in
theorem WittCoeffFiltrationBound2.degree_bound_select_lt (hΦ : Monotone Φ.F) (ha : WittCoeffFiltrationBound2 p Φ α γ m a)
    {j : ℕ} (hj : j ≤ m) :
    HasWittDegreeBound Φ (γ - α + α * j) j (WittVector.select (· < j) a) := by
  intro l hl
  have selectionMatrix : (WittVector.select (· < j) a).coeff l = if l < j then a.coeff l else 0 := by
    simp [WittVector.select]
  rw [selectionMatrix]
  split_ifs with h
  · refine hΦ (mul_le_mul_of_nonneg_right ?_ (by positivity)) (ha l (hl.trans hj))
    have h1 : (l : ℤ) + 1 ≤ j := by exact_mod_cast h
    have hα : (0 : ℤ) ≤ α := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 hα]
  · exact zero_mem _

theorem WittCoeffFiltrationBound2.add_carry_mem (hΦ : Monotone Φ.F) (ha : WittCoeffFiltrationBound2 p Φ α γ m a)
    (hb : WittCoeffFiltrationBound2 p Φ α γ m b) {j : ℕ}
    (hj : j ≤ m) : (a + b).coeff j - a.coeff j - b.coeff j ∈ Φ.F ((γ - α + α * j) * (p : ℤ) ^ j) := by
  rw [add_carry_eq_lower_coeff_add]
  exact (HasWittDegreeBound.add (ha.degree_bound_select_lt hΦ hj) (hb.degree_bound_select_lt hΦ hj)) j le_rfl

theorem WittCoeffFiltrationBound2.sum_carry_mem (hΦ : Monotone Φ.F) {ι : Type} (t : Finset ι) (c : ι → WittVector p S)
    (h : ∀ i ∈ t, WittCoeffFiltrationBound2 p Φ α γ m (c i)) {j : ℕ} (hj : j ≤ m) :
    (∑ i ∈ t, c i).coeff j - ∑ i ∈ t, (c i).coeff j ∈ Φ.F ((γ - α + α * j) * (p : ℤ) ^ j) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, WittVector.zero_coeff, sub_self]
    exact zero_mem _
  | insert i t hi ih =>
    have hmem : ∀ l ∈ t, WittCoeffFiltrationBound2 p Φ α γ m (c l) := fun l hl => h l (Finset.mem_insert_of_mem hl)
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have e : (c i + ∑ l ∈ t, c l).coeff j - ((c i).coeff j + ∑ l ∈ t, (c l).coeff j)
        = ((c i + ∑ l ∈ t, c l).coeff j - (c i).coeff j - (∑ l ∈ t, c l).coeff j)
          + ((∑ l ∈ t, c l).coeff j - ∑ l ∈ t, (c l).coeff j) := by ring
    rw [e]
    exact add_mem (WittCoeffFiltrationBound2.add_carry_mem hΦ (h i (Finset.mem_insert_self _ _))
        (WittCoeffFiltrationBound2.sum2 hΦ hmem) hj)
      (ih hmem)

end ArithmeticCore.UniformSelection.AuxVar

theorem ArithmeticCore.UniformSelection.AuxVar.sloped_witt_filtration_properties : ∀ (p : ℕ) [Fact p.Prime],
    ArithmeticCore.UniformSelection.AuxVar.SlopedWittFiltrationProperties p := by
  intro p _ S _ _ Φ α m hΦ
  refine ⟨⟨slopedWittFiltration2 hΦ α m, fun γ δ h a ha => WittCoeffFiltrationBound2.mono hΦ ha h, fun γ a => Iff.rfl⟩,
    fun γ a ha => ⟨WittCoeffFiltrationBound2.of_witt_degree_bound hΦ ha, fun h0 =>
        WittCoeffFiltrationBound2.of_degree_bound_coeff_zero hΦ ha h0⟩,
    fun γ ι t c hc j _ hjm => WittCoeffFiltrationBound2.sum_carry_mem hΦ t c hc hjm⟩
