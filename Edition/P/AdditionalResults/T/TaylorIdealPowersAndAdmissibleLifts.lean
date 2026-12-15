/- Reading edition
Combines admissible lifts, prime ideal membership and first Taylor coefficients to bound
the 4c-th power of the maximal ideal modulo every power of that ideal.
-/

import Mathlib
import P.AdditionalResults.P.ProjectedDerivationIdealFiltration
import P.AdditionalResults.D.DividedDerivationTaylorHom
import P.AdditionalResults.A.AnalyticStabilizerTranslation
import P.AdditionalResults.S.ShiftedCubicsAndStabilizerCoordinates

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.PeriodMethod.ZeroEstimateAuxiliaries

open CyclicIsogenyBounds.PeriodMethod CyclicIsogenyBounds.PeriodMethod.Z

noncomputable section

section PowerSeries

variable {m : ℕ}

def zeroInitialVariables (f : MvPowerSeries (Fin m) ℂ) (j : ℕ) : MvPowerSeries (Fin m) ℂ :=
  fun d => if ∀ i : Fin m, (i : ℕ) < j → d i = 0 then f d else 0

theorem zero_initial_variables_zero (f : MvPowerSeries (Fin m) ℂ) : zeroInitialVariables f 0 = f := by
  funext d
  simp [zeroInitialVariables]

theorem zero_all_variables_of_mem_maximal (f : MvPowerSeries (Fin m) ℂ) (hf : f ∈ hSupportCond m) : zeroInitialVariables f m = 0 := by
  funext d
  simp only [zeroInitialVariables]
  split_ifs with hd
  · have : d = 0 := by
      ext i
      exact hd i i.2
    subst this
    have := hf
    simp only [hSupportCond, RingHom.mem_ker] at this
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff] at this
    exact this
  · rfl

theorem X_dvd_successive_restriction_sub (f : MvPowerSeries (Fin m) ℂ) (j : Fin m) :
    MvPowerSeries.X j ∣ zeroInitialVariables f j - zeroInitialVariables f (j + 1) := by
  rw [MvPowerSeries.X_dvd_iff]
  intro d hd
  rw [map_sub, MvPowerSeries.coeff_apply, MvPowerSeries.coeff_apply]
  simp only [zeroInitialVariables]
  have e : (∀ i : Fin m, (i : ℕ) < j → d i = 0) ↔ (∀ i : Fin m, (i : ℕ) < j + 1 → d i = 0) := by
    constructor
    · intro h i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
      · exact h i hi
      · rw [show i = j from Fin.ext hi]
        exact hd
    · intro h i hi
      exact h i (by omega)
  by_cases h1 : ∀ i : Fin m, (i : ℕ) < j → d i = 0
  · rw [if_pos h1, if_pos (e.mp h1), sub_self]
  · rw [if_neg h1, if_neg (fun h => h1 (e.mpr h)), sub_self]

theorem linear_coeff_X_mul (j : Fin m) (q : MvPowerSeries (Fin m) ℂ) :
    MvPowerSeries.coeff (Finsupp.single j 1) (MvPowerSeries.X j * q) =
      MvPowerSeries.constantCoeff q := by
  rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul, if_pos le_rfl, tsub_self, one_mul,
    MvPowerSeries.coeff_zero_eq_constantCoeff]

theorem exists_linear_decomposition (f : MvPowerSeries (Fin m) ℂ) (hf : f ∈ hSupportCond m) :
    ∃ q : Fin m → MvPowerSeries (Fin m) ℂ, f = ∑ j, MvPowerSeries.X j * q j ∧
      ∀ j, MvPowerSeries.constantCoeff (q j) = MvPowerSeries.coeff (Finsupp.single j 1) f := by
  choose q hq using fun j : Fin m => X_dvd_successive_restriction_sub f j
  refine ⟨q, ?_, fun j => ?_⟩
  · have h1 : ∑ j : Fin m, MvPowerSeries.X j * q j = ∑ j : Fin m, (zeroInitialVariables f j - zeroInitialVariables f (j + 1)) :=
      Finset.sum_congr rfl fun j _ => (hq j).symm
    rw [h1, Fin.sum_univ_eq_sum_range (fun j => zeroInitialVariables f j - zeroInitialVariables f (j + 1)) m,
      Finset.sum_range_sub', zero_initial_variables_zero, zero_all_variables_of_mem_maximal f hf, sub_zero]
  · rw [← linear_coeff_X_mul, ← hq j, map_sub, MvPowerSeries.coeff_apply,
      MvPowerSeries.coeff_apply]
    simp only [zeroInitialVariables]
    have h1 : ∀ i : Fin m, (i : ℕ) < j → (Finsupp.single j 1 : Fin m →₀ ℕ) i = 0 := by
      intro i hi
      rw [Finsupp.single_apply, if_neg]
      intro e
      rw [e] at hi
      exact lt_irrefl _ hi
    have h2 : ¬ ∀ i : Fin m, (i : ℕ) < j + 1 → (Finsupp.single j 1 : Fin m →₀ ℕ) i = 0 := by
      intro h
      have := h j (Nat.lt_succ_self _)
      simp at this
    rw [if_pos h1, if_neg h2, sub_zero, MvPowerSeries.coeff_apply]

theorem X_mem_maximal_ideal (j : Fin m) : (MvPowerSeries.X j : MvPowerSeries (Fin m) ℂ) ∈ hSupportCond m := by
  simp [hSupportCond, RingHom.mem_ker, MvPowerSeries.constantCoeff_X]

theorem mem_maximal_sq_of_linear_coeff_zero (f : MvPowerSeries (Fin m) ℂ) (hf : f ∈ hSupportCond m)
    (hLinearCoeffZero : ∀ j, MvPowerSeries.coeff (Finsupp.single j 1) f = 0) : f ∈ hSupportCond m ^ 2 := by
  obtain ⟨q, rfl, hq⟩ := exists_linear_decomposition f hf
  refine Ideal.sum_mem _ fun j _ => ?_
  rw [pow_two]
  refine Ideal.mul_mem_mul (X_mem_maximal_ideal j) ?_
  simp only [hSupportCond, RingHom.mem_ker]
  rw [hq j, hLinearCoeffZero j]

theorem maximal_le_sup_pow_of_square (H : Ideal (MvPowerSeries (Fin m) ℂ)) (h2 : hSupportCond m ≤ H ⊔ hSupportCond m ^ 2) :
    ∀ k : ℕ, hSupportCond m ≤ H ⊔ hSupportCond m ^ k := by
  intro k
  induction k with
  | zero => rw [pow_zero, Ideal.one_eq_top, sup_top_eq]; exact le_top
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      rw [pow_one]
      exact le_sup_right
    calc hSupportCond m ≤ H ⊔ hSupportCond m ^ 2 := h2
      _ = H ⊔ hSupportCond m * hSupportCond m := by rw [pow_two]
      _ ≤ H ⊔ hSupportCond m * (H ⊔ hSupportCond m ^ k) := sup_le_sup_left (Ideal.mul_mono_right ih) _
      _ = H ⊔ (hSupportCond m * H ⊔ hSupportCond m * hSupportCond m ^ k) := by rw [Ideal.mul_sup]
      _ ≤ H ⊔ hSupportCond m ^ (k + 1) := by
        refine sup_le le_sup_left (sup_le ?_ ?_)
        · exact le_sup_of_le_left Ideal.mul_le_right
        · rw [← pow_succ']
          exact le_sup_right

end PowerSeries

section Ideals

variable {R : Type} [CommRing R]

theorem sup_pow_le_pow_sup (H B : Ideal R) : ∀ N : ℕ, 1 ≤ N → (H ⊔ B) ^ N ≤ H ^ N ⊔ B := by
  intro N hN
  induction N with
  | zero => omega
  | succ N ih =>
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0
      simp
    calc (H ⊔ B) ^ (N + 1) = (H ⊔ B) ^ N * (H ⊔ B) := pow_succ _ _
      _ ≤ (H ^ N ⊔ B) * (H ⊔ B) := Ideal.mul_mono_left (ih h0)
      _ ≤ H ^ (N + 1) ⊔ B := by
        rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup, ← pow_succ]
        exact sup_le (sup_le le_sup_left (le_sup_of_le_right Ideal.mul_le_right))
          (le_sup_of_le_right (sup_le Ideal.mul_le_left Ideal.mul_le_left))

open Pointwise in
theorem span_pow_le_span_pow {ι : Type} [Fintype ι] [DecidableEq ι] (hh : ι → R) (c n : ℕ) (hc : 1 ≤ c)
    (hn : Fintype.card ι * (c - 1) < n) :
    Ideal.span (Set.range hh) ^ n ≤ Ideal.span (Set.range fun i => hh i ^ c) := by
  have e : Ideal.span (Set.range hh) ^ n = Submodule.span R (Set.range hh ^ n) :=
    Submodule.span_pow _ n
  rw [e]
  refine Submodule.span_le.mpr ?_
  intro a ha
  obtain ⟨f, rfl⟩ := Set.mem_pow.mp ha
  have hf : ∀ x : Fin n, ∃ y, hh y = (f x : R) := fun x => (f x).2
  choose g hg using hf
  rw [List.prod_ofFn]
  have e2 : ∏ x : Fin n, (f x : R) = ∏ x : Fin n, hh (g x) :=
    Finset.prod_congr rfl fun x _ => (hg x).symm
  rw [e2]
  have hcard : Fintype.card ι * (c - 1) < Fintype.card (Fin n) := by simpa using hn
  obtain ⟨y, hy⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card g hcard
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun x => g x = y)]
  have hProdFiber : ∏ x ∈ Finset.univ.filter (fun x => g x = y), hh (g x) =
      hh y ^ (Finset.univ.filter (fun x => g x = y)).card := by
    rw [Finset.prod_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2], Finset.prod_const]
  rw [hProdFiber]
  have hPowCard : hh y ^ (Finset.univ.filter (fun x => g x = y)).card =
      hh y ^ c * hh y ^ ((Finset.univ.filter (fun x => g x = y)).card - c) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hPowCard, mul_assoc]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨y, rfl⟩)

end Ideals

section Exp

variable {l : ℂ} (Λ : PeriodData l) {m : ℕ} (u : Fin m → Fin 4 → ℂ)

theorem fold_deriv_zero (L : List (Fin m)) (b : ArithmeticCompatibleForms) :
    (L.foldr (fun j g => (⇑(Λ.coordWeight (u j)))^[(0 : Fin m →₀ ℕ) j] ∘ g) id) b = b := by
  induction L with
  | nil => rfl
  | cons j L ih =>
    rw [List.foldr_cons, Function.comp_apply, ih, Finsupp.coe_zero, Pi.zero_apply,
      Function.iterate_zero, id]

theorem fold_deriv_single (k : Fin m) (L : List (Fin m)) (hL : L.Nodup) (b : ArithmeticCompatibleForms) :
    (L.foldr (fun j g => (⇑(Λ.coordWeight (u j)))^[(Finsupp.single k 1 : Fin m →₀ ℕ) j] ∘ g) id) b =
      if k ∈ L then Λ.coordWeight (u k) b else b := by
  induction L with
  | nil => simp
  | cons j L ih =>
    rw [List.foldr_cons, Function.comp_apply, ih (List.nodup_cons.mp hL).2]
    by_cases hjk : j = k
    · subst hjk
      have hk : j ∉ L := (List.nodup_cons.mp hL).1
      rw [if_neg hk, if_pos List.mem_cons_self, Finsupp.single_eq_same, Function.iterate_one]
    · have h0 : (Finsupp.single k 1 : Fin m →₀ ℕ) j = 0 := by
        rw [Finsupp.single_apply, if_neg (Ne.symm hjk)]
      rw [h0, Function.iterate_zero, id]
      by_cases hkMem9 : k ∈ L
      · rw [if_pos hkMem9, if_pos (List.mem_cons_of_mem _ hkMem9)]
      · rw [if_neg hkMem9, if_neg]
        intro hk
        rcases List.mem_cons.mp hk with hk | hk
        · exact hjk hk.symm
        · exact hkMem9 hk

theorem constant_coeff_directional_taylor2 (w : Fin 4 → ℂ) (b : ArithmeticCompatibleForms) :
    MvPowerSeries.constantCoeff (directionalTaylorSeries Λ u w b) = MvPolynomial.aeval (Λ.energy w) b := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, MvPowerSeries.coeff_apply]
  simp only [directionalTaylorSeries, formalTaylorSeries2, multiDeriv, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [fold_deriv_zero]
  simp

theorem linear_coeff_directional_taylor2 (w : Fin 4 → ℂ) (b : ArithmeticCompatibleForms) (k : Fin m) :
    MvPowerSeries.coeff (Finsupp.single k 1) (directionalTaylorSeries Λ u w b) =
      MvPolynomial.aeval (Λ.energy w) (Λ.coordWeight (u k) b) := by
  rw [MvPowerSeries.coeff_apply]
  simp only [directionalTaylorSeries, formalTaylorSeries2, multiDeriv, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [fold_deriv_single Λ u k _ (List.nodup_finRange m), if_pos (List.mem_finRange k)]
  have : ∏ j : Fin m, (((Finsupp.single k 1 : Fin m →₀ ℕ) j).factorial : ℂ) = 1 := by
    refine Finset.prod_eq_one fun j _ => ?_
    rw [Finsupp.single_apply]
    split_ifs <;> simp
  rw [this, inv_one, one_mul]

theorem directional_taylor_mul_pow (w : Fin 4 → ℂ) (a b : ArithmeticCompatibleForms) (c : ℕ) :
    directionalTaylorSeries Λ u w (a * b ^ c) = directionalTaylorSeries Λ u w a * directionalTaylorSeries Λ u w b ^ c := by
  show TaylorSeries2.taylorSeriesRingHom _ _ (a * b ^ c) =
    TaylorSeries2.taylorSeriesRingHom _ _ a * TaylorSeries2.taylorSeriesRingHom _ _ b ^ c
  rw [map_mul, map_pow]

end Exp

section Points

variable {l : ℂ} (Λ : PeriodData l)

theorem uniformization_x_coord (z : Fin 4 → ℂ) (i : Fin 4) : Λ.energy z (Fin.castAdd 4 i) = Λ.shiftedWeierstrassX3 i (z i) := by
  unfold PeriodData.energy
  exact Fin.addCases_left _

theorem uniformization_y_coord (z : Fin 4 → ℂ) (i : Fin 4) : Λ.energy z (Fin.natAdd 4 i) = Λ.weierstrassY3 i (z i) := by
  unfold PeriodData.energy
  exact Fin.addCases_right _

theorem uniformized_x_add_period (i : Fin 4) (x t : ℂ) (ht : t ∈ (Λ.matrixBlock i).lattice) :
    Λ.shiftedWeierstrassX3 i (x + t) = Λ.shiftedWeierstrassX3 i x := by
  simp only [PeriodData.shiftedWeierstrassX3]
  rw [PeriodPair.weierstrassP_add_coe (Λ.matrixBlock i) x ⟨t, ht⟩]

theorem wp_eq_imp_sub_or_add_mem_lattice (hinj : WeierstrassPairInjectiveModLattice) (L : PeriodPair) (a b : ℂ) (ha : a ∉ L.lattice) (hb : b ∉ L.lattice)
    (hab : PeriodPair.weierstrassP L a = PeriodPair.weierstrassP L b) :
    a - b ∈ L.lattice ∨ a + b ∈ L.lattice := by
  have h1 := L.derivWeierstrassP_sq a ha
  have h2 := L.derivWeierstrassP_sq b hb
  rw [hab] at h1
  have : (PeriodPair.derivWeierstrassP L a - PeriodPair.derivWeierstrassP L b) *
      (PeriodPair.derivWeierstrassP L a + PeriodPair.derivWeierstrassP L b) = 0 := by
    linear_combination h1 - h2
  rcases mul_eq_zero.mp this with h | h
  · exact Or.inl (hinj L a b ha hb hab (by linear_combination h))
  · right
    have hnb : -b ∉ L.lattice := fun hh => hb (by simpa using L.lattice.neg_mem hh)
    have := hinj L a (-b) ha hnb (by rw [L.weierstrassP_neg]; exact hab)
      (by rw [L.derivWeierstrassP_neg]; linear_combination h)
    simpa using this

def excludedValues (v γ p1 : Fin 4 → ℂ) (Γ : Finset (Fin 4 → ℂ)) (i : Fin 4) : Finset ℂ :=
  insert (-v i) (insert (γ i + p1 i)
    (Γ.image (fun g => γ i - g i) ∪ Γ.image (fun g => 2 * p1 i + γ i + g i)))

variable (p : Ideal ArithmeticCompatibleForms) {J : Finset (Fin 4)} (h : IsCompl (coordinateSubspace J) (Stab Λ p))
  (Γ : Finset (Fin 4 → ℂ)) (p1 γ la : Fin 4 → ℂ)

theorem exceptional_shift_mem_lattice (hV0 : ∀ (i : Fin 4) (c : ℂ), periodVariable i - MvPolynomial.C c ∈ p → ∀ w ∈ Stab Λ p, w i = 0)
    (hΓ : ∀ g ∈ Γ, ∃ la ∈ Λ.productPeriodLattice, proj h la = g) (hG : GeneralPosition2 Λ p J Γ p1) (hla : la ∈ Λ.productPeriodLattice)
    (hγ : proj h la = γ) (i : Fin 4) (t : ℂ) (ht : t ∈ excludedValues (la - γ) γ p1 Γ i)
    (hφ : periodVariable i - MvPolynomial.C (Λ.shiftedWeierstrassX3 i t) ∈ p) : t ∈ (Λ.matrixBlock i).lattice := by
  have hw := hV0 i _ hφ
  have hGammaLattice : ∀ g ∈ Γ, g i ∈ (Λ.matrixBlock i).lattice := by
    intro g hg
    obtain ⟨la', hLaPrimeMem, rfl⟩ := hΓ g hg
    have h0 := hw _ (proj_mem_and_sub_mem h la').2
    rw [Pi.sub_apply, sub_eq_zero] at h0
    rw [← h0]
    exact hLaPrimeMem i (Set.mem_univ i)
  have hDiffZero : (la - γ) i = 0 := hw _ (by rw [← hγ]; exact (proj_mem_and_sub_mem h la).2)
  have hGammaMem3 : γ i ∈ (Λ.matrixBlock i).lattice := by
    rw [Pi.sub_apply, sub_eq_zero] at hDiffZero
    rw [← hDiffZero]
    exact hla i (Set.mem_univ i)
  have hp1 : i ∉ J → p1 i = 0 := fun hi => hG.1 i hi
  simp only [excludedValues, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at ht
  rcases ht with rfl | rfl | ⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩
  · rw [hDiffZero, neg_zero]
    exact (Λ.matrixBlock i).lattice.zero_mem
  · by_cases hi : i ∈ J
    · exfalso
      apply ((hG.2 i hi).2 _ hφ).2.1
      rw [add_comm, uniformized_x_add_period Λ i _ _ hGammaMem3]
    · rw [hp1 hi, add_zero]
      exact hGammaMem3
  · exact (Λ.matrixBlock i).lattice.sub_mem hGammaMem3 (hGammaLattice g hg)
  · by_cases hi : i ∈ J
    · exfalso
      apply ((hG.2 i hi).2 _ hφ).2.2
      rw [add_assoc, uniformized_x_add_period Λ i _ _ ((Λ.matrixBlock i).lattice.add_mem hGammaMem3 (hGammaLattice g hg))]
    · rw [hp1 hi, mul_zero, zero_add]
      exact (Λ.matrixBlock i).lattice.add_mem hGammaMem3 (hGammaLattice g hg)

open Classical in
def branchSelector (i : Fin 4) (t : ℂ) : ArithmeticCompatibleForms :=
  if periodVariable i - MvPolynomial.C (Λ.shiftedWeierstrassX3 i t) ∈ p then 1 else periodVariable i - MvPolynomial.C (Λ.shiftedWeierstrassX3 i t)

def hParam3 : ArithmeticCompatibleForms := ∏ i : Fin 4, ∏ t ∈ excludedValues (la - γ) γ p1 Γ i, branchSelector Λ p i t

theorem avoidance_product_not_mem_prime [p.IsPrime] : hParam3 Λ p Γ p1 γ la ∉ p := by
  intro hmem
  obtain ⟨i, _, hi⟩ := (Ideal.IsPrime.prod_mem_iff).mp hmem
  obtain ⟨t, _, ht⟩ := (Ideal.IsPrime.prod_mem_iff).mp hi
  unfold branchSelector at ht
  split_ifs at ht with h1
  · exact (Ideal.IsPrime.ne_top ‹_›) ((Ideal.eq_top_iff_one _).mpr ht)
  · exact h1 ht

theorem card_avoiding_permutations_bound (hV0 : ∀ (i : Fin 4) (c : ℂ), periodVariable i - MvPolynomial.C c ∈ p → ∀ w ∈ Stab Λ p, w i = 0)
    (hΓ : ∀ g ∈ Γ, ∃ la ∈ Λ.productPeriodLattice, proj h la = g) (hG : GeneralPosition2 Λ p J Γ p1) (hla : la ∈ Λ.productPeriodLattice)
    (hγ : proj h la = γ) (P : Fin 8 → ℂ) (hP : MvPolynomial.aeval P (hParam3 Λ p Γ p1 γ la) ≠ 0)
    (z' : Fin 4 → ℂ) (hz' : ∀ i, z' i ∉ (Λ.matrixBlock i).lattice)
    (hx : ∀ i, Λ.shiftedWeierstrassX3 i (z' i) = P (Fin.castAdd 4 i)) :
    ∀ i, ∀ t ∈ excludedValues (la - γ) γ p1 Γ i, z' i - t ∉ (Λ.matrixBlock i).lattice := by
  intro i t ht hmem
  unfold hParam3 at hP
  rw [map_prod] at hP
  have h1 := (Finset.prod_ne_zero_iff.mp hP) i (Finset.mem_univ i)
  rw [map_prod] at h1
  have h2 := (Finset.prod_ne_zero_iff.mp h1) t ht
  unfold branchSelector at h2
  split_ifs at h2 with hφ
  · have hCoord := exceptional_shift_mem_lattice Λ p h Γ p1 γ la hV0 hΓ hG hla hγ i t ht hφ
    apply hz' i
    have := (Λ.matrixBlock i).lattice.add_mem hmem hCoord
    rwa [sub_add_cancel] at this
  · apply h2
    have e1 : Λ.shiftedWeierstrassX3 i (z' i) = Λ.shiftedWeierstrassX3 i t := by
      have := uniformized_x_add_period Λ i t _ hmem
      rwa [add_sub_cancel] at this
    simp [periodVariable, ← hx i, e1]

theorem lift (hon : WeierstrassPairSurjectivity) (hLambdaLe2 : curveIdeal Λ ≤ p) (P : Fin 8 → ℂ)
    (hP : P ∈ MvPolynomial.zeroLocus ℂ p) :
    ∃ z' : Fin 4 → ℂ, (∀ i, z' i ∉ (Λ.matrixBlock i).lattice) ∧ Λ.energy z' = P := by
  have key : ∀ i : Fin 4, ∃ z : ℂ, z ∉ (Λ.matrixBlock i).lattice ∧
      PeriodPair.weierstrassP (Λ.matrixBlock i) z = P (Fin.castAdd 4 i) + legendreA2Coeff l / 3 ∧
      PeriodPair.derivWeierstrassP (Λ.matrixBlock i) z = 2 * P (Fin.natAdd 4 i) := by
    intro i
    have hc := (MvPolynomial.mem_zeroLocus_iff.mp hP) _ (hLambdaLe2 (Ideal.subset_span ⟨i, rfl⟩))
    simp only [map_sub, map_pow, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
      AlgHom.commutes, conicParam, periodVariable, MvPolynomial.aeval_X, PeriodData.toPoint2, ad_cube_zero_real_cast, Algebra.algebraMap_self,
      RingHom.id_apply] at hc
    exact hon (Λ.matrixBlock i) _ _ (by linear_combination 4 * hc)
  choose z' hz' using key
  refine ⟨z', fun i => (hz' i).1, ?_⟩
  funext k
  refine Fin.addCases (m := 4) (n := 4) (fun i => ?_) (fun i => ?_) k
  · rw [uniformization_x_coord]
    simp only [PeriodData.shiftedWeierstrassX3, (hz' i).2.1]
    ring
  · rw [uniformization_y_coord]
    simp only [PeriodData.weierstrassY3, (hz' i).2.2]
    ring

theorem not_mem_lattice_of_add_period {L : PeriodPair} {y x : ℂ} (hx : x ∈ L.lattice) (hy : y + x ∉ L.lattice) :
    y ∉ L.lattice := fun h => hy (L.lattice.add_mem h hx)

theorem exists_admissible_preimage (hSetup2 : ZeroSetStableUnderTranslation) (hinj : WeierstrassPairInjectiveModLattice) (hon : WeierstrassPairSurjectivity)
    (hV0 : ∀ (i : Fin 4) (c : ℂ), periodVariable i - MvPolynomial.C c ∈ p → ∀ w ∈ Stab Λ p, w i = 0)
    (hΓ : ∀ g ∈ Γ, ∃ la ∈ Λ.productPeriodLattice, proj h la = g) (hG : GeneralPosition2 Λ p J Γ p1) (hLambdaLe2 : curveIdeal Λ ≤ p)
    (hla : la ∈ Λ.productPeriodLattice) (hγ : proj h la = γ) (P : Fin 8 → ℂ)
    (hP : P ∈ MvPolynomial.zeroLocus ℂ p) (hEvalNe31 : MvPolynomial.aeval P (hParam3 Λ p Γ p1 γ la) ≠ 0) :
    ∃ z, IsAdmissibleExtension Λ p J Γ p1 z ∧ Λ.energy (z + γ) = P := by
  obtain ⟨z', hzPrime, hψ⟩ := lift Λ p hon hLambdaLe2 P hP
  have hx : ∀ i, Λ.shiftedWeierstrassX3 i (z' i) = P (Fin.castAdd 4 i) := fun i => by rw [← hψ, uniformization_x_coord]
  have hav := card_avoiding_permutations_bound Λ p h Γ p1 γ la hV0 hΓ hG hla hγ P hEvalNe31 z' hzPrime hx
  have hDiffStab : la - γ ∈ Stab Λ p := by rw [← hγ]; exact (proj_mem_and_sub_mem h la).2
  have hLaLattice : ∀ i, la i ∈ (Λ.matrixBlock i).lattice := fun i => hla i (Set.mem_univ i)
  have m1 : ∀ i, -(la - γ) i ∈ excludedValues (la - γ) γ p1 Γ i := fun i => Finset.mem_insert_self _ _
  have hShiftMem : ∀ i, γ i + p1 i ∈ excludedValues (la - γ) γ p1 Γ i :=
    fun i => Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hSubMem : ∀ i, ∀ g ∈ Γ, γ i - g i ∈ excludedValues (la - γ) γ p1 Γ i := fun i g hg =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hg)))
  have hSumMem : ∀ i, ∀ g ∈ Γ, 2 * p1 i + γ i + g i ∈ excludedValues (la - γ) γ p1 Γ i := fun i g hg =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun g => 2 * p1 i + γ i + g i) hg)))
  have hShiftedSpec : avoidsCoordinateLattices Λ (z' + (la - γ)) := by
    intro i hi
    apply hav i _ (m1 i)
    have : z' i - -(la - γ) i = (z' + (la - γ)) i := by simp only [Pi.add_apply, Pi.sub_apply]; ring
    rw [this]
    exact hi
  have hZMemSet : z' ∈ scaledOrbitSet Λ p := ⟨hzPrime, fun b hb => by
    rw [hψ]
    exact (MvPolynomial.mem_zeroLocus_iff.mp hP) b hb⟩
  have hShifted := hSetup2 l Λ p z' (la - γ) hZMemSet hDiffStab hShiftedSpec
  have hSubDecomp : z' - γ = (z' + (la - γ)) + -la := by abel
  have hfz : avoidsCoordinateLattices Λ (z' - γ) := by
    intro i hi
    apply hShiftedSpec i
    have : (z' + (la - γ)) i = (z' - γ) i + la i := by simp only [Pi.add_apply, Pi.sub_apply]; ring
    rw [this]
    exact (Λ.matrixBlock i).lattice.add_mem hi (hLaLattice i)
  have hfp : avoidsCoordinateLattices Λ (z' - γ - p1) := by
    intro i hi
    apply hav i _ (hShiftMem i)
    have : (z' - γ - p1) i = z' i - (γ i + p1 i) := by simp only [Pi.sub_apply]; ring
    rwa [this] at hi
  refine ⟨z' - γ, ⟨⟨hfz, fun b hb => ?_⟩, hfp, fun g hg => ⟨?_, fun i hi heq => ?_⟩⟩, by rw [sub_add_cancel]; exact hψ⟩
  · rw [hSubDecomp, uniformization_add_lattice Λ _ _ (Λ.productPeriodLattice.neg_mem hla)]
    exact hShifted.2 b hb
  · intro i hi
    apply hav i _ (hSubMem i g hg)
    have : (z' - γ + g) i = z' i - (γ i - g i) := by simp only [Pi.add_apply, Pi.sub_apply]; ring
    rwa [this] at hi
  · have ha : (z' - γ) i - p1 i ∉ (Λ.matrixBlock i).lattice := by
      have := hfp i
      simpa only [Pi.sub_apply] using this
    have hb : p1 i + g i ∉ (Λ.matrixBlock i).lattice := by
      intro hb
      apply (hG.2 i hi).1 g hg
      rw [two_mul]
      exact (Λ.matrixBlock i).lattice.add_mem hb hb
    have hw : PeriodPair.weierstrassP (Λ.matrixBlock i) ((z' - γ) i - p1 i) =
        PeriodPair.weierstrassP (Λ.matrixBlock i) (p1 i + g i) := by
      simp only [PeriodData.shiftedWeierstrassX3] at heq
      linear_combination -heq
    rcases wp_eq_imp_sub_or_add_mem_lattice hinj (Λ.matrixBlock i) _ _ ha hb hw with h1 | h1
    · apply hav i _ (hSumMem i g hg)
      have : (z' - γ) i - p1 i - (p1 i + g i) = z' i - (2 * p1 i + γ i + g i) := by
        simp only [Pi.sub_apply]; ring
      rwa [this] at h1
    · apply hav i _ (hSubMem i g hg)
      have : (z' - γ) i - p1 i + (p1 i + g i) = z' i - (γ i - g i) := by
        simp only [Pi.sub_apply]; ring
      rwa [this] at h1

theorem mem_prime_of_admissible_vanishing (hSetup2 : ZeroSetStableUnderTranslation) (hinj : WeierstrassPairInjectiveModLattice) (hon : WeierstrassPairSurjectivity) [hp : p.IsPrime]
    (hV0 : ∀ (i : Fin 4) (c : ℂ), periodVariable i - MvPolynomial.C c ∈ p → ∀ w ∈ Stab Λ p, w i = 0)
    (hΓ : ∀ g ∈ Γ, ∃ la ∈ Λ.productPeriodLattice, proj h la = g) (hG : GeneralPosition2 Λ p J Γ p1) (hLambdaLe2 : curveIdeal Λ ≤ p)
    (hla : la ∈ Λ.productPeriodLattice) (hγ : proj h la = γ) (e : ArithmeticCompatibleForms) (he : e ∉ p) (q : ArithmeticCompatibleForms)
    (hq : ∀ z, IsAdmissibleExtension Λ p J Γ p1 z → MvPolynomial.aeval (Λ.energy (z + γ)) e ≠ 0 →
      MvPolynomial.aeval (Λ.energy (z + γ)) q = 0) : q ∈ p := by
  have hmem : e * hParam3 Λ p Γ p1 γ la * q ∈
      MvPolynomial.vanishingIdeal ℂ (MvPolynomial.zeroLocus ℂ p) := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro P hP
    rw [map_mul, map_mul]
    by_cases h1 : MvPolynomial.aeval P (hParam3 Λ p Γ p1 γ la) = 0
    · rw [h1, mul_zero, zero_mul]
    obtain ⟨z, hz, rfl⟩ := exists_admissible_preimage Λ p h Γ p1 γ la hSetup2 hinj hon hV0 hΓ hG hLambdaLe2 hla hγ P hP h1
    by_cases h2 : MvPolynomial.aeval (Λ.energy (z + γ)) e = 0
    · rw [h2, zero_mul, zero_mul]
    · rw [hq z hz h2, mul_zero]
  rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical, hp.radical] at hmem
  rcases hp.mem_or_mem hmem with h1 | h1
  · rcases hp.mem_or_mem h1 with h2 | h2
    · exact absurd h2 he
    · exact absurd h2 (avoidance_product_not_mem_prime Λ p Γ p1 γ la)
  · exact h1

theorem directional_deriv_sum_smul {m : ℕ} (cc : Fin m → ℂ) (u : Fin m → Fin 4 → ℂ) (b : ArithmeticCompatibleForms) (s : Finset (Fin m)) :
    Λ.coordWeight (∑ j ∈ s, cc j • u j) b = ∑ j ∈ s, cc j • Λ.coordWeight (u j) b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Z.derivation_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Z.derivation_add2, Derivation.add_apply, Z.directional_deriv_smul,
      Derivation.smul_apply, ih]

end Points

end

end CyclicIsogenyBounds.PeriodMethod.ZeroEstimateAuxiliaries

namespace CyclicIsogenyBounds.PeriodMethod

open CyclicIsogenyBounds.PeriodMethod.Z CyclicIsogenyBounds.PeriodMethod.ZeroEstimateAuxiliaries

theorem maximal_pow_le_taylor_ideal_sup_pow : Z.TaylorIdealPowerContainmentModPowers := by
  intro hon hinj l Λ F n c p e J h Γ p1 m u hprime hLambdaLe2 hInput he hep _ hm hu hli hΓ hG γ hGammaMem5 k
  classical
  obtain ⟨la, hla, hγ⟩ := hΓ γ hGammaMem5
  have hV0 := stabilizer_coord_zero_of_fixed_x hinj l Λ p hprime hLambdaLe2
  have hc : 1 ≤ c := by
    by_contra hc0
    have hCZero : c = 0 := by omega
    subst hCZero
    apply he
    apply hInput
    apply hep
    rw [pow_zero, Ideal.one_eq_top, Ideal.mul_top]
    exact Ideal.mem_span_singleton_self e
  have K := mem_prime_of_admissible_vanishing Λ p h Γ p1 γ la zero_set_stable_under_translation hinj hon hV0 hΓ hG hLambdaLe2 hla hγ e he
  let liftSet : Set (Fin m → ℂ) := {x | ∃ b z, b ∈ p ∧ IsAdmissibleExtension Λ p J Γ p1 z ∧
    MvPolynomial.aeval (Λ.energy (z + γ)) e ≠ 0 ∧
    x = fun j => MvPolynomial.aeval (Λ.energy (z + γ)) (Λ.coordWeight (u j) b)}
  have hSpanTop : Submodule.span ℂ liftSet = ⊤ := by
    by_contra hNonzero
    obtain ⟨f, hfNeZero, hMapBot⟩ :=
      Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hNonzero) inferInstance
    let cc : Fin m → ℂ := fun i => f (fun j => if i = j then 1 else 0)
    have hSumMem6 : (∑ j, cc j • u j) ∈ coordinateSubspace J :=
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hu j)
    have hSumStab : (∑ j, cc j • u j) ∈ Stab Λ p := by
      intro b hb
      refine K _ fun z hz hzCond => ?_
      have hx : (fun j => MvPolynomial.aeval (Λ.energy (z + γ)) (Λ.coordWeight (u j) b)) ∈ liftSet :=
        ⟨b, z, hb, hz, hzCond, rfl⟩
      have hfx : f (fun j => MvPolynomial.aeval (Λ.energy (z + γ)) (Λ.coordWeight (u j) b)) = 0 := by
        have := Submodule.mem_map_of_mem (f := f) (Submodule.subset_span hx)
        rw [hMapBot] at this
        exact (Submodule.mem_bot _).mp this
      rw [LinearMap.pi_apply_eq_sum_univ] at hfx
      rw [directional_deriv_sum_smul, map_sum]
      rw [← hfx]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
    have hSumZero : (∑ j, cc j • u j) = 0 :=
      Submodule.disjoint_def.mp h.disjoint _ hSumMem6 hSumStab
    have hcc : ∀ j, cc j = 0 := Fintype.linearIndependent_iff.mp hli cc hSumZero
    apply hfNeZero
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.pi_apply_eq_sum_univ, LinearMap.zero_apply]
    exact Finset.sum_eq_zero fun j _ => by rw [show f _ = cc j from rfl, hcc j, smul_zero]
  obtain ⟨B, hBS, hSpanEq, hLinIndep⟩ := exists_linearIndependent ℂ liftSet
  have : Finite B := hLinIndep.finite
  haveI : Fintype B := Fintype.ofFinite B
  have hcard : Fintype.card B ≤ 4 := by
    have h1 : Fintype.card B ≤ m := by
      have := hLinIndep.fintype_card_le_finrank
      rw [Module.finrank_fin_fun] at this
      convert this using 1
    have h2 : J.card ≤ 4 := by simpa using Finset.card_le_univ J
    omega
  choose wronskianProductTerm traceOrthogonalCenter hEq33 hzEq3 hzCond hxe using fun x : B => hBS x.2
  let hh : B → MvPowerSeries (Fin m) ℂ := fun x => directionalTaylorSeries Λ u (traceOrthogonalCenter x + γ) (wronskianProductTerm x)
  have hConstCoeffZero : ∀ x, MvPowerSeries.constantCoeff (hh x) = 0 := by
    intro x
    rw [constant_coeff_directional_taylor2]
    have := vanish_at_projected_lattice_shift Λ zero_set_stable_under_translation p h (traceOrthogonalCenter x) la hla (hzEq3 x).1
      (by rw [hγ]; exact ((hzEq3 x).2.2 γ hGammaMem5).1) (wronskianProductTerm x) (hEq33 x)
    rwa [hγ] at this
  let H : Ideal (MvPowerSeries (Fin m) ℂ) := Ideal.span (Set.range hh)
  have h2 : hSupportCond m ≤ H ⊔ hSupportCond m ^ 2 := by
    intro f hf
    obtain ⟨q, rfl, _⟩ := exists_linear_decomposition f hf
    refine Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ ?_
    have hSingleInSpan : (fun j' => if j = j' then (1 : ℂ) else 0) ∈ Submodule.span ℂ (Set.range (Subtype.val : B → Fin m → ℂ)) := by
      rw [Subtype.range_coe, hSpanEq, hSpanTop]
      trivial
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hSingleInSpan
    have hg : (∑ x, a x • hh x) ∈ H :=
      Ideal.sum_mem _ fun x _ => Submodule.smul_of_tower_mem _ _ (Ideal.subset_span ⟨x, rfl⟩)
    have hr : MvPowerSeries.X j - ∑ x, a x • hh x ∈ hSupportCond m ^ 2 := by
      refine mem_maximal_sq_of_linear_coeff_zero _ ?_ fun k' => ?_
      · show MvPowerSeries.constantCoeff _ = 0
        rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, map_sum]
        simp only [MvPowerSeries.coeff_smul, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hConstCoeffZero,
          MvPowerSeries.constantCoeff_X, mul_zero, Finset.sum_const_zero, sub_zero]
      · rw [map_sub, map_sum]
        have e1 : ∀ x : B, MvPowerSeries.coeff (Finsupp.single k' 1) (a x • hh x) =
            a x * (x : Fin m → ℂ) k' := by
          intro x
          rw [map_smul, linear_coeff_directional_taylor2, smul_eq_mul, hxe x]
        rw [Finset.sum_congr rfl fun x _ => e1 x]
        have e2 := congrFun ha k'
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at e2
        rw [e2, MvPowerSeries.X_def, MvPowerSeries.coeff_monomial]
        by_cases hjk : j = k'
        · subst hjk; simp
        · rw [if_neg (fun e => hjk (Finsupp.single_left_injective one_ne_zero e).symm), if_neg hjk,
            sub_zero]
    have := Submodule.add_mem_sup hg hr
    rwa [add_sub_cancel] at this
  have hk := maximal_le_sup_pow_of_square H h2 k
  have hgen : Ideal.span (Set.range fun x => hh x ^ c) ≤ translatedTaylorIdeal Λ F n p J Γ p1 u γ := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨x, rfl⟩
    have hmem : directionalTaylorSeries Λ u (traceOrthogonalCenter x + γ) (e * wronskianProductTerm x ^ c) ∈ translatedTaylorIdeal Λ F n p J Γ p1 u γ :=
      Ideal.subset_span ⟨traceOrthogonalCenter x, e * wronskianProductTerm x ^ c, hzEq3 x,
        hep (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self e) (Ideal.pow_mem_pow (hEq33 x) c)),
        rfl⟩
    rw [directional_taylor_mul_pow] at hmem
    have hu' : IsUnit (directionalTaylorSeries Λ u (traceOrthogonalCenter x + γ) e) := by
      rw [MvPowerSeries.isUnit_iff_constantCoeff, constant_coeff_directional_taylor2]
      exact Ne.isUnit (hzCond x)
    exact (Ideal.unit_mul_mem_iff_mem _ hu').mp hmem
  calc hSupportCond m ^ (4 * c) ≤ (H ⊔ hSupportCond m ^ k) ^ (4 * c) := Ideal.pow_right_mono hk _
    _ ≤ H ^ (4 * c) ⊔ hSupportCond m ^ k := sup_pow_le_pow_sup H _ (4 * c) (by omega)
    _ ≤ Ideal.span (Set.range fun x => hh x ^ c) ⊔ hSupportCond m ^ k := by
      refine sup_le_sup_right (span_pow_le_span_pow hh c (4 * c) hc ?_) _
      have : Fintype.card B * (c - 1) ≤ 4 * (c - 1) := Nat.mul_le_mul_right _ hcard
      omega
    _ ≤ translatedTaylorIdeal Λ F n p J Γ p1 u γ ⊔ hSupportCond m ^ k := sup_le_sup_right hgen _

end CyclicIsogenyBounds.PeriodMethod
