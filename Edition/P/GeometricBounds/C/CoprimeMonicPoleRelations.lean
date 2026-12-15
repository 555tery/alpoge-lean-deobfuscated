/- Reading edition
Establishes existence, uniqueness, coefficient control, and divisibility properties of
polynomial relations between monic Laurent series with coprime pole orders.
-/

import P.GeometricBounds.F.FiltrationTheoremDependencies
import P.GeometricBounds.S.StandardFiltrationRing
import P.GeometricBounds.W.WeightedLaurentPolynomialEvaluation
import P.GeometricBounds.W.WeightedBivariateDivision
import P.GeometricBounds.M.MonicBivariateRelations

noncomputable section

open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations
open ArithmeticCore.MilnorWood2.Genus2 MvPolynomial WeightedLaurentEvaluation WeightedBivariateDivision MonicBivariateRelations

variable {R : Type} [CommRing R]

private theorem second_exponent_lt_of_weight_lt_mul {a b : ℕ} {m : Fin 2 →₀ ℕ} (h : m 0 * a + m 1 * b < a * b) : m 1 < a := by
  by_contra hc
  push Not at hc
  have : a * b ≤ m 1 * b := Nat.mul_le_mul_right b hc
  nlinarith [Nat.zero_le (m 0 * a)]

private theorem sum_coeff_of_injective_weight {a b : ℕ} {G : MvPolynomial (Fin 2) R}
    (hinj : Set.InjOn (fun m : Fin 2 →₀ ℕ => m 0 * a + m 1 * b) G.support) {m : Fin 2 →₀ ℕ}
    (hm : m ∈ G.support) :
    ∑ m' ∈ G.support with m' 0 * a + m' 1 * b = m 0 * a + m 1 * b, G.coeff m' = G.coeff m := by
  refine Finset.sum_eq_single_of_mem m (Finset.mem_filter.2 ⟨hm, rfl⟩) fun m' hm' hNonzero => ?_
  rw [Finset.mem_filter] at hm'
  exact absurd (hinj hm'.1 hm hm'.2) hNonzero

private theorem monic_pair_relation_unique {a b : ℕ} {y z : R⸨X⸩} (hab : a.Coprime b) (hy : IsMonicPole a y)
    (hz : IsMonicPole b z) {F F' : MvPolynomial (Fin 2) R} (hF : IsMonicPairRelation a b y z F)
    (hF' : IsMonicPairRelation a b y z F') : F = F' := by
  have key : F - F' = (F - X 1 ^ a + X 0 ^ b) - (F' - X 1 ^ a + X 0 ^ b) := by ring
  have hsupp : ∀ m ∈ (F - F').support, m 1 < a := by
    intro m hm
    rw [key] at hm
    rcases Finset.mem_union.1 (MvPolynomial.support_sub _ _ _ hm) with h | h
    · exact second_exponent_lt_of_weight_lt_mul (hF.2 m h)
    · exact second_exponent_lt_of_weight_lt_mul (hF'.2 m h)
  have h0 := eq_zero_of_aeval_eq_zero_of_weight_inj_on hy hz ((weight_inj_on_snd_lt hab).mono hsupp)
    (by rw [map_sub, hF.1, hF'.1, sub_zero])
  exact sub_eq_zero.1 h0

private theorem pair_relation_coeff_mem_subring {a b : ℕ} {y z : R⸨X⸩} (hab : a.Coprime b) (hy : IsMonicPole a y)
    (hz : IsMonicPole b z) {F : MvPolynomial (Fin 2) R} (S : Subring R) (hF : IsMonicPairRelation a b y z F)
    (hyS : LowCoeffsIn (S : Set R) a (a * b) y) (hzLow : LowCoeffsIn (S : Set R) b (a * b) z)
    (m : Fin 2 →₀ ℕ) : F.coeff m ∈ S := by
  set L := F - X 1 ^ a + X 0 ^ b with hL
  have hFAux3 : F = L + X 1 ^ a - X 0 ^ b := by rw [hL]; ring
  have hMon : ∀ m : Fin 2 →₀ ℕ, (∀ n < -((m 0 * a + m 1 * b : ℕ) : ℤ), (y ^ m 0 * z ^ m 1).coeff n = 0) ∧
      (y ^ m 0 * z ^ m 1).coeff (-((m 0 * a + m 1 * b : ℕ) : ℤ)) = 1 ∧
      LowCoeffsIn (S : Set R) (m 0 * a + m 1 * b) (a * b) (y ^ m 0 * z ^ m 1) := by
    intro m
    have h1 := is_monic_pole_pow hy (m 0)
    have h2 := is_monic_pole_pow hz (m 1)
    have h12 := StandardFiltrationRing.is_monic_pole_mul5 h1 h2
    exact ⟨h12.2, h12.1, low_coeffs_in_mul S h1.2 h2.2 (low_coeffs_in_pow S hy.2 hyS _) (low_coeffs_in_pow S hz.2 hzLow _)⟩
  have hAeval : aeval ![y, z] L = y ^ b - z ^ a := by
    rw [hL, map_add, map_sub, hF.1]
    simp only [map_pow, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hinj : Set.InjOn (fun m : Fin 2 →₀ ℕ => m 0 * a + m 1 * b) L.support :=
    (weight_inj_on_snd_lt hab).mono (fun m hm => second_exponent_lt_of_weight_lt_mul (hF.2 m hm))
  have hLogLeS : ∀ k, ∀ m ∈ L.support, a * b - (m 0 * a + m 1 * b) = k → L.coeff m ∈ S := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    intro m hm hk
    have hw2 : m 0 * a + m 1 * b < a * b := hF.2 m hm
    set w := m 0 * a + m 1 * b with hw
    have hsum := coeff_aeval_pair_eq_sum y z L (-(w : ℤ))
    rw [← Finset.add_sum_erase _ _ hm, (hMon m).2.1, mul_one, hAeval] at hsum
    have hlhs : (y ^ b - z ^ a).coeff (-(w : ℤ)) ∈ S := by
      rw [HahnSeries.coeff_sub]
      have e : ((a * b - w : ℕ) : ℤ) - ((b * a : ℕ) : ℤ) = -(w : ℤ) := by
        rw [Nat.cast_sub hw2.le]; push_cast; ring
      have e' : ((a * b - w : ℕ) : ℤ) - ((a * b : ℕ) : ℤ) = -(w : ℤ) := by
        rw [Nat.cast_sub hw2.le]; push_cast; ring
      have h1 := low_coeffs_in_pow S hy.2 hyS b (a * b - w) (Nat.sub_le _ _)
      have h2 := low_coeffs_in_pow S hz.2 hzLow a (a * b - w) (Nat.sub_le _ _)
      rw [e] at h1
      rw [e'] at h2
      exact S.sub_mem h1 h2
    have hRest : ∑ m' ∈ L.support.erase m, L.coeff m' * (y ^ m' 0 * z ^ m' 1).coeff (-(w : ℤ)) ∈ S := by
      refine S.sum_mem fun m' hm' => ?_
      obtain ⟨hNonzero, hm'⟩ := Finset.mem_erase.1 hm'
      set w' := m' 0 * a + m' 1 * b with hw'
      rcases lt_trichotomy w' w with hlt | heq | hgt
      · rw [(hMon m').1 _ (by omega), mul_zero]
        exact S.zero_mem
      · exact absurd (hinj hm' hm heq) hNonzero
      · have hWLt : w' < a * b := hF.2 m' hm'
        refine S.mul_mem (ih _ (by omega) m' hm' rfl) ?_
        have h3 := (hMon m').2.2 (w' - w) (by omega)
        have e : ((w' - w : ℕ) : ℤ) - (w' : ℤ) = -(w : ℤ) := by
          rw [Nat.cast_sub hgt.le]; ring
        rw [e] at h3
        exact h3
    have : L.coeff m = (y ^ b - z ^ a).coeff (-(w : ℤ)) -
        ∑ m' ∈ L.support.erase m, L.coeff m' * (y ^ m' 0 * z ^ m' 1).coeff (-(w : ℤ)) := by
      rw [hsum]; ring
    rw [this]
    exact S.sub_mem hlhs hRest
  have hLLeS : ∀ m, L.coeff m ∈ S := by
    intro m
    by_cases hm : m ∈ L.support
    · exact hLogLeS _ m hm rfl
    · rw [MvPolynomial.notMem_support_iff.1 hm]
      exact S.zero_mem
  rw [hFAux3, MvPolynomial.coeff_sub, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X_pow, coeff_X_pow]
  refine S.sub_mem (S.add_mem (hLLeS m) ?_) ?_ <;> split_ifs
  all_goals first | exact S.one_mem | exact S.zero_mem

private theorem monic_pair_relation_dvd {a b : ℕ} {y z : R⸨X⸩} (hb : 0 < b) (hab : a.Coprime b)
    (hy : IsMonicPole a y) (hz : IsMonicPole b z) {F G : MvPolynomial (Fin 2) R} (hF : IsMonicPairRelation a b y z F)
    (hG : aeval ![y, z] G = 0) : F ∣ G := by
  obtain ⟨Q, H, hQBound12, hH⟩ := exists_weighted_div_mod (a := a) hb hF.2 G
  have hHNonneg : H = 0 := eq_zero_of_aeval_eq_zero_of_weight_inj_on hy hz ((weight_inj_on_fst_lt hab).mono hH) (by
    have := congrArg (aeval ![y, z]) hQBound12
    rw [map_add, map_mul, hF.1, zero_mul, zero_add, hG] at this
    exact this.symm)
  exact ⟨Q, by rw [hQBound12, hHNonneg, add_zero]⟩

private theorem monic_pair_relation_of_reduced_eq [Nontrivial R] {a b : ℕ} (ha : 0 < a) (hab : a.Coprime b) {y z : R⸨X⸩}
    (hy : IsMonicPole a y) (hz : IsMonicPole b z) {L : MvPolynomial (Fin 2) R} (hL : ∀ m ∈ L.support, m 1 < a)
    (h : aeval ![y, z] (X 1 ^ a + L) = 0) : IsMonicPairRelation a b y z (X 1 ^ a + L) := by
  refine ⟨h, ?_⟩
  have hinj : Set.InjOn (fun m : Fin 2 →₀ ℕ => m 0 * a + m 1 * b) L.support :=
    (weight_inj_on_snd_lt hab).mono hL
  have hLimitEq : aeval ![y, z] L = -(z ^ a) := by
    rw [map_add] at h
    simp only [map_pow, aeval_X, Matrix.cons_val_one] at h
    exact eq_neg_of_add_eq_zero_right h
  have hza : IsMonicPole (a * b) (z ^ a) := is_monic_pole_pow hz a
  have hle : ∀ m ∈ L.support, m 0 * a + m 1 * b ≤ a * b := by
    by_contra hc
    push Not at hc
    obtain ⟨m, hm, hlt⟩ := hc
    obtain ⟨m₀, hm₀, hsup⟩ := Finset.exists_mem_eq_sup L.support ⟨m, hm⟩
      (fun m : Fin 2 →₀ ℕ => m 0 * a + m 1 * b)
    have hmax : ∀ m' ∈ L.support, m' 0 * a + m' 1 * b ≤ m₀ 0 * a + m₀ 1 * b := fun m' hm' =>
      hsup ▸ Finset.le_sup (f := fun m : Fin 2 →₀ ℕ => m 0 * a + m 1 * b) hm'
    have hPowLe : a * b < m₀ 0 * a + m₀ 1 * b := lt_of_lt_of_le hlt (hmax m hm)
    obtain ⟨-, htop⟩ := aeval_coeff_at_weight_bound hy hz L hmax
    rw [sum_coeff_of_injective_weight hinj hm₀, hLimitEq, HahnSeries.coeff_neg, hza.2 _ (by push_cast; omega), neg_zero] at htop
    exact (MvPolynomial.mem_support_iff.1 hm₀) htop.symm
  obtain ⟨-, htop⟩ := aeval_coeff_at_weight_bound (N := a * b) hy hz L hle
  rw [hLimitEq, HahnSeries.coeff_neg, show (-((a * b : ℕ) : ℤ)) = -((a * b : ℕ) : ℤ) from rfl, hza.1] at htop
  set hMeasB : Fin 2 →₀ ℕ := Finsupp.single 0 b with hmb
  have hNonnegProd2 : hMeasB 0 = b := by simp [hmb]
  have hWeightOne : hMeasB 1 = 0 := by simp [hmb]
  have hWeightSum4 : hMeasB 0 * a + hMeasB 1 * b = a * b := by rw [hNonnegProd2, hWeightOne]; ring
  have hWeightSupp : hMeasB ∈ L.support := by
    by_contra hc
    rw [Finset.sum_eq_zero] at htop
    · exact one_ne_zero (neg_eq_zero.1 htop)
    intro m' hm'
    rw [Finset.mem_filter] at hm'
    exact absurd (weight_inj_on_snd_lt hab (hL m' hm'.1) (show hMeasB 1 < a by rw [hWeightOne]; exact ha) (hm'.2.trans hWeightSum4.symm)
      ▸ hm'.1) hc
  have hCoeffMem54 : L.coeff hMeasB = -1 := by
    rw [← hWeightSum4, sum_coeff_of_injective_weight hinj hWeightSupp] at htop
    rw [← htop]
  intro m hm
  have e : X 1 ^ a + L - X 1 ^ a + X 0 ^ b = L + X 0 ^ b := by ring
  rw [e, MvPolynomial.mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X_pow] at hm
  by_cases hmm : hMeasB = m
  · subst hmm
    rw [hCoeffMem54] at hm
    simp [hmb] at hm
  · have hc : ¬ (Finsupp.single 0 b = m) := fun h' => hmm (hmb.trans h')
    simp only [hc, ↓reduceIte, add_zero] at hm
    have hLogQLe : m ∈ L.support := MvPolynomial.mem_support_iff.2 hm
    refine lt_of_le_of_ne (hle m hLogQLe) fun heq => hmm ?_
    exact (weight_inj_on_snd_lt hab (hL m hLogQLe) (show hMeasB 1 < a by rw [hWeightOne]; exact ha) (heq.trans hWeightSum4.symm)).symm

private def laurentSeriesMap2 {K : Type} [CommRing K] (ρ : R →+* K) : R⸨X⸩ →+* K⸨X⸩ where
  toFun x := x.map ρ
  map_one' := by
    ext n
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_one]
    split_ifs <;> simp
  map_mul' x y := HahnSeries.map_mul (x := x) (y := y) ρ.toNonUnitalRingHom
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

private theorem coeff_map_laurent_series {K : Type} [CommRing K] (ρ : R →+* K) (x : R⸨X⸩) (n : ℤ) :
    (laurentSeriesMap2 ρ x).coeff n = ρ (x.coeff n) := rfl

private theorem monic_pole_map {K : Type} [CommRing K] (ρ : R →+* K) {k : ℕ} {y : R⸨X⸩} (hy : IsMonicPole k y) :
    IsMonicPole k (laurentSeriesMap2 ρ y) :=
  ⟨by rw [coeff_map_laurent_series, hy.1, map_one], fun n hn => by rw [coeff_map_laurent_series, hy.2 n hn, map_zero]⟩

private theorem laurent_series_map_aeval_pair {K : Type} [CommRing K] (ρ : R →+* K) (y z : R⸨X⸩) (F : MvPolynomial (Fin 2) R) :
    laurentSeriesMap2 ρ (aeval ![y, z] F) = aeval ![laurentSeriesMap2 ρ y, laurentSeriesMap2 ρ z] (MvPolynomial.map ρ F) := by
  have h1 : (laurentSeriesMap2 ρ).comp (algebraMap R R⸨X⸩) = (algebraMap K K⸨X⸩).comp ρ := by
    refine RingHom.ext fun c => ?_
    simp only [RingHom.comp_apply, algebraMap_eq_single_zero]
    refine HahnSeries.ext (funext fun n => ?_)
    rw [coeff_map_laurent_series]
    by_cases hn : n = 0
    · subst hn
      simp
    · simp [HahnSeries.coeff_single_of_ne hn]
  have h2 : (fun i => laurentSeriesMap2 ρ (![y, z] i)) = ![laurentSeriesMap2 ρ y, laurentSeriesMap2 ρ z] := by
    funext i
    fin_cases i <;> rfl
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.hom_eval₂, h1, h2]

private theorem exists_pair_relation_of_injective_map {K : Type} [CommRing K] (ρ : R →+* K) (hρ : Function.Injective ρ)
    {a b : ℕ} (hab : a.Coprime b) {y z : R⸨X⸩} (hy : IsMonicPole a y) (hz : IsMonicPole b z)
    {relPoly : MvPolynomial (Fin 2) K} (hRel38 : IsMonicPairRelation a b (laurentSeriesMap2 ρ y) (laurentSeriesMap2 ρ z) relPoly) :
    ∃ F, IsMonicPairRelation a b y z F := by
  have hCoeffMem54 : ∀ m, relPoly.coeff m ∈ ρ.range := pair_relation_coeff_mem_subring hab (monic_pole_map ρ hy)
    (monic_pole_map ρ hz) ρ.range hRel38 (fun w _ => ⟨_, (coeff_map_laurent_series ρ y _).symm⟩)
    (fun w _ => ⟨_, (coeff_map_laurent_series ρ z _).symm⟩)
  obtain ⟨F, hF⟩ : relPoly ∈ Set.range (MvPolynomial.map ρ) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨m, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hc
    exact hCoeffMem54 m
  have hInj18 : Function.Injective (laurentSeriesMap2 ρ) := by
    intro x x' hxx
    ext n
    exact hρ (by rw [← coeff_map_laurent_series, ← coeff_map_laurent_series, hxx])
  refine ⟨F, hInj18 ?_, fun m hm => hRel38.2 m ?_⟩
  · rw [laurent_series_map_aeval_pair, hF, hRel38.1, map_zero]
  · have e : MvPolynomial.map ρ (F - X 1 ^ a + X 0 ^ b) = relPoly - X 1 ^ a + X 0 ^ b := by
      simp [hF]
    rw [← e, MvPolynomial.support_map_of_injective _ hρ]
    exact hm

private theorem exists_pair_relation_of_standard (hReduce : BasisReduction) (hMinimalVectors : FieldStructure) [IsDomain R] {a b : ℕ}
    (ha : 0 < a) (hab : a.Coprime b) {y z : R⸨X⸩} (hy : IsMonicPole a y) (hz : IsMonicPole b z) {g : ℕ}
    (C : SaturatedFiltration R g) (hC : C.IsStandard) (hyC : y ∈ C.ring) (hzC : z ∈ C.ring) : ∃ F, IsMonicPairRelation a b y z F := by
  let ρ : R →+* FractionRing R := algebraMap R (FractionRing R)
  have hρ : Function.Injective ρ := IsFractionRing.injective R (FractionRing R)
  obtain ⟨hSelect, -, -, hmem, -⟩ := (hReduce R g C hC).2.2.2.2.2.1 (FractionRing R) ρ
  have hTowerMono := ((hMinimalVectors (FractionRing R) g (C.map ρ).ring).2 (C.map ρ) hSelect rfl).2.2
  let y' : (C.map ρ).ring := ⟨laurentSeriesMap2 ρ y, hmem y hyC⟩
  let z' : (C.map ρ).ring := ⟨laurentSeriesMap2 ρ z, hmem z hzC⟩
  obtain ⟨hfin, hrank⟩ := hTowerMono a y' (monic_pole_map ρ hy) ha
  obtain ⟨L, hL, haAux2⟩ := exists_laurent_bivariate_relation (C.map ρ).ring y' z' a hfin hrank
  exact exists_pair_relation_of_injective_map ρ hρ hab hy hz
    (monic_pair_relation_of_reduced_eq ha hab (monic_pole_map ρ hy) (monic_pole_map ρ hz) hL haAux2)

theorem pair_relations_of_field_structure : minimalVectorStep := by
  intro hReduce hMinimalVectors R _ a b y z ha hb hab hy hz
  exact ⟨fun F F' hF hF' => monic_pair_relation_unique hab hy hz hF hF',
    fun F S hF hyS hzLow m => pair_relation_coeff_mem_subring hab hy hz S hF hyS hzLow m,
    fun F G hF hG => monic_pair_relation_dvd hb hab hy hz hF hG,
    fun g C hdom hC hyC hzC => by
      have := hdom
      exact exists_pair_relation_of_standard hReduce hMinimalVectors ha hab hy hz C hC hyC hzC⟩

end ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations
