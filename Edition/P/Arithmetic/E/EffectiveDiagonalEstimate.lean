/- Reading edition
Combines logarithmic arithmetic, Witt coordinate estimates, expansion and filtration
reduction hypotheses to derive the diagonal estimate for a lifted growth function.
-/

module
public import P.Arithmetic.I.IntegerLogHeightArithmetic
public import P.Arithmetic.W.WittUnitsAndLiftedRelationBounds

public section
noncomputable section
namespace ArithmeticCore.FrobeniusProjectiveFiltration.Vojta
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField Module ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.TransferCertificate
  HeightArithmetic
open ArithmeticCore.UniformSelection.SplitGadget (JetCoeffIndex QuantitativeInputs pull)
open ArithmeticCore.HeightElimination (logHouse onePlusLogAbsDiscriminant)
open Fintype (card)

theorem diagonal_estimate_of_lift : sharpNormBoundStep := by
  rintro hH hT - G G' hL hW hS hNLe2 hK hA ι _ _ 𝒟 u g hNormalize F _ _ third_joint_of_generation_and_bounds J γ x τ hIndexJ hZeroTerm hE hτ hγ hMult
  by_contra hlt
  rw [not_lt] at hlt
  obtain ⟨d, hd⟩ : ∃ d, d = finrank ℚ F := ⟨_, rfl⟩
  rw [← hd] at third_joint_of_generation_and_bounds hlt
  have hBasicBound : 1 ≤ d := hd ▸ Module.finrank_pos
  have hg1 : 1 ≤ g := hBasicBound.trans third_joint_of_generation_and_bounds
  obtain ⟨t, hTLeG2, hVanish2⟩ := hK ι 𝒟 g hNormalize
  obtain ⟨a, ha⟩ : ∃ a : ℕ, a = g * (d * t * g + 1) := ⟨_, rfl⟩
  obtain ⟨e, k, heAux4, hVanish2⟩ := hVanish2 a
  obtain ⟨equalityExponent, hgs⟩ : ∃ equalityExponent : ℕ, equalityExponent = d + a + e + k + g := ⟨_, rfl⟩
  obtain ⟨bs, hbs⟩ : ∃ bs : ℕ, bs = G g + g + a + e + 2 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = d * (G g * g) := ⟨_, rfl⟩
  obtain ⟨exists_parity_vector, hInW⟩ : ∃ exists_parity_vector : ℕ, exists_parity_vector = G equalityExponent + g + 2 + bs + 2 * B + a * g + e * B := ⟨_, rfl⟩
  obtain ⟨ρ, hρ, hW'⟩ := hW d (ι ⊕ Fin 3) ({l // l ∉ 𝒟.T} ⊕ Fin 2) 2 1 exists_parity_vector two_pos (by omega)
  set N := d + card (ι ⊕ Fin 3) + card ({l // l ∉ 𝒟.T} ⊕ Fin 2) + 2 + 1 + exists_parity_vector with hN
  have hNAux : G N * bs ≤ G' g := by
    refine (constants_le_iterate99 hL.1 hg1 third_joint_of_generation_and_bounds hTLeG2 ha heAux4 hgs hbs hB hInW ?_).trans (hL.2 g)
    have h1 := hNormalize.card_le
    have h2 : card {l // l ∉ 𝒟.T} ≤ card ι := Fintype.card_subtype_le _
    simp only [hN, Fintype.card_sum, Fintype.card_fin]
    omega
  have hLD : 1 ≤ onePlusLogAbsDiscriminant F := (hH F).1
  have hHeightZero : ∀ y : 𝓞 F, 0 ≤ logHouse y := fun y => ((hH F).2 y y).2.2.2.1
  have hGN : (1 : ℝ) ≤ G N := by
    have := hL.1.2 N
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (by positivity)).trans this
  obtain ⟨-, hJ1, hMapStandard, hScaleBound39⟩ := rho_pos_and_scaled_bounds (bs := (bs : ℝ)) hρ hGN
    (by exact_mod_cast (by omega : 1 ≤ bs))
    (by exact_mod_cast hNAux) hLD hIndexJ
  have hJNonneg : 0 < J := by linarith
  have hTauNonneg : ∀ l, 0 ≤ τ l := fun l =>
    (mul_nonneg_iff_of_pos_right hJNonneg).mp ((hHeightZero (x l)).trans (hτ l).1)
  have hMulJMono : ∀ n : ℕ, n ≤ exists_parity_vector → ∀ r : ℝ, r ≤ n * J → r ≤ exists_parity_vector * J := fun n hn r hr =>
    hr.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hJNonneg.le)
  have hExistsE : logHouse (aeval x 𝒟.E) ≤ G g * (g * J) := by
    have hb : Bounded2 g (rename Sum.inr 𝒟.E : MvPolynomial (Empty ⊕ ι) ℤ) :=
      (polynomial_bound_properties2 ι (Empty ⊕ ι) g 0 𝒟.E 0).2.2.2.2.2.2.2.2.2.1 hNormalize.normalization2 Sum.inr
    have h := ((hS Empty ι _ g hb).2 F (fun c => c.elim) (g * J)
      (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hg1) hJ1) (fun c => c.elim)).2 x
      (fun l => (hτ l).1.trans (mul_le_mul_of_nonneg_right (hτ l).2 hJNonneg.le))
    have e' : V.evaluationHom2 (fun c : Empty => c.elim) x (rename Sum.inr 𝒟.E) = aeval x 𝒟.E := by
      simp [V.evaluationHom2, eval₂_rename, aeval_def, algebraMap_int_eq]
    rwa [e'] at h
  obtain ⟨algRoot, hzE, hMBound, hHeightM, hLogHeight, hHeightSpec5⟩ := exists_norm_cofactor_logHouse_bound hH hE hExistsE
  obtain ⟨M, hM⟩ : ∃ M : ℤ, M = Algebra.norm ℤ (aeval x 𝒟.E) := ⟨_, rfl⟩
  rw [← hM] at hzE hMBound hHeightM hLogHeight
  rw [← hd] at hLogHeight hHeightSpec5
  have hJPrime3 : (d : ℝ) * (G g * (g * J)) = B * J := by rw [hB]; push_cast; ring
  rw [hJPrime3] at hLogHeight
  have hHeightLe26 : logHouse algRoot ≤ ((2 * B : ℕ) : ℝ) * J := by push_cast; linarith
  obtain ⟨U, hU⟩ : ∃ U : 𝓞 F, U = x u ^ a * (M : 𝓞 F) ^ e := ⟨_, rfl⟩
  have hDimComparison : logHouse U ≤ ((a * g + e * B : ℕ) : ℝ) * J := by
    have h := ((hH F).2 (x u ^ a) ((M : 𝓞 F) ^ e)).1
    have ha' := log_house_pow_le9 hH (x u) a
    have heBound2 := log_house_pow_le9 hH (M : 𝓞 F) e
    have hxu := mul_le_mul_of_nonneg_left ((hτ u).1.trans (mul_le_mul_of_nonneg_right (hτ u).2
      hJNonneg.le)) (Nat.cast_nonneg (α := ℝ) a)
    have hMAux2 := mul_le_mul_of_nonneg_left (hHeightM ▸ hLogHeight) (Nat.cast_nonneg (α := ℝ) e)
    rw [hU]
    push_cast
    linarith
  obtain ⟨z, hz⟩ : ∃ z : ι ⊕ Fin 3 → 𝓞 F, z = Sum.elim x ![algRoot, (M : 𝓞 F), U] := ⟨_, rfl⟩
  obtain ⟨τ', hτ'⟩ : ∃ τ' : ι ⊕ Fin 3 → ℝ, τ' = Sum.elim τ ![logHouse algRoot / J, integerLogHeight M / J, logHouse U / J] :=
    ⟨_, rfl⟩
  obtain ⟨gammaPrime, hγs⟩ : ∃ gammaPrime : ℝ, gammaPrime = d * (a * γ + t * g + e * τ' (.inr 1)) := ⟨_, rfl⟩
  have h_size : ∀ l, logHouse (z l) ≤ τ' l * J ∧ τ' l ≤ exists_parity_vector := by
    have hDivEq2 : ∀ (n : ℕ) (y : ℝ), n ≤ exists_parity_vector → y ≤ n * J → y ≤ y / J * J ∧ y / J ≤ exists_parity_vector :=
      fun n y hn hy => ⟨(div_mul_cancel₀ y hJNonneg.ne').ge, (div_le_iff₀ hJNonneg).mpr (hMulJMono n hn y hy)⟩
    rw [hz, hτ']
    rintro (l | i)
    · exact ⟨(hτ l).1, (hτ l).2.trans (by exact_mod_cast (by omega : g ≤ exists_parity_vector))⟩
    · fin_cases i
      · exact hDivEq2 _ _ (by omega) hHeightLe26
      · simpa [hHeightM] using hDivEq2 B (integerLogHeight M) (by omega) hLogHeight
      · exact hDivEq2 _ _ (by omega) hDimComparison
  have h_rel : ∀ q, (map (Int.castRingHom (𝓞 F)) (augmentedRelations2 𝒟.rel 𝒟.E u a e q)).totalDegree ≤ exists_parity_vector ∧
      (∀ m, logHouse ((map (Int.castRingHom (𝓞 F)) (augmentedRelations2 𝒟.rel 𝒟.E u a e q)).coeff m) ≤ ρ * J) ∧
      eval z (map (Int.castRingHom (𝓞 F)) (augmentedRelations2 𝒟.rel 𝒟.E u a e q)) = 0 := by
    intro q
    have hq := bounded_lifted_relation (hNLe2 ι 𝒟 g hNormalize).2.1 hNormalize.normalization2 u a e q
    rw [← hbs] at hq
    refine ⟨(Finset.sup_mono (support_map_subset _ _)).trans (hq.1.trans (by omega)),
      fun m => ?_, ?_⟩
    · rw [coeff_map, eq_intCast, ((hH F).2 0 0).2.2.2.2.2.2.2.2.2]
      exact (integer_log_height_coeff_le hq m).trans hScaleBound39
    · rw [hz, hU]
      exact eval_lifted_relation_eq_zero _ _ u a e x algRoot _ (fun i => hZeroTerm _ ⟨i, rfl⟩) hzE q
  have hNormNe4 : Algebra.norm ℤ (x u) ≠ 0 := by
    intro h0
    have hLowerBound : integerLogHeight 0 = 0 := by simp [integerLogHeight]
    rw [h0, hLowerBound] at hlt
    have : 0 < ((d : ℝ) * γ + 1 / g) * J := mul_pos (add_pos_of_nonneg_of_pos
      (mul_nonneg (Nat.cast_nonneg _) hγ) (by positivity)) hJNonneg
    linarith
  have hSingleBounds : ∀ j < 1, (fun _ => 1) j ≤ exists_parity_vector ∧ 0 ≤ (fun _ : ℕ => gammaPrime) j ∧
      (fun _ : ℕ => gammaPrime) j + 1 / (exists_parity_vector : ℝ) ≤
      ((fun _ => 1 : ℕ → ℕ) j : ℝ) * (integerLogHeight (Algebra.norm ℤ (z ((fun _ => .inr 2) j))) / J) := by
    intro j _
    have hTauPrime2 : τ' (.inr 1) = integerLogHeight M / J := by rw [hτ']; rfl
    refine ⟨show 1 ≤ exists_parity_vector by omega, ?_, ?_⟩
    · rw [hγs, hTauPrime2]
      have := integerLogHeight_nonneg M
      positivity
    · have hzMem : z (.inr 2) = U := by rw [hz]; rfl
      have hMBound7 : Algebra.norm ℤ (M : 𝓞 F) = M ^ d := by
        rw [← eq_intCast (algebraMap ℤ     (𝓞 F)), Algebra.norm_algebraMap, RingOfIntegers.rank, hd]
      simp only [Nat.cast_one, one_mul]
      rw [hzMem, hU, map_mul, map_pow, map_pow, hMBound7, logHeight_pow_mul_pow hNormNe4 (pow_ne_zero _ hMBound),
        integer_log_height_pow3 hMBound, le_div_iff₀ hJNonneg, hγs, hTauPrime2]
      exact combined_height_estimate2 ha (by omega)          (by omega) hJNonneg hlt
  obtain ⟨p, hp, s, hpM, hkp, hProdBound, hMeasureZero⟩ := hW' F hd.symm J z
    (fun q => map (Int.castRingHom (𝓞 F)) (augmentedRelations2 𝒟.rel 𝒟.E u a e q)) (fun _ => .inr 2)
    (fun _ => 1) τ' (fun _ => gammaPrime) M hMapStandard h_size h_rel hSingleBounds hMBound (hMulJMono _ (by omega) _ hLogHeight)
  have hIsUnit5 : ∀ i, IsUnit (s i (aeval x 𝒟.E)) :=
    isUnit_of_not_dvd_norm s hProdBound _ (hM ▸ hpM)
  have hMUnit : ∀ i, IsUnit (s i (M : 𝓞 F)) := fun i => by
    rw [map_intCast]
    exact isUnit_intCast_of_not_dvd2 hpM
  have hRelations5 : ∀ i, isNondegenerateWittPoint (Set.range 𝒟.rel) 𝒟.E (fun l => s i (x l)) := fun i => by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨l, rfl⟩
      rw [aeval_map_eq_map_aeval2, hZeroTerm _ ⟨l, rfl⟩, map_zero]
    · rw [aeval_map_eq_map_aeval2]
      exact coeff_zero_ne_zero_of_is_unit2 (hIsUnit5 i)
  have hY : ∀ i : Fin d, ∃ Y B' : JetCoeffIndex (PrimeCoordinates.PrimeFieldClosure p) 2 ι,
      Y ∈ weightAtMost p _ _ τ (a * γ + t * g) ∧ Y ∈ weightAtMost p _ _ 1 k ∧ B' ∈ weightAtMost p _ _ 1 k ∧
      wittEvalZeroPow p _ 𝒟.E ^ e * (Y - wittEvalZeroPow p _ (X u) ^ a * B') ∈ weightedRelationSpace2 p _ 𝒟.rel k ∧
      ev _ _ (fun l => s i (x l)) Y ≠ 0 := fun i => by
    obtain ⟨P, R, hPWeight, hP1, hR1, hP0, hPR⟩ := hMult p (by omega) _ (hRelations5 i)
    exact hVanish2 p (PrimeCoordinates.PrimeFieldClosure p) (by omega) u τ g γ P R _ (fun l => ⟨hTauNonneg l, (hτ l).2⟩) hPWeight hP1
      hR1 hPR (hRelations5 i) hP0
  choose Y B' hYBound3 using hY
  have hTauInl2 : τ' ∘ Sum.inl = τ := by rw [hτ']; rfl
  have hmem := hA ι {l // l ∉ 𝒟.T} 𝒟.rel 𝒟.E u d a e k equalityExponent (by omega)
    (hNormalize.normalization2.1.trans (by omega)) exists_parity_vector (by omega) p (PrimeCoordinates.PrimeFieldClosure p) τ' (a * γ + t * g)
    (fun _ => gammaPrime) Y B' (fun i => ⟨hTauInl2 ▸ (hYBound3 i).1, (hYBound3 i).2.1, (hYBound3 i).2.2.1, (hYBound3 i).2.2.2.1⟩)
    (by rw [hγs])
  have hEvalWitt : (fun q : ({l // l ∉ 𝒟.T} ⊕ Fin 2) × Fin d => eval₂ ((WittVector.map C).comp (s q.2))
      (fun l => wittVariables p (fun _ => 2) (PrimeCoordinates.PrimeFieldClosure p) (l, q.2))
      (map (Int.castRingHom (𝓞 F)) (augmentedRelations2 𝒟.rel 𝒟.E u a e q.1))) =
      fun q => aeval (fun l => wittVariables p (fun _ : (ι ⊕ Fin 3) × Fin d => 2) (PrimeCoordinates.PrimeFieldClosure p) (l, q.2))
        (augmentedRelations2 𝒟.rel 𝒟.E u a e q.1) := by
    funext q
    rw [eval₂_map, aeval_def]
    congr 1
    exact RingHom.ext_int _ _
  have hzero' := hMeasureZero _ (by rw [hEvalWitt]; exact hmem)
  refine (Finset.prod_ne_zero_iff.mpr fun i _ => ?_) ((map_prod _ _ _).symm.trans hzero')
  have hWeightPreserved := ((hT p (PrimeCoordinates.PrimeFieldClosure p) 2).2.2.2.1 (fun l : ι => (Sum.inl l, i))
    (fun l l' h => Sum.inl_injective (Prod.ext_iff.mp h).1)).2.2.1 (PrimeCoordinates.PrimeFieldClosure p)
    (fun q => s q.2 (z q.1)) (Y i)
  rw [map_mul, map_pow, ev_frobenius_X, hWeightPreserved]
  refine mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ ?_)) ?_
  · have hzM : z (.inr 1) = (M : 𝓞 F) := by rw [hz]; rfl
    rw [hzM]
    exact coeff_zero_ne_zero_of_is_unit2 (hMUnit                       i)
  · have hx : (fun q => s q.2 (z q.1)) ∘ (fun l : ι => (Sum.inl l, i)) = fun l => s i (x l) := by
      rw [hz]; rfl
    rw [hx]
    exact (hYBound3 i).2.2.2.2

end ArithmeticCore.FrobeniusProjectiveFiltration.Vojta
