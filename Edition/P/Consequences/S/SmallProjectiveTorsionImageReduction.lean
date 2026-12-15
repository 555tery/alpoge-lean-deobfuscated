/- Reading edition
Constructs an extension of degree at most 60 preserving every cyclic p-torsion subgroup
under the projective image bound and combines this with large-prime estimates.
-/

module
public import P.Consequences.S.SmallGaloisImageRadicalCriteria
public import P.Consequences.T.TorsionImagesAndCartanEigenlines
public import P.Consequences.E.ExceptionalImagesAndCubicEigenvectors
public import P.Consequences.T.TorsionOrbitAndVanishingOrderBounds
public import P.Consequences.G.GaloisRepresentationOnTorsion
public import P.Arithmetic.G.GaloisActionOnTorsionCoordinates

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module Matrix WeierstrassCurve
open scoped MatrixGroups
open ArithmeticResults.TorsionImageBounds

private theorem log_and_pow_le_of_huge_threshold (p : ℕ) (hp : hugePrimeThreshold ≤ p) :
    1000 ≤ log p ∧ (2 : ℝ) ^ 200 ≤ p := by
  have h1 : 2 ^ 2000 ≤ hugePrimeThreshold :=
    huge_prime_threshold_eq_double_exp ▸ two_pow_2000_le_double_exp 160 (by norm_num)
  have h2 : (2 : ℝ) ^ 2000 ≤ p := by exact_mod_cast le_trans h1 hp
  have h3 : (2 : ℝ) ^ 200 ≤ p := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) h2
  refine ⟨?_, h3⟩
  have h := Real.log_le_log (by positivity) h2
  rw [Real.log_pow] at h
  have := Real.log_two_gt_d9
  push_cast at h
  linarith

open Classical in
private theorem exists_extension_preserving_torsion {F : Type} [Field F] [NumberField F] (hTB : GeometricTorsionProductIdentity)
    (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime] (hΔ : W.Δ ≠ 0) (hp3 : 3 ≤ p)
    (e : (Fin 2 → ZMod p) →+ GeometricPoints W) (he : IsTorsionBasis W p e)
    (r : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* GL (Fin 2) (ZMod p))
    (hr : ∀ σ v, galoisAction W σ (e v) = e ((r σ : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v))
    (hidx : (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex r.range ≤ 60) :
    ∃ K : IntermediateField F (AlgebraicClosure F), FiniteDimensional F K ∧ finrank F K ≤ 60 ∧
      ∀ σ ∈ K.fixingSubgroup, ∀ T : GeometricPoints W, p • T = 0 →
        galoisAction W σ T ∈ AddSubgroup.zmultiples T := by
  obtain ⟨L, hFinite10, -, hL⟩ := ArithmeticCore.ExtendedVars.RationalPlaces.torsion_coordinates_of_basis hTB F W p hΔ hp3
  set N := (Subgroup.center (GL (Fin 2) (ZMod p))).subgroupOf r.range with hN
  set q := (QuotientGroup.mk' N).comp r.rangeRestrict with hq
  have hKer : ∀ σ, σ ∈ q.ker ↔ r σ ∈ Subgroup.center (GL (Fin 2) (ZMod p)) := by
    intro σ
    rw [MonoidHom.mem_ker, hq, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff, hN, Subgroup.mem_subgroupOf, MonoidHom.coe_rangeRestrict]
  have hLamDeg : L.fixingSubgroup ≤ q.ker := by
    intro σ hσ
    rw [hKer]
    have hfix := (hL σ).1 hσ
    have h1 : r σ = 1 := by
      refine Units.ext (Matrix.toLin'.injective (LinearMap.ext fun v => ?_))
      apply he.1
      rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Units.val_one, Matrix.one_mulVec, ← hr]
      apply hfix
      rw [← map_nsmul, modulus_smul_vector_eq_zero2, map_zero]
    rw [h1]
    exact Subgroup.one_mem _
  have hopen : IsOpen (q.ker : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) :=
    Subgroup.isOpen_mono hLamDeg L.fixingSubgroup_isOpen
  let H : ClosedSubgroup (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :=
    ⟨q.ker, Subgroup.isClosed_of_isOpen _ hopen⟩
  have hfix : (IntermediateField.fixedField H.toSubgroup).fixingSubgroup = q.ker :=
    InfiniteGalois.fixingSubgroup_fixedField H
  have hfin : FiniteDimensional F (IntermediateField.fixedField H.toSubgroup) :=
    (InfiniteGalois.isOpen_iff_finite _).1 (hfix ▸ hopen)
  refine ⟨_, hfin, ?_, fun σ hσ T hT => ?_⟩
  · rw [IntermediateField.finrank_eq_fixingSubgroup_index, hfix, Subgroup.index_ker]
    have : Finite (↥r.range ⧸ N) := inferInstance
    calc Nat.card q.range ≤ Nat.card (↥r.range ⧸ N) := Subgroup.card_le_card_group _
      _ = (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex r.range := rfl
      _ ≤ 60 := hidx
  · rw [hfix, hKer] at hσ
    obtain ⟨μ, hμ⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mp hσ
    obtain ⟨v, rfl⟩ := he.2 T hT
    refine galois_mem_zmultiples_of_eigenvector W p e σ (r σ) (hr σ) v μ ?_
    rw [← hμ]
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, scalar_apply, diagonal_apply]

theorem large_prime_bound_of_torsion_inputs : SmallImageHeightOrRadicalReduction := by
  classical
  intro hTB hPowLe8 hAuxiliary2 hCSpec2 hIn hEval2 hTS hSc hNLe2 hSum2 F _ _ W p hΔ hp hCLogT hpd hPowLe
  obtain ⟨hL, hPow200Le⟩ := log_and_pow_le_of_huge_threshold p hCLogT
  have hh : 0 ≤ ht (jInv2 W) := by unfold ht; positivity
  have hLBound2 : 1 ≤ log p := by linarith
  have hCubeLower : log p ^ 3 ≤ log p ^ 21 := pow_le_pow_right₀ hLBound2 (by norm_num)
  have hPairNondeg : log p ≤ log p ^ 3 := le_self_pow₀ hLBound2 (by norm_num)
  have hOneLe34 : 1 ≤ log p ^ 3 := one_le_pow₀ hLBound2
  have hFourthLe : 1000 * log p ^ 3 ≤ log p ^ 4 := by
    rw [pow_succ]
    exact mul_comm (log p ^ 3) 1000 ▸ mul_le_mul_of_nonneg_left hL (by positivity)
  have hp2 : (2 : ℝ) ^ 200 ≥ 2000 := by norm_num
  have hpr : (2 : ℝ) / (p + 1) ≤ 1 / 1000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hMismatchLe2 : 2 / ((p : ℝ) + 1) * ht (jInv2 W) ≤ 1 / 1000 * ht (jInv2 W) :=
    mul_le_mul_of_nonneg_right hpr hh
  have hPInvLe : (1 : ℝ) / p ≤ 1 / 1000 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hHtScaled : 1 / (p : ℝ) * ht (jInv2 W) ≤ 1 / 1000 * ht (jInv2 W) :=
    mul_le_mul_of_nonneg_right hPInvLe hh
  have hFifth : 5 ≤ p := by
    have : (5 : ℝ) ≤ p := by linarith
    exact_mod_cast this
  have hUpperEstimate := hSum2 F W p hΔ hp hCLogT hpd hPowLe
  have hL2 : log p ^ 2 ≤ log p ^ 3 := pow_le_pow_right₀ hLBound2 (by norm_num)
  by_cases hc : W.c₄ = 0 ∨ W.c₆ = 0
  · exact Or.inl (height_j_le_of_c4_or_c6_zero W p hΔ hPow200Le hc)
  push Not at hc
  obtain ⟨hcFour, hSixAux⟩ := hc
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨e, he, -⟩ := hTB F W p hΔ (by omega)
  obtain ⟨r, hr⟩ := exists_galois_representation F W p e he
  set G := r.range with hGEq2
  have hG : ∀ σ, ∃ g ∈ G, ∀ v, galoisAction W σ (e v) = e (g.1 *ᵥ v) :=
    fun σ => ⟨r σ, ⟨σ, rfl⟩, hr σ⟩
  have hG' : ∀ g ∈ G, ∃ σ, ∀ v, galoisAction W σ (e v) = e (g.1 *ᵥ v) := by
    rintro g ⟨σ, rfl⟩
    exact ⟨σ, hr σ⟩
  obtain ⟨hEvalFst, hEvalSnd, hEvalThd⟩ := hEval2 F W p hΔ hcFour hSixAux hp hFifth
  have theta : (ht (jInv2 W) ≤ log p ^ 21 ∨ HasCyclotomicAuxiliaryValue W p (if p % 3 = 2 then 2 else 10)) →
      (p % 3 = 1 → ht (jInv2 W) ≤ log p ^ 3 ∨
        discriminantOrderLogRadical W p 3 ≤ 59 * (ht (jInv2 W) / 5000 + log p ^ 3)) →
      ht (jInv2 W) ≤ log p ^ 21 ∨
        logarithmicRadical2 (jInv2 W / 1728) ≤ 47 / 48 * ht (jInv2 W) + log p ^ 4 := by
    have hp3 : p % 3 ≠ 2 → p % 3 = 1 := by
      intro h2
      have h0 : p % 3 ≠ 0 := fun h0 => by
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 (Nat.dvd_of_mod_eq_zero h0)
        omega
      omega
    rintro (h1 | h1) h3
    · exact Or.inl h1
    · by_cases hTest32 : p % 3 = 2
      · simp only [hTest32, ↓reduceIte] at h1
        have := hEvalSnd h1
        right; linarith
      · simp only [hTest32, ↓reduceIte] at h1
        rcases h3 (hp3 hTest32) with h4 | h4
        · exact Or.inl (h4.trans hCubeLower)
        · have := hEvalThd h1
          right; linarith
  by_cases hDivEq2 : p ∣ Nat.card G
  · rcases hPowLe8 p G hDivEq2 with ⟨v, hNz2, hWitness⟩ | hSL
    · obtain ⟨hBaseGe, hTs⟩ := stable_torsion_line_of_eigenvector W p e he G hG v hNz2 hWitness
      have hE : ∀ k, k = 2 ∨ k = 3 → ht (jInv2 W) ≤ log p ^ 3 ∨
          discriminantOrderLogRadical W p k ≤ ((({e v} : Finset (GeometricPoints W)).card : ℕ) : ℝ) *
            (ht (jInv2 W) / 5000 + log p ^ 3) := fun k hk =>
        height_or_bound_of_torsion_cover hTB hCSpec2 hIn W p k {e v} hΔ hcFour hSixAux hp hCLogT hk (by simp [hBaseGe])
          (fun τ _ _ => ⟨e v, by simp, hTs τ⟩)
      rcases hE 2 (Or.inl rfl) with h2 | h2
      · exact Or.inl (h2.trans hCubeLower)
      rcases hE 3 (Or.inr rfl) with h3 | h3
      · exact Or.inl (h3.trans hCubeLower)
      simp only [Finset.card_singleton, Nat.cast_one, one_mul] at h2 h3
      right; linarith
    · exfalso
      apply hPowLe
      refine ⟨e, he, fun g => ?_⟩
      obtain ⟨σ, hσ⟩ := hG' _ (hSL g)
      exact ⟨σ, fun v => by simpa using hσ v⟩
  · rcases hAuxiliary2 p G hFifth hDivEq2 with ⟨J, hJt, hJAux2, hIndexJ⟩ | ⟨hidx, -⟩
    · by_cases homogeneous_eq_span_variable_pow : ∃ a : ZMod p, a ^ 2 + J.det = 0
      · obtain ⟨a, ha⟩ := homogeneous_eq_span_variable_pow
        obtain ⟨T, hBaseGe, hT1, hTPow5, hTCube⟩ := exists_torsion_pair_of_split_matrix W p hFifth e he G hG J hJt hJAux2 hIndexJ a ha
        refine theta (hTS F W p T hΔ hp hCLogT (by omega) hBaseGe hT1 hTPow5) fun _ => ?_
        rcases height_or_bound_of_torsion_cover hTB hCSpec2 hIn W p 3 {T 0} hΔ hcFour hSixAux hp hCLogT (Or.inr rfl)
          (by simp [hBaseGe]) (fun τ h3 _ => ⟨T 0, by simp, hTCube τ h3⟩) with h4 | h4
        · exact Or.inl h4
        · simp only [Finset.card_singleton, Nat.cast_one, one_mul] at h4
          right; linarith
      · push Not at homogeneous_eq_span_variable_pow
        rcases hNLe2 F W p hΔ hp hCLogT (by omega) (cartan_image_of_nonsplit_matrix W p e he G hG J hJt hIndexJ
            homogeneous_eq_span_variable_pow)
          with h1 | h1
        · exact Or.inl h1
        · have e1 : (23 / 24 + 1 / (p : ℝ)) * ht (jInv2 W) =
              23 / 24 * ht (jInv2 W) + 1 / p * ht (jInv2 W) := by ring
          right; linarith
    · exfalso
      have hScaleSixty : (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex G ≤ 60 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hidx
        omega
      obtain ⟨K, hKFinite3, hWNonneg, hKs⟩ := exists_extension_preserving_torsion hTB W p hΔ (by omega) e he r hr hScaleSixty
      have hp20 : 20 ≤ p := by
        have : (20 : ℝ) ≤ p := by linarith
        exact_mod_cast this
      have hpSpec := hSc F W p K hΔ hp hp20 hKFinite3 hKs
      have hK : 12 * finrank F K * finrank ℚ F ≤ 12 * 60 * finrank ℚ F :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hWNonneg)
      omega

end ArithmeticResults
