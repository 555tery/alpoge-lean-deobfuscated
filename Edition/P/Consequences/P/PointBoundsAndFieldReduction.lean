/- Reading edition
Combines a point bound hypothesis with three auxiliary results to derive a logarithmic
cotangent conclusion involving points and field extensions.
-/

module
public import P.Consequences.L.LogFormConjugationDescent
public import P.Consequences.D.DerivationTowerDecomposition

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open Module MvPolynomial

theorem field_reduction_of_point_bounds : DifferentialDescentStatement := by
  intro pointBoundsFromUniform IsUltraDefinable SL ThreeCirclesBound k _ _ r ι ρ hρ ω G homogeneous_eq_span_variable_pow
      hClosed4 E C K _ _ _ _ _ _ _ _ _ _ _ _ _ o ξ hξ hK hC m p e lam he hLamBound hBasisMem2
  classical
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  haveI : IsScalarTower k C K := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply k E K, IsScalarTower.algebraMap_apply E C K,
      ← IsScalarTower.algebraMap_apply k E C]
  obtain ⟨n, chartIndex3, constantCoords, hn, hPsiEq6, hψ⟩ :=
      pointBoundsFromUniform k r ι ρ hρ ω G hClosed4 E C K o ξ hξ hK hC p lam hLamBound
  obtain ⟨P, hP⟩ := importedLogForms.RationalPoint2.exists_point_of_equations (ω := ω) hρ hξ.2.2 ⟨o,
      hξ.1, by rw [hξ.2.1]; exact one_ne_zero⟩
  obtain ⟨ψ, hPsiAux12⟩ := importedLogForms.RationalPoint2.exists_point_of_equations (ω := ω) hρ hPsiEq6.2.2
    ⟨chartIndex3, hPsiEq6.1, by rw [hPsiEq6.2.1]; exact one_ne_zero⟩
  obtain ⟨hBlockBVal, β, hβ, hSquareBound4⟩ := importedLogForms.RationalPoint2.exists_normalized_rep hρ
    ((n • @id (G.RationalPoint2 K) P - G.map hρ (IsScalarTower.toAlgHom k C K) (@id (G.RationalPoint2 C) ψ) :
        G.RationalPoint2 K) : ω.RationalPoint2 K)
  have hBEq3 : ∀ a (D : Derivation k K K), ω.value2 a hBlockBVal β D =
      n • ω.value2 a o ξ D - ω.value2 a chartIndex3 (fun l => algebraMap C K (constantCoords l)) D := by
    intro a D
    rw [← G.sum_term_eq_triple_form hρ a D hSquareBound4 hβ, map_sub, map_nsmul]
    dsimp only [id]
    rw [G.sum_term_eq_triple_form hρ a D hP hξ]
    exact congrArg _ (G.sum_term_eq_triple_form hρ a D (G.map_has_coords hρ (IsScalarTower.toAlgHom k C K) hPsiAux12)
      (FormCombinationDescent.inChart_map (IsScalarTower.toAlgHom k C K) hPsiEq6))
  have hLamSum : ∀ (D : Derivation E K K) i, ∑ a, lam i a • ω.value2 a hBlockBVal β D = 0 := by
    intro D i
    have hB : ∀ a, ω.value2 a hBlockBVal β D =
        n • ω.value2 a o ξ D - ω.value2 a chartIndex3 (fun l => algebraMap C K (constantCoords l)) D := fun a =>
      hBEq3 a (D.restrictScalars k)
    have hB' : ∑ a, lam i a • ω.value2 a hBlockBVal β D = n • ∑ a, lam i a • ω.value2 a o ξ D -
        ∑ a, lam i a • ω.value2 a chartIndex3 (fun l => algebraMap C K (constantCoords l)) D := by
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by rw [hB a, smul_sub, smul_comm (lam i a) n]
    rw [hB', sub_eq_zero]
    obtain ⟨hInCone, Y_three_eq_B_C, hYMem⟩ := FieldDerivations.exists_finite_transcendence_basis (C := C) hK
    obtain ⟨Dc, Datum2, v, hDNe, hD⟩ := DifferentialDescentStatement.exists_deriv_decomp_over_basis hYMem D
    have hProd : ∀ (z : Fin (r + 1) → K) o', ∑ a, lam i a • ω.value2 a o' z D =
        ∑ j, D (algebraMap C K (Y_three_eq_B_C j)) * ∑ a, lam i a • ω.value2 a o' z (Datum2 j) +
          ∑ a, lam i a • ω.value2 a o' z v := by
      intro z o'
      have hLin2 : ∀ a, ω.value2 a o' z D =
          ∑ j, D (algebraMap C K (Y_three_eq_B_C j)) * ω.value2 a o' z (Datum2 j) + ω.value2 a o' z v := by
        intro a
        simp only [importedLogForms.value2]
        rw [Finset.sum_congr rfl fun l _ => congrArg (fun t => aeval z (ω.c a o' l) * t) (hD (z l))]
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
      simp only [hLin2, smul_add, Finset.sum_add_distrib, Finset.smul_sum, mul_smul_comm, Finset.mul_sum]
      congr 1
      exact Finset.sum_comm
    have hSumCoord : ∑ a, lam i a • ω.value2 a chartIndex3 (fun l => algebraMap C K (constantCoords l)) v = 0 :=
      Finset.sum_eq_zero fun a _ => by
        simp only [importedLogForms.value2, Derivation.map_algebraMap, mul_zero, Finset.sum_const_zero, smul_zero]
    rw [hProd, hProd, hSumCoord, hLamBound v i, add_zero, add_zero, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← DifferentialDescentStatement.algebraMap_sum_value ω lam chartIndex3 constantCoords (Dc j) (Datum2 j) (hDNe j) i,
        hψ (Datum2 j) (Dc j) (hDNe j) i,
      mul_smul_comm]
  have hRecovery : ∀ j, ∃ D : Derivation E K K, ∀ a, ω.value2 a hBlockBVal β D = algebraMap E K (e j a) := by
    intro j
    obtain ⟨v, hWitness⟩ := hBasisMem2 j
    refine ⟨((n : K)⁻¹ • v).restrictScalars E, fun a => ?_⟩
    have hB := hBEq3 a (((n : K)⁻¹ • v).restrictScalars k)
    have hFourK : ∀ (z : Fin (r + 1) → K) o', ω.value2 a o' z (((n : K)⁻¹ • v).restrictScalars k) =
        (n : K)⁻¹ * ω.value2 a o' z v := by
      intro z o'
      simp only [importedLogForms.value2, Derivation.coe_restrictScalars, Derivation.coe_smul, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    have hPsiNonneg : ω.value2 a chartIndex3 (fun l => algebraMap C K (constantCoords l)) v = 0 := by
      simp only [importedLogForms.value2, Derivation.map_algebraMap, mul_zero, Finset.sum_const_zero]
    have hnNonneg : (n : K) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    refine hB.trans ?_
    rw [hFourK, hFourK, hPsiNonneg, hWitness a, mul_zero, sub_zero, nsmul_eq_mul]
    field_simp
  obtain ⟨K₀, _, _, _, _, pt0, ζ, hζ, hMem16, hcov⟩ := ThreeCirclesBound k r ι ρ hρ ω G E K o ξ (P : G.RationalPoint2 K) hξ hP hK
  obtain ⟨q, hq, hsAux7⟩ := SL k r ι ρ hρ ω G homogeneous_eq_span_variable_pow E K K₀ m p e lam he hBlockBVal
      β hβ hLamSum hRecovery pt0 ζ hζ hMem16
  obtain ⟨N, s, x, hx, hint⟩ := hcov q hq
  have hxc : ∀ j, ω.InChart2 pt0 (x j) := fun j => by
    refine ⟨hζ.1, ?_, fun i => ?_⟩
    · have := (hx j).2.1 (X pt0 - 1) (by simp [hζ.2.1])
      simpa [sub_eq_zero] using this
    · have := (hx j).2.1 (map (algebraMap k E) (ρ i)) (by rw [aeval_map_algebraMap]; exact hζ.2.2 i)
      rwa [aeval_map_algebraMap] at this
  have hxj : ∀ j (D : Derivation k K K), (∀ c : E, D (algebraMap E K c) = 0) → ∀ a,
      ω.value2 a pt0 (x j) D = ω.value2 a o ξ D := by
    intro j D hDE a
    obtain ⟨hRegular, cutAtSix, hBoundE2, hComponents⟩ := importedLogForms.RationalPoint2.exists_normalized_rep hρ (s j :
        ω.RationalPoint2 E)
    rw [← G.sum_term_eq_triple_form hρ a D (hx j).1 (hxc j)]
    erw [map_sub]
    rw [G.sum_term_eq_triple_form hρ a D hP hξ,
      G.sum_term_eq_triple_form hρ a D (G.map_has_coords hρ (IsScalarTower.toAlgHom k E K) hComponents)
      (FormCombinationDescent.inChart_map (IsScalarTower.toAlgHom k E K) hBoundE2)]
    have h0 : ω.value2 a hRegular (fun l => (IsScalarTower.toAlgHom k E K) (cutAtSix l)) D = 0 := by
      simp only [importedLogForms.value2, IsScalarTower.coe_toAlgHom', hDE, mul_zero, Finset.sum_const_zero]
    rw [h0, sub_zero]
  have hj : ∀ j : Fin N, ∃ (nn : ℕ) (o' : Fin (r + 1)) (y : Fin (r + 1) → C), 0 < nn ∧ ω.InChart2 o' y ∧
      (∀ (D : Derivation E K K) (D' : Derivation E C C), (∀ f, D (algebraMap C K f) = algebraMap C K (D' f)) →
        ∀ i, algebraMap C K (∑ a, lam i a • ω.value2 a o' y D') = nn • ∑ a, lam i a • ω.value2 a o ξ D) ∧
      ∀ O : ValuationSubring K, (∀ c, algebraMap E K c ∈ O) → (∀ l, x j l ∈ O) → (aeval (x j) q)⁻¹ ∈ O →
        HasIntegralChartWithEmptyBoundary ω.Λ O fun l => algebraMap C K (y l) := by
    intro j
    have hRealization : ∀ q' : MvPolynomial (Fin (r + 1)) E,
        aeval (fun l => algebraMap K (AlgebraicClosure K) (x j l)) q' =
          algebraMap K (AlgebraicClosure K) (aeval (x j) q') := fun q' =>
      DifferentialDescentStatement.aeval_comp_alg_hom4 (IsScalarTower.toAlgHom E K (AlgebraicClosure K)) (x j) q'
    obtain ⟨oDoublePrime, η, hη, hEtaMem2, hGenMem⟩ := hsAux7 (AlgebraicClosure K) (fun l => algebraMap K _ (x j l))
      (fun q' h => by rw [hRealization, (hx j).2.1 q' h, map_zero])
      (by rw [hRealization]; exact (map_ne_zero _).2 (hx j).2.2)
    have hxv : ∀ (v : Derivation C K K) i, ∑ a, lam i a • ω.value2 a pt0 (x j) v = 0 := fun v i => by
      have := fun a => hxj j (v.restrictScalars k) (fun c => by
        rw [Derivation.coe_restrictScalars, IsScalarTower.algebraMap_apply E C K, Derivation.map_algebraMap]) a
      simp only [Derivation.coe_restrictScalars] at this
      rw [← hLamBound v i]
      exact Finset.sum_congr rfl fun a _ => by rw [this a]
    obtain ⟨nn, o', y, hnn, hy, hIntegral40, hValueEq6⟩ :=
        DifferentialDescentStatement.exists_const_point_value_integral hρ G homogeneous_eq_span_variable_pow
        IsUltraDefinable hC lam hxv
      (aeval (x j) q) hη (fun O h1 h2 h3 => hEtaMem2 O h1 h2 (by rwa [hRealization])) hGenMem
    refine ⟨nn, o', y, hnn, hy, fun D D' hDLeftInv i => ?_, hValueEq6⟩
    rw [hIntegral40 D D' hDLeftInv i]
    have := fun a => hxj j (D.restrictScalars k) (fun c => by
      rw [Derivation.coe_restrictScalars, Derivation.map_algebraMap]) a
    simp only [Derivation.coe_restrictScalars] at this
    simp only [this]
  choose nn o' y hnn hy hIntegral40 hValueEq6 using hj
  refine ⟨N, nn, o', y, fun j => ⟨hnn j, hy j, hIntegral40 j⟩, fun O hE hXiBall => ?_⟩
  obtain ⟨j, hXIntegral, hMemO2⟩ := hint O hE hXiBall
  exact ⟨j, hValueEq6 j O hE hXIntegral hMemO2⟩

end ArithmeticResults.LogCotangent2
