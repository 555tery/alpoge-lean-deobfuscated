/- Reading edition
Combines point evaluation properties and bounds at the ninth and third iterates of a
growth function to obtain a result for its lift.
-/

module
public import P.Consequences.L.LocalAuxiliaryFunctionBoundStatements
public import P.Consequences.L.LocalBoundsForCurveDerivatives

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open NumberField Module Polynomial IntermediateField ArithmeticCore.V ArithmeticCore.V.Vojta StatementData ArithmeticResults.RelativeHeightBounds Finset
  LocalDerivativeBounds

theorem curve_bound_of_iterate_bounds : AssembleLocalAuxiliaryBounds := by
  intro hB hV _ G G' hLift2 hComparison2 hMod hBRel2 F K _ _ _ _ 𝓑 P y g H hS
  classical
  obtain ⟨hGrowth9, hG'⟩ := hLift2
  obtain ⟨hlt, -, -, hmono, hBounded2, hAux2, -⟩ := hB G hGrowth9
  have hm : 𝓑.m + 1 ≤ g := by
    have h1 := hS.model.natDegree_eq
    rw [Module.finrank_eq_card_basis 𝓑.ω, Fintype.card_fin] at h1
    rw [← h1]
    exact hS.degree.1
  have hH : 0 ≤ H := by
    have h0 : 0 ≤ height2 P := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ht_nonneg _
    exact h0.trans hS.height_le
  have hci : Fintype.card 𝓑.Index2 ≤ g := hS.card_le
  set X := G^[9] g with hLiftEq
  have hGX : ∀ i ≤ 9, G^[i] g ≤ X := fun i hi => hmono i 9 g g hi le_rfl
  have hXPower : 10 ^ 9 ≤ X := (hAux2 g).trans (hGX 3 (by norm_num))
  have hXBound12 : X ^ 10 ≤ G' g :=
    ((hBounded2 9 g X 10 le_rfl (le_trans (by norm_num) hXPower)).2.2.1).trans
      ((hmono 10 99 g g (by norm_num) le_rfl).trans (hG' g))
  have hGLeX : G g ≤ X := hGX 1 (by norm_num)
  have hGTwoLe3 : G (G g) ≤ X := hGX 2 (by norm_num)
  have hGThreeLeX : G^[3] g ≤ X := hGX 3 (by norm_num)
  have hGCube : 1 ≤ G^[3] g := le_trans (by norm_num) (hAux2 g)
  have hgLe : g < G g := hlt g
  have hX1 : 1 ≤ X := le_trans (by norm_num) hXPower
  have hSqLe : X ≤ X ^ 10 := Nat.le_self_pow (by norm_num) X
  have hXSqLt : X ≤ G' g := hSqLe.trans hXBound12
  have hXMulSucc : X * (1 + X) ≤ G' g := by
    refine le_trans ?_ hXBound12
    calc X * (1 + X) ≤ X * (X * X) := Nat.mul_le_mul_left _ (by nlinarith)
      _ = X ^ 3 := by ring
      _ ≤ X ^ 10 := Nat.pow_le_pow_right hX1 (by norm_num)
  have hOneLe30 : (1 : ℝ) ≤ G' g := by exact_mod_cast hX1.trans hXSqLt
  have hHLeGrowth : H ≤ G' g * (1 + H) := by nlinarith
  have hXHeightLe : (X : ℝ) * (1 + H) ≤ G' g * (1 + H) := by
    have : (X : ℝ) ≤ G' g := by exact_mod_cast hXSqLt
    nlinarith
  have hM' := hMod F K 𝓑 P y g H hS
  have e1 : ∀ a, ∃ c : Fin (𝓑.m + 1) → Option (Fin (𝓑.m + 1)) → F[X],
      (∀ l i, (c l i).natDegree ≤ X ∧ ∀ j, ht ((c l i).coeff j) ≤ X * (1 + H)) ∧
        𝓑.s a = ∑ l, ∑ i, aeval 𝓑.t (c l i) * 𝓑.ω l * 𝓑.derivativeGenerator i := fun a => (hM' a a).1
  have e2 : ∀ a, ∃ c : Fin (𝓑.m + 1) → Option (Fin (𝓑.m + 1)) → F[X],
      (∀ l i, (c l i).natDegree ≤ X ∧ ∀ j, ht ((c l i).coeff j) ≤ X * (1 + H)) ∧
        𝓑.t ^ 2 * 𝓑.s a =
          ∑ l, ∑ i, aeval 𝓑.t⁻¹ (c l i) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l) * 𝓑.inverseChartDerivativeGenerator i :=
    fun a => (hM' a a).2.1
  have e3 : ∀ a b, ∃ c : Fin (𝓑.m + 1) →
      Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) → F[X],
      (∀ l i, (c l i).natDegree ≤ X ∧ ∀ j, ht ((c l i).coeff j) ≤ X * (1 + H)) ∧
        𝓑.wronskian2 a b = ∑ l, ∑ i, aeval 𝓑.t (c l i) * 𝓑.ω l * tripleProduct 𝓑.derivativeGenerator i :=
    fun a b => (hM' a b).2.2.1
  have hEstimate12 : ∀ a b, ∃ c : Fin (𝓑.m + 1) →
      Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) → F[X],
      (∀ l i, (c l i).natDegree ≤ X ∧ ∀ j, ht ((c l i).coeff j) ≤ X * (1 + H)) ∧
        𝓑.t ^ 6 * 𝓑.wronskian2 a b =
          ∑ l, ∑ i, aeval 𝓑.t⁻¹ (c l i) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l) * tripleProduct 𝓑.inverseChartDerivativeGenerator i :=
    fun a b => (hM' a b).2.2.2
  choose cF hcF using e1
  choose cI2 hIAux using e2
  choose hEq7 hCoeff4 using e3
  choose wronskianCoeff hCoeffSpec12 using hEstimate12
  have hPos12 : 𝓑.t ≠ 0 := fun h => 𝓑.transcendental (h ▸ isAlgebraic_zero)
  obtain ⟨generatorFamily, hPolyWitness⟩ : ∃ f : Option (Fin (𝓑.m + 1)) → K, f = fun i => i.elim 𝓑.t 𝓑.ω := ⟨_, rfl⟩
  obtain ⟨secondFamily3, hSecondFamily3⟩ : ∃ f : Option (Fin (𝓑.m + 1)) → K,
    f = fun i => i.elim 𝓑.t⁻¹ fun l => 𝓑.ω l / 𝓑.t ^ 𝓑.d l := ⟨_, rfl⟩
  obtain ⟨candidates, hCandidatesMem⟩ : ∃ candidates : Finset K, candidates = univ.image generatorFamily ∪ univ.image secondFamily3 := ⟨_, rfl⟩
  obtain ⟨Ξ, hXiSpec⟩ : ∃ Ξ : Finset K, Ξ = (candidates ∪ candidates.image (· + 1)).filter fun u => 𝓑.D u ≠ 0 := ⟨_, rfl⟩
  have hD1 : ∀ u, 𝓑.D (u + 1) = 𝓑.D u := fun u => by
    rw [map_add, Derivation.map_one_eq_zero, add_zero]
  have hCandidatePairMem : ∀ u ∈ candidates, 𝓑.D u ≠ 0 → u ∈ Ξ ∧ u + 1 ∈ Ξ := fun u hu hD => by
    subst hXiSpec
    exact ⟨mem_filter.2 ⟨mem_union_left _ hu, hD⟩,
      mem_filter.2 ⟨mem_union_right _ (mem_image_of_mem (· + 1) hu), by rw [hD1]; exact hD⟩⟩
  have hCoeffMem18 : ∀ i, 𝓑.D (generatorFamily i) ≠ 0 → generatorFamily i ∈ Ξ ∧ generatorFamily i + 1 ∈ Ξ := fun i =>
    hCandidatePairMem _ (by rw [hCandidatesMem]; exact mem_union_left _ (mem_image_of_mem generatorFamily (mem_univ i)))
  have hMemIdeal : ∀ i, 𝓑.D (secondFamily3 i) ≠ 0 → secondFamily3 i ∈ Ξ ∧ secondFamily3 i + 1 ∈ Ξ := fun i =>
    hCandidatePairMem _ (by rw [hCandidatesMem]; exact mem_union_right _ (mem_image_of_mem secondFamily3 (mem_univ i)))
  have hCardBound13 : Ξ.card ≤ 4 * (𝓑.m + 2) := by
    have h0 : candidates.card ≤ 2 * (𝓑.m + 2) := by
      rw [hCandidatesMem]
      refine (card_union_le _ _).trans ?_
      refine (add_le_add card_image_le card_image_le).trans ?_
      simp only [card_univ, Fintype.card_option, Fintype.card_fin]
      omega
    rw [hXiSpec]
    refine (card_filter_le _ _).trans ((card_union_le _ _).trans ?_)
    have := card_image_le (s := candidates) (f := (· + 1))
    omega
  have hg1 : 1 ≤ g := by omega
  have hgGrowth : g ≤ G g := hgLe.le
  have hHG : H ≤ G g * (1 + H) := by
    have : (1 : ℝ) ≤ G g := by exact_mod_cast (show 1 ≤ G g by omega)
    nlinarith
  have hRBound := (hComparison2 F K P 𝓑.t y 𝓑.D g H hS.model 𝓑.hTrans4 hS.degree hS.height_le).2
  have hR1 := (hComparison2 F K P 𝓑.t y 𝓑.D (G g) (G g * (1 + H)) hS.model 𝓑.hTrans4
    ⟨hS.degree.1.trans hgGrowth, fun i => (hS.degree.2 i).trans hgGrowth⟩ (hS.height_le.trans hHG)).2
  have mem_roots_map_of_eval_eq_zero : DegreeCompatible F 𝓑.t y g H 𝓑.t := degree_compatible_parameter hg1 hH
  have rω : ∀ l, DegreeCompatible F 𝓑.t y g H (𝓑.ω l) := fun l => (hS.basis l).1
  have r1 : DegreeCompatible F 𝓑.t y (G g) (G g * (1 + H)) 1 := by
    have := (hS.basis 0).1
    rw [𝓑.atZero] at this
    exact degree_compatible_mono this hgGrowth hHG
  have hInvCompatible : DegreeCompatible F 𝓑.t y g H 𝓑.t⁻¹ := by simpa using degree_compatible_inv_pow (y := y) hPos12 (n := 1) hg1 hH
  have hRF : ∀ i, DegreeCompatible F 𝓑.t y (G g) (G g * (1 + H)) (generatorFamily i) := by
    subst hPolyWitness
    rintro (_ | l)
    · exact degree_compatible_mono mem_roots_map_of_eval_eq_zero hgGrowth hHG
    · exact degree_compatible_mono (rω l) hgGrowth hHG
  have hRI : ∀ i, DegreeCompatible F 𝓑.t y (G g) (G g * (1 + H)) (secondFamily3 i) := by
    subst hSecondFamily3
    rintro (_ | l)
    · exact degree_compatible_mono hInvCompatible hgGrowth hHG
    · exact (hRBound _ _ (rω l) (degree_compatible_inv_pow hPos12 (hS.hSuccDegreeLePow l) hH)).1 _ (.inr (.inl (div_eq_mul_inv _ _)))
  have hComposition2 : (G (G g) : ℝ) * (1 + G g * (1 + H)) ≤ G' g * (1 + H) := by
    have a1 : (G (G g) : ℝ) ≤ X := by exact_mod_cast hGTwoLe3
    have a2 : (G g : ℝ) ≤ X := by exact_mod_cast hGLeX
    have a3 : ((X * (1 + X) : ℕ) : ℝ) ≤ G' g := by exact_mod_cast hXMulSucc
    push_cast at a3
    have hXZero : (0 : ℝ) ≤ X := Nat.cast_nonneg _
    calc (G (G g) : ℝ) * (1 + G g * (1 + H)) ≤ X * (1 + X * (1 + H)) := by gcongr
      _ ≤ X * (1 + X) * (1 + H) := by nlinarith [mul_nonneg hXZero hH]
      _ ≤ G' g * (1 + H) := by gcongr
  have hXiSpec8 : ∀ u ∈ Ξ, 𝓑.D u ≠ 0 ∧ DegreeCompatible F 𝓑.t y (G' g) (G' g * (1 + H)) u := by
    intro u hu
    rw [hXiSpec, mem_filter] at hu
    refine ⟨hu.2, ?_⟩
    have hbase : ∀ v ∈ candidates, DegreeCompatible F 𝓑.t y (G g) (G g * (1 + H)) v := by
      intro v hWitness
      rw [hCandidatesMem, mem_union, mem_image, mem_image] at hWitness
      rcases hWitness with ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩
      exacts [hRF i, hRI i]
    rcases mem_union.1 hu.1 with hWitness | hWitness
    · exact degree_compatible_mono (hbase u hWitness) (hGLeX.trans hXSqLt)
        (by have : (G g : ℝ) ≤ G' g := by exact_mod_cast hGLeX.trans hXSqLt
            nlinarith)
    · obtain ⟨v, hv', rfl⟩ := mem_image.1 hWitness
      exact degree_compatible_mono ((hR1 v 1 (hbase v hv') r1).1 (v + 1) (.inl rfl)) (hGTwoLe3.trans hXSqLt) hComposition2
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset F[X], Q =
      (univ.image fun x : Fin (𝓑.m + 1) × Fin (𝓑.m + 1) × Fin (𝓑.m + 1) =>
        𝓑.table x.1 x.2.1 x.2.2) ∪
      (univ.image fun x : 𝓑.Index2 × Fin (𝓑.m + 1) × Option (Fin (𝓑.m + 1)) => cF x.1 x.2.1 x.2.2) ∪
      (univ.image fun x : 𝓑.Index2 × Fin (𝓑.m + 1) × Option (Fin (𝓑.m + 1)) => cI2 x.1 x.2.1 x.2.2) ∪
      (univ.image fun x : 𝓑.Index2 × 𝓑.Index2 × Fin (𝓑.m + 1) ×
        (Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1))) =>
          hEq7 x.1 x.2.1 x.2.2.1 x.2.2.2) ∪
      (univ.image fun x : 𝓑.Index2 × 𝓑.Index2 × Fin (𝓑.m + 1) ×
        (Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1))) =>
          wronskianCoeff x.1 x.2.1 x.2.2.1 x.2.2.2) := ⟨_, rfl⟩
  have hLogQ : ∀ l l' a, 𝓑.table l l' a ∈ Q := fun l l' a => by
    rw [hQ]; simp only [mem_union, mem_image, mem_univ, true_and]
    exact .inl (.inl (.inl (.inl ⟨(l, l', a), rfl⟩)))
  have hQF : ∀ a l i, cF a l i ∈ Q := fun a l i => by
    rw [hQ]; simp only [mem_union, mem_image, mem_univ, true_and]
    exact .inl (.inl (.inl (.inr ⟨(a, l, i), rfl⟩)))
  have hIQ2 : ∀ a l i, cI2 a l i ∈ Q := fun a l i => by
    rw [hQ]; simp only [mem_union, mem_image, mem_univ, true_and]
    exact .inl (.inl (.inr ⟨(a, l, i), rfl⟩))
  have hQW : ∀ a b l i, hEq7 a b l i ∈ Q := fun a b l i => by
    rw [hQ]; simp only [mem_union, mem_image, mem_univ, true_and]
    exact .inl (.inr ⟨(a, b, l, i), rfl⟩)
  have hWronskianCoeffMem : ∀ a b l i, wronskianCoeff a b l i ∈ Q := fun a b l i => by
    rw [hQ]; simp only [mem_union, mem_image, mem_univ, true_and]
    exact .inr ⟨(a, b, l, i), rfl⟩
  have hQp : ∀ p ∈ Q, p.natDegree ≤ X + 2 * g ∧ ∀ j, ht (p.coeff j) ≤ G' g * (1 + H) := by
    intro p hp
    rw [hQ] at hp
    simp only [mem_union, mem_image, mem_univ, true_and] at hp
    rcases hp with (((⟨x, rfl⟩ | ⟨x, rfl⟩) | ⟨x, rfl⟩) | ⟨x, rfl⟩) | ⟨x, rfl⟩
    · refine ⟨?_, fun j => (hS.table _ _ _ j).trans hHLeGrowth⟩
      by_cases h0 : 𝓑.table x.1 x.2.1 x.2.2 = 0
      · rw [h0, natDegree_zero]; omega
      · have := 𝓑.tableBound _ _ _ h0
        have := hS.hSuccDegreeLePow x.1
        have := hS.hSuccDegreeLePow x.2.1
        omega
    · exact ⟨((hcF _).1 _ _).1.trans (by omega), fun j => (((hcF _).1 _ _).2 j).trans hXHeightLe⟩
    · exact ⟨((hIAux _).1 _ _).1.trans (by omega), fun j => (((hIAux _).1 _ _).2 j).trans hXHeightLe⟩
    · exact ⟨((hCoeff4 _ _).1 _ _).1.trans (by omega), fun j => (((hCoeff4 _ _).1 _ _).2 j).trans hXHeightLe⟩
    · exact ⟨((hCoeffSpec12 _ _).1 _ _).1.trans (by omega), fun j => (((hCoeffSpec12 _ _).1 _ _).2 j).trans hXHeightLe⟩
  have hIff : 𝓑.m + 1 + 1 ≤ X := by omega
  have hmLe6 : 𝓑.m + 1 ≤ X := by omega
  have hConstLe : Fintype.card 𝓑.Index2 ≤ X := by omega
  have hQCard : Q.card ≤ 5 * X ^ 6 := by
    have hPowSucc : X ^ 3 ≤ X ^ 6 := Nat.pow_le_pow_right hX1 (by norm_num)
    have hSixthPower : X ^ 4 ≤ X ^ 6 := Nat.pow_le_pow_right hX1 (by norm_num)
    have c1 : (univ.image fun x : Fin (𝓑.m + 1) × Fin (𝓑.m + 1) × Fin (𝓑.m + 1) =>
        𝓑.table x.1 x.2.1 x.2.2).card ≤ X ^ 6 := by
      refine card_image_le.trans ?_
      simp only [card_univ, Fintype.card_prod, Fintype.card_fin]
      calc (𝓑.m + 1) * ((𝓑.m + 1) * (𝓑.m + 1)) ≤ X * (X * X) := by gcongr
        _ = X ^ 3 := by ring
        _ ≤ X ^ 6 := hPowSucc
    have c2 : ∀ f : 𝓑.Index2 → Fin (𝓑.m + 1) → Option (Fin (𝓑.m + 1)) → F[X],
        (univ.image fun x : 𝓑.Index2 × Fin (𝓑.m + 1) × Option (Fin (𝓑.m + 1)) =>
          f x.1 x.2.1 x.2.2).card ≤ X ^ 6 := by
      intro f
      refine card_image_le.trans ?_
      simp only [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
      calc Fintype.card 𝓑.Index2 * ((𝓑.m + 1) * (𝓑.m + 1 + 1)) ≤ X * (X * X) := by gcongr
        _ = X ^ 3 := by ring
        _ ≤ X ^ 6 := hPowSucc
    have finiteness_branch_of_auxiliary_results : ∀ f : 𝓑.Index2 → 𝓑.Index2 → Fin (𝓑.m + 1) →
        Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) → F[X],
        (univ.image fun x : 𝓑.Index2 × 𝓑.Index2 × Fin (𝓑.m + 1) ×
          (Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1))) =>
            f x.1 x.2.1 x.2.2.1 x.2.2.2).card ≤ X ^ 6 := by
      intro f
      refine card_image_le.trans ?_
      simp only [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
      calc Fintype.card 𝓑.Index2 * (Fintype.card 𝓑.Index2 * ((𝓑.m + 1) *
            ((𝓑.m + 1 + 1) * ((𝓑.m + 1 + 1) * (𝓑.m + 1 + 1))))) ≤
            X * (X * (X * (X * (X * X)))) := by gcongr
        _ = X ^ 6 := by ring
    rw [hQ]
    have hU : ∀ s t : Finset F[X], (s ∪ t).card ≤ s.card + t.card := fun s t => card_union_le s t
    refine (hU _ _).trans ?_
    refine (Nat.add_le_add_right (hU _ _) _).trans ?_
    refine (Nat.add_le_add_right (Nat.add_le_add_right (hU _ _) _) _).trans ?_
    refine (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (hU _ _) _) _)
      _).trans ?_
    have := c2 cF
    have := c2 cI2
    have := finiteness_branch_of_auxiliary_results hEq7
    have := finiteness_branch_of_auxiliary_results wronskianCoeff
    omega
  obtain ⟨S, hS4⟩ : ∃ S : Finset F, S =
      Q.biUnion fun p => ((range (X + 2 * g + 1)).image p.coeff).filter (· ≠ 0) := ⟨_, rfl⟩
  have hCardS : S.card ≤ Q.card * (X + 2 * g + 1) := by
    rw [hS4]
    refine card_biUnion_le.trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (X + 2 * g + 1) fun p _ => ?_).trans (by simp)
    exact (card_filter_le _ _).trans (card_image_le.trans (by simp))
  have hSp : ∀ c ∈ S, c ≠ 0 ∧ ht c ≤ G' g * (1 + H) := by
    intro c hc
    rw [hS4, mem_biUnion] at hc
    obtain ⟨p, hp, hc⟩ := hc
    rw [mem_filter, mem_image] at hc
    obtain ⟨⟨j, -, rfl⟩, hc0⟩ := hc
    exact ⟨hc0, (hQp p hp).2 j⟩
  have hUpperEstimate3 : ∀ (w : AbsoluteValue F ℝ) (ν : ℝ), 0 ≤ ν → (∀ c ∈ S, w c ≤ ν) → ∀ p ∈ Q, ∀ j,
      w (p.coeff j) ≤ ν := by
    intro w ν hν hSum12 p hp j
    by_cases h0 : p.coeff j = 0
    · rw [h0, map_zero]; exact hν
    by_cases hj : j ≤ X + 2 * g
    · refine hSum12 _ ?_
      rw [hS4, mem_biUnion]
      exact ⟨p, hp, mem_filter.2 ⟨mem_image.2 ⟨j, mem_range.2 (by omega), rfl⟩, h0⟩⟩
    · exact absurd (coeff_eq_zero_of_natDegree_lt (by have := (hQp p hp).1; omega)) h0
  have hcard : Ξ.card + S.card ≤ G' g := by
    refine le_trans ?_ hXBound12
    have h7 : X ≤ X ^ 7 := Nat.le_self_pow (by norm_num) X
    have h3 : 24 ≤ X ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left hXPower 3)
    have hPowSeven : 24 * X ^ 7 ≤ X ^ 3 * X ^ 7 := Nat.mul_le_mul_right _ h3
    have hS' : S.card ≤ 5 * X ^ 6 * (4 * X) :=
      hCardS.trans (Nat.mul_le_mul hQCard (by omega))
    have e1 : 5 * X ^ 6 * (4 * X) = 20 * X ^ 7 := by ring
    have e2 : X ^ 10 = X ^ 3 * X ^ 7 := by ring
    rw [e1] at hS'
    rw [e2]
    omega
  refine ⟨Ξ, S, hcard, hXiSpec8, hSp, ?_⟩
  intro O H' hP hXiNeZero2 w
  obtain ⟨hStandard, -, hPApply⟩ := hP
  have hO : HasPointEvaluation O := (hV F K).1 O
  have htMemO : 𝓑.t ∈ O.1 := (hPApply _ (.inl rfl)).1
  have hOmegaMem9 : ∀ l, 𝓑.ω l ∈ O.1 := fun l => (hPApply _ (.inr (.inr (.inl ⟨l, rfl⟩)))).1
  have hMemO10 : ∀ l, 𝓑.dual l ∈ O.1 := fun l => (hPApply _ (.inr (.inr (.inr ⟨l, rfl⟩)))).1
  have hsMem : ∀ a, 𝓑.s a ∈ O.1 := fun a => mul_mem (pow_mem htMemO _) (hMemO10 _)
  have hWIntegral2 : ∀ a b, 𝓑.wronskian2 a b ∈ O.1 := fun a b =>
    sub_mem (mul_mem (hsMem a) (hStandard _ (hsMem b))) (mul_mem (hsMem b) (hStandard _ (hsMem a)))
  have hRelation27 := hBRel2 F K 𝓑 P y g H hS O w
  have hN : (𝓑.m + 1) * ((𝓑.m + 1 + 1) * ((X + 1) * G^[3] g * 1)) * G^[3] g ≤ G' g := by
    refine le_trans ?_ hXBound12
    have h5 : 2 ≤ X ^ 5 := le_trans (by norm_num) (Nat.pow_le_pow_left hXPower 5)
    calc (𝓑.m + 1) * ((𝓑.m + 1 + 1) * ((X + 1) * G^[3] g * 1)) * G^[3] g
        ≤ X * (X * ((2 * X) * X * 1)) * X := by gcongr; omega
      _ = 2 * X ^ 5 := by ring
      _ ≤ X ^ 5 * X ^ 5 := Nat.mul_le_mul_right _ h5
      _ = X ^ 10 := by ring
  have hExp : 1 + G^[3] g + G^[3] g ≤ G' g := by
    have hGrowth : 3 * X ≤ X ^ 9 * X :=
      Nat.mul_le_mul_right _ (le_trans (by norm_num) (Nat.pow_le_pow_left hXPower 9))
    have e : X ^ 10 = X ^ 9 * X := by ring
    omega
  have hsplit : ∀ ν : ℝ, 1 ≤ ν → (∀ c ∈ S, w c ≤ ν) → ∃ gen : Option (Fin (𝓑.m + 1)) → K,
      (∀ i, 𝓑.D (gen i) ≠ 0 → gen i ∈ Ξ ∧ gen i + 1 ∈ Ξ) ∧ ∃ i, 𝓑.D (gen i) ≠ 0 ∧
      (∀ a, IsLocallyBounded w ((𝓑.m + 1) * ((𝓑.m + 1 + 1) * ((X + 1) * G^[3] g * 1)) * G^[3] g)
        (residueValue O (𝓑.s a)) (ν ^ (1 + G^[3] g + G^[3] g) * w (residueValue O (𝓑.D (gen i) / gen i)))) ∧
      (ν = 1 → IsNonarchimedean w → ∃ u, (u = gen i ∨ u = gen i + 1) ∧ w (residueValue O u) = 1 ∧
        𝓑.D u = 𝓑.D (gen i) ∧ ∀ a b, w (residueValue O (𝓑.s a)) ≤ w (residueValue O (𝓑.D u)) ∧
          w (residueValue O (𝓑.wronskian2 a b)) ≤ w (residueValue O (𝓑.D u)) ^ 3) := by
    intro ν hν hSum12
    have hSignBound : (0 : ℝ) ≤ ν := zero_le_one.trans hν
    have hNuPos := hUpperEstimate3 w ν hSignBound hSum12
    have hRelationApplied := hRelation27 ν hν (fun l l' a j => hNuPos _ (hLogQ l l' a) j) htMemO hOmegaMem9
    have hNuPow2 : (1 : ℝ) ≤ ν ^ G^[3] g := one_le_pow₀ hν
    by_cases htLower : w (residueValue O 𝓑.t) ≤ 1
    · have hDF : ∀ i, 𝓑.D (generatorFamily i) = 𝓑.derivativeGenerator i := by
        subst hPolyWitness
        rintro (_ | l)
        · exact 𝓑.hTrans4
        · rfl
      have hgen : ∀ i, generatorFamily i ∈ O.1 ∧ 𝓑.D (generatorFamily i) ∈ O.1 ∧
          IsLocallyBounded w (G^[3] g) (residueValue O (generatorFamily i)) (ν ^ G^[3] g) := by
        subst hPolyWitness
        rintro (_ | l)
        · refine ⟨htMemO, ?_, locally_bounded_of_le_one w htLower hGCube hNuPow2⟩
          change 𝓑.D 𝓑.t ∈ O.1
          rw [𝓑.hTrans4]
          exact one_mem _
        · exact ⟨hOmegaMem9 l, hStandard _ (hOmegaMem9 l), hRelationApplied.1 htLower l⟩
      obtain ⟨i, hNondeg4, h1, h2⟩ := exists_generator_derivative_bounds 𝓑 hO w hν (n := X) htMemO htLower (one_mem _)
        (by rw [value_one hO]; exact one_ne_zero) 𝓑.ω (fun l => ⟨hOmegaMem9 l, hRelationApplied.1 htLower l⟩) generatorFamily
        𝓑.derivativeGenerator hgen
        (fun i => ⟨hDF i ▸ (hgen i).2.1, by rw [value_one hO, map_one, one_mul, hDF]⟩)
        ⟨none, by rw [hDF]; change residueValue O 1 ≠ 0; rw [value_one hO]; exact one_ne_zero⟩
        (fun i hD => hXiNeZero2 _ (hCoeffMem18 i hD).1) hsMem hWIntegral2
        (fun a => ⟨cF a, fun l i => ⟨((hcF a).1 l i).1, hNuPos _ (hQF a l i)⟩,
          by rw [one_mul]; exact (hcF a).2⟩)
        (fun a b => ⟨hEq7 a b, fun l i => ⟨((hCoeff4 a b).1 l i).1, hNuPos _ (hQW a b l i)⟩,
          by rw [one_pow, one_mul]; exact (hCoeff4 a b).2⟩)
      exact ⟨generatorFamily, hCoeffMem18, i, hNondeg4, h1, h2⟩
    · have hTLeOne : 1 < w (residueValue O 𝓑.t) := lt_of_not_ge htLower
      have htv : residueValue O 𝓑.t ≠ 0 := fun h => by rw [h, map_zero] at hTLeOne; linarith
      obtain ⟨hInvMem32, hInvValue⟩ := inv_mem_and_value_inv hO htMemO htv
      have hxw : w (residueValue O 𝓑.t⁻¹) ≤ 1 := by
        rw [hInvValue, map_inv₀]
        exact inv_le_one_of_one_le₀ hTLeOne.le
      have hMemWitt : ∀ l, 𝓑.ω l / 𝓑.t ^ 𝓑.d l ∈ O.1 := fun l => by
        rw [div_eq_mul_inv, ← inv_pow]
        exact mul_mem (hOmegaMem9 l) (pow_mem hInvMem32 _)
      have hTSq : 𝓑.t ^ 2 * 𝓑.D 𝓑.t⁻¹ = algebraMap F K (-1) := by
        rw [Derivation.leibniz_inv, 𝓑.hTrans4, smul_eq_mul, mul_one, map_neg, map_one, mul_neg,
          ← mul_pow, mul_inv_cancel₀ hPos12, one_pow]
      have hValPInv : residueValue O (𝓑.t ^ 2) * residueValue O (𝓑.D 𝓑.t⁻¹) = -1 := by
        rw [← point_eval_mul hO (pow_mem htMemO 2) (hStandard _ hInvMem32), hTSq, point_eval_algebra_map hO]
      have hgen : ∀ i, secondFamily3 i ∈ O.1 ∧ 𝓑.D (secondFamily3 i) ∈ O.1 ∧
          IsLocallyBounded w (G^[3] g) (residueValue O (secondFamily3 i)) (ν ^ G^[3] g) := by
        subst hSecondFamily3
        rintro (_ | l)
        · exact ⟨hInvMem32, hStandard _ hInvMem32, locally_bounded_of_le_one w hxw hGCube hNuPow2⟩
        · exact ⟨hMemWitt l, hStandard _ (hMemWitt l), hRelationApplied.2 hTLeOne.le l⟩
      have hWitness : ∀ i, 𝓑.inverseChartDerivativeGenerator i ∈ O.1 ∧
          w (residueValue O (𝓑.inverseChartDerivativeGenerator i)) = w (residueValue O (𝓑.t ^ 2)) * w (residueValue O (𝓑.D (secondFamily3 i))) := by
        subst hSecondFamily3
        rintro (_ | l)
        · refine ⟨one_mem _, ?_⟩
          change w (residueValue O 1) = w (residueValue O (𝓑.t ^ 2)) * w (residueValue O (𝓑.D 𝓑.t⁻¹))
          rw [← map_mul, hValPInv, value_one hO]
          simp
        · refine ⟨mul_mem (pow_mem htMemO 2) (hStandard _ (hMemWitt l)), ?_⟩
          change w (residueValue O (𝓑.t ^ 2 * 𝓑.D (𝓑.ω l / 𝓑.t ^ 𝓑.d l))) =
            w (residueValue O (𝓑.t ^ 2)) * w (residueValue O (𝓑.D (𝓑.ω l / 𝓑.t ^ 𝓑.d l)))
          rw [point_eval_mul hO (pow_mem htMemO 2) (hStandard _ (hMemWitt l)), map_mul]
      have hpos : ∃ i, residueValue O (𝓑.D (secondFamily3 i)) ≠ 0 := ⟨none, by
        subst hSecondFamily3
        change residueValue O (𝓑.D 𝓑.t⁻¹) ≠ 0
        intro h
        rw [h, mul_zero] at hValPInv
        norm_num at hValPInv⟩
      obtain ⟨i, hNondeg4, h1, h2⟩ := exists_generator_derivative_bounds 𝓑 hO w hν (n := X) hInvMem32 hxw (pow_mem htMemO 2)
        (by rw [value_pow hO htMemO]; exact pow_ne_zero _ htv) (fun l => 𝓑.ω l / 𝓑.t ^ 𝓑.d l)
        (fun l => ⟨hMemWitt l, hRelationApplied.2 hTLeOne.le l⟩) secondFamily3 𝓑.inverseChartDerivativeGenerator hgen hWitness hpos
        (fun i hD => hXiNeZero2 _ (hMemIdeal i hD).1) hsMem hWIntegral2
        (fun a => ⟨cI2 a, fun l i => ⟨((hIAux a).1 l i).1, hNuPos _ (hIQ2 a l i)⟩, (hIAux a).2⟩)
        (fun a b => ⟨wronskianCoeff a b, fun l i => ⟨((hCoeffSpec12 a b).1 l i).1, hNuPos _ (hWronskianCoeffMem a b l i)⟩,
          by rw [← pow_mul]; exact (hCoeffSpec12 a b).2⟩)
      exact ⟨secondFamily3, hMemIdeal, i, hNondeg4, h1, h2⟩
  refine ⟨fun ν hν hSum12 => ?_, fun hw hS1 => ?_⟩
  · obtain ⟨gen, hmem, i, hNondeg4, h1, -⟩ := hsplit ν hν hSum12
    refine ⟨gen i, (hmem i hNondeg4).1, fun a => locally_bounded_mono w (h1 a) hN ?_
      (mul_nonneg (pow_nonneg (zero_le_one.trans hν) _) (w.nonneg _))⟩
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hν hExp) (w.nonneg _)
  · obtain ⟨gen, hmem, i, hNondeg4, -, h2⟩ := hsplit 1 le_rfl hS1
    obtain ⟨u, hu, hu1, -, hb⟩ := h2 rfl hw
    refine ⟨u, ?_, hu1, hb⟩
    rcases hu with rfl | rfl
    exacts [(hmem i hNondeg4).1, (hmem i hNondeg4).2]

end ArithmeticResults.Curves2
