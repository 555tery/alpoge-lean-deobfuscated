/- Reading edition
Transfers regular pluriforms to an empty weighted equation system and uses normalized
projective coordinates to deduce the density obstruction from exceptional-place
non-density.
-/

import P.Arithmetic.H.HeightBoundReductionChain


noncomputable section

open MvPolynomial ArithmeticCore.V ArithmeticCore.V.SchemeSetting2

namespace ArithmeticCore.ImportedLogarithmicSpecialAck.EmptySystemReduction

theorem aeval_mul_of_homogeneous10 {σ R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    {H : MvPolynomial σ R} {d : ℕ} (hH : H.IsHomogeneous d) (c : S) (v : σ → S) :
    aeval (fun i => c * v i) H = c ^ d * aeval v H := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hd : ∑ i ∈ s.support, s i = d := by
    have := hH (mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd]
  ring

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def emptyEquationSystem (Y : ImportedModel k K) : WeightedEquationSystem Y where
  count := 0
  size := 0
  eqn := fun j => j.elim0
  deg := fun j => j.elim0
  level := 1
  weight := fun j => j.elim0
  levelPos := one_pos
  homogeneous := fun j => j.elim0
  proper := fun j => j.elim0

theorem exists_unit_with_same_differential (O : ValuationSubring K) {z : K} (hz : z ∈ O) :
    ∃ u : K, O.valuation u = 1 ∧ KaehlerDifferential.D k K u = KaehlerDifferential.D k K z := by
  by_cases h : O.valuation z = 1
  · exact ⟨z, h, rfl⟩
  · refine ⟨1 + z, O.valuation.map_one_add_of_lt (lt_of_le_of_ne ((O.valuation_le_one_iff z).2 hz) h), ?_⟩
    rw [map_add, Derivation.map_one_eq_zero, zero_add]

theorem regular_empty_system_of_regular_on (Y : ImportedModel k K) (O : ValuationSubring K) {p m : ℕ}
    {ω : PluriForm2 k K p m} (h : IsRegularOn2 k p m (O : Set K) ω) : (emptyEquationSystem Y).HasLocalRepresentation O ω := by
  classical
  obtain ⟨t, c, z, hc, hz, rfl⟩ := h
  choose u hu hD using fun a e i => exists_unit_with_same_differential (k := k) O (hz a e i)
  have hu0 : ∀ a, ∏ e, ∏ i, u a e i ≠ 0 := fun a =>
    Finset.prod_ne_zero_iff.2 fun e _ => Finset.prod_ne_zero_iff.2 fun i _ => by
      intro h0; simpa [h0] using hu a e i
  have hw : ∀ a e, wedgeD2 k p (u a e) = wedgeD2 k p (z a e) := fun a e => by
    simp only [wedgeD2, hD]
  refine ⟨t, fun a => c a * ∏ e, ∏ i, u a e i, u, fun _ _ _ => none, fun a e i => hu a e i, fun a => ?_, ?_⟩
  · have hmem : c a * ∏ e, ∏ i, u a e i ∈ O := mul_mem (hc a) (prod_mem fun e _ =>
      prod_mem fun i _ => (O.valuation_le_one_iff _).1 (hu a e i).le)
    simpa [emptyEquationSystem] using (O.valuation_le_one_iff _).2 hmem
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_div_cancel_right₀ _ (hu0 a)]
    simp only [hw]

section Helpers12

variable {k : Type} [Field k] (V : ImportedProjVariety k)

theorem aeval_coord_eq_map_quotient_mk (P : MvPolynomial (Fin (V.M + 1)) k) :
    aeval V.coord2 P = algebraMap _ V.FracField2 (Ideal.Quotient.mk V.ideal P) := by
  have h : (aeval V.coord2 : MvPolynomial (Fin (V.M + 1)) k →ₐ[k] V.FracField2) =
      (IsScalarTower.toAlgHom k (MvPolynomial (Fin (V.M + 1)) k ⧸ V.ideal) V.FracField2).comp
        (Ideal.Quotient.mkₐ k V.ideal) :=
    algHom_ext fun i => by simp [ImportedProjVariety.coord2]
  exact congrArg (· P) h

theorem aeval_coord_eq_zero_iff_mem_ideal (P : MvPolynomial (Fin (V.M + 1)) k) :
    aeval V.coord2 P = 0 ↔ P ∈ V.ideal := by
  rw [aeval_coord_eq_map_quotient_mk, map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem]

theorem coord_eq_zero_iff (i : Fin (V.M + 1)) : V.coord2 i = 0 ↔ X i ∈ V.ideal := by
  rw [← aeval_coord_eq_zero_iff_mem_ideal, aeval_X]

theorem exists_model_of_nonzero_coords : ∃ (Y : ImportedModel k V.functionField2) (ι : Fin (Y.M + 1) → Fin (V.M + 1)),
    (∀ j, (Y.x j : V.FracField2) = V.coord2 (ι j) / V.coord2 (ι 0)) ∧ (∀ j, X (ι j) ∉ V.ideal) ∧
      ∀ i, X i ∉ V.ideal → ∃ j, ι j = i := by
  classical
  obtain ⟨b, hb⟩ := V.relevant
  let S := {i : Fin (V.M + 1) // X i ∉ V.ideal}
  have hcard : Fintype.card S = Fintype.card S - 1 + 1 :=
    (Nat.succ_pred_eq_of_pos (Fintype.card_pos_iff.2 ⟨⟨b, hb⟩⟩)).symm
  let e : Fin (Fintype.card S - 1 + 1) ≃ S := (Fintype.equivFinOfCardEq hcard).symm
  let ι : Fin (Fintype.card S - 1 + 1) → Fin (V.M + 1) := fun j => (e j).1
  have hι : ∀ j, X (ι j) ∉ V.ideal := fun j => (e j).2
  have hsurj : ∀ i, X i ∉ V.ideal → ∃ j, ι j = i := fun i hi => ⟨e.symm ⟨i, hi⟩, by simp [ι]⟩
  have hc : ∀ j, V.coord2 (ι j) ≠ 0 := fun j => (coord_eq_zero_iff V _).not.2 (hι j)
  have hmem : ∀ j, V.coord2 (ι j) / V.coord2 (ι 0) ∈ V.functionField2 := fun j =>
    IntermediateField.subset_adjoin _ _ ⟨ι j, ι 0, hι 0, rfl⟩
  let x : Fin (Fintype.card S - 1 + 1) → V.functionField2 := fun j => ⟨_, hmem j⟩
  refine ⟨{ M := Fintype.card S - 1, x := x, x_zero := ?_, x_ne := ?_, auxProof := ?_ }, ι,
    fun j => rfl, hι, hsurj⟩
  · exact Subtype.ext (div_self (hc 0))
  · intro j h
    exact div_ne_zero (hc j) (hc 0) (congrArg Subtype.val h)
  · rw [eq_top_iff]
    rintro y -
    have hle : V.functionField2 ≤ IntermediateField.adjoin k (V.functionField2.val '' Set.range x) := by
      change IntermediateField.adjoin k {y | ∃ i j, X j ∉ V.ideal ∧ y = V.coord2 i / V.coord2 j} ≤ _
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, j, hj, rfl⟩
      by_cases hi : X i ∈ V.ideal
      · rw [(coord_eq_zero_iff V i).2 hi, zero_div]
        exact zero_mem _
      · obtain ⟨a, rfl⟩ := hsurj i hi
        obtain ⟨a', rfl⟩ := hsurj j hj
        have h : V.coord2 (ι a) / V.coord2 (ι a') = (x a : V.FracField2) / x a' := by
          simp only [x, div_div_div_cancel_right₀ (hc 0)]
        rw [h]
        exact div_mem (IntermediateField.subset_adjoin _ _ ⟨x a, ⟨a, rfl⟩, rfl⟩)
          (IntermediateField.subset_adjoin _ _ ⟨x a', ⟨a', rfl⟩, rfl⟩)
    have hy : (y : V.FracField2) ∈ (IntermediateField.adjoin k (Set.range x)).map V.functionField2.val := by
      rw [IntermediateField.adjoin_map]
      exact hle y.2
    obtain ⟨z, hz, hzy⟩ := (IntermediateField.mem_map _).1 hy
    rwa [show z = y from Subtype.ext hzy] at hz

theorem aeval_model_eq_zero_iff_rename_mem (Y : ImportedModel k V.functionField2) (ι : Fin (Y.M + 1) → Fin (V.M + 1))
    (hx : ∀ j, (Y.x j : V.FracField2) = V.coord2 (ι j) / V.coord2 (ι 0)) (hc : V.coord2 (ι 0) ≠ 0)
    {H : MvPolynomial (Fin (Y.M + 1)) k} {d : ℕ} (hH : H.IsHomogeneous d) :
    aeval Y.x H = 0 ↔ rename ι H ∈ V.ideal := by
  have h : ((aeval Y.x H : V.functionField2) : V.FracField2) =
      (V.coord2 (ι 0))⁻¹ ^ d * aeval V.coord2 (rename ι H) := by
    have h2 : (fun i => V.functionField2.val (Y.x i)) = fun i => (V.coord2 (ι 0))⁻¹ * V.coord2 (ι i) :=
      funext fun i => by
        change (Y.x i : V.FracField2) = _
        rw [hx, div_eq_inv_mul]
    calc ((aeval Y.x H : V.functionField2) : V.FracField2) = V.functionField2.val (aeval Y.x H) := rfl
      _ = aeval (fun i => V.functionField2.val (Y.x i)) H := comp_aeval_apply _ _ _
      _ = aeval (fun i => (V.coord2 (ι 0))⁻¹ * V.coord2 (ι i)) H := by rw [h2]
      _ = (V.coord2 (ι 0))⁻¹ ^ d * aeval (V.coord2 ∘ ι) H := aeval_mul_of_homogeneous10 hH _ _
      _ = _ := by rw [aeval_rename]
  rw [← aeval_coord_eq_zero_iff_mem_ideal, ← ZeroMemClass.coe_eq_zero, h]
  simp [hc]

end Helpers12

end ArithmeticCore.ImportedLogarithmicSpecialAck.EmptySystemReduction

namespace ArithmeticCore.ImportedLogarithmicSpecialAck

open EmptySystemReduction in
theorem density_obstruction_of_non_density : NonDensityToObstructionStep := by
  intro exists_fiber_section k _ _ V F _ _ _ hDense2 hspec
  apply hDense2
  obtain ⟨p, m, τ, f, hp, hind, hreg⟩ := hspec
  obtain ⟨Y, ι, hx, hι, hsurj⟩ := exists_model_of_nonzero_coords V
  have hc : V.coord2 (ι 0) ≠ 0 := (coord_eq_zero_iff V _).not.2 (hι 0)
  have hFiberSum : (emptyEquationSystem Y).HasIndependentRegularPowers m τ f :=
    ⟨hp, hind, fun i O hO => regular_empty_system_of_regular_on Y O (hreg i O hO)⟩
  obtain ⟨G, g, hG, hGAtX, hyEq3⟩ := exists_fiber_section k V.functionField2 Y (emptyEquationSystem Y) p m τ f hFiberSum F ∅
  refine ⟨rename ι G, g, hG.rename_isHomogeneous,
    fun hmem => hGAtX ((aeval_model_eq_zero_iff_rename_mem V Y ι hx hc hG).2 hmem), fun y hy => ?_⟩
  have hPoint4 : IsPointOf2 Y (y ∘ ι) := by
    refine ⟨fun h0 => ?_, fun H e hH hHx => ?_⟩
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 hy.1
      have hXNotMem2 : X i ∉ V.ideal := fun hXNotMem2 => hi (by simpa using hy.2 _ hXNotMem2)
      obtain ⟨j, rfl⟩ := hsurj i hXNotMem2
      exact hi (congrFun h0 j)
    · rw [← aeval_rename]
      exact hy.2 _ ((aeval_model_eq_zero_iff_rename_mem V Y ι hx hc hH).1 hHx)
  have h := hyEq3 (y ∘ ι) hPoint4 fun w ⟨j, _⟩ => j.elim0
  rwa [← aeval_rename] at h

end ArithmeticCore.ImportedLogarithmicSpecialAck
