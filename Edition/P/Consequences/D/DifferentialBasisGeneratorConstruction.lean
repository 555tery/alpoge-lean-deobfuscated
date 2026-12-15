/- Reading edition
Combines quantitative hypotheses and polynomial derivative expansions to construct finite
generating data whose images come from the field parameter, differential basis elements,
or their coefficients.
-/

module
public import P.Consequences.G.GenericFramesOverCoordinateFields
public import P.Consequences.A.AlgebraicSizeOfCoordinateDerivatives
public import P.Consequences.A.AlgebraicSizeTransportAndGeneration
import P.Vojta.P.PolynomialCoefficientNormEstimates

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open MvPolynomial ArithmeticCore.V.Vojta exists_differential_basis_generators

theorem exists_differential_basis_generators {G : ℕ → ℕ} (hG : Good G) (hT : QuantitativeInputs G) (derivExpansion : PolynomialDerivativeExpansion) (S : ProductCompatibility)
    (hΛ : ∀ b, S.ω.Λ b = ∅) {g : ℕ} {θ : S.k} (hS : S.DataAndLawsOfSize g θ) (K : Type) [Field K] [Algebra S.k K]
    (o₁ : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K) (hgen : S.ω.IsGenericPoint2 o₁ ζ) {Ω : Type} [Field Ω]
    [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {P : S.G.RationalPoint2 Ω}
    {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω} {C : IntermediateField S.E Ω} (Γ : S.DifferentialBasisData g θ P o ξ C) :
    ∃ (γ : Type) (_ : Fintype γ) (k' K' : Type) (_ : Field k') (_ : CharZero k') (_ : Field K') (_ : CharZero K')
      (_ : Algebra k' K') (f : S.k →+* k') (c : γ → k') (j₀ : γ) (compositeMap : Fin (S.r + 1) → K') (φ : K' →+* Ω)
      (Φ : (S.ω.baseChange2 f).GenericFrame o compositeMap) (U : Finset γ) (T : Finset (Fin (S.r + 1))),
      Φ.DataAndLawsOfSize (G^[3] g) c U T ∧ c j₀ = f θ ∧ (∀ l, φ (compositeMap l) = ξ l) ∧
      (∀ a, φ (algebraMap k' K' (f a)) = algebraMap S.k Ω a) ∧
      (∀ j, AlgOfSize2 (G^[3] g) (combinedParameters c U compositeMap T) (algebraMap k' K' (c j))) ∧
      gen (Sum.elim (fun j => algebraMap k' K' (c j)) compositeMap) = ⊤ ∧
      ∀ j, φ (algebraMap k' K' (c j)) = algebraMap S.k Ω θ ∨
        (∃ i, φ (algebraMap k' K' (c j)) = algebraMap C Ω (Γ.u i)) ∨
          ∃ i b, φ (algebraMap k' K' (c j)) = algebraMap S.E Ω (Γ.lam i b) := by
  classical
  have hS' := hS
  obtain ⟨_, hD, -⟩ := hS
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  obtain ⟨n, D, e, σ, hδ, heOmega, hLogDerivativeEq, hEst, hStepBound15⟩ := exists_partition_chain_coordinates S Γ
  let omegaData : Option (Fin Γ.a ⊕ Fin Γ.p × Fin S.ω.g) → Ω := fun j => j.elim (algebraMap S.k Ω θ)
    (Sum.elim (fun i => algebraMap C Ω (Γ.u i)) fun x => algebraMap S.E Ω (Γ.lam x.1 x.2))
  let k' : IntermediateField ℚ Ω := IntermediateField.adjoin ℚ (Set.range omegaData)
  have hHeightBound : ∀ j, omegaData j ∈ k' := fun j => IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩
  have hkAux5 : ∀ a : S.k, algebraMap S.k Ω a ∈ k' := by
    intro a
    let φ₀ := IsScalarTower.toAlgHom ℚ S.k Ω
    have h : φ₀ a ∈ (IntermediateField.adjoin ℚ {θ}).map φ₀ :=
      (IntermediateField.mem_map _).2 ⟨a, hD.1 ▸ IntermediateField.mem_top, rfl⟩
    rw [IntermediateField.adjoin_map, Set.image_singleton] at h
    exact IntermediateField.adjoin_le_iff.2 (Set.singleton_subset_iff.2 (hHeightBound none)) h
  let f : S.k →+* k' := (algebraMap S.k Ω).codRestrict k' hkAux5
  have hf : ∀ a, (f a : Ω) = algebraMap S.k Ω a := fun a => rfl
  have hAuxiliary2 : ∀ i, ∀ x ∈ k', D i x = 0 := by
    intro i x hx
    refine FieldDerivations.derivation_zero_of_algebraic_adjoin ((D i).restrictScalars ℚ) (S := Set.range omegaData) ?_
      (isAlgebraic_algebraMap (⟨x, hx⟩ : k'))
    rintro _ ⟨j | j | j, rfl⟩
    · change D i (algebraMap S.k Ω θ) = 0
      rw [IsScalarTower.algebraMap_apply S.k S.E Ω, Derivation.map_algebraMap]
    · exact hEst i j
    · exact (D i).map_algebraMap _
  have he : ∀ i a, algebraMap S.E Ω (e i a) ∈ k' := fun i a =>
    IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨x, rfl⟩; exact hHeightBound (some (Sum.inr x))) (heOmega i a)
  have hSpan : ∀ D' : Derivation S.E Ω Ω, (∀ x ∈ k', D' x = 0) → D' = ∑ s, S.logDerivative D' P (σ s) • D s :=
    fun D' h => hStepBound15 D' fun j => h _ (hHeightBound (some (Sum.inl j)))
  obtain ⟨Φ, a', ha', hPhiSpec3⟩ := exists_generic_frame_over_adjoin S k' ξ derivExpansion hΛ K o₁ ζ hgen Γ.inChart Γ.has_transfer f hf D e σ hδ
    he hLogDerivativeEq hAuxiliary2 hSpan
  let K' := IntermediateField.adjoin k' (Set.range ξ)
  let compositeMap := adjoinedCoordinates S k' ξ
  let c : Option (Fin Γ.a ⊕ Fin Γ.p × Fin S.ω.g) → k' := fun j => ⟨omegaData j, hHeightBound j⟩
  let U : Finset (Option (Fin Γ.a ⊕ Fin Γ.p × Fin S.ω.g)) :=
    Finset.univ.map ⟨fun i => some (Sum.inl i), fun i j h => by simpa using h⟩
  have hU : ∀ i, some (Sum.inl i) ∈ U := fun i => Finset.mem_map_of_mem _ (Finset.mem_univ i)
  let coordValue : Fin Γ.a ≃ U := Equiv.ofBijective (fun i => ⟨_, hU i⟩) ⟨fun i j h => by simpa using h, fun j => by
    obtain ⟨i, -, hi⟩ := Finset.mem_map.1 j.2
    exact ⟨i, Subtype.ext hi⟩⟩
  let E : U ⊕ Γ.T ≃ Fin Γ.a ⊕ Γ.T := Equiv.sumCongr coordValue.symm (Equiv.refl _)
  let y : Fin Γ.a ⊕ Γ.T → Ω := Sum.elim (fun i => algebraMap C Ω (Γ.u i)) fun t : Γ.T => ξ t
  have hVanish : ∀ x, K'.val (combinedParameters c U compositeMap Γ.T x) = y (E x) := by
    rintro (j | t)
    · change omegaData j.1 = algebraMap C Ω (Γ.u (coordValue.symm j))
      have hj : j.1 = some (Sum.inl (coordValue.symm j)) := congrArg Subtype.val (coordValue.apply_symm_apply j).symm
      rw [hj]
      rfl
    · rfl
  have hAtomCount2 : ∀ {z : K'} {m : ℕ}, AlgOfSize2 m y (K'.val z) → AlgOfSize2 m (combinedParameters c U compositeMap Γ.T) z := by
    intro z m h
    have h3 := alg_of_size_comp_equiv E h
    have h4 : (y ∘ E) = fun t => K'.val.toRingHom (combinedParameters c U compositeMap Γ.T t) := funext fun t => (hVanish t).symm
    rw [h4] at h3
    exact alg_of_size_of_injective_map K'.val.toRingHom.injective h3
  have hIntegrable : ∀ b, b ≤ G b := fun b =>
    le_trans (by omega) (le_trans (Nat.le_self_pow (by omega) (b + 2)) (hG.2 b))
  have hGCube : ∀ b, G b ≤ G^[3] b := fun b => by
    rw [Function.iterate_succ_apply]
    exact Function.id_le_iterate_of_id_le hIntegrable 2 _
  have hg3 : g ≤ G^[3] g := (hIntegrable g).trans (hGCube g)
  have h23 : 2 ≤ G^[3] g := by
    refine le_trans ?_ (hGCube g)
    exact le_trans (by omega) (le_trans (Nat.le_self_pow (by omega) (g + 2)) (hG.2 g))
  have hCoeff3 : ∀ j, AlgOfSize2 (G^[3] g) y (omegaData j) := by
    rintro (_ | i | x)
    · exact (alg_of_size_map_of_exceptional_singleton (algebraMap S.k Ω) hD.2.1 y).mono hg3
    · exact (alg_of_size_two_coord y (Sum.inl i)).mono h23
    · exact (alg_of_size_map_of_exceptional_singleton (algebraMap S.E Ω) (Γ.lamSpec x.1 x.2).1 y).mono hg3
  have hSigmaEval3 : ∀ i j, S.logDerivative (D i) P (σ j) = if i = j then 1 else 0 := fun i j => by
    rw [hLogDerivativeEq i]
    change algebraMap S.E Ω (e i (σ j)) = _
    rw [hδ i j]
    split_ifs <;> simp
  refine ⟨Option (Fin Γ.a ⊕ Fin Γ.p × Fin S.ω.g), inferInstance, k', K', inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, f, c, none, compositeMap, K'.val.toRingHom, Φ, U, Γ.T,
    ⟨?_, ?_, ?_, ⟨a', ha'⟩, ?_, ?_, fun l => ⟨?_, fun i => ?_⟩⟩, rfl, fun l => rfl, fun a => rfl,
    fun j => hAtomCount2 (hCoeff3 j), ?_, ?_⟩
  ·
    exact adjoin_eq_top_of_map_mem_adjoin k'.val c fun z => z.2
  ·
    have hcard : Fintype.card (Option (Fin Γ.a ⊕ Fin Γ.p × Fin S.ω.g)) = Γ.a + Γ.p * S.ω.g + 1 := by
      simp [Fintype.card_option, Fintype.card_sum, Fintype.card_prod]
    change Fintype.card _ + S.r + S.ω.g + 1 ≤ G^[3] g
    rw [hcard]
    have hc := Γ.card
    have hGenusLe := hD.2.2.2.2.2.1
    have hpg : Γ.p * S.ω.g ≤ g * g := Nat.mul_le_mul (by omega) hGenusLe
    have hsq : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have hSqrtNonneg : (g + 2) ^ 2 = g * g + 4 * g + 4 := by ring
    have hGSq := hG.2 g
    have hgAux15 := hGCube g
    linarith
  ·
    intro a b l
    obtain ⟨q, hq, hqp⟩ := hD.2.2.2.2.2.2.2 a b l
    let ρ' : Option (Fin (S.r + 1)) → Option (Fin Γ.a ⊕ Fin Γ.p × Fin S.ω.g) ⊕ Fin (S.r + 1) :=
      fun x => x.elim (Sum.inl none) Sum.inr
    have hq' : Bounded2 g (rename ρ' q) := hq.rename ρ'
    refine ⟨rename ρ' q, hq'.mono hg3, ?_⟩
    change _ = map f (S.ω.c a b l)
    rw [← hqp, aeval_rename]
    unfold GeneratedCotangent2.specialise2
    refine Eq.trans ?_ (aeval_comp_ring_hom_int (MvPolynomial.map f : MvPolynomial (Fin (S.r + 1)) S.k →+* MvPolynomial (Fin (S.r + 1)) k')
      (fun x : Option (Fin (S.r + 1)) => x.elim (MvPolynomial.C θ) X) q)
    refine congrArg (fun v => aeval v q) (funext fun x => ?_)
    rcases x with _ | i
    · change MvPolynomial.C (c none) = map f (MvPolynomial.C θ)
      rw [map_C]
      rfl
    · change X i = map f (X i)
      rw [map_X]
  ·
    refine AlgebraicIndependent.of_comp (K'.val : K' →+* Ω).toRatAlgHom ?_
    have h1 := Γ.basis.1.comp E E.injective
    convert h1 using 1
    funext x
    exact hVanish x
  ·
    intro j
    refine alg_of_size_of_injective_map (φ := k'.val.toRingHom) k'.val.toRingHom.injective ?_
    rcases j with _ | i | x
    · exact (alg_of_size_map_of_exceptional_singleton (algebraMap S.k Ω) hD.2.1 _).mono hg3
    · have h := (alg_of_size_two_coord (fun j : U => k'.val.toRingHom (c j)) (coordValue i)).mono h23
      exact h
    · exact (alg_of_size_map_of_exceptional_singleton (algebraMap S.E Ω) (Γ.lamSpec x.1 x.2).1 _).mono hg3
  · exact hAtomCount2 ((Γ.size l).mono hg3)
  · obtain ⟨j, hj⟩ := hPhiSpec3 i l
    refine hAtomCount2 ?_
    rw [show K'.val (Φ.D i (compositeMap l)) = D j (ξ l) from hj]
    exact alg_of_size_coord_derivative hG hT S hS' Γ D σ hSigmaEval3 hEst hStepBound15 j l
  ·
    refine adjoin_eq_top_of_map_mem_adjoin (K'.val : K' →+* Ω).toRatAlgHom _ fun z => ?_
    have hr : (Set.range fun i => (K'.val : K' →+* Ω).toRatAlgHom
        (Sum.elim (fun j => algebraMap k' K' (c j)) compositeMap i)) = Set.range omegaData ∪ Set.range ξ := by
      rw [← Set.Sum.elim_range]
      congr 1
      funext i
      rcases i with i | i <;> rfl
    rw [hr, ← IntermediateField.adjoin_adjoin_left]
    exact z.2
  · rintro (_ | i | x)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨i, rfl⟩)
    · exact Or.inr (Or.inr ⟨x.1, x.2, rfl⟩)

end ArithmeticResults.LogCotangent2
