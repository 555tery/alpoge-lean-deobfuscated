/- Reading edition
Reindexes independent coordinates as a transcendence basis of the generated field,
constructs dual derivations and transfers bounded algebraic relations to the associated
coordinate pair.
-/

module
public import P.Consequences.N.NonzeroGeneratingCoordinates
public import P.Consequences.D.DerivationsAndTranscendenceBases
public import P.Vojta.B.BoundedIntegerPolynomialClosure

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.CoordinateHeightReduction
open MvPolynomial Module StatementData ArithmeticCore.V ArithmeticCore.V.Vojta

variable {C : Type} [Field C] [CharZero C] {ι : Type} [Fintype ι]

private def generatorInField (W : ι → C) (i : ι) : gen W := ⟨W i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩

private def selectedCoordinates2 (W : ι → C) (T₀ : Finset ι) (s : Fin T₀.card) : gen W := generatorInField W (T₀.equivFin.symm s)

private theorem restrict_eq_selected_coordinates (W : ι → C) (T₀ : Finset ι) (h0 : ∀ t : T₀, W t ≠ 0) (s : Fin T₀.card) :
    pairCoords W (pairCoordIndex T₀ s) = selectedCoordinates2 W T₀ s :=
  Subtype.ext (by simp [pairCoords, paddedCoordinates, pairCoordIndex, selectedCoordinates2, generatorInField,
      nonzeroEntry, h0 (T₀.equivFin.symm s)])

private theorem selected_coordinates_independent (W : ι → C) (T₀ : Finset ι) (hind : AlgebraicIndependent ℚ fun t : T₀ => W t) :
    AlgebraicIndependent ℚ (selectedCoordinates2 W T₀) :=
  AlgebraicIndependent.of_comp (gen W).val (hind.comp _ T₀.equivFin.symm.injective)

private theorem adjoin_values_eq_top (W : ι → C) : IntermediateField.adjoin ℚ (Set.range (generatorInField W)) = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  have hz : (z : C) ∈ (IntermediateField.adjoin ℚ (Set.range (generatorInField W))).map (gen W).val := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    exact z.2
  obtain ⟨z', hz', hzAux⟩ := hz
  exact (Subtype.ext hzAux : z' = z) ▸ hz'

private theorem value_algebraic_over_selected (W : ι → C) (T₀ : Finset ι) (hind : AlgebraicIndependent ℚ fun t : T₀ => W t)
    (halg : ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun t : T₀ => W t)) (W i)) (i : ι) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range (selectedCoordinates2 W T₀))) (generatorInField W i) := by
  have hIndep2 := hind.comp _ T₀.equivFin.symm.injective
  have hC : IsAlgebraic (Algebra.adjoin ℚ (Set.range ((fun t : T₀ => W t) ∘ T₀.equivFin.symm))) (W i) := by
    rw [EquivLike.range_comp]
    exact IntermediateField.isAlgebraic_adjoin_iff.1 (halg i)
  have hNormSqC : ¬AlgebraicIndependent ℚ fun o : Option (Fin T₀.card) =>
      o.elim (W i) ((fun t : T₀ => W t) ∘ T₀.equivFin.symm) := by
    rw [hIndep2.option_iff_transcendental]
    exact fun h => h hC
  have hn : ¬AlgebraicIndependent ℚ fun o : Option (Fin T₀.card) => o.elim (generatorInField W i) (selectedCoordinates2 W T₀) := by
    intro h
    refine hNormSqC ?_
    have h' := h.map' (f := (gen W).val) Subtype.val_injective
    convert h' using 1
    funext o
    cases o <;> rfl
  rw [(selected_coordinates_independent W T₀ hind).option_iff_transcendental] at hn
  by_contra h
  exact hn h

private theorem selected_transcendence_basis (W : ι → C) (T₀ : Finset ι)
    (hind : AlgebraicIndependent ℚ fun t : T₀ => W t)
    (halg : ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun t : T₀ => W t)) (W i)) :
    IsTranscendenceBasis ℚ (selectedCoordinates2 W T₀) := by
  refine (selected_coordinates_independent W T₀ hind).isTranscendenceBasis_iff_isAlgebraic.2 ?_
  rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
  set K := IntermediateField.adjoin ℚ (Set.range (selectedCoordinates2 W T₀))
  have hgen : IntermediateField.adjoin K (Set.range (generatorInField W)) = ⊤ := by
    refine eq_top_iff.2 fun z _ => ?_
    have hle : IntermediateField.adjoin ℚ (Set.range (generatorInField W)) ≤
        (IntermediateField.adjoin K (Set.range (generatorInField W))).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.2 fun x hx => IntermediateField.subset_adjoin K _ hx
    rw [adjoin_values_eq_top] at hle
    exact hle (show z ∈ (⊤ : IntermediateField ℚ (gen W)) from trivial)
  have hA := IntermediateField.isAlgebraic_adjoin (K := K) (S := Set.range (generatorInField W)) (by
    rintro _ ⟨i, rfl⟩
    exact (IntermediateField.isAlgebraic_adjoin_iff.2 (value_algebraic_over_selected W T₀ hind halg i)).isIntegral)
  rw [hgen] at hA
  exact ⟨fun z => (hA.isAlgebraic ⟨z, trivial⟩).algHom (⊤ : IntermediateField K (gen W)).val⟩

theorem exists_dual_derivations (W : ι → C) (T₀ : Finset ι) (hind : AlgebraicIndependent ℚ fun t : T₀ => W t)
    (halg : ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun t : T₀ => W t)) (W i)) :
    ∃ shiftDerivation : Basis (Fin T₀.card) (gen W) (Derivation ℚ (gen W) (gen W)),
      ExplicitBoundsAndTwoVarietyInputs.IsAdmissiblePair2 (pairOfGenerators W shiftDerivation) (pairCoordIndex T₀) := by
  classical
  obtain ⟨b, hb⟩ := FieldDerivations.exists_dual_derivation_basis2 (E := ℚ) (C := gen W) (K := gen W)
    (selected_transcendence_basis W T₀ hind halg)
  refine ⟨b, fun i j => ?_⟩
  refine (congrArg (b j) (restrict_eq_selected_coordinates W T₀ (fun t => hind.ne_zero t) i)).trans ((hb j i).trans ?_)
  split_ifs with h₁ h₂ h₂ <;> first | rfl | exact absurd h₁.symm h₂ | exact absurd h₂.symm h₁

private theorem alg_of_size_one_of_two_le {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 2 ≤ g) : AlgOfSize2 g y 1 := by
  have hL := polynomial_bound_properties2 (Option τ) (Option τ) 1 g (X none) (C (-1))
  have h2 : Bounded2 2 (X none + C (-1) : MvPolynomial (Option τ) ℤ) :=
    hL.2.2.2.2.2.1 (hL.2.2.1 none) (hL.2.2.2.1 (-1) (by norm_num))
  have e : (X none - 1 : MvPolynomial (Option τ) ℤ) = X none + C (-1) := by simp [sub_eq_add_neg]
  refine ⟨X none - 1, fun h => ?_, ?_, by simp⟩
  · have := congrArg (eval fun _ => (0 : ℤ)) h
    simp at this
  · rw [e]
    exact (polynomial_bound_properties2 (Option τ) (Option τ) 2 g (X none + C (-1)) 0).1 hg h2

private theorem coe_aeval_int_gen (W : ι → C) {σ : Type} (f : σ → gen W) (p : MvPolynomial σ ℤ) :
    ((aeval f p : gen W) : C) = aeval (fun o => (f o : C)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => simp [hp]

private theorem alg_of_size_selected_value (W : ι → C) (T₀ : Finset ι) {m g : ℕ} (hProductBound3 : m ≤ g) (i : ι)
    (h : AlgOfSize2 m (fun t : T₀ => W t) (W i)) : AlgOfSize2 g (selectedCoordinates2 W T₀) (generatorInField W i) := by
  obtain ⟨H, hHNonneg, hErrorBound, hH⟩ := h
  refine ⟨rename (Option.map T₀.equivFin) H, fun h0 => hHNonneg ?_, ?_, ?_⟩
  · exact rename_injective _ (Option.map_injective T₀.equivFin.injective) (by rw [h0, map_zero])
  · exact (polynomial_bound_properties2 (Option (Fin T₀.card)) (Option (Fin T₀.card)) m g _ 0).1 hProductBound3
      ((polynomial_bound_properties2 (Option T₀) (Option (Fin T₀.card)) m m H 0).2.2.2.2.2.2.2.2.2.1 hErrorBound _)
  · apply Subtype.val_injective
    rw [aeval_rename, coe_aeval_int_gen]
    refine (congrArg (fun f => aeval f H) (funext fun o => ?_)).trans (hH.trans rfl)
    cases o <;> simp [selectedCoordinates2, generatorInField]

private theorem alg_of_size_pair_coord_of_generators (W : ι → C) (T₀ : Finset ι) {m g : ℕ} (hProductBound3 : m ≤ g) (hg : 2 ≤ g)
    (hAtomCount2 : ∀ i, AlgOfSize2 m (fun t : T₀ => W t) (W i)) (b : Fin (Fintype.card ι + 1)) :
    AlgOfSize2 g (selectedCoordinates2 W T₀) (pairCoords W b) := by
  induction b using Fin.cases with
  | zero =>
    have h1 : pairCoords W 0 = 1 := Subtype.ext (by simp [pairCoords, paddedCoordinates])
    rw [h1]
    exact alg_of_size_one_of_two_le _ hg
  | succ b =>
    by_cases hi : W ((Fintype.equivFin ι).symm b) = 0
    · have h1 : pairCoords W b.succ = 1 := Subtype.ext (by simp [pairCoords, paddedCoordinates, nonzeroEntry, hi])
      rw [h1]
      exact alg_of_size_one_of_two_le _ hg
    · have h1 : pairCoords W b.succ = generatorInField W ((Fintype.equivFin ι).symm b) :=
        Subtype.ext (by simp [pairCoords, paddedCoordinates, nonzeroEntry, hi, generatorInField])
      rw [h1]
      exact alg_of_size_selected_value W T₀ hProductBound3 _ (hAtomCount2 _)

theorem pair_bounded_of_coordinate_relations {G : ℕ → ℕ} (hL : Size2.BoxEstimates G) (hG : Good G) (W : ι → C) (T₀ : Finset ι)
    (shiftDerivation : Basis (Fin T₀.card) (gen W) (Derivation ℚ (gen W) (gen W))) (m : ℕ) (hm : Fintype.card ι + 2 ≤ m)
    (hind : AlgebraicIndependent ℚ fun t : T₀ => W t) (hAtomCount2 : ∀ i, AlgOfSize2 m (fun t : T₀ => W t) (W i)) :
    PairBounded2 (G m) (pairOfGenerators W shiftDerivation) (pairCoordIndex T₀) := by
  have hx : (pairOfGenerators W shiftDerivation).x ∘ pairCoordIndex T₀ = selectedCoordinates2 W T₀ :=
    funext (restrict_eq_selected_coordinates W T₀ fun t => hind.ne_zero t)
  have hMG : m ≤ G m := (Nat.le_add_right m 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 m))
  refine ⟨show Fintype.card ι + 1 ≤ G m by omega, hx ▸ selected_coordinates_independent W T₀ hind,
    fun b => hx ▸ alg_of_size_pair_coord_of_generators W T₀ hMG (by omega) hAtomCount2 b, fun _ => ?_⟩
  show Bounded2 (G m) (1 : MvPolynomial (Fin (Fintype.card ι + 1)) ℤ)
  simpa using (polynomial_bound_properties2 (Fin (Fintype.card ι + 1)) (Fin (Fintype.card ι + 1)) (G m) (G m) 0 0).2.2.2.1 1
    (by simpa using Nat.one_le_two_pow)

end ArithmeticResults.LogCotangent2.CoordinateHeightReduction
