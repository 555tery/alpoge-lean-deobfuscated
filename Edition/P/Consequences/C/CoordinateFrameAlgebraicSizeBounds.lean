/- Reading edition
Combines algebraic size estimates for shifted ratios, chart coefficients and logarithmic
Jacobians to bound the auxiliary coordinate family relative to selected independent
parameters.
-/

module
public import P.Consequences.S.ShiftedRatioFramesAndDeterminantFormula
public import P.Vojta.B.BoundedIntegerPolynomialClosure

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.CoordinateHeightReduction
open MvPolynomial Module StatementData ArithmeticCore.V ArithmeticCore.V.Vojta

namespace CoordinateSizeEstimates

private theorem le_growth4 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

private theorem le_growth_iterate {G : ℕ → ℕ} (hG : Good G) (k b : ℕ) : b ≤ G^[k] b := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (le_growth4 hG _)

private theorem growth_iterate_mono6 {G : ℕ → ℕ} (hG : Good G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact hG.1.iterate i (le_growth_iterate hG k b)

private theorem le_growth_iterate_two_of_cubic_pow_bound {G : ℕ → ℕ} (hG : Good G) {m a : ℕ} (hm : 2 ≤ m)
    (ha : a ≤ 5 * m ^ 3 + (m ^ 3) ^ m) : a ≤ G^[2] m := by
  show a ≤ G (G m)
  have hX : (m + 2) ^ (m + 2) ≤ G m := hG.2 m
  have h3 : m ^ 3 ≤ G m := (Nat.pow_le_pow_left (by omega) 3).trans
    ((Nat.pow_le_pow_right (by omega) (by omega)).trans hX)
  have hIff : m ≤ G m := le_growth4 hG m
  have hX1 : 1 ≤ G m := by omega
  have hSqLe : G m ≤ G m ^ G m := Nat.le_self_pow (by omega) _
  have hPowBound8 : (m ^ 3) ^ m ≤ G m ^ G m :=
    (Nat.pow_le_pow_left h3 m).trans (Nat.pow_le_pow_right hX1 hIff)
  have h6 : 6 ≤ (G m + 2) ^ 2 := by nlinarith
  calc a ≤ 6 * G m ^ G m := by linarith
    _ ≤ (G m + 2) ^ 2 * (G m + 2) ^ G m := Nat.mul_le_mul h6 (Nat.pow_le_pow_left (by omega) _)
    _ = (G m + 2) ^ (G m + 2) := by rw [← pow_add, Nat.add_comm 2 (G m)]
    _ ≤ G (G m) := hG.2 _

private theorem card_union_five_singleton_le {α : Type} {_ : DecidableEq α} (A B D E F : Finset α) (c : α) :
    (A ∪ B ∪ D ∪ {c} ∪ E ∪ F).card ≤ A.card + B.card + D.card + 1 + E.card + F.card := by
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
  refine (Finset.card_union_le _ _).trans ?_
  rw [Finset.card_singleton]
  refine Nat.add_le_add_right ((Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)) _
  exact Finset.card_union_le _ _

private theorem card_image_le2 {α β : Type} {_ : DecidableEq β} (s : Finset α) (f : α → β) :
    (s.image f).card ≤ s.card :=
  Finset.card_image_le

private theorem mem_image_iff3 {α β : Type} {_ : DecidableEq β} {s : Finset α} {f : α → β} {b : β} :
    b ∈ s.image f ↔ ∃ a ∈ s, f a = b :=
  Finset.mem_image

private theorem mem_union_iff {α : Type} {_ : DecidableEq α} {s t : Finset α} {a : α} : a ∈ s ∪ t ↔ a ∈ s ∨ a ∈ t :=
  Finset.mem_union

private theorem two_mul_add_one_le_growth {G : ℕ → ℕ} (hG : Good G) (m : ℕ) : 2 * m + 1 ≤ G m := by
  have h : (m + 2) ^ 2 ≤ (m + 2) ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith [hG.2 m]

private theorem alg_of_size_mono2 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : AlgOfSize2 g y x)
    (hg : g ≤ g') : AlgOfSize2 g' y x := by
  obtain ⟨H, h0, hb, he⟩ := h
  exact ⟨H, h0, (polynomial_bound_properties2 (Option τ) (Option τ) g g' H 0).1 hg hb, he⟩

private theorem alg_of_size_iterate_succ {G : ℕ → ℕ} {k m : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K}
    (h : AlgOfSize2 (G (G^[k] m)) y x) : AlgOfSize2 (G^[k + 1] m) y x := by
  rwa [Function.iterate_succ_apply']

private theorem alg_of_size_zero_of_one_le2 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) : AlgOfSize2 g y 0 :=
  ⟨X none, X_ne_zero _, (polynomial_bound_properties2 (Option τ) (Option τ) 1 g (X none) 0).1 hg
    ((polynomial_bound_properties2 (Option τ) (Option τ) 1 g (X none) 0).2.2.1 none), by simp⟩

private theorem alg_of_size_one_of_two_le3 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 2 ≤ g) : AlgOfSize2 g y 1 := by
  have hL := polynomial_bound_properties2 (Option τ) (Option τ) 1 g (X none) (C (-1))
  have h2 : Bounded2 2 (X none + C (-1) : MvPolynomial (Option τ) ℤ) :=
    hL.2.2.2.2.2.1 (hL.2.2.1 none) (hL.2.2.2.1 (-1) (by norm_num))
  have e : (X none - 1 : MvPolynomial (Option τ) ℤ) = X none + C (-1) := by simp [sub_eq_add_neg]
  refine ⟨X none - 1, fun h => ?_, ?_, by simp⟩
  · have := congrArg (eval fun _ => (0 : ℤ)) h
    simp at this
  · rw [e]
    exact (polynomial_bound_properties2 (Option τ) (Option τ) 2 g (X none + C (-1)) 0).1 hg h2

variable {C : Type} [Field C] [CharZero C] {ι : Type} [Fintype ι]

private def generatorInField3 (W : ι → C) (i : ι) : gen W := ⟨W i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩

private def selectedGenerators (W : ι → C) (T₀ : Finset ι) (s : Fin T₀.card) : gen W := generatorInField3 W (T₀.equivFin.symm s)

private theorem pair_coords_at_selected_index (W : ι → C) (T₀ : Finset ι) (h0 : ∀ t : T₀, W t ≠ 0) (s : Fin T₀.card) :
    pairCoords W (pairCoordIndex T₀ s) = selectedGenerators W T₀ s :=
  Subtype.ext (by simp [pairCoords, paddedCoordinates, pairCoordIndex, selectedGenerators, generatorInField3,
      nonzeroEntry, h0 (T₀.equivFin.symm s)])

private theorem pair_coords_succ_eq_generator_of_ne_zero (W : ι → C) (i : ι) (h : W i ≠ 0) :
    pairCoords W (Fintype.equivFin ι i).succ = generatorInField3 W i :=
  Subtype.ext (by simp [pairCoords, paddedCoordinates, nonzeroEntry, h, generatorInField3])

private theorem algebraic_independent_selected_generators (W : ι → C) (T₀ : Finset ι) (hind : AlgebraicIndependent ℚ fun t : T₀ => W t) :
    AlgebraicIndependent ℚ (selectedGenerators W T₀) :=
  AlgebraicIndependent.of_comp (gen W).val (hind.comp _ T₀.equivFin.symm.injective)

private theorem coe_aeval_int_gen3 (W : ι → C) {σ : Type} (f : σ → gen W) (p : MvPolynomial σ ℤ) :
    ((aeval f p : gen W) : C) = aeval (fun o => (f o : C)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => simp [hp]

private theorem alg_of_size_generator_of_selected (W : ι → C) (T₀ : Finset ι) {m g : ℕ} (hProductBound3 : m ≤ g) (i : ι)
    (h : AlgOfSize2 m (fun t : T₀ => W t) (W i)) : AlgOfSize2 g (selectedGenerators W T₀) (generatorInField3 W i) := by
  obtain ⟨H, hHNonneg, hErrorBound, hH⟩ := h
  refine ⟨rename (Option.map T₀.equivFin) H, fun h0 => hHNonneg ?_, ?_, ?_⟩
  · exact rename_injective _ (Option.map_injective T₀.equivFin.injective) (by rw [h0, map_zero])
  · exact (polynomial_bound_properties2 (Option (Fin T₀.card)) (Option (Fin T₀.card)) m g _ 0).1 hProductBound3
      ((polynomial_bound_properties2 (Option T₀) (Option (Fin T₀.card)) m m H 0).2.2.2.2.2.2.2.2.2.1 hErrorBound _)
  · apply Subtype.val_injective
    rw [aeval_rename, coe_aeval_int_gen3]
    refine (congrArg (fun f => aeval f H) (funext fun o => ?_)).trans (hH.trans rfl)
    cases o <;> simp [selectedGenerators, generatorInField3]

private def independentGeneratorData (W : ι → C) (T₀ : Finset ι) (hind : AlgebraicIndependent ℚ fun t : T₀ =>
    W t) : IndependentParameterField where
  K := gen W
  τ := Fin T₀.card
  y := selectedGenerators W T₀
  indep := algebraic_independent_selected_generators W T₀ hind

private theorem alg_of_size_log_jacobian5 {G : ℕ → ℕ} (hL : Size2.BoxEstimates G) (hG : Good G) (W : ι → C) (T₀ : Finset ι)
    (hind : AlgebraicIndependent ℚ fun t : T₀ => W t)
    (shiftDerivation : Basis (Fin T₀.card) (gen W) (Derivation ℚ (gen W) (gen W)))
    (hDual : ExplicitBoundsAndTwoVarietyInputs.IsAdmissiblePair2 (pairOfGenerators W shiftDerivation)
        (pairCoordIndex T₀)) {m : ℕ} (hm : Fintype.card ι + 2 ≤ m)
    (β : Fin T₀.card → gen W) (hβ : ∀ i, AlgOfSize2 (G^[4] m) (selectedGenerators W T₀) (β i)) :
    AlgOfSize2 (G^[7] m) (selectedGenerators W T₀) ((pairOfGenerators W shiftDerivation).logJacobian2 β) := by
  have hT : T₀.card ≤ m := (Finset.card_le_univ T₀).trans (by omega)
  have hAuxBound6 : ∀ k, T₀.card ≤ G^[k] m := fun k => hT.trans (le_growth_iterate hG k m)
  have h2 : 2 ≤ G^[4] m := (by omega : 2 ≤ m).trans (le_growth_iterate hG 4 m)
  have hFrameCond : ∀ s, (independentGeneratorData W T₀ hind).StructuralData (G^[4] m) fun l =>
      shiftDerivation s ((independentGeneratorData W T₀ hind).y l) := by
    intro s
    refine ⟨(Eq.le (by convert Fintype.card_fin T₀.card <;> rfl)).trans (hAuxBound6 4),
      (Eq.le (by convert Fintype.card_fin T₀.card <;> rfl)).trans (hAuxBound6 4), fun l => ?_⟩
    have h := hDual l s
    change shiftDerivation s (pairCoords W (pairCoordIndex T₀ l)) = _ at h
    change AlgOfSize2 _ (selectedGenerators W T₀) (shiftDerivation s (selectedGenerators W T₀ l))
    rw [← pair_coords_at_selected_index W T₀ (fun t => hind.ne_zero t) l, h]
    split_ifs
    · exact alg_of_size_one_of_two_le3 _ h2
    · exact alg_of_size_zero_of_one_le2 _ (by omega)
  have hD : ∀ i s, AlgOfSize2 (G^[5] m) (selectedGenerators W T₀) (shiftDerivation s (β i)) := fun i s =>
    alg_of_size_iterate_succ (hL.2.2.2.2.2.2.2.1 (independentGeneratorData W T₀ hind) (G^[4] m) (shiftDerivation s)
        (β i) (hFrameCond s) (hβ i))
  have hI : ∀ i, AlgOfSize2 (G^[5] m) (selectedGenerators W T₀) (β i)⁻¹ := fun i =>
    alg_of_size_iterate_succ (hL.1 (independentGeneratorData W T₀ hind) (G^[4] m) _ _ (hβ i) (hβ i)).2.2.2.1
  have hE : ∀ i s, AlgOfSize2 (G^[6] m) (selectedGenerators W T₀) (shiftDerivation s (β i) / β i) := fun i s => by
    rw [div_eq_mul_inv]
    exact alg_of_size_iterate_succ (hL.1 (independentGeneratorData W T₀ hind) (G^[5] m) _ _ (hD i s) (hI i)).2.1
  exact alg_of_size_iterate_succ ((hL.2.1 (independentGeneratorData W T₀ hind) (G^[6] m) (Fin T₀.card)).2
    (Matrix.of fun i j => shiftDerivation j (β i) / β i) (by simpa using hAuxBound6 6) fun i j => hE i j)

end CoordinateSizeEstimates

namespace CoordinateSizeEstimates

variable (S : ProductCompatibility) {C : Type} [Field C] [CharZero C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C]
  {N p : ℕ} (θ : S.k) (lam : Fin p × Fin S.ω.g → S.E) (y : Fin N × Fin (S.r + 1) → C)

private theorem aeval_specialise5 {k K : Type} [Field k] [CommRing K] [Algebra k K] {r : ℕ} (t : k)
    (f : Fin (r + 1) → K) (q : MvPolynomial (Option (Fin (r + 1))) ℤ) :
    aeval f (GeneratedCotangent2.specialise2 t q) = aeval (fun o => o.elim (algebraMap k K t) f) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [GeneratedCotangent2.specialise2]
  | add p q hp hq => simp_all [GeneratedCotangent2.specialise2]
  | mul_X p o hp => cases o <;> simp_all [GeneratedCotangent2.specialise2]

private theorem quot_of_size_two_shifted_chart_ratio (j : Fin N) (b l : Fin (S.r + 1)) (ε : Fin 2) :
    QuotOfSize2 2 (pairCoords (coordinateGenerators θ lam y)) (shiftedChartRatio2 S θ lam y j b l ε) := by
  classical
  let σ := Fin (Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) + 1)
  let e : Fin N × Fin (S.r + 1) → σ := fun jacobian_eq_prod_mul_log_jacobian =>
      (Fintype.equivFin _ (some (Sum.inr jacobian_eq_prod_mul_log_jacobian))).succ
  have hε : ((ε : ℕ) : ℤ).natAbs ≤ 2 ^ 0 := by
    have := ε.isLt
    simp only [Int.natAbs_natCast, pow_zero]
    omega
  have hC : Bounded2 0 (MvPolynomial.C ((ε : ℕ) : ℤ) : MvPolynomial σ ℤ) := (polynomial_bound_properties2 σ σ 0 0 0 0).2.2.2.1 _ hε
  have hBase4 : Bounded2 2 (1 : MvPolynomial σ ℤ) := by
    simpa using (polynomial_bound_properties2 σ σ 2 2 0 0).2.2.2.1 1 (by norm_num)
  by_cases h0 : y (j, l) = 0 ∨ y (j, b) = 0
  · have hCoord2 : shiftedChartRatio2 S θ lam y j b l ε =
        aeval (pairCoords (coordinateGenerators θ lam y)) (MvPolynomial.C ((ε : ℕ) : ℤ) : MvPolynomial σ ℤ) := by
      apply Subtype.ext
      rcases h0 with h0 | h0 <;> simp [shiftedChartRatio2, trivialAbelianVariety, h0]
    exact ⟨MvPolynomial.C ((ε : ℕ) : ℤ), 1, (polynomial_bound_properties2 σ σ 0 2 _ 0).1 (by norm_num) hC, hBase4, by simp,
      by rw [map_one, one_mul, hCoord2]⟩
  · push_neg at h0
    obtain ⟨hl, hb⟩ := h0
    have hxl : pairCoords (coordinateGenerators θ lam y) (e (j, l)) = trivialAbelianVariety S θ lam y j l :=
        pair_coords_succ_eq_generator_of_ne_zero _ _ hl
    have hxb : pairCoords (coordinateGenerators θ lam y) (e (j, b)) = trivialAbelianVariety S θ lam y j b :=
        pair_coords_succ_eq_generator_of_ne_zero _ _ hb
    have hb' : trivialAbelianVariety S θ lam y j b ≠ 0 := fun h => hb (congrArg Subtype.val h)
    have hX : ∀ v : σ, Bounded2 1 (X v : MvPolynomial σ ℤ) := (polynomial_bound_properties2 σ σ 1 1 0 0).2.2.1
    have hCX : Bounded2 1 (MvPolynomial.C ((ε : ℕ) : ℤ) * X (e (j, b)) : MvPolynomial σ ℤ) := by
      simpa using (polynomial_bound_properties2 σ σ 0 1 (MvPolynomial.C ((ε : ℕ) : ℤ)) (X (e (j, b)))).2.2.2.2.2.2.1 hC (hX _)
    refine ⟨X (e (j, l)) + MvPolynomial.C ((ε : ℕ) : ℤ) * X (e (j, b)), X (e (j, b)),
      (polynomial_bound_properties2 σ σ 1 1 (X (e (j, l))) _).2.2.2.2.2.1 (hX _) hCX,
      (polynomial_bound_properties2 σ σ 1 2 (X (e (j, b))) 0).1 (by norm_num) (hX _), ?_, ?_⟩
    · rw [aeval_X, hxb]
      exact hb'
    · rw [map_add, map_mul, aeval_X, aeval_X, aeval_C, hxl, hxb]
      simp only [shiftedChartRatio2, algebraMap_int_eq, eq_intCast, Int.cast_natCast]
      field_simp

private theorem alg_of_size_chart_ratio {G : ℕ → ℕ} (hL : Size2.BoxEstimates G) (hG : Good G)
    (T₀ : Finset (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))))
    (hind : AlgebraicIndependent ℚ fun t : T₀ => coordinateGenerators θ lam y t) {m : ℕ}
    (hAtomCount2 : ∀ i, AlgOfSize2 m (fun t : T₀ => coordinateGenerators θ lam y t) (coordinateGenerators θ lam y i))
        (j : Fin N) (b l : Fin (S.r + 1)) :
    AlgOfSize2 (G^[2] m) (selectedGenerators (coordinateGenerators θ lam y) T₀) (trivialAbelianVariety S θ lam y j l /
        trivialAbelianVariety S θ lam y j b) := by
  have hPoint4 : ∀ l, AlgOfSize2 m (selectedGenerators (coordinateGenerators θ lam y) T₀)
      (trivialAbelianVariety S θ lam y j l) := fun l =>
    alg_of_size_generator_of_selected _ T₀ le_rfl (some (.inr (j, l))) (hAtomCount2 _)
  have hinv : AlgOfSize2 (G m) (selectedGenerators (coordinateGenerators θ lam y) T₀) (trivialAbelianVariety S θ lam y j b)⁻¹ :=
    (hL.1 (independentGeneratorData _ T₀ hind) m _ _ (hPoint4 b) (hPoint4 b)).2.2.2.1
  rw [div_eq_mul_inv]
  exact alg_of_size_iterate_succ (k := 1) (hL.1 (independentGeneratorData _ T₀ hind) (G m) _ _ (alg_of_size_mono2
      (hPoint4 l) (le_growth4 hG m)) hinv).2.1

private theorem alg_of_size_shifted_ratio2 {G : ℕ → ℕ} (hL : Size2.BoxEstimates G) (hG : Good G)
    (T₀ : Finset (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))))
    (hind : AlgebraicIndependent ℚ fun t : T₀ => coordinateGenerators θ lam y t) {m : ℕ}
    (hAtomCount2 : ∀ i, AlgOfSize2 m (fun t : T₀ => coordinateGenerators θ lam y t) (coordinateGenerators θ lam y i))
        (j : Fin N) (b l : Fin (S.r + 1))
    (ε : Fin 2) : AlgOfSize2 (G^[4] m) (selectedGenerators (coordinateGenerators θ lam y) T₀) (shiftedChartRatio2 S θ lam y j b l ε) := by
  have hq := alg_of_size_chart_ratio S θ lam y hL hG T₀ hind hAtomCount2 j b l
  have hε : AlgOfSize2 (G^[3] m) (selectedGenerators (coordinateGenerators θ lam y) T₀) (((ε : ℕ) : ℤ) :
      gen (coordinateGenerators θ lam y)) :=
    alg_of_size_iterate_succ ((hL.1 (independentGeneratorData _ T₀ hind) (G^[2] m) _ _ hq hq).2.2.2.2.2 _
      (by rw [Int.natAbs_natCast]; exact (Nat.le_of_lt_succ ε.isLt).trans Nat.one_le_two_pow))
  have h : AlgOfSize2 (G^[4] m) (selectedGenerators (coordinateGenerators θ lam y) T₀)
      (trivialAbelianVariety S θ lam y j l / trivialAbelianVariety S θ lam y j b + (((ε : ℕ) : ℤ) :
          gen (coordinateGenerators θ lam y))) :=
    alg_of_size_iterate_succ (hL.1 (independentGeneratorData _ T₀ hind) (G^[3] m) _ _ (alg_of_size_mono2 hq (le_growth4 hG _)) hε).1
  rw [Int.cast_natCast] at h
  exact h

private theorem alg_of_size_chart_coeff {G : ℕ → ℕ} (hL : Size2.BoxEstimates G) (hG : Good G) {g : ℕ} (hS : S.DataAndLawsOfSize g θ)
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    (T₀ : Finset (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))))
    (hind : AlgebraicIndependent ℚ fun t : T₀ => coordinateGenerators θ lam y t) {m : ℕ} (hgm : g ≤ m)
    (hAtomCount2 : ∀ i, AlgOfSize2 m (fun t : T₀ => coordinateGenerators θ lam y t) (coordinateGenerators θ lam y i))
        (j : Fin N) (b : Fin (S.r + 1))
    (i : Fin p) (l : Fin (S.r + 1)) :
    AlgOfSize2 (G^[3] m) (selectedGenerators (coordinateGenerators θ lam y) T₀) (chartCoeff S θ lam y hθ j b i l) := by
  classical
  obtain ⟨_, hD, -⟩ := hS
  choose q hqb hqBound2 using fun a => hD.2.2.2.2.2.2.2 a b l
  have hGenusLe : S.ω.g ≤ g := hD.2.2.2.2.2.1
  let κ := Fin S.ω.g ⊕ Option (Fin (S.r + 1))
  let w : κ → gen (coordinateGenerators θ lam y) := Sum.elim (fun a => lambdaInGen S θ lam y (i, a))
    fun o => o.elim (thetaInGen S θ lam y hθ) fun l' => trivialAbelianVariety S θ lam y j l' / trivialAbelianVariety S θ lam y j b
  let P : MvPolynomial κ ℤ := ∑ a, X (Sum.inl a) * rename Sum.inr (q a)
  have hPointwise : ∀ a ∈ (Finset.univ : Finset (Fin S.ω.g)), Bounded2 (1 + g) (X (Sum.inl a) * rename Sum.inr (q a) :
      MvPolynomial κ ℤ) := fun a _ =>
    (polynomial_bound_properties2 κ κ 1 g (X (Sum.inl a)) (rename Sum.inr (q a))).2.2.2.2.2.2.1
      ((polynomial_bound_properties2 κ κ 1 1 0 0).2.2.1 _)
      ((polynomial_bound_properties2 (Option (Fin (S.r + 1))) κ g g (q a) 0).2.2.2.2.2.2.2.2.2.1 (hqb a) _)
  have hP0 : Bounded2 (1 + g + S.ω.g) P := by
    simpa using ((polynomial_bound_properties2 κ (Fin S.ω.g) (1 + g) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ _ hPointwise).1
  have hTwoM : 1 + g + S.ω.g ≤ G^[2] m :=
    (by omega : 1 + g + S.ω.g ≤ 2 * m + 1).trans ((two_mul_add_one_le_growth hG m).trans (le_growth4 hG _))
  have hP : Bounded2 (G^[2] m) P := (polynomial_bound_properties2 κ κ _ _ P 0).1 hTwoM hP0
  have hBase4 : Bounded2 (G^[2] m) (1 : MvPolynomial κ ℤ) := by
    simpa using (polynomial_bound_properties2 κ κ (G^[2] m) 0 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  have hHalfBound : m ≤ G^[2] m := le_growth_iterate hG 2 m
  have hw : ∀ v, AlgOfSize2 (G^[2] m) (selectedGenerators (coordinateGenerators θ lam y) T₀) (w v) := by
    rintro (a | _ | l')
    · exact alg_of_size_generator_of_selected _ T₀ hHalfBound (some (.inl (i, a))) (hAtomCount2 _)
    · exact alg_of_size_generator_of_selected _ T₀ hHalfBound none (hAtomCount2 _)
    · exact alg_of_size_chart_ratio S θ lam y hL hG T₀ hind hAtomCount2 j b l'
  have hGeneratedAux : aeval w P = chartCoeff S θ lam y hθ j b i l := by
    apply Subtype.ext
    rw [coe_aeval_int_gen3]
    simp only [P, map_sum, map_mul, aeval_X, aeval_rename]
    change _ = ∑ a, algebraMap S.E C (lam (i, a)) * aeval (fun m => y (j, m) / y (j, b)) (S.ω.c a b l)
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← hqBound2 a, aeval_specialise5]
    refine congrArg₂ (· * ·) rfl (congrArg (fun f => aeval f (q a)) (funext fun o => ?_))
    cases o <;> simp [w, thetaInGen, trivialAbelianVariety]
  exact alg_of_size_iterate_succ ((hL.2.1 (independentGeneratorData _ T₀ hind) (G^[2] m) κ).1 w _ hw ⟨P, 1,
      hP, hBase4, by simp, by rw [map_one]; exact (one_mul _).trans hGeneratedAux.symm⟩)

end CoordinateSizeEstimates

open Classical CoordinateSizeEstimates in
theorem exists_dual_basis_and_few_coordinates {G : ℕ → ℕ} (hL : Size2.BoxEstimates G) (hG : Good G) (S :
    ProductCompatibility) (g : ℕ) (θ : S.k)
    (hS : S.DataAndLawsOfSize g θ) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (C : Type) [Field C] [CharZero C]
    [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] (N p : ℕ) (n : Fin N → ℕ)
    (o : Fin N → Fin (S.r + 1)) (y : Fin N × Fin (S.r + 1) → C) (lam : Fin p × Fin S.ω.g → S.E)
    (hLamLowerBound : ∀ i, Exceptional2 g fun _ : Unit => lam i)
    (hy : ∀ j, 0 < n j ∧ n j ≤ g ∧ S.ω.InChart2 (o j) (fun l => y (j, l))) (m : ℕ) (hgm : g ≤ m)
    (hcard : Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) + 2 ≤ m)
    (T₀ : Finset (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))))
    (hind : AlgebraicIndependent ℚ fun t : T₀ => coordinateGenerators θ lam y t)
    (hAtomCount2 : ∀ i, AlgOfSize2 m (fun t : T₀ => coordinateGenerators θ lam y t) (coordinateGenerators θ lam y i))
    (shiftDerivation : Basis (Fin T₀.card) (gen (coordinateGenerators θ lam y)) (Derivation ℚ (gen
        (coordinateGenerators θ lam y)) (gen (coordinateGenerators θ lam y))))
    (hDual : ExplicitBoundsAndTwoVarietyInputs.IsAdmissiblePair2 (pairOfGenerators (coordinateGenerators θ lam
        y) shiftDerivation) (pairCoordIndex T₀)) :
    (frames S θ lam y shiftDerivation).card ≤ G^[20] m ∧
      (∀ β ∈ frames S θ lam y shiftDerivation, ∀ i, QuotOfSize2 2 (pairOfGenerators (coordinateGenerators θ
          lam y) shiftDerivation).x (β i)) ∧
      Field.IsAdmissible8 (G^[20] m) ((pairOfGenerators (coordinateGenerators θ lam y) shiftDerivation).x ∘
          pairCoordIndex T₀) (specialisationGenerators S θ lam y hθ n shiftDerivation) := by
  have hc := hcard
  simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hc
  have hm : 2 ≤ m := by omega
  have hr : S.r + 1 ≤ m := by
    obtain ⟨_, hD, -⟩ := hS
    exact hD.2.2.2.1.trans hgm
  have hT : T₀.card ≤ m := (Finset.card_le_univ T₀).trans (by omega)
  have hNLeReal : N * (S.r + 1) ≤ m := by omega
  have hpg : p * S.ω.g ≤ m := by omega
  have hCubeLe : m ≤ m ^ 3 := Nat.le_self_pow (by norm_num) m
  have hCubeBound16 : m * m * 2 ≤ m ^ 3 := by nlinarith
  have hSizeBound26 : (shiftedChartRatios S θ lam y).card ≤ m ^ 3 := by
    unfold shiftedChartRatios
    refine Finset.card_image_le.trans ?_
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    calc N * ((S.r + 1) * ((S.r + 1) * 2)) = N * (S.r + 1) * (S.r + 1) * 2 := by ring
      _ ≤ m * m * 2 := Nat.mul_le_mul_right 2 (Nat.mul_le_mul hNLeReal hr)
      _ ≤ m ^ 3 := hCubeBound16
  have hframes : (frames S θ lam y shiftDerivation).card ≤ (m ^ 3) ^ m := by
    unfold frames
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (Nat.pow_le_pow_left hSizeBound26 _).trans (Nat.pow_le_pow_right (by positivity) hT)
  have hPow20 : ∀ k ≤ 20, G^[k] m ≤ G^[20] m := fun k hk => growth_iterate_mono6 hG hk m
  have hx : (pairOfGenerators (coordinateGenerators θ lam y) shiftDerivation).x ∘ pairCoordIndex T₀ =
      selectedGenerators (coordinateGenerators θ lam y) T₀ :=
    funext (pair_coords_at_selected_index _ T₀ fun t => hind.ne_zero t)
  have hmem : ∀ β ∈ frames S θ lam y shiftDerivation, ∀ i, ∃ j b l ε, shiftedChartRatio2 S θ lam y j b l ε = β i := by
    intro β hβ i
    unfold frames at hβ
    have h := Fintype.mem_piFinset.1 (Finset.mem_filter.1 hβ).1 i
    unfold shiftedChartRatios at h
    obtain ⟨q, -, hq⟩ := mem_image_iff3.1 h
    exact ⟨_, _, _, _, hq⟩
  refine ⟨(le_growth_iterate_two_of_cubic_pow_bound hG hm (by linarith [hframes])).trans (hPow20 2 (by norm_num)),
      fun β hβ i => ?_, ?_, ?_⟩
  · obtain ⟨j, b, l, ε, h⟩ := hmem β hβ i
    rw [← h]
    exact quot_of_size_two_shifted_chart_ratio S θ lam y j b l ε
  · refine (le_growth_iterate_two_of_cubic_pow_bound hG hm ?_).trans (hPow20 2 (by norm_num))
    unfold specialisationGenerators
    refine (card_union_five_singleton_le _ _ _ _ _ _).trans (le_trans (b := m ^ 3 + m ^ 3 + m + 1 + m + (m ^ 3) ^ m) ?_ ?_)
    · refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hSizeBound26 ?_)
        ((card_image_le2 _ _).trans ?_)) 1) ((card_image_le2 _ _).trans ?_)) ((card_image_le2 _ _).trans hframes)
      · by_cases hg0 : S.ω.g = 0
        · haveI : IsEmpty (Fin S.ω.g) := ⟨fun a => by have := a.isLt; omega⟩
          refine (Finset.card_le_one.2 fun a ha b hb => ?_).trans (by omega)
          obtain ⟨q, -, rfl⟩ := mem_image_iff3.1 ha
          obtain ⟨q', -, rfl⟩ := mem_image_iff3.1 hb
          apply Subtype.ext
          simp [chartCoeff]
        · have hp : p ≤ m := (Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero hg0)).trans hpg
          refine (card_image_le2 _ _).trans ?_
          simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
          calc N * ((S.r + 1) * (p * (S.r + 1))) = N * (S.r + 1) * (S.r + 1) * p := by ring
            _ ≤ m * m * m := Nat.mul_le_mul (Nat.mul_le_mul hNLeReal hr) hp
            _ = m ^ 3 := by ring
      · rw [Finset.card_univ, Fintype.card_fin]
        exact (Nat.le_mul_of_pos_right N (Nat.succ_pos _)).trans hNLeReal
      · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
        exact hpg
    · have h1 : 1 ≤ m ^ 3 := by omega
      linarith
  · rw [hx]
    intro v hWitness
    unfold specialisationGenerators at hWitness
    rcases mem_union_iff.1 hWitness with hWitness | hWitness
    swap
    · obtain ⟨β, hβ, rfl⟩ := mem_image_iff3.1 hWitness
      refine alg_of_size_mono2 (alg_of_size_log_jacobian5 hL hG _ T₀ hind shiftDerivation hDual hcard β fun i =>
          ?_) (hPow20 7 (by norm_num))
      obtain ⟨j, b, l, ε, h⟩ := hmem β hβ i
      rw [← h]
      exact alg_of_size_shifted_ratio2 S θ lam y hL hG T₀ hind hAtomCount2 j b l ε
    rcases mem_union_iff.1 hWitness with hWitness | hWitness
    swap
    · obtain ⟨ia, -, rfl⟩ := mem_image_iff3.1 hWitness
      exact alg_of_size_generator_of_selected _ T₀ (le_growth_iterate hG 20 m) (some (.inl ia)) (hAtomCount2 _)
    rcases mem_union_iff.1 hWitness with hWitness | hWitness
    swap
    · obtain rfl := Finset.mem_singleton.1 hWitness
      exact alg_of_size_generator_of_selected _ T₀ (le_growth_iterate hG 20 m) none (hAtomCount2 none)
    rcases mem_union_iff.1 hWitness with hWitness | hWitness
    swap
    · obtain ⟨j, -, rfl⟩ := mem_image_iff3.1 hWitness
      have h1 : AlgOfSize2 m (selectedGenerators (coordinateGenerators θ lam y) T₀) 1 := alg_of_size_one_of_two_le3 _ hm
      have hn : AlgOfSize2 (G^[1] m) (selectedGenerators (coordinateGenerators θ lam y) T₀) (((n j : ℕ) : ℤ) :
          gen (coordinateGenerators θ lam y)) :=
        alg_of_size_iterate_succ (k := 0) ((hL.1 (independentGeneratorData _ T₀ hind) m _ _ h1 h1).2.2.2.2.2 _ (by
          rw [Int.natAbs_natCast]
          exact ((hy j).2.1.trans hgm).trans (Nat.lt_two_pow_self (n := m)).le))
      have h := alg_of_size_iterate_succ (k := 1) (hL.1 (independentGeneratorData _ T₀ hind) (G^[1] m) _ _ hn hn).2.2.2.1
      rw [Int.cast_natCast] at h
      exact alg_of_size_mono2 h (hPow20 2 (by norm_num))
    rcases mem_union_iff.1 hWitness with hWitness | hWitness
    · unfold shiftedChartRatios at hWitness
      obtain ⟨q, -, rfl⟩ := mem_image_iff3.1 hWitness
      exact alg_of_size_mono2 (alg_of_size_shifted_ratio2 S θ lam y hL hG T₀ hind hAtomCount2 _ _ _ _) (hPow20 4 (by norm_num))
    · obtain ⟨q, -, rfl⟩ := mem_image_iff3.1 hWitness
      exact alg_of_size_mono2 (alg_of_size_chart_coeff S θ lam y hL hG hS hθ T₀ hind hgm hAtomCount2 _ _ _ _) (hPow20 3 (by norm_num))

end ArithmeticResults.LogCotangent2.CoordinateHeightReduction
