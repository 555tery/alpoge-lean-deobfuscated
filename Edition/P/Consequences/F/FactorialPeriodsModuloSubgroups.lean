/- Reading edition
Combines bounded specialisation hypotheses with factorial automorphism stability to find a
representative modulo a subgroup whose period divides a product of two factorials.
-/

module
public import P.Consequences.C.ChartTransferAndExceptionalCoordinates
public import P.Consequences.F.FactorialFixityOfSpecialisedBasisEntries
public import P.Consequences.B.BoundedUnivariateAlgebraicRelations
public import P.Consequences.C.CompositionOfAlgebraicSizeBounds
public import P.Consequences.F.FactorialAutomorphismPeriodOfRoots
public import P.Consequences.B.BoundedRationalFunctionSpecialisation
public import P.Consequences.S.SpecialisationLocusInterface
public import P.Consequences.A.AutomorphismEquivarianceOfLogForms
public import P.Consequences.C.CommonPeriodsForAlgebraicElements
public import P.Consequences.B.BoundedChartArithmetic
public import P.Consequences.A.AlgebraicIndependenceExtension
public import P.Consequences.G.GenericLiftsViaFormalPowerSeries
public import P.Consequences.P.ProjectiveSpecialisationAndTranscendence

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.FramePeriodReduction
open MvPolynomial ArithmeticCore.V.Vojta


private theorem alg_of_size_mono3 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, hHNonneg, hErrorBound, hHx⟩ := hx
  exact ⟨H, hHNonneg, hErrorBound.mono h, hHx⟩

private theorem map_aeval_int {τ A B F : Type} [CommRing A] [CommRing B] [FunLike F A B] [RingHomClass F A B]
    (f : F) (v : τ → A) (p : MvPolynomial τ ℤ) : f (aeval v p) = aeval (fun i => f (v i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem eval2_map_rename_eq_comp {B κ κ' : Type} [CommRing B] (f : κ → κ') (v : κ' → B)
    (R : Polynomial (MvPolynomial κ ℤ)) (z : B) :
    (R.map (rename f).toRingHom).eval₂ (aeval v).toRingHom z = R.eval₂ (aeval (v ∘ f)).toRingHom z := by
  rw [Polynomial.eval₂_map]
  congr 1
  exact RingHom.ext fun p => by simp [aeval_rename]

private theorem pow_apply_eq_self_of_fixed {E : Type} [Field E] (τ : E ≃+* E) {z : E} (h : τ z = z) (c : ℕ) :
    (τ ^ c) z = z := by
  rw [ArithmeticPeriodReduction.ring_equiv_pow_apply_eq_iterate]
  exact Function.iterate_fixed h c

private theorem specializes_polynomial_relations_of_alg_hom {E Ω n : Type} [Field E] [Field Ω] [Algebra E Ω] (A : Subalgebra E Ω)
    (φ : A →ₐ[E] E) (η : n → Ω) (hη : ∀ l, η l ∈ A) : SpecializesPolynomialRelations E η fun l => φ ⟨η l, hη l⟩ := by
  intro p hp
  have h1 : aeval (fun l => (⟨η l, hη l⟩ : A)) p = 0 := by
    apply Subtype.val_injective
    rw [← A.val_apply, ← SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4, ZeroMemClass.coe_zero]
    exact hp
  rw [SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4 φ (fun l => (⟨η l, hη l⟩ : A)) p, h1, map_zero]

private theorem exists_small_subset_preserving_algebraicity {Ω τ P : Type} [Field Ω] [CharZero Ω] [Fintype τ] [Finite P]
    (y : τ → Ω) (z : P → Ω) (hz : ∀ j, IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) (z j)) :
    ∃ t : Finset P, t.card ≤ Fintype.card τ ∧
      ∀ x : Ω, IsAlgebraic (gen z) x → IsAlgebraic (gen fun s : t => z s) x := by
  classical
  have := Fintype.ofFinite P
  obtain ⟨t, -, hind, hOver, -⟩ := DifferenceEquationsReduction.exists_strict_preserving_rel (E := ℚ) (Empty.elim : Empty → Ω) z Finset.univ
    (Empty.elim : Empty → Ω) algebraicIndependent_empty_type algebraicIndependent_empty_type fun c => c.elim
  have he : Set.range (Empty.elim : Empty → Ω) = ∅ := Set.range_eq_empty _
  have hrange : Set.range (Sum.elim (Empty.elim : Empty → Ω) fun s : t => z s) = Set.range fun s : t => z s := by
    rw [Set.Sum.elim_range, he, Set.empty_union]
  have hgen : Set.range (Empty.elim : Empty → Ω) ∪ z '' ↑(Finset.univ : Finset P) = Set.range z := by
    rw [he, Set.empty_union, Finset.coe_univ, Set.image_univ]
  have hIndep2 : AlgebraicIndependent ℚ fun s : t => z s := hind.comp Sum.inr Sum.inr_injective
  refine ⟨t, ?_, fun x hx => ?_⟩
  ·
    let M := AlgebraicIndependent.matroid ℚ Ω
    have hI : M.Indep (Set.range fun s : t => z s) := AlgebraicIndependent.matroid_indep_iff.2 hIndep2.to_subtype_range
    have hsub : (Set.range fun s : t => z s) ⊆ M.closure (Set.range y) := by
      rintro _ ⟨c, rfl⟩
      rw [AlgebraicIndependent.matroid_closure_eq]
      exact (Subalgebra.mem_algebraicClosure _ _).2 (hz c)
    have h1 := hI.encard_le_eRk_of_subset hsub
    rw [Matroid.eRk_closure_eq] at h1
    have h2 := h1.trans (M.eRk_le_encard _)
    rw [hIndep2.injective.encard_range] at h2
    have h3 : (Set.range y).encard ≤ ENat.card τ := by
      rw [← Set.image_univ, ← Set.encard_univ]
      exact Set.encard_image_le _ _
    have h4 := h2.trans h3
    simp only [ENat.card_eq_coe_fintype_card, Fintype.card_coe] at h4
    exact_mod_cast h4
  · have h := hOver x (by rw [hgen]; exact hx)
    rwa [hrange] at h


theorem exists_periodic_coset_representative {G : ℕ → ℕ} (hG : Good G) (hT : QuantitativeInputs G) (hStability : FactorialAutomorphismStability G) (S : ProductCompatibility)
    {Ω₁ : Type} [Field Ω₁] [CharZero Ω₁] [Algebra S.k Ω₁] [Algebra S.E Ω₁]
    [IsScalarTower S.k S.E Ω₁] {ι κ : Type} [Fintype ι] (W : ι → Ω₁) (T' : Finset ι) (modularRelationBound : ι → S.E)
    (m : ℕ) (hind : AlgebraicIndependent ℚ fun t : T' => W t) (hsize : ∀ i, AlgOfSize2 m (fun t : T' => W t) (W i))
    (hspec : SpecializesPolynomialRelations S.E W modularRelationBound)
    (hNonvanish16 : ∀ h : MvPolynomial ι ℤ, Bounded2 (G^[50] m) h → aeval W h ≠ 0 → aeval modularRelationBound h ≠ 0)
    (hcard : Fintype.card ι ≤ m) (hr : S.r + 1 ≤ m) (σ : S.E ≃ₐ[S.k] S.E) (s : Ω₁ ≃+* Ω₁) (a b : κ → ι)
    (hab : ∀ j, modularRelationBound (b j) = σ (modularRelationBound (a j))) (hs : ∀ j, s (W (a j)) = W (b j)) {N : Type} [Fintype N]
    [DecidableEq N] (A : Matrix N N ℚ) (hA : IsUnit A) (V : Submodule Ω₁ (N → Ω₁))
    (hV : ∀ v ∈ V, ∃ u ∈ V, (fun i => s (v i)) = (A.map (algebraMap ℚ Ω₁)).mulVec u) {q : ℕ}
    (e : Fin q → N → Ω₁) (pivot7 : Fin q → N) (heMem7 : ∀ t, e t ∈ V)
    (hPivot : ∀ t t', e t (pivot7 t') = if t = t' then 1 else 0) (hExpand26 : ∀ v ∈ V, v = ∑ t, v (pivot7 t) • e t)
    (hquot : ∀ t i, ∃ A B : MvPolynomial κ ℤ, Bounded2 (G^[20] m) A ∧ Bounded2 (G^[20] m) B ∧
      aeval (W ∘ a) B ≠ 0 ∧ aeval (W ∘ a) B * e t i = aeval (W ∘ a) A)
    (coordIndex3 : Fin (S.r + 1) → ι) (targetPoint2 : S.G.RationalPoint2 Ω₁) (hPBoundBase : targetPoint2.Has2 fun l => W (coordIndex3 l)) {o : Fin (S.r + 1)}
    (baseMap : Fin (S.r + 1) → Ω₁) (Q₀ : S.G.RationalPoint2 Ω₁) (hQ3 : Q₀.Has2 baseMap) (hChartData : S.ω.InChart2 o baseMap)
    (H : AddSubgroup (S.G.RationalPoint2 S.E)) (hPointMem : S.specialisations (targetPoint2 - Q₀) = H) (T₀ : Finset (Fin (S.r + 1)))
    (hIndepAux8 : AlgebraicIndependent ℚ fun t : T₀ => W (coordIndex3 t)) {g : ℕ} (hgm : g ≤ m)
    (hBaseMapSize : ∀ l, AlgOfSize2 g (fun t : T₀ => W (coordIndex3 t)) (baseMap l))
    (hBaseMapAlgebraic : ∀ l, IsAlgebraic (gen fun invLambdaPow : Fin q × N => e invLambdaPow.1 invLambdaPow.2) (baseMap l)) (x : S.G.RationalPoint2 S.E)
    (hx : x.Has2 fun l => modularRelationBound (coordIndex3 l)) :
    ∃ (hasLocalProduct_zeroSet : S.G.RationalPoint2 S.E) (M : ℕ), x - hasLocalProduct_zeroSet ∈ H ∧ M ≠ 0 ∧
      M ∣ (G (Fintype.card N)).factorial * (G^[30] m).factorial ∧ (S.act2 σ ^ M) hasLocalProduct_zeroSet = hasLocalProduct_zeroSet := by
  classical
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  have hResult2 : Size2.QuotientClosure G := hT.1.2.1
  set y : T' → Ω₁ := fun t => W t
  let coeffMatrix9 := A
  choose A B hAStep hBb hB0 hAB using hquot
  set Z : Fin q × N → Ω₁ := fun invLambdaPow => e invLambdaPow.1 invLambdaPow.2
  have hZAlg : ∀ invLambdaPow, AlgOfSize2 (G^[21] m) y (Z invLambdaPow) := by
    intro invLambdaPow
    have h := ProductCompatibility.alg_of_size_aeval_div_aeval hResult2 hind (W ∘ a) (fun j => alg_of_size_mono3 (hG.le_growth_iterate 20 m) (hsize (a j)))
      (hAStep invLambdaPow.1 invLambdaPow.2) (hBb invLambdaPow.1 invLambdaPow.2) (hB0 invLambdaPow.1 invLambdaPow.2)
    have he : Z invLambdaPow = aeval (W ∘ a) (A invLambdaPow.1 invLambdaPow.2) / aeval (W ∘ a) (B invLambdaPow.1 invLambdaPow.2) :=
      eq_div_of_mul_eq (hB0 invLambdaPow.1 invLambdaPow.2) (by rw [mul_comm]; exact hAB invLambdaPow.1 invLambdaPow.2)
    rw [Function.iterate_succ_apply', he]
    exact h
  have hCardTPrime : Fintype.card T' ≤ m := by
    rw [Fintype.card_coe]
    exact (Finset.card_le_univ T').trans hcard
  have hCardTZero : Fintype.card T₀ ≤ m := by
    rw [Fintype.card_coe]
    exact (Finset.card_le_univ T₀).trans (by rw [Fintype.card_fin]; exact hr)
  have hBaseAlg : ∀ l, AlgOfSize2 (G^[21] m) y (baseMap l) := by
    intro l
    have h := alg_of_size_trans_independent2 hG hT y hind (fun t : T₀ => W (coordIndex3 t)) hIndepAux8 (m := 2 * m) (by omega)
      (fun t => alg_of_size_mono3 (by omega) (hsize (coordIndex3 t))) (baseMap l) (hBaseMapSize l)
    refine alg_of_size_mono3 ?_ h
    have h2 : 2 * m ≤ G^[1] m := by
      have h1 : m + m ≤ G^[1] m := hG.val_add_le (i := 0) (b := m) le_rfl le_rfl
      omega
    exact (hG.iterate_mono_step 4 h2).trans (hG.iterate_growth_le_tower (by norm_num) le_rfl)
  obtain ⟨t, htcard, hOver⟩ := exists_small_subset_preserving_algebraicity y Z fun invLambdaPow =>
    BoundedGenericLift.is_algebraic_adjoin_of_alg_of_size (E := ℚ) hind (hZAlg invLambdaPow)
  have hM5 : Fintype.card t + Fintype.card T' + 1 ≤ G^[21] m := by
    have h1 : m + 1 ≤ G^[1] m := hG.lowerTail m
    have h2 : m + 1 + (m + 1) ≤ G^[2] m := hG.val_add_le h1 h1
    have h3 : G^[2] m ≤ G^[21] m := hG.iterate_growth_le_tower (by norm_num) le_rfl
    rw [Fintype.card_coe]
    omega
  choose R hR1 hDegR hRb hRootEval hRPrime2 using fun l => exists_bounded_relation_leading_ne_zero hT (κ := t) y hind (G^[21] m) hM5
    (fun s : t => Z s) (fun s => hZAlg s) (baseMap l) (hBaseAlg l) (hOver (baseMap l) (hBaseMapAlgebraic l))
  have hBAux2 : ∀ p : MvPolynomial κ ℤ, aeval (modularRelationBound ∘ b) p = σ (aeval (modularRelationBound ∘ a) p) := fun p => by
    rw [map_aeval_int σ]
    exact congrArg (fun v => aeval v p) (funext hab)
  have hWs : ∀ p : MvPolynomial κ ℤ, aeval (W ∘ b) p = s (aeval (W ∘ a) p) := fun p => by
    rw [map_aeval_int s]
    exact congrArg (fun v => aeval v p) (funext fun j => (hs j).symm)
  have haBound3 : ∀ t i, aeval (modularRelationBound ∘ a) (B t i) ≠ 0 := fun t i => by
    rw [← aeval_rename]
    exact hNonvanish16 _ (((hBb t i).rename a).mono (hG.iterate_growth_le_tower (by norm_num) le_rfl))
      (by rw [aeval_rename]; exact hB0 t i)
  let a' : (Fin q × N) ⊕ (Fin q × N) → MvPolynomial ι ℤ :=
    Sum.elim (fun invLambdaPow => rename a (A invLambdaPow.1 invLambdaPow.2)) fun invLambdaPow => rename b (A invLambdaPow.1 invLambdaPow.2)
  let b' : (Fin q × N) ⊕ (Fin q × N) → MvPolynomial ι ℤ :=
    Sum.elim (fun invLambdaPow => rename a (B invLambdaPow.1 invLambdaPow.2)) fun invLambdaPow => rename b (B invLambdaPow.1 invLambdaPow.2)
  let w : (Fin q × N) ⊕ (Fin q × N) → Ω₁ := Sum.elim Z fun invLambdaPow => s (Z invLambdaPow)
  have hb : ∀ j, aeval modularRelationBound (b' j) ≠ 0 := by
    rintro (invLambdaPow | invLambdaPow)
    · change aeval modularRelationBound (rename a _) ≠ 0
      rw [aeval_rename]
      exact haBound3 _ _
    · change aeval modularRelationBound (rename b _) ≠ 0
      rw [aeval_rename, hBAux2]
      exact (map_ne_zero σ).2 (haBound3 _ _)
  have hw : ∀ j, aeval W (b' j) * w j = aeval W (a' j) := by
    rintro (invLambdaPow | invLambdaPow)
    · change aeval W (rename a _) * e invLambdaPow.1 invLambdaPow.2 = aeval W (rename a _)
      rw [aeval_rename, aeval_rename]
      exact hAB _ _
    · change aeval W (rename b _) * s (e invLambdaPow.1 invLambdaPow.2) = aeval W (rename b _)
      rw [aeval_rename, aeval_rename, hWs, hWs, ← map_mul, hAB]
  let f : t → (Fin q × N) ⊕ (Fin q × N) := fun s => Sum.inl (s : Fin q × N)
  have hf : Function.Injective f := fun s s' h => Subtype.ext (Sum.inl_injective h)
  let R' : Fin (S.r + 1) → Polynomial (MvPolynomial ((Fin q × N) ⊕ (Fin q × N)) ℤ) :=
    fun l => (R l).map (rename f).toRingHom
  have hLeadingCoeffRename : ∀ l, (R' l).leadingCoeff = rename f (R l).leadingCoeff := fun l =>
    Polynomial.leadingCoeff_map_of_injective (rename_injective f hf) _
  have hMb : G (G^[20] m + G (G^[21] m) + Fintype.card t) ≤ G^[50] m := by
    have hIdentity8 : G (G^[21] m) = G^[22] m := (Function.iterate_succ_apply' G 21 m).symm
    have hPow20 : G^[20] m ≤ G^[22] m := hG.iterate_growth_le_tower (by norm_num) le_rfl
    have hc : Fintype.card t ≤ G^[23] m := by
      rw [Fintype.card_coe]
      exact htcard.trans (hCardTPrime.trans (hG.le_growth_iterate 23 m))
    have h1 : G^[20] m + G (G^[21] m) ≤ G^[23] m := by
      rw [hIdentity8]
      exact hG.val_add_le hPow20 le_rfl
    have h2 : G^[20] m + G (G^[21] m) + Fintype.card t ≤ G^[24] m := hG.val_add_le h1 hc
    exact (hG.growth_le_step h2).trans (hG.iterate_growth_le_tower (by norm_num) le_rfl)
  have hCoeffNeZero : ∀ l, aeval (fun s : t => aeval modularRelationBound (rename a (A (s : Fin q × N).1 (s : Fin q × N).2)) /
      aeval modularRelationBound (rename a (B (s : Fin q × N).1 (s : Fin q × N).2))) (R l).leadingCoeff ≠ 0 := fun l =>
    CosetListReduction.specialise_quotients_aeval_ne_zero hG hMb W modularRelationBound hNonvanish16 _ _
      (fun s => ⟨(hAStep _ _).rename a, (hBb _ _).rename a⟩) (fun s : t => Z s)
      (fun s => by rw [aeval_rename]; exact hB0 _ _)
      (fun s => by rw [aeval_rename, aeval_rename]; exact hAB _ _) _ (hRb l _) (hRPrime2 l)
  have hlead : ∀ l, aeval (fun j => aeval modularRelationBound (a' j) / aeval modularRelationBound (b' j)) (R' l).leadingCoeff ≠ 0 := fun l => by
    rw [hLeadingCoeffRename, aeval_rename]
    exact hCoeffNeZero l
  have hR' : ∀ l, (R' l).eval₂ (aeval w).toRingHom (baseMap l) = 0 := fun l => by
    rw [eval2_map_rename_eq_comp]
    exact hRootEval l
  obtain ⟨A', φ, hWAux5, hwAux5, hEtaAux2, hPhiMem10, hφw, hMemR⟩ :=
    CosetListReduction.exists_specialisation_of_roots (E := S.E) W modularRelationBound hspec a' b' w hb hw baseMap R' hR' hlead
  have hSigmaPeriodic : ∀ z : S.E, ∃ j : ℕ, j ≠ 0 ∧ (σ.toRingEquiv ^ j) z = z := fun z => by
    obtain ⟨j, hj, hzAux3⟩ := ArithmeticPeriodReduction.periodic_of_algebraic_extension σ z
    exact ⟨j, hj, by rw [ArithmeticPeriodReduction.ring_equiv_pow_apply_eq_iterate]; exact hzAux3⟩
  have hVal2 : ∀ invLambdaPow, φ ⟨Z invLambdaPow, hwAux5 (Sum.inl invLambdaPow)⟩ =
      aeval (modularRelationBound ∘ a) (A invLambdaPow.1 invLambdaPow.2) / aeval (modularRelationBound ∘ a) (B invLambdaPow.1 invLambdaPow.2) := fun invLambdaPow => by
    rw [← aeval_rename, ← aeval_rename]
    exact hφw (Sum.inl invLambdaPow)
  have hSigmaEq7 : ∀ invLambdaPow, φ ⟨s (Z invLambdaPow), hwAux5 (Sum.inr invLambdaPow)⟩ = σ (φ ⟨Z invLambdaPow, hwAux5 (Sum.inl invLambdaPow)⟩) := fun invLambdaPow => by
    rw [hVal2, map_div₀, ← hBAux2, ← hBAux2, ← aeval_rename, ← aeval_rename]
    exact hφw (Sum.inr invLambdaPow)
  have hfix : ∀ invLambdaPow, (σ.toRingEquiv ^ (G (Fintype.card N)).factorial) (φ ⟨Z invLambdaPow, hwAux5 (Sum.inl invLambdaPow)⟩) =
      φ ⟨Z invLambdaPow, hwAux5 (Sum.inl invLambdaPow)⟩ := fun invLambdaPow => by
    exact factorial_pow_fixes_specialised_basis hStability σ.toRingEquiv hSigmaPeriodic s coeffMatrix9 hA V hV (A'.restrictScalars ℚ) (φ.restrictScalars ℚ) e pivot7
      heMem7 hPivot hExpand26 (fun t i => hwAux5 (Sum.inl (t, i))) (fun t i => hwAux5 (Sum.inr (t, i))) (fun t i => hSigmaEq7 (t, i))
      invLambdaPow.1 invLambdaPow.2
  set J := (G (Fintype.card N)).factorial
  set F := (G^[30] m).factorial with hF
  let c : t → S.E := fun s => φ ⟨Z s, hwAux5 (Sum.inl s)⟩
  have hFixed35 : ∀ l, (σ.toRingEquiv ^ (J * F)) (φ ⟨baseMap l, hEtaAux2 l⟩) = φ ⟨baseMap l, hEtaAux2 l⟩ := by
    intro l
    set UniformPowerComparison := (R l).map (aeval c).toRingHom with hRadius2
    have hlc : (aeval c) (R l).leadingCoeff ≠ 0 := by
      have hc : c = fun s : t => aeval modularRelationBound (rename a (A (s : Fin q × N).1 (s : Fin q × N).2)) /
          aeval modularRelationBound (rename a (B (s : Fin q × N).1 (s : Fin q × N).2)) := funext fun s => hφw (Sum.inl s)
      rw [hc]
      exact hCoeffNeZero l
    have hMappedPolyNe : UniformPowerComparison ≠ 0 := fun h => hlc (by
      have h' : UniformPowerComparison.coeff (R l).natDegree = (aeval c) (R l).leadingCoeff := Polynomial.coeff_map _ _
      rw [← h', h, Polynomial.coeff_zero])
    have hRoot5 : UniformPowerComparison.IsRoot (φ ⟨baseMap l, hEtaAux2 l⟩) := by
      have h := hMemR l
      rw [eval2_map_rename_eq_comp] at h
      rw [Polynomial.IsRoot, hRadius2, Polynomial.eval_map]
      exact h
    have hCoeffBound : ∀ k, (σ.toRingEquiv ^ J) (UniformPowerComparison.coeff k) = UniformPowerComparison.coeff k := fun k => by
      rw [hRadius2, Polynomial.coeff_map]
      change (σ.toRingEquiv ^ J) (aeval c _) = aeval c _
      rw [map_aeval_int]
      exact congrArg (fun v => aeval v ((R l).coeff k)) (funext fun s => hfix s)
    have h := factorial_pow_fixes_root (σ.toRingEquiv ^ J) UniformPowerComparison hMappedPolyNe hCoeffBound hRoot5
    have hd : UniformPowerComparison.natDegree ≤ G^[30] m := by
      refine Polynomial.natDegree_map_le.trans ((hDegR l).trans ?_)
      exact (hG.growth_le_step (le_refl (G^[21] m))).trans (hG.iterate_growth_le_tower (by norm_num) le_rfl)
    obtain ⟨c', hc'⟩ := Nat.factorial_dvd_factorial hd
    rw [pow_mul, hF, hc', pow_mul]
    exact pow_apply_eq_self_of_fixed _ h c'
  let ξ : Fin (S.r + 1) → S.E := fun l => φ ⟨baseMap l, hEtaAux2 l⟩
  have hξ : S.ω.InChart2 o ξ := in_chart_of_specialisation S hChartData (specializes_polynomial_relations_of_alg_hom A' φ baseMap hEtaAux2)
  obtain ⟨hasLocalProduct_zeroSet, hPointHas⟩ : ∃ P : S.G.RationalPoint2 S.E, P.Has2 ξ := importedLogForms.RationalPoint2.exists_point_of_equations (ω := S.ω) S.homogeneous hξ.2.2
    ⟨o, hξ.1, by rw [hξ.2.1]; exact one_ne_zero⟩
  have hact : (S.act2 σ ^ (J * F)) hasLocalProduct_zeroSet = hasLocalProduct_zeroSet := by
    rw [arithmetic_action_pow_eq_action_pow]
    have h := has_arithmetic_action S (σ ^ (J * F)) hPointHas
    have hFixXi : (fun l => (σ ^ (J * F)) (ξ l)) = ξ := funext fun l => by
      have h' := hFixed35 l
      rw [ArithmeticPeriodReduction.ring_equiv_pow_apply_eq_iterate] at h'
      rw [AlgEquiv.coe_pow]
      exact h'
    rw [hFixXi] at h
    exact importedLogForms.RationalPoint2.Has2.ext h hPointHas
  obtain ⟨LocalLiftData, hLeAux4, -⟩ := ProductCompatibility.exists_coupling S (K := Ω₁) (L := S.E) A'.val Subtype.val_injective φ
  have h1 : (targetPoint2, x) ∈ LocalLiftData := by
    refine (hLeAux4 _ _).2 ⟨fun l => ⟨W (coordIndex3 l), hWAux5 (coordIndex3 l)⟩, hPBoundBase, ?_⟩
    have hXs : (fun l => φ ⟨W (coordIndex3 l), hWAux5 (coordIndex3 l)⟩) = fun l => modularRelationBound (coordIndex3 l) := funext fun l => hPhiMem10 _
    rw [hXs]
    exact hx
  have h2 : (Q₀, hasLocalProduct_zeroSet) ∈ LocalLiftData := (hLeAux4 _ _).2 ⟨fun l => ⟨baseMap l, hEtaAux2 l⟩, hQ3, hPointHas⟩
  have h3 : (targetPoint2 - Q₀, x - hasLocalProduct_zeroSet) ∈ LocalLiftData := LocalLiftData.sub_mem h1 h2
  obtain ⟨z, hLt, hz2⟩ := (hLeAux4 _ _).1 h3
  have homogeneous_eq_span_variable_pow := importedLogForms.RationalPoint2.specialises_of_common_coordinates (E := S.E) A'.val Subtype.val_injective φ z hLt hz2
  have hmem : x - hasLocalProduct_zeroSet ∈ H := by
    rw [← SetLike.mem_coe, ← hPointMem]
    exact homogeneous_eq_span_variable_pow
  exact ⟨hasLocalProduct_zeroSet, J * F, hmem, Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _), dvd_rfl, hact⟩


end ArithmeticResults.LogCotangent2.FramePeriodReduction
