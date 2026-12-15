/- Reading edition
Basic facts for growth functions, monotonicity of exceptional and size predicates, ring
hom compatibility of evaluation, and chain rule identities for specializing one polynomial
variable, used to assemble the compatibility statement.
-/

module
public import P.Vojta.P.PlaceSumCompatibilityAndHeightReductions
public import P.Vojta.P.PolynomialNormAndCoefficientBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Main7.Compatibility.SimpleRootTowerLift
open MvPolynomial ArithmeticCore.V.Vojta

theorem le_growth11 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) (b + 2))).trans (hG.2 b)

theorem two_mul_le_growth {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : 2 * b ≤ G b := by
  have h1 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : 2 * b ≤ (b + 2) ^ 2 := by nlinarith
  exact (h2.trans h1).trans (hG.2 b)

theorem growth_iterate_mono_both {G : ℕ → ℕ} (hG : Good G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact (hG.1.iterate i) (hb.trans (Function.id_le_iterate_of_id_le (fun x => le_growth11 hG x) k b'))

theorem exceptional_mono {σ R : Type} [CommRing R] {e e' : ℕ} {t : σ → R} (h : e ≤ e')
    (ht : Exceptional2 e t) : Exceptional2 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, PolynomialBoundProperties.polynomial_bound_mono h hb, hz⟩

theorem alg_of_size_mono2 {τ R : Type} [CommRing R] {y : τ → R} {x : R} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x :=
  exceptional_mono h hx

theorem bounded_one {σ : Type} (g : ℕ) : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  simpa using PolynomialBoundProperties.bounded_c_of_nat_abs_le (σ := σ) (g := g) (m := 1) (by simpa using Nat.one_le_two_pow)

theorem aeval_comp_ring_hom6 {σ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (t : σ → A)
    (Q : MvPolynomial σ ℤ) : aeval (fun i => φ (t i)) Q = φ (aeval t Q) :=
  (comp_aeval_apply t φ.toIntAlgHom Q).symm

theorem alg_of_size_map3 {τ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) {g : ℕ} {y : τ → A} {x : A}
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g (φ ∘ y) (φ x) := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  refine ⟨H, hH, hb, ?_⟩
  calc aeval (fun o : Option τ => o.elim (φ x) (φ ∘ y)) H
      = aeval (fun o : Option τ => φ (o.elim x y)) H := by
        refine congrArg (fun t => aeval t H) (funext fun o => ?_); cases o <;> rfl
    _ = 0 := by rw [aeval_comp_ring_hom6, hz, map_zero]

theorem aeval_mem_and_val_aeval18 {K F σ : Type} [Field K] [Field F] (z : RationalPoint2 K F) (t : σ → K) (ht : ∀ i, t i ∈ z.A)
    (Q : MvPolynomial σ ℤ) : aeval t Q ∈ z.A ∧ z.val (aeval t Q) = aeval (fun i => z.val (t i)) Q := by
  let t' : σ → z.A := fun i => ⟨t i, ht i⟩
  have h1 : z.A.subtype (aeval t' Q) = aeval t Q := (aeval_comp_ring_hom6 z.A.subtype t' Q).symm
  have hVal2 : ∀ a : z.A, z.val a = z.φ a := fun a => by
    simp [RationalPoint2.val, a.2]
  refine ⟨h1 ▸ (aeval t' Q).2, ?_⟩
  rw [← h1, show z.A.subtype (aeval t' Q) = ((aeval t' Q : z.A) : K) from rfl, hVal2, ← aeval_comp_ring_hom6]
  exact congrArg (fun t => aeval t Q) (funext fun i => (hVal2 (t' i)).symm)

theorem val_zero2 {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) : z.val 0 = 0 := by
  simpa using (aeval_mem_and_val_aeval18 z (fun i : Empty => i.elim) (fun i => i.elim) 0).2

theorem option_elim_comp_sum_elim {σ S : Type} (s : σ → S) (y : S) :
    (fun o : Option σ => o.elim y s) ∘ (Sum.elim some fun _ : Unit => none) = Sum.elim s fun _ => y := by
  funext j
  rcases j with k | ⟨⟩ <;> rfl

theorem eval_map_option_equiv_left2 {σ S : Type} [CommRing S] (s : σ → S) (x : S)
    (R : MvPolynomial (Option σ) ℤ) :
    ((optionEquivLeft ℤ σ R).map (aeval s).toRingHom).eval x = aeval (fun o => o.elim x s) R := by
  rw [Polynomial.eval_map]
  induction R using MvPolynomial.induction_on with
  | C a => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp_all [Polynomial.eval₂_add]
  | mul_X p n hp => cases n <;> simp_all [optionEquivLeft_X_none, optionEquivLeft_X_some, Polynomial.eval₂_mul]

theorem option_equiv_left_pderiv_none4 {σ : Type} (R : MvPolynomial (Option σ) ℤ) :
    optionEquivLeft ℤ σ (pderiv none R) = Polynomial.derivative (optionEquivLeft ℤ σ R) := by
  classical
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp =>
    cases n <;> simp [hp, Derivation.leibniz, pderiv_X, optionEquivLeft_X_none, optionEquivLeft_X_some,
      Polynomial.derivative_mul] <;> ring

theorem pderiv_aeval_specialize_single {σ μ F : Type} [Field F] (a : σ → F) (i l : μ) (Q : MvPolynomial (σ ⊕ Unit) ℤ) :
    pderiv l (aeval (Sum.elim (fun k => C (a k)) fun _ => X i) Q : MvPolynomial μ F) =
      aeval (Sum.elim (fun k => C (a k)) fun _ => X i) (pderiv (.inr ()) Q) * pderiv l (X i : MvPolynomial μ F) := by
  classical
  induction Q using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq, add_mul]
  | mul_X p n hp =>
    rcases n with k | ⟨⟩
    · simp [hp, Derivation.leibniz, pderiv_X]
      ring
    · simp [hp, Derivation.leibniz, pderiv_X, Pi.single_apply]
      split_ifs <;> ring

theorem aeval_aeval_specialize_single {σ μ F : Type} [Field F] (a : σ → F) (i : μ) (x : μ → F)
    (Q : MvPolynomial (σ ⊕ Unit) ℤ) :
    aeval x (aeval (Sum.elim (fun k => C (a k)) fun _ => X i) Q : MvPolynomial μ F) =
      aeval (Sum.elim a fun _ => x i) Q := by
  refine ((aeval_comp_ring_hom6 (aeval x : MvPolynomial μ F →ₐ[F] F).toRingHom
    (Sum.elim (fun k => C (a k)) fun _ => X i) Q).symm.trans ?_)
  refine congrArg (fun t => aeval t Q) (funext fun j => ?_)
  rcases j with k | ⟨⟩ <;> simp

end ArithmeticCore.V.Main7.Compatibility.SimpleRootTowerLift

namespace ArithmeticCore.V.Main7.Compatibility
open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.Field ArithmeticCore.V.AbcCriteria.Compatibility ArithmeticCore.V.Main7.HeightTransfer2
  ArithmeticCore.V.Main7.SubstMap ArithmeticCore.V.Main7.Compatibility.SimpleRootTowerLift
open Fintype (card)

theorem compatibility_statement_holds : SimpleRootTowerLiftReduction := by
  intro dual ext lift G G' hGG' additionLawsExistIff root X g μ F _ _ _ x f hX hf hRoot5 hμ
  classical
  have hG := hGG'.1
  obtain ⟨-, hResult2, -, -, hQuot, -, -, -, hGSize, -⟩ := additionLawsExistIff
  obtain ⟨hind, -, htop, hcard, hcs, hws, hTs⟩ := hX
  obtain ⟨hMemA, hwAux5, hT4⟩ := X.mem
  let z₀ : RationalPoint2 X.K F := ⟨X.z.A, (Rat.castHom F).comp X.z.φ⟩
  have hz₀ : ∀ y, z₀.val y = (X.z.val y : F) := by
    intro y
    by_cases hy : y ∈ X.z.A
    · simp [RationalPoint2.val, hy, z₀]
    · simp [RationalPoint2.val, hy, z₀]
  have hRangeAux : Subfield.closure (z₀.A : Set X.K) = ⊤ := by
    refine eq_top_iff.2 fun a _ => ?_
    have ha : a ∈ gen (Sum.elim X.c X.w) := by rw [htop]; exact IntermediateField.mem_top
    have hle : (gen (Sum.elim X.c X.w)).toSubfield ≤ Subfield.closure (X.z.A : Set X.K) := by
      rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
      rintro _ (⟨q, rfl⟩ | ⟨k | k, rfl⟩)
      · rw [eq_ratCast]
        exact SubfieldClass.ratCast_mem _ q
      · exact Subfield.subset_closure (hMemA k)
      · exact Subfield.subset_closure (hwAux5 k)
    exact hle ha
  let ρ : μ → MvPolynomial (X.ι ⊕ μ) ℤ := fun l => rename (Sum.map id fun _ => l) (f l)
  have hSubstEq : ∀ l, subst (z₀.val ∘ X.w) (ρ l) =
      aeval (Sum.elim (fun k => C (z₀.val (X.w k))) fun _ => MvPolynomial.X l) (f l) := by
    intro l
    simp only [subst, ρ, aeval_rename]
    refine congrArg (fun t => aeval t (f l)) (funext fun j => ?_)
    rcases j with k | ⟨⟩ <;> rfl
  have het : IsRegularSystemAt (∅ : Finset μ) (fun i => subst (z₀.val ∘ X.w) (ρ i)) x := by
    refine ⟨fun i _ => ?_, fun v _ hWitness => ?_⟩
    · beta_reduce
      rw [hSubstEq, aeval_aeval_specialize_single]
      simpa only [hz₀] using (hRoot5 i).1
    · funext i
      have h := hWitness i (Finset.notMem_empty i)
      simp only [hSubstEq, pderiv_aeval_specialize_single, map_mul, pderiv_X] at h
      rw [Finset.sum_eq_single i (fun l _ hl => by simp [hl.symm])
        (fun hi => absurd (Finset.mem_univ i) hi)] at h
      simp only [Pi.single_eq_same, map_one, mul_one, aeval_aeval_specialize_single, hz₀] at h
      exact (mul_eq_zero.1 h).resolve_right (hRoot5 i).2
  obtain ⟨K₁, _, _, x', z, hloc, hzSpec11, hx', hrel, -, hadj⟩ :=
    lift X.K F X.ι μ z₀ X.w ∅ ρ x hwAux5 hRangeAux het
  have : CharZero K₁ := charZero_of_injective_algebraMap (algebraMap X.K K₁).injective
  have hValMap : ∀ y ∈ X.z.A, algebraMap X.K K₁ y ∈ z.A ∧ z.val (algebraMap X.K K₁ y) = (X.z.val y : F) :=
    fun y hy => ⟨(hzSpec11 y hy).1, (hzSpec11 y hy).2.trans (hz₀ y)⟩
  have hSumZero3 : ∀ l, aeval (Sum.elim (fun k => algebraMap X.K K₁ (X.w k)) fun _ => x' l) (f l) = 0 := by
    intro l
    have h := hrel l (Finset.notMem_empty l)
    simp only [ρ, aeval_rename] at h
    exact (congrArg (fun t => aeval t (f l)) (funext fun j => by rcases j with k | ⟨⟩ <;> rfl)).trans h
  let W : μ → Polynomial (MvPolynomial X.ι ℤ) := fun l =>
    optionEquivLeft ℤ X.ι (rename (Sum.elim some fun _ => none) (f l))
  have hW : ∀ l, UnivariateCoefficientBound g (W l) := fun l =>
    PolynomialBoundProperties.univariate_bound_option_equiv_left (PolynomialBoundProperties.bounded_rename25 (hf l) _)
  have he : Function.Injective (Sum.elim some fun _ => none : X.ι ⊕ Unit → Option X.ι) := by
    rintro (a | ⟨⟩) (b | ⟨⟩) h <;> simp_all
  have hpd : ∀ Q : MvPolynomial (X.ι ⊕ Unit) ℤ, pderiv none (rename (Sum.elim some fun _ => none) Q) =
      rename (Sum.elim some fun _ => none) (pderiv (.inr ()) Q) := fun Q => pderiv_rename he (Sum.inr ()) Q
  let P : μ → Polynomial K₁ := fun l => (W l).map (aeval fun k => algebraMap X.K K₁ (X.w k)).toRingHom
  have hPEval3 : ∀ l y, (P l).eval y = aeval (Sum.elim (fun k => algebraMap X.K K₁ (X.w k)) fun _ => y) (f l) := by
    intro l y
    rw [eval_map_option_equiv_left2, aeval_rename, option_elim_comp_sum_elim]
  have hDerivAux7 : ∀ l y, (P l).derivative.eval y =
      aeval (Sum.elim (fun k => algebraMap X.K K₁ (X.w k)) fun _ => y) (pderiv (.inr ()) (f l)) := by
    intro l y
    rw [Polynomial.derivative_map, ← option_equiv_left_pderiv_none4, hpd, eval_map_option_equiv_left2, aeval_rename,
      option_elim_comp_sum_elim]
  have hOmegaEval : ∀ l (j : X.ι ⊕ Unit), Sum.elim (fun k => algebraMap X.K K₁ (X.w k)) (fun _ => x' l) j ∈ z.A := by
    intro l j
    rcases j with k | ⟨⟩
    exacts [(hValMap _ (hwAux5 k)).1, (hx' l).1]
  have hValElim : ∀ l, (fun j : X.ι ⊕ Unit => z.val (Sum.elim (fun k => algebraMap X.K K₁ (X.w k)) (fun _ => x' l) j)) =
      Sum.elim (fun k => (X.z.val (X.w k) : F)) fun _ => x l := by
    intro l
    funext j
    rcases j with k | ⟨⟩
    exacts [(hValMap _ (hwAux5 k)).2, (hx' l).2]
  have hP : ∀ l, P l ≠ 0 := by
    intro l h0
    have h1 := hDerivAux7 l (x' l)
    rw [h0, Polynomial.derivative_zero, Polynomial.eval_zero] at h1
    have h2 := (aeval_mem_and_val_aeval18 z _ (hOmegaEval l) (pderiv (.inr ()) (f l))).2
    rw [← h1, val_zero2, hValElim] at h2
    exact (hRoot5 l).2 h2.symm
  let P₀ : μ → Polynomial X.K := fun l => (W l).map (aeval X.w).toRingHom
  have hPMap2 : ∀ l, (P₀ l).map (algebraMap X.K K₁) = P l := by
    intro l
    simp only [P₀, P, Polynomial.map_map]
    exact congrArg (fun φ => (W l).map φ) (RingHom.ext fun q => (aeval_comp_ring_hom6 _ X.w q).symm)
  have hAlgebraic17 : ∀ l, IsAlgebraic X.K (x' l) := by
    intro l
    refine ⟨P₀ l, fun h => hP l ?_, ?_⟩
    · rw [← hPMap2, h, Polynomial.map_zero]
    · rw [Polynomial.aeval_def, ← Polynomial.eval_map, hPMap2, hPEval3]
      exact hSumZero3 l
  let E₁ : IndependentParameterField := @IndependentParameterField.mk K₁ _ _ (Fin X.m ⊕ Fin X.s) _ (algebraMap X.K K₁ ∘ X.y)
    (hind.map' (f := (algebraMap X.K K₁).toRatAlgHom) (algebraMap X.K K₁).injective)
  have hwSize : ∀ k, AlgOfSize2 g E₁.y (algebraMap X.K K₁ (X.w k)) := fun k => alg_of_size_map3 _ (hws k)
  have hIndexCard3 : card (Fin X.m ⊕ Fin X.s) ≤ g := by omega
  have hxSize : ∀ l, AlgOfSize2 (G (G g)) E₁.y (x' l) := by
    intro l
    refine root E₁ (G g) (P l) (x' l) (hIndexCard3.trans (le_growth11 hG g)) (hP l)
      (Polynomial.natDegree_map_le.trans ((hW l).1.trans (le_growth11 hG g))) (fun k => ?_) ?_
    · rw [Polynomial.coeff_map]
      exact (hResult2 E₁ g X.ι).1 (fun k => algebraMap X.K K₁ (X.w k)) _ hwSize
        ⟨(W l).coeff k, 1, (hW l).2 k, bounded_one g, by simp, by simp⟩
    · rw [hPEval3]
      exact hSumZero3 l
  have hAlgebraAux2 : Algebra.IsAlgebraic X.K K₁ := by
    have h1 := IntermediateField.isAlgebraic_adjoin (K := X.K) (S := Set.range x') (by
      rintro _ ⟨l, rfl⟩
      exact (hAlgebraic17 l).isIntegral)
    refine ⟨fun a => ?_⟩
    have ha : a ∈ IntermediateField.adjoin X.K (Set.range x') := by rw [hadj]; exact IntermediateField.mem_top
    exact IntermediateField.isAlgebraic_iff.1 (h1.isAlgebraic ⟨a, ha⟩)
  let T₁ : Fin X.s → K₁ := algebraMap X.K K₁ ∘ X.T
  have hb₀ : IsTranscendenceBasis X.κ T₁ := X.basis.algebraMap_comp
  let κ₁ : IntermediateField ℚ K₁ := X.κ.map (algebraMap X.K K₁).toRatAlgHom
  have hκ₁ : ∀ y ∈ X.κ, algebraMap X.K K₁ y ∈ κ₁ := fun y hy => ⟨y, hy, rfl⟩
  let φ : X.κ →+* κ₁ :=
    ((algebraMap X.K K₁).comp (algebraMap X.κ X.K)).codRestrict κ₁ fun y => hκ₁ y y.2
  let : Algebra X.κ κ₁ := φ.toAlgebra
  have : IsScalarTower X.κ κ₁ K₁ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FaithfulSMul X.κ κ₁ := (faithfulSMul_iff_algebraMap_injective _ _).2 φ.injective
  have : Algebra.IsIntegral X.κ κ₁ := by
    refine ⟨fun w => ?_⟩
    obtain ⟨y, hy, hyw⟩ := w.2
    have : φ ⟨y, hy⟩ = w := Subtype.ext hyw
    rw [← this]
    exact isIntegral_algebraMap
  have hb₁ : IsTranscendenceBasis κ₁ T₁ := (Algebra.IsIntegral.isTranscendenceBasis_iff X.κ κ₁).1 hb₀
  obtain ⟨D, hDSpec, hDStep⟩ := dual K₁ κ₁ X.s T₁ hb₁
  have hLimit4 : ∀ a y, D a (algebraMap X.K K₁ y) = algebraMap X.K K₁ (X.D a y) := by
    intro a
    have h0 := ext X.K X.κ K₁ (Fin X.s) X.T X.basis
      ((D a).compAlgebraMap X.K - (Algebra.linearMap X.K K₁).compDer (X.D a)) (fun y hy => by
        simp [X.vertical a y hy, hDSpec a _ (hκ₁ y hy)]) fun b => by
        have := hDStep a b
        simp only [T₁, Function.comp_apply] at this
        simp [this, X.dual, apply_ite (algebraMap X.K K₁)]
    intro y
    have := congrArg (fun d : Derivation ℚ X.K K₁ => d y) h0
    simpa [sub_eq_zero] using this
  let 𝒯 : TowerConstants2 X.K K₁ X.s :=
    { κ := X.κ, T := X.T, basis := X.basis, logDeriv6 := hAlgebraAux2, D := D,
      vertical := fun a y hy => hDSpec a _ (hκ₁ y hy), dual := hDStep }
  have hgen : ∀ e ≥ g, Exceptional2 (G' e) (X.z.val ∘ X.y) ∨ ContainsAlgebraicElementsOfSize e (algebraMap X.K K₁ ∘ X.y) z := by
    intro e he
    refine or_iff_not_imp_left.2 fun hNonzero f₁ hf₁ => ?_
    let ω : (X.γ ⊕ X.ι) ⊕ (Fin X.s ⊕ μ) → K₁ :=
      Sum.elim (Sum.elim (fun k => algebraMap X.K K₁ (X.c k)) fun k => algebraMap X.K K₁ (X.w k))
        (Sum.elim (fun i => algebraMap X.K K₁ (X.T i)) x')
    let AdmissibleSubspaceSequence : Fin X.m ⊕ Fin X.s → (X.γ ⊕ X.ι) ⊕ (Fin X.s ⊕ μ) :=
      Sum.elim (fun k => .inl (.inl (X.j k))) fun i => .inr (.inl i)
    have hOmegaAux6 : ω ∘ AdmissibleSubspaceSequence = E₁.y := by
      funext i
      rcases i with k | i <;> rfl
    have hOmegaMem6 : ∀ i, ω i ∈ z.A := by
      rintro ((k | k) | (i | l))
      exacts [(hValMap _ (hMemA k)).1, (hValMap _ (hwAux5 k)).1, (hValMap _ (hT4 i)).1, (hx' l).1]
    have hK : ∀ y : X.K, algebraMap X.K K₁ y ∈ gen ω := by
      intro y
      have hy : y ∈ gen (Sum.elim X.c X.w) := by rw [htop]; exact IntermediateField.mem_top
      have hle : (gen (Sum.elim X.c X.w)).toSubfield ≤ (gen ω).toSubfield.comap (algebraMap X.K K₁) := by
        rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
        rintro _ (⟨q, rfl⟩ | ⟨k | k, rfl⟩)
        · change algebraMap X.K K₁ (algebraMap ℚ X.K q) ∈ gen ω
          rw [← RingHom.comp_apply, eq_ratCast]
          exact SubfieldClass.ratCast_mem _ q
        · exact IntermediateField.subset_adjoin ℚ _ ⟨.inl (.inl k), rfl⟩
        · exact IntermediateField.subset_adjoin ℚ _ ⟨.inl (.inr k), rfl⟩
      exact hle hy
    have hOmegaGen : gen ω = ⊤ := by
      refine eq_top_iff.2 fun a _ => ?_
      have hle : (IntermediateField.adjoin X.K (Set.range x')).toSubfield ≤ (gen ω).toSubfield := by
        rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
        rintro _ (⟨y, rfl⟩ | ⟨l, rfl⟩)
        · exact hK y
        · exact IntermediateField.subset_adjoin ℚ _ ⟨.inr (.inr l), rfl⟩
      have ha : a ∈ IntermediateField.adjoin X.K (Set.range x') := by rw [hadj]; exact IntermediateField.mem_top
      exact hle ha
    have hL : g ≤ G (G e) := he.trans ((le_growth11 hG e).trans (le_growth11 hG _))
    have hFrameCond : E₁.StructuralData (G (G e)) ω := by
      refine ⟨hIndexCard3.trans hL, ?_, ?_⟩
      · simp only [Fintype.card_sum]
        have h1 := two_mul_le_growth hG e
        have h2 := le_growth11 hG (G e)
        simp only [Fintype.card_sum] at hcard
        omega
      · rintro ((k | k) | (i | l))
        · exact alg_of_size_mono2 hL (alg_of_size_map3 _ (hcs k))
        · exact alg_of_size_mono2 hL (hwSize k)
        · exact alg_of_size_mono2 hL (alg_of_size_map3 _ (hTs i))
        · exact alg_of_size_mono2 (hG.1 (hG.1 he)) (hxSize l)
    obtain ⟨a, b, -, hb, hNonneg6, hab⟩ := hQuot E₁ (G (G e)) _ ω f₁ hFrameCond
      (alg_of_size_mono2 ((le_growth11 hG e).trans (le_growth11 hG _)) hf₁) (by rw [hOmegaGen]; exact IntermediateField.mem_top)
    obtain ⟨H, hH, hErrorBound, hspec⟩ := hGSize E₁ (G (G (G e))) _ ω AdmissibleSubspaceSequence b hOmegaAux6
      (fun i => alg_of_size_mono2 (le_growth11 hG _) (hFrameCond.2.2 i)) hb hNonneg6
    have homogeneous_eq_span_variable_pow : Specialises2 ω fun i => z.val (ω i) := fun Q hQ => by
      rw [← (aeval_mem_and_val_aeval18 z ω hOmegaMem6 Q).2, hQ, val_zero2]
    by_cases hbz : z.val (aeval ω b) = 0
    · exfalso
      apply hNonzero
      have h1 := hspec F (fun i => z.val (ω i)) homogeneous_eq_span_variable_pow (by rw [← (aeval_mem_and_val_aeval18 z ω hOmegaMem6 b).2]; exact hbz)
      have h2 : (fun i => z.val (ω i)) ∘ AdmissibleSubspaceSequence = fun i => Rat.castHom F (X.z.val (X.y i)) := by
        funext i
        rcases i with k | i
        · exact (hValMap _ (hMemA _)).2
        · exact (hValMap _ (hT4 i)).2
      rw [h2, aeval_comp_ring_hom6] at h1
      refine exceptional_mono ?_ ⟨H, hH, hErrorBound, (map_eq_zero_iff _ (Rat.castHom F).injective).1 h1⟩
      exact (growth_iterate_mono_both hG (i := 4) (j := 99) (by norm_num) le_rfl).trans (hGG'.2 e)
    · have hinv := hloc _ (aeval_mem_and_val_aeval18 z ω hOmegaMem6 b).1 hbz
      have hf : f₁ = (aeval ω b)⁻¹ * aeval ω a := by
        rw [← hab, ← mul_assoc, inv_mul_cancel₀ hNonneg6, one_mul]
      rw [hf]
      exact mul_mem hinv (aeval_mem_and_val_aeval18 z ω hOmegaMem6 a).1
  refine ⟨K₁, inferInstance, inferInstance, inferInstance, 𝒯, x', z, ⟨rfl, rfl⟩, hLimit4, fun l => ⟨?_, (hx' l).2⟩,
    hValMap, hgen⟩
  exact alg_of_size_mono2 ((growth_iterate_mono_both hG (i := 2) (j := 99) (by norm_num) le_rfl).trans (hGG'.2 g))
    (hxSize l)

end ArithmeticCore.V.Main7.Compatibility
