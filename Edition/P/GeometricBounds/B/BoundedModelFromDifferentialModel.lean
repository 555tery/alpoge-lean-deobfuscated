/- Reading edition
Collects monotonicity of size bounds, root extraction in Galois extensions and injectivity
of generic specialization on bounded polynomials, then combines them to derive a bounded
model from a differential model.
-/

import P.GeometricBounds.C.ConeHeightDescentRequirements
import P.GeometricBounds.S.SpecializedFrameHeightsAndDiscriminants
import P.Vojta.B.BoundedIntegerPolynomialClosure

noncomputable section

namespace ArithmeticCore.MilnorWood2.Cone
open MvPolynomial NumberField Module ArithmeticCore.V.Vojta

private theorem bounded_mono207 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem exceptional_mono {σ K : Type} [CommRing K] {t : σ → K} {g g' : ℕ} (h : g ≤ g')
    (ht : Exceptional2 g t) : Exceptional2 g' t := by
  obtain ⟨H, h0, hb, hWitness⟩ := ht
  exact ⟨H, h0, bounded_mono207 h hb, hWitness⟩

private theorem algOfSize_mono54 {σ K : Type} [CommRing K] {y : σ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x :=
  exceptional_mono h hx

private theorem aeval_comp_eq_map_aeval {σ A B : Type} [CommRing A] [CommRing B] (ρ : A →+* B) (y : σ → A)
    (P : MvPolynomial σ ℤ) : aeval (ρ ∘ y) P = ρ (aeval y P) :=
  (comp_aeval_apply y ρ.toIntAlgHom P).symm

private theorem algOfSize_map3 {σ A B : Type} [CommRing A] [CommRing B] (ρ : A →+* B) {y : σ → A} {x : A} {g : ℕ}
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g (ρ ∘ y) (ρ x) := by
  obtain ⟨H, h0, hb, hWitness⟩ := hx
  refine ⟨H, h0, hb, ?_⟩
  have : (fun o : Option σ => o.elim (ρ x) (ρ ∘ y)) = ρ ∘ fun o : Option σ => o.elim x y := by
    funext o; cases o <;> rfl
  rw [this, aeval_comp_eq_map_aeval, hWitness, map_zero]

private theorem bounded_X {σ : Type} (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) :=
  (polynomial_bound_properties2 σ σ 1 1 0 0).2.2.1 i

private theorem bounded_X_pow {σ : Type} (i : σ) (k : ℕ) : Bounded2 k (X i ^ k : MvPolynomial σ ℤ) := by
  simpa using (polynomial_bound_properties2 σ σ 1 1 (X i) 0).2.2.2.2.2.2.2.1 (bounded_X i) k

private theorem alg_of_size_of_pow {σ L : Type} [CommRing L] {y : σ → L} {x : L} {g k : ℕ} (hk : 0 < k)
    (hx : AlgOfSize2 g y (x ^ k)) : AlgOfSize2 (g + g * k) y x := by
  obtain ⟨H, h0, hb, hWitness⟩ := hx
  let f : Option σ → MvPolynomial (Option σ) ℤ := fun o => o.elim (X none ^ k) fun l => X (some l)
  have hind : AlgebraicIndependent ℤ f := by
    have hX := MvPolynomial.algebraicIndependent_X (Option σ) ℤ
    have hX' : (MvPolynomial.X : Option σ → MvPolynomial (Option σ) ℤ) =
        fun o => o.elim (X none) fun l => X (some l) := by
      funext o; cases o <;> rfl
    rw [hX', AlgebraicIndependent.option_iff] at hX
    exact AlgebraicIndependent.option_iff.2 ⟨hX.1, hX.2.pow hk⟩
  refine ⟨aeval f H, ?_, ?_, ?_⟩
  · intro h
    apply h0
    exact (algebraicIndependent_iff_injective_aeval.1 hind) (h.trans (map_zero _).symm)
  · refine (polynomial_bound_properties2 _ _ g k H H).2.2.2.2.2.2.2.2.2.2.2.1 hb f ?_
    intro o
    cases o
    · simpa [f] using bounded_X_pow (σ := Option σ) none k
    · exact bounded_mono207 hk (bounded_X _)
  · change aeval _ (bind₁ f H) = 0
    rw [aeval_bind₁]
    convert hWitness using 3
    funext o
    cases o <;> simp [f]

private theorem add_two_le_apply7 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) _).trans (hG.2 b)

private theorem iterate_le_iterate_of_le37 {G : ℕ → ℕ} (hG : Good G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  induction j, hij using Nat.le_induction with
  | base => exact hG.1.iterate i hb
  | succ j _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans ((add_two_le_apply7 hG _).trans' (by omega))

private theorem le_lift_of_le_iterate3 {G G' : ℕ → ℕ} (hL : Lift G G') {i b x : ℕ} (hx : x ≤ G^[i] b) (hi : i ≤ 99) :
    x ≤ G' b :=
  (hx.trans (iterate_le_iterate_of_le37 hL.1 hi le_rfl)).trans (hL.2 b)

private theorem bounded_X_sub_one {σ : Type} (i : σ) : Bounded2 2 (X i - 1 : MvPolynomial σ ℤ) := by
  have h := (polynomial_bound_properties2 σ σ 1 1 (X i) (C (-1))).2.2.2.2.2.1 (bounded_X i)
    ((polynomial_bound_properties2 σ σ 1 1 0 0).2.2.2.1 (-1) (by norm_num))
  simpa [sub_eq_add_neg] using h

private theorem algOfSize_zero16 {σ K : Type} [CommRing K] {y : σ → K} {g : ℕ} (hg : 1 ≤ g) : AlgOfSize2 g y 0 := by
  refine ⟨X none, fun h => ?_, bounded_mono207 hg (bounded_X none), by simp⟩
  simpa using congrArg (eval fun _ => (1 : ℤ)) h

private theorem algOfSize_one7 {σ K : Type} [CommRing K] {y : σ → K} {g : ℕ} (hg : 2 ≤ g) : AlgOfSize2 g y 1 := by
  refine ⟨X none - 1, fun h => ?_, bounded_mono207 hg (bounded_X_sub_one none), by simp⟩
  simpa using congrArg (eval fun _ => (0 : ℤ)) h

private theorem exists_galois_extension_with_root (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    [IsGalois F E] (c : F) {k : ℕ} (hk : 0 < k) :
    ∃ (E₁ : Type) (_ : Field E₁) (_ : NumberField E₁) (_ : Algebra F E₁) (_ : Algebra E E₁)
      (_ : IsScalarTower F E E₁) (_ : IsGalois F E₁) (ν : E₁), ν ^ k = algebraMap F E₁ c := by
  have : FiniteDimensional F E := Module.Finite.of_restrictScalars_finite ℚ F E
  obtain ⟨p, hps, hp⟩ := IsGalois.is_separable_splitting_field F E
  have := hp
  let q : Polynomial F := p * (Polynomial.X ^ k - Polynomial.C c)
  have hr : Polynomial.X ^ k - Polynomial.C c ≠ 0 := Polynomial.X_pow_sub_C_ne_zero hk c
  have hq : q ≠ 0 := mul_ne_zero hps.ne_zero hr
  let E₁ := q.SplittingField
  have hsq := Polynomial.SplittingField.splits q
  have hq' : Polynomial.map (algebraMap F E₁) q ≠ 0 := Polynomial.map_ne_zero hq
  have homogeneous_eq_span_variable_pow : (Polynomial.map (algebraMap F E₁) p).Splits :=
    hsq.of_dvd hq' (Polynomial.map_dvd _ (dvd_mul_right _ _))
  have hsr : (Polynomial.map (algebraMap F E₁) (Polynomial.X ^ k - Polynomial.C c)).Splits :=
    hsq.of_dvd hq' (Polynomial.map_dvd _ (dvd_mul_left _ _))
  have hdeg : (Polynomial.map (algebraMap F E₁) (Polynomial.X ^ k - Polynomial.C c)).degree ≠ 0 := by
    rw [Polynomial.degree_map, Polynomial.degree_X_pow_sub_C hk]
    exact_mod_cast hk.ne'
  obtain ⟨ν, hν⟩ := hsr.exists_eval_eq_zero hdeg
  let φ : E →ₐ[F] E₁ := Polynomial.IsSplittingField.lift E p homogeneous_eq_span_variable_pow
  let _ : Algebra E E₁ := φ.toRingHom.toAlgebra
  have : NumberField E₁ := NumberField.of_module_finite F E₁
  have : Algebra.IsSeparable F E₁ := Algebra.IsSeparable.of_integral F E₁
  refine ⟨E₁, inferInstance, inferInstance, inferInstance, inferInstance, IsScalarTower.of_algHom φ, {}, ν, ?_⟩
  simpa [sub_eq_zero] using hν

namespace DifferentialField
variable {G : ℕ → ℕ} {n : ℕ} (X : DifferentialField n)

private theorem alg_of_size_param_of_two_le {g : ℕ} (hg : 2 ≤ g) (l : Fin n) : AlgOfSize2 g X.τ (X.τ l) := by
  refine ⟨MvPolynomial.X none - MvPolynomial.X (some l), fun h => ?_, ?_, by simp⟩
  · have := congrArg (eval fun o : Option (Fin n) => o.elim (1 : ℤ) fun _ => 0) h
    simp at this
  · rw [sub_eq_add_neg]
    exact bounded_mono207 hg ((polynomial_bound_properties2 (Option (Fin n)) (Option (Fin n)) 1 1 (MvPolynomial.X none)
        (-MvPolynomial.X (some l))).2.2.2.2.2.1
      (bounded_X _) ((polynomial_bound_properties2 _ (Option (Fin n)) 1 1 (MvPolynomial.X (some l)) 0).2.2.2.2.1 (bounded_X _)))

private theorem aeval_eq_zero_of_val_aeval_eq_zero (hV : PlaceResidueProperties G) {E : Type} [Field E] (z : ScaledPoint X.K E) {S : ℕ}
    (hnS : n ≤ S) (hgen : X.ContainsElementsOfSize z (G S)) {ι : Type} [Fintype ι] (w : ι → X.K) (hw : ∀ i, AlgOfSize2 S X.τ (w i))
    (P : MvPolynomial ι ℤ) (hP : Bounded2 S P) (h0 : aeval (z.val ∘ w) P = 0) : aeval w P = 0 :=
  (((hV S n X E z hnS hgen).2.2 ι w hw).1 P).2 hP h0

private theorem can_transfer_of_le (hV : PlaceResidueProperties G) {E : Type} [Field E] (z : ScaledPoint X.K E) {σ S : ℕ} (hnS : n ≤ S)
    (hLeS : σ ≤ S) (h2 : 2 ≤ S) (hgen : X.ContainsElementsOfSize z (G S)) (hL : X.SurjectsOnSmallElements z.val S) :
        X.SurjectsOnSmallElements z.val σ := by
  intro L _ ρ y hy
  obtain ⟨a, ha, hRho7⟩ := hL L ρ y (algOfSize_mono54 hLeS hy)
  refine ⟨a, ?_, hRho7⟩
  obtain ⟨H, hHNonneg, hErrorBound, hHeightEq3⟩ := hy
  refine ⟨H, hHNonneg, hErrorBound, ?_⟩
  have hw : ∀ o : Option (Fin n), AlgOfSize2 S X.τ (o.elim a X.τ) := by
    intro o; cases o
    · exact ha
    · exact X.alg_of_size_param_of_two_le h2 _
  refine X.aeval_eq_zero_of_val_aeval_eq_zero hV z hnS hgen _ hw H (bounded_mono207 hLeS hErrorBound) ?_
  apply ρ.injective
  rw [← aeval_comp_eq_map_aeval, map_zero, ← hHeightEq3]
  congr 2
  funext o; cases o
  · exact hRho7
  · rfl

end DifferentialField

namespace System
variable (Q : System)

private theorem pow_comp_ringHom {A B : Type} [Field A] [Field B] (ρ : A →+* B) (y : Fin Q.N → A) (p : Fin Q.N) :
    Q.pow (ρ ∘ y) p = ρ (Q.pow y p) := by
  unfold System.pow; split_ifs <;> simp

private theorem is_point_of_comp {A B : Type} [Field A] [Field B] (ρ : A →+* B) (y : Fin Q.N → A)
    (h : Q.IsPoint2 (ρ ∘ y)) : Q.IsPoint2 y := by
  obtain ⟨h1, l, h2⟩ := h
  refine ⟨fun i => ρ.injective ?_, l, fun h0 => h2 ?_⟩
  · rw [← aeval_comp_eq_map_aeval, h1, map_zero]
  · rw [aeval_comp_eq_map_aeval, h0, map_zero]

private theorem size_mono33 {s s' : ℕ} (h : s ≤ s') (hs : Q.Size2 s) : Q.Size2 s' :=
  ⟨hs.1.trans h, fun i => ⟨bounded_mono207 h (hs.2 i).1, fun S => ⟨bounded_mono207 h ((hs.2 i).2 S).1,
    bounded_mono207 h ((hs.2 i).2 S).2⟩⟩⟩

end System

private theorem DifferentialField.forGenericSequence_antitone {n : ℕ} {X : DifferentialField n} {E : Type}
    [Field E] {z : ScaledPoint X.K E} {e e' : ℕ} (h : e' ≤ e)
    (hz : X.ContainsElementsOfSize z e) : X.ContainsElementsOfSize z e' :=
  fun f hf => hz f (algOfSize_mono54 h hf)

theorem bounded_model_of_differential_model2 : FrameReductionImplication := by
  intro hScale2 G G' hL _ hV hGBound2 exists_bounded_forms s e n Q F _ _ x p₀ T hQs hQEq hx hwt hx0 hns hse hErrorBound3 hsize
  have hG := hL.1
  set t : Fin n → F := fun l => Q.pow x (T l) / Q.pow x p₀
  obtain ⟨s₁, hs₁, hSizeBound37, hForms⟩ := exists_bounded_forms (G s)
  have hsG : s + 2 ≤ G s := add_two_le_apply7 hG s
  have hW : 0 < Q.W := hQEq.weights.1
  have hsAux3 : 2 * Q.N + Q.W ≤ s := by have := hQs.1; omega
  have h2 : G s ≤ G^[2] s := hG.1 (by omega)
  have hSizeLeIterateTwo : s₁ ≤ G^[2] s := hSizeBound37
  have hSizeSpec5 : s₁ ≤ G^[3] e := hSizeLeIterateTwo.trans (iterate_le_iterate_of_le37 hG (i := 2) (j := 3) (by norm_num) hse)
  have hGsOneLe : G s₁ ≤ G^[3] s := hG.1 hSizeBound37
  have hGSizeLeIterateThree : G s₁ ≤ G^[3] e := hGsOneLe.trans (iterate_le_iterate_of_le37 hG le_rfl hse)
  have hGSizeLe : G s₁ ≤ G' s := le_lift_of_le_iterate3 hL hGsOneLe (by norm_num)
  have hSizeLe13 : s₁ ≤ G' s := le_lift_of_le_iterate3 hL hSizeLeIterateTwo (by norm_num)
  have hNotExceptional5 : ¬ Exceptional2 (G (G^[3] e)) t := fun h =>
    hErrorBound3 (exceptional_mono (le_lift_of_le_iterate3 hL (i := 4) (Function.iterate_succ_apply' G 3 e).symm.le (by norm_num)) h)
  obtain ⟨X, E, _, _, _, z, hGalois, hrank, hOver5, hRepr2, hτ, hExpansionAux6, hExpansion22⟩ :=
    hGBound2 s₁ (G^[3] e) n F t (by omega) hSizeSpec5 hNotExceptional5
  have := hGalois
  have hw₀ : 0 < (Q.wt p₀).toNat := by omega
  obtain ⟨E₁, _, _, _, _, _, _, ν, hν⟩ := exists_galois_extension_with_root F E (x p₀) hw₀
  have hPointNeZero : algebraMap F E₁ (x p₀) ≠ 0 := (map_ne_zero _).2 hx0
  have hNuNeZero : ν ≠ 0 := by
    rintro rfl
    rw [zero_pow hw₀.ne'] at hν
    exact hPointNeZero hν.symm
  set x₁ : Fin Q.N → E₁ := Q.scale_transfer_props ν⁻¹ (algebraMap F E₁ ∘ x) with hx₁
  obtain ⟨hScaleProps, hPowerValOne, -⟩ := hScale2 Q F E₁ (algebraMap F E₁) x ν⁻¹ hQEq hx (inv_ne_zero hNuNeZero)
  have hNormalized5 : x₁ p₀ = 1 := by
    simp only [hx₁, System.scale_transfer_props, Function.comp]
    rw [← Int.toNat_of_nonneg hwt.le, zpow_natCast, inv_pow, hν, inv_mul_cancel₀ hPointNeZero]
  have hPowNonnegPrime : ν⁻¹ ^ Q.W * algebraMap F E₁ (Q.pow x p₀) = 1 := by
    have h1 : Q.pow x₁ p₀ = 1 := by
      unfold System.pow
      simp only [hwt, ↓reduceIte, hNormalized5, one_pow]
    rw [← hPowerValOne p₀]
    exact h1
  have hPowRatio : ∀ p, Q.pow x₁ p = algebraMap F E₁ (Q.pow x p / Q.pow x p₀) := by
    intro p
    have hNonzero : algebraMap F E₁ (Q.pow x p₀) ≠ 0 := fun h => by
      rw [h, mul_zero] at hPowNonnegPrime
      exact zero_ne_one hPowNonnegPrime
    rw [hPowerValOne p, map_div₀, eq_div_iff hNonzero]
    linear_combination (algebraMap F E₁ (Q.pow x p)) * hPowNonnegPrime
  have hCompEq12 : algebraMap E E₁ ∘ z.val ∘ X.τ = algebraMap F E₁ ∘ t := by
    rw [hτ]
    funext l
    simp [IsScalarTower.algebraMap_apply F E E₁]
  have hss : s + s * s ≤ G s := by
    have h1 := hG.2 s
    have h3 : (s + 2) ^ 2 ≤ (s + 2) ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  have hAlgSize9 : ∀ p, AlgOfSize2 (G s) (algebraMap E E₁ ∘ z.val ∘ X.τ) (x₁ p) := by
    intro p
    rw [hCompEq12]
    by_cases hp : 0 < Q.wt p
    · have hdvd : Q.wt p ≤ (Q.W : ℤ) := Int.le_of_dvd (by exact_mod_cast hW) (hQEq.weights.2.1 p hp.ne')
      have hk : 0 < Q.W / (Q.wt p).toNat := Nat.div_pos (by omega) (by omega)
      have hInW : Q.W / (Q.wt p).toNat ≤ Q.W := Nat.div_le_self _ _
      have hRoot5 : x₁ p ^ (Q.W / (Q.wt p).toNat) = algebraMap F E₁ (Q.pow x p / Q.pow x p₀) := by
        rw [← hPowRatio p]
        unfold System.pow
        simp only [hp, ↓reduceIte]
      have h := alg_of_size_of_pow hk (hRoot5 ▸ algOfSize_map3 (algebraMap F E₁) (hsize p))
      refine algOfSize_mono54 ?_ h
      have : s * (Q.W / (Q.wt p).toNat) ≤ s * s := Nat.mul_le_mul_left _ (by omega)
      omega
    · rcases (hQEq.point F x hx).2.1 p (not_lt.1 hp) with h0 | ⟨hw0, h1⟩
      · have : x₁ p = 0 := by simp [hx₁, System.scale_transfer_props, h0]
        rw [this]
        exact algOfSize_zero16 (by      omega)
      · have : x₁ p = 1 := by simp [hx₁, System.scale_transfer_props, h1, hw0]
        rw [this]
        exact algOfSize_one7 (by      omega)
  have hGeneric3 : X.ContainsElementsOfSize z (G s₁) := DifferentialField.forGenericSequence_antitone hGSizeLeIterateThree hRepr2
  have hGenericBound := X.can_transfer_of_le hV z (σ := G s) (S := s₁) (by omega) hs₁.le (by omega) hGeneric3 hExpansion22
  choose x' hxSize hLiftPointwise using fun p => hGenericBound E₁ (algebraMap E E₁) (x₁ p) (hAlgSize9 p)
  have hLiftComp5 : algebraMap E E₁ ∘ z.val ∘ x' = x₁ := funext hLiftPointwise
  have hSpecialization7 : Q.IsPoint2 (z.val ∘ x') := Q.is_point_of_comp (algebraMap E E₁) _ (by rw [hLiftComp5]; exact hScaleProps)
  have product_le_saturatedFamily : X.StructuralData (G s) x' := ⟨by omega, hxSize⟩
  obtain ⟨hPAux, hFormsAux, hFormsBound, hcard, hfo, hFormsSpec⟩ := hForms n Q X E z x' (Q.size_mono33 (by omega) hQs) hQEq
    (by omega) product_le_saturatedFamily (DifferentialField.forGenericSequence_antitone (iterate_le_iterate_of_le37 hG (i :=
        2) (j := 3) (by norm_num) hse) hRepr2) hExpansionAux6 hExpansion22 hSpecialization7
  have hwAux4 : ∀ p, AlgOfSize2 s₁ X.τ (x' p) := fun p => algOfSize_mono54 hs₁.le (hxSize p)
  have hLiftNormalized : x' p₀ = 1 := by
    have hWitness : z.val (x' p₀) = 1 := (algebraMap E E₁).injective (by rw [map_one]; exact (hLiftPointwise p₀).trans hNormalized5)
    have h := X.aeval_eq_zero_of_val_aeval_eq_zero hV z (S := s₁) (by omega) hGeneric3 x' hwAux4 (MvPolynomial.X p₀ - 1)
      (bounded_mono207 (by omega) (bounded_X_sub_one p₀)) (by simp [hWitness])
    simpa [sub_eq_zero] using h
  have hPowLeT2 : ∀ l, Q.pow x' (T l) = X.τ l := by
    intro l
    let w : Fin Q.N ⊕ Fin n → X.K := Sum.elim x' X.τ
    let A : MvPolynomial (Fin Q.N ⊕ Fin n) ℤ :=
      if 0 < Q.wt (T l) then MvPolynomial.X (Sum.inl (T l)) ^ (Q.W / (Q.wt (T l)).toNat) else 0
    have hGeneratedAux : ∀ (K : Type) [Field K] (v : Fin Q.N ⊕ Fin n → K),
        aeval v (A - MvPolynomial.X (Sum.inr l)) = Q.pow (v ∘ Sum.inl) (T l) - v (Sum.inr l) := by
      intro K _ v
      simp only [A, System.pow]
      split_ifs <;> simp
    have hGenerated10 : ∀ i, AlgOfSize2 s₁ X.τ (w i) := by
      rintro (p | l)
      exacts [hwAux4 p, X.alg_of_size_param_of_two_le (by omega) l]
    have hA : Bounded2 s A := by
      simp only [A]
      split_ifs
      · exact bounded_mono207 (le_trans (Nat.div_le_self _ _) (by omega)) (bounded_X_pow _ _)
      · exact (polynomial_bound_properties2 (Fin Q.N ⊕ Fin n) (Fin Q.N ⊕ Fin n) s s 0 0).2.1
    have hPb : Bounded2 s₁ (A - MvPolynomial.X (Sum.inr l)) := by
      rw [sub_eq_add_neg]
      refine bounded_mono207 (g := s + 1) (by omega) ((polynomial_bound_properties2 _ (Fin Q.N ⊕ Fin n) s s A
          (-MvPolynomial.X (Sum.inr l))).2.2.2.2.2.1 hA ?_)
      exact (polynomial_bound_properties2 _ (Fin Q.N ⊕ Fin n) s s (MvPolynomial.X (Sum.inr l)) 0).2.2.2.2.1
        (bounded_mono207 (by omega) (bounded_X _))
    have h := X.aeval_eq_zero_of_val_aeval_eq_zero hV z (by omega) hGeneric3 w hGenerated10 _ hPb ?_
    · rw [hGeneratedAux] at h
      simpa [w, sub_eq_zero] using h
    · rw [hGeneratedAux]
      apply (algebraMap E E₁).injective
      rw [map_sub, map_zero, ← Q.pow_comp_ringHom, sub_eq_zero]
      have h1 : algebraMap E E₁ ∘ (z.val ∘ w) ∘ Sum.inl = x₁ := by rw [← hLiftComp5]; rfl
      have h2 := congrFun hCompEq12 l
      simp only [Function.comp_apply] at h2
      rw [h1, hPowRatio]
      exact h2.symm
  refine ⟨X, E, inferInstance, inferInstance, inferInstance, z, x', hGalois, hrank.trans hGSizeLe, ?_,
    DifferentialField.forGenericSequence_antitone (show e ≤ G^[3] e from iterate_le_iterate_of_le37 hG (i :=
        0) (by norm_num) le_rfl) hRepr2, ?_, ?_, hfo⟩
  · obtain ⟨h1, h2, r, w, ⟨hr, hw⟩, h3, h4⟩ := hOver5
    exact ⟨h1.trans hGSizeLe, h2, r, w, ⟨hr.trans hGSizeLe, fun i => algOfSize_mono54 hGSizeLe (hw i)⟩, h3, h4⟩
  · obtain ⟨-, -, r, w, ⟨hr, hw⟩, h3, -⟩ := hOver5
    refine ⟨Q.size_mono33 (le_lift_of_le_iterate3 hL (i := 0) le_rfl (by norm_num)) hQs,
      ⟨X.basis.1, by omega, r, hr.trans hGSizeLe, w, fun i => algOfSize_mono54 hGSizeLe (hw i), h3⟩,
      ⟨hPAux, hFormsAux, hcard.trans (by exact_mod_cast (le_lift_of_le_iterate3 hL (i := 2) le_rfl (by norm_num))),
          ⟨p₀, hwt, hLiftNormalized⟩,
        fun l => ⟨T l, hPowLeT2 l⟩⟩, fun w hw => ?_⟩
    obtain ⟨⟨hr', hw'⟩, hd⟩ := hFormsSpec w hw
    refine ⟨⟨hr'.trans hSizeLe13, fun i => algOfSize_mono54 hSizeLe13 (hw' i)⟩, fun p hp => ?_⟩
    obtain ⟨a, ha, ha'⟩ := hd p hp
    exact ⟨a, algOfSize_mono54 hSizeLe13 ha, ha'⟩
  · refine ⟨hSpecialization7, hFormsBound, E₁, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, ν, hNuNeZero, ?_⟩
    rw [hLiftComp5]
    funext p
    simp only [hx₁, System.scale_transfer_props, Function.comp_apply]
    rw [← mul_assoc, ← mul_zpow, mul_inv_cancel₀ hNuNeZero, one_zpow, one_mul]

end ArithmeticCore.MilnorWood2.Cone
