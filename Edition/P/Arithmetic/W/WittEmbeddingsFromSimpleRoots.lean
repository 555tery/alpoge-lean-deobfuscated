/- Reading edition
Finds distinct simple roots modulo primes avoiding the denominator and uses their Witt
lifts to construct ring homomorphisms from the ring of integers.
-/

module
public import P.Arithmetic.W.WittSubstitutionAndScalarRestriction

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore
open AuxiliaryTheory NumberField Polynomial

namespace WittEmbeddings

theorem aeval_ringHom_apply2 {A B : Type*} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B] (φ : A →+* B)
    (a : A) (f : ℤ[X]) : aeval (φ a) f = φ (aeval a f) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n c => simp [eq_intCast]

theorem witt_int_cast_coeff_zero (p : ℕ) [Fact p.Prime] (n : ℤ) :
    (n : WittVector p (PrimeCoordinates.PrimeFieldClosure p)).coeff 0 = (n : PrimeCoordinates.PrimeFieldClosure p) :=
  map_intCast (WittVector.constantCoeff (p := p) (R := PrimeCoordinates.PrimeFieldClosure p)) n

theorem isUnit_intCast_wittVector (p : ℕ) [Fact p.Prime] (n : ℤ) (h : ¬ (p : ℤ) ∣ n) :
    IsUnit (n : WittVector p (PrimeCoordinates.PrimeFieldClosure p)) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  rw [witt_int_cast_coeff_zero]
  exact fun h0 => h ((CharP.intCast_eq_zero_iff (PrimeCoordinates.PrimeFieldClosure p) p n).1 h0)

theorem witt_residue_closure_char_zero (p : ℕ) [Fact p.Prime] : CharZero (WittVector p (PrimeCoordinates.PrimeFieldClosure p)) := by
  refine charZero_of_inj_zero fun n hn => ?_
  by_contra h0
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd h0 p (Nat.Prime.ne_one Fact.out)
  have hp0 : (p : WittVector p (PrimeCoordinates.PrimeFieldClosure p)) ≠ 0 := fun h => by
    have h1 := WittVector.coeff_p_one p (PrimeCoordinates.PrimeFieldClosure p)
    rw [h] at h1
    simp at h1
  have hUnitM : IsUnit (m : WittVector p (PrimeCoordinates.PrimeFieldClosure p)) := by
    have := isUnit_intCast_wittVector p (m : ℤ) (by exact_mod_cast hm)
    exact_mod_cast this
  push_cast at hn
  rw [hUnitM.mul_left_eq_zero] at hn
  exact hp0 (pow_eq_zero_iff'.1 hn).1

end WittEmbeddings

namespace WittEmbeddings

theorem exists_distinct_simple_residue_roots {F : Type} [Field F] [NumberField F] {d : ℕ} {θ : 𝓞 F} {f : ℤ[X]} {Δ : ℤ}
    {co : 𝓞 F →+ (Fin d → ℤ)} (hT : IntegralGeneratorData F d θ f Δ co) (p : ℕ) [Fact p.Prime] (hΔ : ¬ (p : ℤ) ∣ Δ) :
    ∃ a : Fin d → PrimeCoordinates.PrimeFieldClosure p, Function.Injective a ∧
      ∀ i, aeval (a i) f = 0 ∧ aeval (a i) (derivative f) ≠ 0 := by
  classical
  have hDeltaNeZero2 : (Δ : PrimeCoordinates.PrimeFieldClosure p) ≠ 0 := fun h0 =>
    hΔ ((CharP.intCast_eq_zero_iff (PrimeCoordinates.PrimeFieldClosure p) p Δ).1 h0)
  obtain ⟨A, B, hAB⟩ := hT.hBezout4
  have hSeparable : ∀ a : PrimeCoordinates.PrimeFieldClosure p, aeval a f = 0 → aeval a (derivative f) ≠ 0 := by
    intro a ha hd
    have h1 := congrArg (aeval a) hAB
    have h2 : (Δ : PrimeCoordinates.PrimeFieldClosure p) = 0 := by simpa [ha, hd] using h1.symm
    exact hDeltaNeZero2 h2
  set fb := f.map (algebraMap ℤ (PrimeCoordinates.PrimeFieldClosure p)) with hfb
  have hFbMonic : fb.Monic := hT.monic.map _
  have hFbDegree : fb.natDegree = d := by rw [hfb, hT.monic.natDegree_map]; exact hT.natDegree_eq2
  have hcard : fb.roots.card = d := by
    rw [← hFbDegree]; exact splits_iff_card_roots.1 (IsAlgClosed.splits fb)
  have hsep : fb.Separable := by
    rw [Polynomial.separable_def]
    have h1 := congrArg (Polynomial.map (algebraMap ℤ (PrimeCoordinates.PrimeFieldClosure p))) hAB
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ← Polynomial.derivative_map,
      ← hfb] at h1
    have hu : C (Δ : PrimeCoordinates.PrimeFieldClosure p)⁻¹ * C (algebraMap ℤ (PrimeCoordinates.PrimeFieldClosure p) Δ) = 1 := by
      rw [← C_mul, eq_intCast, inv_mul_cancel₀ hDeltaNeZero2, C_1]
    refine ⟨C (Δ : PrimeCoordinates.PrimeFieldClosure p)⁻¹ * A.map (algebraMap ℤ (PrimeCoordinates.PrimeFieldClosure p)),
      C (Δ : PrimeCoordinates.PrimeFieldClosure p)⁻¹ * B.map (algebraMap ℤ (PrimeCoordinates.PrimeFieldClosure p)), ?_⟩
    linear_combination (C (Δ : PrimeCoordinates.PrimeFieldClosure p)⁻¹) * h1 + hu
  have hnd : fb.roots.Nodup := Polynomial.nodup_roots hsep
  have hs : fb.roots.toFinset.card = d := by rw [Multiset.toFinset_card_of_nodup hnd, hcard]
  have key : ∀ b ∈ fb.roots.toFinset, aeval b f = 0 := fun b hb => by
    rw [Multiset.mem_toFinset, mem_roots hFbMonic.ne_zero, IsRoot, hfb, eval_map_algebraMap] at hb
    exact hb
  let e := fb.roots.toFinset.equivFinOfCardEq hs
  refine ⟨fun i => ((e.symm i : fb.roots.toFinset) : PrimeCoordinates.PrimeFieldClosure p),
    fun i j h => e.symm.injective (Subtype.ext h), fun i => ?_⟩
  have hm := key _ (e.symm i).2
  exact ⟨hm, hSeparable _ hm⟩

theorem aeval_zero_of_generator_relation {F : Type} [Field F] [NumberField F] {d : ℕ} {θ : 𝓞 F} {f : ℤ[X]} {Δ : ℤ}
    {co : 𝓞 F →+ (Fin d → ℤ)} (hT : IntegralGeneratorData F d θ f Δ co) {R : Type*} [CommRing R] (β : R)
    (hβ : aeval β f = 0) (h : ℤ[X]) (hh : aeval θ h = 0) : aeval β h = 0 := by
  have hf1 : f ≠ 1 := by
    intro h1
    have hd : 0 < d := hT.rank ▸ Module.finrank_pos
    have := hT.natDegree_eq2
    rw [h1, natDegree_one] at this
    omega
  have hlt : (h %ₘ f).natDegree < d := hT.natDegree_eq2 ▸ natDegree_modByMonic_lt h hT.monic hf1
  have hsum := aeval_eq_sum_range' hlt θ
  rw [aeval_modByMonic_eq_self_of_root hT.root, hh, Finset.sum_range] at hsum
  have hc := Fintype.linearIndependent_iff.1 hT.indep (fun i => (h %ₘ f).coeff i) hsum.symm
  have hr0 : h %ₘ f = 0 := by
    ext n
    by_cases hn : n < d
    · simpa using hc ⟨n, hn⟩
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  rw [← aeval_modByMonic_eq_self_of_root hβ, hr0, map_zero]

def coordinatePolynomial3 {F : Type} [Field F] [NumberField F] {d : ℕ} (co : 𝓞 F →+ (Fin d → ℤ)) (x : 𝓞 F) : ℤ[X] :=
  ∑ a : Fin d, C (co x a) * X ^ (a : ℕ)

theorem coordinate_substitution_zero {F : Type} [Field F] [NumberField F] {d : ℕ} (co : 𝓞 F →+ (Fin d → ℤ)) :
    coordinatePolynomial3 co 0 = 0 := by simp [coordinatePolynomial3]

theorem coordinate_substitution_add {F : Type} [Field F] [NumberField F] {d : ℕ} (co : 𝓞 F →+ (Fin d → ℤ)) (x y : 𝓞 F) :
    coordinatePolynomial3 co (x + y) = coordinatePolynomial3 co x + coordinatePolynomial3 co y := by
  simp [coordinatePolynomial3, Finset.sum_add_distrib, add_mul]

theorem aeval_coordinatePolynomial {F : Type} [Field F] [NumberField F] {d : ℕ} (co : 𝓞 F →+ (Fin d → ℤ)) {R : Type*}
    [CommRing R] (β : R) (x : 𝓞 F) : aeval β (coordinatePolynomial3 co x) = ∑ a : Fin d, (co x a : R) * β ^ (a : ℕ) := by
  simp [coordinatePolynomial3]

theorem coordinate_substitution_at_generator {F : Type} [Field F] [NumberField F] {d : ℕ} {θ : 𝓞 F} {f : ℤ[X]} {Δ : ℤ}
    {co : 𝓞 F →+ (Fin d → ℤ)} (hT : IntegralGeneratorData F d θ f Δ co) (x : 𝓞 F) :
    aeval θ (coordinatePolynomial3 co x) = (Δ : 𝓞 F) * x := by
  rw [aeval_coordinatePolynomial, hT.coord]
  simp [zsmul_eq_mul]

def scaledCoordinateRingHom {F : Type} [Field F] [NumberField F] {d : ℕ} (co : 𝓞 F →+ (Fin d → ℤ)) {W : Type} [CommRing W]
    (u β : W) (h1 : u * aeval β (coordinatePolynomial3 co 1) = 1)
    (hm : ∀ x y, u * aeval β (coordinatePolynomial3 co (x * y)) = u * aeval β (coordinatePolynomial3 co x) *
        (u * aeval β (coordinatePolynomial3 co y))) :
    𝓞 F →+* W where
  toFun x := u * aeval β (coordinatePolynomial3 co x)
  map_one' := h1
  map_mul' := hm
  map_zero' := by simp [coordinate_substitution_zero]
  map_add' x y := by simp [coordinate_substitution_add, mul_add]

theorem scaled_coordinate_ring_hom_apply {F : Type} [Field F] [NumberField F] {d : ℕ} (co : 𝓞 F →+ (Fin d → ℤ)) {W : Type}
    [CommRing W] (u β : W) (h1 hm) (x : 𝓞 F) : scaledCoordinateRingHom co u β h1 hm x = u * aeval β (coordinatePolynomial3 co x) := rfl

end WittEmbeddings

namespace WittEmbeddings

theorem alg_hom_ext_of_generator {F : Type} [Field F] [NumberField F] {d : ℕ} {θ : 𝓞 F} {f : ℤ[X]} {Δ : ℤ}
    {co : 𝓞 F →+ (Fin d → ℤ)} (hT : IntegralGeneratorData F d θ f Δ co) {L : Type} [Field L] [Algebra ℚ L]
    (τ τ' : F →ₐ[ℚ] L) (h : τ (θ : F) = τ' (θ : F)) : τ = τ' := by
  have hinj : Function.Injective (algebraMap (𝓞 F) F) := IsFractionRing.injective (𝓞 F) F
  have h1 : LinearIndependent ℤ (fun a : Fin d => (θ : F) ^ (a : ℕ)) := by
    have := hT.indep.map' ((Algebra.linearMap (𝓞 F) F).restrictScalars ℤ)
      (LinearMap.ker_eq_bot.2 hinj)
    simpa [Function.comp_def] using this
  have hli : LinearIndependent ℚ (fun a : Fin d => (θ : F) ^ (a : ℕ)) :=
    (LinearIndependent.iff_fractionRing ℤ ℚ).1 h1
  have hd : 0 < d := hT.rank ▸ Module.finrank_pos
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let B := basisOfLinearIndependentOfCardEqFinrank hli (by simp [hT.rank])
  have hB : τ.toLinearMap = τ'.toLinearMap := B.ext fun a => by
    simp [B, h]
  exact AlgHom.ext fun y => LinearMap.congr_fun hB y

end WittEmbeddings

open WittEmbeddings in
theorem witt_embeddings_of_simple_root_lifts : HenselImpliesWittEmbeddings := by
  intro hH F _ _ d θ f Δ co hT p _ hΔ
  obtain ⟨a, hIndexInjective, ha⟩ := exists_distinct_simple_residue_roots hT p hΔ
  choose α hα using fun i => hH p f (a i) hT.monic (ha i).1 (ha i).2
  have hAlphaInjective : Function.Injective α := fun i j h => hIndexInjective (by rw [← (hα i).2, ← (hα j).2, h])
  have hu : IsUnit (Δ : WittVector p (PrimeCoordinates.PrimeFieldClosure p)) := isUnit_intCast_wittVector p Δ hΔ
  set u : WittVector p (PrimeCoordinates.PrimeFieldClosure p) := ↑hu.unit⁻¹
  have hInvDelta : u * Δ = 1 := hu.val_inv_mul
  have hrel : ∀ i x y, (Δ : WittVector p (PrimeCoordinates.PrimeFieldClosure p)) * aeval (α i) (coordinatePolynomial3 co (x * y)) =
      aeval (α i) (coordinatePolynomial3 co x) * aeval (α i) (coordinatePolynomial3 co y) := by
    intro i x y
    have := aeval_zero_of_generator_relation hT (α i) (hα i).1 (C Δ * coordinatePolynomial3 co (x * y) -
        coordinatePolynomial3 co x * coordinatePolynomial3 co y) (by
      simp only [map_sub, map_mul, aeval_C, coordinate_substitution_at_generator hT, eq_intCast, map_intCast]
      ring)
    simp only [map_sub, map_mul, aeval_C, eq_intCast, map_intCast, sub_eq_zero] at this
    exact this
  have hEvalDelta : ∀ i, aeval (α i) (coordinatePolynomial3 co 1) = (Δ : WittVector p (PrimeCoordinates.PrimeFieldClosure p)) := by
    intro i
    have := aeval_zero_of_generator_relation hT (α i) (hα i).1 (coordinatePolynomial3 co 1 - C Δ) (by
      simp only [map_sub, aeval_C, coordinate_substitution_at_generator hT, eq_intCast, map_intCast]
      ring)
    simp only [map_sub, aeval_C, eq_intCast, map_intCast, sub_eq_zero] at this
    exact this
  let σ : Fin d → (𝓞 F →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p)) := fun i =>
    scaledCoordinateRingHom co u (α i) (by rw [hEvalDelta]; exact hInvDelta) (fun x y => by
      linear_combination (u * u) * hrel i x y - (u * aeval (α i) (coordinatePolynomial3 co (x * y))) * hInvDelta)
  refine ⟨σ, fun x => ?_⟩
  haveI := witt_residue_closure_char_zero p
  let ι : WittVector p (PrimeCoordinates.PrimeFieldClosure p) →+*
      AlgebraicClosure (FractionRing (WittVector p (PrimeCoordinates.PrimeFieldClosure p))) :=
    (algebraMap (FractionRing (WittVector p (PrimeCoordinates.PrimeFieldClosure p)))
      (AlgebraicClosure (FractionRing (WittVector p (PrimeCoordinates.PrimeFieldClosure p))))).comp
      (algebraMap (WittVector p (PrimeCoordinates.PrimeFieldClosure p)) (FractionRing (WittVector p
          (PrimeCoordinates.PrimeFieldClosure p))))
  have hι : Function.Injective ι :=
    (algebraMap (FractionRing (WittVector p (PrimeCoordinates.PrimeFieldClosure p)))
      (AlgebraicClosure (FractionRing (WittVector p (PrimeCoordinates.PrimeFieldClosure p))))).injective.comp
      (IsFractionRing.injective _ _)
  haveI : CharZero (AlgebraicClosure (FractionRing (WittVector p (PrimeCoordinates.PrimeFieldClosure p)))) :=
    charZero_of_inj_zero fun n hn => by
      have h' : (n : WittVector p (PrimeCoordinates.PrimeFieldClosure p)) = 0 := hι (by rw [map_natCast, map_zero]; exact hn)
      exact_mod_cast h'
  have hDeltaNeZero : (Δ : AlgebraicClosure (FractionRing (WittVector p (PrimeCoordinates.PrimeFieldClosure p)))) ≠ 0 := by
    exact_mod_cast hT.ne
  have hex : ∀ τ : F →ₐ[ℚ] AlgebraicClosure (FractionRing (WittVector p (PrimeCoordinates.PrimeFieldClosure p))),
      ∃ i, τ (θ : F) = ι (α i) := by
    classical
    intro τ
    by_contra hno
    push_neg at hno
    set fL := f.map (algebraMap ℤ (AlgebraicClosure (FractionRing (WittVector p (PrimeCoordinates.PrimeFieldClosure p)))))
      with hfAux2
    have hFLNeZero : fL ≠ 0 := (hT.monic.map _).ne_zero
    have hRootMem : ∀ β, aeval β f = 0 → β ∈ fL.roots.toFinset := fun β hβ => by
      rw [Multiset.mem_toFinset, mem_roots hFLNeZero, IsRoot, hfAux2, eval_map_algebraMap]
      exact hβ
    have hτ : aeval (τ (θ : F)) f = 0 := by
      have := aeval_ringHom_apply2 (τ.toRingHom.comp (algebraMap (𝓞 F) F)) θ f
      rw [hT.root, map_zero] at this
      exact this
    have hα' : ∀ i, aeval (ι (α i)) f = 0 := fun i => by rw [aeval_ringHom_apply2, (hα i).1, map_zero]
    have hsub : insert (τ (θ : F)) (Finset.univ.image fun i => ι (α i)) ⊆ fL.roots.toFinset := by
      intro β hβ
      rw [Finset.mem_insert, Finset.mem_image] at hβ
      rcases hβ with rfl | ⟨i, -, rfl⟩
      · exact hRootMem _ hτ
      · exact hRootMem _ (hα' i)
    have hnot : τ (θ : F) ∉ Finset.univ.image fun i => ι (α i) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact fun i h => hno i h.symm
    have hc := (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (card_roots' fL))
    rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ (show Function.Injective (fun i =>
        ι (α i)) from hι.comp hAlphaInjective),
      Finset.card_univ, Fintype.card_fin, hfAux2, hT.monic.natDegree_map, hT.natDegree_eq2] at hc
    omega
  choose Φ hΦ using hex
  have hPhiInjective2 : Function.Injective Φ := fun τ τ' h =>
    alg_hom_ext_of_generator hT τ τ' (by rw [hΦ τ, hΦ τ', h])
  have hbij : Function.Bijective Φ := by
    refine (Fintype.bijective_iff_injective_and_card Φ).2 ⟨hPhiInjective2, ?_⟩
    rw [AlgHom.card, hT.rank, Fintype.card_fin]
  have hEmbedding : ∀ τ : F →ₐ[ℚ] AlgebraicClosure (FractionRing (WittVector p (PrimeCoordinates.PrimeFieldClosure p))),
      τ (x : F) = ι (σ (Φ τ) x) := by
    intro τ
    have e1 := aeval_ringHom_apply2 (τ.toRingHom.comp (algebraMap (𝓞 F) F)) θ (coordinatePolynomial3 co x)
    have e2 := aeval_ringHom_apply2 ι (α (Φ τ)) (coordinatePolynomial3 co x)
    have hThetaImage : (τ.toRingHom.comp (algebraMap (𝓞 F) F)) θ = ι (α (Φ τ)) := hΦ τ
    rw [hThetaImage, e2, coordinate_substitution_at_generator hT] at e1
    have hEvalEq : aeval (α (Φ τ)) (coordinatePolynomial3 co x) =
        (Δ : WittVector p (PrimeCoordinates.PrimeFieldClosure p)) * σ (Φ τ) x := by
      simp only [σ, scaled_coordinate_ring_hom_apply]
      rw [← mul_assoc, mul_comm (Δ : WittVector p (PrimeCoordinates.PrimeFieldClosure p)) u, hInvDelta, one_mul]
    rw [hEvalEq, map_mul, map_mul, map_intCast, map_intCast] at e1
    exact (mul_left_cancel₀ hDeltaNeZero e1).symm
  apply hι
  rw [map_prod]
  have hN := Algebra.norm_eq_prod_embeddings ℚ
    (AlgebraicClosure (FractionRing (WittVector p (PrimeCoordinates.PrimeFieldClosure p)))) (x : F)
  rw [← Algebra.coe_norm_int x] at hN
  calc ∏ i, ι (σ i x) = ∏ τ : F →ₐ[ℚ] AlgebraicClosure (FractionRing (WittVector p (PrimeCoordinates.PrimeFieldClosure p))),
        τ (x : F) :=
        (Fintype.prod_bijective Φ hbij (fun τ => τ (x : F)) (fun i => ι (σ i x)) hEmbedding).symm
    _ = _ := hN.symm
    _ = ι ((Algebra.norm ℤ x : ℤ) : WittVector p (PrimeCoordinates.PrimeFieldClosure p)) := by
        rw [map_intCast, map_intCast]

end ArithmeticCore
