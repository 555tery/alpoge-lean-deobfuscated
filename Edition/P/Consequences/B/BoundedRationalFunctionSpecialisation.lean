/- Reading edition
Extends specialisations to finitely many polynomial roots and clears denominators with
controlled degree and coefficients to preserve nonvanishing of bounded rational
substitutions.
-/

module
public import P.Consequences.P.ProductCompatibilityBoundStatements
public import P.Consequences.V.ValuationControlledAlgebraExtension
public import P.Vojta.B.BoundedIntegerPolynomialClosure

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.CosetListReduction
open MvPolynomial ArithmeticCore.V.Vojta

private theorem aeval_map_int_algebra_map {E K ι : Type} [CommRing E] [CommRing K] [Algebra E K] (v : ι → K)
    (p : MvPolynomial ι ℤ) : aeval v (MvPolynomial.map (algebraMap ℤ E) p) = aeval v p := by
  induction p using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, map_X, aeval_X]

theorem exists_specialisation_of_roots {E Ω ι κ ν : Type} [Field E] [IsAlgClosed E] [Field Ω] [Algebra E Ω] [Finite ν]
    (W : ι → Ω) (x : ι → E) (hWx : SpecializesPolynomialRelations E W x) (a b : κ → MvPolynomial ι ℤ) (w : κ → Ω)
    (hb : ∀ j, aeval x (b j) ≠ 0) (hw : ∀ j, aeval W (b j) * w j = aeval W (a j)) (η : ν → Ω)
    (R : ν → Polynomial (MvPolynomial κ ℤ)) (hR : ∀ l, (R l).eval₂ (aeval w).toRingHom (η l) = 0)
    (hlead : ∀ l, aeval (fun j => aeval x (a j) / aeval x (b j)) (R l).leadingCoeff ≠ 0) :
    ∃ (A : Subalgebra E Ω) (φ : A →ₐ[E] E) (hW : ∀ i, W i ∈ A) (hw' : ∀ j, w j ∈ A) (hη : ∀ l, η l ∈ A),
      (∀ i, φ ⟨W i, hW i⟩ = x i) ∧ (∀ j, φ ⟨w j, hw' j⟩ = aeval x (a j) / aeval x (b j)) ∧
      ∀ l, (R l).eval₂ (aeval fun j => φ ⟨w j, hw' j⟩).toRingHom (φ ⟨η l, hη l⟩) = 0 := by
  classical
  let evalBounded : MvPolynomial ι E →ₐ[E] E := aeval x
  let evalWittVector : MvPolynomial ι E →ₐ[E] Ω := aeval W
  let P : Ideal (MvPolynomial ι E) := RingHom.ker evalBounded.toRingHom
  haveI : P.IsPrime := RingHom.ker_isPrime _
  have hxu : ∀ s : P.primeCompl, IsUnit (evalBounded s) := fun s => Ne.isUnit fun h => s.2 (RingHom.mem_ker.2 h)
  have hWNondeg : ∀ s : P.primeCompl, IsUnit (evalWittVector s) := fun s => Ne.isUnit fun h => s.2 (RingHom.mem_ker.2 (hWx _ h))
  let Lp := Localization.AtPrime P
  let hLocW : Lp →ₐ[E] Ω := IsLocalization.liftAlgHom hWNondeg
  let lx : Lp →ₐ[E] E := IsLocalization.liftAlgHom hxu
  have hLProductBound : ∀ (t : MvPolynomial ι E) (s : P.primeCompl) (v : Ω),
      hLocW (IsLocalization.mk' Lp t s) = v ↔ evalWittVector t = evalWittVector s * v := fun t s v => IsLocalization.lift_mk'_spec _ _ _ _
  have hLogX : ∀ (t : MvPolynomial ι E) (s : P.primeCompl) (v : E),
      lx (IsLocalization.mk' Lp t s) = v ↔ evalBounded t = evalBounded s * v := fun t s v => IsLocalization.lift_mk'_spec _ _ _ _
  let degree2 : Subalgebra E Ω := hLocW.range
  let rr : Lp →+* degree2 := (hLocW.rangeRestrict : Lp →+* degree2)
  have hrSq : Function.Surjective rr := hLocW.rangeRestrict_surjective
  let localEval : Lp →+* E := lx
  have hKer : RingHom.ker rr ≤ RingHom.ker localEval := by
    intro z hz
    rw [RingHom.mem_ker] at hz ⊢
    obtain ⟨⟨t, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl z
    have h0 : hLocW (IsLocalization.mk' Lp t s) = 0 := by
      have := congrArg Subtype.val hz
      exact this
    rw [hLProductBound, mul_zero] at h0
    exact (hLogX t s 0).2 (by rw [mul_zero]; exact hWx _ h0)
  let liftMap4 : degree2 →+* E := rr.liftOfSurjective hrSq ⟨localEval, hKer⟩
  have hMemR : ∀ z, liftMap4 (rr z) = lx z := fun z => rr.liftOfSurjective_comp_apply hrSq ⟨localEval, hKer⟩ z
  have hunit : ∀ z : degree2, liftMap4 z ≠ 0 → IsUnit z := by
    intro z hz
    obtain ⟨y, rfl⟩ := hrSq z
    obtain ⟨⟨t, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl y
    rw [hMemR] at hz
    have ht : t ∈ P.primeCompl := fun ht =>
      hz ((hLogX t s 0).2 (by rw [mul_zero]; exact RingHom.mem_ker.1 ht))
    exact ((IsLocalization.AtPrime.isUnit_mk'_iff Lp P t s).2 ht).map rr
  have hEmbedding : ∀ p, (rr (algebraMap _ Lp p) : Ω) = evalWittVector p := fun p => IsLocalization.lift_eq _ _
  have hLiftEval2 : ∀ p, liftMap4 (rr (algebraMap _ Lp p)) = evalBounded p := fun p => (hMemR _).trans (IsLocalization.lift_eq _ _)
  have hbData : ∀ j, MvPolynomial.map (algebraMap ℤ E) (b j) ∈ P.primeCompl := fun j h =>
    hb j (by rw [← aeval_map_int_algebra_map (E := E)]; exact RingHom.mem_ker.1 h)
  let wR : κ → degree2 := fun j => rr (IsLocalization.mk' Lp (MvPolynomial.map (algebraMap ℤ E) (a j)) ⟨_, hbData j⟩)
  have hW6 : ∀ j, (wR j : Ω) = w j := fun j => by
    show hLocW _ = w j
    rw [hLProductBound]
    show aeval W (MvPolynomial.map (algebraMap ℤ E) (a j)) = aeval W (MvPolynomial.map (algebraMap ℤ E) (b j)) * w j
    rw [aeval_map_int_algebra_map, aeval_map_int_algebra_map]
    exact (hw j).symm
  have hMapRatio : ∀ j, liftMap4 (wR j) = aeval x (a j) / aeval x (b j) := fun j => by
    rw [hMemR, hLogX]
    have := hb j
    show aeval x (MvPolynomial.map (algebraMap ℤ E) (a j)) = aeval x (MvPolynomial.map (algebraMap ℤ E) (b j)) * _
    rw [aeval_map_int_algebra_map, aeval_map_int_algebra_map]
    field_simp
  let wittSubring : ι → degree2 := fun i => rr (algebraMap (MvPolynomial ι E) Lp (X i))
  have hWAux4 : ∀ i, (wittSubring i : Ω) = W i := fun i => (hEmbedding _).trans (by simp [evalWittVector])
  have hMapVars : ∀ i, liftMap4 (wittSubring i) = x i := fun i => (hLiftEval2 _).trans (by simp [evalBounded])
  let ρ : MvPolynomial κ ℤ →+* degree2 := (aeval wR : MvPolynomial κ ℤ →ₐ[ℤ] degree2).toRingHom
  have hρ : (algebraMap degree2 Ω).comp ρ = (aeval w).toRingHom :=
    MvPolynomial.ringHom_ext (fun n => by simp [ρ]) (fun j => by simp [ρ, hW6])
  have hTransformEq7 : liftMap4.comp ρ = (aeval fun j => aeval x (a j) / aeval x (b j)).toRingHom :=
    MvPolynomial.ringHom_ext (fun n => by simp [ρ]) (fun j => by simp [ρ, hMapRatio])
  have hint : ∀ l, IsIntegral degree2 (η l) := by
    intro l
    have hu0 : liftMap4 (ρ (R l).leadingCoeff) ≠ 0 := by
      rw [← RingHom.comp_apply, hTransformEq7]; exact hlead l
    obtain ⟨u, hu⟩ := hunit _ hu0
    have hNonzero : ρ (R l).leadingCoeff ≠ 0 := fun h => hu0 (by rw [h, map_zero])
    have hlc : ((R l).map ρ).leadingCoeff = ρ (R l).leadingCoeff :=
      Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero ρ hNonzero
    refine ⟨Polynomial.C (↑u⁻¹ : degree2) * (R l).map ρ,
      Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [hlc, ← hu, Units.inv_mul]), ?_⟩
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_map, hρ, hR l, mul_zero]
  let S' : Subalgebra degree2 Ω := Algebra.adjoin degree2 (Set.range η)
  have hS' : ∀ y : S', IsIntegral degree2 (y : Ω) := fun y =>
    (mem_integralClosure_iff degree2 Ω).1 (Algebra.adjoin_le (Set.range_subset_iff.2 fun l =>
      (mem_integralClosure_iff degree2 Ω).2 (hint l)) y.2)
  obtain ⟨ψ, hψ, -⟩ := ArithmeticResults.LogCotangent2.ValuationControlledExtension.extend2 (R := degree2) (S := S') (F := Ω) (L := E)
    (fun _ _ h => Subtype.ext h) S'.val 1 one_ne_zero (fun y => ⟨0, by simpa using hS' y⟩) liftMap4 (by simp)
  let A : Subalgebra E Ω := S'.restrictScalars E
  have hcomm : ∀ e : E, ψ (algebraMap degree2 S' (algebraMap E degree2 e)) = e := fun e => by
    rw [← RingHom.comp_apply, hψ]
    have : algebraMap E degree2 e = rr (algebraMap _ Lp (C e)) := Subtype.ext (by rw [hEmbedding]; simp [evalWittVector])
    rw [this, hLiftEval2]
    simp [evalBounded]
  let f : A →+* S' := RingHom.codRestrict (A.val : A →+* Ω) S' fun z => (Subalgebra.mem_restrictScalars E).1 z.2
  have hf : ∀ z : A, (f z : Ω) = z := fun z => rfl
  have hMemA : ∀ e : E, (ψ.comp f) (algebraMap E A e) = e := fun e => by
    have h : f (algebraMap E A e) = algebraMap degree2 S' (algebraMap E degree2 e) := Subtype.ext (by
      rw [hf, Subalgebra.coe_algebraMap, Subalgebra.coe_algebraMap]
      exact (IsScalarTower.algebraMap_apply E degree2 Ω e))
    rw [RingHom.comp_apply, h]
    exact hcomm e
  obtain ⟨φ, hφψ⟩ : ∃ φ : A →ₐ[E] E, ∀ (v : Ω) (h : v ∈ A), φ ⟨v, h⟩ = ψ ⟨v, h⟩ :=
    ⟨{ toRingHom := ψ.comp f, commutes' := hMemA }, fun v h => rfl⟩
  have hRS : ∀ r : degree2, (r : Ω) ∈ A := fun r => (Subalgebra.mem_restrictScalars E).2 (S'.algebraMap_mem r)
  have hWAux5 : ∀ i, W i ∈ A := fun i => by rw [← hWAux4 i]; exact hRS _
  have hwAux5 : ∀ j, w j ∈ A := fun j => by rw [← hW6 j]; exact hRS _
  have hEtaAux2 : ∀ l, η l ∈ A := fun l => (Subalgebra.mem_restrictScalars E).2 (Algebra.subset_adjoin ⟨l, rfl⟩)
  have hVal2 : ∀ (v : Ω) (r : degree2), (r : Ω) = v → ∀ h : v ∈ A, φ ⟨v, h⟩ = liftMap4 r := by
    rintro v r rfl h
    have e : (⟨r, h⟩ : S') = algebraMap degree2 S' r := Subtype.ext (Subalgebra.coe_algebraMap S' r).symm
    exact (hφψ _ h).trans ((congrArg ψ e).trans (RingHom.congr_fun hψ r))
  have hφw : (fun j => φ ⟨w j, hwAux5 j⟩) = fun j => aeval x (a j) / aeval x (b j) :=
    funext fun j => by rw [hVal2 (w j) (wR j) (hW6 j) (hwAux5 j), hMapRatio j]
  refine ⟨A, φ, hWAux5, hwAux5, hEtaAux2, fun i => by rw [hVal2 (W i) (wittSubring i) (hWAux4 i) (hWAux5 i), hMapVars i],
    fun j => by rw [hVal2 (w j) (wR j) (hW6 j) (hwAux5 j), hMapRatio j], fun l => ?_⟩
  rw [hφw, hφψ]
  let ρ' : MvPolynomial κ ℤ →+* S' := (algebraMap degree2 S').comp ρ
  have hEvalApply : ∀ p, (ρ' p : Ω) = aeval w p := fun p => by
    rw [RingHom.comp_apply, Subalgebra.coe_algebraMap]
    exact RingHom.congr_fun hρ p
  have h0 : (R l).eval₂ ρ' ⟨η l, hEtaAux2 l⟩ = 0 := by
    apply Subtype.ext
    have h1 := Polynomial.hom_eval₂ (R l) ρ' S'.val.toRingHom ⟨η l, hEtaAux2 l⟩
    have hc : S'.val.toRingHom.comp ρ' = (aeval w).toRingHom := RingHom.ext fun p => hEvalApply p
    rw [hc] at h1
    exact h1.trans (hR l)
  have h2 := Polynomial.hom_eval₂ (R l) ρ' ψ ⟨η l, hEtaAux2 l⟩
  have hc : ψ.comp ρ' = (aeval fun j => aeval x (a j) / aeval x (b j)).toRingHom :=
    RingHom.ext fun p => by
      have h3 := RingHom.congr_fun hψ (ρ p)
      have h4 := RingHom.congr_fun hTransformEq7 p
      rw [RingHom.comp_apply] at h3 h4
      rw [RingHom.comp_apply, ← h4, ← h3]
      rfl
  rw [h0, map_zero, hc] at h2
  exact h2.symm

private def complementedExponent {κ : Type} [Fintype κ] (d : ℕ) (m : κ →₀ ℕ) : κ ⊕ κ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim (fun j => m j) fun j => d - m j)

private theorem complemented_exponent_inl {κ : Type} [Fintype κ] (d : ℕ) (m : κ →₀ ℕ) (j : κ) : complementedExponent d m (Sum.inl j) = m j :=
  rfl

private theorem complemented_exponent_inr {κ : Type} [Fintype κ] (d : ℕ) (m : κ →₀ ℕ) (j : κ) :
    complementedExponent d m (Sum.inr j) = d - m j :=
  rfl

private theorem complemented_exponent_injective {κ : Type} [Fintype κ] (d : ℕ) : Function.Injective (complementedExponent (κ := κ) d) :=
  fun m m' h => Finsupp.ext fun j => by simpa [complemented_exponent_inl] using congrArg (fun s => s (Sum.inl j)) h

private def complementedPolynomial {κ : Type} [Fintype κ] (d : ℕ) (f : MvPolynomial κ ℤ) : MvPolynomial (κ ⊕ κ) ℤ :=
  ∑ m ∈ f.support, monomial (complementedExponent d m) (f.coeff m)

private theorem coeff_clear_denominators {κ : Type} [Fintype κ] (d : ℕ) (f : MvPolynomial κ ℤ) (m : κ →₀ ℕ) :
    (complementedPolynomial d f).coeff (complementedExponent d m) = f.coeff m := by
  classical
  simp only [complementedPolynomial, coeff_sum, coeff_monomial, (complemented_exponent_injective d).eq_iff]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (notMem_support_iff.1 h).symm

private theorem support_clear_denominators_subset {κ : Type} [Fintype κ] (d : ℕ) (f : MvPolynomial κ ℤ) :
    ∀ s ∈ (complementedPolynomial d f).support, ∃ m ∈ f.support, complementedExponent d m = s := by
  classical
  intro s hs
  obtain ⟨m, hm, hs'⟩ := Finset.mem_biUnion.1 (support_sum hs)
  exact ⟨m, hm, (Finset.mem_singleton.1 (support_monomial_subset hs')).symm⟩

private theorem sum_abs_coeff_clear_denominators_le {κ : Type} [Fintype κ] (d : ℕ) (f : MvPolynomial κ ℤ) :
    ∑ s ∈ (complementedPolynomial d f).support, ((complementedPolynomial d f).coeff s).natAbs ≤ ∑ m ∈ f.support, (f.coeff m).natAbs := by
  calc ∑ s ∈ (complementedPolynomial d f).support, ((complementedPolynomial d f).coeff s).natAbs
      ≤ ∑ s ∈ f.support.image (complementedExponent d), ((complementedPolynomial d f).coeff s).natAbs :=
        Finset.sum_le_sum_of_subset fun s hs => by
          obtain ⟨m, hm, rfl⟩ := support_clear_denominators_subset d f s hs
          exact Finset.mem_image.2 ⟨m, hm, rfl⟩
    _ = ∑ m ∈ f.support, (f.coeff m).natAbs := by
        rw [Finset.sum_image fun m _ m' _ h => complemented_exponent_injective d h]
        simp only [coeff_clear_denominators]

private theorem sum_exponents_le_of_mem_support {κ : Type} [Fintype κ] {d : ℕ} {f : MvPolynomial κ ℤ} (hf : f.totalDegree ≤ d)
    {m : κ →₀ ℕ} (hm : m ∈ f.support) : ∑ j, m j ≤ d := by
  have h := (le_totalDegree hm).trans hf
  rwa [Finsupp.sum_fintype _ _ fun _ => rfl] at h

private theorem total_degree_clear_denominators_le {κ : Type} [Fintype κ] {d : ℕ} {f : MvPolynomial κ ℤ} (hf : f.totalDegree ≤ d) :
    (complementedPolynomial d f).totalDegree ≤ d + Fintype.card κ * d := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => (totalDegree_monomial_le _ _).trans ?_)
  rw [Finsupp.sum_fintype _ _ fun _ => rfl, Fintype.sum_sum_type]
  simp only [id, complemented_exponent_inl, complemented_exponent_inr]
  refine Nat.add_le_add (sum_exponents_le_of_mem_support hf hm) ?_
  calc ∑ j, (d - m j) ≤ ∑ _j : κ, d := Finset.sum_le_sum fun j _ => Nat.sub_le _ _
    _ = Fintype.card κ * d := by simp

private theorem aeval_clear_denominators {κ F : Type} [Fintype κ] [CommRing F] {d : ℕ} {f : MvPolynomial κ ℤ}
    (hf : f.totalDegree ≤ d) (A B u : κ → F) (hAB : ∀ j, A j = B j * u j) :
    aeval (Sum.elim A B) (complementedPolynomial d f) = (∏ j, B j ^ d) * aeval u f := by
  conv_rhs => rw [f.as_sum]
  rw [complementedPolynomial, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hMJ : ∀ j, m j ≤ d := fun j =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans (sum_exponents_le_of_mem_support hf hm)
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _,
    Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fintype.prod_sum_type]
  simp only [complemented_exponent_inl, complemented_exponent_inr, Sum.elim_inl, Sum.elim_inr, hAB]
  have : (∏ j, (B j * u j) ^ m j) * ∏ j, B j ^ (d - m j) = (∏ j, B j ^ d) * ∏ j, u j ^ m j := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [mul_pow, mul_right_comm, ← pow_add, Nat.add_sub_cancel' (hMJ j)]
  rw [this]
  ring

theorem specialise_quotients_aeval_ne_zero {E Ω ι κ : Type} [Field E] [Field Ω] [Algebra E Ω] [Fintype κ] {G : ℕ → ℕ} (hG : Good G)
    {M g' g'' : ℕ} (hM : G (g' + g'' + Fintype.card κ) ≤ M) (W : ι → Ω) (x : ι → E)
    (hNonvanish16 : ∀ h : MvPolynomial ι ℤ, Bounded2 M h → aeval W h ≠ 0 → aeval x h ≠ 0) (a b : κ → MvPolynomial ι ℤ)
    (hab : ∀ j, Bounded2 g' (a j) ∧ Bounded2 g' (b j)) (w : κ → Ω) (hb : ∀ j, aeval W (b j) ≠ 0)
    (hw : ∀ j, aeval W (b j) * w j = aeval W (a j)) (f : MvPolynomial κ ℤ) (hf : Bounded2 g'' f)
    (hfw : aeval w f ≠ 0) : aeval (fun j => aeval x (a j) / aeval x (b j)) f ≠ 0 := by
  classical
  set c := Fintype.card κ
  set B := g' + g'' + c
  have h1 : B ≤ (B + 2) ^ B := by
    rcases Nat.eq_zero_or_pos B with h | h
    · rw [h]; exact Nat.zero_le _
    · exact (Nat.le_add_right B 2).trans (Nat.le_self_pow (by omega) _)
  have hPowBound8 : (B + 2) ^ (B + 2) = (B + 2) ^ B * ((B + 2) * (B + 2)) := by rw [pow_add, sq]
  have hCardLeM : (B + 2) ^ (B + 2) ≤ M := (hG.2 B).trans hM
  have key : (g'' + c * g'') + (g'' + c * g'') * g' ≤ M := by
    refine le_trans ?_ hCardLeM
    rw [hPowBound8]
    calc (g'' + c * g'') + (g'' + c * g'') * g' = g'' * ((1 + c) * (1 + g')) := by ring
      _ ≤ B * ((B + 2) * (B + 2)) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
      _ ≤ (B + 2) ^ B * ((B + 2) * (B + 2)) := Nat.mul_le_mul h1 le_rfl
  have hMemSpan : g' ≤ M := le_trans (by omega) (h1.trans ((Nat.pow_le_pow_right (by omega) (by omega)).trans hCardLeM))
  have hbx : ∀ j, aeval x (b j) ≠ 0 := fun j =>
    hNonvanish16 (b j) ((polynomial_bound_properties2 ι ι g' M (b j) (b j)).1 hMemSpan (hab j).2) (hb j)
  have hF : Bounded2 (g'' + c * g'') (complementedPolynomial g'' f) :=
    ⟨total_degree_clear_denominators_le hf.1, (sum_abs_coeff_clear_denominators_le g'' f).trans
      (hf.2.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)))⟩
  have hsum : ∀ n, Bounded2 g' (Sum.elim a b n) := Sum.rec (fun j => (hab j).1) (fun j => (hab j).2)
  have hH := (polynomial_bound_properties2 (κ ⊕ κ) ι (g'' + c * g'') g' (complementedPolynomial g'' f) (complementedPolynomial g'' f)).2.2.2.2.2.2.2.2.2.2.2.1
    hF (Sum.elim a b) hsum
  have hcomp : ∀ {F : Type} [CommRing F] (v : ι → F), aeval v (aeval (Sum.elim a b) (complementedPolynomial g'' f)) =
      aeval (Sum.elim (fun j => aeval v (a j)) fun j => aeval v (b j)) (complementedPolynomial g'' f) := by
    intro F _ v
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    have e : (fun n => aeval v (Sum.elim a b n)) = Sum.elim (fun j => aeval v (a j)) fun j => aeval v (b j) :=
      funext fun n => by cases n <;> rfl
    rw [e]
  have hWLe2 : aeval W (aeval (Sum.elim a b) (complementedPolynomial g'' f)) ≠ 0 := by
    rw [hcomp, aeval_clear_denominators hf.1 _ _ w fun j => (hw j).symm]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hb j)) hfw
  have hxH := hNonvanish16 _ ((polynomial_bound_properties2 ι ι _ M (aeval (Sum.elim a b) (complementedPolynomial g'' f)) (aeval (Sum.elim a b) (complementedPolynomial g'' f))).1 key hH) hWLe2
  rw [hcomp, aeval_clear_denominators hf.1 _ _ (fun j => aeval x (a j) / aeval x (b j)) fun j => by
    have := hbx j; field_simp] at hxH
  exact right_ne_zero_of_mul hxH

end ArithmeticResults.LogCotangent2.CosetListReduction
