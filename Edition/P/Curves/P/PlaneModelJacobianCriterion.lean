/- Reading edition
Develops the inner derivative of bivariate polynomials and Kähler differentials of
evaluated polynomials, showing a plane relation cannot have both partials vanishing at a
discrete valuation.
-/

import P.Curves.C.CurveArithmeticDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

namespace jacobian_criterion_proof

open Polynomial Polynomial.Bivariate

def innerDerivative3 {k : Type} [Field k] (g : k[X][X]) : k[X][X] := swap (derivative (swap g))

variable {k K : Type} [Field k] [Field K] [Algebra k K]

lemma innerDerivative_add (a b : k[X][X]) : innerDerivative3 (a + b) = innerDerivative3 a + innerDerivative3 b := by
  simp only [innerDerivative3, map_add]

lemma innerDerivative_mul (a b : k[X][X]) : innerDerivative3 (a * b) = a * innerDerivative3 b + innerDerivative3 a * b := by
  simp only [innerDerivative3, map_mul, derivative_mul, map_add, swap_swap_apply]
  ring

lemma derivative_aeval_chain (g : k[X][X]) (h : k[X]) :
    derivative (aeval g h) = aeval g (derivative h) * derivative g := by
  induction h using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, add_mul]
  | monomial n c =>
    simp only [aeval_monomial, derivative_monomial, Polynomial.algebraMap_apply, derivative_mul,
      derivative_C, zero_mul, zero_add, derivative_pow, map_mul, map_natCast]
    ring

lemma innerDerivative_aeval (g : k[X][X]) (h : k[X]) : innerDerivative3 (aeval g h) = aeval g (derivative h) * innerDerivative3 g := by
  simp only [innerDerivative3, ← Polynomial.aeval_algHom_apply, derivative_aeval_chain, map_mul, swap_swap_apply]

lemma aevalAeval_monomial (t x : K) (n : ℕ) (p : k[X]) :
    aevalAeval t x (monomial n p) = aeval t p * x ^ n := by
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]

lemma innerDerivative_monomial (n : ℕ) (p : k[X]) : innerDerivative3 (monomial n p) = monomial n (derivative p) := by
  simp only [innerDerivative3, swap_monomial, derivative_mul, derivative_C, mul_zero, add_zero, derivative_map,
    map_mul, swap_map_C, swap_C, Polynomial.map_pow, map_X, C_mul_X_pow_eq_monomial]

lemma kaehler_D_aevalAeval (t x : K) (g : k[X][X]) :
    KaehlerDifferential.D k K (aevalAeval t x g) =
      aevalAeval t x (derivative g) • KaehlerDifferential.D k K x +
        aevalAeval t x (innerDerivative3 g) • KaehlerDifferential.D k K t := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, innerDerivative_add, hp, hq, add_smul]
    abel
  | monomial n p =>
    rw [aevalAeval_monomial, innerDerivative_monomial, aevalAeval_monomial, derivative_monomial,
      aevalAeval_monomial, Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_aeval]
    simp only [map_mul, map_natCast, smul_smul, ← Nat.cast_smul_eq_nsmul K]
    rw [mul_assoc (aeval t p), mul_comm (x ^ n)]

end jacobian_criterion_proof

namespace jacobian_criterion_proof

open Polynomial Polynomial.Bivariate IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K]

lemma aevalAeval_mem_adjoin2 (t x : K) (g : k[X][X]) :
    aevalAeval t x g ∈ Algebra.adjoin k ({t, x} : Set K) := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n p =>
    rw [aevalAeval_monomial]
    refine mul_mem ?_ (pow_mem (Algebra.subset_adjoin (by simp)) _)
    exact Algebra.adjoin_mono (by simp) (Polynomial.aeval_mem_adjoin_singleton k t)

lemma exists_bivariate_preimage (t x a : K) (ha : a ∈ Algebra.adjoin k ({t, x} : Set K)) :
    ∃ g : k[X][X], aevalAeval t x g = a := by
  induction ha using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with rfl | hy
    · exact ⟨C (Polynomial.X : k[X]), aevalAeval_X _ _⟩
    · rw [Set.mem_singleton_iff] at hy
      exact ⟨Polynomial.X, by rw [aevalAeval_Y, hy]⟩
  | algebraMap c => exact ⟨algebraMap k _ c, AlgHom.commutes _ _⟩
  | add a b _ _ ha hb =>
    obtain ⟨g, rfl⟩ := ha
    obtain ⟨h, rfl⟩ := hb
    exact ⟨g + h, map_add _ _ _⟩
  | mul a b _ _ ha hb =>
    obtain ⟨g, rfl⟩ := ha
    obtain ⟨h, rfl⟩ := hb
    exact ⟨g * h, map_mul _ _ _⟩

lemma mem_of_mem_adjoin_pair (t x : K) (W : ValuationSubring K) (hW : ∀ c : k, algebraMap k K c ∈ W)
    (ht : t ∈ W) (hx : x ∈ W) (a : K) (ha : a ∈ Algebra.adjoin k ({t, x} : Set K)) : a ∈ W := by
  induction ha using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with rfl | hy
    · exact ht
    · rw [Set.mem_singleton_iff] at hy
      exact hy ▸ hx
  | algebraMap c => exact hW c
  | add a b _ _ ha hb => exact add_mem ha hb
  | mul a b _ _ ha hb => exact mul_mem ha hb

lemma adjoin_eq_top_of_local (t x : K) (W : ValuationSubring K)
    (hloc : ∀ y ∈ W, ∃ u ∈ Algebra.adjoin k ({t, x} : Set K), W.valuation u = 1 ∧
      u * y ∈ Algebra.adjoin k ({t, x} : Set K)) :
    IntermediateField.adjoin k⟮t⟯ {x} = ⊤ := by
  set E := IntermediateField.adjoin k⟮t⟯ {x}
  have hA : ∀ a ∈ Algebra.adjoin k ({t, x} : Set K), a ∈ E := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with rfl | hy
      · have := E.algebraMap_mem (AdjoinSimple.gen k y)
        rwa [AdjoinSimple.algebraMap_gen] at this
      · rw [Set.mem_singleton_iff] at hy
        exact hy ▸ IntermediateField.mem_adjoin_simple_self _ _
    | algebraMap c =>
      rw [IsScalarTower.algebraMap_apply k k⟮t⟯ K]
      exact E.algebraMap_mem _
    | add a b _ _ ha hb => exact add_mem ha hb
    | mul a b _ _ ha hb => exact mul_mem ha hb
  have hW : ∀ y ∈ W, y ∈ E := by
    intro y hy
    obtain ⟨u, hu, hWitness, huy⟩ := hloc y hy
    have hu0 : u ≠ 0 := by
      rintro rfl
      simp at hWitness
    have : y = u * y / u := by field_simp
    rw [this]
    exact div_mem (hA _ huy) (hA _ hu)
  rw [eq_top_iff]
  intro y _
  rcases W.mem_or_inv_mem y with h | h
  · exact hW y h
  · simpa using inv_mem (hW _ h)

end jacobian_criterion_proof

namespace jacobian_criterion_proof

open Polynomial Polynomial.Bivariate IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K]

lemma low (t x : K) (hStepError : Transcendental k t) [FiniteDimensional k⟮t⟯ K]
    (htop : IntermediateField.adjoin k⟮t⟯ {x} = ⊤) (r : k[X][X])
    (hr : r.natDegree < Module.finrank k⟮t⟯ K) (h0 : aevalAeval t x r = 0) : r = 0 := by
  set ρ : k[X] →+* k⟮t⟯ := (aeval (AdjoinSimple.gen k t)).toRingHom
  have hρ : ∀ a, algebraMap k⟮t⟯ K (ρ a) = aeval t a := fun a => by
    simp only [ρ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← aeval_algebraMap_apply,
      AdjoinSimple.algebraMap_gen]
  have hinj : Function.Injective ρ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    by_contra hNonzero
    apply hStepError
    exact ⟨a, hNonzero, by rw [← hρ, ha, map_zero]⟩
  have heval : ∀ r : k[X][X], aeval x (r.map ρ) = aevalAeval t x r := by
    intro r
    induction r using Polynomial.induction_on' with
    | add p q hp hq => rw [Polynomial.map_add, map_add, map_add, hp, hq]
    | monomial n p => rw [Polynomial.map_monomial, aeval_monomial, aevalAeval_monomial, hρ]
  have hint : IsIntegral k⟮t⟯ x := IsIntegral.of_finite _ _
  have hDegEq22 : (minpoly k⟮t⟯ x).natDegree = Module.finrank k⟮t⟯ K := by
    rw [← IntermediateField.adjoin.finrank hint, htop, IntermediateField.finrank_top']
  apply Polynomial.map_injective ρ hinj
  rw [Polynomial.map_zero]
  by_contra hNonzero
  have h1 := minpoly.degree_le_of_ne_zero k⟮t⟯ x hNonzero (by rw [heval, h0])
  have h2 := Polynomial.natDegree_le_natDegree h1
  have h3 : (r.map ρ).natDegree ≤ r.natDegree := Polynomial.natDegree_map_le
  omega

lemma constantSubring (t x : K) (f : k[X][X]) (hMon : f.Monic) (hfNeZero2 : aevalAeval t x f = 0) (hf1 : f ≠ 1)
    (hLow4 : ∀ r : k[X][X], r.natDegree < f.natDegree → aevalAeval t x r = 0 → r = 0)
    (e : k[X][X]) (he : aevalAeval t x e = 0) : ∃ q, e = f * q := by
  refine ⟨e /ₘ f, ?_⟩
  have hsum := modByMonic_add_div e f
  have hm : e %ₘ f = 0 := by
    refine hLow4 _ (natDegree_modByMonic_lt e hMon hf1) ?_
    have h := congrArg (aevalAeval t x) hsum
    rwa [map_add, map_mul, he, hfNeZero2, zero_mul, add_zero] at h
  rw [hm, zero_add] at hsum
  exact hsum.symm

end jacobian_criterion_proof

namespace jacobian_criterion_proof

open Polynomial Polynomial.Bivariate IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K]

lemma contDiff_mollify [PerfectField k] (t x : K) (W : ValuationSubring K) (f : k[X][X])
    (hW : ∀ c : k, algebraMap k K c ∈ W) (ht : t ∈ W) (hx : x ∈ W)
    (hfNeZero2 : aevalAeval t x f = 0)
    (hKer : ∀ e, aevalAeval t x e = 0 → ∃ q, e = f * q)
    (hloc : ∀ y ∈ W, ∃ u ∈ Algebra.adjoin k ({t, x} : Set K), W.valuation u = 1 ∧
      u * y ∈ Algebra.adjoin k ({t, x} : Set K))
    [IsDiscreteValuationRing W]
    (hball : ∀ τ : K, (∀ g, g ∈ forall_mem_countable k W τ ↔ W.valuation g ≤ W.valuation τ) ∧
      (τ ≠ 0 → FiniteDimensional k (ArithmeticCore.SmoothCurveData.Quot (forall_mem_countable k W 1) (forall_mem_countable k W τ))))
    (hF : W.valuation (aevalAeval t x (derivative f)) < 1)
    (hG : W.valuation (aevalAeval t x (innerDerivative3 f)) < 1) : False := by
  classical
  set φ := aevalAeval (R := k) t x with hφ
  have hPhiMem10 : ∀ g, φ g ∈ W := fun g => mem_of_mem_adjoin_pair t x W hW ht hx _ (aevalAeval_mem_adjoin2 t x g)
  let phiRestrict2 : k[X][X] →+* W := φ.toRingHom.codRestrict W.toSubring (fun g => hPhiMem10 g)
  let ψ : k[X][X] →+* IsLocalRing.ResidueField W := (IsLocalRing.residue W).comp phiRestrict2
  have hPsiNonneg : ∀ g, ψ g = 0 ↔ W.valuation (φ g) < 1 := by
    intro g
    exact (IsLocalRing.residue_eq_zero_iff _).trans (W.valuation_lt_one_iff _)
  let δ : IsLocalRing.ResidueField W → IsLocalRing.ResidueField W → k[X][X] →
      IsLocalRing.ResidueField W := fun α β g => α * ψ (innerDerivative3 g) + β * ψ (derivative g)
  have hDeltaLeibniz : ∀ α β a b, δ α β (a * b) = ψ a * δ α β b + ψ b * δ α β a := by
    intro α β a b
    simp only [δ, innerDerivative_mul, derivative_mul, map_add, map_mul]
    ring
  have hDeltaSub : ∀ α β a b, δ α β (a - b) = δ α β a - δ α β b := by
    intro α β a b
    simp only [δ, innerDerivative3, map_sub]
    ring
  have hDeltaAeval : ∀ α β g (p : k[X]), δ α β (aeval g p) = ψ (aeval g (derivative p)) * δ α β g := by
    intro α β g p
    simp only [δ, innerDerivative_aeval, derivative_aeval_chain, map_mul]
    ring
  have hDeltaAux16 : ∀ α β, δ α β f = 0 := by
    intro α β
    simp only [δ]
    rw [(hPsiNonneg _).2 hG, (hPsiNonneg _).2 hF]
    ring
  have hScaleAux25 : ψ f = 0 := (hPsiNonneg f).2 (by rw [hfNeZero2, map_zero]; exact zero_lt_one)
  have hKerPhiDelta : ∀ α β e, φ e = 0 → δ α β e = 0 := by
    intro α β e he
    obtain ⟨q, rfl⟩ := hKer e he
    rw [hDeltaLeibniz, hDeltaAux16, hScaleAux25]
    ring
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible W
  obtain ⟨u, hu, huv, hUniformizerMulMem⟩ := hloc (ϖ : K) ϖ.2
  obtain ⟨π, hπ⟩ := exists_bivariate_preimage t x _ hUniformizerMulMem
  have hMemW3 : u ∈ W := mem_of_mem_adjoin_pair t x W hW ht hx u hu
  have huUnit : IsUnit (⟨u, hMemW3⟩ : W) := (W.valuation_eq_one_iff _).2 huv
  have hPiIrreducible : Irreducible (phiRestrict2 π) := by
    have : phiRestrict2 π = ⟨u, hMemW3⟩ * ϖ := Subtype.ext hπ
    rw [this]
    exact (irreducible_isUnit_mul huUnit).2 hϖ
  have hPsi4 : ψ π = 0 :=
    (IsLocalRing.residue_eq_zero_iff _).2 ((IsLocalRing.mem_maximalIdeal _).2 hPiIrreducible.not_isUnit)
  have hDeltaProp : ∀ α β, δ α β π = 0 → ∀ e, ψ e = 0 → δ α β e = 0 := by
    intro α β hPiNeZero e he
    have hmem : phiRestrict2 e ∈ IsLocalRing.maximalIdeal W := (IsLocalRing.residue_eq_zero_iff _).1 he
    rw [hPiIrreducible.maximalIdeal_eq, Ideal.mem_span_singleton'] at hmem
    obtain ⟨w, hw⟩ := hmem
    obtain ⟨v, hWitness, hVEq, hvw⟩ := hloc (w : K) w.2
    obtain ⟨ũ, huTilde⟩ := exists_bivariate_preimage t x v hWitness
    obtain ⟨ã, haTilde⟩ := exists_bivariate_preimage t x _ hvw
    have hMapSubZero : φ (ũ * e - π * ã) = 0 := by
      have hw' : (w : K) * φ π = φ e := congrArg Subtype.val hw
      rw [map_sub, map_mul, map_mul, huTilde, haTilde, ← hw']
      ring
    have h1 := hKerPhiDelta α β _ hMapSubZero
    rw [hDeltaSub, hDeltaLeibniz, hDeltaLeibniz, he, hPsi4, hPiNeZero] at h1
    have hNonzero : ψ ũ ≠ 0 := by
      refine (IsLocalRing.residue_ne_zero_iff_isUnit _).2 ((W.valuation_eq_one_iff _).2 ?_)
      show W.valuation (φ ũ) = 1
      rw [huTilde]
      exact hVEq
    have h2 : ψ ũ * δ α β e = 0 := by
      rw [← h1]
      ring
    exact (mul_eq_zero.1 h2).resolve_left hNonzero
  let _ : Algebra k (IsLocalRing.ResidueField W) := (ψ.comp (algebraMap k k[X][X])).toAlgebra
  have hPsiAeval : ∀ g (p : k[X]), ψ (aeval g p) = aeval (ψ g) p := by
    intro g p
    rw [aeval_def, aeval_def, hom_eval₂]
    rfl
  have halg : ∀ g, IsAlgebraic k (ψ g) := by
    intro g
    set τ := φ π
    have hTauNonneg : τ ≠ 0 := fun h => hPiIrreducible.ne_zero (Subtype.ext h)
    have hτ1 : W.valuation τ < 1 := (hPsiNonneg π).1 hPsi4
    obtain ⟨hb1, -⟩ := hball 1
    obtain ⟨hVarWeight, hfd⟩ := hball τ
    have := hfd hTauNonneg
    have hmem : ∀ p : k[X], aeval (φ g) p ∈ forall_mem_countable k W 1 := by
      intro p
      rw [hb1, map_one, aeval_algHom_apply]
      exact (W.valuation_le_one_iff _).2 (hPhiMem10 _)
    let L : k[X] →ₗ[k] ArithmeticCore.SmoothCurveData.Quot (forall_mem_countable k W 1) (forall_mem_countable k W τ) :=
      ((forall_mem_countable k W τ).submoduleOf (forall_mem_countable k W 1)).mkQ ∘ₗ
        LinearMap.codRestrict (forall_mem_countable k W 1) (aeval (φ g)).toLinearMap hmem
    have hL : ¬ Function.Injective L := by
      intro hinj
      have := Module.Finite.of_injective L hinj
      have := Module.Finite.finite_basis (Polynomial.basisMonomials k)
      exact not_finite ℕ
    rw [injective_iff_map_eq_zero] at hL
    push Not at hL
    obtain ⟨p, hp, hp0⟩ := hL
    refine ⟨p, hp0, ?_⟩
    rw [← hPsiAeval, hPsiNonneg, ← aeval_algHom_apply]
    have hBounds2 : aeval (φ g) p ∈ forall_mem_countable k W τ :=
      (Submodule.Quotient.mk_eq_zero _ (x := (⟨aeval (φ g) p, hmem p⟩ : forall_mem_countable k W 1))).1 hp
    exact lt_of_le_of_lt ((hVarWeight _).1 hBounds2) hτ1
  have hsep : ∀ α β, δ α β π = 0 → ∀ g, δ α β g = 0 := by
    intro α β hPiNeZero g
    have hint := (halg g).isIntegral
    have hps : (minpoly k (ψ g)).Separable :=
      PerfectField.separable_of_irreducible (minpoly.irreducible hint)
    have hp0 : ψ (aeval g (minpoly k (ψ g))) = 0 := by
      rw [hPsiAeval]
      exact minpoly.aeval k _
    have h1 := hDeltaProp α β hPiNeZero _ hp0
    rw [hDeltaAeval, hPsiAeval] at h1
    exact (mul_eq_zero.1 h1).resolve_left (hps.aeval_derivative_ne_zero (minpoly.aeval k _))
  have hCX : ∀ α β, δ α β (C Polynomial.X) = α := by
    intro α β
    simp [δ, innerDerivative3, swap_X]
  have hX : ∀ α β, δ α β Polynomial.X = β := by
    intro α β
    simp [δ, innerDerivative3, swap_Y]
  have h1 : δ (ψ (derivative π)) (-ψ (innerDerivative3 π)) π = 0 := by
    simp only [δ]
    ring
  have hb : ψ (innerDerivative3 π) = 0 := by
    have := hsep _ _ h1 Polynomial.X
    rw [hX] at this
    exact neg_eq_zero.1 this
  have h2 : δ 1 0 π = 0 := by
    simp only [δ]
    rw [hb]
    ring
  have h3 := hsep 1 0 h2 (C Polynomial.X)
  rw [hCX] at h3
  exact one_ne_zero h3

end jacobian_criterion_proof

theorem jacobian_criterion_proof : LocalBoundsOfKernelData := by
  intro hPairs hPl k K _ _ _ _ hExt2 t x W f htSpec hW htMemW hxW hMon hDegEq22 hfNeZero2 hloc s
  classical
  obtain ⟨hfin, -, hbij⟩ := hPairs k K hExt2
  obtain ⟨-, -, -, hMinorSpec⟩ := hPl k K hExt2
  obtain ⟨hDVR, hball⟩ := hMinorSpec W hW
  have : FiniteDimensional (IntermediateField.adjoin k {t}) K := hfin t htSpec.1
  set F := Polynomial.aevalAeval t x (Polynomial.derivative f) with hFDef
  set G := Polynomial.aevalAeval t x (jacobian_criterion_proof.innerDerivative3 f) with hGEq2
  have hrel : F • KaehlerDifferential.D k K x + G • KaehlerDifferential.D k K t = 0 := by
    rw [← jacobian_criterion_proof.kaehler_D_aevalAeval, hfNeZero2, map_zero]
  have hDNe : KaehlerDifferential.D k K t ≠ 0 := by
    intro h
    have := (hbij t htSpec).1 (a₁ := 1) (a₂ := 0) (by simp [h])
    exact one_ne_zero this
  have hAAux4 := jacobian_criterion_proof.mem_of_mem_adjoin_pair t x W hW htMemW hxW
  have hPartition : F ∈ W := hAAux4 _ (jacobian_criterion_proof.aevalAeval_mem_adjoin2 t x _)
  have hGinW : G ∈ W := hAAux4 _ (jacobian_criterion_proof.aevalAeval_mem_adjoin2 t x _)
  have hf1 : f ≠ 1 := by
    rintro rfl
    simp at hfNeZero2
  have htop := jacobian_criterion_proof.adjoin_eq_top_of_local t x W hloc
  have hKer := jacobian_criterion_proof.constantSubring t x f hMon hfNeZero2 hf1
    (fun r hr h0 => jacobian_criterion_proof.low t x htSpec.1 htop r (hDegEq22 ▸ hr) h0)
  have hsmooth : W ≠ ⊤ → ¬ (W.valuation F < 1 ∧ W.valuation G < 1) := by
    rintro hNonzero ⟨h1, h2⟩
    have := (hDVR hNonzero).1
    exact jacobian_criterion_proof.contDiff_mollify t x W f hW htMemW hxW hfNeZero2 hKer hloc hball h1 h2
  have hz : W.valuation (0 : K) < 1 := by
    rw [map_zero]
    exact zero_lt_one
  constructor
  · intro hs
    by_cases hWNeTop : W = ⊤
    · rw [hWNeTop]
      exact ValuationSubring.mem_top _
    have hF0 : F ≠ 0 := by
      intro hF0
      rw [hF0, zero_smul, zero_add, smul_eq_zero] at hrel
      rcases hrel with hGNonneg | hD
      · exact hsmooth hWNeTop ⟨hF0 ▸ hz, hGNonneg ▸ hz⟩
      · exact hDNe hD
    let ω := F⁻¹ • KaehlerDifferential.D k K t
    let N : Submodule k Ω[K⁄k] :=
      { carrier := {z | ∃ w ∈ W, z = w • ω}
        add_mem' := by
          rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
          exact ⟨a + b, add_mem ha hb, (add_smul _ _ _).symm⟩
        zero_mem' := ⟨0, zero_mem _, (zero_smul _ _).symm⟩
        smul_mem' := by
          rintro c _ ⟨a, ha, rfl⟩
          refine ⟨algebraMap k K c * a, mul_mem (hW c) ha, ?_⟩
          rw [← smul_smul, algebraMap_smul] }
    have hSubschemeNoetherian : ∀ w ∈ W, ∀ z ∈ N, w • z ∈ N := by
      rintro w hw _ ⟨a, ha, rfl⟩
      exact ⟨w * a, mul_mem hw ha, smul_smul _ _ _⟩
    have hDA : ∀ a ∈ Algebra.adjoin k ({t, x} : Set K), KaehlerDifferential.D k K a ∈ N := by
      intro a ha
      induction ha using Algebra.adjoin_induction with
      | mem y hy =>
        rcases hy with rfl | hy
        · refine ⟨F, hPartition, ?_⟩
          rw [smul_smul, mul_inv_cancel₀ hF0, one_smul]
        · rw [Set.mem_singleton_iff] at hy
          subst hy
          refine ⟨-G, neg_mem hGinW, ?_⟩
          have h1 : F • KaehlerDifferential.D k K y = -(G • KaehlerDifferential.D k K t) :=
            eq_neg_of_add_eq_zero_left hrel
          calc KaehlerDifferential.D k K y
              = F⁻¹ • (F • KaehlerDifferential.D k K y) := by
                rw [smul_smul, inv_mul_cancel₀ hF0, one_smul]
            _ = -G • ω := by
                rw [h1, smul_neg, smul_smul, neg_smul, smul_smul, mul_comm]
      | algebraMap c => exact ⟨0, zero_mem _, by simp⟩
      | add a b _ _ ha hb => simpa using N.add_mem ha hb
      | mul a b ha' hb' ha hb =>
        rw [Derivation.leibniz]
        exact N.add_mem (hSubschemeNoetherian a (hAAux4 a ha') _ hb) (hSubschemeNoetherian b (hAAux4 b hb') _ ha)
    have hOpenAux2 : ∀ u ∈ W, KaehlerDifferential.D k K u ∈ N := by
      intro u hu
      obtain ⟨a, ha, hav, hau⟩ := hloc u hu
      have ha0 : a ≠ 0 := by
        rintro rfl
        simp at hav
      have hai : a⁻¹ ∈ W := (W.valuation_le_one_iff _).1 (by rw [map_inv₀, hav, inv_one])
      have : KaehlerDifferential.D k K u = a⁻¹ • (KaehlerDifferential.D k K (a * u) -
          u • KaehlerDifferential.D k K a) := by
        rw [Derivation.leibniz, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ ha0, one_smul]
      rw [this]
      exact hSubschemeNoetherian _ hai _ (N.sub_mem (hDA _ hau) (hSubschemeNoetherian u hu _ (hDA a ha)))
    have hle : formsOn2 k (W : Set K) ≤ N := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨c, hc, u, hu, rfl⟩
      exact hSubschemeNoetherian c hc _ (hOpenAux2 u hu)
    obtain ⟨w, hw, hwAux3⟩ := hle hs
    have hSwap : s = w * F⁻¹ := (hbij t htSpec).1 (by simp only; rw [hwAux3, smul_smul])
    rw [hSwap, mul_assoc, inv_mul_cancel₀ hF0, mul_one]
    exact hw
  · intro hsF
    by_cases hWNeTop : W = ⊤
    · exact Submodule.subset_span ⟨s, by rw [hWNeTop]; exact ValuationSubring.mem_top _, t, htMemW, rfl⟩
    have hunit : ∀ z ∈ W, ¬ W.valuation z < 1 → z⁻¹ ∈ W ∧ z ≠ 0 := by
      intro z hz hlt
      have h1 : W.valuation z = 1 :=
        le_antisymm ((W.valuation_le_one_iff z).2 hz) (not_lt.1 hlt)
      refine ⟨(W.valuation_le_one_iff _).1 (by rw [map_inv₀, h1, inv_one]), ?_⟩
      rintro rfl
      simp at h1
    by_cases hFAux5 : W.valuation F < 1
    · obtain ⟨hIntegrable, hGNonneg⟩ := hunit G hGinW (fun h => hsmooth hWNeTop ⟨hFAux5, h⟩)
      have h1 : G • KaehlerDifferential.D k K t = -(F • KaehlerDifferential.D k K x) :=
        eq_neg_of_add_eq_zero_right hrel
      refine Submodule.subset_span ⟨-(s * F * G⁻¹), neg_mem (mul_mem hsF hIntegrable), x, hxW, ?_⟩
      calc s • KaehlerDifferential.D k K t
          = (s * G⁻¹) • (G • KaehlerDifferential.D k K t) := by
            rw [smul_smul, mul_assoc, inv_mul_cancel₀ hGNonneg, mul_one]
        _ = _ := by
            rw [h1, smul_neg, smul_smul, neg_smul]
            congr 2
            ring
    · obtain ⟨hFi, hF0⟩ := hunit F hPartition hFAux5
      refine Submodule.subset_span ⟨s * F * F⁻¹, mul_mem hsF hFi, t, htMemW, ?_⟩
      rw [mul_assoc, mul_inv_cancel₀ hF0, mul_one]

end ArithmeticCore.SmoothCurveData
