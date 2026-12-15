/- Reading edition
Extends differentiation to the rational function field and clears denominators in a
generic ideal identity to show that only finitely many rational fibers are singular.
-/

module

public import P.Arithmetic.R.RationalPolynomialBijectionReductions

@[expose] public section

noncomputable section

namespace ArithmeticCore.Deduction2.RationalValues2

open Polynomial
open scoped Differential

namespace FiniteSingularFibers

abbrev RationalFunctionField5 : Type := FractionRing ℚ[X]

def polynomialJetHom : ℚ[X] →+* TrivSqZeroExt RationalFunctionField5 RationalFunctionField5 where
  toFun p := TrivSqZeroExt.inl (algebraMap ℚ[X] RationalFunctionField5 p) +
    TrivSqZeroExt.inr (algebraMap ℚ[X] RationalFunctionField5 (derivative p))
  map_one' := TrivSqZeroExt.ext (by simp) (by simp)
  map_mul' p q := TrivSqZeroExt.ext
    (by simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
      TrivSqZeroExt.fst_inr, add_zero, map_mul])
    (by simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
      add_zero, zero_add, derivative_mul, map_add, map_mul, smul_eq_mul,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]; ring)
  map_zero' := TrivSqZeroExt.ext (by simp) (by simp)
  map_add' p q := TrivSqZeroExt.ext
    (by simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, map_add,
      add_zero])
    (by simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
      map_add, zero_add])

theorem polynomialJetHom_fst (p : ℚ[X]) : (polynomialJetHom p).fst = algebraMap ℚ[X] RationalFunctionField5 p := by
  change (TrivSqZeroExt.inl _ + TrivSqZeroExt.inr _ : TrivSqZeroExt RationalFunctionField5 RationalFunctionField5).fst = _
  rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]

theorem polynomialJetHom_snd (p : ℚ[X]) : (polynomialJetHom p).snd = algebraMap ℚ[X] RationalFunctionField5 (derivative p) := by
  change (TrivSqZeroExt.inl _ + TrivSqZeroExt.inr _ : TrivSqZeroExt RationalFunctionField5 RationalFunctionField5).snd = _
  rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]

theorem isUnit_polynomialJetHom (y : nonZeroDivisors ℚ[X]) : IsUnit (polynomialJetHom y) := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, polynomialJetHom_fst]
  exact (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors y.2).isUnit

def fractionJetHom : RationalFunctionField5 →+* TrivSqZeroExt RationalFunctionField5 RationalFunctionField5 := IsLocalization.lift isUnit_polynomialJetHom

theorem fractionJetHom_algebraMap (p : ℚ[X]) : fractionJetHom (algebraMap ℚ[X] RationalFunctionField5 p) = polynomialJetHom p :=
  IsLocalization.lift_eq _ p

theorem fractionJetHom_fst (z : RationalFunctionField5) : (fractionJetHom z).fst = z := by
  let fst : TrivSqZeroExt RationalFunctionField5 RationalFunctionField5 →+* RationalFunctionField5 :=
    { toFun := fun w => w.fst
      map_one' := rfl
      map_mul' := fun v w => TrivSqZeroExt.fst_mul v w
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have h : fst.comp fractionJetHom = RingHom.id _ :=
    IsLocalization.ringHom_ext (nonZeroDivisors ℚ[X]) (RingHom.ext fun p => by
      change (fractionJetHom (algebraMap ℚ[X] RationalFunctionField5 p)).fst = algebraMap ℚ[X] RationalFunctionField5 p
      rw [fractionJetHom_algebraMap, polynomialJetHom_fst])
  exact RingHom.congr_fun h z

@[instance_reducible]
def fractionDifferential : Differential RationalFunctionField5 :=
  letI : Algebra ℤ RationalFunctionField5 := Ring.toIntAlgebra RationalFunctionField5
  { deriv :=
    { toFun := fun z => (fractionJetHom z).snd
      map_add' := fun a b => by simp
      map_smul' := fun n z => by
        simp [Algebra.smul_def, TrivSqZeroExt.snd_mul, fractionJetHom_fst]
      map_one_eq_zero' := by simp
      leibniz' := fun a b => by
        change (fractionJetHom (a * b)).snd = a * (fractionJetHom b).snd + b * (fractionJetHom a).snd
        rw [map_mul, TrivSqZeroExt.snd_mul, fractionJetHom_fst, fractionJetHom_fst, smul_eq_mul,
          MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
        ring } }

theorem deriv_algebraMap2 (p : ℚ[X]) :
    fractionDifferential.deriv (algebraMap ℚ[X] RationalFunctionField5 p) = algebraMap ℚ[X] RationalFunctionField5 (derivative p) := by
  change (fractionJetHom (algebraMap ℚ[X] RationalFunctionField5 p)).snd = _
  rw [fractionJetHom_algebraMap, polynomialJetHom_snd]

def genericParameter : RationalFunctionField5 := algebraMap ℚ[X] RationalFunctionField5 X

theorem deriv_genericParameter : fractionDifferential.deriv genericParameter = 1 := by
  rw [genericParameter, deriv_algebraMap2, derivative_X, map_one]

theorem fractionDeriv_rat_eq_zero (q : ℚ) : fractionDifferential.deriv (algebraMap ℚ RationalFunctionField5 q) = 0 := by
  rw [RingHom.congr_fun (RingHom.ext_rat (algebraMap ℚ RationalFunctionField5) ((algebraMap ℚ[X] RationalFunctionField5).comp C)) q,
    RingHom.comp_apply, deriv_algebraMap2, derivative_C, map_zero]

def toRatDerivation {K : Type*} [CommRing K] [Algebra ℚ K] (D : Derivation ℤ K K)
    (hD : ∀ q : ℚ, D (algebraMap ℚ K q) = 0) : Derivation ℚ K K :=
  Derivation.mk'
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun q z => by simp [Algebra.smul_def, D.leibniz, hD] }
    fun a b => D.leibniz a b

theorem ratDerivationOfVanishing_apply {K : Type*} [CommRing K] [Algebra ℚ K] (D : Derivation ℤ K K)
    (hD : ∀ q : ℚ, D (algebraMap ℚ K q) = 0) (z : K) : toRatDerivation D hD z = D z := rfl

theorem coeff_partial_x (g : BivariateRatPolynomial) (n : ℕ) : (partialX g).coeff n = derivative (g.coeff n) := by
  classical
  simp only [partialX, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
  split_ifs with h
  · rfl
  · simp [not_not.mp h]

theorem partialX_add2 (g h : BivariateRatPolynomial) : partialX (g + h) = partialX g + partialX h := by
  ext1 n; simp [coeff_partial_x]

theorem partialX_sub2 (g h : BivariateRatPolynomial) : partialX (g - h) = partialX g - partialX h := by
  ext1 n; simp [coeff_partial_x]

theorem partialX_monomial2 (n : ℕ) (p : ℚ[X]) : partialX (monomial n p) = monomial n (derivative p) := by
  ext1 m; simp only [coeff_partial_x, coeff_monomial]; split_ifs <;> simp

theorem partialX_rat_constant (a : ℚ) : partialX (C (C a)) = 0 := by
  ext1 n; simp only [coeff_partial_x, coeff_C]; split_ifs <;> simp

theorem derivation_aevalAeval2 {K : Type*} [CommRing K] [Algebra ℚ K] (D : Derivation ℚ K K)
    (x y : K) (g : BivariateRatPolynomial) :
    D (aevalAeval x y g) = aevalAeval x y (partialX g) * D x + aevalAeval x y (derivative g) * D y := by
  have mono : ∀ (m : ℕ) (q : ℚ[X]), aevalAeval x y (monomial m q) = aeval x q * y ^ m := by
    intro m q; simp
  induction g using Polynomial.induction_on' with
  | add g h hg hh => simp only [map_add, partialX_add2, hg, hh]; ring
  | monomial n p =>
    rw [partialX_monomial2, derivative_monomial, mono, mono, mono, D.leibniz, D.leibniz_pow, D.map_aeval]
    simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
    ring

def extendToRationalFunctions (g : BivariateRatPolynomial) : RationalFunctionField5[X][X] := g.map (mapRingHom (algebraMap ℚ RationalFunctionField5))

theorem map_extendToRationalFunctions {K : Type*} [CommRing K] [Algebra ℚ K] (φ : RationalFunctionField5[X][X] →+* K) (g : BivariateRatPolynomial) :
    φ (extendToRationalFunctions g) = aevalAeval (φ (C X)) (φ X) g := by
  set F := φ.comp (mapRingHom (mapRingHom (algebraMap ℚ RationalFunctionField5)))
  set G := (aevalAeval (R := ℚ) (φ (C X)) (φ X)).toRingHom
  have h₀ : (F.comp C).comp C = (G.comp C).comp C := RingHom.ext_rat _ _
  have h₁ : F.comp C = G.comp C :=
    Polynomial.ringHom_ext (fun c => RingHom.congr_fun h₀ c) (by simp [F, G])
  have h₂ : F = G := Polynomial.ringHom_ext (fun p => RingHom.congr_fun h₁ p) (by simp [F, G])
  exact RingHom.congr_fun h₂ g

theorem generic_fiber_jacobian_ideal_eq_top (f : BivariateRatPolynomial) :
    Ideal.span {extendToRationalFunctions (partialX f), extendToRationalFunctions (derivative f), extendToRationalFunctions f - C (C genericParameter)} = ⊤ := by
  by_contra hI
  obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal _ hI
  let : Field (RationalFunctionField5[X][X] ⧸ m) := Ideal.Quotient.field m
  have : Algebra.FiniteType RationalFunctionField5 (RationalFunctionField5[X][X] ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ RationalFunctionField5 m)
      (Ideal.Quotient.mkₐ_surjective RationalFunctionField5 m)
  have : FiniteDimensional RationalFunctionField5 (RationalFunctionField5[X][X] ⧸ m) :=
    finite_of_finite_type_of_isJacobsonRing RationalFunctionField5 _
  let : Differential RationalFunctionField5 := fractionDifferential
  let := Differential.differentialFiniteDimensional RationalFunctionField5 (RationalFunctionField5[X][X] ⧸ m)
  have := Differential.differentialAlgebraFiniteDimensional (F := RationalFunctionField5) (K := RationalFunctionField5[X][X] ⧸ m)
  have hL : ∀ l : RationalFunctionField5, (algebraMap RationalFunctionField5 (RationalFunctionField5[X][X] ⧸ m) l)′ = algebraMap RationalFunctionField5 _ l′ :=
    fun l => DifferentialAlgebra.deriv_algebraMap l
  have hQ : ∀ q : ℚ, (algebraMap ℚ (RationalFunctionField5[X][X] ⧸ m) q)′ = 0 := by
    intro q
    rw [show algebraMap ℚ (RationalFunctionField5[X][X] ⧸ m) q = algebraMap RationalFunctionField5 _ (algebraMap ℚ RationalFunctionField5 q) from
      RingHom.congr_fun (RingHom.ext_rat _ ((algebraMap RationalFunctionField5 _).comp (algebraMap ℚ RationalFunctionField5))) q,
      hL, fractionDeriv_rat_eq_zero, map_zero]
  have mem : ∀ g ∈ ({extendToRationalFunctions (partialX f), extendToRationalFunctions (derivative f), extendToRationalFunctions f - C (C genericParameter)} : Set _),
      Ideal.Quotient.mk m g = 0 :=
    fun g hg => Ideal.Quotient.eq_zero_iff_mem.mpr (hIm (Ideal.subset_span hg))
  have h1 := mem _ (Set.mem_insert _ _)
  have h2 := mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have h3 := mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
  rw [map_sub, sub_eq_zero] at h3
  have key := derivation_aevalAeval2 (toRatDerivation _ hQ) (Ideal.Quotient.mk m (C X))
    (Ideal.Quotient.mk m X) f
  rw [← map_extendToRationalFunctions, ← map_extendToRationalFunctions, ← map_extendToRationalFunctions, h1, h2, h3] at key
  have ht : Ideal.Quotient.mk m (C (C genericParameter)) = algebraMap RationalFunctionField5 _ genericParameter := rfl
  rw [ht, ratDerivationOfVanishing_apply] at key
  rw [hL, deriv_genericParameter, map_one] at key
  simp at key

def extendByZero10 (g : BivariateRatPolynomial) : ℚ[X][X][X] := g.map (mapRingHom C)

section
attribute [local instance] Polynomial.algebra

theorem exists_nonzero_parameter_in_span (f : BivariateRatPolynomial) : ∃ w : ℚ[X], w ≠ 0 ∧
    C (C w) ∈ Ideal.span {extendByZero10 (partialX f), extendByZero10 (derivative f), extendByZero10 f - C (C X)} := by
  have : IsLocalization ((nonZeroDivisors ℚ[X]).map C) RationalFunctionField5[X] := Polynomial.isLocalization _ _
  have : IsLocalization (((nonZeroDivisors ℚ[X]).map C).map C) RationalFunctionField5[X][X] :=
    Polynomial.isLocalization _ _
  have hMapEq12 : ∀ g, algebraMap ℚ[X][X][X] RationalFunctionField5[X][X] (extendByZero10 g) = extendToRationalFunctions g := by
    intro g
    rw [Polynomial.algebraMap_def, Polynomial.algebraMap_def, coe_mapRingHom, extendByZero10, extendToRationalFunctions,
      Polynomial.map_map, mapRingHom_comp, RingHom.ext_rat ((algebraMap ℚ[X] RationalFunctionField5).comp C)]
  have hX : algebraMap ℚ[X][X][X] RationalFunctionField5[X][X] (C (C X)) = C (C genericParameter) := by
    simp [Polynomial.algebraMap_def, genericParameter]
  have htop : Ideal.map (algebraMap ℚ[X][X][X] RationalFunctionField5[X][X])
      (Ideal.span {extendByZero10 (partialX f), extendByZero10 (derivative f), extendByZero10 f - C (C X)}) = ⊤ := by
    rw [Ideal.map_span, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton, hMapEq12, hMapEq12,
      map_sub, hMapEq12, hX]
    exact generic_fiber_jacobian_ideal_eq_top f
  have h1 : (1 : RationalFunctionField5[X][X]) ∈ Ideal.map (algebraMap ℚ[X][X][X] RationalFunctionField5[X][X])
      (Ideal.span {extendByZero10 (partialX f), extendByZero10 (derivative f), extendByZero10 f - C (C X)}) := by
    rw [htop]; exact Submodule.mem_top
  obtain ⟨⟨⟨j, hj⟩, ⟨s, hs⟩⟩, h⟩ := (IsLocalization.mem_map_algebraMap_iff
    (((nonZeroDivisors ℚ[X]).map C).map C) RationalFunctionField5[X][X]).mp h1
  have inj : Function.Injective (algebraMap ℚ[X][X][X] RationalFunctionField5[X][X]) := by
    rw [Polynomial.algebraMap_def, Polynomial.algebraMap_def, coe_mapRingHom]
    exact map_injective _ (by
      rw [coe_mapRingHom]; exact map_injective _ (IsFractionRing.injective ℚ[X] RationalFunctionField5))
  rw [one_mul] at h
  obtain ⟨s', hs', rfl⟩ := Submonoid.mem_map.mp hs
  obtain ⟨w, hw, rfl⟩ := Submonoid.mem_map.mp hs'
  refine ⟨w, nonZeroDivisors.ne_zero hw, ?_⟩
  have hsj : C (C w) = j := inj h
  rw [hsj]
  exact hj

end

end FiniteSingularFibers

open FiniteSingularFibers in
theorem finite_singular_fibers : FiniteSingularFibers := by
  intro f
  obtain ⟨w, hw, hmem⟩ := exists_nonzero_parameter_in_span f
  refine (Polynomial.finite_setOfPred_isRoot hw).subset fun a ha => ?_
  by_contra hRoot5
  apply ha
  obtain ⟨p, z, hz, hsum⟩ := Ideal.mem_span_insert.mp hmem
  obtain ⟨q, z', hz', rfl⟩ := Ideal.mem_span_insert.mp hz
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz'
  let σ : ℚ[X][X][X] →+* BivariateRatPolynomial := mapRingHom (mapRingHom (evalRingHom a))
  have h0 : (evalRingHom a).comp C = RingHom.id ℚ := RingHom.ext_rat _ _
  have hσ : ∀ g : BivariateRatPolynomial, σ (extendByZero10 g) = g := by
    intro g
    rw [extendByZero10, RingHom.coe_mk]
    simp [Polynomial.map_map, mapRingHom_comp, h0]
  have hSigmaX2 : σ (C (C X)) = C (C a) := by simp [σ]
  have hSigmaW : σ (C (C w)) = C (C (w.eval a)) := by simp [σ]
  have e := congrArg σ hsum
  rw [map_add, map_add, map_mul, map_mul, map_mul, map_sub, hσ, hσ, hσ, hSigmaX2, hSigmaW] at e
  have hNonzero : w.eval a ≠ 0 := hRoot5
  refine ⟨C (C (w.eval a)⁻¹) * σ p, C (C (w.eval a)⁻¹) * σ q, C (C (w.eval a)⁻¹) * σ r, ?_⟩
  rw [partialX_sub2, partialX_rat_constant, sub_zero, derivative_sub, derivative_C, sub_zero]
  calc _ = C (C (w.eval a)⁻¹) * (σ p * partialX f + (σ q * derivative f + σ r * (f - C (C a)))) := by
          ring
    _ = 1 := by rw [← e, ← map_mul, ← map_mul, inv_mul_cancel₀ hNonzero, map_one, map_one]

end ArithmeticCore.Deduction2.RationalValues2
