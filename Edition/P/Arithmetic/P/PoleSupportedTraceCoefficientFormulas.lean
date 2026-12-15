/- Reading edition
Defines functions supported at poles of a parameter and computes their functional values
from polynomial traces and remainders modulo monic denominators.
-/

module
public import P.Arithmetic.A.AdelicResidueSumPairing
public import P.AdditionalResults.P.PlaceSumsOverSimpleFieldFibers
public import P.Arithmetic.R.RationalDifferentialResidueAtInfinity

@[expose] public section

noncomputable section

open coordinateData.V FunctionFields Polynomial IntermediateField
open scoped WithZero Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [hasGraphSizeBound k F]

open Classical in
def archChart (t f : F) : Place2 k F → F := fun P => if P.1 t ≤ 1 then 0 else f

theorem pole_supported_function_mem (t f : F) : (archChart t f : Place2 k F → F) ∈ adeleSpace k F := by
  refine adeles_mem_of_finite_bad ?_
  rcases eq_or_ne t 0 with rfl | ht
  · exact Set.finite_empty.subset fun P hP => hP (by simp [archChart])
  · exact (finite_valuation_ne_one3 (k := k) ht).subset fun P hP h1 => hP (by simp [archChart, h1])

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
theorem smul_pole_supported_function (h t f : F) : h • (archChart t f : Place2 k F → F) = archChart t (h * f) := by
  funext P
  by_cases hP : P.1 t ≤ 1 <;> simp [archChart, hP]

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
theorem pole_supported_function_pow (t f : F) {n : ℕ} (hn : n ≠ 0) :
    (archChart t f : Place2 k F → F) ^ n = archChart t (f ^ n) := by
  funext P
  by_cases hP : P.1 t ≤ 1 <;> simp [archChart, hP, hn]

theorem pole_functional_eq_neg_remainder_coeff {t : F} (ht : IsSeparatingElement k t) {f : F} {N B : k[X]}
    (hB : B.Monic) (hf : Algebra.trace k⟮t⟯ F f =
      aeval (AdjoinSimple.gen k t) N / aeval (AdjoinSimple.gen k t) B) :
    residueSum k t (archChart t f) = -(N %ₘ B).coeff (B.natDegree - 1) := by
  classical
  let _ : hasGraphSizeBound k k⟮t⟯ := functionField_adjoin_simple ht
  set ξ := AdjoinSimple.gen k t with hξ
  have top : k⟮ξ⟯ = ⊤ := (lift_inj _ _).1 (by rw [lift_adjoin_simple, lift_top]; rfl)
  obtain ⟨e, e1, e2⟩ := exists_equiv_places_of_generator top
  have pole : ∀ b : Place2 k k⟮t⟯, ¬ b.1 ξ ≤ 1 ↔ b = e none := by
    intro b
    obtain ⟨o, rfl⟩ := e.surjective b
    cases o with
    | none => simp only [iff_true]; rw [← Place2.order_nonneg_iff_valuation_le_one2, e1]; omega
    | some a =>
      have hNonzero : e (some a) ≠ e none := by simp
      have h0 := congrArg (fun D : Divisor3 k k⟮t⟯ => D (e (some a))) (e2 0)
      simp [principal_divisor_apply] at h0
      simp only [hNonzero, iff_false, not_not]
      rw [← Place2.order_nonneg_iff_valuation_le_one2, h0, Finsupp.single_apply]
      split_ifs <;> omega
  have hOver : ∀ Q : Place2 k F, (placeRestriction t).upper_companion Q = e none ↔ ¬ Q.1 t ≤ 1 := by
    intro Q
    rw [← pole, ← (over_induced_place (placeRestriction t) Q ξ)]
    rfl
  have hsum := finsum_residue_over_place_eq ht f (e none)
  rw [hf, residue_div_eq_neg_remainder_coeff (gen_isSeparating ht) e1 N hB] at hsum
  rw [← hsum, residueSum]
  refine finsum_congr fun Q => ?_
  rw [finsum_eq_if, archChart]
  by_cases h : Q.1 t ≤ 1
  · have h' : ¬ (placeRestriction t).upper_companion Q = e none := fun e => (hOver Q).1 e h
    simp only [h, h', ↓reduceIte]
    simpa using residue_algebraMap_mul ht Q 0 0
  · simp only [h, (hOver Q).2 h, ↓reduceIte]

theorem pole_functional_eq_neg_trace_coeff {x t : F} (hx : IsSeparatingElement k x) (ht : IsSeparatingElement k t) {f : F} {Q : k[X]}
    (hf : Algebra.trace k⟮t⟯ F f = aeval (AdjoinSimple.gen k t) Q) (n : ℕ) :
    residueSum k x (archChart t (f * (t ^ (n + 1))⁻¹ * derivativeWrt k x t)) = -Q.coeff n := by
  have e1 : (archChart t (f * (t ^ (n + 1))⁻¹ * derivativeWrt k x t) : Place2 k F → F) =
      derivativeWrt k x t • (archChart t (f * (t ^ (n + 1))⁻¹) : Place2 k F → F) := by
    rw [smul_pole_supported_function, mul_comm (derivativeWrt k x t)]
  rw [e1, ← residueSum_change_parameter hx ht]
  have hB : ((X : k[X]) ^ (n + 1)).Monic := monic_X_pow _
  have tr : Algebra.trace k⟮t⟯ F (f * (t ^ (n + 1))⁻¹) =
      aeval (AdjoinSimple.gen k t) Q / aeval (AdjoinSimple.gen k t) ((X : k[X]) ^ (n + 1)) := by
    have h1 : (t ^ (n + 1))⁻¹ = algebraMap k⟮t⟯ F ((AdjoinSimple.gen k t ^ (n + 1))⁻¹) := by
      rw [map_inv₀, map_pow, AdjoinSimple.algebraMap_gen]
    rw [h1, mul_comm, ← Algebra.smul_def, LinearMap.map_smul, hf, smul_eq_mul, aeval_X_pow,
      div_eq_inv_mul]
  rw [pole_functional_eq_neg_remainder_coeff ht hB tr, natDegree_X_pow, Nat.add_sub_cancel]
  congr 1
  conv_rhs => rw [← modByMonic_add_div Q ((X : k[X]) ^ (n + 1))]
  rw [coeff_add, coeff_X_pow_mul']
  simp

end ArithmeticCore.FrobeniusProjectiveFiltration
