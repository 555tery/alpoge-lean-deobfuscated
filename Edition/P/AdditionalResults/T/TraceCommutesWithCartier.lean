/- Reading edition
Proves that the field trace down to a rational subfield commutes with the Cartier
operator, using that trace commutes with p-th powers in separable extensions of
characteristic p.
-/

module
public import P.AdditionalResults.C.CartierOperatorProperties

@[expose] public section

noncomputable section

open coordinateData.V IntermediateField
open scoped WithZero

namespace FunctionFields

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [hasGraphSizeBound k F]

section SupportingLemmas3

variable (p : ℕ) [Fact p.Prime] [CharP F p]

omit [Fact p.Prime] [IsAlgClosed k] [hasGraphSizeBound k F] in
private theorem pBasisCoordinates_eq_of_unique {L : Type} [Field L] [CharP L p] {y h : L}
    {c : Fin p → L} (hu : ∃! c : Fin p → L, h = ∑ i : Fin p, c i ^ p * y ^ (i : ℕ))
    (hc : h = ∑ i : Fin p, c i ^ p * y ^ (i : ℕ)) : pBasisCoordinates p y h = c := by
  unfold pBasisCoordinates
  split_ifs
  exact hu.unique hu.exists.choose_spec hc

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
private theorem trace_pow_char2 {K L : Type} [Field K] [Field L] [Algebra K L]
    [Algebra.IsSeparable K L] [CharP K p] (a : L) :
    Algebra.trace K L (a ^ p) = Algebra.trace K L a ^ p := by
  by_cases hfin : FiniteDimensional K L
  · have : CharP (AlgebraicClosure K) p :=
      charP_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective p
    apply (algebraMap K (AlgebraicClosure K)).injective
    rw [trace_eq_sum_embeddings (E := AlgebraicClosure K), (algebraMap K _).map_pow,
      trace_eq_sum_embeddings (E := AlgebraicClosure K), sum_pow_char]
    simp_rw [map_pow]
  · have hb : ¬∃ s : Finset L, Nonempty (Module.Basis s K L) :=
      fun ⟨_, ⟨b⟩⟩ => hfin (Module.Basis.finiteDimensional_of_finite b)
    simp only [Algebra.trace_eq_zero_of_not_exists_basis K hb, LinearMap.zero_apply,
      zero_pow (Fact.out : p.Prime).ne_zero]

theorem trace_cartier_comm {x : F} (hx : IsSeparatingElement k x) [hasGraphSizeBound k k⟮x⟯] (w : k⟮x⟯)
    (hwK : IsSeparatingElement k w) (hIntegral35 : IsSeparatingElement k (w : F)) (h : F) :
    Algebra.trace k⟮x⟯ F (cartierOperator p (w : F) h) = cartierOperator p w (Algebra.trace k⟮x⟯ F h) := by
  have := hx.2
  have : CharP k⟮x⟯ p := (algebraMap k⟮x⟯ F).charP (algebraMap k⟮x⟯ F).injective p
  obtain ⟨c, hc, -⟩ := existsUnique_pBasis_expansion p hIntegral35 h
  have hcx : pBasisCoordinates p (w : F) h = c :=
    pBasisCoordinates_eq_of_unique p (existsUnique_pBasis_expansion p hIntegral35 h) hc
  have hTraceSum : Algebra.trace k⟮x⟯ F h = ∑ i : Fin p, Algebra.trace k⟮x⟯ F (c i) ^ p * w ^ (i : ℕ) := by
    conv_lhs => rw [hc]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hxi : (w : F) ^ (i : ℕ) = algebraMap k⟮x⟯ F (w ^ (i : ℕ)) := by
      rw [map_pow]
      rfl
    rw [hxi, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, trace_pow_char2, mul_comm]
  have hu := existsUnique_pBasis_expansion p hwK (Algebra.trace k⟮x⟯ F h)
  unfold cartierOperator
  rw [pBasisCoordinates_eq_of_unique p hu hTraceSum, hcx]

end SupportingLemmas3

end FunctionFields
