/- Reading edition
Combines partial fractions, algebraic residue approximations and closure under finite sums
to derive the vertical logarithmic Jacobian expansion from a Bézout identity.
-/

module
public import P.Arithmetic.R.RationalPolynomialBijectionReductions

@[expose] public section

namespace ArithmeticCore.Deduction2.RationalValues2
namespace VerticalExpansionReduction
open Polynomial

variable {M : Type} [Field M] [CharZero M]

theorem aeval_aeval_eq_eval_map2 {A : Type} [CommRing A] [Algebra ℚ A] (u v : A) (F : BivariateRatPolynomial) :
    aevalAeval u v F = (F.map (aeval (R := ℚ) u).toRingHom).eval v := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.map_add, eval_add, hp, hq]
  | monomial n c => simp

theorem map_aeval_aeval3 {A B : Type} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]
    (f : A →ₐ[ℚ] B) (u v : A) (F : BivariateRatPolynomial) : f (aevalAeval u v F) = aevalAeval (f u) (f v) F := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n c => simp [Polynomial.aeval_algHom_apply]

theorem derivation_eq_zero (D : Derivation ℚ M M) {b : M} (hb : IsAlgebraic ℚ b) : D b = 0 := by
  have hi := hb.isIntegral
  have hsep : (minpoly ℚ b).Separable := (minpoly.irreducible hi).separable
  have h := D.map_aeval (minpoly ℚ b) b
  rw [minpoly.aeval, map_zero] at h
  exact (smul_eq_zero.mp h.symm).resolve_left (hsep.aeval_derivative_ne_zero (minpoly.aeval ℚ b))

theorem coeff_partial_x (F : BivariateRatPolynomial) (n : ℕ) : (partialX F).coeff n = derivative (F.coeff n) := by
  rw [partialX, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · simp [notMem_support_iff.mp h]

theorem partial_x_add3 (F G : BivariateRatPolynomial) : partialX (F + G) = partialX F + partialX G := by
  ext1 n; simp [coeff_partial_x]

theorem partial_x_monomial2 (n : ℕ) (c : ℚ[X]) : partialX (monomial n c) = monomial n (derivative c) := by
  ext1 m; simp only [coeff_partial_x, coeff_monomial]; split_ifs <;> simp

theorem derivation_aeval_aeval3 (D : Derivation ℚ M M) (u v : M) (F : BivariateRatPolynomial) :
    D (aevalAeval u v F) = aevalAeval u v (partialX F) * D u + aevalAeval u v (derivative F) * D v := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, partial_x_add3, hp, hq]; ring
  | monomial n c =>
    rw [partial_x_monomial2, aeval_aeval_eq_eval_map2, aeval_aeval_eq_eval_map2, aeval_aeval_eq_eval_map2]
    simp [derivative_monomial, D.leibniz, D.leibniz_pow, D.map_aeval]
    ring

theorem root_mem_valuation_subring_of_monic {O : ValuationSubring M} {g : M[X]} (hm : g.Monic) (hc : ∀ n, g.coeff n ∈ O)
    {z : M} (hz : g.eval z = 0) : z ∈ O := by
  by_cases hn : g.natDegree = 0
  · rw [hm.natDegree_eq_zero.mp hn, eval_one] at hz
    exact absurd hz one_ne_zero
  rw [← O.valuation_le_one_iff]
  by_contra hf
  push Not at hf
  rw [eval_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, one_mul,
    add_eq_zero_iff_eq_neg] at hz
  apply_fun O.valuation at hz
  rw [Valuation.map_neg, map_pow] at hz
  refine ne_of_lt ?_ hz
  refine O.valuation.map_sum_lt (pow_ne_zero _ (hf.trans' zero_lt_one).ne') fun i hi => ?_
  rw [map_mul, map_pow]
  exact mul_lt_of_le_one_of_lt ((O.valuation_le_one_iff _).mpr (hc i))
    (pow_lt_pow_right₀ hf (Finset.mem_range.mp hi))


section Val
variable (O : ValuationSubring M)

omit [CharZero M] in
theorem valuation_mul_lt_one_of_mem_left {u w : M} (hu : u ∈ O) (hw : O.valuation w < 1) : O.valuation (u * w) < 1 := by
  rw [map_mul]
  exact mul_lt_of_le_one_of_lt ((O.valuation_le_one_iff _).mpr hu) hw

theorem valuation_ratCast_eq_one3 (hQ : ∀ q : ℚ, (q : M) ∈ O) {q : ℚ} (hq : q ≠ 0) : O.valuation (q : M) = 1 := by
  have hu : IsUnit (⟨q, hQ q⟩ : O) :=
    isUnit_iff_exists_inv.mpr ⟨(⟨(q⁻¹ : ℚ), hQ _⟩ : O), Subtype.ext (by simp [hq])⟩
  exact (O.valuation_eq_one_iff _).mp hu

def valuationRatSubalgebra2 (hQ : ∀ q : ℚ, (q : M) ∈ O) : Subalgebra ℚ M :=
  { O.toSubring with algebraMap_mem' := fun q => by simpa using hQ q }

theorem aeval_aeval_mem_valuation_subring (hQ : ∀ q : ℚ, (q : M) ∈ O) {u v : M} (hu : u ∈ O) (hWitness : v ∈ O) (F : BivariateRatPolynomial) :
    aevalAeval u v F ∈ O := by
  have h := map_aeval_aeval3 (valuationRatSubalgebra2 O hQ).val (⟨u, hu⟩ : valuationRatSubalgebra2 O hQ) ⟨v, hWitness⟩ F
  simp only [Subalgebra.coe_val] at h
  rw [← h]
  exact (aevalAeval (⟨u, hu⟩ : valuationRatSubalgebra2 O hQ) ⟨v, hWitness⟩ F).2

theorem valuation_aeval_aeval_sub_lt_one_left (hQ : ∀ q : ℚ, (q : M) ∈ O) {a b c : M} (ha : a ∈ O) (hb : b ∈ O) (hc : c ∈ O)
    (hab : O.valuation (a - b) < 1) (F : BivariateRatPolynomial) :
    O.valuation (aevalAeval a c F - aevalAeval b c F) < 1 := by
  obtain ⟨k, hk⟩ : ((⟨a, ha⟩ : valuationRatSubalgebra2 O hQ) - ⟨b, hb⟩) ∣
      aevalAeval (⟨a, ha⟩ : valuationRatSubalgebra2 O hQ) ⟨c, hc⟩ F - aevalAeval ⟨b, hb⟩ ⟨c, hc⟩ F := by
    rw [← Bivariate.aevalAeval_swap (⟨c, hc⟩ : valuationRatSubalgebra2 O hQ) ⟨a, ha⟩ F,
      ← Bivariate.aevalAeval_swap (⟨c, hc⟩ : valuationRatSubalgebra2 O hQ) ⟨b, hb⟩ F, aeval_aeval_eq_eval_map2,
      aeval_aeval_eq_eval_map2]
    exact sub_dvd_eval_sub (⟨a, ha⟩ : valuationRatSubalgebra2 O hQ) ⟨b, hb⟩ _
  have h := congrArg (⇑(valuationRatSubalgebra2 O hQ).val) hk
  simp only [map_sub, map_mul, map_aeval_aeval3, Subalgebra.coe_val] at h
  rw [h, mul_comm]
  exact valuation_mul_lt_one_of_mem_left O k.2 hab

theorem exists_algebraic_close_of_eval_small [IsAlgClosed M] (h : (algebraicClosure ℚ M)[X]) (hm : h.Monic) (w : M)
    (hw : O.valuation ((h.map (algebraMap (algebraicClosure ℚ M) M)).eval w) < 1) :
    ∃ b : M, IsAlgebraic ℚ b ∧ O.valuation (w - b) < 1 := by
  have : IsAlgClosed (algebraicClosure ℚ M) := IsAlgClosure.isAlgClosed ℚ
  rw [(IsAlgClosed.splits h).eq_prod_roots_of_monic hm, Polynomial.map_multiset_prod,
    eval_multiset_prod, Multiset.map_map, Multiset.map_map, map_multiset_prod,
    Multiset.map_map] at hw
  by_contra hNonzero
  push Not at hNonzero
  refine not_le.mpr hw (Multiset.one_le_prod_of_one_le fun t ht => ?_)
  obtain ⟨r, -, rfl⟩ := Multiset.mem_map.mp ht
  simpa using hNonzero _ (mem_algebraicClosure_iff.mp r.2)

end Val

section Pos
variable (P : TwoVariableDifferentialCoordinates M) (O : ValuationSubring M)

theorem logJacobianSum_zero : P.HasSmallLogJacobianExpansion O 0 :=
  ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun i => i.elim0, by simp⟩

theorem logJacobianSum_add {φ ψ : M} (h₁ : P.HasSmallLogJacobianExpansion O φ) (h₂ : P.HasSmallLogJacobianExpansion O ψ) :
    P.HasSmallLogJacobianExpansion O (φ + ψ) := by
  obtain ⟨n, c, u, v, hc, rfl⟩ := h₁
  obtain ⟨m, c', u', v', hc', rfl⟩ := h₂
  refine ⟨n + m, Fin.append c c', Fin.append u u', Fin.append v v', fun i => ?_, ?_⟩
  · exact Fin.addCases (fun i => by simpa using hc i) (fun i => by simpa using hc' i) i
  · simp [Fin.sum_univ_add]

theorem logJacobianSum_single {c u v : M} (hc : O.valuation c < 1) :
    P.HasSmallLogJacobianExpansion O (c * (P.jacobian4 u v / (u * v))) :=
  ⟨1, fun _ => c, fun _ => u, fun _ => v, fun _ => hc, by simp⟩

theorem logJacobianSum_finset_sum {ι : Type} (s : Finset ι) (f : ι → M) (h : ∀ i ∈ s, P.HasSmallLogJacobianExpansion O (f i)) :
    P.HasSmallLogJacobianExpansion O (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using logJacobianSum_zero P O
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact logJacobianSum_add P O (h a (by simp)) (ih fun i hi => h i (by simp [hi]))

end Pos

theorem eval_div_eq_sum_simple_fractions [IsAlgClosed M] [DecidableEq M] {g a : M[X]} (hm : g.Monic)
    (hs : g.Separable)
    (ha : a.degree < g.natDegree) {y : M} (hy : g.eval y ≠ 0) :
    a.eval y / g.eval y = ∑ ρ ∈ g.roots.toFinset, a.eval ρ / (derivative g).eval ρ / (y - ρ) := by
  classical
  have hnd : g.roots.Nodup := nodup_roots hs
  have hNodal2 : Lagrange.nodal g.roots.toFinset id = g := by
    rw [Lagrange.nodal]
    conv_rhs =>
      rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm IsAlgClosed.card_roots_eq_natDegree]
    rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, hnd.dedup]
    rfl
  have hcard : g.roots.toFinset.card = g.natDegree := by
    rw [Multiset.toFinset_card_of_nodup hnd, IsAlgClosed.card_roots_eq_natDegree]
  have hyAux12 : ∀ ρ ∈ g.roots.toFinset, y ≠ id ρ := by
    intro ρ hρ h
    apply hy
    rw [h]
    exact (mem_roots hm.ne_zero).mp (Multiset.mem_toFinset.mp hρ)
  have key := Lagrange.eval_interpolate_not_at_node (fun ρ => a.eval (id ρ)) hyAux12
  rw [← Lagrange.eq_interpolate (Set.injOn_id _) (by rwa [hcard]), hNodal2] at key
  rw [key, mul_div_cancel_left₀ _ hy]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  rw [Lagrange.nodalWeight_eq_eval_nodal_erase_inv,
    ← Lagrange.eval_nodal_derivative_eval_node_eq hρ, hNodal2]
  simp only [id]
  ring

theorem vertical_log_jacobian_expansion_of_bezout (hS : MonicSmoothDerivativeBezout) : VerticalLogJacobianExpansion := by
  classical
  intro M _ _ _ P O G A hG hOff2 hadj hQ hVanish
  obtain ⟨hDualX, hDualY, hDualEval4, hEvalYNeZero⟩ := P.dual
  set g : M[X] := G.map (aeval (R := ℚ) P.x).toRingHom with hg
  set a : M[X] := A.map (aeval (R := ℚ) P.x).toRingHom with ha
  have hRealization : ∀ (u : M) (F : BivariateRatPolynomial),
      aevalAeval P.x u F = (F.map (aeval (R := ℚ) P.x).toRingHom).eval u :=
    fun u F => aeval_aeval_eq_eval_map2 _ _ _
  have hxt : ∀ w : ℚ[X], w ≠ 0 → aeval P.x w ≠ 0 := fun w hw h0 => by
    have h := derivation_eq_zero P.D₁ ⟨w, hw, h0⟩
    rw [hDualX] at h
    exact one_ne_zero h
  have hgm : g.Monic := hG.map _
  obtain ⟨w, p, q, hw, hpq⟩ := hS G hG hOff2
  have hsep : g.Separable := by
    have h : p.map (aeval (R := ℚ) P.x).toRingHom * g + q.map (aeval (R := ℚ) P.x).toRingHom *
        derivative g = C (aeval P.x w) := by
      have h0 := congrArg (Polynomial.map (aeval (R := ℚ) P.x).toRingHom) hpq
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
        ← derivative_map,
        ← hg] at h0
      exact h0
    refine ⟨C (aeval P.x w)⁻¹ * p.map (aeval (R := ℚ) P.x).toRingHom,
      C (aeval P.x w)⁻¹ * q.map (aeval (R := ℚ) P.x).toRingHom, ?_⟩
    rw [mul_assoc, mul_assoc, ← mul_add, h, ← C_mul, inv_mul_cancel₀ (hxt w hw), C_1]
  have hG2 : ∀ ρ : M, aevalAeval P.x ρ (derivative G) = (derivative g).eval ρ := fun ρ => by
    rw [hRealization, hg, derivative_map]
  have hRoot5 : ∀ ρ : M, g.eval ρ = 0 → aevalAeval P.x ρ G = 0 ∧ (derivative g).eval ρ ≠ 0 ∧
      P.D₂ ρ = 0 ∧ aevalAeval P.x ρ (partialX G) + (derivative g).eval ρ * P.D₁ ρ = 0 := by
    intro ρ hρ
    have hGNonneg : aevalAeval P.x ρ G = 0 := (hRealization ρ G).trans hρ
    have hd : (derivative g).eval ρ ≠ 0 := by
      simpa using hsep.aeval_derivative_ne_zero (x := ρ) (by simpa using hρ)
    have h1 := derivation_aeval_aeval3 P.D₁ P.x ρ G
    have h2 := derivation_aeval_aeval3 P.D₂ P.x ρ G
    rw [hGNonneg, map_zero, hDualX, mul_one, hG2] at h1
    rw [hGNonneg, map_zero, hDualEval4, mul_zero, zero_add, hG2] at h2
    exact ⟨hGNonneg, hd, (mul_eq_zero.mp h2.symm).resolve_left hd, h1.symm⟩
  have hy : g.eval P.y ≠ 0 := fun h => by
    have h2 := (hRoot5 _ h).2.2.1
    rw [hEvalYNeZero] at h2
    exact one_ne_zero h2
  have hdeg : a.degree < g.natDegree := by
    rw [hG.natDegree_map]
    calc a.degree ≤ a.natDegree := degree_le_natDegree
      _ ≤ A.natDegree := by exact_mod_cast natDegree_map_le
      _ < G.natDegree := by exact_mod_cast hadj.1
  change P.HasSmallLogJacobianExpansion O (aevalAeval P.x P.y A / aevalAeval P.x P.y G)
  rw [hRealization, hRealization, ← ha, ← hg, eval_div_eq_sum_simple_fractions hgm hsep hdeg hy]
  refine logJacobianSum_finset_sum P O _ _ fun ρ hρ => ?_
  have hRhoPos : g.eval ρ = 0 := (mem_roots hgm.ne_zero).mp (Multiset.mem_toFinset.mp hρ)
  obtain ⟨hGNonneg, hd, hRootAux12, himp⟩ := hRoot5 ρ hRhoPos
  have hyAux12 : P.y - ρ ≠ 0 := fun h => by
    rw [sub_eq_zero.mp h, hRootAux12] at hEvalYNeZero
    exact zero_ne_one hEvalYNeZero
  have hScaledRhoLower : aevalAeval P.x ρ A = a.eval ρ := by rw [hRealization, ha]
  by_cases hx : P.x ∉ O
  · have hx0 : P.x ≠ 0 := fun h => hx (h ▸ O.zero_mem)
    have hc := hadj.2 M O P.x ρ hQ hx hGNonneg
    rw [hScaledRhoLower, hG2] at hc
    have hj : P.jacobian4 P.x (P.y - ρ) = 1 := by simp [TwoVariableDifferentialCoordinates.jacobian4, hDualX, hDualEval4, hEvalYNeZero, hRootAux12]
    convert logJacobianSum_single P O hc using 1
    rw [hj]
    field_simp
  push Not at hx
  have hPolyBound4 : ∀ c : ℚ[X], aeval P.x c ∈ O := fun c => by
    simpa using aeval_aeval_mem_valuation_subring O hQ hx hx (C c)
  obtain ⟨n, hn, hvSpec⟩ : ∃ n : ℚ[X], n ≠ 0 ∧ O.valuation (aeval P.x n) ≠ 1 := by
    simpa [HasTranscendentalResidue2] using hVanish
  have hlt : O.valuation (aeval P.x n) < 1 :=
    lt_of_le_of_ne ((O.valuation_le_one_iff _).mpr (hPolyBound4 n)) hvSpec
  obtain ⟨α, hα, hXEq6⟩ := exists_algebraic_close_of_eval_small O
    ((n * C n.leadingCoeff⁻¹).map (algebraMap ℚ (algebraicClosure ℚ M)))
    ((monic_mul_leadingCoeff_inv hn).map _) P.x (by
      rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, eval_map_algebraMap, map_mul, aeval_C,
        map_mul, show algebraMap ℚ M n.leadingCoeff⁻¹ = ((n.leadingCoeff⁻¹ : ℚ) : M) by simp,
        valuation_ratCast_eq_one3 O hQ (inv_ne_zero (leadingCoeff_ne_zero.mpr hn)), mul_one]
      exact hlt)
  have hAlphaMem9 : α ∈ O := by
    have h : P.x - α ∈ O := (O.valuation_le_one_iff _).mp hXEq6.le
    simpa using O.sub_mem hx h
  have hRhoMembership : ρ ∈ O :=
    root_mem_valuation_subring_of_monic hgm (fun k => by simpa [hg, coeff_map] using hPolyBound4 (G.coeff k)) hRhoPos
  obtain ⟨β, hβ, hResidueComp⟩ := exists_algebraic_close_of_eval_small O
    (G.map (aeval (R := ℚ) (⟨α, mem_algebraicClosure_iff.mpr hα⟩ : algebraicClosure ℚ M)).toRingHom)
    (hG.map _) ρ (by
      have e : (G.map (aeval (R := ℚ) (⟨α, mem_algebraicClosure_iff.mpr hα⟩ :
          algebraicClosure ℚ M)).toRingHom).map (algebraMap (algebraicClosure ℚ M) M) =
          G.map (aeval (R := ℚ) α).toRingHom := by
        rw [Polynomial.map_map]
        congr 1
        refine RingHom.ext fun c => ?_
        simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        rw [← aeval_algebraMap_apply]
        rfl
      rw [e, ← aeval_aeval_eq_eval_map2, ← sub_zero (aevalAeval α ρ G), ← hGNonneg]
      exact valuation_aeval_aeval_sub_lt_one_left O hQ hAlphaMem9 hx hRhoMembership (by rw [← Valuation.map_neg, neg_sub]; exact hXEq6) G)
  obtain ⟨p', q', r', hStep3⟩ := hOff2
  have hk := congrArg (aevalAeval P.x ρ) hStep3
  simp only [map_add, map_mul, map_one, hGNonneg, mul_zero, add_zero, hG2] at hk
  have key : (derivative g).eval ρ * (aevalAeval P.x ρ q' - aevalAeval P.x ρ p' * P.D₁ ρ) = 1 := by
    linear_combination hk - aevalAeval P.x ρ p' * himp
  have e1 : P.jacobian4 (P.x - α) (P.y - ρ) = 1 := by
    simp [TwoVariableDifferentialCoordinates.jacobian4, hDualX, hDualEval4, hEvalYNeZero, hRootAux12, derivation_eq_zero P.D₁ hα, derivation_eq_zero P.D₂ hα]
  have e2 : P.jacobian4 (ρ - β) (P.y - ρ) = P.D₁ ρ := by
    simp [TwoVariableDifferentialCoordinates.jacobian4, hDualY, hEvalYNeZero, hRootAux12, derivation_eq_zero P.D₁ hβ, derivation_eq_zero P.D₂ hβ]
  have hSubAlphaNeZero : P.x - α ≠ 0 := fun h => by
    have h1 := derivation_eq_zero P.D₁ (show IsAlgebraic ℚ P.x from (sub_eq_zero.mp h) ▸ hα)
    rw [hDualX] at h1
    exact one_ne_zero h1
  have hsplit : a.eval ρ / (derivative g).eval ρ / (P.y - ρ) =
      a.eval ρ * aevalAeval P.x ρ q' * (P.x - α) *
          (P.jacobian4 (P.x - α) (P.y - ρ) / ((P.x - α) * (P.y - ρ))) +
        -(a.eval ρ * aevalAeval P.x ρ p' * (ρ - β)) *
          (P.jacobian4 (ρ - β) (P.y - ρ) / ((ρ - β) * (P.y - ρ))) := by
    have hinv : a.eval ρ / (derivative g).eval ρ =
        a.eval ρ * (aevalAeval P.x ρ q' - aevalAeval P.x ρ p' * P.D₁ ρ) := by
      rw [div_eq_iff hd]
      linear_combination (-(a.eval ρ)) * key
    rw [hinv, e1, e2]
    by_cases hSubBetaZero : ρ - β = 0
    · have hD : P.D₁ ρ = 0 := by rw [sub_eq_zero.mp hSubBetaZero]; exact derivation_eq_zero P.D₁ hβ
      rw [hSubBetaZero, hD]
      field_simp
      ring
    · field_simp
      ring
  rw [hsplit]
  have haMemO : a.eval ρ ∈ O := hScaledRhoLower ▸ aeval_aeval_mem_valuation_subring O hQ hx hRhoMembership A
  refine logJacobianSum_add P O (logJacobianSum_single P O ?_) (logJacobianSum_single P O ?_)
  · exact valuation_mul_lt_one_of_mem_left O (mul_mem haMemO (aeval_aeval_mem_valuation_subring O hQ hx hRhoMembership q')) hXEq6
  · rw [Valuation.map_neg]
    exact valuation_mul_lt_one_of_mem_left O (mul_mem haMemO (aeval_aeval_mem_valuation_subring O hQ hx hRhoMembership p')) hResidueComp

end VerticalExpansionReduction

theorem vertical_expansion : VerticalExpansionReduction := VerticalExpansionReduction.vertical_log_jacobian_expansion_of_bezout

end ArithmeticCore.Deduction2.RationalValues2
