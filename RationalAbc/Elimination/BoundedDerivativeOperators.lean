import RationalAbc.Certificates.Derivative
import RationalAbc.LocalEstimate.Translation
import Mathlib

/-!
# Finitely supported derivative operators on bounded weight spaces

Project 11, P.M28137:73–86 and P.M21505:93–151.
Original mathematics: Alpöge–Anonymous–Claude.
Use the already translated weak weight bound rather than the strict
bound in the original finite representation. The restricted operators
are finitely supported. The Taylor expansion identifies evaluation
with translation; the candidate representation law follows from
associativity. The commuting coefficient algebra is constructed below. The universal
multiplication law follows from a derivative eigenvector equation.
The base-change identity is proved by the two nested polynomial maps.
The adjacent prime shift remains a separate obligation.
-/

open MvPolynomial Finsupp
open RationalAbcReading.WeightedCount RationalAbcReading.WeightedCount.Support RationalAbcReading.Auxiliary
open RationalAbcReading.Certificates

noncomputable section
namespace RationalAbcReading.Elimination

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
  {dep : ι → ℕ} {K : Type} [Field K]

-- Project 11 · P.M28137 · lines 73–86
theorem finite_bounded_derivative_indices (N : ℝ) :
    {a : WittMultiIndex dep | indexWeight p 1 a ≤ N}.Finite := by
  classical
  let b : WittMultiIndex dep := Finsupp.equivFunOnFinite.symm fun v => ⌈N / coordWeight p v⌉₊
  refine (Set.finite_Iic b).subset fun a ha v => ?_
  have hsplit : indexWeight p 1 a =
      indexWeight p 1 (a.erase v) + indexWeight p 1 (single v (a v)) := by
    rw [← indexWeight_add, Finsupp.erase_add_single]
  have hnonneg : 0 ≤ indexWeight p 1 (a.erase v) :=
    Certificates.indexWeight_nonneg (fun _ => zero_le_one) _
  have hs : indexWeight p 1 (single v (a v)) = (a v : ℝ) * coordWeight p v := by
    simp [indexWeight, Finsupp.weight_apply, Finsupp.sum_single_index, nsmul_eq_mul]
  have hbound : (a v : ℝ) * coordWeight p v ≤ N := by
    have ha' : indexWeight p 1 a ≤ N := ha
    rw [hsplit, hs] at ha'
    linarith
  have hceil : (a v : ℝ) ≤ (⌈N / coordWeight p v⌉₊ : ℕ) :=
    ((le_div_iff₀ (coordWeight_pos v)).2 hbound).trans (Nat.le_ceil _)
  change a v ≤ ⌈N / coordWeight p v⌉₊
  exact_mod_cast hceil

-- Project 11 · P.M21505 · lines 104–108 · adapted
-- Use the weak weight space provided by the reading edition.
theorem derivative_preserves_bounded_weight (N : ℝ) (I : WittMultiIndex dep)
    {Q : WittCoordinatePolynomial K dep} (h : Q ∈ weightAtMost p dep K 1 N) :
    wittDerivative p K I Q ∈ weightAtMost p dep K 1 N := by
  refine mem_weightAtMost_iff.2 fun a ha => ?_
  have h1 := mem_weightAtMost_iff.1 (derivative_weightAtMost I h) a ha
  have h2 := Certificates.indexWeight_nonneg (p := p) (ω := (1 : ι → ℝ)) (fun _ => zero_le_one) I
  linarith

-- Project 11 · P.M21505 · lines 110–115 · adapted
theorem derivative_zero_above_weight {N : ℝ} {I : WittMultiIndex dep}
    (hI : N < indexWeight p 1 I) {Q : WittCoordinatePolynomial K dep}
    (h : Q ∈ weightAtMost p dep K 1 N) : wittDerivative p K I Q = 0 := by
  rw [← MvPolynomial.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
  intro a ha
  have h1 := mem_weightAtMost_iff.1 (derivative_weightAtMost I h) a ha
  have h2 := Certificates.indexWeight_nonneg (p := p) (ω := (1 : ι → ℝ)) (fun _ => zero_le_one) a
  linarith

-- Project 11 · P.M21505 · lines 119–125 · adapted
def boundedDerivativeOperators (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (dep : ι → ℕ) (K : Type) [Field K] (N : ℝ) :
    WittMultiIndex dep →₀ Module.End K (weightAtMost p dep K 1 N) :=
  Finsupp.ofSupportFinite
    (fun I => (wittDerivative p K I).restrict (fun Q hQ => derivative_preserves_bounded_weight N I hQ))
    ((finite_bounded_derivative_indices (p := p) (dep := dep) N).subset fun I hI => by
      by_contra hlt
      exact hI (LinearMap.ext fun Q => Subtype.ext (derivative_zero_above_weight (not_le.mp hlt) Q.2)))

-- Project 11 · P.M21505 · line 125
theorem boundedDerivative_apply {N : ℝ} (I : WittMultiIndex dep)
    (Q : weightAtMost p dep K 1 N) :
    (boundedDerivativeOperators p dep K N I Q : WittCoordinatePolynomial K dep) =
      wittDerivative p K I Q := rfl

-- Project 11 · P.M21505 · lines 127–131
theorem boundedDerivative_pow_apply {N : ℝ} (I : WittMultiIndex dep)
    (k : ℕ) (Q : weightAtMost p dep K 1 N) :
    ((boundedDerivativeOperators p dep K N I ^ k) Q : WittCoordinatePolynomial K dep) =
      (wittDerivative p K I ^ k) Q := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, boundedDerivative_apply, ih]

-- Project 11 · P.M21505 · lines 148–151 · adapted
theorem exists_bounded_weight (Q : WittCoordinatePolynomial K dep) :
    ∃ N : ℝ, Q ∈ weightAtMost p dep K 1 N := by
  obtain ⟨M, hM⟩ := (Q.support.image (indexWeight p 1)).bddAbove
  exact ⟨M, mem_weightAtMost_iff.2 fun a ha => hM (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ha))⟩

section Representation

variable (p K) in
-- Project 11 · P.M62496 · line 27
def operatorValue {E : Type} [Ring E] [Algebra K E]
    (t : WittMultiIndex dep →₀ E) (y : WittFamily p ι K) : E :=
  t.sum fun I x => evalWitt K dep y (monomial I 1) • x

-- Project 11 · P.M62496 · lines 30–34
structure WittOperatorRepresentation (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    {ι : Type} {dep : ι → ℕ} {E : Type} [Ring E] [Algebra K E]
    (t : WittMultiIndex dep →₀ E) : Prop where
  zero : t 0 = 1
  add : ∀ y z : WittFamily p ι K, operatorValue p K t (y + z) =
    operatorValue p K t y * operatorValue p K t z

-- Project 11 · P.M21505 · lines 133–141 · adapted
-- Taylor expansion over the support of the restricted derivative family.
theorem boundedOperatorValue_apply {N : ℝ} (y : WittFamily p ι K)
    (Q : weightAtMost p dep K 1 N) :
    (operatorValue p K (E := Module.End K (weightAtMost p dep K 1 N)) (boundedDerivativeOperators p dep K N) y Q :
      WittCoordinatePolynomial K dep) = LocalEstimate.translateWitt dep K y Q.1 := by
  let t := boundedDerivativeOperators p dep K N
  have hs : (expandAtSum p dep K Q.1).support ⊆ t.support := fun I hI => by
    rw [MvPolynomial.mem_support_iff, ← wittDerivative_eq_coeff, ← boundedDerivative_apply I Q] at hI
    exact Finsupp.mem_support_iff.mpr fun h => hI (by change ((t I) Q : WittCoordinatePolynomial K dep) = 0; rw [h]; rfl)
  rw [LocalEstimate.translateWitt, add_comm, evalWitt_add _ _ Q.1 hs, operatorValue, Finsupp.sum,
    LinearMap.sum_apply, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [LinearMap.smul_apply, Submodule.coe_smul, boundedDerivative_apply, evalWitt_variables]
  have e := map_evalWitt (Algebra.ofId K (WittCoordinatePolynomial K dep)) y (monomial I 1)
  change C (evalWitt K dep y (monomial I 1)) = _ at e
  rw [← e, Algebra.smul_def, mul_comm]
  rfl

-- Project 11 · P.M21505 · lines 143–146 · adapted
theorem bounded_operator_representation (N : ℝ) :
    WittOperatorRepresentation p K (E := Module.End K (weightAtMost p dep K 1 N)) (boundedDerivativeOperators p dep K N) where
  zero := LinearMap.ext fun Q => Subtype.ext (by rw [boundedDerivative_apply, derivative_zero]; rfl)
  add y z := LinearMap.ext fun Q => Subtype.ext (by
    rw [Module.End.mul_apply, boundedOperatorValue_apply, boundedOperatorValue_apply,
      boundedOperatorValue_apply, LocalEstimate.translate_add])

end Representation

section Commutativity

-- Project 11 · P.M44118 · lines 199–211 · adapted
-- Interchange the two families in the same Taylor expansion.
theorem derivative_coefficient_symmetry {R₀ : Type} [CommRing R₀] (I J : WittMultiIndex dep)
    (R : WittCoordinatePolynomial R₀ dep) :
    (wittDerivative p R₀ J R).coeff I = (wittDerivative p R₀ I R).coeff J := by
  classical
  let B := WittCoordinatePolynomial R₀ dep
  let T := WittCoordinatePolynomial B dep
  have hw : ∀ Q : B, evalWitt R₀ dep
      (mapFamily (C : B →+* T) (wittVariables p dep R₀)) Q = C Q := fun Q => by
    have h := map_evalWitt (IsScalarTower.toAlgHom R₀ B T) (wittVariables p dep R₀) Q
    rw [evalWitt_variables] at h
    exact h.symm
  have hv : ∀ Q : B, evalWitt R₀ dep (wittVariables p dep B) Q =
      MvPolynomial.map (algebraMap R₀ B) Q := by
    have h : evalWitt R₀ dep (wittVariables p dep B) = mapAlgHom (Algebra.ofId R₀ B) := by
      refine algHom_ext fun v => ?_
      rw [evalWitt_X, Coord.coeff_index, mapAlgHom_apply, map_X]
    exact DFunLike.congr_fun h
  rw [wittDerivative_eq_coeff J, expandAtSum, add_comm,
    evalWitt_add _ _ R (s := insert I (expandAtSum p dep R₀ R).support) (Finset.subset_insert _ _),
    coeff_sum, coeff_sum, Finset.sum_eq_single_of_mem I (Finset.mem_insert_self _ _)]
  · rw [hw, mul_comm, coeff_C_mul, hv, coeff_map, algebraMap_eq, mul_comm, coeff_C_mul, coeff_monomial]
    simp
  · intro L _ hL
    rw [hw, mul_comm, coeff_C_mul, hv, coeff_map, algebraMap_eq, mul_comm, coeff_C_mul, coeff_monomial]
    simp [hL]

-- Project 11 · P.M44118 · lines 228–231 · adapted
-- Use the already translated finite slot-degree composition formula.
theorem witt_derivative_commute (I J : WittMultiIndex dep) :
    Commute (wittDerivative p K I) (wittDerivative p K J) := by
  change wittDerivative p K I * wittDerivative p K J =
    wittDerivative p K J * wittDerivative p K I
  rw [derivative_comp I J, derivative_comp J I, add_comm (slotDegree p J) (slotDegree p I)]
  exact Finset.sum_congr rfl fun L _ => by rw [derivative_coefficient_symmetry]

-- Project 11 · P.M62172 · w710721.v796371 · adapted
-- This specializes commutativity to the finite derivative family.
theorem bounded_derivative_commute (N : ℝ) (I J : WittMultiIndex dep) :
    Commute (boundedDerivativeOperators p dep K N I) (boundedDerivativeOperators p dep K N J) := by
  change boundedDerivativeOperators p dep K N I * boundedDerivativeOperators p dep K N J =
    boundedDerivativeOperators p dep K N J * boundedDerivativeOperators p dep K N I
  refine LinearMap.ext fun Q => Subtype.ext ?_
  rw [Module.End.mul_apply, Module.End.mul_apply,
    boundedDerivative_apply, boundedDerivative_apply, boundedDerivative_apply, boundedDerivative_apply]
  exact DFunLike.congr_fun (witt_derivative_commute (p := p) (K := K) I J).eq Q.1

-- Project 11 · P.M62172 · w710721.v343950 · adapted
-- Build the coefficient algebra from the actual commuting derivative family.
theorem bounded_coefficient_algebra (N : ℝ) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra K A)
      (f : A →ₐ[K] Module.End K (weightAtMost p dep K 1 N))
      (T : WittCoordinatePolynomial A dep), Function.Injective f ∧
      (∀ I, f (T.coeff I) = boundedDerivativeOperators p dep K N I) := by
  classical
  let E := Module.End K (weightAtMost p dep K 1 N)
  let t := boundedDerivativeOperators p dep K N
  have hcomm : IsMulCommutative (Algebra.adjoin K (Set.range t)) := by
    refine Algebra.isMulCommutative_adjoin K ?_
    rintro _ ⟨I, rfl⟩ _ ⟨J, rfl⟩ _
    exact bounded_derivative_commute N I J
  let A := Algebra.adjoin K (Set.range t)
  letI : CommRing ↥A := { (inferInstance : Ring ↥A) with mul_comm := hcomm.is_comm.comm }
  let f : ↥A →ₐ[K] E := A.val
  let c : WittMultiIndex dep → ↥A := fun I => ⟨t I, Algebra.subset_adjoin ⟨I, rfl⟩⟩
  let T : WittCoordinatePolynomial ↥A dep := ∑ I ∈ t.support, monomial I (c I)
  refine ⟨↥A, inferInstance, inferInstance, f, T, Subtype.val_injective, fun I => ?_⟩
  rw [show T.coeff I = (∑ L ∈ t.support, monomial L (c L) : WittCoordinatePolynomial ↥A dep).coeff I from rfl,
    coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with hI
  · rfl
  · rw [map_zero, Finsupp.notMem_support_iff.mp hI]
  
end Commutativity

section MultiplicativePolynomial

-- Project 11 · P.M62172 · lines 16–18
structure MultiplicativeWittPolynomial (p : ℕ) [Fact p.Prime]
    {ι : Type} {dep : ι → ℕ} {A : Type} [CommRing A]
    (T : WittCoordinatePolynomial A dep) : Prop where
  zero : constantCoeff T = 1
  add : ∀ (S : Type) [CommRing S] [Algebra A S] (x y : WittFamily p ι S),
    evalWitt A dep (x + y) T = evalWitt A dep x T * evalWitt A dep y T

-- Project 11 · P.M81871 · w181771 · adapted
private theorem eval_polynomial_sum {A S : Type} [CommRing A] [CommRing S] [Algebra A S]
    (y : WittFamily p ι S) (T : WittCoordinatePolynomial A dep)
    {s : Finset (WittMultiIndex dep)} (hs : T.support ⊆ s) :
    evalWitt A dep y T = ∑ I ∈ s, T.coeff I • evalWitt A dep y (monomial I 1) := by
  classical
  conv_lhs => rw [T.as_sum]
  rw [Finset.sum_subset hs fun L _ hL => by rw [MvPolynomial.notMem_support_iff.mp hL, map_zero], map_sum]
  exact Finset.sum_congr rfl fun L _ => by rw [← map_smul, smul_monomial, smul_eq_mul, mul_one]

-- Project 11 · P.M81871 · lines 52–54
theorem eval_monomial_map_family {A B S : Type} [CommRing A] [CommRing B]
    [CommRing S] [Algebra A S] [Algebra B S]
    (y : WittFamily p ι A) (I : WittMultiIndex dep) :
    evalWitt B dep (mapFamily (algebraMap A S) y) (monomial I 1) =
      algebraMap A S (evalWitt A dep y (monomial I 1)) := by
  simp [evalWitt, aeval_monomial, mapFamily, map_finsuppProd, WittVector.map_coeff]

-- Project 11 · P.M81871 · lines 56–62
theorem eval_zero_family_constantCoeff {A S : Type} [CommRing A] [CommRing S]
    [Algebra A S] (Q : WittCoordinatePolynomial A dep) :
    evalWitt A dep (0 : WittFamily p ι S) Q = algebraMap A S (constantCoeff Q) := by
  have h := map_evalWitt (Algebra.ofId A S) (0 : WittFamily p ι A) Q
  have h0 : mapFamily (Algebra.ofId A S : A →+* S) (0 : WittFamily p ι A) = 0 := by
    funext l
    exact map_zero (WittVector.map (Algebra.ofId A S : A →+* S))
  have hz : evalWitt A dep (0 : WittFamily p ι A) = MvPolynomial.aeval (0 : WittCoordIdx dep → A) := by
    refine algHom_ext fun v => ?_
    simp [evalWitt_X]
  rw [h0, hz, MvPolynomial.aeval_zero, algebraMap_self, RingHom.id_apply] at h
  exact h.symm

-- Project 11 · P.M81871 · lines 64–79
theorem derivative_eigen_of_witt_multiplicativity {A : Type} [CommRing A]
    {T : WittCoordinatePolynomial A dep}
    (h : ∀ x y : WittFamily p ι (WittCoordinatePolynomial (WittCoordinatePolynomial A dep) dep),
      evalWitt A dep (x + y) T = evalWitt A dep x T * evalWitt A dep y T)
    (I : WittMultiIndex dep) :
    wittDerivative p A I T = C (T.coeff I) * T := by
  have h1 : evalWitt A dep
      (mapFamily (C : WittCoordinatePolynomial A dep →+*
        WittCoordinatePolynomial (WittCoordinatePolynomial A dep) dep)
        (wittVariables p dep A)) T = C T := by
    have e := map_evalWitt
      (IsScalarTower.toAlgHom A (WittCoordinatePolynomial A dep)
        (WittCoordinatePolynomial (WittCoordinatePolynomial A dep) dep))
      (wittVariables p dep A) T
    rw [evalWitt_variables] at e
    exact e.symm
  have h2 : evalWitt A dep (wittVariables p dep (WittCoordinatePolynomial A dep)) T =
      MvPolynomial.map C T := by
    have e : evalWitt A dep (wittVariables p dep (WittCoordinatePolynomial A dep)) =
        mapAlgHom (Algebra.ofId A (WittCoordinatePolynomial A dep)) := by
      refine algHom_ext fun v => ?_
      rw [evalWitt_X, Coord.coeff_index, mapAlgHom_apply, map_X]
    rw [e]
    rfl
  rw [wittDerivative_eq_coeff, expandAtSum, h, h1, h2, coeff_C_mul, coeff_map, mul_comm]

-- Project 11 · P.M81871 · lines 81–87
theorem witt_multiplicativity_of_derivative_eigen {A S : Type}
    [CommRing A] [CommRing S] [Algebra A S] {T : WittCoordinatePolynomial A dep}
    (h : ∀ I, wittDerivative p A I T = C (T.coeff I) * T)
    (x y : WittFamily p ι S) :
    evalWitt A dep (x + y) T = evalWitt A dep x T * evalWitt A dep y T := by
  classical
  rw [evalWitt_add x y T (s := (expandAtSum p dep A T).support ∪ T.support) Finset.subset_union_left,
    eval_polynomial_sum y T (s := (expandAtSum p dep A T).support ∪ T.support) Finset.subset_union_right,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [h, ← smul_eq_C_mul, map_smul, smul_mul_assoc, mul_smul_comm]

-- Packaging of the original theorem, not a separate source declaration.
theorem multiplicative_witt_of_derivative_eigen {A : Type} [CommRing A]
    {T : WittCoordinatePolynomial A dep} (h0 : constantCoeff T = 1)
    (h : ∀ I, wittDerivative p A I T = C (T.coeff I) * T) :
    MultiplicativeWittPolynomial p T :=
  ⟨h0, fun S _ _ x y => witt_multiplicativity_of_derivative_eigen h x y⟩

-- Project 11 · P.M21505 · w026292 · adapted
-- Restricted endomorphisms inherit the finite slot-degree convolution.
theorem bounded_derivative_product (N : ℝ) (I J : WittMultiIndex dep) :
    boundedDerivativeOperators p dep K N I * boundedDerivativeOperators p dep K N J =
      ∑ L ∈ (finite_slotDegree (p := p) (slotDegree p I + slotDegree p J)).toFinset,
        (wittDerivative p K J (monomial L 1)).coeff I • boundedDerivativeOperators p dep K N L := by
  refine LinearMap.ext fun Q => Subtype.ext ?_
  rw [Module.End.mul_apply, LinearMap.sum_apply, Submodule.coe_sum,
    boundedDerivative_apply, boundedDerivative_apply]
  simp only [LinearMap.smul_apply, Submodule.coe_smul, boundedDerivative_apply]
  have e := DFunLike.congr_fun (derivative_comp (p := p) (K := K) I J) Q.1
  simpa only [Module.End.mul_apply, LinearMap.sum_apply, LinearMap.smul_apply] using e

-- Project 11 · P.M81871 · w198682 · adapted
-- Express the derivative coefficient using the polynomial's own coefficients.
theorem derivative_coeff_sum {A : Type} [CommRing A]
    (I J : WittMultiIndex dep) (T : WittCoordinatePolynomial A dep)
    {s : Finset (WittMultiIndex dep)} (hs : T.support ⊆ s) :
    (wittDerivative p A J T).coeff I =
      ∑ L ∈ s, T.coeff L * (wittDerivative p A J (monomial L 1)).coeff I := by
  classical
  have hT : T = ∑ L ∈ s, T.coeff L • monomial L (1 : A) := by
    conv_lhs => rw [T.as_sum]
    rw [Finset.sum_subset hs fun L _ hL => by rw [MvPolynomial.notMem_support_iff.mp hL, map_zero]]
    exact Finset.sum_congr rfl fun L _ => by rw [smul_monomial, smul_eq_mul, mul_one]
  conv_lhs => rw [hT]
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [map_smul, coeff_smul, smul_eq_mul]

-- Project 11 · P.M62172 · v343950 · adapted
-- Explicit bridge: only naturality of the monomial derivative coefficients remains.
theorem coefficient_polynomial_eigen_of_base_change {A : Type} [CommRing A] [Algebra K A]
    (N : ℝ) (f : A →ₐ[K] Module.End K (weightAtMost p dep K 1 N))
    (hf : Function.Injective f) (T : WittCoordinatePolynomial A dep)
    (hT : ∀ I, f (T.coeff I) = boundedDerivativeOperators p dep K N I)
    (hbase : ∀ I J L : WittMultiIndex dep,
      (wittDerivative p A J (monomial L 1)).coeff I =
        algebraMap K A ((wittDerivative p K J (monomial L 1)).coeff I)) :
    ∀ J, wittDerivative p A J T = C (T.coeff J) * T := by
  classical
  intro J
  refine MvPolynomial.ext _ _ fun I => hf ?_
  let t := boundedDerivativeOperators p dep K N
  let u : Finset (WittMultiIndex dep) := (finite_slotDegree (p := p) (dep := dep) (slotDegree p I + slotDegree p J)).toFinset
  let s := u ∪ T.support
  rw [derivative_coeff_sum I J T (s := s) Finset.subset_union_right,
    coeff_C_mul, map_mul, hT, hT, map_sum]
  rw [(bounded_derivative_commute (p := p) (K := K) N J I).eq, bounded_derivative_product]
  change (∑ L ∈ s, f (T.coeff L * (wittDerivative p A J (monomial L 1)).coeff I)) =
    ∑ L ∈ u, (wittDerivative p K J (monomial L 1)).coeff I • t L
  calc
    _ = ∑ L ∈ s, (wittDerivative p K J (monomial L 1)).coeff I • t L := by
      refine Finset.sum_congr rfl fun L _ => ?_
      rw [hbase, map_mul, hT, AlgHom.commutes, Algebra.smul_def]
      exact (Algebra.commutes _ _).eq.symm
    _ = _ := by
      symm
      refine Finset.sum_subset (show u ⊆ s from Finset.subset_union_left) fun L _ hL => ?_
      have hzero : (wittDerivative p K J (monomial L 1)).coeff I = 0 := by
        by_contra hn
        obtain ⟨v, hv, he⟩ := support_derivative (MvPolynomial.mem_support_iff.2 hn)
        rw [Finset.mem_singleton.1 (support_monomial_subset hv)] at he
        exact hL ((Set.Finite.mem_toFinset _).2 he)
      rw [hzero, zero_smul]

-- Project 11 · P.M44118 · lines 233–240 · adapted
-- Both nested polynomial maps preserve each Witt variable and commute with addition.
theorem wittDerivative_map_coefficients {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (I : WittMultiIndex dep) (Q : WittCoordinatePolynomial A dep) :
    wittDerivative p B I (MvPolynomial.map f Q) =
      MvPolynomial.map f (wittDerivative p A I Q) := by
  let f₁ : WittCoordinatePolynomial A dep →+* WittCoordinatePolynomial B dep := MvPolynomial.map f
  let f₂ : WittCoordinatePolynomial (WittCoordinatePolynomial A dep) dep →+*
      WittCoordinatePolynomial (WittCoordinatePolynomial B dep) dep := MvPolynomial.map f₁
  have h : (expandAtSum p dep B).toRingHom.comp f₁ =
      f₂.comp (expandAtSum p dep A).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun v => ?_)
    · simp [f₁, f₂, AlgHom.commutes, MvPolynomial.algebraMap_eq]
    · have h₁ : WittVector.map f₁ (wittVariables p dep A v.1.1) =
          wittVariables p dep B v.1.1 := by
        refine WittVector.ext fun j => ?_
        rw [WittVector.map_coeff]
        by_cases hj : j < dep v.1.1
        · rw [Coord.coeff_lt_depth hj, Coord.coeff_lt_depth hj]
          exact map_X f _
        · simp [wittVariables, hj]
      have h₂ : WittVector.map f₂ (wittVariables p dep (WittCoordinatePolynomial A dep) v.1.1) =
          wittVariables p dep (WittCoordinatePolynomial B dep) v.1.1 := by
        refine WittVector.ext fun j => ?_
        rw [WittVector.map_coeff]
        by_cases hj : j < dep v.1.1
        · rw [Coord.coeff_lt_depth hj, Coord.coeff_lt_depth hj]
          exact map_X f₁ _
        · simp [wittVariables, hj]
      have hC : f₂.comp (C : WittCoordinatePolynomial A dep →+*
          WittCoordinatePolynomial (WittCoordinatePolynomial A dep) dep) =
          (C : WittCoordinatePolynomial B dep →+*
          WittCoordinatePolynomial (WittCoordinatePolynomial B dep) dep).comp f₁ := by
        refine RingHom.ext fun c => ?_
        exact map_C f₁ c
      change expandAtSum p dep B (f₁ (X v)) = f₂ (expandAtSum p dep A (X v))
      rw [show f₁ (X v) = X v from map_X f _, Auxiliary.expand_X, Auxiliary.expand_X,
        ← WittVector.map_coeff, map_add, ← WittVector.map_comp, hC,
        WittVector.map_comp, h₁, h₂]
  have e := DFunLike.congr_fun h Q
  change expandAtSum p dep B (MvPolynomial.map f Q) =
    MvPolynomial.map (MvPolynomial.map f) (expandAtSum p dep A Q) at e
  rw [wittDerivative_eq_coeff, wittDerivative_eq_coeff, e, coeff_map]

-- Project 11 · P.M81871 · w477861 · adapted
theorem monomial_derivative_base_change {A : Type} [CommRing A] [Algebra K A]
    (I J L : WittMultiIndex dep) :
    (wittDerivative p A J (monomial L 1)).coeff I =
      algebraMap K A ((wittDerivative p K J (monomial L 1)).coeff I) := by
  have h := wittDerivative_map_coefficients (p := p) (algebraMap K A) J (monomial L (1 : K))
  rw [MvPolynomial.map_monomial, map_one] at h
  rw [h, coeff_map]

-- Project 11 · P.M81871 · line 13
-- Integral structure constants, independent of the coefficient ring.
def integerDerivativeCoefficient (p : ℕ) [Fact p.Prime] (I J L : WittMultiIndex dep) : ℤ :=
  (wittDerivative p ℤ J (monomial L 1)).coeff I

-- Project 11 · P.M81871 · lines 15–19
theorem monomial_derivative_integer_coefficient {A : Type} [CommRing A]
    (I J L : WittMultiIndex dep) :
    (wittDerivative p A J (monomial L 1)).coeff I =
      (integerDerivativeCoefficient p I J L : A) := by
  have h := wittDerivative_map_coefficients (p := p) (Int.castRingHom A) J (monomial L (1 : ℤ))
  rw [MvPolynomial.map_monomial, map_one] at h
  rw [h, coeff_map]
  rfl

-- Project 11 · P.M81871 · lines 21–24
theorem integer_derivative_coefficient_degree {I J L : WittMultiIndex dep}
    (h : integerDerivativeCoefficient p I J L ≠ 0) :
    slotDegree p L = slotDegree p I + slotDegree p J := by
  obtain ⟨b, hb, hw⟩ := support_derivative (p := p) (MvPolynomial.mem_support_iff.mpr h)
  have e : b = L := by simpa [support_monomial] using hb
  rwa [e] at hw

-- Project 11 · P.M81871 · lines 26–29 · adapted
-- The already translated coefficient symmetry is exactly this identity over ℤ.
theorem integer_derivative_coefficient_symmetry (I J L : WittMultiIndex dep) :
    integerDerivativeCoefficient p I J L = integerDerivativeCoefficient p J I L := by
  exact derivative_coefficient_symmetry (p := p) I J (monomial L (1 : ℤ))

-- Project 11 · P.M81871 · lines 31–41
theorem derivative_coeff_integer_sum {A : Type} [CommRing A]
    (I J : WittMultiIndex dep) (Q : WittCoordinatePolynomial A dep)
    {s : Finset (WittMultiIndex dep)} (hs : Q.support ⊆ s) :
    (wittDerivative p A J Q).coeff I =
      ∑ L ∈ s, integerDerivativeCoefficient p I J L • Q.coeff L := by
  classical
  have hQ : Q = ∑ L ∈ s, Q.coeff L • monomial L (1 : A) := by
    conv_lhs => rw [Q.as_sum]
    rw [Finset.sum_subset hs fun L _ hL => by rw [MvPolynomial.notMem_support_iff.mp hL, map_zero]]
    exact Finset.sum_congr rfl fun L _ => by rw [smul_monomial, smul_eq_mul, mul_one]
  conv_lhs => rw [hQ]
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [map_smul, coeff_smul, monomial_derivative_integer_coefficient, smul_eq_mul, zsmul_eq_mul, mul_comm]

-- Project 11 · P.M81871 · lines 91–98
theorem mul_mem_span_of_generators {R E : Type} [CommRing R] [Ring E] [Algebra R E]
    {s s' : Set E} {M : Submodule R E}
    (h : ∀ a ∈ s, ∀ b ∈ s', a * b ∈ M)
    {x y : E} (hx : x ∈ Submodule.span R s) (hy : y ∈ Submodule.span R s') :
    x * y ∈ M := by
  have e := Submodule.mul_mem_mul hx hy
  rw [Submodule.span_mul_span] at e
  refine Submodule.span_le.mpr ?_ e
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact h a ha b hb

-- Project 11 · P.M81871 · lines 100–107
theorem integer_derivative_sum_mem {R E : Type} [CommRing R] [AddCommGroup E]
    [Module R E] {M : Submodule R E}
    (I J : WittMultiIndex dep) (s : Finset (WittMultiIndex dep))
    {t : WittMultiIndex dep → E}
    (h : ∀ L, slotDegree p L = slotDegree p I + slotDegree p J → t L ∈ M) :
    ∑ L ∈ s, integerDerivativeCoefficient p I J L • t L ∈ M := by
  refine M.sum_mem fun L _ => ?_
  by_cases h0 : integerDerivativeCoefficient p I J L = 0
  · rw [h0, zero_smul]
    exact M.zero_mem
  · exact zsmul_mem (h L (integer_derivative_coefficient_degree h0)) _

section GeneralRepresentation

variable {E : Type} [Ring E] [Algebra K E] {t : WittMultiIndex dep →₀ E}

-- Project 11 · P.M21505 · lines 14–23
theorem polynomial_eq_of_witt_evaluations [Infinite K]
    {P Q : WittCoordinatePolynomial K dep}
    (h : ∀ y : WittFamily p ι K, evalWitt K dep y P = evalWitt K dep y Q) : P = Q := by
  refine MvPolynomial.funext fun x => ?_
  let y : WittFamily p ι K := fun l =>
    WittVector.mk p fun j => if h : j < dep l then x ⟨(l, j), h⟩ else 0
  have hy : evalWitt K dep y = aeval x := by
    refine algHom_ext fun v => ?_
    rw [evalWitt_X, aeval_X]
    simp only [y, WittVector.coeff_mk, v.2, dite_true]
    rfl
  have e := h y
  rwa [hy] at e

-- Project 11 · P.M21505 · line 28
def dualCoefficientPolynomial (t : WittMultiIndex dep →₀ E) (φ : Module.Dual K E) :
    WittCoordinatePolynomial K dep :=
  ∑ I ∈ t.support, monomial I (φ (t I))

-- Project 11 · P.M21505 · lines 30–36
theorem coeff_dualCoefficientPolynomial (φ : Module.Dual K E) (I : WittMultiIndex dep) :
    (dualCoefficientPolynomial t φ).coeff I = φ (t I) := by
  classical
  rw [dualCoefficientPolynomial, coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finsupp.notMem_support_iff.mp h, map_zero]

-- Project 11 · P.M21505 · lines 38–40
theorem support_dualCoefficientPolynomial (φ : Module.Dual K E) :
    (dualCoefficientPolynomial t φ).support ⊆ t.support := fun I hI => by
  rw [MvPolynomial.mem_support_iff, coeff_dualCoefficientPolynomial] at hI
  exact Finsupp.mem_support_iff.mpr fun h => hI (by rw [h, map_zero])

-- Project 11 · P.M21505 · lines 43–45
theorem eval_dualCoefficientPolynomial (φ : Module.Dual K E) (y : WittFamily p ι K) :
    evalWitt K dep y (dualCoefficientPolynomial t φ) = φ (operatorValue p K t y) := by
  rw [eval_polynomial_sum y _ (support_dualCoefficientPolynomial φ), operatorValue, Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl fun I _ => by
    rw [coeff_dualCoefficientPolynomial, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]

-- Project 11 · P.M21505 · lines 47–50
theorem mapFamily_algebraMap_self (y : WittFamily p ι K) :
    mapFamily (algebraMap K K) y = y := by
  funext l
  refine WittVector.ext fun j => ?_
  simp [mapFamily, WittVector.map_coeff]

-- Project 11 · P.M21505 · lines 52–63
theorem exists_coefficient_polynomial {A : Type} [CommRing A]
    (t : WittMultiIndex dep →₀ E) (f : A →+* E) (hf : Function.Injective f)
    (h : ∀ I, ∃ a, f a = t I) :
    ∃ T : WittCoordinatePolynomial A dep, T.support ⊆ t.support ∧ ∀ I, f (T.coeff I) = t I := by
  classical
  choose a ha using h
  have hT : ∀ I, f ((∑ L ∈ t.support, monomial L (a L) : WittCoordinatePolynomial A dep).coeff I) = t I := fun I => by
    rw [coeff_sum]
    simp only [coeff_monomial, Finset.sum_ite_eq']
    split_ifs with hI
    · exact ha I
    · rw [Finsupp.notMem_support_iff.mp hI, map_zero]
  refine ⟨_, fun I hI => Finsupp.mem_support_iff.mpr fun h0 =>
    MvPolynomial.mem_support_iff.mp hI (hf ?_), hT⟩
  rw [hT, h0, map_zero]

variable [Infinite K]

-- Project 11 · P.M21505 · lines 67–71
theorem translate_dualCoefficientPolynomial (h : WittOperatorRepresentation p K t)
    (φ : Module.Dual K E) (y : WittFamily p ι K) :
    LocalEstimate.translateWitt dep K y (dualCoefficientPolynomial t φ) =
      dualCoefficientPolynomial t (φ ∘ₗ LinearMap.mulLeft K (operatorValue p K t y)) :=
  polynomial_eq_of_witt_evaluations (p := p) fun x => by
    rw [LocalEstimate.eval_translate, mapFamily_algebraMap_self,
      eval_dualCoefficientPolynomial, eval_dualCoefficientPolynomial, h.add]
    rfl

-- Project 11 · P.M21505 · lines 73–77
theorem derivative_dualCoefficientPolynomial (h : WittOperatorRepresentation p K t)
    (φ : Module.Dual K E) (J : WittMultiIndex dep) :
    wittDerivative p K J (dualCoefficientPolynomial t φ) =
      dualCoefficientPolynomial t (φ ∘ₗ LinearMap.mulRight K (t J)) :=
  polynomial_eq_of_witt_evaluations (p := p) fun y => by
    rw [← LocalEstimate.coeff_translate, translate_dualCoefficientPolynomial h,
      coeff_dualCoefficientPolynomial, eval_dualCoefficientPolynomial]
    rfl

-- Project 11 · P.M21505 · lines 79–86
theorem operator_representation_convolution (h : WittOperatorRepresentation p K t)
    (I J : WittMultiIndex dep) :
    t I * t J = ∑ L ∈ t.support, integerDerivativeCoefficient p I J L • t L := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K]
  intro φ
  have h1 := derivative_coeff_integer_sum (p := p) I J (dualCoefficientPolynomial t φ)
    (support_dualCoefficientPolynomial φ)
  rw [derivative_dualCoefficientPolynomial h, coeff_dualCoefficientPolynomial] at h1
  rw [map_sub, map_sum, sub_eq_zero]
  refine h1.trans (Finset.sum_congr rfl fun L _ => ?_)
  rw [coeff_dualCoefficientPolynomial, map_zsmul]

-- Project 11 · P.M62496 · lines 37–38
def operatorDegreeSpan (p : ℕ) (K : Type) [Field K] {E : Type} [Ring E]
    [Algebra K E] (t : WittMultiIndex dep →₀ E) (S : (ι → ℕ) → Prop) :
    Submodule K E :=
  Submodule.span K {x | ∃ I, S (slotDegree p I) ∧ x = t I}

-- Project 11 · P.M62172 · lines 58–60
theorem WittOperatorRepresentation.coefficients_commute
    (h : WittOperatorRepresentation p K t) (I J : WittMultiIndex dep) :
    Commute (t I) (t J) := by
  rw [Commute, SemiconjBy, operator_representation_convolution h, operator_representation_convolution h]
  exact Finset.sum_congr rfl fun L _ => by rw [integer_derivative_coefficient_symmetry]

-- Project 11 · P.M62172 · lines 62–67
theorem WittOperatorRepresentation.mul_mem_operatorDegreeSpan
    (h : WittOperatorRepresentation p K t)
    {S S' S'' : (ι → ℕ) → Prop}
    (hS : ∀ w w', S w → S' w' → S'' (w + w'))
    {x y : E} (hx : x ∈ operatorDegreeSpan p K t S)
    (hy : y ∈ operatorDegreeSpan p K t S') :
    x * y ∈ operatorDegreeSpan p K t S'' := by
  refine mul_mem_span_of_generators ?_ hx hy
  rintro _ ⟨I, hI, rfl⟩ _ ⟨J, hJ, rfl⟩
  rw [operator_representation_convolution h]
  exact integer_derivative_sum_mem I J _ fun L hL =>
    Submodule.subset_span ⟨L, hL ▸ hS _ _ hI hJ, rfl⟩

-- Project 11 · P.M62172 · lines 69–89
theorem WittOperatorRepresentation.exists_multiplicative_polynomial
    (h : WittOperatorRepresentation p K t) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra K A) (f : A →ₐ[K] E)
      (T : WittCoordinatePolynomial A dep), Function.Injective f ∧
      MultiplicativeWittPolynomial p T ∧ (∀ I, f (T.coeff I) = t I) ∧
      ∀ y : WittFamily p ι K,
        f (evalWitt A dep (mapFamily (algebraMap K A) y) T) = operatorValue p K t y := by
  have hcomm : IsMulCommutative (Algebra.adjoin K (Set.range t)) := by
    refine Algebra.isMulCommutative_adjoin K ?_
    rintro _ ⟨I, rfl⟩ _ ⟨J, rfl⟩ _
    exact h.coefficients_commute I J
  let A : Type := Algebra.adjoin K (Set.range t)
  let _ : CommRing A := { (inferInstance : Ring A) with mul_comm := hcomm.is_comm.comm }
  let f : A →ₐ[K] E := (Algebra.adjoin K (Set.range t)).val
  have hf : Function.Injective f := Subtype.val_injective
  obtain ⟨T, hs, hT⟩ := exists_coefficient_polynomial t (f : A →+* E) hf
    fun I => ⟨⟨t I, Algebra.subset_adjoin ⟨I, rfl⟩⟩, rfl⟩
  replace hT : ∀ I, f (T.coeff I) = t I := hT
  refine ⟨A, inferInstance, inferInstance, f, T, hf,
    ⟨hf ?_, fun S _ _ => witt_multiplicativity_of_derivative_eigen fun J => ?_⟩,
    hT, fun y => ?_⟩
  · rw [constantCoeff_eq, hT, h.zero, map_one]
  · refine MvPolynomial.ext _ _ fun I => hf ?_
    rw [derivative_coeff_integer_sum I J T hs, coeff_C_mul, mul_comm, map_mul,
      hT, hT, operator_representation_convolution h, map_sum]
    exact Finset.sum_congr rfl fun L _ => by rw [map_zsmul, hT]
  · rw [eval_polynomial_sum _ T hs, map_sum, operatorValue, Finsupp.sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [eval_monomial_map_family, smul_eq_mul, mul_comm, map_mul, hT,
      AlgHom.commutes, Algebra.smul_def]

end GeneralRepresentation

-- Project 11 · P.M62172 · v343950 · adapted
-- The coefficient algebra satisfies the universal multiplicative law.
theorem bounded_multiplicative_witt_polynomial (N : ℝ) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra K A)
      (f : A →ₐ[K] Module.End K (weightAtMost p dep K 1 N))
      (T : WittCoordinatePolynomial A dep), Function.Injective f ∧
      MultiplicativeWittPolynomial p T ∧
      (∀ I, f (T.coeff I) = boundedDerivativeOperators p dep K N I) := by
  obtain ⟨A, _, _, f, T, hf, hT⟩ := bounded_coefficient_algebra (p := p) (K := K) (dep := dep) N
  have h0 : constantCoeff T = 1 := hf (by
    rw [constantCoeff_eq, hT, map_one]
    exact (bounded_operator_representation (p := p) (K := K) (dep := dep) N).zero)
  have he := coefficient_polynomial_eigen_of_base_change N f hf T hT
    (fun I J L => by rw [monomial_derivative_integer_coefficient, monomial_derivative_integer_coefficient, map_intCast])
  exact ⟨A, inferInstance, inferInstance, f, T, hf,
    multiplicative_witt_of_derivative_eigen h0 he, hT⟩


end MultiplicativePolynomial

end RationalAbcReading.Elimination
