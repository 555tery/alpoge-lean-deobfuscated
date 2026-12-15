/- Reading edition
Flattens truncated coefficient data into finitely supported integer vectors, bounds their
norms, and applies an integer linear algebra bound to obtain an auxiliary polynomial with
controlled integer coefficients and multipliers.
-/

import Mathlib
import P.AdditionalResults.R.RationalAuxiliaryPolynomialByDivision
import P.AdditionalResults.P.PolynomialCoefficientNormAndDegreeBounds
import P.AdditionalResults.B.BoundedIntegralRelationsViaGramMatrices

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.E.AuxiliaryConstruction3

open MvPolynomial CyclicIsogenyBounds.G

noncomputable section

theorem exists_small_integer_solution {ι J : Type} [Fintype J] (h : ℕ) (Ψ : J → ι →₀ ℤ) (k₀ : J)
    (hn : ∀ k, finsuppCoeffNorm (Ψ k) ≤ 2 ^ h)
    (hex : ∃ v : J → ℚ, v k₀ ≠ 0 ∧ ∀ x : ι, ∑ k, v k * (Ψ k x : ℚ) = 0) :
    ∃ w : J → ℤ, w k₀ ≠ 0 ∧ (∀ k, |w k| ≤ 2 ^ (Fintype.card J * (2 * h + Fintype.card J))) ∧
      ∀ x : ι, ∑ k, w k * Ψ k x = 0 := by
  classical
  let e := Fintype.equivFin J
  obtain ⟨v, hVSpec, hWitness⟩ := hex
  obtain ⟨w, hw0, hwb, hw⟩ := CyclicIsogenyBounds.G.exists_bounded_integer_relation ι (Fintype.card J) h (fun i => Ψ (e.symm i)) (e k₀)
    (fun i => hn _) ⟨fun i => v (e.symm i), by simpa using hVSpec, fun x => by
      show ∑ i, v (e.symm i) * (Ψ (e.symm i) x : ℚ) = 0
      rw [Equiv.sum_comp e.symm (fun k => v k * (Ψ k x : ℚ))]; exact hWitness x⟩
  refine ⟨fun k => w (e k), hw0, fun k => hwb _, fun x => ?_⟩
  have h2 := Equiv.sum_comp e (fun i => w i * Ψ (e.symm i) x)
  simp only [Equiv.symm_apply_apply] at h2
  rw [h2]; exact hw x

def flattenCoeffs {n : ℕ} (T : ℕ) (P : Polynomial (MvPolynomial (Fin n) ℤ)) :
    ((_ : ℕ) × (Fin n →₀ ℕ)) →₀ ℤ :=
  Finsupp.onFinset ((Finset.range T).sigma fun i => (P.coeff i).support)
    (fun x => if x.1 < T then (P.coeff x.1).coeff x.2 else 0) (by
      intro x hx
      rw [Finset.mem_sigma, Finset.mem_range]
      split_ifs at hx with h
      · exact ⟨h, mem_support_iff.mpr hx⟩
      · exact absurd rfl hx)

theorem flattenCoeffs_apply {n : ℕ} (T : ℕ) (P : Polynomial (MvPolynomial (Fin n) ℤ))
    (x : (_ : ℕ) × (Fin n →₀ ℕ)) :
    flattenCoeffs T P x = if x.1 < T then (P.coeff x.1).coeff x.2 else 0 := by
  unfold flattenCoeffs; rw [Finsupp.onFinset_apply]

theorem norm_flattenCoeffs_le {n : ℕ} (T : ℕ) (P : Polynomial (MvPolynomial (Fin n) ℤ)) :
    finsuppCoeffNorm (flattenCoeffs T P) ≤ ∑ i ∈ Finset.range T, mvPolynomialCoeffNorm (P.coeff i) := by
  classical
  unfold finsuppCoeffNorm mvPolynomialCoeffNorm
  calc ∑ x ∈ (flattenCoeffs T P).support, ((flattenCoeffs T P) x).natAbs
      ≤ ∑ x ∈ (Finset.range T).sigma (fun i => (P.coeff i).support), ((flattenCoeffs T P) x).natAbs :=
        Finset.sum_le_sum_of_subset (by unfold flattenCoeffs; exact Finsupp.support_onFinset_subset)
    _ = ∑ i ∈ Finset.range T, ∑ c ∈ (P.coeff i).support, ((P.coeff i).coeff c).natAbs := by
        rw [Finset.sum_sigma]
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro c _
        rw [flattenCoeffs_apply, if_pos (Finset.mem_range.mp hi)]

theorem coeffNorm_zero {n : ℕ} : mvPolynomialCoeffNorm (0 : MvPolynomial (Fin n) ℤ) = 0 := by simp [mvPolynomialCoeffNorm]

theorem sum_range_coeffNorm_le_support {n : ℕ} (T : ℕ) (P : Polynomial (MvPolynomial (Fin n) ℤ)) :
    ∑ i ∈ Finset.range T, mvPolynomialCoeffNorm (P.coeff i) ≤ ∑ i ∈ P.support, mvPolynomialCoeffNorm (P.coeff i) := by
  classical
  calc ∑ i ∈ Finset.range T, mvPolynomialCoeffNorm (P.coeff i)
      ≤ ∑ i ∈ Finset.range T ∪ P.support, mvPolynomialCoeffNorm (P.coeff i) :=
        Finset.sum_le_sum_of_subset Finset.subset_union_left
    _ = ∑ i ∈ P.support, mvPolynomialCoeffNorm (P.coeff i) := by
        symm
        apply Finset.sum_subset Finset.subset_union_right
        intro x _ hx
        rw [Polynomial.notMem_support_iff.mp hx, coeffNorm_zero]

theorem norm_flatten_C_le {n : ℕ} (T : ℕ) (p : MvPolynomial (Fin n) ℤ) :
    finsuppCoeffNorm (flattenCoeffs T (Polynomial.C p)) ≤ mvPolynomialCoeffNorm p := by
  refine le_trans (norm_flattenCoeffs_le T _) (le_trans (sum_range_coeffNorm_le_support T _) ?_)
  refine le_trans (Finset.sum_le_sum_of_subset (Polynomial.support_C_subset p)) ?_
  simp

theorem norm_flatten_monomial_mul_le {n : ℕ} (T i' : ℕ) (s : Fin n →₀ ℕ)
    (P : Polynomial (MvPolynomial (Fin n) ℤ)) :
    finsuppCoeffNorm (flattenCoeffs T (Polynomial.monomial i' (monomial s 1) * P)) ≤
      ∑ k ∈ P.support, mvPolynomialCoeffNorm (P.coeff k) := by
  refine le_trans (norm_flattenCoeffs_le T _) ?_
  have hCoeffBound : ∀ i, mvPolynomialCoeffNorm ((Polynomial.monomial i' (monomial s 1) * P).coeff i) ≤
      if i' ≤ i then mvPolynomialCoeffNorm (P.coeff (i - i')) else 0 := by
    intro i
    rw [coeff_monomial_mul2]
    split_ifs
    · refine le_trans (Bounds20.coeff_norm_mul_le4 _ _) ?_
      rw [Bounds20.coeff_norm_monomial4]; simp
    · simp [coeffNorm_zero]
  refine le_trans (Finset.sum_le_sum fun i _ => hCoeffBound i) ?_
  calc ∑ i ∈ Finset.range T, (if i' ≤ i then mvPolynomialCoeffNorm (P.coeff (i - i')) else 0)
      ≤ ∑ i ∈ Finset.range (i' + T), (if i' ≤ i then mvPolynomialCoeffNorm (P.coeff (i - i')) else 0) :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_add_left _ _))
    _ = ∑ k ∈ Finset.range T, mvPolynomialCoeffNorm (P.coeff k) := by
        rw [Finset.sum_range_add]
        rw [Finset.sum_eq_zero (fun i hi => if_neg (by simp at hi; omega)), zero_add]
        apply Finset.sum_congr rfl
        intro k _
        rw [if_pos (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    _ ≤ _ := sum_range_coeffNorm_le_support T P

def ThetaSpecialSetSpecification {n : ℕ} (z0 T : ℕ) (supp : Fin n × ℕ → Finset (Fin n →₀ ℕ)) :
    Finset ((_ : Fin n × ℕ) × (Fin n →₀ ℕ)) :=
  (upperIndices (n := n) z0 ×ˢ Finset.range T).sigma supp

def multiplierPoly {R : Type} [CommRing R] {n : ℕ} (T : ℕ) (supp : Fin n × ℕ → Finset (Fin n →₀ ℕ))
    (a : ((_ : Fin n × ℕ) × (Fin n →₀ ℕ)) → R) (j : Fin n) : Polynomial (MvPolynomial (Fin n) R) :=
  ∑ i ∈ Finset.range T, Polynomial.monomial i (∑ s ∈ supp (j, i), monomial s (a ⟨(j, i), s⟩))

theorem coeff_monomial_mul_scalar {R : Type} [CommRing R] {n : ℕ} (i' i : ℕ) (s c : Fin n →₀ ℕ) (r : R)
    (P : Polynomial (MvPolynomial (Fin n) R)) :
    ((Polynomial.monomial i' (monomial s r) * P).coeff i).coeff c =
      r * ((Polynomial.monomial i' (monomial s 1) * P).coeff i).coeff c := by
  rw [coeff_monomial_mul2, coeff_monomial_mul2]
  split_ifs
  · rw [coeff_monomial_mul', coeff_monomial_mul']; split_ifs <;> simp
  · simp

theorem coeff_sum_multiplier {R : Type} [CommRing R] {n : ℕ} (z0 T : ℕ)
    (supp : Fin n × ℕ → Finset (Fin n →₀ ℕ)) (a : ((_ : Fin n × ℕ) × (Fin n →₀ ℕ)) → R)
    (Q : Fin n → Polynomial (MvPolynomial (Fin n) R)) (i : ℕ) (c : Fin n →₀ ℕ) :
    ((∑ j ∈ upperIndices (n := n) z0, multiplierPoly T supp a j * Q j).coeff i).coeff c =
      ∑ t ∈ ThetaSpecialSetSpecification z0 T supp,
        a t * ((Polynomial.monomial t.1.2 (monomial t.2 1) * Q t.1.1).coeff i).coeff c := by
  rw [ThetaSpecialSetSpecification, Finset.sum_sigma, Finset.sum_product]
  simp only [multiplierPoly, map_sum, Finset.sum_mul, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro i' _
  apply Finset.sum_congr rfl; intro s _
  exact coeff_monomial_mul_scalar _ _ _ _ _ _

theorem coeff_multiplierPoly {R : Type} [CommRing R] {n : ℕ} (T : ℕ)
    (supp : Fin n × ℕ → Finset (Fin n →₀ ℕ)) (a : ((_ : Fin n × ℕ) × (Fin n →₀ ℕ)) → R)
    (j : Fin n) (k : ℕ) :
    (multiplierPoly T supp a j).coeff k =
      if k < T then ∑ s ∈ supp (j, k), monomial s (a ⟨(j, k), s⟩) else 0 := by
  simp [multiplierPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq']

theorem coeff_sum_monomial4 {R : Type} [CommRing R] {n : ℕ} (S : Finset (Fin n →₀ ℕ))
    (b : (Fin n →₀ ℕ) → R) (m : Fin n →₀ ℕ) :
    (∑ s ∈ S, monomial s (b s)).coeff m = if m ∈ S then b m else 0 := by
  simp [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']

theorem totalDegree_sum_monomial_le2 {R : Type} [CommRing R] {n : ℕ} (S : Finset (Fin n →₀ ℕ))
    (b : (Fin n →₀ ℕ) → R) (B : ℕ) (hS : ∀ s ∈ S, s.degree ≤ B) :
    (∑ s ∈ S, monomial s (b s)).totalDegree ≤ B := by
  refine le_trans (totalDegree_finsetSum _ _) (Finset.sup_le fun s hs => ?_)
  exact le_trans (totalDegree_monomial_le _ _) (hS s hs)

theorem support_card_le_of_degree_sum_le {R : Type} [CommSemiring R] {n : ℕ} (p : MvPolynomial (Fin n) R) (B : ℕ)
    (h : p.totalDegree ≤ B) : p.support.card ≤ (B + 1) ^ n := by
  classical
  have : (Fintype.piFinset fun _ : Fin n => Finset.range (B + 1)).card = (B + 1) ^ n := by simp
  rw [← this]
  apply Finset.card_le_card_of_injOn (fun s : Fin n →₀ ℕ => (fun k => s k : Fin n → ℕ))
  · intro s hs
    simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range]
    intro k; have := le_totalDegree_of_mem_support2 hs k; omega
  · intro s _ t _ hst
    exact Finsupp.ext (fun k => congrFun hst k)

theorem coeff_mul_of_agree {S : Type} [CommSemiring S] (P Q R : Polynomial S) (i : ℕ)
    (h : ∀ k ≤ i, P.coeff k = Q.coeff k) : (P * R).coeff i = (Q * R).coeff i := by
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  apply Finset.sum_congr rfl
  intro x hx
  rw [h x.1 (by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hx; omega)]

theorem coeff_C_linear_combination {R : Type} [CommRing R] {n : ℕ} {I : Type} [Fintype I] (v : I → R)
    (Ψ : I → MvPolynomial (Fin n) R) (i : ℕ) (c : Fin n →₀ ℕ) :
    ((Polynomial.C (∑ ι, v ι • Ψ ι)).coeff i).coeff c =
      ∑ ι, v ι * ((Polynomial.C (Ψ ι)).coeff i).coeff c := by
  simp only [Polynomial.coeff_C]
  split_ifs
  · simp [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul]
  · simp

theorem exists_integral_auxiliary_polynomial (n z0 T' ω D_one_pos h : ℕ) (Rel : Fin n → Polynomial (MvPolynomial (Fin n) ℤ))
    (I : Type) [Fintype I] (Ψ : I → MvPolynomial (Fin n) ℤ)
    (hL : ∀ j : Fin n, z0 ≤ j.val → IsLeadingNonconstant j ((Rel j).coeff 0))
    (hω : ∀ j : Fin n, z0 ≤ j.val → ∀ i, 1 ≤ i → ((Rel j).coeff i).totalDegree ≤ ω * i)
    (hΨ : ∀ ι, (Ψ ι).totalDegree ≤ D_one_pos)
    (hPsiNorm : ∀ ι, mvPolynomialCoeffNorm (Ψ ι) ≤ 2 ^ h)
    (hRelNorm : ∀ j : Fin n, z0 ≤ j.val → ∑ i ∈ (Rel j).support, mvPolynomialCoeffNorm ((Rel j).coeff i) ≤ 2 ^ h)
    (hcard : T' * (∏ j ∈ upperIndices (n := n) z0, ((Rel j).coeff 0).totalDegree) *
      (D_one_pos + ω * T' + 1) ^ z0 < Fintype.card I) :
    ∃ v : I → ℤ, v ≠ 0 ∧ (∀ ι, |v ι| ≤ 2 ^ ((Fintype.card I + n * T' * (D_one_pos + ω * T' + 1) ^ n) *
        (2 * h + (Fintype.card I + n * T' * (D_one_pos + ω * T' + 1) ^ n)))) ∧
      ∃ A : Fin n → Polynomial (MvPolynomial (Fin n) ℤ),
        (∀ j i, ((A j).coeff i).totalDegree ≤ D_one_pos + ω * i) ∧
        (∀ j i mon, |((A j).coeff i).coeff mon| ≤
          2 ^ ((Fintype.card I + n * T' * (D_one_pos + ω * T' + 1) ^ n) *
            (2 * h + (Fintype.card I + n * T' * (D_one_pos + ω * T' + 1) ^ n)))) ∧
        ∀ i < T', (Polynomial.C (∑ ι, v ι • Ψ ι) - ∑ j ∈ upperIndices (n := n) z0, A j * Rel j).coeff i = 0 := by
  classical
  let φ : MvPolynomial (Fin n) ℤ →+* MvPolynomial (Fin n) ℚ := MvPolynomial.map (Int.castRingHom ℚ)
  have hinj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  have hDegreePreserved : ∀ p : MvPolynomial (Fin n) ℤ, (φ p).totalDegree = p.totalDegree := by
    intro p; unfold MvPolynomial.totalDegree; rw [support_map_of_injective p hinj]
  let mappedRelations : Fin n → Polynomial (MvPolynomial (Fin n) ℚ) := fun j => (Rel j).map φ
  let mappedFamily2 : I → MvPolynomial (Fin n) ℚ := fun ι => φ (Ψ ι)
  have hConstCoeff : ∀ j : Fin n, z0 ≤ j.val → IsLeadingNonconstant j ((mappedRelations j).coeff 0) := by
    intro j hj
    obtain ⟨⟨hWitness, hc⟩, hd⟩ := hL j hj
    simp only [mappedRelations, Polynomial.coeff_map]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [vars_map_of_injective _ hinj]; exact hWitness
    · rw [hDegreePreserved, coeff_map]; simpa using hc
    · rw [hDegreePreserved]; exact hd
  have hCoeffDegLe : ∀ j : Fin n, z0 ≤ j.val → ∀ i, 1 ≤ i → ((mappedRelations j).coeff i).totalDegree ≤ ω * i := by
    intro j hj i hi; simp only [mappedRelations, Polynomial.coeff_map, hDegreePreserved]; exact hω j hj i hi
  have hFamilyDegLe : ∀ ι, (mappedFamily2 ι).totalDegree ≤ D_one_pos := by intro ι; simp only [mappedFamily2, hDegreePreserved]; exact hΨ ι
  have hProdBound : T' * (∏ j ∈ upperIndices (n := n) z0, ((mappedRelations j).coeff 0).totalDegree) *
      (D_one_pos + ω * T' + 1) ^ z0 < Fintype.card I := by
    simp only [mappedRelations, Polynomial.coeff_map, hDegreePreserved]; exact hcard
  obtain ⟨thetaCoord, hVNe, auxPolys, hRelationConclusion, hFamilyConclusion⟩ := exists_rational_auxiliary_polynomial ℚ n z0 T' ω D_one_pos mappedRelations I mappedFamily2 hConstCoeff hCoeffDegLe hFamilyDegLe hProdBound
  obtain ⟨ι₀, hNeAt⟩ := Function.ne_iff.mp hVNe
  let supp : Fin n × ℕ → Finset (Fin n →₀ ℕ) := fun p => ((auxPolys p.1).coeff p.2).support
  let zeroIndexSet := ThetaSpecialSetSpecification z0 T' supp
  let col : I ⊕ zeroIndexSet → ((_ : ℕ) × (Fin n →₀ ℕ)) →₀ ℤ :=
    Sum.elim (fun ι => flattenCoeffs T' (Polynomial.C (Ψ ι)))
      (fun t => flattenCoeffs T' (Polynomial.monomial t.1.1.2 (monomial t.1.2 1) * Rel t.1.1.1))
  have hSuppSpec : ∀ t ∈ zeroIndexSet, z0 ≤ t.1.1.val ∧ t.1.2 < T' ∧ t.2 ∈ supp t.1 := by
    intro t ht
    simp only [zeroIndexSet, ThetaSpecialSetSpecification, Finset.mem_sigma, Finset.mem_product, Finset.mem_range, mem_upperIndices_iff] at ht
    exact ⟨ht.1.1, ht.1.2, ht.2⟩
  have hn : ∀ k, finsuppCoeffNorm (col k) ≤ 2 ^ h := by
    rintro (ι | t)
    · exact le_trans (norm_flatten_C_le T' _) (hPsiNorm ι)
    · exact le_trans (norm_flatten_monomial_mul_le T' _ _ _) (hRelNorm _ (hSuppSpec t.1 t.2).1)
  let coeffAt : ((_ : Fin n × ℕ) × (Fin n →₀ ℕ)) → ℚ := fun t => ((auxPolys t.1.1).coeff t.1.2).coeff t.2
  let colVector : I ⊕ zeroIndexSet → ℚ := Sum.elim thetaCoord (fun t => -coeffAt t.1)
  have hcast : ∀ (P : Polynomial (MvPolynomial (Fin n) ℤ)) (i : ℕ) (c : Fin n →₀ ℕ),
      (((P.coeff i).coeff c : ℤ) : ℚ) = ((P.map φ).coeff i).coeff c := by
    intro P i c; simp [φ, Polynomial.coeff_map, MvPolynomial.coeff_map]
  have hCoeffBound12 : ∀ (i' : ℕ) (s : Fin n →₀ ℕ) (P : Polynomial (MvPolynomial (Fin n) ℤ)),
      (Polynomial.monomial i' (monomial s 1) * P).map φ = Polynomial.monomial i' (monomial s 1) * P.map φ := by
    intro i' s P; simp [φ, Polynomial.map_mul, Polynomial.map_monomial, MvPolynomial.map_monomial]
  have hrel : ∀ x, ∑ k, colVector k * ((col k x : ℤ) : ℚ) = 0 := by
    rintro ⟨i, c⟩
    rw [Fintype.sum_sum_type]
    simp only [colVector, col, Sum.elim_inl, Sum.elim_inr, flattenCoeffs_apply]
    by_cases hi : i < T'
    · simp only [if_pos hi, hcast, hCoeffBound12, Polynomial.map_C]
      rw [Finset.sum_coe_sort zeroIndexSet (fun t : (_ : Fin n × ℕ) × (Fin n →₀ ℕ) => -coeffAt t *
        ((Polynomial.monomial t.1.2 (monomial t.2 (1 : ℚ)) * Polynomial.map φ (Rel t.1.1)).coeff i).coeff c)]
      have hA' : ((∑ j ∈ upperIndices (n := n) z0, multiplierPoly T' supp coeffAt j * mappedRelations j).coeff i) =
          ((∑ j ∈ upperIndices (n := n) z0, auxPolys j * mappedRelations j).coeff i) := by
        rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
        apply Finset.sum_congr rfl; intro j _
        apply coeff_mul_of_agree; intro k hk
        rw [coeff_multiplierPoly, if_pos (by omega)]
        exact support_sum_monomial_coeff _
      have hE := congrArg (fun p => p.coeff c) (hFamilyConclusion i hi)
      simp only [Polynomial.coeff_sub, MvPolynomial.coeff_sub, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hE
      rw [← hA', coeff_sum_multiplier, coeff_C_linear_combination] at hE
      simp only [neg_mul, Finset.sum_neg_distrib]
      simpa [mappedFamily2, mappedRelations, zeroIndexSet, sub_eq_add_neg] using hE
    · simp [if_neg hi]
  obtain ⟨w, hw0, hwb, hw⟩ := exists_small_integer_solution h col (Sum.inl ι₀) hn ⟨colVector, by simpa [colVector] using hNeAt, hrel⟩
  let uniqueLift : ((_ : Fin n × ℕ) × (Fin n →₀ ℕ)) → ℤ :=
    fun x => if hx : x ∈ zeroIndexSet then w (Sum.inr ⟨x, hx⟩) else 0
  have hRightEval : ∀ t : zeroIndexSet, uniqueLift t.1 = w (Sum.inr t) := fun t => by simp [uniqueLift, t.2]
  have hCardBound : Fintype.card (I ⊕ zeroIndexSet) ≤ Fintype.card I + n * T' * (D_one_pos + ω * T' + 1) ^ n := by
    rw [Fintype.card_sum, Fintype.card_coe]
    apply Nat.add_le_add_left
    simp only [zeroIndexSet, ThetaSpecialSetSpecification]
    rw [Finset.card_sigma]
    calc ∑ p ∈ upperIndices (n := n) z0 ×ˢ Finset.range T', (supp p).card
        ≤ ∑ p ∈ upperIndices (n := n) z0 ×ˢ Finset.range T', (D_one_pos + ω * T' + 1) ^ n := by
          apply Finset.sum_le_sum; intro p hp
          rw [Finset.mem_product, Finset.mem_range] at hp
          apply support_card_le_of_degree_sum_le
          exact le_trans (hRelationConclusion p.1 p.2) (by have := Nat.mul_le_mul_left ω (le_of_lt hp.2); omega)
      _ = (upperIndices (n := n) z0).card * T' * (D_one_pos + ω * T' + 1) ^ n := by
          rw [Finset.sum_const, Finset.card_product, Finset.card_range, smul_eq_mul]
      _ ≤ n * T' * (D_one_pos + ω * T' + 1) ^ n := by
          apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right
          exact le_trans (Finset.card_le_univ _) (by simp)
  have hbound : ∀ k, |w k| ≤ 2 ^ ((Fintype.card I + n * T' * (D_one_pos + ω * T' + 1) ^ n) *
      (2 * h + (Fintype.card I + n * T' * (D_one_pos + ω * T' + 1) ^ n))) := fun k =>
    le_trans (hwb k) (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul hCardBound (by omega)))
  refine ⟨fun ι => w (Sum.inl ι), ?_, fun ι => hbound _,
    multiplierPoly T' supp (fun x => -uniqueLift x), ?_, ?_, ?_⟩
  · intro hWitness; exact hw0 (by simpa using congrFun hWitness ι₀)
  · intro j i
    rw [coeff_multiplierPoly]
    split_ifs
    · exact totalDegree_sum_monomial_le2 _ _ _ (fun s hs => le_trans (le_totalDegree hs) (hRelationConclusion j i))
    · simp
  · intro j i mon
    rw [coeff_multiplierPoly]
    split_ifs
    · rw [coeff_sum_monomial4]
      split_ifs
      · rw [abs_neg]
        by_cases hx : (⟨(j, i), mon⟩ : (_ : Fin n × ℕ) × (Fin n →₀ ℕ)) ∈ zeroIndexSet
        · simp only [uniqueLift, dif_pos hx]; exact hbound _
        · simp only [uniqueLift, dif_neg hx, abs_zero]; positivity
      · simp only [abs_zero]; positivity
    · simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, abs_zero]; positivity
  · intro i hi
    ext c
    have hG := hw ⟨i, c⟩
    rw [Fintype.sum_sum_type] at hG
    simp only [col, Sum.elim_inl, Sum.elim_inr, flattenCoeffs_apply, if_pos hi, ← hRightEval] at hG
    rw [Finset.sum_coe_sort zeroIndexSet (fun t : (_ : Fin n × ℕ) × (Fin n →₀ ℕ) => uniqueLift t *
      ((Polynomial.monomial t.1.2 (monomial t.2 (1 : ℤ)) * Rel t.1.1).coeff i).coeff c)] at hG
    rw [Polynomial.coeff_sub, MvPolynomial.coeff_sub, coeff_C_linear_combination, coeff_sum_multiplier]
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
    simp only [neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add]
    exact hG

end

end CyclicIsogenyBounds.E.AuxiliaryConstruction3

namespace CyclicIsogenyBounds.E

theorem integral_auxiliary_polynomial_holds : CyclicIsogenyBounds.E.IntegralAuxiliaryPolynomialExists := by
  intro n z0 T' ω D_one_pos h Rel I _ Ψ hL hω hΨ hPsiNorm hRelNorm hcard
  exact CyclicIsogenyBounds.E.AuxiliaryConstruction3.exists_integral_auxiliary_polynomial n z0 T' ω D_one_pos h Rel I Ψ hL hω hΨ hPsiNorm hRelNorm hcard

end CyclicIsogenyBounds.E
