/- Reading edition
Combines local jet divisibility, Witt evaluation identities and vanishing estimates to
establish the support condition for the sheared auxiliary quotient.
-/

import P.Arithmetic.F.FactoredQuotientMembershipCriteria
import P.CoordinateModels.S.SevenSlotEmbeddingControl

noncomputable section
namespace ArithmeticCore.A
open AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination
open AuxiliaryTheory.CoordinateModels (sig)
open AuxiliaryTheory.CoordinateModels.PrimeFactorGroups (ex ex_bounds)

namespace Auxiliary41

theorem ringHom_aeval_comm {A B ι : Type} [CommRing A] [CommRing B] (φ : A →+* B) (u : ι → A) (f : MvPolynomial ι ℤ) :
    φ (aeval u f) = aeval (fun i => φ (u i)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => simp [hf]

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem ev_ev_aeval_witt_variables2 {ι κ S : Type} [CommRing S] [Algebra K S] {n : ℕ} (z : CoordinateFamily p ι S) (f : κ → MvPolynomial ι ℤ)
    (Q : CoordPolynomial K fun _ : κ => n) :
    ev K (fun _ : ι => n) z (ev K (fun _ : κ => n) (fun k => aeval (wittVariables p (fun _ : ι => n) K) (f k)) Q) =
      ev K (fun _ : κ => n) (fun k => aeval z (f k)) Q := by
  rw [ev_map_eq]
  refine DFunLike.congr_fun (ev_eq_of_truncate_eq fun k => ?_) Q
  rw [CoordinateFamily.map, ringHom_aeval_comm, ringHom_aeval_comm, ringHom_aeval_comm]
  congr 2
  funext i
  exact truncate_map_ev_genericWitt (K := K) (dep := fun _ : ι => n) z i

theorem le_support_exponent_of_var_pow_dvd2 {ι : Type} {dep : ι → ℕ} {A : CoordPolynomial K dep} {v : CoordIndex dep} {M : ℕ} (h : X v ^ M ∣ A) {a : WittMultiIndex dep}
    (ha : a ∈ A.support) : M ≤ a v := by
  classical
  obtain ⟨B, rfl⟩ := h
  obtain ⟨b, hb, c, -, rfl⟩ := exists_add_of_mem_mul_support ha
  rw [X_pow_eq_monomial] at hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  simp

theorem single_add_mem_support_X_pow_mul2 {ι : Type} {dep : ι → ℕ} {Q : CoordPolynomial K dep} (v : CoordIndex dep) (k : ℕ) {a : WittMultiIndex dep}
    (ha : a ∈ Q.support) : Finsupp.single v k + a ∈ (X v ^ k * Q).support := by
  rw [mem_support_iff, X_pow_eq_monomial, coeff_monomial_mul, one_mul]
  exact mem_support_iff.1 ha

theorem coeff_zero_pow_dvd_of_jet_bound {S : Type} [CommRing S] [Algebra K S] {m e M : ℕ} {v : Fin 3} {g : ℝ} (z : CoordinateFamily p (Fin 3) S)
    {Q : CoordPolynomial K (constantDepth 2 (m + 1))} (hQ : ev K _ (localJetTuple p K m v e) Q ∈ supportLowerBound p K m g) (hM : (M : ℝ) ≤ g * (p : ℝ) ^ m) :
    (z 1).coeff 0 ^ M ∣ ev K (constantDepth 2 (m + 1)) (fun k => sig v e z (SevenSlotEmbedding.selectedCoordinates k)) Q := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 : X (parameterCoord m) ^ M ∣ ev K _ (localJetTuple p K m v e) Q := SevenSlotEmbedding.exists_X_pow_mul_of_support_le fun a ha => by
    have h2 : g ≤ (a (parameterCoord m) : ℝ) / (p : ℝ) ^ m := hQ ha
    rw [le_div_iff₀ (by positivity)] at h2
    exact_mod_cast hM.trans h2
  have h2 := map_dvd (ev K (constantDepth 3 (m + 1)) z) h1
  have key : ∀ {A : Type} [CommRing A] (y : Fin 3 → A) (k : Fin 2),
      aeval y (sig v e (X : Fin 3 → MvPolynomial (Fin 3) ℤ) (SevenSlotEmbedding.selectedCoordinates k)) = sig v e y (SevenSlotEmbedding.selectedCoordinates k) := by
    intro A _ y k
    have := SevenSlotEmbedding.map_sig v e (aeval y : MvPolynomial (Fin 3) ℤ →ₐ[ℤ] A).toRingHom X k
    simpa using this
  have h3 : localJetTuple p K m v e = fun k => aeval (wittVariables p (constantDepth 3 (m + 1)) K)
      (sig v e (X : Fin 3 → MvPolynomial (Fin 3) ℤ) (SevenSlotEmbedding.selectedCoordinates k)) := by
    funext k
    rw [key]
    fin_cases k <;> rfl
  rw [map_pow, ev_X, h3, ev_ev_aeval_witt_variables2] at h2
  simp only [key] at h2
  exact h2

variable {r m : ℕ}

theorem witt_variable_coeff_zero3 (y : AuxVar2 r) : (wittVariables p (auxVarDepth r m) K y).coeff 0 = X (auxZeroCoord y) := by
  simp [wittVariables, WittVector.coeff_mk, auxZeroCoord]

theorem frobenius_aux_var_eq_X_pow (y : AuxVar2 r) : frobeniusLiftVar p K r m y = X (auxZeroCoord y) ^ p ^ m := by
  rw [frobeniusLiftVar, wittFrobeniusSubstitution, aeval_X, witt_variable_coeff_zero3]
  rfl

theorem shear_forward_fixes_other_zero_coord {y : AuxVar2 r} (h0 : y ≠ AuxVar2.prodA) (h1 : y ≠ AuxVar2.base_specialization) : additiveCorrection p K r m (X (auxZeroCoord y)) = X (auxZeroCoord y) := by
  rw [additiveCorrection, ev_X]
  show (if y = AuxVar2.prodA then _ else if y = AuxVar2.base_specialization then _ else wittVariables p (auxVarDepth r m) K y).coeff 0 = _
  rw [if_neg h0, if_neg h1, witt_variable_coeff_zero3]

variable (p K r m) in
def base_proof : CoordinateFamily p (Fin 2) (CoordPolynomial K (auxVarDepth r m)) :=
  ![wittVariables p (auxVarDepth r m) K AuxVar2.unitA ^ r * aeval (wittVariables p (auxVarDepth r m) K) (auxTensorSum r),
    wittVariables p (auxVarDepth r m) K AuxVar2.unitB ^ r * aeval (wittVariables p (auxVarDepth r m) K) (auxTensorDifference r)]

theorem shear_forward_eval_aux_pair (P : CoordPolynomial K (constantDepth 2 (m + 1))) :
    additiveCorrection p K r m (ev K (constantDepth 2 (m + 1)) (auxiliaryWittPair p K r m) P) = ev K (constantDepth 2 (m + 1)) (base_proof p K r m + auxiliaryWittPair p K r m) P := by
  have h1 : auxiliaryWittPair p K r m = fun k => aeval (wittVariables p (auxVarDepth r m) K)
      ((![X AuxVar2.unitA ^ r * X AuxVar2.prodA, X AuxVar2.unitB ^ r * X AuxVar2.base_specialization] : Fin 2 → MvPolynomial (AuxVar2 r) ℤ) k) := by
    funext k
    fin_cases k <;> simp [auxiliaryWittPair]
  conv_lhs => rw [h1, additiveCorrection, ev_ev_aeval_witt_variables2]
  congr 2
  funext k
  fin_cases k
  · simp [base_proof, auxiliaryWittPair]
    ring
  · simp [base_proof, auxiliaryWittPair]
    ring

theorem aux_pair_witt_degree_bound (k : Fin 2) :
    WittAuxiliary.HasWittDegreeBound (vanishingFiltration (auxVarDepth r m) K (m + 1) {AuxVar2.prodA, AuxVar2.base_specialization} (0 : CoordinateFamily p (AuxVar2 r) K)) (-1) m (auxiliaryWittPair p K r m k) := by
  have h : ∀ y : AuxVar2 r, WittAuxiliary.HasWittDegreeBound (vanishingFiltration (auxVarDepth r m) K (m + 1) {AuxVar2.prodA, AuxVar2.base_specialization} (0 : CoordinateFamily p (AuxVar2 r) K))
      (if y ∈ ({AuxVar2.prodA, AuxVar2.base_specialization} : Finset (AuxVar2 r)) then -1 else 0) m (wittVariables p (auxVarDepth r m) K y) := fun y => by
    have := sub_const_vanishing_degree_bound (dep := auxVarDepth r m) (K := K) (n := m + 1) {AuxVar2.prodA, AuxVar2.base_specialization} (0 : CoordinateFamily p (AuxVar2 r) K) y
      (Nat.lt_succ_self m)
    simpa [CoordinateFamily.map] using this
  fin_cases k
  · exact (((h AuxVar2.unitA).pow r).mul (h AuxVar2.prodA)).of_eq2 (by simp)
  · exact (((h AuxVar2.unitB).pow r).mul (h AuxVar2.base_specialization)).of_eq2 (by simp)

theorem sig_pair_formulas {A : Type} [CommRing A] (e : ℕ) (x y z : A) :
    (fun k => sig 0 e ![x, y, z] (SevenSlotEmbedding.selectedCoordinates k)) = ![y ^ e * z, x] ∧
    (fun k => sig 1 e ![x, y, z] (SevenSlotEmbedding.selectedCoordinates k)) = ![x, y ^ e * z] ∧
    (fun k => sig 2 e ![x, y, z] (SevenSlotEmbedding.selectedCoordinates k)) = ![y ^ e * z - x, x] := by
  refine ⟨?_, ?_, ?_⟩ <;> funext k <;> fin_cases k <;> rfl

theorem exists_sig_for_tensor_pair {A : Type} [CommRing A] (w : AuxVar2 r → A) (v : Fin 3) (j : Fin (r ^ 2 + 1)) : ∃ z : Fin 3 → A,
    z 1 = w (AuxVar2.u v j) ∧ ![w AuxVar2.unitA ^ r * aeval w (auxTensorSum r), w AuxVar2.unitB ^ r * aeval w (auxTensorDifference r)] =
      fun k => sig v (ex r j) z (SevenSlotEmbedding.selectedCoordinates k) := by
  have h3 : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  obtain ⟨c, hc⟩ : ∃ c, aeval w (scale2 r v) = w (AuxVar2.u v j) ^ ex r j * c := by
    rw [scale2, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), map_mul, map_pow, aeval_X]
    exact ⟨_, rfl⟩
  have hEvalTensorSum : aeval w (auxTensorSum r) = aeval w (scale2 r 0) *
      (aeval w (scale2 r 2) * w (AuxVar2.q 1) + w AuxVar2.unitB ^ r * aeval w (scale2 r 1) * w (AuxVar2.q 2)) := by
    simp only [auxTensorSum, map_mul, map_add, map_pow, aeval_X]
  have hEvalTensorDiff : aeval w (auxTensorDifference r) = aeval w (scale2 r 1) *
      (aeval w (scale2 r 2) * w (AuxVar2.q 0) - w AuxVar2.unitA ^ r * aeval w (scale2 r 0) * w (AuxVar2.q 2)) := by
    simp only [auxTensorDifference, map_mul, map_sub, map_pow, aeval_X]
  rcases h3 with rfl | rfl | rfl
  · refine ⟨![w AuxVar2.unitB ^ r * aeval w (auxTensorDifference r), w (AuxVar2.u 0 j), c * w AuxVar2.unitA ^ r *
      (aeval w (scale2 r 2) * w (AuxVar2.q 1) + w AuxVar2.unitB ^ r * aeval w (scale2 r 1) * w (AuxVar2.q 2))], rfl, ?_⟩
    rw [(sig_pair_formulas _ _ _ _).1]
    congr 1
    rw [hEvalTensorSum, hc]
    ring
  · refine ⟨![w AuxVar2.unitA ^ r * aeval w (auxTensorSum r), w (AuxVar2.u 1 j), c * w AuxVar2.unitB ^ r *
      (aeval w (scale2 r 2) * w (AuxVar2.q 0) - w AuxVar2.unitA ^ r * aeval w (scale2 r 0) * w (AuxVar2.q 2))], rfl, ?_⟩
    rw [(sig_pair_formulas _ _ _ _).2.1]
    congr 2
    rw [hEvalTensorDiff, hc]
    ring
  · refine ⟨![w AuxVar2.unitB ^ r * aeval w (auxTensorDifference r), w (AuxVar2.u 2 j), c *
      (w AuxVar2.unitA ^ r * aeval w (scale2 r 0) * w (AuxVar2.q 1) + w AuxVar2.unitB ^ r * aeval w (scale2 r 1) * w (AuxVar2.q 0))], rfl, ?_⟩
    rw [(sig_pair_formulas _ _ _ _).2.2]
    congr 1
    rw [hEvalTensorSum, hEvalTensorDiff, hc]
    ring

theorem exists_witt_family_sig_eq_base (v : Fin 3) (j : Fin (r ^ 2 + 1)) : ∃ z : CoordinateFamily p (Fin 3) (CoordPolynomial K (auxVarDepth r m)),
    z 1 = wittVariables p (auxVarDepth r m) K (AuxVar2.u v j) ∧ base_proof p K r m = fun k => sig v (ex r j) z (SevenSlotEmbedding.selectedCoordinates k) :=
  exists_sig_for_tensor_pair (wittVariables p (auxVarDepth r m) K) v j

theorem scaled_exponent_gap_le {T e l s m x : ℝ} (hT : T = 8 * (m + 1) ^ 2) (he : 2 ≤ e) (hs : 0 ≤ s) (hm : 0 ≤ m) (hx : x ≤ 1) :
    (e - 1) * (T * (l - (2 * s + 1))) ≤ T * ((e - 1) * l - s * e) - (e + m + 1) * x := by
  have h1 : (e + m + 1) * x ≤ e + m + 1 := mul_le_of_le_one_right (by linarith) hx
  have h2 : 8 * m + 8 ≤ T := by nlinarith
  have h3 : (8 * m + 8) * (e - 1) ≤ T * (e - 1) := mul_le_mul_of_nonneg_right h2 (by linarith)
  have h4 : 0 ≤ T * (s * (e - 2)) := mul_nonneg (by linarith) (mul_nonneg hs (by linarith))
  have h5 : 0 ≤ m * (e - 2) := mul_nonneg hm (by linarith)
  nlinarith

theorem shearedSupportCondition.field_point_ext_of_base_change {s l : ℕ} {y : AuxVar2 r} (h0 : y ∉ ({AuxVar2.prodA, AuxVar2.base_specialization} : Finset (AuxVar2 r))) (h1 : ∀ v j, y ≠ AuxVar2.u v j)
    {N : ℕ} {a : WittMultiIndex (auxVarDepth r m)} (h : shearedSupportCondition p r s l m (Finsupp.single (auxZeroCoord y) N + a)) : shearedSupportCondition p r s l m a := by
  rcases h with h | h
  · left
    have e : indexWeight p (indicatorWeight2 ({AuxVar2.prodA, AuxVar2.base_specialization} : Finset (AuxVar2 r))) (Finsupp.single (auxZeroCoord (m := m) y) N) = 0 := by
      rw [indexWeight, Finsupp.weight_single]
      show N • (indicatorWeight2 _ y * _) = 0
      rw [indicatorWeight2, if_neg h0, zero_mul, smul_zero]
    rwa [multiIndexWeight_add, e, zero_add] at h
  · right
    intro v j hj
    have ne : auxZeroCoord (m := m) (AuxVar2.u v j) ≠ auxZeroCoord y := fun e => h1 v j (congrArg (fun x => x.1.1) e).symm
    have := h v j hj
    rwa [Finsupp.add_apply, Finsupp.single_eq_of_ne ne, zero_add] at this

end Auxiliary41
open Auxiliary41

theorem sheared_quotient_support : shearedQuotientSupport := by
  classical
  intro p _ r s l m P CoordinateFamily hr hl _ hP hE a ha
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 := congrArg (additiveCorrection p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) r m) hE
  rw [shear_forward_eval_aux_pair, ev_add_taylor _ _ P subset_rfl, frobenius_aux_var_eq_X_pow, frobenius_aux_var_eq_X_pow, map_mul, map_pow, map_mul, map_pow, map_pow,
    shear_forward_fixes_other_zero_coord (by simp) (by simp), shear_forward_fixes_other_zero_coord (by simp) (by simp), mul_pow, ← pow_mul, ← pow_mul, mul_assoc] at h1
  have h2 := single_add_mem_support_X_pow_mul2 (auxZeroCoord AuxVar2.unitA) (p ^ m * unitFactorExponent r s l m)
    (single_add_mem_support_X_pow_mul2 (auxZeroCoord AuxVar2.unitB) (p ^ m * unitFactorExponent r s l m) ha)
  rw [← h1] at h2
  refine shearedSupportCondition.field_point_ext_of_base_change (y := AuxVar2.unitB) (N := p ^ m * unitFactorExponent r s l m) (by simp) (by simp)
    (shearedSupportCondition.field_point_ext_of_base_change (y := AuxVar2.unitA) (N := p ^ m * unitFactorExponent r s l m) (by simp) (by simp) ?_)
  generalize Finsupp.single (auxZeroCoord AuxVar2.unitA) (p ^ m * unitFactorExponent r s l m) + (Finsupp.single (auxZeroCoord AuxVar2.unitB) (p ^ m * unitFactorExponent r s l m) + a) = a'
    at h2 ⊢
  obtain ⟨I, -, hI⟩ := Finset.mem_biUnion.1 (support_sum h2)
  by_cases hd : 1 ≤ indexWeight p 1 I
  · left
    obtain ⟨b, -, c, hc, rfl⟩ := exists_add_of_mem_mul_support hI
    have h3 := SevenSlotEmbedding.translate_ev_monomial_mem_weightAtLeast (dep := auxVarDepth r m) (fun _ => le_rfl) (aux_pair_witt_degree_bound (p := p)
      (K := AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) (r := r) (m := m)) I
    rw [translate_witt_zero, AlgHom.id_apply] at h3
    have h4 := mem_weightedDegGeOne.1 h3 c hc
    have h5 := indexWeight_nonneg (p := p) (SevenSlotEmbedding.indicatorWeight_nonneg ({AuxVar2.prodA, AuxVar2.base_specialization} : Finset (AuxVar2 r))) b
    rw [multiIndexWeight_add]
    linarith
  · right
    intro v j hj
    obtain ⟨z, hz, hb⟩ := exists_witt_family_sig_eq_base (p := p) (K := AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) (m := m) v j
    have h3 := mem_vanishingConditions_iff.1 ((mem_auxiliary_space_iff.1 hP).2 v (ex r j) (by omega) (ex_bounds (by omega) j).2) I
    have h4 := coeff_zero_pow_dvd_of_jet_bound (M := (ex r j - 1) * (baseMultiplicity m * (l - (2 * s + 1))) * p ^ m) z h3 (by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub hl]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have := scaled_exponent_gap_le (T := baseMultiplicity m) (e := ex r j) (l := l) (s := s) (m := m) (x := indexWeight p 1 I)
        (by rw [baseMultiplicity]; push_cast; ring) (by exact_mod_cast hj) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (not_le.1 hd).le
      rw [baseMultiplicity] at this ⊢
      push_cast at this ⊢
      linarith)
    rw [hz, witt_variable_coeff_zero3, ← hb] at h4
    exact le_support_exponent_of_var_pow_dvd2 (h4.mul_right _) hI

end ArithmeticCore.A
