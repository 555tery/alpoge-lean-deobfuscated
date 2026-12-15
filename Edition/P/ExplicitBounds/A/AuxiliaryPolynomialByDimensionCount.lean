/- Reading edition
Computes dimensions of support-restricted polynomial spaces and uses injective algebra
maps with a counting inequality to produce a nonzero exact-weight polynomial lying in all
prescribed approximation ideals.
-/

import P.ExplicitBounds.W.WittIndexCountingAndEmbeddingCriteria
import P.ExplicitBounds.W.WittLinearFormEmbeddingByMatrices

section

noncomputable section
namespace ArithBounds.RothTheorem2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

theorem finrank_restrictSupport {K : Type} [Field K] {σ : Type} (s : Set (σ →₀ ℕ)) :
    Module.finrank K (restrictSupport K s) = s.ncard :=
  Module.finrank_eq_nat_card_basis (basisRestrictSupport K s)

def embedUnitIndex (n : ℕ) (u : CoordIndex (fun _ : Unit => n)) : CoordIndex (constDepth n) := ⟨(0, u.1.2), u.2⟩

theorem embedUnitIndex_injective (n : ℕ) : Function.Injective (embedUnitIndex n) := by
  rintro ⟨⟨⟨⟩, j⟩, hj⟩ ⟨⟨⟨⟩, j'⟩, hj'⟩ h
  have : j = j' := congrArg (fun v : CoordIndex (constDepth n) => v.1.2) h
  subst this
  rfl

theorem wittVariable_coeff {p : ℕ} [Fact p.Prime] {n : ℕ} {K : Type} [Field K]
    (u : CoordIndex (fun _ : Unit => n)) :
    (wittVariables p (constDepth n) K 0).coeff u.1.2 = X (embedUnitIndex n u) := by
  show (if h : u.1.2 < n then (X ⟨(0, u.1.2), h⟩ : CoordPolynomial K (constDepth n)) else 0) = _
  exact dif_pos u.2

theorem monomial_mem_ideal_of_weight {p : ℕ} [Fact p.Prime] {n : ℕ} {K : Type} [Field K] {t : ℝ}
    (a : WittMultiIndex (constDepth n)) (ha : t ≤ indexWeight p firstSlotIndicator a) :
    monomial a (1 : K) ∈ approximationIdeal p K (constDepth n) n (wittVariables p (constDepth n) K 0) t := by
  classical
  set b : WittMultiIndex (fun _ : Unit => n) :=
    Finsupp.comapDomain (embedUnitIndex n) a (fun _ _ _ _ h => embedUnitIndex_injective n h) with hbDef
  set m : WittMultiIndex (constDepth n) := Finsupp.mapDomain (embedUnitIndex n) b with hmDef
  have hm : ∀ u, m (embedUnitIndex n u) = a (embedUnitIndex n u) := fun u => by
    rw [hmDef]
    have h1 : Finsupp.mapDomain (embedUnitIndex n) b (embedUnitIndex n u) = b u :=
        Finsupp.mapDomain_apply_of_injective (embedUnitIndex_injective n) b u
    rw [h1, hbDef]
    rfl
  have hrange : ∀ v : CoordIndex (constDepth n), v.1.1 = 0 → ∃ u, embedUnitIndex n u = v := fun v hZero =>
    ⟨⟨((), v.1.2), v.2⟩, Subtype.ext (Prod.ext hZero.symm rfl)⟩
  have hle : m ≤ a := by
    intro v
    by_cases hZero : v.1.1 = 0
    · obtain ⟨u, rfl⟩ := hrange v hZero
      exact (hm u).le
    · have h0 : Finsupp.mapDomain (embedUnitIndex n) b v = 0 := Finsupp.mapDomain_notin_range b v (by
        rintro ⟨u, rfl⟩
        exact hZero rfl)
      rw [hmDef, h0]
      exact Nat.zero_le _
  have hWeightEq : indexWeight p firstSlotIndicator m = indexWeight p 1 b := by
    rw [hmDef]
    simp only [indexWeight, Finsupp.weight_apply]
    exact (Finsupp.sum_mapDomain_index
        (h := fun (i : CoordIndex (constDepth n)) (c : ℕ) => c • (firstSlotIndicator i.1.1 * coordWeight p i))
      (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)).trans
      (Finsupp.sum_congr fun u _ => by simp [firstSlotIndicator, embedUnitIndex, coordWeight, constDepth])
  have hWeightZero : indexWeight p firstSlotIndicator (a - m) = 0 := by
    simp only [indexWeight, Finsupp.weight_apply]
    refine Finset.sum_eq_zero fun v _ => ?_
    by_cases hZero : v.1.1 = 0
    · obtain ⟨u, rfl⟩ := hrange v hZero
      simp [hm u]
    · simp [firstSlotIndicator, hZero]
  have hb : t ≤ indexWeight p 1 b := by
    have hWeightAdd : indexWeight p firstSlotIndicator ((a - m) + m) = indexWeight p firstSlotIndicator (a -
        m) + indexWeight p firstSlotIndicator m := by
      simp only [indexWeight, map_add]
    rw [tsub_add_cancel_of_le hle] at hWeightAdd
    linarith
  have hgen : monomial m (1 : K) ∈ approximationIdeal p K (constDepth n) n (wittVariables p (constDepth n) K 0) t := by
    apply Ideal.subset_span
    rw [SetLike.mem_coe, Submodule.mem_map]
    refine ⟨monomial b 1, ?_, ?_⟩
    · rw [weightAtLeast, mem_restrictSupport_iff, support_monomial, if_neg one_ne_zero]
      simpa using hb
    · rw [AlgHom.toLinearMap_apply, ev, aeval_monomial, map_one, one_mul, hmDef, monomial_eq, C_1,
        one_mul,
        Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
      exact Finsupp.prod_congr fun u _ => congrArg (· ^ b u) (wittVariable_coeff u)
  have h := Ideal.mul_mem_left _ (monomial (a - m) (1 : K)) hgen
  rwa [monomial_mul, mul_one, tsub_add_cancel_of_le hle] at h

theorem mem_ideal_of_support_weight {p : ℕ} [Fact p.Prime] {n : ℕ} {K : Type} [Field K] {t : ℝ}
    (Q : CoordPolynomial K (constDepth n)) (hQ : ∀ a ∈ Q.support, t ≤ indexWeight p firstSlotIndicator a) :
    Q ∈ approximationIdeal p K (constDepth n) n (wittVariables p (constDepth n) K 0) t := by
  rw [Q.as_sum]
  refine Ideal.sum_mem _ fun a ha => ?_
  have h := Ideal.mul_mem_left _ (C (Q.coeff a))
      (monomial_mem_ideal_of_weight (K := K) a (hQ a ha))
  rwa [C_mul_monomial, mul_one] at h

theorem exists_common_aux_polynomial {p : ℕ} [Fact p.Prime] {n d e ν : ℕ} {K : Type} [Field K]
    (σ : Fin d → CoordPolynomial K (constDepth n) →ₐ[K] CoordPolynomial K (constDepth n)) (l : Fin d →
        WittVector p (CoordPolynomial K (constDepth n)))
    (hinj : ∀ i, Function.Injective (σ i))
    (hIndexWeightEq : ∀ i (Q : CoordPolynomial K (constDepth n)), Q ∈ exactWeight p (constDepth n) K 1 e →
        σ i Q ∈ exactWeight p (constDepth n) K 1 e)
    (hWittPolyCondition : ∀ i (Q : CoordPolynomial K (constDepth n)), Q ∈ approximationIdeal p K (constDepth n) n
        (wittVariables p (constDepth n) K 0) ν →
      σ i Q ∈ approximationIdeal p K (constDepth n) n (l i) ν)
    (h : d * (exactWeightIndicesFirstSlotLt p n e ν).ncard < (indicesOfExactWeight p n e).ncard) :
    ∃ Q : CoordPolynomial K (constDepth n), Q ≠ 0 ∧ Q ∈ exactWeight p (constDepth n) K 1 e ∧
        ∀ i, Q ∈ approximationIdeal p K (constDepth n) n
        (l i) ν := by
  classical
  have hfin : (indicesOfExactWeight p n e).Finite := Set.finite_of_ncard_pos (by omega)
  haveI : Finite ↥(indicesOfExactWeight p n e) := hfin.to_subtype
  haveI : FiniteDimensional K ↥(exactWeight p (constDepth n) K 1 e) :=
    Module.Finite.of_basis (basisRestrictSupport K (indicesOfExactWeight p n e))
  have hWr : Module.finrank K ↥(exactWeight p (constDepth n) K 1 e) = (indicesOfExactWeight p n e).ncard :=
    finrank_restrictSupport (indicesOfExactWeight p n e)
  have hcard : (indicesOfExactWeight p n e \ exactWeightIndicesFirstSlotLt p n e ν).ncard +
      (exactWeightIndicesFirstSlotLt p n e ν).ncard =
      (indicesOfExactWeight p n e).ncard :=
    Set.ncard_diff_add_ncard_of_subset (fun a ha => ha.1) hfin
  have hRestrictLe : restrictSupport K (indicesOfExactWeight p n e \ exactWeightIndicesFirstSlotLt p n e ν) ≤
      exactWeight p (constDepth n) K 1 e := by
    intro Q hQ
    have hs : (↑Q.support : Set (WittMultiIndex (constDepth n))) ⊆ indicesOfExactWeight p n e \
        exactWeightIndicesFirstSlotLt p n e ν := hQ
    exact (show (↑Q.support : Set (WittMultiIndex (constDepth n))) ⊆ indicesOfExactWeight p n e from hs.trans fun a ha => ha.1)
  let U : Fin d → Submodule K (CoordPolynomial K (constDepth n)) := fun i =>
    (restrictSupport K (indicesOfExactWeight p n e \ exactWeightIndicesFirstSlotLt p n e ν)).map (σ i).toLinearMap
  have hUW : ∀ i, U i ≤ exactWeight p (constDepth n) K 1 e := by
    rintro i _ ⟨Q, hQ, rfl⟩
    exact hIndexWeightEq i Q (hRestrictLe hQ)
  have hFinrank : ∀ i, Module.finrank K ↥(U i) = (indicesOfExactWeight p n e \ exactWeightIndicesFirstSlotLt p n e ν).ncard := fun i =>
    (Submodule.equivMapOfInjective _ (hinj i) _).finrank_eq.symm.trans (finrank_restrictSupport _)
  have hUMem : ∀ i, ∀ Q ∈ U i, Q ∈ approximationIdeal p K (constDepth n) n (l i) ν := by
    rintro i _ ⟨Q, hQ, rfl⟩
    refine hWittPolyCondition i Q (mem_ideal_of_support_weight Q fun a ha => ?_)
    have hs : (↑Q.support : Set (WittMultiIndex (constDepth n))) ⊆ indicesOfExactWeight p n e \
        exactWeightIndicesFirstSlotLt p n e ν := hQ
    have ha' := hs (Finset.mem_coe.mpr ha)
    exact not_lt.mp fun hlt => ha'.2 ⟨ha'.1, hlt⟩
  have key : ∀ s : Finset (Fin d), Module.finrank K ↥(exactWeight p (constDepth n) K 1 e) ≤
      Module.finrank K ↥(exactWeight p (constDepth n) K 1 e ⊓ ⨅ i ∈ s, U i) + s.card *
          (exactWeightIndicesFirstSlotLt p n e ν).ncard := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · have h0 : exactWeight p (constDepth n) K 1 e ⊓ ⨅ i ∈ (∅ : Finset (Fin d)), U i = exactWeight p (constDepth n) K 1 e :=
        by simp
      rw [h0, Finset.card_empty, zero_mul, add_zero]
    intro i s hi ih
    rw [Finset.iInf_insert, Finset.card_insert_of_notMem hi, add_one_mul]
    have hA : exactWeight p (constDepth n) K 1 e ⊓ (U i ⊓ ⨅ j ∈ s, U j) =
        (exactWeight p (constDepth n) K 1 e ⊓ ⨅ j ∈ s, U j) ⊓ U i := by
      rw [inf_comm (U i), inf_assoc]
    rw [hA]
    haveI : FiniteDimensional K ↥(exactWeight p (constDepth n) K 1 e ⊓ ⨅ j ∈ s, U j) :=
      Submodule.finiteDimensional_of_le inf_le_left
    haveI : FiniteDimensional K ↥(U i) := Submodule.finiteDimensional_of_le (hUW i)
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (exactWeight p (constDepth n) K 1 e ⊓ ⨅ j ∈ s, U j) (U i)
    have h2 : Module.finrank K ↥((exactWeight p (constDepth n) K 1 e ⊓ ⨅ j ∈ s, U j) ⊔ U i) ≤
        Module.finrank K ↥(exactWeight p (constDepth n) K 1 e) :=
      Submodule.finrank_mono (sup_le inf_le_left (hUW i))
    have h3 := hFinrank i
    generalize s.card * (exactWeightIndicesFirstSlotLt p n e ν).ncard = k at *
    omega
  have hk := key Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at hk
  have hInfNeBot : (exactWeight p (constDepth n) K 1 e ⊓ ⨅ i ∈ (Finset.univ : Finset (Fin d)), U i) ≠ ⊥ := by
    intro hb
    rw [hb, finrank_bot] at hk
    generalize d * (exactWeightIndicesFirstSlotLt p n e ν).ncard = k at *
    omega
  obtain ⟨Q, hQ, hQNe⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hInfNeBot
  simp only [Submodule.mem_inf, Submodule.mem_iInf, Finset.mem_univ, forall_const] at hQ
  exact ⟨Q, hQNe, hQ.1, fun i => hUMem i Q (hQ.2 i)⟩

theorem aux_exists_of_count (n d e ν : ℕ)
    (h : ∀ (p : ℕ) [Fact p.Prime], d * (exactWeightIndicesFirstSlotLt p n e ν).ncard < (indicesOfExactWeight p n e).ncard) :
        existsAuxPolynomial n d e ν := by
  intro p _ α β hprim
  choose σ hinj hIndexWeightEq hWittPolyCondition using fun i => exists_injective_coordinate_change p n (α i) (β i) (hprim i)
  exact exists_common_aux_polynomial σ (fun i => linearWittForm p n (α i) (β i)) hinj
      (fun i Q hQ => hIndexWeightEq i e Q hQ)
    (fun i Q hQ => hWittPolyCondition i ν Q hQ) (h p)

end ArithBounds.RothTheorem2
