/- Reading edition
Uses that the span of monomials with restricted support has dimension equal to its
cardinality to show a nonzero exact-weight polynomial vanishes to order ν along several
transported linear forms when the counts compare favorably.
-/

module
public import P.Roth.W.WittIndexSetsAndWeightPreservation
public import P.Roth.W.WittMatrixActionWeightFiltration

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

theorem finrank_restrict_support_eq_ncard {K : Type} [Field K] {σ : Type} (s : Set (σ →₀ ℕ)) :
    Module.finrank K (restrictSupport K s) = s.ncard :=
  Module.finrank_eq_nat_card_basis (basisRestrictSupport K s)

def firstSlotCoord (n : ℕ) (u : CoordIndex (fun _ : Unit => n)) : CoordIndex (binaryDepth n) := ⟨(0, u.1.2), u.2⟩

theorem first_slot_coord_injective (n : ℕ) : Function.Injective (firstSlotCoord n) := by
  rintro ⟨⟨⟨⟩, j⟩, hj⟩ ⟨⟨⟨⟩, j'⟩, hj'⟩ h
  have : j = j' := congrArg (fun v : CoordIndex (binaryDepth n) => v.1.2) h
  subst this
  rfl

theorem witt_variables_zero_coeff {p : ℕ} [Fact p.Prime] {n : ℕ} {K : Type} [Field K] (u : CoordIndex (fun _ : Unit => n)) :
    (wittVariables p (binaryDepth n) K 0).coeff u.1.2 = X (firstSlotCoord n u) := by
  show (if h : u.1.2 < n then (X ⟨(0, u.1.2), h⟩ : CoordPolynomial K (binaryDepth n)) else 0) = _
  exact dif_pos u.2

theorem monomial_mem_first_slot_weight_ideal {p : ℕ} [Fact p.Prime] {n : ℕ} {K : Type} [Field K] {t : ℝ}
    (a : WittMultiIndex (binaryDepth n)) (ha : t ≤ indexWeight p firstSlotWeight a) :
    monomial a (1 : K) ∈ weightIdeal2 p K (binaryDepth n) n (wittVariables p (binaryDepth n) K 0) t := by
  classical
  set b : WittMultiIndex (fun _ : Unit => n) :=
    Finsupp.comapDomain (firstSlotCoord n) a (fun _ _ _ _ h => first_slot_coord_injective n h) with hbDef
  set m : WittMultiIndex (binaryDepth n) := Finsupp.mapDomain (firstSlotCoord n) b with hmDef
  have hm : ∀ u, m (firstSlotCoord n u) = a (firstSlotCoord n u) := fun u => by
    rw [hmDef]
    have h1 : Finsupp.mapDomain (firstSlotCoord n) b (firstSlotCoord n u) = b u :=
        Finsupp.mapDomain_apply_of_injective (first_slot_coord_injective n) b u
    rw [h1, hbDef]
    rfl
  have hrange : ∀ v : CoordIndex (binaryDepth n), v.1.1 = 0 → ∃ u, firstSlotCoord n u = v := fun v hZero =>
    ⟨⟨((), v.1.2), v.2⟩, Subtype.ext (Prod.ext hZero.symm rfl)⟩
  have hle : m ≤ a := by
    intro v
    by_cases hZero : v.1.1 = 0
    · obtain ⟨u, rfl⟩ := hrange v hZero
      exact (hm u).le
    · have h0 : Finsupp.mapDomain (firstSlotCoord n) b v = 0 := Finsupp.mapDomain_notin_range b v (by
        rintro ⟨u, rfl⟩
        exact hZero rfl)
      rw [hmDef, h0]
      exact Nat.zero_le _
  have hWeightEq : indexWeight p firstSlotWeight m = indexWeight p 1 b := by
    rw [hmDef]
    simp only [indexWeight, Finsupp.weight_apply]
    exact (Finsupp.sum_mapDomain_index (h := fun (i : CoordIndex (binaryDepth n)) (c : ℕ) =>
        c • (firstSlotWeight i.1.1 * coordWeight p i))
      (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)).trans
      (Finsupp.sum_congr fun u _ => by simp [firstSlotWeight, firstSlotCoord, coordWeight, binaryDepth])
  have hWeightZero : indexWeight p firstSlotWeight (a - m) = 0 := by
    simp only [indexWeight, Finsupp.weight_apply]
    refine Finset.sum_eq_zero fun v _ => ?_
    by_cases hZero : v.1.1 = 0
    · obtain ⟨u, rfl⟩ := hrange v hZero
      simp [hm u]
    · simp [firstSlotWeight, hZero]
  have hb : t ≤ indexWeight p 1 b := by
    have hWeightAdd : indexWeight p firstSlotWeight ((a - m) + m) = indexWeight p firstSlotWeight (a - m) +
        indexWeight p firstSlotWeight m := by
      simp only [indexWeight, map_add]
    rw [tsub_add_cancel_of_le hle] at hWeightAdd
    linarith
  have hgen : monomial m (1 : K) ∈ weightIdeal2 p K (binaryDepth n) n (wittVariables p (binaryDepth n) K 0) t := by
    apply Ideal.subset_span
    rw [SetLike.mem_coe, Submodule.mem_map]
    refine ⟨monomial b 1, ?_, ?_⟩
    · rw [weightAtLeast, mem_restrictSupport_iff, support_monomial, if_neg one_ne_zero]
      simpa using hb
    · rw [AlgHom.toLinearMap_apply, ev, aeval_monomial, map_one, one_mul, hmDef, monomial_eq, C_1, one_mul,
        Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
      exact Finsupp.prod_congr fun u _ => congrArg (· ^ b u) (witt_variables_zero_coeff u)
  have h := Ideal.mul_mem_left _ (monomial (a - m) (1 : K)) hgen
  rwa [monomial_mul, mul_one, tsub_add_cancel_of_le hle] at h

theorem mem_weight_ideal_of_first_slot_weight_ge {p : ℕ} [Fact p.Prime] {n : ℕ} {K : Type} [Field K] {t : ℝ}
    (Q : CoordPolynomial K (binaryDepth n)) (hQ : ∀ a ∈ Q.support, t ≤ indexWeight p firstSlotWeight a) :
    Q ∈ weightIdeal2 p K (binaryDepth n) n (wittVariables p (binaryDepth n) K 0) t := by
  rw [Q.as_sum]
  refine Ideal.sum_mem _ fun a ha => ?_
  have h := Ideal.mul_mem_left _ (C (Q.coeff a)) (monomial_mem_first_slot_weight_ideal (K := K) a (hQ a ha))
  rwa [C_mul_monomial, mul_one] at h

theorem exists_ne_zero_exact_weight_mem_ideals {p : ℕ} [Fact p.Prime] {n d e ν : ℕ} {K : Type} [Field K]
    (σ : Fin d → CoordPolynomial K (binaryDepth n) →ₐ[K] CoordPolynomial K (binaryDepth n)) (l : Fin d →
        WittVector p (CoordPolynomial K (binaryDepth n)))
    (hinj : ∀ i, Function.Injective (σ i))
    (hIndexWeightEq : ∀ i (Q : CoordPolynomial K (binaryDepth n)), Q ∈ exactWeight p (binaryDepth n) K 1 e →
        σ i Q ∈ exactWeight p (binaryDepth n) K 1 e)
    (hWittPolyCondition : ∀ i (Q : CoordPolynomial K (binaryDepth n)), Q ∈ weightIdeal2 p K (binaryDepth n) n
        (wittVariables p (binaryDepth n) K 0) ν →
      σ i Q ∈ weightIdeal2 p K (binaryDepth n) n (l i) ν)
    (h : d * (restrictedWeightIndices p n e ν).ncard < (exactWeightIndices p n e).ncard) :
    ∃ Q : CoordPolynomial K (binaryDepth n), Q ≠ 0 ∧ Q ∈ exactWeight p (binaryDepth n) K 1 e ∧
        ∀ i, Q ∈ weightIdeal2 p K (binaryDepth n) n (l i) ν := by
  classical
  have hfin : (exactWeightIndices p n e).Finite := Set.finite_of_ncard_pos (by omega)
  haveI : Finite ↥(exactWeightIndices p n e) := hfin.to_subtype
  haveI : FiniteDimensional K ↥(exactWeight p (binaryDepth n) K 1 e) :=
    Module.Finite.of_basis (basisRestrictSupport K (exactWeightIndices p n e))
  have hWr : Module.finrank K ↥(exactWeight p (binaryDepth n) K 1 e) = (exactWeightIndices p n e).ncard :=
    finrank_restrict_support_eq_ncard (exactWeightIndices p n e)
  have hcard : (exactWeightIndices p n e \ restrictedWeightIndices p n e ν).ncard + (restrictedWeightIndices p n e ν).ncard =
      (exactWeightIndices p n e).ncard :=
    Set.ncard_diff_add_ncard_of_subset (fun a ha => ha.1) hfin
  have hMAux7 : restrictSupport K (exactWeightIndices p n e \ restrictedWeightIndices p n e ν) ≤ exactWeight p (binaryDepth n) K 1 e := by
    intro Q hQ
    have hs : (↑Q.support : Set (WittMultiIndex (binaryDepth n))) ⊆ exactWeightIndices p n e \ restrictedWeightIndices p n e ν := hQ
    exact (show (↑Q.support : Set (WittMultiIndex (binaryDepth n))) ⊆ exactWeightIndices p n e from hs.trans fun a ha => ha.1)
  let U : Fin d → Submodule K (CoordPolynomial K (binaryDepth n)) := fun i =>
    (restrictSupport K (exactWeightIndices p n e \ restrictedWeightIndices p n e ν)).map (σ i).toLinearMap
  have hUW : ∀ i, U i ≤ exactWeight p (binaryDepth n) K 1 e := by
    rintro i _ ⟨Q, hQ, rfl⟩
    exact hIndexWeightEq i Q (hMAux7 hQ)
  have hUAux2 : ∀ i, Module.finrank K ↥(U i) = (exactWeightIndices p n e \ restrictedWeightIndices p n e ν).ncard := fun i =>
    (Submodule.equivMapOfInjective _ (hinj i) _).finrank_eq.symm.trans (finrank_restrict_support_eq_ncard _)
  have hUMem : ∀ i, ∀ Q ∈ U i, Q ∈ weightIdeal2 p K (binaryDepth n) n (l i) ν := by
    rintro i _ ⟨Q, hQ, rfl⟩
    refine hWittPolyCondition i Q (mem_weight_ideal_of_first_slot_weight_ge Q fun a ha => ?_)
    have hs : (↑Q.support : Set (WittMultiIndex (binaryDepth n))) ⊆ exactWeightIndices p n e \ restrictedWeightIndices p n e ν := hQ
    have ha' := hs (Finset.mem_coe.mpr ha)
    exact not_lt.mp fun hlt => ha'.2 ⟨ha'.1, hlt⟩
  have key : ∀ s : Finset (Fin d), Module.finrank K ↥(exactWeight p (binaryDepth n) K 1 e) ≤
      Module.finrank K ↥(exactWeight p (binaryDepth n) K 1 e ⊓ ⨅ i ∈ s, U i) + s.card * (restrictedWeightIndices p n e ν).ncard := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · have h0 : exactWeight p (binaryDepth n) K 1 e ⊓ ⨅ i ∈ (∅ : Finset (Fin d)), U i = exactWeight p (binaryDepth n) K 1 e := by simp
      rw [h0, Finset.card_empty, zero_mul, add_zero]
    intro i s hi ih
    rw [Finset.iInf_insert, Finset.card_insert_of_notMem hi, add_one_mul]
    have hA : exactWeight p (binaryDepth n) K 1 e ⊓ (U i ⊓ ⨅ j ∈ s, U j) = (exactWeight p (binaryDepth n) K 1 e ⊓ ⨅ j ∈ s,
        U j) ⊓ U i := by
      rw [inf_comm (U i), inf_assoc]
    rw [hA]
    haveI : FiniteDimensional K ↥(exactWeight p (binaryDepth n) K 1 e ⊓ ⨅ j ∈ s, U j) :=
      Submodule.finiteDimensional_of_le inf_le_left
    haveI : FiniteDimensional K ↥(U i) := Submodule.finiteDimensional_of_le (hUW i)
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (exactWeight p (binaryDepth n) K 1 e ⊓ ⨅ j ∈ s, U j) (U i)
    have h2 : Module.finrank K ↥((exactWeight p (binaryDepth n) K 1 e ⊓ ⨅ j ∈ s, U j) ⊔ U i) ≤
        Module.finrank K ↥(exactWeight p (binaryDepth n) K 1 e) :=
      Submodule.finrank_mono (sup_le inf_le_left (hUW i))
    have h3 := hUAux2 i
    generalize s.card * (restrictedWeightIndices p n e ν).ncard = k at *
    omega
  have hk := key Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at hk
  have hInfNeBot : (exactWeight p (binaryDepth n) K 1 e ⊓ ⨅ i ∈ (Finset.univ : Finset (Fin d)), U i) ≠ ⊥ := by
    intro hb
    rw [hb, finrank_bot] at hk
    generalize d * (restrictedWeightIndices p n e ν).ncard = k at *
    omega
  obtain ⟨Q, hQ, hQNe⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hInfNeBot
  simp only [Submodule.mem_inf, Submodule.mem_iInf, Finset.mem_univ, forall_const] at hQ
  exact ⟨Q, hQNe, hQ.1, fun i => hUMem i Q (hQ.2 i)⟩

theorem aux_exists_of_index_count (n d e ν : ℕ)
    (h : ∀ (p : ℕ) [Fact p.Prime], d * (restrictedWeightIndices p n e ν).ncard < (exactWeightIndices p n e).ncard) :
        CommonWeightedAuxiliaryExists n d e ν := by
  intro p _ α β hprim
  choose σ hinj hIndexWeightEq hWittPolyCondition using fun i => primitive_lift_exists p n (α i) (β i) (hprim i)
  exact exists_ne_zero_exact_weight_mem_ideals σ (fun i => wittLinearForm p n (α i) (β i)) hinj (fun i Q hQ => hIndexWeightEq i e Q hQ)
    (fun i Q hQ => hWittPolyCondition i ν Q hQ) (h p)

end ArithmeticCore.Roth2
