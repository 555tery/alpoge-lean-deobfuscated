/- Reading edition
Constructs a polynomially sized family of test exponent vectors and shows that control of
coefficients of the associated product polynomials forces every matrix entry to be
controlled.
-/

module

public import P.Vojta.H.HasseResultantsAndApproximationCriteria
public import P.Vojta.D.DualNumberLogDerivativeResidues

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open Finset DualNumberResidueLift

private def trivialWeightSystem {Ω : Type} [Field Ω] {O : ValuationSubring Ω} {N : ℕ} (𝒲 : ValuationCharData O N) :
    ValuationCharData O N where
  H := {y | y ≠ 0}
  ch := fun _ => 0
  ne_zero := by simp
  unit := fun y hy => ⟨fun h => by simp [h] at hy, by simp⟩
  mul := fun y hy y' hy' => ⟨mul_ne_zero hy hy', by simp⟩
  inv := fun y hy => inv_ne_zero hy
  root := fun y j hj _ h h0 => h (by rw [h0, zero_pow hj.ne'])
  integral := fun _ _ => O.zero_mem
  nat := 𝒲.nat

private theorem coeff_controlled_root_mem_H (hL : ControlledApproxClosureStatement) {Ω : Type} [Field Ω] [CharZero Ω]
    {O : ValuationSubring Ω} {N n : ℕ} (𝒲 : ValuationCharData O N) (D : Derivation ℚ Ω Ω) (w : Fin n → Ω)
    (hnN : n ≤ N)
    (hP : ∀ j, 𝒲.ControlledApprox D ((∏ l, (1 - Polynomial.X * Polynomial.C (w l))).coeff j))
    (i : Fin n) : w i = 0 ∨ w i ∈ 𝒲.H := by
  by_cases hw : w i = 0
  · exact Or.inl hw
  right
  set g : Polynomial Ω := ∏ l, (1 - Polynomial.X * Polynomial.C (w l)) with hg
  have hg0 : g ≠ 0 := by
    intro h
    have := congrArg (Polynomial.eval 0) h
    simp [hg, Polynomial.eval_prod] at this
  have hNatDegLe : g.natDegree ≤ N := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => 1) fun l _ => ?_).trans ?_
    · compute_degree
    · simpa using hnN
  have hLApplied := (hL Ω O N 𝒲 D).2.2.2 g (w i)⁻¹ hg0 hNatDegLe (fun k => (hP k).imp_right And.left)
    (by
      rw [hg, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hw]))
  rcases hLApplied with h | h
  · exact absurd (inv_eq_zero.mp h) hw
  · simpa using 𝒲.inv _ h

open Classical in
private def nonzeroSupport {Ω : Type} [Field Ω] {n : ℕ} (p : Fin n → Fin n → Ω) (i : Fin n) :
    Finset (Fin n) :=
  univ.filter fun m => p i m ≠ 0

private def chosenSeparatingFamily (hSub : SubsetProductSeparation) (n : ℕ) (M : Finset (Fin n)) :
    Finset (Fin (2 * Nat.log 2 n + 3) → Finset (Fin n)) :=
  Classical.choose (hSub n M)

private def chosenExponentFamily (boundedExpFamily : BoundedExponentFamily) (n c : ℕ) : Finset (Fin c → ℕ) :=
  Classical.choose (boundedExpFamily n c)

open Classical in
private def testExponentSet (hSub : SubsetProductSeparation) (boundedExpFamily : BoundedExponentFamily) {Ω : Type} [Field Ω] {n : ℕ}
    (p : Fin n → Fin n → Ω) : Finset (Fin n → ℕ) :=
  univ.image (fun m => (Pi.single m 1 : Fin n → ℕ)) ∪ univ.biUnion fun i =>
    (chosenSeparatingFamily hSub n (nonzeroSupport p i) ×ˢ chosenExponentFamily boundedExpFamily n (2 * Nat.log 2 n + 3) ×ˢ
      (univ : Finset (Option (Fin n)))).image
      fun q => weightedMembershipExponent (nonzeroSupport p i) q.1 q.2.1 q.2.2

private theorem poly_bound_le_succ_pow (n : ℕ) :
    n + n * ((n + 1) ^ 6 * (2 ^ (2 * Nat.log 2 n + 3) * n ^ 4 * (n + 1))) ≤ (n + 1) ^ 17 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h2 : 2 ^ (2 * Nat.log 2 n + 3) ≤ 8 * n ^ 2 := by
    have := Nat.pow_log_le_self 2 hn.ne'
    calc 2 ^ (2 * Nat.log 2 n + 3) = 8 * (2 ^ Nat.log 2 n) ^ 2 := by ring
      _ ≤ 8 * n ^ 2 := by gcongr
  have hEightLe : 8 ≤ (n + 1) ^ 3 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ (n + 1) ^ 3 := by gcongr; omega
  have hPowSixLe : n ^ 6 ≤ (n + 1) ^ 6 := by gcongr; omega
  have hX : n ≤ (n + 1) ^ 6 * (2 ^ (2 * Nat.log 2 n + 3) * n ^ 4 * (n + 1)) := by
    have h1 : 0 < 2 ^ (2 * Nat.log 2 n + 3) * n ^ 4 * (n + 1) :=
      Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) (pow_pos hn 4)) (Nat.succ_pos n)
    calc n ≤ (n + 1) ^ 6 := by
          calc n ≤ n + 1 := by omega
            _ ≤ (n + 1) ^ 6 := Nat.le_self_pow (by norm_num) _
      _ ≤ _ := Nat.le_mul_of_pos_right _ h1
  calc n + n * ((n + 1) ^ 6 * (2 ^ (2 * Nat.log 2 n + 3) * n ^ 4 * (n + 1)))
      ≤ (n + 1) * ((n + 1) ^ 6 * (2 ^ (2 * Nat.log 2 n + 3) * n ^ 4 * (n + 1))) := by
        rw [add_mul, one_mul, add_comm]; exact Nat.add_le_add_left hX _
    _ ≤ (n + 1) * ((n + 1) ^ 6 * (8 * n ^ 2 * n ^ 4 * (n + 1))) := by gcongr
    _ = (n + 1) ^ 8 * (8 * n ^ 6) := by ring
    _ ≤ (n + 1) ^ 8 * ((n + 1) ^ 3 * (n + 1) ^ 6) := by gcongr
    _ = (n + 1) ^ 17 := by ring

private theorem testExponentSet_card_le (hSub : SubsetProductSeparation) (boundedExpFamily : BoundedExponentFamily) {Ω : Type}
    [Field Ω] {n : ℕ} (p : Fin n → Fin n → Ω) : (testExponentSet hSub boundedExpFamily p).card ≤ (n + 1) ^ 17 := by
  classical
  refine (card_union_le _ _).trans (le_trans ?_ (poly_bound_le_succ_pow n))
  refine Nat.add_le_add ((card_image_le).trans (by simp)) ?_
  refine (card_biUnion_le).trans ?_
  have hi : ∀ i : Fin n, (((chosenSeparatingFamily hSub n (nonzeroSupport p i) ×ˢ chosenExponentFamily boundedExpFamily n
      (2 * Nat.log 2 n + 3) ×ˢ (univ : Finset (Option (Fin n)))).image
        fun q => weightedMembershipExponent (nonzeroSupport p i) q.1 q.2.1 q.2.2)).card ≤
      (n + 1) ^ 6 * (2 ^ (2 * Nat.log 2 n + 3) * n ^ 4 * (n + 1)) := by
    intro i
    refine (card_image_le).trans ?_
    rw [card_product, card_product, card_univ, Fintype.card_option, Fintype.card_fin]
    obtain ⟨h1, -, -⟩ := Classical.choose_spec (hSub n (nonzeroSupport p i))
    obtain ⟨h2, -, -⟩ := Classical.choose_spec (boundedExpFamily n (2 * Nat.log 2 n + 3))
    exact Nat.mul_le_mul h1 (Nat.mul_le_mul_right _ h2)
  refine (sum_le_sum fun i _ => hi i).trans ?_
  simp

private theorem testExponentSet_sum_le (hSub : SubsetProductSeparation) (boundedExpFamily : BoundedExponentFamily) {Ω : Type}
    [Field Ω] {n : ℕ} (p : Fin n → Fin n → Ω) (e : Fin n → ℕ) (he : e ∈ testExponentSet hSub boundedExpFamily p) :
    ∑ m, e m ≤ 4 * n ^ 2 := by
  classical
  rcases mem_union.1 he with he | he
  · obtain ⟨m, -, rfl⟩ := mem_image.1 he
    have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (Fin.pos m).ne'
    rw [Fintype.sum_eq_single m fun m' hm' => by simp [hm']]
    simp only [Pi.single_eq_same]
    nlinarith
  · obtain ⟨i, -, he⟩ := mem_biUnion.1 he
    obtain ⟨⟨T, a, o⟩, hq, rfl⟩ := mem_image.1 he
    have ha : a ∈ chosenExponentFamily boundedExpFamily n (2 * Nat.log 2 n + 3) := (mem_product.1 (mem_product.1 hq).2).1
    have hsa : ∑ j, a j ≤ 2 * n := (Classical.choose_spec (boundedExpFamily n (2 * Nat.log 2 n + 3))).2.1 a ha
    have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (Fin.pos i).ne'
    have hCountBound : ∀ m, weightedMembershipExponent (nonzeroSupport p i) T a o m ≤ 2 + 2 * n := by
      intro m
      unfold weightedMembershipExponent
      have h1 : (if m ∈ nonzeroSupport p i then 1 else 0) ≤ 1 := by split_ifs <;> simp
      have h2 : (if o = some m then 1 else 0) ≤ 1 := by split_ifs <;> simp
      have h3 : ∑ j, (if m ∈ T j then a j else 0) ≤ ∑ j, a j :=
        sum_le_sum fun j _ => by split_ifs <;> simp
      omega
    calc ∑ m, weightedMembershipExponent (nonzeroSupport p i) T a o m ≤ ∑ _m : Fin n, (2 + 2 * n) :=
          sum_le_sum fun m _ => hCountBound m
      _ = n * (2 + 2 * n) := by simp
      _ ≤ 4 * n ^ 2 := by nlinarith

private theorem prod_pow_single {Ω : Type} [Field Ω] {n : ℕ} (q : Fin n → Ω) (m : Fin n) :
    ∏ m', q m' ^ (Pi.single m 1 : Fin n → ℕ) m' = q m := by
  rw [Fintype.prod_eq_single m fun m' hm' => by simp [hm']]
  simp

private theorem controlled_of_power_sum_coeffs (hClusterSum : LinearFormClusterSumStatement) (hSub : SubsetProductSeparation)
    (boundedExpFamily : BoundedExponentFamily) (pointSeparation : DualNumberPointSeparation) (residueRep : ValuationResidueRepresentation) {Ω : Type} [Field Ω]
    [CharZero Ω] [IsAlgClosed Ω] {O : ValuationSubring Ω} {N n : ℕ} (𝒲 : ValuationCharData O N)
    (D : Derivation ℚ Ω Ω) (p : Fin n → Fin n → Ω) (hnN : n ≤ N)
    (hH : ∀ l m, HasIntegralLogDerivOrZero 𝒲 D (p l m))
    (hsep : ∀ i k, p i = p k ∨
      ∃ m, p i m ≠ p k m ∧ O.valuation (p i m) ≤ O.valuation (p i m - p k m))
    (hE : ∀ e ∈ testExponentSet hSub boundedExpFamily p, ∀ j,
      𝒲.ControlledApprox D ((∏ i, (1 - Polynomial.X * Polynomial.C (∏ m, p i m ^ e m))).coeff j))
    (i m : Fin n) : 𝒲.ControlledApprox D (p i m) := by
  classical
  by_contra hnot
  obtain ⟨R, _, _, ρ, χ, hρ, hχ⟩ := residueRep Ω O
  obtain ⟨z, hz⟩ : ∃ z : Fin n → Fin n → DualNumber R, ∀ l m, z l m = dualNumberLift ρ χ 𝒲 D (p l m) :=
    ⟨_, fun _ _ => rfl⟩
  have hMemSupport : ∀ l m, m ∈ nonzeroSupport p l ↔ p l m ≠ 0 := fun l m => by simp [nonzeroSupport]
  set sig := univ.filter fun l => ∃ m, p l m ≠ 0 ∧ extendByZero11 ρ (sectionMassDefect 𝒲 D (p l m)) ≠ 0
    with hSum3
  have hi : i ∈ sig := by
    have h0 : p i m ≠ 0 := fun h0 => hnot (Or.inl h0)
    refine mem_filter.2 ⟨mem_univ _, m, h0, fun hr => hnot (Or.inr ?_)⟩
    obtain ⟨hMem, hO⟩ := (hH i m).resolve_left h0
    exact ⟨hMem, (residue_eq_zero_iff2 ρ hρ (sectionMassDefect_mem 𝒲 D hMem hO)).1 hr⟩
  obtain ⟨l₁, hl₁, hmax⟩ := exists_max_image sig (fun l => (nonzeroSupport p l).card) ⟨i, hi⟩
  set M := nonzeroSupport p l₁ with hM
  set maxFiber := sig.filter fun l => nonzeroSupport p l = M with hMaxFiberDef
  have hFirstMemFiber : l₁ ∈ maxFiber := mem_filter.2 ⟨hl₁, rfl⟩
  obtain ⟨-, -, hcov⟩ := Classical.choose_spec (hSub n M)
  obtain ⟨T, hT, hCover14⟩ := hcov R (fun l m => χ (p l m)) maxFiber (fun l hl m hm => by
    rw [← (mem_filter.1 hl).2] at hm
    exact (map_ne_zero χ).2 ((hMemSupport l m).1 hm))
  obtain ⟨Z, hZSpec⟩ : ∃ Z : Fin n → Fin (2 * Nat.log 2 n + 3) → DualNumber R,
      ∀ l, Z l = fun j => ∏ m ∈ T j, z l m := ⟨_, fun _ => rfl⟩
  obtain ⟨i', hi', ν, P, hν, hPa, hfst, hiso⟩ := pointSeparation R (Fin n) _ maxFiber Z ⟨l₁, hFirstMemFiber⟩
  have hiMemSig : i' ∈ sig := (mem_filter.1 hi').1
  have hiValueEq : nonzeroSupport p i' = M := (mem_filter.1 hi').2
  obtain ⟨-, -, hChoose⟩ := Classical.choose_spec (boundedExpFamily n (2 * Nat.log 2 n + 3))
  have hA : ∀ a ∈ P.support, (⇑a : Fin (2 * Nat.log 2 n + 3) → ℕ) ∈
      chosenExponentFamily boundedExpFamily n (2 * Nat.log 2 n + 3) := fun a ha =>
    hChoose ν a (hν.trans ((card_le_univ _).trans_eq (Fintype.card_fin n))) (hPa a ha)
  have hC : ∀ e ∈ testExponentSet hSub boundedExpFamily p, ∑ l, (∏ m, z l m ^ e m).snd = 0 := by
    intro e he
    have := sum_dualLift_snd_eq_zero ρ χ 𝒲 D hClusterSum hρ hχ (fun l => ∏ m, p l m ^ e m)
      (fun l => (regular_monomial_and_dualLift ρ χ 𝒲 D hρ (p l) (hH l) e).1) (hE e he)
    rw [← this]
    refine sum_congr rfl fun l _ => ?_
    rw [(regular_monomial_and_dualLift ρ χ 𝒲 D hρ (p l) (hH l) e).2]
    simp only [hz]
  have hsum : ∀ o : Option (Fin n), ∑ l, ((∏ m ∈ M, z l m) * o.elim 1 (z l) *
      MvPolynomial.aeval (Z l) P).snd = 0 := by
    intro o
    simp only [hZSpec]
    refine sum_snd_aeval_eq_zero_of_monomials z M T o P fun a ha => hC _ (mem_union_right _ (mem_biUnion.2
      ⟨l₁, mem_univ _, mem_image.2 ⟨(T, ⇑a, o), mem_product.2 ⟨hT, mem_product.2
        ⟨hA a ha, mem_univ _⟩⟩, rfl⟩⟩))
  have hSndZero : ∀ (o : Option (Fin n)) l, p l ≠ p i' →
      ((∏ m ∈ M, z l m) * o.elim 1 (z l) * MvPolynomial.aeval (Z l) P).snd = 0 := by
    intro o l hpNe
    by_cases hExistsZero2 : ∃ m ∈ M, p l m = 0
    · obtain ⟨m, hm, h0⟩ := hExistsZero2
      rw [prod_eq_zero hm (by rw [hz, h0, dualLift_zero]), zero_mul, zero_mul]
      rfl
    push Not at hExistsZero2
    have hsub : M ⊆ nonzeroSupport p l := fun m hm => (hMemSupport l m).2 (hExistsZero2 m hm)
    by_cases hls : l ∈ sig
    · have hSupportEq : nonzeroSupport p l = M := (eq_of_subset_of_card_le hsub (hmax l hls)).symm
      have hl₀ : l ∈ maxFiber := mem_filter.2 ⟨hls, hSupportEq⟩
      rcases hiso l hl₀ with hIso | h0
      · exfalso
        have hApplied := hCover14 l hl₀ i' hi' fun j => by
          have := hIso j
          rw [hZSpec, hZSpec] at this
          simpa only [dualNumber_prod_fst, hz, dualLift_fst] using this
        apply hpNe
        rcases hsep i' l with h | ⟨m, hm, hWitness⟩
        · exact h.symm
        exfalso
        have hi'0 : p i' m ≠ 0 := by
          intro h0
          have hplmNe : p l m ≠ 0 := fun h1 => hm (h0.trans h1.symm)
          have hmM : m ∈ M := hSupportEq ▸ (hMemSupport l m).2 hplmNe
          rw [← hiValueEq] at hmM
          exact (hMemSupport i' m).1 hmM h0
        have hmM : m ∈ M := hiValueEq ▸ (hMemSupport i' m).2 hi'0
        have hlt := (hχ _ _ hi'0).1 (hApplied m hmM)
        have key : O.valuation (p l m / p i' m - 1) =
            O.valuation ((p i' m - p l m) * (p i' m)⁻¹) := by
          rw [← Valuation.map_neg, div_sub_one hi'0, neg_div', neg_sub, div_eq_mul_inv]
        have h2 : O.valuation (p i' m) * O.valuation (p i' m)⁻¹ ≤
            O.valuation (p i' m - p l m) * O.valuation (p i' m)⁻¹ := by gcongr
        rw [← map_mul, ← map_mul, mul_inv_cancel₀ hi'0, map_one, ← key] at h2
        exact absurd hlt (not_lt.2 h2)
      · rw [h0, mul_zero]
        rfl
    · have hinl : ∀ m, z l m = algebraMap R (DualNumber R) (χ (p l m)) := by
        intro m
        rw [hz, TrivSqZeroExt.algebraMap_eq_inl]
        refine TrivSqZeroExt.ext (by simp) ?_
        rw [dualLift_snd, TrivSqZeroExt.snd_inl]
        by_cases h0 : p l m = 0
        · rw [h0, map_zero, zero_mul]
        · have hr : extendByZero11 ρ (sectionMassDefect 𝒲 D (p l m)) = 0 := by
            by_contra hr
            exact hls (mem_filter.2 ⟨mem_univ _, m, h0, hr⟩)
          rw [hr, mul_zero]
      have hZEq : Z l = algebraMap R (DualNumber R) ∘ fun j => ∏ m ∈ T j, χ (p l m) := by
        rw [hZSpec]
        funext j
        simp only [Function.comp, hinl, map_prod]
      have ho : o.elim 1 (z l) = algebraMap R (DualNumber R) (o.elim 1 fun m => χ (p l m)) := by
        cases o <;> simp [hinl]
      rw [hZEq, MvPolynomial.aeval_algebraMap_apply, ho, prod_congr rfl fun m _ => hinl m,
        ← map_prod, ← map_mul, ← map_mul, TrivSqZeroExt.algebraMap_eq_inl,
        TrivSqZeroExt.snd_inl]
  have hK : ∀ o : Option (Fin n), ((univ.filter fun l => p l = p i').card : R) *
      ((∏ m ∈ M, z i' m) * o.elim 1 (z i') * MvPolynomial.aeval (Z i') P).snd = 0 := by
    intro o
    rw [← hsum o, ← nsmul_eq_mul, ← sum_const, sum_filter]
    refine sum_congr rfl fun l _ => ?_
    split_ifs with h
    · have hzEq : z l = z i' := funext fun m => by rw [hz, hz, h]
      rw [hzEq, hZSpec, hZSpec, hzEq]
    · exact (hSndZero o l h).symm
  have hcard : ((univ.filter fun l => p l = p i').card : R) ≠ 0 := by
    have hCardPos : 0 < (univ.filter fun l => p l = p i').card :=
      card_pos.2 ⟨i', mem_filter.2 ⟨mem_univ _, rfl⟩⟩
    have hCardLe : (univ.filter fun l => p l = p i').card ≤ N :=
      ((card_le_univ _).trans_eq (Fintype.card_fin n)).trans hnN
    have hWitness := 𝒲.nat _ hCardPos hCardLe
    intro h0
    have h1 : ρ ((univ.filter fun l => p l = p i').card : O) = 0 := by
      rw [map_natCast]; exact h0
    rw [hρ] at h1
    push_cast at h1
    rw [hWitness] at h1
    exact lt_irrefl _ h1
  set U := (∏ m ∈ M, z i' m) * MvPolynomial.aeval (Z i') P with hU
  have hUSnd : U.snd = 0 := by
    have := (mul_eq_zero.1 (hK none)).resolve_left hcard
    rwa [Option.elim_none, mul_one] at this
  have hFstNeZero : U.fst ≠ 0 := by
    rw [hU, TrivSqZeroExt.fst_mul, dualNumber_prod_fst]
    refine mul_ne_zero (prod_ne_zero_iff.2 fun m hm => ?_) hfst
    rw [hz, dualLift_fst]
    rw [← hiValueEq] at hm
    exact (map_ne_zero χ).2 ((hMemSupport i' m).1 hm)
  obtain ⟨m₀, hm₀, hr₀⟩ := (mem_filter.1 hiMemSig).2
  have hmZeroMem2 : m₀ ∈ M := hiValueEq ▸ (hMemSupport i' m₀).2 hm₀
  have h1 := (mul_eq_zero.1 (hK (some m₀))).resolve_left hcard
  have h2 : (∏ m ∈ M, z i' m) * (some m₀).elim 1 (z i') * MvPolynomial.aeval (Z i') P =
      U * z i' m₀ := by
    rw [Option.elim_some, hU]
    ring
  rw [h2, DualNumber.snd_mul, hUSnd, zero_mul, add_zero, hz, dualLift_snd] at h1
  rcases mul_eq_zero.1 h1 with h | h
  · exact hFstNeZero h
  rcases mul_eq_zero.1 h with h | h
  · exact (map_ne_zero χ).2 hm₀ h
  · exact hr₀ h

theorem test_exponents_detect_control : ProductCoeffApproximationAssembly := by
  classical
  intro hL hClusterSum hSub boundedExpFamily pointSeparation residueRep Ω _ _ _ n p
  refine ⟨testExponentSet hSub boundedExpFamily p, testExponentSet_card_le hSub boundedExpFamily p,
    fun e he => testExponentSet_sum_le hSub boundedExpFamily p e he, ?_⟩
  intro O N 𝒲 D hnN hsep hE
  have hmem : ∀ l m, p l m = 0 ∨ p l m ∈ 𝒲.H := by
    intro l m
    have hm : (Pi.single m 1 : Fin n → ℕ) ∈ testExponentSet hSub boundedExpFamily p :=
      mem_union_left _ (mem_image_of_mem _ (mem_univ m))
    refine coeff_controlled_root_mem_H hL 𝒲 D (fun l => p l m) hnN (fun j => ?_) l
    have := hE _ hm j
    simpa only [prod_pow_single] using this
  have hint : ∀ l m, p l m ≠ 0 → D (p l m) / p l m ∈ O := by
    by_contra hcon
    push Not at hcon
    obtain ⟨l, m, hw, hnot⟩ := hcon
    obtain ⟨q, hq, hmax⟩ := exists_max_image
      (univ.filter fun q : Fin n × Fin n => p q.1 q.2 ≠ 0)
      (fun q => O.valuation (D (p q.1 q.2) / p q.1 q.2)) ⟨(l, m), by simp [hw]⟩
    have hw₀ : p q.1 q.2 ≠ 0 := (mem_filter.1 hq).2
    set ℓ := D (p q.1 q.2) / p q.1 q.2 with hEllDef
    have hℓ : 1 < O.valuation ℓ := by
      have h1 : 1 < O.valuation (D (p l m) / p l m) := by
        rw [← not_le, O.valuation_le_one_iff]; exact hnot
      exact h1.trans_le (hmax (l, m) (by simp [hw]))
    have hEllNe : ℓ ≠ 0 := by
      rintro h
      rw [h, map_zero] at hℓ
      simp at hℓ
    have hValInvLtOne2 : O.valuation ℓ⁻¹ < 1 := (O.valuation.one_lt_val_iff hEllNe).1 hℓ
    have hD' : ∀ y, (ℓ⁻¹ • D) y / y = ℓ⁻¹ * (D y / y) := fun y => by
      rw [Derivation.smul_apply, smul_eq_mul, mul_div_assoc]
    have key := controlled_of_power_sum_coeffs hClusterSum hSub boundedExpFamily pointSeparation residueRep (trivialWeightSystem 𝒲) (ℓ⁻¹ • D) p hnN
      ?_ hsep ?_ q.1 q.2
    · rcases key with h | ⟨-, h⟩
      · exact hw₀ h
      · change O.valuation ((ℓ⁻¹ • D) (p q.1 q.2) / p q.1 q.2 - 0) < 1 at h
        rw [sub_zero, hD', ← hEllDef, inv_mul_cancel₀ hEllNe, map_one] at h
        exact lt_irrefl _ h
    · intro l' m'
      by_cases hw' : p l' m' = 0
      · exact Or.inl hw'
      refine Or.inr ⟨hw', ?_⟩
      rw [← O.valuation_le_one_iff, hD', map_mul]
      calc O.valuation ℓ⁻¹ * O.valuation (D (p l' m') / p l' m')
          ≤ O.valuation ℓ⁻¹ * O.valuation ℓ := by gcongr; exact hmax (l', m') (by simp [hw'])
        _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hEllNe, map_one]
    · intro e he j
      rcases hE e he j with h | ⟨hsMem18, h⟩
      · exact Or.inl h
      set s := (∏ i, (1 - Polynomial.X * Polynomial.C (∏ m, p i m ^ e m))).coeff j
      have hs0 : s ≠ 0 := ne_zero_of_mem_units 𝒲 hsMem18
      have hDivMem : D s / s ∈ O := by
        have := O.add_mem _ _ ((O.valuation_le_one_iff _).1 h.le) (𝒲.integral s hsMem18)
        rwa [sub_add_cancel] at this
      refine Or.inr ⟨hs0, ?_⟩
      change O.valuation ((ℓ⁻¹ • D) s / s - 0) < 1
      rw [sub_zero, hD', map_mul]
      calc O.valuation ℓ⁻¹ * O.valuation (D s / s) ≤ O.valuation ℓ⁻¹ * 1 :=
            by gcongr; exact (O.valuation_le_one_iff _).2 hDivMem
        _ < 1 := by rwa [mul_one]
  exact controlled_of_power_sum_coeffs hClusterSum hSub boundedExpFamily pointSeparation residueRep 𝒲 D p hnN
    (fun l m => (hmem l m).imp_right fun h => ⟨h, hint l m (ne_zero_of_mem_units 𝒲 h)⟩) hsep hE

end ArithmeticCore.V.AtlasAssembly
