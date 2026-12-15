/- Reading edition
Combines bounded reductions of powers with a monomial count to construct a nonzero integer
polynomial relation with explicit degree and coefficient bounds.
-/

module
public import P.Vojta.A.AlgebraicSizeEstimateAssembly

public section

noncomputable section
namespace ArithmeticCore.V.Vojta.Size2
open MvPolynomial Finset

variable {σ : Type}

private def coeffNorm (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem coeff_norm_eq_sum_superset {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) :
    coeffNorm P = ∑ m ∈ S, (P.coeff m).natAbs := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [mem_support_iff, not_not] at hm
  rw [hm, Int.natAbs_zero]

private theorem coeff_natAbs_le_coeff_norm (P : MvPolynomial σ ℤ) (m : σ →₀ ℕ) :
    (P.coeff m).natAbs ≤ coeffNorm P := by
  by_cases hm : m ∈ P.support
  · exact Finset.single_le_sum (f := fun a => (P.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hm
  · rw [notMem_support_iff.mp hm, Int.natAbs_zero]; exact Nat.zero_le _

private theorem coeff_norm_add_le (P Q : MvPolynomial σ ℤ) :
    coeffNorm (P + Q) ≤ coeffNorm P + coeffNorm Q := by
  classical
  rw [coeff_norm_eq_sum_superset (support_add (p := P) (q := Q)),
    coeff_norm_eq_sum_superset (Finset.subset_union_left (s₂ := Q.support)),
    coeff_norm_eq_sum_superset (Finset.subset_union_right (s₁ := P.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact Int.natAbs_add_le _ _

private theorem coeff_norm_neg3 (P : MvPolynomial σ ℤ) : coeffNorm (-P) = coeffNorm P := by
  simp [coeffNorm, support_neg, Int.natAbs_neg]

private theorem coeff_norm_sub_le3 (P Q : MvPolynomial σ ℤ) :
    coeffNorm (P - Q) ≤ coeffNorm P + coeffNorm Q := by
  rw [sub_eq_add_neg, ← coeff_norm_neg3 Q]; exact coeff_norm_add_le _ _

private theorem coeff_norm_monomial (m : σ →₀ ℕ) (c : ℤ) : coeffNorm (monomial m c) = c.natAbs := by
  classical
  unfold coeffNorm
  rw [support_monomial]
  split_ifs with h
  · simp [h]
  · simp [MvPolynomial.coeff_monomial]

private theorem coeff_norm_one2 : coeffNorm (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, C_apply, coeff_norm_monomial]; rfl

private theorem coeff_norm_sum_le {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    coeffNorm (∑ j ∈ s, f j) ≤ ∑ j ∈ s, coeffNorm (f j) := by
  classical
  refine Finset.induction_on s (by simp [coeffNorm]) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (coeff_norm_add_le _ _).trans (Nat.add_le_add_left ih _)

private theorem coeff_norm_mul_le3 (P Q : MvPolynomial σ ℤ) :
    coeffNorm (P * Q) ≤ coeffNorm P * coeffNorm Q := by
  calc coeffNorm (P * Q)
      = coeffNorm (∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b)) := by
        congr 1
        conv_lhs => rw [P.as_sum, Q.as_sum]
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum, monomial_mul_monomial]
    _ ≤ ∑ a ∈ P.support, coeffNorm (∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b)) :=
        coeff_norm_sum_le _ _
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a * Q.coeff b).natAbs :=
        Finset.sum_le_sum fun a _ => (coeff_norm_sum_le _ _).trans
          (le_of_eq (Finset.sum_congr rfl fun b _ => coeff_norm_monomial _ _))
    _ = coeffNorm P * coeffNorm Q := by
        unfold coeffNorm
        rw [Finset.sum_mul]
        simp only [Int.natAbs_mul, Finset.mul_sum]

private theorem coeff_norm_pow_le (P : MvPolynomial σ ℤ) (k : ℕ) :
    coeffNorm (P ^ k) ≤ coeffNorm P ^ k := by
  induction k with
  | zero => simp [coeff_norm_one2]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (coeff_norm_mul_le3 _ _).trans (Nat.mul_le_mul_right _ ih)

private theorem coeff_norm_prod_le2 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    coeffNorm (∏ j ∈ s, f j) ≤ ∏ j ∈ s, coeffNorm (f j) := by
  classical
  refine Finset.induction_on s (by simp [coeff_norm_one2]) ?_
  intro a s ha ih
  rw [Finset.prod_insert ha, Finset.prod_insert ha]
  exact (coeff_norm_mul_le3 _ _).trans (Nat.mul_le_mul_left _ ih)

private theorem coeff_norm_option_coeff_le (P : MvPolynomial (Option σ) ℤ) (j : ℕ) :
    coeffNorm ((optionEquivLeft ℤ σ P).coeff j) ≤ coeffNorm P := by
  classical
  have hinj : Set.InjOn (fun m : σ →₀ ℕ => m.optionElim j)
      ((optionEquivLeft ℤ σ P).coeff j).support := by
    intro m _ m' _ h
    ext t
    simpa using DFunLike.congr_fun h (some t)
  unfold coeffNorm
  simp_rw [optionEquivLeft_coeff_coeff]
  rw [← Finset.sum_image (f := fun m => (P.coeff m).natAbs) hinj]
  refine Finset.sum_le_sum_of_subset fun m hm => ?_
  obtain ⟨m', hm', rfl⟩ := Finset.mem_image.mp hm
  exact (mem_support_coeff_optionEquivLeft ℤ).mp hm'

private theorem aeval_eq_eval2_option_equiv_left2 {τ K : Type} [CommRing K] (y : τ → K) (x : K)
    (P : MvPolynomial (Option τ) ℤ) :
    aeval (fun o : Option τ => o.elim x y) P =
      (optionEquivLeft ℤ τ P).eval₂ (aeval y).toRingHom x := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [optionEquivLeft_C, Polynomial.eval₂_C, aeval_C]
    simp
  | add p q hp hq => simp [hp, hq, Polynomial.eval₂_add]
  | mul_X p o hp =>
    cases o <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some, Polynomial.eval₂_mul]

private theorem aeval_int_ne_zero_of_algebraic_independent3 {τ K : Type} [Field K] [CharZero K] {y : τ → K}
    (hy : AlgebraicIndependent ℚ y) {c : MvPolynomial τ ℤ} (hc : c ≠ 0) : aeval y c ≠ 0 := by
  intro h
  apply hc
  have h0 : map (algebraMap ℤ ℚ) c = 0 :=
    algebraicIndependent_iff.mp hy _ (by rw [aeval_map_algebraMap]; exact h)
  exact map_injective _ (algebraMap ℤ ℚ).injective_int (h0.trans (map_zero _).symm)

private theorem exists_bounded_scaled_pow_reduction {τ K : Type} [CommRing K] (y : τ → K) (x : K)
    (p : ℕ → MvPolynomial τ ℤ) (e g : ℕ) (hx : ∑ j ∈ range (e + 2), aeval y (p j) * x ^ j = 0)
    (hp : ∀ j, (p j).totalDegree ≤ g ∧ coeffNorm (p j) ≤ 2 ^ g) (k : ℕ) :
    ∃ q : ℕ → MvPolynomial τ ℤ, (∀ j, e + 1 ≤ j → q j = 0) ∧
      (∀ j, (q j).totalDegree ≤ k * g ∧ coeffNorm (q j) ≤ 2 ^ ((g + 1) * k)) ∧
      aeval y (p (e + 1)) ^ k * x ^ k = ∑ j ∈ range (e + 1), aeval y (q j) * x ^ j := by
  induction k with
  | zero =>
    refine ⟨fun j => if j = 0 then 1 else 0, fun j hj => ?_, fun j => ?_, ?_⟩
    · simp only [ite_eq_right_iff]; intro h; omega
    · dsimp only; split_ifs <;> simp [coeffNorm]
    · rw [Finset.sum_range_succ']; simp
  | succ k ih =>
    obtain ⟨q, -, hqb, hPowReduce2⟩ := ih
    set a := p (e + 1)
    have hPowBound8 : 2 ^ g * 2 ^ ((g + 1) * k) + 2 ^ g * 2 ^ ((g + 1) * k) =
        2 ^ ((g + 1) * (k + 1)) := by
      rw [show (g + 1) * (k + 1) = 1 + g + (g + 1) * k by ring, pow_add, pow_add]; ring
    have hA : ∀ j, (if j = 0 then 0 else a * q (j - 1)).totalDegree ≤ (k + 1) * g ∧
        coeffNorm (if j = 0 then 0 else a * q (j - 1)) ≤ 2 ^ g * 2 ^ ((g + 1) * k) := fun j => by
      split_ifs
      · simp [coeffNorm]
      · refine ⟨(totalDegree_mul _ _).trans ?_, (coeff_norm_mul_le3 _ _).trans ?_⟩
        · linarith [(hp (e + 1)).1, (hqb (j - 1)).1]
        · exact Nat.mul_le_mul (hp (e + 1)).2 (hqb (j - 1)).2
    have hB : ∀ j, (q e * p j).totalDegree ≤ (k + 1) * g ∧
        coeffNorm (q e * p j) ≤ 2 ^ g * 2 ^ ((g + 1) * k) := fun j => by
      refine ⟨(totalDegree_mul _ _).trans ?_, (coeff_norm_mul_le3 _ _).trans ?_⟩
      · linarith [(hp j).1, (hqb e).1]
      · rw [mul_comm (2 ^ g)]; exact Nat.mul_le_mul (hqb e).2 (hp j).2
    refine ⟨fun j => if j < e + 1 then (if j = 0 then 0 else a * q (j - 1)) - q e * p j else 0,
      fun j hj => ?_, fun j => ?_, ?_⟩
    · simp only [ite_eq_right_iff]; intro h; omega
    · by_cases h : j < e + 1
      · simp only [h, ↓reduceIte]
        refine ⟨(totalDegree_sub _ _).trans (max_le (hA j).1 (hB j).1),
          (coeff_norm_sub_le3 _ _).trans ?_⟩
        rw [← hPowBound8]; exact Nat.add_le_add (hA j).2 (hB j).2
      · simp [h, coeffNorm]
    · have h1 : ∑ j ∈ range (e + 1), aeval y (p j) * x ^ j = -(aeval y a * x ^ (e + 1)) := by
        rw [Finset.sum_range_succ] at hx; exact eq_neg_of_add_eq_zero_left hx
      have h2 : ∀ j ∈ range (e + 1),
          aeval y (if j < e + 1 then (if j = 0 then 0 else a * q (j - 1)) - q e * p j else 0) *
            x ^ j = aeval y (if j = 0 then 0 else a * q (j - 1)) * x ^ j -
              aeval y (q e) * (aeval y (p j) * x ^ j) := fun j hj => by
        simp only [show j < e + 1 from Finset.mem_range.mp hj, ↓reduceIte, map_sub, map_mul]; ring
      have h3 : aeval y a ^ (k + 1) * x ^ (k + 1) =
          aeval y a * x * ∑ j ∈ range (e + 1), aeval y (q j) * x ^ j := by
        rw [← hPowReduce2]; ring
      rw [Finset.sum_congr rfl h2, Finset.sum_sub_distrib, ← Finset.mul_sum, h1,
        Finset.sum_range_succ', h3, Finset.sum_range_succ, mul_add, Finset.mul_sum]
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, map_mul, map_zero, zero_mul,
        add_zero, sub_eq_add_neg]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by ring
      · ring

private theorem exponent_le_total_degree_of_mem_support3 {p : MvPolynomial σ ℤ} {m : σ →₀ ℕ}
    (h : m ∈ p.support) (i : σ) : m i ≤ p.totalDegree :=
  (monomial_le_degreeOf i h).trans (degreeOf_le_totalDegree p i)

private theorem exists_relation_of_power_reductions {τ ι K : Type} [Fintype τ] [Fintype ι] [Field K]
    (y : τ → K) (z : ι → K) (g D : ℕ) (hι : Fintype.card ι ≤ g)
    (a : ι → MvPolynomial τ ℤ) (ha : ∀ l, aeval y (a l) ≠ 0)
    (hab : ∀ l, (a l).totalDegree ≤ g ∧ coeffNorm (a l) ≤ 2 ^ g)
    (q : ι → ℕ → ℕ → MvPolynomial τ ℤ)
    (hqb : ∀ l k j, (q l k j).totalDegree ≤ k * g ∧ coeffNorm (q l k j) ≤ 2 ^ ((g + 1) * k))
    (hPowReduce2 : ∀ l k, aeval y (a l) ^ k * z l ^ k = ∑ j : Fin g, aeval y (q l k j) * z l ^ (j : ℕ))
    (hcard : 2 * (g ^ Fintype.card ι * (g * g * D + 1) ^ Fintype.card τ) ≤
      (D + 1) ^ Fintype.card ι) :
    ∃ H : MvPolynomial ι ℤ, H ≠ 0 ∧ H.totalDegree ≤ g * D ∧
      coeffNorm H ≤ 2 * ((D + 1) ^ Fintype.card ι) ^ 2 * 2 ^ ((g + 1) * D * g) ∧
      aeval z H = 0 := by
  classical
  have hg : 0 < g := by
    rcases Nat.eq_zero_or_pos g with h | h
    · have hm : Fintype.card ι = 0 := by omega
      rw [hm, pow_zero, pow_zero, one_mul] at hcard
      have : 0 < (g * g * D + 1) ^ Fintype.card τ := by positivity
      omega
    · exact h
  set M := 2 ^ ((g + 1) * D * g) with hM
  set levelCount := (D + 1) ^ Fintype.card ι with hControl
  set X := 2 * levelCount * M with hX
  set B := levelCount * X * M with hB
  set E := g * g * D with hE
  let c : (ι → Fin (D + 1)) → (ι → Fin g) → MvPolynomial τ ℤ :=
    fun α β => ∏ l, a l ^ (D - α l) * q l (α l) (β l)
  have hcz : ∀ α, (∏ l, aeval y (a l) ^ D) * ∏ l, z l ^ (α l : ℕ) =
      ∑ β : ι → Fin g, aeval y (c α β) * ∏ l, z l ^ (β l : ℕ) := by
    intro α
    rw [← Finset.prod_mul_distrib]
    have h1 : ∀ l, aeval y (a l) ^ D * z l ^ (α l : ℕ) =
        ∑ j : Fin g, aeval y (a l ^ (D - α l) * q l (α l) j) * z l ^ (j : ℕ) := by
      intro l
      have hs : aeval y (a l) ^ D = aeval y (a l) ^ (D - α l) * aeval y (a l) ^ (α l : ℕ) := by
        rw [← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp (α l).isLt)]
      rw [hs, mul_assoc, hPowReduce2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_mul, map_pow]; ring
    rw [Finset.prod_congr rfl fun l _ => h1 l, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [c, map_prod, ← Finset.prod_mul_distrib]
  have hcDegree2 : ∀ α β, (c α β).totalDegree ≤ E := by
    intro α β
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ l, (a l ^ (D - α l) * q l (α l) (β l)).totalDegree
        ≤ ∑ _l : ι, g * D := Finset.sum_le_sum fun l _ => by
          refine (totalDegree_mul _ _).trans ?_
          have h1 := (totalDegree_pow (a l) (D - α l)).trans
            (Nat.mul_le_mul_left (D - α l) (hab l).1)
          have h2 := (hqb l (α l) (β l)).1
          have h3 : (D - α l) * g + (α l : ℕ) * g = g * D := by
            rw [← add_mul, Nat.sub_add_cancel (Nat.lt_succ_iff.mp (α l).isLt), mul_comm]
          omega
      _ = Fintype.card ι * (g * D) := by simp
      _ ≤ E := by rw [hE, mul_assoc]; exact Nat.mul_le_mul_right _ hι
  have hSumNonneg24 : ∀ α β, coeffNorm (c α β) ≤ M := by
    intro α β
    refine (coeff_norm_prod_le2 _ _).trans ?_
    calc ∏ l, coeffNorm (a l ^ (D - α l) * q l (α l) (β l))
        ≤ ∏ _l : ι, 2 ^ ((g + 1) * D) := Finset.prod_le_prod fun l _ => by
          refine (coeff_norm_mul_le3 _ _).trans ?_
          calc coeffNorm (a l ^ (D - α l)) * coeffNorm (q l (α l) (β l))
              ≤ (2 ^ g) ^ (D - α l) * 2 ^ ((g + 1) * α l) :=
                Nat.mul_le_mul ((coeff_norm_pow_le _ _).trans
                  (Nat.pow_le_pow_left (hab l).2 _)) (hqb l (α l) (β l)).2
            _ ≤ (2 ^ (g + 1)) ^ (D - α l) * 2 ^ ((g + 1) * α l) :=
                Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
                  (Nat.pow_le_pow_right (by norm_num) (by omega)) _)
            _ = 2 ^ ((g + 1) * D) := by
                rw [← pow_mul, ← pow_add, ← mul_add,
                  Nat.sub_add_cancel (Nat.lt_succ_iff.mp (α l).isLt)]
      _ = 2 ^ ((g + 1) * D * Fintype.card ι) := by
          rw [Finset.prod_const, Finset.card_univ, ← pow_mul]
      _ ≤ M := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hι)
  let mono : (τ → Fin (E + 1)) → τ →₀ ℕ := fun f => Finsupp.equivFunOnFinite.symm fun t => (f t : ℕ)
  let Φ : ((ι → Fin (D + 1)) → ℤ) → (ι → Fin g) × (τ → Fin (E + 1)) → ℤ :=
    fun x coeffIndex => ∑ α, x α * (c α coeffIndex.1).coeff (mono coeffIndex.2)
  let s := Fintype.piFinset fun _ : ι → Fin (D + 1) => Finset.Icc (0 : ℤ) X
  let t := Fintype.piFinset fun _ : (ι → Fin g) × (τ → Fin (E + 1)) => Finset.Icc (-(B : ℤ)) B
  have hst : t.card < s.card := by
    simp only [s, t, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    have h1 : (B + B + 1) < (X + 1) ^ 2 := by
      have : B + B = X * X := by rw [hB, hX]; ring
      have : 0 < X := by rw [hX]; positivity
      nlinarith
    have hT : 0 < g ^ Fintype.card ι * (E + 1) ^ Fintype.card τ :=
      Nat.mul_pos (Nat.pow_pos hg) (Nat.pow_pos (Nat.succ_pos _))
    have e1 : ((B : ℤ) + 1 - -(B : ℤ)).toNat = B + B + 1 := by omega
    have e2 : ((X : ℤ) + 1 - 0).toNat = X + 1 := by omega
    rw [e1, e2, ← hControl]
    calc (B + B + 1) ^ (g ^ Fintype.card ι * (E + 1) ^ Fintype.card τ)
        < ((X + 1) ^ 2) ^ (g ^ Fintype.card ι * (E + 1) ^ Fintype.card τ) :=
          Nat.pow_lt_pow_left h1 hT.ne'
      _ ≤ (X + 1) ^ levelCount := by rw [← pow_mul]; exact Nat.pow_le_pow_right (Nat.succ_pos _) hcard
  have hmaps : ∀ x ∈ s, Φ x ∈ t := by
    intro x hx
    simp only [s, Fintype.mem_piFinset, Finset.mem_Icc] at hx
    simp only [t, Fintype.mem_piFinset, Finset.mem_Icc, ← abs_le]
    intro coeffIndex
    calc |Φ x coeffIndex| ≤ ∑ α, |x α * (c α coeffIndex.1).coeff (mono coeffIndex.2)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _α : ι → Fin (D + 1), (X : ℤ) * M := Finset.sum_le_sum fun α _ => by
          rw [abs_mul]
          refine mul_le_mul (abs_le.mpr ⟨by linarith [(hx α).1], (hx α).2⟩) ?_ (abs_nonneg _)
            (by positivity)
          rw [Int.abs_eq_natAbs]
          exact_mod_cast (coeff_natAbs_le_coeff_norm _ _).trans (hSumNonneg24 α coeffIndex.1)
      _ = B := by simp [hB, hControl]; ring
  obtain ⟨x, hx, x', hx', hNonzero, hΦ⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hst hmaps
  set w := x - x' with hw
  have hw0 : ∀ β, ∑ α, C (w α) * c α β = 0 := by
    intro β
    ext m
    simp only [coeff_sum, coeff_C_mul]
    change _ = (0 : ℤ)
    by_cases hm : ∀ i, m i ≤ E
    · have hmm : m = mono fun i => ⟨m i, Nat.lt_succ_of_le (hm i)⟩ := by ext i; simp [mono]
      have h1 := congrFun hΦ (β, fun i => ⟨m i, Nat.lt_succ_of_le (hm i)⟩)
      simp only [Φ] at h1
      rw [hmm]
      simp only [w, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, h1, sub_self]
    · simp only [not_forall, not_le] at hm
      obtain ⟨i, hi⟩ := hm
      refine Finset.sum_eq_zero fun α _ => ?_
      have h1 : (c α β).coeff m = 0 := by
        by_contra h
        exact absurd ((exponent_le_total_degree_of_mem_support3 (mem_support_iff.mpr h) i).trans
          (hcDegree2 α β)) (not_le.mpr hi)
      rw [h1, mul_zero]
  have hrel : ∑ α, (w α : K) * ∏ l, z l ^ (α l : ℕ) = 0 := by
    have hProdBound : (∏ l, aeval y (a l) ^ D) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun l _ => pow_ne_zero _ (ha l)
    refine (mul_eq_zero.mp ?_).resolve_left hProdBound
    rw [Finset.mul_sum]
    calc ∑ α, (∏ l, aeval y (a l) ^ D) * ((w α : K) * ∏ l, z l ^ (α l : ℕ))
        = ∑ α, (w α : K) * ∑ β, aeval y (c α β) * ∏ l, z l ^ (β l : ℕ) :=
          Finset.sum_congr rfl fun α _ => by rw [← hcz]; ring
      _ = ∑ β, aeval y (∑ α, C (w α) * c α β) * ∏ l, z l ^ (β l : ℕ) := by
          simp only [Finset.mul_sum, map_sum, map_mul, aeval_C, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => ?_
          simp only [eq_intCast]
          ring
      _ = 0 := by simp only [hw0, map_zero, zero_mul, Finset.sum_const_zero]
  let to_exp_poly : (ι → Fin (D + 1)) → ι →₀ ℕ := fun α => Finsupp.equivFunOnFinite.symm fun l => (α l : ℕ)
  have hAuxStep : Function.Injective to_exp_poly := by
    intro α α' h
    funext l
    exact Fin.ext (by simpa [to_exp_poly] using DFunLike.congr_fun h l)
  refine ⟨∑ α, monomial (to_exp_poly α) (w α), ?_, ?_, ?_, ?_⟩
  · obtain ⟨α0, hα0⟩ := Function.ne_iff.mp (sub_ne_zero.mpr hNonzero)
    intro h
    have h1 := congrArg (fun P : MvPolynomial ι ℤ => P.coeff (to_exp_poly α0)) h
    simp only [coeff_sum, coeff_monomial, hAuxStep.eq_iff] at h1
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h1
    exact hα0 h1
  · refine totalDegree_finsetSum_le fun α _ => (totalDegree_monomial_le _ _).trans ?_
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    simp only [to_exp_poly, Finsupp.coe_equivFunOnFinite_symm, id]
    calc ∑ l, (α l : ℕ) ≤ ∑ _l : ι, D :=
          Finset.sum_le_sum fun l _ => Nat.lt_succ_iff.mp (α l).isLt
      _ ≤ g * D := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
          exact Nat.mul_le_mul_right _ hι
  · refine (coeff_norm_sum_le _ _).trans ?_
    simp only [coeff_norm_monomial]
    calc ∑ α, (w α).natAbs ≤ ∑ _α : ι → Fin (D + 1), X := Finset.sum_le_sum fun α _ => by
          have h1 := Fintype.mem_piFinset.mp hx α
          have h2 := Fintype.mem_piFinset.mp hx' α
          simp only [Finset.mem_Icc] at h1 h2
          simp only [w, Pi.sub_apply]
          omega
      _ = 2 * levelCount ^ 2 * M := by simp [hX, hControl]; ring
  · simp only [map_sum, aeval_monomial]
    rw [← hrel]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finsupp.prod_fintype _ _ fun _ => pow_zero _]
    simp [to_exp_poly]

private theorem twice_scaled_pow_le_succ_pow (g m n D : ℕ) (hg : 1 ≤ g) (hnm : n + 1 ≤ m) (hm : m ≤ g)
    (hD : 2 * g ^ (3 * g) ≤ D + 1) : 2 * (g ^ m * (g * g * D + 1) ^ n) ≤ (D + 1) ^ m := by
  have h1 : g * g * D + 1 ≤ g * g * (D + 1) := by nlinarith
  have h2 : (g * g * D + 1) ^ n ≤ (g * g) ^ n * (D + 1) ^ n :=
    (Nat.pow_le_pow_left h1 n).trans_eq (mul_pow _ _ _)
  have h3 : 2 * (g ^ m * (g * g) ^ n) ≤ D + 1 := by
    refine le_trans ?_ hD
    rw [← pow_two, ← pow_mul, ← pow_add]
    exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right hg (by omega))
  calc 2 * (g ^ m * (g * g * D + 1) ^ n) ≤ 2 * (g ^ m * ((g * g) ^ n * (D + 1) ^ n)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)
    _ = 2 * (g ^ m * (g * g) ^ n) * (D + 1) ^ n := by ring
    _ ≤ (D + 1) * (D + 1) ^ n := Nat.mul_le_mul_right _ h3
    _ = (D + 1) ^ (n + 1) := by ring
    _ ≤ (D + 1) ^ m := Nat.pow_le_pow_right (Nat.succ_pos _) hnm

private theorem degree_and_coeff_bounds_of_lift (G G' : ℕ → ℕ) (hGG' : Lift G G') (g m : ℕ) (hg : 1 ≤ g) (hm : m ≤ g) :
    g * (2 * g ^ (3 * g)) ≤ G' g ∧
      2 * ((2 * g ^ (3 * g) + 1) ^ m) ^ 2 * 2 ^ ((g + 1) * (2 * g ^ (3 * g)) * g) ≤ 2 ^ G' g := by
  obtain ⟨⟨-, hG⟩, hG'⟩ := hGG'
  set D := 2 * g ^ (3 * g)
  set u := G g with huDef
  have auxiliaryBlockCompatibility : ∀ b, b ≤ G b := fun b =>
    (Nat.le_succ_of_le (Nat.le_succ b)).trans ((Nat.le_self_pow (by omega) _).trans (hG b))
  have hGLe9 : G u ≤ G' g := by
    refine le_trans ?_ (hG' g)
    rw [show 99 = 97 + 2 from rfl, Function.iterate_add_apply]
    exact Function.id_le_iterate_of_id_le auxiliaryBlockCompatibility 97 (G^[2] g)
  have hu : (g + 2) ^ (g + 2) ≤ u := hG g
  have hw : (u + 2) ^ (u + 2) ≤ G u := hG u
  have hPow27 : 27 ≤ u := by
    refine le_trans ?_ hu
    calc 27 = 3 ^ 3 := by norm_num
      _ ≤ 3 ^ (g + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_left (by omega) _
  have hgu : g + 1 ≤ u := by
    exact (Nat.le_succ _).trans ((Nat.le_self_pow (by omega) _).trans hu)
  have hD1 : D + 1 ≤ u ^ 3 := by
    have h1 : g ^ (3 * g) ≤ (g + 2) ^ (3 * g) := Nat.pow_le_pow_left (by omega) _
    have h2 : 64 ≤ (g + 2) ^ 6 := by
      calc 64 = 2 ^ 6 := by norm_num
        _ ≤ (g + 2) ^ 6 := Nat.pow_le_pow_left (by omega) _
    have h3 : 1 ≤ g ^ (3 * g) := Nat.one_le_pow _ _ hg
    calc D + 1 ≤ (g + 2) ^ 6 * (g + 2) ^ (3 * g) := by
          have := Nat.mul_le_mul h2 h1
          omega
      _ = ((g + 2) ^ (g + 2)) ^ 3 := by rw [← pow_add, ← pow_mul]; ring_nf
      _ ≤ u ^ 3 := Nat.pow_le_pow_left hu 3
  have hPolyBound4 : u ^ 4 ≤ (u + 2) ^ (u + 2) :=
    (Nat.pow_le_pow_left (by omega) 4).trans (Nat.pow_le_pow_right (by omega) (by omega))
  constructor
  · calc g * D ≤ u * u ^ 3 := Nat.mul_le_mul (by omega) (by omega)
      _ = u ^ 4 := by ring
      _ ≤ G' g := hPolyBound4.trans (hw.trans hGLe9)
  · have huBound6 : u ^ 3 ≤ 2 ^ (3 * u) := by
      rw [pow_mul']
      exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le 3
    have hA : (D + 1) ^ m ≤ 2 ^ (3 * u * u) :=
      calc (D + 1) ^ m ≤ (2 ^ (3 * u)) ^ m := Nat.pow_le_pow_left (hD1.trans huBound6) m
        _ = 2 ^ (3 * u * m) := by rw [← pow_mul]
        _ ≤ 2 ^ (3 * u * u) :=
          Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (by omega))
    have hE : (g + 1) * D * g ≤ u * u ^ 3 * u :=
      Nat.mul_le_mul (Nat.mul_le_mul hgu (by omega)) (by omega)
    have hExp : 1 + 3 * u * u * 2 + u * u ^ 3 * u ≤ G' g := by
      have e1 : (u + 2) ^ 6 =
          u ^ 6 + 12 * u ^ 5 + 60 * u ^ 4 + 160 * u ^ 3 + 240 * u ^ 2 + 192 * u + 64 := by ring
      have e2 : u * u ^ 3 * u = u ^ 5 := by ring
      have e3 : 3 * u * u * 2 = 6 * u ^ 2 := by ring
      have h6 : (u + 2) ^ 6 ≤ (u + 2) ^ (u + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    calc 2 * ((D + 1) ^ m) ^ 2 * 2 ^ ((g + 1) * D * g)
        ≤ 2 ^ 1 * (2 ^ (3 * u * u)) ^ 2 * 2 ^ (u * u ^ 3 * u) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hA 2))
            (Nat.pow_le_pow_right (by norm_num) hE)
      _ = 2 ^ (1 + 3 * u * u * 2 + u * u ^ 3 * u) := by rw [← pow_mul, ← pow_add, ← pow_add]
      _ ≤ 2 ^ G' g := Nat.pow_le_pow_right (by norm_num) hExp

theorem uniform_power_four_mass_gap : CountOfLift := by
  intro G G' hGG' E g ι _ z hF hlt
  classical
  obtain ⟨-, hCardLe39, hz⟩ := hF
  choose P hP0 hPb hPz using hz
  have hg : 1 ≤ g := by omega
  let p : ι → Polynomial (MvPolynomial E.τ ℤ) := fun l => optionEquivLeft ℤ E.τ (P l)
  have hp0 : ∀ l, p l ≠ 0 := fun l h =>
    hP0 l ((optionEquivLeft ℤ E.τ).injective (h.trans (map_zero _).symm))
  have hrel : ∀ l, ∑ j ∈ range ((p l).natDegree + 1), aeval E.y ((p l).coeff j) * z l ^ j = 0 :=
    fun l => by
      have h := hPz l
      rw [aeval_eq_eval2_option_equiv_left2, Polynomial.eval₂_eq_sum_range] at h
      exact h
  have hdeg : ∀ l, 1 ≤ (p l).natDegree := by
    intro l
    by_contra h
    have h0 : (p l).natDegree = 0 := by omega
    have hc : (p l).coeff 0 ≠ 0 := by
      intro hc
      apply hp0 l
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, map_zero]
    have h1 := hrel l
    rw [h0] at h1
    simp only [zero_add, Finset.sum_range_one, pow_zero, mul_one] at h1
    exact aeval_int_ne_zero_of_algebraic_independent3 E.indep hc h1
  have hnd : ∀ l, (p l).natDegree ≤ g := fun l => by
    simp only [p, natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree _ _).trans (hPb l).1
  have hpb : ∀ l j, ((p l).coeff j).totalDegree ≤ g ∧ coeffNorm ((p l).coeff j) ≤ 2 ^ g :=
    fun l j => ⟨(totalDegree_coeff_optionEquivLeft_le _ _ _ _).trans (hPb l).1,
      (coeff_norm_option_coeff_le _ _).trans (hPb l).2⟩
  have hx : ∀ l, ∑ j ∈ range ((p l).natDegree - 1 + 2), aeval E.y ((p l).coeff j) * z l ^ j = 0 :=
    fun l => by
      rw [show (p l).natDegree - 1 + 2 = (p l).natDegree + 1 by have := hdeg l; omega]
      exact hrel l
  choose q hqPos2 hqb hPowReduce2 using fun l k => exists_bounded_scaled_pow_reduction E.y (z l) (fun j => (p l).coeff j)
    ((p l).natDegree - 1) g (hx l) (hpb l) k
  have ha : ∀ l, aeval E.y ((p l).coeff ((p l).natDegree - 1 + 1)) ≠ 0 := fun l =>
    aeval_int_ne_zero_of_algebraic_independent3 E.indep (by
      rw [Nat.sub_add_cancel (hdeg l)]
      exact Polynomial.leadingCoeff_ne_zero.mpr (hp0 l))
  have hEvalAux8 : ∀ l k, aeval E.y ((p l).coeff ((p l).natDegree - 1 + 1)) ^ k * z l ^ k =
      ∑ j : Fin g, aeval E.y (q l k j) * z l ^ (j : ℕ) := by
    intro l k
    rw [hPowReduce2 l k, Fin.sum_univ_eq_sum_range (fun j => aeval E.y (q l k j) * z l ^ j)]
    refine Finset.sum_subset (Finset.range_subset_range.mpr (by have := hnd l; omega))
      fun j _ hj => ?_
    rw [hqPos2 l k j (by simp only [Finset.mem_range, not_lt] at hj; omega), map_zero, zero_mul]
  obtain ⟨H, hHNonneg, hHDegree, hLin, hEstimate11⟩ := exists_relation_of_power_reductions E.y z g (2 * g ^ (3 * g))
    hCardLe39 _ ha (fun l => hpb l _) q hqb hEvalAux8 (twice_scaled_pow_le_succ_pow g _ _ _ hg hlt hCardLe39 (by omega))
  obtain ⟨h1, h2⟩ := degree_and_coeff_bounds_of_lift G G' hGG' g _ hg hCardLe39
  exact ⟨H, hHNonneg, ⟨hHDegree.trans h1, hLin.trans h2⟩, hEstimate11⟩

end ArithmeticCore.V.Vojta.Size2
