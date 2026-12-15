/- Reading edition
Constructs finitely many nonvanishing polynomial denominators whose inversion ensures that
linear relations among coordinate differentials survive every field specialisation.
-/

module
public import P.Consequences.D.DerivationsAndTranscendenceBases

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.DifferentialRelationSpecialisation
open MvPolynomial

private theorem total_degree_pderiv_le_sub_one {σ R : Type} [CommSemiring R] (s : σ) (P : MvPolynomial σ R) :
    (pderiv s P).totalDegree ≤ P.totalDegree - 1 := by
  classical
  refine Finset.sup_le fun e he => ?_
  have hmem : e + Finsupp.single s 1 ∈ P.support := by
    rw [mem_support_iff] at he ⊢
    intro h
    exact he (by rw [coeff_pderiv, h, zero_mul])
  have hle := le_totalDegree hmem
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at hle
  omega

private theorem total_degree_zero_of_pderiv_zero {σ R : Type} [CommRing R] [IsDomain R] [CharZero R]
    (P : MvPolynomial σ R) (h : ∀ s, pderiv s P = 0) : P.totalDegree = 0 := by
  classical
  rw [totalDegree_eq_zero_iff]
  intro e he s
  by_contra hs
  have hle : Finsupp.single s 1 ≤ e := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hs)
  have hc : (pderiv s P).coeff (e - Finsupp.single s 1) = 0 := by simp [h s]
  rw [coeff_pderiv, tsub_add_cancel_of_le hle] at hc
  have hNonzero : ((e - Finsupp.single s 1 : σ →₀ ℕ) s + 1 : R) ≠ 0 := Nat.cast_add_one_ne_zero _
  exact (mem_support_iff.mp he) ((mul_eq_zero.mp hc).resolve_right hNonzero)

private theorem pderiv_comm5 {σ R : Type} [CommSemiring R] (i j : σ) (Q : MvPolynomial σ R) :
    pderiv i (pderiv j Q) = pderiv j (pderiv i Q) := by
  classical
  ext e
  simp only [coeff_pderiv]
  rw [add_right_comm e (Finsupp.single i 1) (Finsupp.single j 1), mul_assoc, mul_assoc]
  congr 1
  by_cases h : i = j
  · subst h; rfl
  · simp only [Finsupp.add_apply, Finsupp.single_apply, if_neg h, if_neg (Ne.symm h), add_zero]
    ring

private theorem pderiv_rename_eq_zero_of_not_mem_range2 {σ τ R : Type} [CommSemiring R] (f : τ → σ) {j : σ}
    (hj : ∀ i, f i ≠ j) (P : MvPolynomial τ R) : pderiv j (rename f P) = 0 := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => rw [rename_C, pderiv_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p i hp => simp [map_mul, rename_X, pderiv_mul, hp, pderiv_X, Pi.single_apply, hj i, (hj i).symm]

variable {E K : Type} [Field E] [CharZero E] [Field K] [Algebra E K] {n : Type} [Fintype n]

variable (E) in
private def IndependentOnByPartialDerivatives (w : n → K) (B : Finset n) : Prop :=
  ∀ Q : MvPolynomial n E, (∀ j ∉ B, pderiv j Q = 0) → aeval w Q = 0 → Q = 0

private theorem restricted_eval_injective_empty (w : n → K) : IndependentOnByPartialDerivatives E w ∅ := by
  intro Q hQ h0
  have hC := totalDegree_eq_zero_iff_eq_C.mp
    (total_degree_zero_of_pderiv_zero Q fun j => hQ j (Finset.notMem_empty j))
  rw [hC] at h0 ⊢
  rw [aeval_C] at h0
  rw [(algebraMap E K).injective (h0.trans (map_zero _).symm), C_0]

private theorem algebraic_independent_of_restricted_eval {w : n → K} {B : Finset n}
    (h : IndependentOnByPartialDerivatives E w B) : AlgebraicIndependent E (fun b : B => w b) := by
  rw [AlgebraicIndependent, injective_iff_map_eq_zero]
  intro P hP
  have h1 : rename (Subtype.val : B → n) P = 0 :=
    h _ (fun j hj => pderiv_rename_eq_zero_of_not_mem_range2 _ (fun (i : B) (hi : (i : n) = j) =>
        hj (hi ▸ i.2)) P) (by rw [aeval_rename]; exact hP)
  exact rename_injective _ Subtype.val_injective (h1.trans (map_zero _).symm)

private theorem exists_differential_relation_of_maximal [DecidableEq n] {w : n → K} {B : Finset n} (hB :
    IndependentOnByPartialDerivatives E w B)
    (hmax : ∀ m ∉ B, ¬ IndependentOnByPartialDerivatives E w (insert m B)) (m : n) :
    ∃ (h Q : MvPolynomial n E) (g : n → MvPolynomial n E), aeval w h ≠ 0 ∧ aeval w Q = 0 ∧
      ∀ (F : Type) [Field F] [Algebra E F] (D : Derivation E F F) (x : n → F), aeval x Q = 0 →
        aeval x h * D (x m) = ∑ b ∈ B, aeval x (g b) * D (x b) := by
  classical
  by_cases hm : m ∈ B
  · refine ⟨1, 0, fun b => if b = m then 1 else 0, by simp, by simp, fun F _ _ D x _ => ?_⟩
    rw [Finset.sum_eq_single_of_mem m hm (fun b _ hb => by simp [hb])]
    simp
  have hex : ∃ d, ∃ Q : MvPolynomial n E,
      ((∀ j ∉ B, j ≠ m → pderiv j Q = 0) ∧ aeval w Q = 0 ∧ Q ≠ 0) ∧ Q.totalDegree = d := by
    have := hmax m hm
    simp only [IndependentOnByPartialDerivatives, not_forall] at this
    obtain ⟨Q, hQ, h0, hNonzero⟩ := this
    exact ⟨_, Q, ⟨fun j hj hjm => hQ j (by simp [hj, hjm]), h0, hNonzero⟩, rfl⟩
  obtain ⟨Q, ⟨hQ, h0, hNonzero⟩, hd⟩ := Nat.find_spec hex
  have hDerivative : aeval w (pderiv m Q) ≠ 0 := by
    intro hz
    by_cases hp : pderiv m Q = 0
    · exact hNonzero (hB Q (fun j hj => if hjm : j = m then hjm ▸ hp else hQ j hj hjm) h0)
    · have hpos : 0 < Q.totalDegree := by
        refine Nat.pos_of_ne_zero fun h => hp ?_
        rw [totalDegree_eq_zero_iff_eq_C.mp h, pderiv_C]
      have hlt : (pderiv m Q).totalDegree < Nat.find hex := by
        have := total_degree_pderiv_le_sub_one m Q
        omega
      exact Nat.find_min hex hlt
        ⟨_, ⟨fun j hj hjm => by rw [pderiv_comm5, hQ j hj hjm, map_zero], hz, hp⟩, rfl⟩
  refine ⟨pderiv m Q, Q, fun b => -pderiv b Q, hDerivative, h0, fun F _ _ D x hx => ?_⟩
  have hc := FieldDerivations.map_aeval_of_intertwining D x Q
  rw [hx, map_zero, ← Finset.sum_subset (Finset.subset_univ (insert m B)) ?_, Finset.sum_insert hm] at hc
  · simp only [smul_eq_mul] at hc
    simp only [map_neg, neg_mul, Finset.sum_neg_distrib]
    linear_combination -hc
  · intro j _ hj
    simp only [Finset.mem_insert, not_or] at hj
    rw [hQ j hj.2 hj.1, map_zero, zero_smul]

theorem exists_denominators_for_deriv_relations {E K : Type} [Field E] [CharZero E] [Field K] [Algebra E K] {n : Type} [Fintype n]
    (w : n → K) :
    ∃ h : n → MvPolynomial n E, (∀ m, aeval w (h m) ≠ 0) ∧
      ∀ (S : Subalgebra E K) (hw : ∀ m, w m ∈ S), (∀ m, (aeval w (h m))⁻¹ ∈ S) →
      ∀ a : n → S, (∀ D : Derivation E K K, ∑ m, (a m : K) * D (w m) = 0) →
      ∀ (L : Type) [Field L] [Algebra E L] (ψ : S →ₐ[E] L) (D : Derivation E L L),
        ∑ m, ψ (a m) * D (ψ ⟨w m, hw m⟩) = 0 := by
  classical
  obtain ⟨B, hMemCriterion2, hBmax⟩ := Finset.exists_max_image (Finset.univ.filter (IndependentOnByPartialDerivatives E w)) Finset.card
    ⟨∅, by simp [restricted_eval_injective_empty]⟩
  have hB : IndependentOnByPartialDerivatives E w B := (Finset.mem_filter.mp hMemCriterion2).2
  have hmax : ∀ m ∉ B, ¬ IndependentOnByPartialDerivatives E w (insert m B) := fun m hm hi => by
    have := hBmax _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
    rw [Finset.card_insert_of_notMem hm] at this
    omega
  choose h Q g hh hQ hrel using exists_differential_relation_of_maximal hB hmax
  refine ⟨h, hh, fun S hw hinv a ha L _ _ ψ D => ?_⟩
  obtain ⟨w', hw'⟩ : ∃ w' : n → S, ∀ m, (w' m : K) = w m := ⟨fun m => ⟨w m, hw m⟩, fun _ => rfl⟩
  have hcoe : ∀ p : MvPolynomial n E, ((aeval w' p : S) : K) = aeval w p := fun p => by
    rw [show ((aeval w' p : S) : K) = S.val (aeval w' p) from rfl, comp_aeval_apply]
    simp only [Subalgebra.coe_val, hw']
  obtain ⟨u, hu⟩ : ∃ u : n → S, ∀ m, u m * aeval w' (h m) = 1 :=
    ⟨fun m => ⟨(aeval w (h m))⁻¹, hinv m⟩, fun m => Subtype.ext <| by
      rw [MulMemClass.coe_mul, hcoe, OneMemClass.coe_one]
      exact inv_mul_cancel₀ (hh m)⟩
  obtain ⟨c, hc⟩ : ∃ c : n → S, c = fun b => ∑ m, a m * u m * aeval w' (g m b) := ⟨_, rfl⟩
  have gen : ∀ (F : Type) [Field F] [Algebra E F] (φ : S →ₐ[E] F) (D : Derivation E F F),
      ∑ m, φ (a m) * D (φ (w' m)) = ∑ b ∈ B, φ (c b) * D (φ (w' b)) := by
    intro F _ _ φ D
    have hx : ∀ m, aeval (fun i => φ (w' i)) (Q m) = 0 := fun m => by
      rw [← comp_aeval_apply, show aeval w' (Q m) = 0 from Subtype.ext ((hcoe _).trans (hQ m)), map_zero]
    have hD : ∀ m, D (φ (w' m)) = φ (u m) * ∑ b ∈ B, φ (aeval w' (g m b)) * D (φ (w' b)) := fun m => by
      have := hrel m F D (fun i => φ (w' i)) (hx m)
      simp only [← comp_aeval_apply] at this
      rw [← this, ← mul_assoc, ← map_mul, hu, map_one, one_mul]
    rw [Finset.sum_congr rfl fun m _ => by rw [hD m]]
    simp only [hc, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun m _ => by ring
  have hZeroTerm : ∀ b ∈ B, c b = 0 := by
    intro prodB hNonneg6
    obtain ⟨D, hD⟩ := FieldDerivations.exists_derivation_of_independent (C := K) (K := K)
      (algebraic_independent_of_restricted_eval hB) (fun b : B => if (b : n) = prodB then (1 : K) else 0)
    have := gen K S.val D
    simp only [Subalgebra.coe_val, hw'] at this
    rw [ha D, Finset.sum_eq_single_of_mem prodB hNonneg6 (fun b hb hNonzero => by
      rw [show D (w b) = 0 from (hD ⟨b, hb⟩).trans (if_neg hNonzero), mul_zero])] at this
    rw [show D (w prodB) = 1 from (hD ⟨prodB, hNonneg6⟩).trans (if_pos rfl), mul_one] at this
    simpa using this.symm
  have hfin := gen L ψ D
  rw [Finset.sum_eq_zero (s := B) (fun b hb => by rw [hZeroTerm b hb, map_zero, zero_mul])] at hfin
  have hw'' : ∀ m, (⟨w m, hw m⟩ : S) = w' m := fun m => Subtype.ext (hw' m).symm
  simp only [hw'']
  exact hfin

end ArithmeticResults.LogCotangent2.DifferentialRelationSpecialisation
