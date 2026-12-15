/- Reading edition
Combines chart transfer, contraction and independence estimates to control polynomial
relations at specialized coordinates under a lower bound on a sum over places.
-/

module
public import P.Vojta.E.EffectiveFieldReductionStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.Field
open StatementData NumberField Height MvPolynomial Module
open Fintype (card)

section Bounds
variable {G : ℕ → ℕ}

private lemma add_two_le_apply4 (hG : Good G) (b : ℕ) : b + 2 ≤ G b :=
  calc b + 2 = (b + 2) ^ 1 := (pow_one _).symm
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

private lemma iterate_le_iterate_succ3 (hG : Good G) (i b : ℕ) : G^[i] b ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  have := add_two_le_apply4 hG (G^[i] b)
  omega

private lemma iterate_le_iterate_of_le15 (hG : Good G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') : G^[i] b ≤ G^[j] b' :=
  ((hG.1.iterate i) hb).trans (monotone_nat_of_le_succ (fun k => iterate_le_iterate_succ3 hG k b') hij)

private lemma arithmetic_le_next_growth_iterate (hG : Good G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b ∧ x ^ y ≤ G^[i + 1] b ∧ G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  set m := G^[i] b
  have hPowBound8 : x ^ y ≤ G m := calc
    x ^ y ≤ (m + 2) ^ y := Nat.pow_le_pow_left (by omega) y
    _ ≤ (m + 2) ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G m := hG.2 m
  have hsq : (m + 2) * (m + 2) ≤ G m := calc
    (m + 2) * (m + 2) = (m + 2) ^ 2 := (sq _).symm
    _ ≤ (m + 2) ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G m := hG.2 m
  exact ⟨by nlinarith, (Nat.mul_le_mul hx hy).trans (by nlinarith), hPowBound8, hG.1 hx⟩

private lemma le_iterate_of_le_iterate3 (hG : Good G) {i j b x : ℕ} (hx : x ≤ G^[i] b) (hij : i ≤ j) : x ≤ G^[j] b :=
  hx.trans (iterate_le_iterate_of_le15 hG hij le_rfl)

end Bounds

section SelectionBounds

private lemma bounded_mono68 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 g P) (hg : g ≤ g') :
    Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private lemma algOfSize_mono27 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : AlgOfSize2 g y x)
    (hg : g ≤ g') : AlgOfSize2 g' y x := by
  obtain ⟨H, h0, hb, hH⟩ := h
  exact ⟨H, h0, bounded_mono68 hb hg, hH⟩

private lemma fewOptimal_mono {τ K : Type} [Field K] {y : τ → K} {S : Finset K} {g g' : ℕ} (h : IsAdmissible8 g y S) (hg : g ≤ g') :
    IsAdmissible8 g' y S :=
  ⟨h.1.trans hg, fun x hx => algOfSize_mono27 (h.2 x hx) hg⟩

private lemma fewOptimal_subset {τ K : Type} [Field K] {y : τ → K} {S T : Finset K} {g : ℕ} (h : IsAdmissible8 g y S) (hT : T ⊆ S) :
    IsAdmissible8 g y T :=
  ⟨(Finset.card_le_card hT).trans h.1, fun x hx => h.2 x (hT hx)⟩

private lemma few_optimal_union {τ K : Type} [Field K] [DecidableEq K] {y : τ → K} {S T : Finset K} {g g' : ℕ}
    (hS : IsAdmissible8 g y S) (hT : IsAdmissible8 g' y T) : IsAdmissible8 (g + g') y (S ∪ T) := by
  refine ⟨(Finset.card_union_le _ _).trans (Nat.add_le_add hS.1 hT.1), fun x hx => ?_⟩
  rcases Finset.mem_union.1 hx with h | h
  exacts [algOfSize_mono27 (hS.2 x h) (Nat.le_add_right _ _), algOfSize_mono27 (hT.2 x h) (Nat.le_add_left _ _)]

private lemma boundedFieldSetup_mono3 {g g' : ℕ} {X : DerivationFrame} {τ γ ι : Type} [Fintype τ] [Fintype γ] [Fintype ι] {y : τ → X.K}
    {c : γ → X.K} {w : ι → X.K} (h : Sized2 g X y c w) (hg : g ≤ g') : Sized2 g' X y c w :=
  ⟨h.indep, h.base, h.top, h.card_le.trans hg, fun j => algOfSize_mono27 (h.size.1 j) hg,
    fun l => algOfSize_mono27 (h.size.2.1 l) hg, fun i => algOfSize_mono27 (h.size.2.2 i) hg⟩

private lemma hasSmallAuxPolynomial_mono4 {σ F : Type} [Field F] [NumberField F] {e e' : ℕ} {r : ℝ} {t : σ → F}
    (h : HasBoundedRelation e r t) (he : e ≤ e') : HasBoundedRelation e' r t := by
  obtain ⟨H, h0, hd, hc, hH⟩ := h
  exact ⟨H, h0, hd.trans he, hc, hH⟩

end SelectionBounds

section Values
variable {K F : Type} [Field K] [Field F]

private lemma val_of_mem11 (z : RationalPoint2 K F) {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  unfold RationalPoint2.val; simp [h]

private lemma val_zero2 (z : RationalPoint2 K F) : z.val 0 = 0 := by
  rw [val_of_mem11 z (zero_mem _)]; exact map_zero z.φ

private lemma val_one2 (z : RationalPoint2 K F) : z.val 1 = 1 := by
  rw [val_of_mem11 z (one_mem _)]; exact map_one z.φ

private lemma val_ne_zero4 (z : RationalPoint2 K F) {y : K} (hy : y ≠ 0) (h : y ∈ z.A) (h' : y⁻¹ ∈ z.A) : z.val y ≠ 0 := by
  have key : z.φ ⟨y, h⟩ * z.φ ⟨y⁻¹, h'⟩ = 1 := by
    rw [← map_mul, ← map_one z.φ]; congr 1; exact Subtype.ext (mul_inv_cancel₀ hy)
  rw [val_of_mem11 z h]; exact left_ne_zero_of_mul_eq_one key

end Values

private lemma coord_ne_zero_of_log_jacobian_ne_zero {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
    {d : ι → Derivation ℚ K K} {v : ι → K} (h : logJacobianDet d v ≠ 0) (i : ι) : v i ≠ 0 := by
  intro hi
  apply h
  unfold logJacobianDet
  exact Matrix.det_eq_zero_of_column_eq_zero i fun a => by simp [hi]

private lemma ht_nonneg {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma log_abs_discr_nonneg26 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero (K := F)))

private lemma hasSmallAuxPolynomial_of_logJacobian_bound {G : ℕ → ℕ} (hG : Good G) (gate : ChartTransferStatement G) {g : ℕ} {X : DerivationFrame} {τ γ μ : Type}
    [Fintype τ] [Fintype γ] [Fintype μ] {y : τ → X.K} {c : γ → X.K} {w : μ → X.K} (hS : Sized2 g X y c w)
    (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K) (hB : card B ≤ g) (hξ : ∀ β i, AlgOfSize2 g y (ξ β i))
    (hNonzero : ∀ β, logJacobianDet X.D (ξ β) ≠ 0) :
    ∃ 𝒢 : Finset X.K, IsAdmissible8 (G g) y 𝒢 ∧ ∀ (g₁ : ℕ) (δ C : ℝ), g ≤ g₁ → 1 ≤ g₁ * δ → C ≤ g₁ →
      ∀ (F : Type) [Field F] [NumberField F] (g₂ : ℕ) (r : ℝ), g₁ + finrank ℚ F ≤ g₂ → 1 ≤ g₂ * r →
        ∀ (z : RationalPoint2 X.K F) (J : ℝ), (∀ f ∈ 𝒢, f ∈ z.A) → G g₂ * (1 + Real.log |(discr F : ℝ)|) ≤ J →
          (∀ j, G g₂ * ht (z.val (c j)) ≤ J) → (∀ f ∈ 𝒢, ht (z.val f) ≤ C * J) → ∀ a b,
          δ * finrank ℚ F * J ≤ placeLogSum (fun β => z.val (logJacobianDet X.D (ξ β))) (fun β i => z.val (ξ β i)) a b →
          HasBoundedRelation (G g₁) (r * J) fun i => z.val (X.T i) := by
  rcases Nat.eq_zero_or_pos X.s with hs | hs
  · refine ⟨∅, ⟨by simp, by simp⟩, ?_⟩
    intro g₁ δ C _ hδ _ F _ _ g₂ r _ _ z J _ hIndexJ _ _ a b hle
    have : IsEmpty (Fin X.s) := by rw [hs]; infer_instance
    have h1 : (fun β => z.val (logJacobianDet X.D (ξ β))) = fun _ => 1 := by
      funext β; rw [logJacobianDet, Matrix.det_isEmpty, val_one2]
    have h0 : placeLogSum (fun _ : B => (1 : F)) (fun β i => z.val (ξ β i)) a b = 0 := by simp [placeLogSum]
    rw [h1, h0] at hle
    have hg₁ : (0 : ℝ) ≤ g₁ := Nat.cast_nonneg _
    have hDeltaPos : 0 < δ := by
      by_contra h
      have := mul_nonpos_of_nonneg_of_nonpos hg₁ (not_lt.1 h)
      linarith
    have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have hGSq : (2 : ℝ) ≤ G g₂ := by exact_mod_cast (by omega : 2 ≤ g₂ + 2).trans (add_two_le_apply4 hG g₂)
    have hJNonneg : 0 < J := lt_of_lt_of_le (mul_pos (by linarith) (by linarith [log_abs_discr_nonneg26 F])) hIndexJ
    have := mul_pos (mul_pos hDeltaPos hd) hJNonneg
    linarith
  · exact gate g X τ γ μ y c w hS hs B ξ hB hξ hNonzero

private lemma auxiliary_iterate_bounds {G : ℕ → ℕ} (hG : Good G) (g : ℕ) :
    (G g + G g * G (G g) * (g + 1)) * (2 * (g + 1)) ≤ G^[6] g ∧
    G g + G (G g) + G (g + g * (g + 1) ^ g) + G (G (g + g * (g + 1) ^ g)) + (2 * (g * g + g) + G g) ≤ G^[8] g ∧
    g + g * (g + 1) ^ g + 2 * (g + 1) + G (G (g + g * (g + 1) ^ g)) * (g + 1) ≤ G^[8] g := by
  have relativeMass : ∀ k, g ≤ G^[k] g := fun k => le_iterate_of_le_iterate3 hG (i := 0) (le_refl g) (Nat.zero_le k)
  have l1 : g + 1 ≤ G^[1] g := by have := add_two_le_apply4 hG g; exact (by omega : g + 1 ≤ g + 2).trans this
  have hOrbit : ∀ k, 1 ≤ k → G g ≤ G^[k] g := fun k hk => le_iterate_of_le_iterate3 hG (i := 1) (le_refl (G g)) hk
  have routing_lower_bound : G (G g) ≤ G^[2] g := le_rfl
  have routing_index_count_le_two_pow_T : g + g * (g + 1) ^ g ≤ G^[4] g :=
    (arithmetic_le_next_growth_iterate hG (relativeMass 3) (arithmetic_le_next_growth_iterate hG (relativeMass 2) (arithmetic_le_next_growth_iterate hG l1 (relativeMass 1)).2.2.1).2.1).1
  have routing_cost_le_q_mul_overflow : G (G (g + g * (g + 1) ^ g)) ≤ G^[6] g := (arithmetic_le_next_growth_iterate hG (arithmetic_le_next_growth_iterate hG routing_index_count_le_two_pow_T routing_index_count_le_two_pow_T).2.2.2 (arithmetic_le_next_growth_iterate hG routing_index_count_le_two_pow_T routing_index_count_le_two_pow_T).2.2.2).2.2.2
  refine ⟨?_, ?_, ?_⟩
  · have a2 := (arithmetic_le_next_growth_iterate hG (arithmetic_le_next_growth_iterate hG (hOrbit 2 (by omega)) routing_lower_bound).2.1 (le_iterate_of_le_iterate3 hG l1 (by omega : 1 ≤ 3))).2.1
    have a3 := (arithmetic_le_next_growth_iterate hG (hOrbit 4 (by omega)) a2).1
    have hMulLeftLe := (arithmetic_le_next_growth_iterate hG (le_iterate_of_le_iterate3 hG l1 (by omega : 1 ≤ 4)) (le_iterate_of_le_iterate3 hG l1 (by omega : 1 ≤ 4))).1
    have hMulRightLe := (arithmetic_le_next_growth_iterate hG a3 hMulLeftLe).2.1
    convert hMulRightLe using 2; ring
  · have a1 := (arithmetic_le_next_growth_iterate hG (hOrbit 2 (by omega)) routing_lower_bound).1
    have a3 := (arithmetic_le_next_growth_iterate hG (le_iterate_of_le_iterate3 hG a1 (by omega : 3 ≤ 5)) (arithmetic_le_next_growth_iterate hG routing_index_count_le_two_pow_T routing_index_count_le_two_pow_T).2.2.2).1
    have hMulLeftLe := (arithmetic_le_next_growth_iterate hG a3 routing_cost_le_q_mul_overflow).1
    have b2 := (arithmetic_le_next_growth_iterate hG (arithmetic_le_next_growth_iterate hG (relativeMass 1) (relativeMass 1)).2.1 (relativeMass 2)).1
    have first_construction_cost_le_size := (arithmetic_le_next_growth_iterate hG (arithmetic_le_next_growth_iterate hG b2 b2).1 (hOrbit 4 (by omega))).1
    have c1 := (arithmetic_le_next_growth_iterate hG hMulLeftLe (le_iterate_of_le_iterate3 hG first_construction_cost_le_size (by omega : 5 ≤ 7))).1
    convert c1 using 2; ring
  · have a2 := (arithmetic_le_next_growth_iterate hG (le_iterate_of_le_iterate3 hG routing_index_count_le_two_pow_T (by omega : 4 ≤ 6)) (le_iterate_of_le_iterate3 hG (arithmetic_le_next_growth_iterate hG l1 l1).1 (by omega : 2 ≤ 6))).1
    have a3 := (arithmetic_le_next_growth_iterate hG routing_cost_le_q_mul_overflow (le_iterate_of_le_iterate3 hG l1 (by omega : 1 ≤ 6))).2.1
    have hMulLeftLe := (arithmetic_le_next_growth_iterate hG a2 a3).1
    convert hMulLeftLe using 2; ring

theorem relation_bound_holds : EmbeddedRelationOfFrameRelation := by
  intro compare G G' hL hEstimates independence contraction gate g X τ γ μ _ _ _ y c w hS K₀ _ _ hfg ι n shiftDerivation T₀ hT B _ u
    hnB hu hj
  classical
  have hG := hL.1
  have hcard := hS.card_le
  have hgLe : g + 2 ≤ G^[1] g := add_two_le_apply4 hG g
  let E : IndependentParameterField := { K := X.K, τ := τ, y := y, indep := hS.indep }
  obtain ⟨ψ, S, genSet, hFc, hSSub2, hContract, hcon⟩ := contraction g X τ γ μ y c w hS K₀ hfg ι n shiftDerivation T₀ hT B u hnB hu hj
  have hFAux : IsAdmissible8 (G g) y S := fewOptimal_subset hFc hContract
  obtain ⟨auxGens, hOneLeF, hR1⟩ := independence E (G g) γ c S
    ⟨by change card τ ≤ G^[1] g; omega, by change card γ ≤ G^[1] g; omega,
      fun j => algOfSize_mono27 (hS.size.1 j) (by change g ≤ G^[1] g; omega)⟩ hFAux
    (fun f hf => hS.base ▸ hSSub2 f hf)
  let B' := {p : B × (Fin X.s → Fin n) // logJacobianDet X.D (ι ∘ u p.1 ∘ p.2) ≠ 0}
  let ξ : B' → Fin X.s → X.K := fun p => ι ∘ u p.1.1 ∘ p.1.2
  have hComp2 := auxiliary_iterate_bounds hG g
  set hStepAux5 := g + g * (g + 1) ^ g
  have hgAux7 : g ≤ hStepAux5 := Nat.le_add_right _ _
  have hB' : card B' ≤ hStepAux5 := by
    refine (Fintype.card_subtype_le _).trans ?_
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have h1 : n ^ X.s ≤ (g + 1) ^ g := (Nat.pow_le_pow_left (by omega) _).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
    have h2 : card B ≤ g := by omega
    calc card B * n ^ X.s ≤ g * (g + 1) ^ g := Nat.mul_le_mul h2 h1
      _ ≤ hStepAux5 := Nat.le_add_left _ _
  obtain ⟨heightGens, hFg, hgate⟩ := hasSmallAuxPolynomial_of_logJacobian_bound hG gate (boundedFieldSetup_mono3 hS hgAux7) B' ξ hB'
    (fun β i => algOfSize_mono27 (hu _ _) hgAux7) (fun β => β.2)
  have hSelfLeG : hStepAux5 ≤ G hStepAux5 := by have := add_two_le_apply4 hG hStepAux5; omega
  obtain ⟨extraGens, hNormSq, hSqBound⟩ := independence E (G hStepAux5) (γ ⊕ μ) (Sum.elim c w) heightGens
    ⟨by change card τ ≤ G hStepAux5; omega, by rw [Fintype.card_sum]; omega, fun l => by
      rcases l with j | l
      exacts [algOfSize_mono27 (hS.size.1 j) (by omega), algOfSize_mono27 (hS.size.2.1 l) (by omega)]⟩ hFg
    (fun f _ => by rw [hS.top]; exact IntermediateField.mem_top)
  let V : Finset X.K := Finset.univ.image (fun q : B × Fin n => ι (u q.1 q.2)) ∪
    Finset.univ.image (fun a => ι (logJacobianDet shiftDerivation (u a)))
  have hNondegV : ∀ a i, ι (u a i) ∈ V := fun a i => Finset.mem_union_left _
    (Finset.mem_image_of_mem (fun q : B × Fin n => ι (u q.1 q.2)) (Finset.mem_univ (a, i)))
  have hMemV4 : ∀ a, ι (logJacobianDet shiftDerivation (u a)) ∈ V := fun a => Finset.mem_union_right _
    (Finset.mem_image_of_mem (fun a => ι (logJacobianDet shiftDerivation (u a))) (Finset.mem_univ a))
  have extended_coordinate_height_bounds : ∀ x ∈ V, AlgOfSize2 g y x := by
    intro x hx
    rcases Finset.mem_union.1 hx with h | h <;> obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 h
    exacts [hu q.1 q.2, (hj q).2]
  have hVc : V.card ≤ g * g + g := by
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_image_le).trans ?_)
      ((Finset.card_image_le).trans ?_))
    · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      exact Nat.mul_le_mul (by omega) (by omega)
    · rw [Finset.card_univ]; omega
  have hCover : IsAdmissible8 (2 * (g * g + g) + G g) y (V ∪ V.image (·⁻¹)) := by
    refine ⟨(Finset.card_union_le _ _).trans (by have := Finset.card_image_le (s := V) (f := (·⁻¹)); omega),
      fun x hx => ?_⟩
    rcases Finset.mem_union.1 hx with h | h
    · exact algOfSize_mono27 (extended_coordinate_height_bounds x h) (by omega)
    · obtain ⟨x, hxV, rfl⟩ := Finset.mem_image.1 h
      exact algOfSize_mono27 (hEstimates.1 E g x x (extended_coordinate_height_bounds x hxV) (extended_coordinate_height_bounds x hxV)).2.2.2.1 (by omega)
  set g₁ := hStepAux5 + 2 * (g + 1) + G (G hStepAux5) * (g + 1)
  have hFewOpt : G g + G (G g) + G hStepAux5 + G (G hStepAux5) + (2 * (g * g + g) + G g) ≤ G' g :=
    hComp2.2.1.trans ((iterate_le_iterate_of_le15 hG (by omega : 8 ≤ 99) le_rfl).trans (hL.2 g))
  have overflow_le_bucket_capacity : g₁ ≤ G^[8] g := hComp2.2.2
  have hG₁ : G g₁ ≤ G' g :=
    ((arithmetic_le_next_growth_iterate hG overflow_le_bucket_capacity overflow_le_bucket_capacity).2.2.2).trans ((iterate_le_iterate_of_le15 hG (by omega : 9 ≤ 99) le_rfl).trans (hL.2 g))
  refine ⟨genSet ∪ auxGens ∪ heightGens ∪ extraGens ∪ (V ∪ V.image (·⁻¹)),
    fewOptimal_mono (few_optimal_union (few_optimal_union (few_optimal_union (few_optimal_union hFc hOneLeF) hFg) hNormSq) hCover) hFewOpt, ?_⟩
  intro F _ _ g' r hg' hr z J hz hIndexJ hCoeffBound3 hWeighted a b hab
  have hInput5 : ∀ f ∈ genSet, f ∈ z.A := fun f h => hz f (by simp [h])
  have hLt : ∀ f ∈ auxGens, f ∈ z.A := fun f h => hz f (by simp [h])
  have hGoodAll : ∀ f ∈ heightGens, f ∈ z.A := fun f h => hz f (by simp [h])
  have hz2 : ∀ f ∈ extraGens, f ∈ z.A := fun f h => hz f (by simp [h])
  have hzV : ∀ x ∈ V, x ∈ z.A ∧ x⁻¹ ∈ z.A := fun x hx =>
    ⟨hz x (Finset.mem_union_right _ (Finset.mem_union_left _ hx)),
      hz _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)))⟩
  have hgg' : g ≤ g' := by omega
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hlog := log_abs_discr_nonneg26 F
  have hM2 : 2 ≤ G' g' := by
    have := add_two_le_apply4 hG g'
    exact (by omega : 2 ≤ g' + 2).trans (this.trans ((iterate_le_iterate_of_le15 hG (by omega : 1 ≤ 99) le_rfl).trans (hL.2 g')))
  set M : ℝ := (G' g' : ℝ) with hM
  have hM1 : (1 : ℝ) ≤ M := by rw [hM]; exact_mod_cast (by omega : 1 ≤ G' g')
  have hLeJ : M ≤ J := calc
    M = M * 1 := (mul_one M).symm
    _ ≤ M * (1 + Real.log |(discr F : ℝ)|) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    _ ≤ J := hIndexJ
  have hJ1 : 1 ≤ J := hM1.trans hLeJ
  have hcAux11 : ∀ j, ht (z.val (c j)) ≤ J := fun j =>
    (le_mul_of_one_le_left (ht_nonneg _) hM1).trans (hCoeffBound3 j)
  have hSumLe3 : M * ∑ j, ht (z.val (c j)) ≤ g * J := by
    rw [Finset.mul_sum]
    calc ∑ j, M * ht (z.val (c j)) ≤ ∑ _j : γ, J := Finset.sum_le_sum fun j _ => hCoeffBound3 j
      _ = card γ * J := by simp
      _ ≤ g * J := mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : card γ ≤ g)) (by linarith)
  have hOneLeH : (0 : ℝ) ≤ G (G g) := Nat.cast_nonneg _
  have hRS : ∀ f ∈ S, M * ht (z.val f) ≤ G (G g) * (g + 1) * J := fun f hf => by
    have h := hR1 F z hLt f hf
    calc M * ht (z.val f) ≤ M * (G (G g) * (1 + ∑ j, ht (z.val (c j)))) :=
          mul_le_mul_of_nonneg_left h (by linarith)
      _ = G (G g) * (M + M * ∑ j, ht (z.val (c j))) := by ring
      _ ≤ G (G g) * (J + g * J) := mul_le_mul_of_nonneg_left (by linarith) hOneLeH
      _ = G (G g) * (g + 1) * J := by ring
  have hSumEq18 : M * ∑ k : S, ht (z.val k) ≤ G g * (G (G g) * (g + 1) * J) := by
    rw [Finset.mul_sum]
    calc ∑ k : S, M * ht (z.val k) ≤ ∑ _k : S, G (G g) * (g + 1) * J :=
          Finset.sum_le_sum fun k _ => hRS k k.2
      _ = S.card * (G (G g) * (g + 1) * J) := by simp
      _ ≤ G g * (G (G g) * (g + 1) * J) := mul_le_mul_of_nonneg_right (by exact_mod_cast hFAux.1) (by positivity)
  have hMBound11 : ((G g + G g * G (G g) * (g + 1)) * (2 * (g + 1)) : ℝ) ≤ M := by
    rw [hM]; exact_mod_cast hComp2.1.trans ((iterate_le_iterate_of_le15 hG (by omega : 6 ≤ 99) hgg').trans (hL.2 g'))
  have hUpper : (G g + ∑ k : S, ht (z.val k)) * (2 * (g + 1)) ≤ J := by
    have hN : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
    have h1 : M * ((G g + ∑ k : S, ht (z.val k)) * (2 * (g + 1))) ≤ M * J := by
      calc M * ((G g + ∑ k : S, ht (z.val k)) * (2 * (g + 1)))
          = (M * G g + M * ∑ k : S, ht (z.val k)) * (2 * (g + 1)) := by ring
        _ ≤ (G g * J + G g * (G (G g) * (g + 1) * J)) * (2 * (g + 1)) := by
          have e1 : M * G g ≤ G g * J := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hLeJ hN
          exact mul_le_mul_of_nonneg_right (add_le_add e1 hSumEq18) (by positivity)
        _ = (G g + G g * G (G g) * (g + 1)) * (2 * (g + 1)) * J := by ring
        _ ≤ M * J := mul_le_mul_of_nonneg_right hMBound11 (by linarith)
    exact le_of_mul_le_mul_left h1 (by linarith)
  obtain ⟨a', b', hab'⟩ := compare F B B' (Fin n) (Fin X.s) S (fun β => z.val (ι (logJacobianDet shiftDerivation (u β))))
    (fun β i => z.val (ι (u β i))) (fun β => z.val (logJacobianDet X.D (ξ β))) (fun β i => z.val (ξ β i))
    (fun k => z.val k) (z.val ψ) (G g) (hcon F z hInput5).1
    (fun β => val_ne_zero4 z ((map_ne_zero ι).mpr (hj β).1) (hzV _ (hMemV4 β)).1 (hzV _ (hMemV4 β)).2)
    (fun β i => val_ne_zero4 z ((map_ne_zero ι).mpr (coord_ne_zero_of_log_jacobian_ne_zero (hj β).1 i)) (hzV _ (hNondegV β i)).1
      (hzV _ (hNondegV β i)).2)
    (fun v m hm hk β => by
      obtain ⟨e, hNonzero, h1, h2⟩ := (hcon F z hInput5).2 v m hm (fun x hx => hk ⟨x, hx⟩) β
      exact ⟨⟨(β, e), fun h0 => hNonzero (by rw [show logJacobianDet X.D (ι ∘ u β ∘ e) = 0 from h0, val_zero2])⟩,
        fun i' => ⟨e i', rfl⟩, h1, h2⟩) a b
  set quad_lower_bound_of_immersion := placeLogSum (fun β => z.val (logJacobianDet X.D (ξ β))) (fun β i => z.val (ξ β i)) a' b'
  have hFrameEstimate : 1 / (2 * ((g : ℝ) + 1)) * finrank ℚ F * J ≤ quad_lower_bound_of_immersion := by
    have hg1 : (0 : ℝ) ≤ g + 1 := by positivity
    have h1 := mul_le_mul_of_nonneg_left hab' hg1
    have h2 := mul_le_mul_of_nonneg_left hUpper hd.le
    have h3 : (finrank ℚ F : ℝ) * J ≤ 2 * (g + 1) * quad_lower_bound_of_immersion := by linear_combination 2 * hab + 2 * h1 + h2
    rw [show 1 / (2 * ((g : ℝ) + 1)) * finrank ℚ F * J = finrank ℚ F * J / (2 * (g + 1)) by ring,
      div_le_iff₀ (by positivity)]
    linarith
  have hG₂ : G (g₁ + g') ≤ G' g' := by
    have a1 := (arithmetic_le_next_growth_iterate hG (overflow_le_bucket_capacity.trans (iterate_le_iterate_of_le15 hG le_rfl hgg')) (le_iterate_of_le_iterate3 hG (le_refl g') (by omega : 0 ≤ 8))).1
    exact (arithmetic_le_next_growth_iterate hG a1 a1).2.2.2.trans ((iterate_le_iterate_of_le15 hG (by omega : 10 ≤ 99) le_rfl).trans (hL.2 g'))
  have hGLeM : (G (g₁ + g') : ℝ) ≤ M := by rw [hM]; exact_mod_cast hG₂
  have hr0 : 0 < r := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg g' : (0 : ℝ) ≤ g') (not_lt.1 h)
    linarith
  have hrel := hgate g₁ (1 / (2 * ((g : ℝ) + 1))) ((G (G hStepAux5) * (g + 1) : ℕ) : ℝ) (by omega)
    (by
      rw [mul_one_div, le_div_iff₀ (by positivity), one_mul]
      exact_mod_cast (by omega : 2 * (g + 1) ≤ g₁))
    (by exact_mod_cast (by omega : G (G hStepAux5) * (g + 1) ≤ g₁))
    F (g₁ + g') r (by omega)
    (by push_cast; rw [add_mul]; linarith [mul_nonneg (Nat.cast_nonneg g₁ : (0 : ℝ) ≤ g₁) hr0.le])
    z J hGoodAll
    (le_trans (mul_le_mul_of_nonneg_right hGLeM (by linarith)) hIndexJ)
    (fun j => le_trans (mul_le_mul_of_nonneg_right hGLeM (ht_nonneg _)) (hCoeffBound3 j))
    (fun f hf => by
      have h := hSqBound F z hz2 f hf
      rw [Fintype.sum_sum_type] at h
      simp only [Sum.elim_inl, Sum.elim_inr] at h
      have hFourK : ∑ j, ht (z.val (c j)) ≤ card γ * J := by
        calc ∑ j, ht (z.val (c j)) ≤ ∑ _j : γ, J := Finset.sum_le_sum fun j _ => hcAux11 j
          _ = card γ * J := by simp
      have hSwap : ∑ l, ht (z.val (w l)) ≤ card μ * J := by
        calc ∑ l, ht (z.val (w l)) ≤ ∑ _l : μ, J := Finset.sum_le_sum fun l _ => hWeighted l
          _ = card μ * J := by simp
      have hGammaCast : (card γ : ℝ) + card μ ≤ g := by exact_mod_cast (by omega : card γ + card μ ≤ g)
      have hH : (0 : ℝ) ≤ G (G hStepAux5) := Nat.cast_nonneg _
      push_cast
      calc ht (z.val f) ≤ G (G hStepAux5) * (1 + (∑ j, ht (z.val (c j)) + ∑ l, ht (z.val (w l)))) := h
        _ ≤ G (G hStepAux5) * ((g + 1) * J) := by
          have h4 : ((card γ : ℝ) + card μ) * J ≤ g * J := mul_le_mul_of_nonneg_right hGammaCast (by linarith)
          exact mul_le_mul_of_nonneg_left (by linarith) hH
        _ = G (G hStepAux5) * (g + 1) * J := by ring)
    a' b' hFrameEstimate
  exact hasSmallAuxPolynomial_mono4 hrel hG₁

end ArithmeticCore.V.Vojta.Field
