/- Reading edition
Combines real inequality lemmas, nonvanishing log derivative determinants and small
optimal element sets to produce height bounded polynomial relations among specialized
transcendence coordinates.
-/

module
public import P.Vojta.E.EffectiveFieldReductionStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.Field
open StatementData NumberField Height MvPolynomial Module
open Fintype (card)

section Values
variable {K F : Type} [Field K] [Field F]

private theorem val_of_mem9 (z : RationalPoint2 K F) {x : K} (h : x ∈ z.A) : z.val x = z.φ ⟨x, h⟩ := by
  unfold RationalPoint2.val; simp [h]

private theorem val_zero2 (z : RationalPoint2 K F) : z.val 0 = 0 := by
  rw [val_of_mem9 z (zero_mem _)]; exact map_zero z.φ

private theorem val_one2 (z : RationalPoint2 K F) : z.val 1 = 1 := by
  rw [val_of_mem9 z (one_mem _)]; exact map_one z.φ

private theorem val_ne_zero3 (z : RationalPoint2 K F) {x : K} (hx : x ≠ 0) (h : x ∈ z.A) (h' : x⁻¹ ∈ z.A) :
    z.val x ≠ 0 := by
  have key : z.φ ⟨x, h⟩ * z.φ ⟨x⁻¹, h'⟩ = 1 := by
    rw [← map_mul, ← map_one z.φ]; congr 1; exact Subtype.ext (mul_inv_cancel₀ hx)
  rw [val_of_mem9 z h]; exact left_ne_zero_of_mul_eq_one key

end Values

section Bounds
variable {G G' : ℕ → ℕ}

private theorem sq_add_two_le_apply (hG : Good G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

private theorem self_le_apply2 (hG : Good G) (b : ℕ) : b ≤ G b := by
  nlinarith [sq_add_two_le_apply hG b]

private theorem iterate_le_iterate_of_le13 (hG : Good G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  calc G^[i] b ≤ G^[i] b' := hG.1.iterate i hb
    _ ≤ G^[k] (G^[i] b') := Function.id_le_iterate_of_id_le (self_le_apply2 hG) k _
    _ = G^[i + k] b' := by rw [add_comm, Function.iterate_add_apply]

private theorem iterate_le_lift2 (hL : Lift G G') {k b b' : ℕ} (hk : k ≤ 99) (hb : b ≤ b') :
    G^[k] b ≤ G' b' :=
  (iterate_le_iterate_of_le13 hL.1 hk hb).trans (hL.2 b')

private theorem add_mul_le_iterate_succ (hG : Good G) {x y i b : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b ∧ 6 * x ≤ G^[i + 1] b := by
  have h := sq_add_two_le_apply hG (G^[i] b)
  have hxy := Nat.mul_le_mul hx hy
  rw [Function.iterate_succ_apply']
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

end Bounds

section SelectionBounds

private theorem bounded_mono63 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded2 g P) : Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem algOfSize_mono20 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, bounded_mono63 h hb, he⟩

private theorem boundedFieldSetup_mono2 {g g' : ℕ} {X : DerivationFrame} {τ γ ι : Type} [Fintype τ] [Fintype γ]
    [Fintype ι] {y : τ → X.K} {c : γ → X.K} {w : ι → X.K} (h : g ≤ g') (hS : Sized2 g X y c w) :
    Sized2 g' X y c w :=
  ⟨hS.indep, hS.base, hS.top, hS.card_le.trans h, fun j => algOfSize_mono20 h (hS.size.1 j),
    fun l => algOfSize_mono20 h (hS.size.2.1 l), fun i => algOfSize_mono20 h (hS.size.2.2 i)⟩

private theorem fewOptimal_subset {g : ℕ} {τ K : Type} [Field K] {y : τ → K} {S S' : Finset K}
    (h : IsAdmissible8 g y S) (hS : S' ⊆ S) : IsAdmissible8 g y S' :=
  ⟨(Finset.card_le_card hS).trans h.1, fun x hx => h.2 x (hS hx)⟩

private abbrev toIndependentParameterField2 (X : DerivationFrame) {τ : Type} [Fintype τ] (y : τ → X.K)
    (h : AlgebraicIndependent ℚ y) : IndependentParameterField where
  K := X.K
  τ := τ
  y := y
  indep := h

end SelectionBounds

private theorem ne_zero_of_logDerivDet {K ι : Type} [Field K] [CharZero K] [Fintype ι]
    [DecidableEq ι] {d : ι → Derivation ℚ K K} {u : ι → K} (h : logJacobianDet d u ≠ 0) (i : ι) :
    u i ≠ 0 := by
  intro hi
  apply h
  unfold logJacobianDet
  exact Matrix.det_eq_zero_of_column_eq_zero i fun a => by simp [hi]

private theorem hasSmallAuxPolynomial_mono2 {σ F : Type} [Field F] [NumberField F] {e e' : ℕ} {r : ℝ}
    {t : σ → F} (h : e ≤ e') (hr : HasBoundedRelation e r t) : HasBoundedRelation e' r t := by
  obtain ⟨H, h0, hd, hc, he⟩ := hr
  exact ⟨H, h0, hd.trans h, hc, he⟩

private theorem log_abs_discr_nonneg25 (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero (K := F)))

private theorem ht_nonneg {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x := by
  unfold ht; positivity

private abbrev nonvanishingMinorIndex (X : DerivationFrame) {K₀ B : Type} [Field K₀] (ι : K₀ →+* X.K) {n : ℕ}
    (u : B → Fin n → K₀) : Type :=
  {p : B × (Fin X.s → Fin n) // logJacobianDet X.D (ι ∘ u p.1 ∘ p.2) ≠ 0}

section Arithmetic

private theorem scaled_height_le {Λ J K t s n g : ℝ} (hLambdaBound8 : Λ ≤ J) (hΛ : 0 ≤ Λ) (hK : 0 ≤ K) (hn : n ≤ g)
    (hIndexJ : 0 ≤ J) (ht : t ≤ K * (1 + s)) (hs : Λ * s ≤ n * J) : Λ * t ≤ K * (1 + g) * J := by
  have h1 := mul_le_mul_of_nonneg_left ht hΛ
  have h2 := mul_le_mul_of_nonneg_left
    (add_le_add hLambdaBound8 (hs.trans (mul_le_mul_of_nonneg_right hn hIndexJ))) hK
  linarith

private theorem add_scaled_le {Λ J N K s m : ℝ} (hLambdaBound8 : Λ ≤ J) (hN : 0 ≤ N) (hIdealLe : 0 ≤ K * J)
    (hm : m ≤ N) (hs : Λ * s ≤ m * (K * J)) : Λ * (N + s) ≤ (N + N * K) * J := by
  have h1 := mul_le_mul_of_nonneg_right hm hIdealLe
  have h2 := mul_le_mul_of_nonneg_right hLambdaBound8 hN
  linarith

private theorem mul_le_of_ratio {Λ J M A k : ℝ} (hΛ : 0 < Λ) (hk : 0 ≤ k) (hIndexJ : 0 ≤ J)
    (hM : k * M ≤ Λ) (hA : Λ * A ≤ M * J) : k * A ≤ J := by
  refine le_of_mul_le_mul_left ?_ hΛ
  have h1 := mul_le_mul_of_nonneg_left hA hk
  have h2 := mul_le_mul_of_nonneg_right hM hIndexJ
  linarith

private theorem half_ratio_le {d J k S S' A : ℝ} (hd : 0 < d) (hk : 0 < k) (h : d * J ≤ k * S)
    (h' : S ≤ S' + d * A) (hA : 2 * k * A ≤ J) : 1 / (2 * k) * d * J ≤ S' := by
  rw [mul_assoc, one_div_mul_eq_div, div_le_iff₀ (by positivity)]
  have h1 := mul_le_mul_of_nonneg_left h' hk.le
  have h2 := mul_le_mul_of_nonneg_left hA hd.le
  linarith

private theorem two_part_bound {t K s₁ s₂ a b g J : ℝ} (hK : 0 ≤ K) (hIndexJ : 1 ≤ J)
    (ht : t ≤ K * (1 + (s₁ + s₂))) (h₁ : s₁ ≤ a * J) (h₂ : s₂ ≤ b * J) (hab : a + b ≤ g) :
    t ≤ K * (g + 1) * J := by
  have h3 := mul_le_mul_of_nonneg_right hab (by linarith : (0 : ℝ) ≤ J)
  have h4 := mul_le_mul_of_nonneg_left (by linarith : 1 + (s₁ + s₂) ≤ (g + 1) * J) hK
  linarith

end Arithmetic

private theorem exists_few_optimal_relation {G : ℕ → ℕ} (hG : Good G) (gate : ChartTransferStatement G) (g : ℕ) (X : DerivationFrame)
    {τ γ ι : Type} [Fintype τ] [Fintype γ] [Fintype ι] (y : τ → X.K) (c : γ → X.K) (w : ι → X.K)
    (hS : Sized2 g X y c w) (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K) (hB : card B ≤ g)
    (hξ : ∀ β i, AlgOfSize2 g y (ξ β i)) (hj : ∀ β, logJacobianDet X.D (ξ β) ≠ 0) :
    ∃ 𝒢 : Finset X.K, IsAdmissible8 (G g) y 𝒢 ∧ ∀ (g₁ : ℕ) (δ C : ℝ), g ≤ g₁ → 1 ≤ g₁ * δ → C ≤ g₁ →
      ∀ (F : Type) [Field F] [NumberField F] (g₂ : ℕ) (r : ℝ), g₁ + finrank ℚ F ≤ g₂ → 1 ≤ g₂ * r →
        ∀ (z : RationalPoint2 X.K F) (J : ℝ), (∀ f ∈ 𝒢, f ∈ z.A) →
          G g₂ * (1 + Real.log |(discr F : ℝ)|) ≤ J → (∀ j, G g₂ * ht (z.val (c j)) ≤ J) →
          (∀ f ∈ 𝒢, ht (z.val f) ≤ C * J) → ∀ a b, δ * finrank ℚ F * J ≤
            placeLogSum (fun β => z.val (logJacobianDet X.D (ξ β))) (fun β i => z.val (ξ β i)) a b →
          HasBoundedRelation (G g₁) (r * J) fun i => z.val (X.T i) := by
  rcases Nat.eq_zero_or_pos X.s with hs | hs
  · refine ⟨∅, ⟨by simp, by simp⟩, ?_⟩
    intro g₁ δ C _ hδ _ F _ _ g₂ r _ _ z J _ hIndexJ _ _ a b hle
    have : IsEmpty (Fin X.s) := by rw [hs]; infer_instance
    have h1 : (fun β => z.val (logJacobianDet X.D (ξ β))) = fun _ => 1 := by
      funext β; rw [logJacobianDet, Matrix.det_isEmpty, val_one2]
    rw [h1] at hle
    have h0 : placeLogSum (fun _ : B => (1 : F)) (fun β i => z.val (ξ β i)) a b = 0 := by
      simp [placeLogSum]
    have hDeltaNonneg : 0 < δ := by
      by_contra h; push Not at h; nlinarith [(Nat.cast_nonneg g₁ : (0 : ℝ) ≤ g₁)]
    have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
    have hGOne : (1 : ℝ) ≤ G g₂ := by exact_mod_cast (by nlinarith [sq_add_two_le_apply hG g₂] : 1 ≤ G g₂)
    have hJ1 : 1 ≤ J := by nlinarith [log_abs_discr_nonneg25 F]
    rw [h0] at hle
    exact absurd hle (not_le.mpr (by positivity))
  · exact gate g X τ γ ι y c w hS hs B ξ hB hξ hj

theorem relation_bound_holds : EmbeddedRelationOfFrameRelation := by
  intro compare G G' hL additionLawsExistIff independence contraction gate g X τ γ μ _ _ _ y c w hS K₀ _ _ hfg ι n shiftDerivation
    T₀ hT B _ u hnB hu hJac
  classical
  have hG := hL.1
  have hcard := hS.card_le
  have hg0 : g ≤ G g := self_le_apply2 hG g
  obtain ⟨ψ, Sc, genSet, contractionN, hContractionData, hContractionAux, hcon⟩ :=
    contraction g X τ γ μ y c w hS K₀ hfg ι n shiftDerivation T₀ hT B u hnB hu hJac
  have hMAux6 : card (nonvanishingMinorIndex X ι u) ≤ G g := by
    calc card (nonvanishingMinorIndex X ι u) ≤ card (B × (Fin X.s → Fin n)) := Fintype.card_subtype_le _
      _ = card B * n ^ X.s := by simp [Fintype.card_prod]
      _ ≤ (g + 2) * (g + 2) ^ (g + 1) :=
          Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left (by omega) _).trans
            (Nat.pow_le_pow_right (by omega) (by omega)))
      _ = (g + 2) ^ (g + 2) := by ring
      _ ≤ G g := hG.2 g
  obtain ⟨heightGens, hGateAux, hgate⟩ := exists_few_optimal_relation hG gate (G g) X y c w
      (boundedFieldSetup_mono2 hg0 hS) (nonvanishingMinorIndex X ι u)
    (fun β => ι ∘ u β.1.1 ∘ β.1.2) hMAux6 (fun β i => algOfSize_mono20 hg0 (hu _ _)) fun β => β.2
  obtain ⟨auxGens, hR1Aux, hR1⟩ := independence (toIndependentParameterField2 X y hS.indep) (G g) γ c Sc
    ⟨show card τ ≤ _ by omega, by omega, fun j => algOfSize_mono20 hg0 (hS.size.1 j)⟩
    (fewOptimal_subset contractionN hContractionAux) fun f hf => by have h := hContractionData f hf; rw [hS.base] at h; exact h
  have hgg : g ≤ G (G g) := hg0.trans (self_le_apply2 hG _)
  obtain ⟨extraGens, hR2Aux, hSqBound⟩ := independence (toIndependentParameterField2 X y hS.indep) (G (G g))
      (γ ⊕ μ) (Sum.elim c w) heightGens
    ⟨show card τ ≤ _ by omega, by simp only [Fintype.card_sum]; omega,
      fun l => algOfSize_mono20 hgg (l.rec (hS.size.1 ·) (hS.size.2.1 ·))⟩
    hGateAux fun f _ => by
      have h : f ∈ (⊤ : IntermediateField ℚ X.K) := IntermediateField.mem_top
      rw [← hS.top] at h; exact h
  obtain ⟨U, hU7, hUNondeg2, hU, hUcard⟩ : ∃ U : Finset X.K, (∀ a i, ι (u a i) ∈ U) ∧
      (∀ a, ι (logJacobianDet shiftDerivation (u a)) ∈ U) ∧ (∀ x ∈ U, x ≠ 0 ∧ AlgOfSize2 g y x) ∧
      U.card ≤ g * g + g := by
    refine ⟨Finset.univ.image (fun q : B × Fin n => ι (u q.1 q.2)) ∪
      Finset.univ.image (fun a => ι (logJacobianDet shiftDerivation (u a))), fun a i => Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ (a, i))), fun a => Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ a)), ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
      rcases hx with ⟨q, rfl⟩ | ⟨a, rfl⟩
      · exact ⟨(map_ne_zero ι).mpr (ne_zero_of_logDerivDet (hJac q.1).1 q.2), hu q.1 q.2⟩
      · exact ⟨(map_ne_zero ι).mpr (hJac a).1, (hJac a).2⟩
    · calc _ ≤ _ + _ := Finset.card_union_le _ _
        _ ≤ (Finset.univ : Finset (B × Fin n)).card + (Finset.univ : Finset B).card :=
            add_le_add Finset.card_image_le Finset.card_image_le
        _ = card B * n + card B := by simp
        _ ≤ g * g + g := by gcongr <;> omega
  have hi : ∀ i, 1 ≤ i → G g ≤ G^[i] g := fun i h1 =>
    iterate_le_iterate_of_le13 (i := 1) hG h1 le_rfl
  have one_le_y_two : G g ≤ G (G g) := hi 2 (by norm_num)
  have combined_index_card_le_y_two : G g ≤ G (G (G g)) := hi 3 (by norm_num)
  have scaled_sigma_two_le_sigma_three_mul : G (G g) ≤ G (G (G g)) := iterate_le_iterate_of_le13 (i := 2) (j := 3) hG (by norm_num) le_rfl
  have hSqAddLe2 : g * g + g ≤ G (G (G g)) := le_trans (by nlinarith [sq_add_two_le_apply hG g]) combined_index_card_le_y_two
  have hg1 : 2 * (g + 1) ≤ G g := by nlinarith [sq_add_two_le_apply hG g]
  refine ⟨genSet ∪ heightGens ∪ auxGens ∪ extraGens ∪ U ∪ U.image (·⁻¹), ⟨?_, ?_⟩, ?_⟩
  · calc _ ≤ genSet.card + heightGens.card + auxGens.card + extraGens.card + U.card + (U.image (·⁻¹)).card := by
          refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
          refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
          refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
          refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
          exact Finset.card_union_le _ _
      _ ≤ 6 * G (G (G g)) := by
          have := Finset.card_image_le (s := U) (f := (·⁻¹))
          have := contractionN.1
          have := hGateAux.1
          have := hR1Aux.1
          have := hR2Aux.1
          omega
      _ ≤ G^[4] g := (add_mul_le_iterate_succ (i := 3) hG le_rfl le_rfl).2.2
      _ ≤ G' g := iterate_le_lift2 hL (by norm_num) le_rfl
  · intro x hx
    obtain hx | hx | hx | hx | hx | hx :
        x ∈ genSet ∨ x ∈ heightGens ∨ x ∈ auxGens ∨ x ∈ extraGens ∨ x ∈ U ∨ x ∈ U.image (·⁻¹) := by
      simpa only [Finset.mem_union, or_assoc] using hx
    · exact algOfSize_mono20 (iterate_le_lift2 (k := 1) hL (by norm_num) le_rfl) (contractionN.2 x hx)
    · exact algOfSize_mono20 (iterate_le_lift2 (k := 2) hL (by norm_num) le_rfl) (hGateAux.2 x hx)
    · exact algOfSize_mono20 (iterate_le_lift2 (k := 2) hL (by norm_num) le_rfl) (hR1Aux.2 x hx)
    · exact algOfSize_mono20 (iterate_le_lift2 (k := 3) hL (by norm_num) le_rfl) (hR2Aux.2 x hx)
    · exact algOfSize_mono20 (iterate_le_lift2 (k := 0) hL (by norm_num) le_rfl) (hU x hx).2
    · obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hx
      exact algOfSize_mono20 (iterate_le_lift2 (k := 1) hL (by norm_num) le_rfl)
        (additionLawsExistIff.1 (toIndependentParameterField2 X y hS.indep) g x' x' (hU x' hx').2 (hU x' hx').2).2.2.2.1
  intro F _ _ g' r hg' hr z J h𝒢 hdisc hCoeffBound3 hWeighted a b hab
  have hInput5 : ∀ f ∈ genSet, f ∈ z.A := fun f hf => h𝒢 f <| Finset.mem_union_left _ <|
    Finset.mem_union_left _ <| Finset.mem_union_left _ <| Finset.mem_union_left _ <|
      Finset.mem_union_left _ hf
  have hGoodAll : ∀ f ∈ heightGens, f ∈ z.A := fun f hf => h𝒢 f <| Finset.mem_union_left _ <|
    Finset.mem_union_left _ <| Finset.mem_union_left _ <| Finset.mem_union_left _ <|
      Finset.mem_union_right _ hf
  have hLt : ∀ f ∈ auxGens, f ∈ z.A := fun f hf => h𝒢 f <| Finset.mem_union_left _ <|
    Finset.mem_union_left _ <| Finset.mem_union_left _ <| Finset.mem_union_right _ hf
  have hz2 : ∀ f ∈ extraGens, f ∈ z.A := fun f hf => h𝒢 f <| Finset.mem_union_left _ <|
    Finset.mem_union_left _ <| Finset.mem_union_right _ hf
  have hzMem : ∀ x ∈ U, z.val x ≠ 0 := fun x hx => val_ne_zero3 z (hU x hx).1
    (h𝒢 x (Finset.mem_union_left _ (Finset.mem_union_right _ hx)))
    (h𝒢 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)))
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, (G' g' : ℝ) = Λ := ⟨_, rfl⟩
  rw [hΛ] at hdisc hCoeffBound3
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hLambdaLower : (1 : ℝ) ≤ Λ := by
    rw [← hΛ]
    exact_mod_cast le_trans (by nlinarith [sq_add_two_le_apply hG g'] : 1 ≤ G g')
      (iterate_le_lift2 (k := 1) hL (by norm_num) le_rfl)
  have hLambdaBound8 : Λ ≤ J := by
    have := mul_le_mul_of_nonneg_left (by linarith [log_abs_discr_nonneg25 F] :
      (1 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|) (by linarith : (0 : ℝ) ≤ Λ)
    linarith
  have hJ1 : 1 ≤ J := hLambdaLower.trans hLambdaBound8
  have hcAux11 : ∀ j, ht (z.val (c j)) ≤ J := fun j =>
    le_trans (le_mul_of_one_le_left (ht_nonneg _) hLambdaLower) (hCoeffBound3 j)
  obtain ⟨hψ, hCompatibility⟩ := hcon F z hInput5
  obtain ⟨a', b', hab'⟩ := compare F B (nonvanishingMinorIndex X ι u) (Fin n) (Fin X.s) Sc
    (fun β => z.val (ι (logJacobianDet shiftDerivation (u β)))) (fun β i => z.val (ι (u β i)))
    (fun β => z.val (logJacobianDet X.D (ι ∘ u β.1.1 ∘ β.1.2))) (fun β i => z.val ((ι ∘ u β.1.1 ∘ β.1.2) i))
    (fun k => z.val k) (z.val ψ) (G g) hψ (fun β => hzMem _ (hUNondeg2 β)) (fun β i => hzMem _ (hU7 β i))
    (fun v m hm hk β => by
      obtain ⟨e, hNonzero, h1, h2⟩ := hCompatibility v m hm (fun x hx => hk ⟨x, hx⟩) β
      exact ⟨⟨(β, e), fun h0 => hNonzero ((congrArg z.val h0).trans (val_zero2 z))⟩,
        fun i' => ⟨e i', rfl⟩, h1, h2⟩) a b
  have hγ : (card γ : ℝ) ≤ g := by exact_mod_cast (by omega : card γ ≤ g)
  have hFourK : Λ * ∑ j, ht (z.val (c j)) ≤ card γ * J := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ _j : γ, J := Finset.sum_le_sum fun j _ => hCoeffBound3 j
      _ = card γ * J := by simp
  have hSc : Λ * ∑ k : Sc, ht (z.val k) ≤ Sc.card * (G (G g) * (1 + g) * J) := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ _k : Sc, (G (G g) * (1 + g) * J : ℝ) := Finset.sum_le_sum fun k _ =>
          scaled_height_le hLambdaBound8 (by linarith) (Nat.cast_nonneg _) hγ (by linarith)
            (hR1 F z hLt k k.2) hFourK
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  have hA := add_scaled_le hLambdaBound8 (Nat.cast_nonneg (G g))
    (mul_nonneg (by positivity) (by linarith)) (by exact_mod_cast (fewOptimal_subset contractionN hContractionAux).1) hSc
  have hN1 : 2 * (g + 1) * (G g + G g * (G (G g) * (1 + g))) ≤ G' g' := by
    have hFirstProduct : G (G g) * (1 + g) ≤ G^[3] g :=
      (add_mul_le_iterate_succ (i := 2) hG le_rfl ((by omega : 1 + g ≤ G g).trans one_le_y_two)).2.1
    have hSecondProduct : G g * (G (G g) * (1 + g)) ≤ G^[4] g :=
      (add_mul_le_iterate_succ (i := 3) hG (hi 3 (by norm_num)) hFirstProduct).2.1
    have hDeltaLe4 : G g + G g * (G (G g) * (1 + g)) ≤ G^[5] g :=
      (add_mul_le_iterate_succ (i := 4) hG (hi 4 (by norm_num)) hSecondProduct).1
    have fourCoordinateTensor : 2 * (g + 1) * (G g + G g * (G (G g) * (1 + g))) ≤ G^[6] g :=
      (add_mul_le_iterate_succ (i := 5) hG (hg1.trans (hi 5 (by norm_num))) hDeltaLe4).2.1
    exact fourCoordinateTensor.trans (iterate_le_lift2 hL (by norm_num) (by omega))
  have hOneLeN3 : 2 * ((g : ℝ) + 1) * (G g + G g * (G (G g) * (1 + g))) ≤ Λ := by
    rw [← hΛ]; exact_mod_cast hN1
  have hA2 := mul_le_of_ratio (by linarith) (by positivity) (by linarith) hOneLeN3 hA
  have hEstimate4 := half_ratio_le hd (by positivity) hab hab' hA2
  have hC : ∀ f ∈ heightGens, ht (z.val f) ≤ ((G (G (G g)) * (g + 1) : ℕ) : ℝ) * J := by
    intro f hf
    have h1 := hSqBound F z hz2 f hf
    rw [Fintype.sum_sum_type] at h1
    have h2 : ∑ j, ht (z.val (c j)) ≤ card γ * J := by
      calc _ ≤ ∑ _j : γ, J := Finset.sum_le_sum fun j _ => hcAux11 j
        _ = card γ * J := by simp
    have h3 : ∑ l, ht (z.val (w l)) ≤ card μ * J := by
      calc _ ≤ ∑ _l : μ, J := Finset.sum_le_sum fun l _ => hWeighted l
        _ = card μ * J := by simp
    have hGammaCast : (card γ : ℝ) + card μ ≤ g := by exact_mod_cast (by omega : card γ + card μ ≤ g)
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    exact two_part_bound (Nat.cast_nonneg _) hJ1 h1 h2 h3 hGammaCast
  have hNCubeLe : G (G^[4] g + g') ≤ G' g' := by
    have h5 : G^[4] g + g' ≤ G^[5] g' := (add_mul_le_iterate_succ (i := 4) hG
      (iterate_le_iterate_of_le13 hG le_rfl (by omega))
      (iterate_le_iterate_of_le13 (i := 0) hG (by norm_num) le_rfl)).1
    calc G (G^[4] g + g') ≤ G (G^[5] g') := hG.1 h5
      _ = G^[6] g' := (Function.iterate_succ_apply' G 5 g').symm
      _ ≤ G' g' := iterate_le_lift2 hL (by norm_num) le_rfl
  have hGrowthLeLambda : (G (G^[4] g + g') : ℝ) ≤ Λ := by rw [← hΛ]; exact_mod_cast hNCubeLe
  have hr0 : 0 ≤ r := by
    by_contra h
    push Not at h
    linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg g' : (0 : ℝ) ≤ g') h.le]
  have hδ1 : (1 : ℝ) ≤ (G^[4] g : ℕ) * (1 / (2 * (g + 1 : ℝ))) := by
    rw [mul_one_div, le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast hg1.trans (hi 4 (by norm_num))
  have hOneLe2 : ((G (G (G g)) * (g + 1) : ℕ) : ℝ) ≤ (G^[4] g : ℕ) := by
    have h : G (G (G g)) * (g + 1) ≤ G^[4] g := (add_mul_le_iterate_succ (i := 3) hG le_rfl
      ((by omega : g + 1 ≤ G g).trans (hi 3 (by norm_num)))).2.1
    exact_mod_cast h
  have hr1 : (1 : ℝ) ≤ ((G^[4] g + g' : ℕ) : ℝ) * r := by
    rw [Nat.cast_add, add_mul]
    linarith [mul_nonneg (Nat.cast_nonneg (G^[4] g) : (0 : ℝ) ≤ _) hr0]
  have hBoundJ : (G (G^[4] g + g') : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤ J :=
    (mul_le_mul_of_nonneg_right hGrowthLeLambda (by linarith [log_abs_discr_nonneg25 F])).trans hdisc
  have hc1 : ∀ j, (G (G^[4] g + g') : ℝ) * ht (z.val (c j)) ≤ J := fun j =>
    (mul_le_mul_of_nonneg_right hGrowthLeLambda (ht_nonneg _)).trans (hCoeffBound3 j)
  have hd' : G^[4] g + finrank ℚ F ≤ G^[4] g + g' := by omega
  have hrel := hgate (G^[4] g) (1 / (2 * (g + 1 : ℝ))) ((G (G (G g)) * (g + 1) : ℕ) : ℝ)
    (hi 4 (by norm_num)) hδ1 hOneLe2 F (G^[4] g + g') r hd' hr1 z J hGoodAll hBoundJ hc1 hC
    a' b' hEstimate4
  rw [← Function.iterate_succ_apply' G 4 g] at hrel
  exact hasSmallAuxPolynomial_mono2 (iterate_le_lift2 hL (by norm_num) le_rfl) hrel

end ArithmeticCore.V.Vojta.Field
