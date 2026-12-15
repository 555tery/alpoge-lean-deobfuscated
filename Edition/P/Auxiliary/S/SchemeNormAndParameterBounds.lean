/- Reading edition
Bounds the norm of a combined gadget, builds a box representation from a scheme, and
collects arithmetic parameter inequalities used to assemble the main width and budget
estimate.
-/

module

public import P.Auxiliary.S.SideCoreEncodingAndFlagCounts

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow
    binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace FourVertex

@[reducible] def one2 {a : ℕ} (i : ℕ) (φ : (Fin a → F) → SignType × ℤ) : Val :=
  { a := a, Index7 := Unit, var := fun _ => i, φ := fun _ => φ }

lemma norm_combine_le {x w D s : ℕ} {A : Fin (x + 1) → Fin 4 → (Fin w ⊕ BlockCoordinate x w ⊕ Bool × BlockCoordinate (x +
    1) w → F) → LaurentPoly}
    (G : Bool → (Fin 4 × BlockCoordinate x w → F) → LaurentPoly) (h : ∀ c v y, norm2 D (A c v y) ≤ 2 ^ (2 * s)) (X) :
    norm2 D (fourVertexEvaluation A G X none) ≤ 2 ^ (x + w + 4 * ((x + 1) * w) + 8 * s) := by
  have k : ∀ {ι : Type} [Fintype ι] (f : ι → LaurentPoly) (a b : ℕ), card ι ≤ 2 ^ a → (∀ j, norm2 D (f j) ≤ 2 ^ b) →
      norm2 D (∑ j, f j) ≤ 2 ^ (a + b) := fun f a b h1 h2 => by
    refine (norm_sum_le2 _ _).trans ((sum_le_card_nsmul _ _ _ fun j _ => h2 j).trans ?_)
    rw [nsmul_eq_mul, pow_add, card_univ]
    gcongr
    exact_mod_cast h1
  rw [add_assoc, add_assoc, fourVertexEvaluation, Option.elim]
  refine k _ x _ (by simpa using Nat.succ_le_of_lt x.lt_two_pow_self) fun c => ?_
  refine k _ w _ (by simp) fun θ => ?_
  refine k _ _ _ (by simp [← pow_mul, mul_comm]) fun u => (norm_prod_le _ _).trans ?_
  refine (prod_le_prod₀ (fun v _ => normOf_nonneg _ _) fun v _ => h c v _).trans_eq ?_
  simp only [prod_const, card_univ, Fintype.card_fin, ← pow_mul]
  congr 1; ring

theorem box_of_scheme [V : Val] {E squareCoords Y StepIndex InputVar : Type} [Fintype E] [Fintype StepIndex]
    [Fintype squareCoords] [Fintype InputVar]
    {S : Scheme2 (InputVar → F) E squareCoords Y} {x w N i D a σ Z s s' : ℕ} {p : GadgetParams} {φ : (Fin a → F) → SignType × ℤ}
    (hφ : V.Has2 i φ) (hD : ∀ y, |(φ y).2| ≤ D) (hS : ∀ V i, V.Has2 i φ → S.LocallyRealizable V i)
    (Q : TriState → squareCoords → ℕ → Prop) (e : StepIndex × Y → BlockCoordinate x w) (hw : 0 < w) (hq :
        card StepIndex * card InputVar + N ≤ w)
    (hm : ∀ cd : StepIndex → InputVar → F, wt (S.combinedMask cd (some false)) + wt (S.combinedMask cd (some true)) ≤ x * w)
    (hN : ∀ cd : StepIndex → InputVar → F, S.flagWeightsSatisfy (Q none) cd → wt (S.combinedMask cd none) ≤ N)
    (h1 : card StepIndex + 1 ≤ Z) (h2 : w ≤ Z) (h3 : card (StepIndex × E) + (x + 1) * w ≤ Z) (h4 : card (StepIndex × E) + N ≤ Z)
    (hσ : Z ≤ 2 ^ σ) (hs : 10 ^ 6 * (card squareCoords + 1) * Z * (σ + 2) ^ 3 ≤ s) (hs' : s ≤ s')
    (hp : x + w + 4 * ((x + 1) * w) + 8 * s ≤ p.m)
    (degree_blockSum_ge : ∀ X : Fin 4 × BlockCoordinate x w → F, (∀ t, norm2 D (S.evaluate i (Q t) fun b v r =>
        X (v, e (b, r))) ≤ 2 ^ p.m) →
      IsSplitGadget D i p ((∀ j, X (0, j) = X (2, j)) ∧ ∀ j, X (1, j) = X (3, j))
        fun t => S.evaluate i (Q t) fun b v r => X (v, e (b, r))) : HasFourVertexRepresentation D i p x w s' := by
  obtain ⟨q⟩ : Nonempty (StepIndex × InputVar ⊕ Fin N ↪ Fin w) := Function.Embedding.nonempty_of_card_le (by simpa using hq)
  have ok : (one2 i φ).withinBounds D i (i + 1) := fun _ => ⟨le_rfl, Nat.lt_succ_self _, hD⟩
  have le : (one2 i φ).Le V := fun _ => hφ
  have hOneSpec : S.LocallyRealizable (one2 i φ) i := hS _ _ ⟨(), Function.Embedding.refl _, rfl, fun _ => rfl⟩
  have hRingSize : ∀ c v, @hasSizeBound (one2 i φ) _ s (S.ring i (Q none) q e c v) := fun c v =>
    @of_size_le (one2 i φ) _ _ _ _ (Scheme2.ring_size_bound (V := one2 i φ) hOneSpec hw h1 h2 h3 h4 hσ c v) hs
  have hFamilySize : ∀ b, @hasSizeBound (one2 i φ) _ s fun X : Fin 4 × BlockCoordinate x w → F =>
      S.evaluate i (Q (some b)) fun b v r => X (v, e (b, r)) := fun b => by
    let _ := one2 i φ
    refine of_size_le (circuit_partial_apply (Scheme2.generated_size_bound (ι := Unit ⊕ Fin 4 × BlockCoordinate x w) hOneSpec (Q (some b))
      (y := fun X b v r => X (.inr (v, e (b, r)))) fun _ _ _ => DependsOnOneCoord.coord3 _) 0) (le_trans ?_ hs)
    have a1 : (card squareCoords + 1) * Z * 1 ≤ (card squareCoords + 1) * Z * (σ + 2) ^ 3 :=
      Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
    have a2 := Nat.mul_le_mul_left (card squareCoords + 2) h1
    rw [Fintype.card_prod StepIndex InputVar]
    nlinarith [Nat.zero_le (card squareCoords * Z)]
  have up : (2 : ℝ) ^ (2 * s) ≤ 2 ^ (2 * s') := pow_le_pow_right₀ one_le_two (by omega)
  have n746359 := fun c v y => @hasSizeBound.norm_from_zero_le (one2 i φ) _ _ _ _ _ _ (hRingSize c v) ok y
  have hSizeAt := fun b y => @hasSizeBound.norm_from_zero_le (one2 i φ) _ _ _ _ _ _ (hFamilySize b) ok y
  refine ⟨S.ring i (Q none) q e, fun b X => S.evaluate i (Q (some b)) fun b v r => X (v, e (b, r)),
    fun c v => of_size_le ((hRingSize c v).lift' le) hs', fun b => of_size_le ((hFamilySize b).lift' le) hs',
    fun c v y => ⟨@hasSizeBound.f670928 (one2 i φ) _ _ _ _ _ _ (hRingSize c v) ok y, (n746359 c v y).trans up⟩,
        fun b y => (hSizeAt b y).trans up,
    fun _ _ _ _ _ _ => Scheme2.ring_cutoff_unique, fun _ _ _ => Scheme2.ring_unused_coordinate_zero hm, fun X => ?_⟩
  have key : fourVertexEvaluation (S.ring i (Q none) q e) (fun b X => S.evaluate i (Q (some b)) fun b v r => X (v, e (b, r))) X =
      fun t => S.evaluate i (Q t) fun b v r => X (v, e (b, r)) := by
    funext t
    rcases t with _ | b
    exacts [Scheme2.sum_ring_products_eq_generated hw hm hN X, rfl]
  rw [key]
  refine degree_blockSum_ge X fun t => ?_
  rcases t with _ | b
  · rw [← congrFun key none]
    exact (norm_combine_le _ n746359 X).trans (pow_le_pow_right₀ one_le_two hp)
  · exact (hSizeAt b X).trans (pow_le_pow_right₀ one_le_two (by omega))

lemma intermediate_bounds_of_final_bound (x w : ℕ) : ∃ σ, 8 * (x + 1) * w ≤ 2 ^ σ ∧ (σ + 2) ^ 3 ≤ (x + 6) ^ 3 * size2 w := by
  refine ⟨3 + x + (Nat.log 2 w + 1), ?_, ?_⟩
  · rw [pow_add, pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 8 x.lt_two_pow_self) (Nat.lt_pow_succ_log_self one_lt_two w).le
  · rw [size2, ← mul_pow]
    exact Nat.pow_le_pow_left (by nlinarith [Nat.zero_le (x * Nat.log 2 w)]) 3

lemma width_params_exist {x x' b n m w : ℕ} (hb : 11 ≤ b) (hn : 6 * (x + 1) * b ≤ n) (hm : w = n * m) (hw : 48 * n ≤ w)
    (hx : x' ≤ x) : 0 < w ∧ 64 * (x' * m) ≤ w ∧ ∃ κ, x' * m * (b + 2) + 8 * (n * κ) ≤ w ∧ w ≤ 16 * (n * κ) := by
  have hScaledSuccLeN : 66 * (x + 1) ≤ n := le_trans (by nlinarith) hn
  have hTripleProdLeN : 3 * x' * (b + 2) ≤ n := (Nat.mul_le_mul (show _ ≤ 3 * (x + 1) by omega) (show _ ≤ 2 * b by omega)).trans
    (by linarith)
  have hMulBound20 := Nat.mul_le_mul_right m (show 64 * x' ≤ n by omega)
  have hMulRightM := Nat.mul_le_mul_right m hTripleProdLeN
  have k1_2 := Nat.div_mul_le_self w (12 * n)
  have k2 := Nat.lt_div_mul_add (a := w) (show 0 < 12 * n by omega)
  exact ⟨by omega, by linarith, w / (12 * n), by linarith, by linarith⟩

lemma budget_bounds {x C C' β N L V w : ℕ} (hC : 1 ≤ C) (hC' : 32 * (x + 1) * (C + β) ≤ C') (h1 : 64 * N ≤ w)
    (h2 : w ≤ 16 * L) (h3 : V ≤ (C + β) * x * w) : C * w / 32 + 2 * N ≤ C * L ∧ C' * w / 32 + V ≤ C' * L := by
  have c1 := Nat.div_mul_le_self (C * w) 32
  have c2 := Nat.div_mul_le_self (C' * w) 32
  have hMulLeftC := Nat.mul_le_mul_left C h2
  have hMulLeftCPrime := Nat.mul_le_mul_left C' h2
  have hCMulW := Nat.mul_le_mul_right w hC
  have hScaledCPrimeMulW := Nat.mul_le_mul_right w ((Nat.mul_le_mul_right _ (show 32 * x ≤ _ by omega)).trans hC')
  exact ⟨by linarith, by linarith⟩

lemma size_le_linear {x x' w l K : ℕ} (hx : x' ≤ x) (hw : 0 < w) (hl : 0 < l) :
    x' + w + 4 * ((x' + 1) * w) + 8 * (K * w * l) ≤ (8 * K + 6 * (x + 1)) * w * l := by
  have a1 := Nat.mul_le_mul_left (6 * (x + 1) * w) hl
  have a2 := Nat.mul_le_mul_right w hx
  have a3 := Nat.mul_le_mul_left x' hw
  nlinarith [Nat.zero_le (x * w)]

theorem main_box_bound {x C C' β n b J K : ℕ} {B : SignedDigitExpansion (Fin 4 → Fin (2 ^ n)) J (β * n)}
    (hG : ∀ j, ∃ p ≤ n, IsSignNetwork (CellSide := fun _ => Fin (2 ^ n)) homogeneous_vanish_of_generic ![p, p, n - p, n - p] (B.t j))
    (hB : B.Spec ((C + β) * n) (C' * n) (C * n) fun y => y 0 = y 2 ∧ y 1 = y 3) (hC : 1 ≤ C)
    (hC' : 32 * (x + 1) * (C + β) ≤ C') (hb : 11 ≤ b) (hn : 6 * (x + 1) * b ≤ n)
    (hIndexJ : card (ExpansionTermIndex J (β * n)) ≤ 2 ^ (b + 2)) (hK : K = 48 * 10 ^ 6 * (x + 1) * (x + 6) ^ 3) :
    ∃ φ, UniformFourVertexRepresentation x (8 * K + 6 * (x + 1)) C C' β n φ := by
  obtain ⟨S, sf, st, hSchemeSpec, hSchemeSize, hSchemeBound⟩ := scheme_bound (R :=
      (C + C' + β) * n) hG hB (Nat.mul_le_mul_right _ (by omega))
    ((add_mul ..).ge.trans (Nat.mul_le_mul_right _ (by omega)))
  obtain ⟨enc⟩ : Nonempty (ExpansionTermIndex J (β * n) ↪ (Fin (b + 2) → F)) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fun, ZMod.card, Fintype.card_fin] using hIndexJ)
  obtain ⟨dec, hd⟩ : ∃ dec : (Fin (b + 2) → F) → ExpansionTermIndex J (β * n), ∀ s, dec (enc s) = s :=
    ⟨_, Function.leftInverse_invFun enc.injective⟩
  have n1 : 6 * b ≤ n := le_trans (Nat.mul_le_mul_right _ (by omega)) hn
  obtain ⟨φ, f1, f2⟩ := (S.centeredMatrixOfCode enc dec).exists_universal_scheme_rule (a := 8 * n) (R :=
      (C + C' + β) * n) (by simp; omega)
    (by simp; omega) fun v c y d => by
      simp only [Scheme2.centeredMatrixOfCode]
      split_ifs
      exacts [hSchemeBound .., Int.natCast_nonneg _]
  refine ⟨φ, f1, fun V D i w x' hφ hD ⟨m, hm⟩ hw hx => ?_⟩
  obtain ⟨σ, s1, s2⟩ := intermediate_bounds_of_final_bound x w
  obtain ⟨e⟩ : Nonempty (Fin (x' * m) × Fin n ≃ BlockCoordinate x' w) := Fintype.card_eq.1 (by simp [hm]; ring)
  obtain ⟨schemeData, hMulBound20, κ, k1_2, k2⟩ := width_params_exist hb hn hm hw hx
  have hProdEqW : x' * m * n = x' * w := by rw [hm]; ring
  have hXPrimeMulWLe : x' * w ≤ x * w := Nat.mul_le_mul_right _ hx
  have hProdCard : card (Fin (x' * m) × ComplexSubfield n) = 6 * (x' * w) := by simp [← hProdEqW]; ring
  have hEightMulExpand : 8 * (x + 1) * w = 8 * (x * w) + 8 * w := by ring
  refine box_of_scheme (N := 8 * (n * κ)) (Z := 8 * (x + 1) * w) (s := K * w * size2 w)
    hφ (fun y => (f1 y).trans (by exact_mod_cast hD)) f2 (flagCondition κ) e schemeData (by simpa using k1_2) (fun cd => ?_)
    (fun cd h => ?_) (by rw [Fintype.card_fin]; omega) (by omega) (by rw [hProdCard, add_mul x']; omega)
    (by rw [hProdCard]; omega) s1 ((Nat.mul_le_mul_left _ s2).trans_eq (by simp [hK]; ring)) (by gcongr; omega)
    (size_le_linear hx schemeData (Nat.pow_pos (by omega))) fun X h => ?_
  · rw [Scheme2.wt_combined_mask, Scheme2.wt_combined_mask, ← sum_add_distrib]
    exact (sum_le_card_nsmul _ _ n fun c _ => hSchemeSpec _).trans_eq (by simp [hProdEqW])
  · have h' : admissibleTermAssignment κ none fun c => dec (cd c) := (flagCondition_iff ..).1 (by simpa only
      [Scheme2.flagWeightsSatisfy, Scheme2.centeredMatrixOfCode, sf] using h)
    rw [Scheme2.wt_combined_mask]
    refine (sum_le_sum fun c _ => hSchemeSize (dec (cd c))).trans ?_
    rw [← sum_filter, sum_const, smul_eq_mul]
    exact (Nat.mul_le_mul_right _ (card_right_le h')).trans_eq (by ring)
  have key : ∀ t, (S.centeredMatrixOfCode enc dec).evaluate i (flagCondition κ t) (fun c v r => X (v, e (c,
      r))) = B.evaluate ((C + β) * n) (C' * n)
      i κ (fun y => y 0 = y 2 ∧ y 1 = y 3) (fun c v => binaryEquiv n fun r => X (v, e (c, r))) t := fun t => by
    rw [Scheme2.generated_eq_of_state_encoding _ hd]
    simp only [Scheme2.evaluate, SignedDigitExpansion.evaluate, st, Scheme2.flagWeightsSatisfy, sf, flagCondition_iff]
  simp only [key] at h ⊢
  have hScaledProdLe : (C + β) * n * (x' * m) ≤ (C + β) * x * w := by
    rw [mul_assoc, mul_assoc, mul_comm n, hProdEqW]
    exact Nat.mul_le_mul_left _ hXPrimeMulWLe
  obtain ⟨c1, c2⟩ := budget_bounds hC hC' hMulBound20 k2 hScaledProdLe
  convert conjunction_expansion_of_spec hB (by rwa [Fintype.card_fin, mul_assoc C]) (by rwa [Fintype.card_fin])
    (by rwa [Fintype.card_fin, mul_assoc C']) _ h using 1
  simp only [(binaryEquiv n).injective.eq_iff, funext_iff, e.surjective.forall, Prod.forall, forall_and]

end FourVertex
end
end AuxiliaryTheory.SignedSumProduct
