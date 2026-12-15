/- Reading edition
Constructs translation invariant representations of loss weights and signed products, then
converts families of local monomials into integer families with explicit size and advice
bounds.
-/

module

public import P.Auxiliary.T.TranslationInvariantBinaryPrefixSums
public import P.Auxiliary.B.BinaryComparisonsAndDistributedPowers
public import P.Auxiliary.P.PrefixSumsAndMonomialLossWeights

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.AdjointCharts2
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow
    binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
noncomputable section
variable [Val]
variable {ι C R : Type} [Fintype C] {T r v w m D h₀ : ℕ} {H : ℕ → ℕ}

lemma exists_loss_weight_rep (hH : H r = H 0) (h0 : H 0 = h₀ * 2 ^ T + 1) (hw : 0 < w) (hm : 2 ^ T * (card C * m) < 2 ^ w)
    (hD : D ≤ m) (vr : C → Fin (r + 1)) {y : (ι → F) → C → Fin v → F} {ad : (ι → F) → Fin T → F}
    (hy : ∀ c i, DependsOnOneCoord (y · c i)) (hd : ∀ i, DependsOnOneCoord (ad · i)) :
    ∃ Θ : (BinaryVector T → ι → F) → LaurentPoly, hasTranslationInvariantSize (3000 * (card C * (v + 1) + (r +
        1) * (T + r + 5) * (w + 1) + h₀)) Θ ∧
      ∀ x, (∀ g, ad (x g) = g) → (∀ g c, binaryEncode (y (x g) c) ≤ m) →
        Θ x = prefixWeight2 H D vr fun g c => binaryEncode (y (x g) c) := by
  let B := Fin (r + 1) × Fin w
  have : Nonempty B := ⟨(0, ⟨0, hw⟩)⟩
  have small : ∀ n : BinaryVector T → C → ℕ, (∀ g c, n g c ≤ m) → ∀ j, prefixTotal vr n j < 2 ^ w := fun n hn j =>
    (prefix_total_le vr hn j).trans_lt (by simpa using hm)
  let off := prefixTotal vr fun (_ : BinaryVector T) _ => D
  have hRightProjection := invariant_size_binary_prefix_totals (T := T) (ι := ι ⊕ B) vr (o := fun x j i => x (.inr (j, i)))
    (fun c i => (hy c i).reindex2 Sum.inl) fun _ _ => DependsOnOneCoord.coord3 _
  have hFinFamily := invariant_size_forall_rows (T := T) (indicator_forall fun j : Fin (r + 1) =>
    auxiliary_space_binary_interval (ι := ι ⊕ B) (a := fun x i => x (.inr (j, i))) (fun _ =>
        DependsOnOneCoord.coord3 _) (H 0) (off j) (H j))
  obtain ⟨Θ, hΘ, e⟩ := exists_invariant_difference_power (ι := ι ⊕ B) (a := fun x i => x (.inr (.last r,
      i))) (fun _ => DependsOnOneCoord.coord3 _)
    (fun i => (hd i).reindex2 Sum.inl) h₀ (small _ (fun _ _ => hD) (.last r))
  refine ⟨_, local_rules.mono (translated_sum_aux (translated_mul hRightProjection (translated_mul hFinFamily hΘ))) ?_, fun x hx hy => ?_⟩
  · simp only [B, Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.zero_le (r * w), Nat.zero_le (r * T), Nat.zero_le (r * T * w), Nat.zero_le (T * w),
      Nat.zero_le (r * r), Nat.zero_le (r * r * w), Nat.zero_le (card C * (v + 1))]
  let n := fun g c => binaryEncode (y (x g) c)
  let b₀ : BinaryVector T → B → F := fun _ p => binaryDecode w (prefixTotal vr n p.1) p.2
  have hb : ∀ g j, binaryEncode (fun i => b₀ g (j, i)) = prefixTotal vr n j := fun g j => binaryEncode_binaryDecode (small n hy j)
  have hExtIff : ∀ b : BinaryVector T → B → F, (∀ j g, binaryEncode (fun i => b g (j, i)) = prefixTotal vr n j) ↔ b = b₀ := fun b =>
    ⟨fun h => funext₂ fun g p => congrFun (eq_binaryDecode_of_encode_eq (h p.1 g)) p.2, fun h j g => h ▸ hb g j⟩
  simp only [Sum.elim_inl, Sum.elim_inr]
  refine (sum_congr rfl fun b _ => congrArg (· * _) (bool_indicator_congr (hExtIff b))).trans ((sum_indicator_eq_mul_right _ _).trans ?_)
  simp only [hb, forall_const]
  change indicator2 (WithinPrefixBounds H D vr n) * _ = ((prefixWeight2 H D vr n : ℤ) : LaurentPoly)
  rw [prefixWeight2]
  split_ifs with hw
  · have := hw (.last r)
    rw [Fin.val_last, hH, h0] at this
    rw [bool_indicator_of_true hw, one_mul, e _ (prefixTotal vr n (.last r)) hx (hb · _) (by omega) (by omega)]
    simp
  · simp [bool_indicator_of_false hw]

structure SignedClauseFamily (C R : Type) (r v m : ℕ) where
  var : C → Fin r
  sg : C → (R → F) → SignType
  nb : C → (R → F) → Fin v → F
  signSize : ∀ c, hasPlainSizeBound 1 fun x => (sg c x : LaurentPoly)
  neighborIndicatorSize : ∀ c k, hasPlainSizeBound 1 fun x : R ⊕ Unit → F => indicator2 (x (.inr ()) = nb c (fun t => x (.inl t)) k)
  neighborBound : ∀ c x, binaryEncode (nb c x) ≤ m

lemma exists_signed_loss_weight_rep (hH : H r = H 0) (h0 : H 0 = h₀ * 2 ^ T + 1) (hw : 0 < w) (hm : 2 ^ T * (card C * m) < 2 ^ w)
    (hD : D ≤ m) (K : SignedClauseFamily C R (r + 1) v m) (arg : C → R → BinaryVector T × ι) (ad : Fin T → ι) :
    ∃ Θ : (BinaryVector T → ι → F) → LaurentPoly, hasTranslationInvariantSize (3002 * (card C * (v + 1) + (r +
        1) * (T + r + 5) * (w + 1) + h₀)) Θ ∧
      ∀ x, (∀ g i, x g (ad i) = g i) →
        Θ x = (((∏ g, ∏ c, (K.sg c fun t => x (g + (arg c t).1) (arg c t).2 : ℤ)) *
          prefixWeight2 H D K.var fun g c => binaryEncode (K.nb c fun t => x (g + (arg c t).1) (arg c t).2) : ℤ) : LaurentPoly) := by
  have hLiftArgs := translated_product_of_local (prod_uniform fun c => reindex_vars (K.signSize c).lift (arg c))
  have hPairFamily := invariant_size_forall_translates (indicator_forall fun p : C × Fin v => reindex_vars (κ :=
      BinaryVector T × (ι ⊕ C × Fin v))
    (K.neighborIndicatorSize p.1 p.2).lift (Sum.elim (fun t => ((arg p.1 t).1, .inl (arg p.1 t).2)) fun _ => (0, .inr p)))
  obtain ⟨Θ, hΘ, e⟩ := exists_loss_weight_rep (ι := ι ⊕ C × Fin v) hH h0 hw hm hD K.var (y := fun x c i => x (.inr (c, i)))
    (ad := fun x i => x (.inl (ad i))) (fun _ _ => DependsOnOneCoord.coord3 _) fun _ => DependsOnOneCoord.coord3 _
  refine ⟨_, local_rules.mono (translated_mul hLiftArgs (translated_sum_aux (translated_mul hPairFamily hΘ))) ?_, fun x hx => ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.zero_le ((r + 1) * (T + r + 5) * (w + 1))]
  let b₀ : BinaryVector T → C × Fin v → F := fun g p => K.nb p.1 (fun t => x (g + (arg p.1 t).1) (arg p.1 t).2) p.2
  have hExtIff : ∀ b : BinaryVector T → C × Fin v → F, (∀ g p, b g p = b₀ g p) ↔ b = b₀ := fun b => by
    simp only [funext_iff]
  simp only [Sum.elim_inl, Sum.elim_inr, add_zero]
  push_cast
  refine congrArg₂ (· * ·) (by simp) ?_
  refine (sum_congr rfl fun b _ => congrArg (· * _) (bool_indicator_congr (hExtIff b))).trans ((sum_indicator_eq_mul_right _ _).trans ?_)
  exact e _ (fun g => funext (hx g)) fun g c => K.neighborBound c fun t => x (g + (arg c t).1) (arg c t).2

omit [Val] [Fintype C] in
def SignedClauseFamily.comap2 {C' : Type} (K : SignedClauseFamily C R r v m) (f : C' → C) : SignedClauseFamily C' R r v m :=
  ⟨fun c => K.var (f c), fun c => K.sg (f c), fun c => K.nb (f c), fun _ => K.signSize _, fun _ => K.neighborIndicatorSize _,
    fun _ => K.neighborBound _⟩

omit [Val] in
theorem exists_integer_family_with_advice {V : Val} {s α : ℕ} {I : Type} {Φ : I → (BinaryVector T → ι → F) → LaurentPoly} (hH : H r = H 0)
    (h0 : H 0 = h₀ * 2 ^ T + 1) (hw : 0 < w) (hm : 2 ^ T * (s * m) < 2 ^ w) (hD : D ≤ m)
    (K : SignedClauseFamily (@LocalRelation V) (@RelationInput V) (r + 1) v m) (hK : ∀ f x, @LocalRelation.ev V f x =
      AddMonoidAlgebra.single (Finsupp.single (K.var f : ℕ) ((binaryEncode (K.nb f x) : ℤ) - D)) (K.sg f x : ℤ))
    (h : @hasFamilySizeWithAdvice V _ _ _ s α Φ) : ∃ Ψ : I → (BinaryVector T → ι → F) → ℤ,
      @hasFamilySizeWithAdvice Val.empty2 _ _ _ (3003 * (s * (v + 1) + (r + 1) * (T + r + 5) * (w + 1) + h₀)) (α + T)
        (fun i x => (Ψ i x : LaurentPoly)) ∧
      ∀ i x, (Ψ i x : ℚ) = 2 ^ H 0 * frameEval H (r + 1) (monomialOf (Finsupp.single 0 (H 0)) * Φ i x) := by
  let _ := Val.empty2
  obtain ⟨E, _, Θ, d, hE, ⟨A, C, _, _, arg, rel, hA, hC, hΘ⟩, hΦ⟩ := h
  let em : (E ⊕ ι) ⊕ A → ((E ⊕ Fin T) ⊕ ι) ⊕ A := Sum.map (Sum.map .inl id) id
  obtain ⟨relationWitness, hRelationWitness, e⟩ := exists_signed_loss_weight_rep hH h0 hw (lt_of_le_of_lt
      (by gcongr) hm) hD (K.comap2 rel)
    (fun c t => ((arg c t).1, em (arg c t).2)) fun i => .inl (.inl (.inr i))
  let z : I → (BinaryVector T → ι → F) → (BinaryVector T → A → F) → BinaryVector T → C → @RelationInput V → F := fun i x u g c t =>
    Sum.elim (Sum.elim (d i (g + (arg c t).1)) (x (g + (arg c t).1))) (u (g + (arg c t).1)) (arg c t).2
  refine ⟨fun i x => ∑ u, (∏ g, ∏ c, (K.sg (rel c) (z i x u g c) : ℤ)) *
    prefixWeight2 H D (fun c => K.var (rel c)) fun g c => binaryEncode (K.nb (rel c) (z i x u g c)),
    ⟨E ⊕ Fin T, inferInstance, _, fun i g => Sum.elim (d i g) g, by simpa using hE,
      local_rules.mono (translated_sum_aux hRelationWitness) ?_, fun i x => ?_⟩, fun i x => ?_⟩
  · have := Nat.mul_le_mul_right (v + 1) hC
    have : s ≤ s * (v + 1) := Nat.le_mul_of_pos_right s v.succ_pos
    omega
  · simp only [Int.cast_sum]
    refine sum_congr rfl fun u _ => (e _ fun _ _ => rfl).trans ?_
    have hSumElimEq : ∀ g c, (fun t => Sum.elim (Sum.elim (Sum.elim (d i (g + (arg c t).1)) (g + (arg c t).1))
        (x (g + (arg c t).1))) (u (g + (arg c t).1)) (em (arg c t).2)) = z i x u g c := fun g c => funext fun t => by
      simp only [z]
      rcases (arg c t).2 with (_ | _) | _ <;> rfl
    simp only [hSumElimEq, SignedClauseFamily.comap2]
  · rw [← hΦ, hΘ, mul_sum, frameEval, weightedEval_sum, mul_sum, Int.cast_sum]
    refine sum_congr rfl fun u _ => ?_
    simp only [hK]
    exact (scaled_monomial_count_eq_loss_weight hH _ _ _).symm

end
end AuxiliaryTheory.SignedSumProduct.AdjointCharts2
