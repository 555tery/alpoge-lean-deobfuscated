/- Reading edition
Defines cube functions with input size and value bounds, then proves closure under
coordinate substitution, finite products, finite sums, and summation over auxiliary
inputs.
-/

module

public import P.Auxiliary.L.LocalCircuitsWithAdvice

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.DecodeBudget
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow
    binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable [Val] {ι κ : Type} {D j l s s' : ℕ}

def IsBoundedCubeFunction (D j s : ℕ) (f : (ι → LatticeExpression l) → LaurentPoly) : Prop :=
  hasCubeInputSize s f ∧ ∀ a, VarsInRange j (j + 1) (f a) ∧ norm2 D (f a) ≤ 2 ^ (2 * s)

def IsCoordinateOrZero (g : (ι → LatticeExpression l) → LatticeExpression l) : Prop := ∃ r : Option ι, ∀ x, g x = r.elim 0 x

omit [Val] in
lemma IsCoordinateOrZero.coord3 (i : ι) : IsCoordinateOrZero fun x : ι → LatticeExpression l => x i := ⟨some i, fun _ => rfl⟩
omit [Val] in
lemma IsCoordinateOrZero.opt (o : Option κ) (r : κ → ι) : IsCoordinateOrZero fun x : ι → LatticeExpression l =>
    o.elim 0 fun k => x (r k) :=
  ⟨o.map r, fun _ => by cases o <;> rfl⟩

lemma auxiliary_space_finset_sum2 {J : Type} [Fintype J] {Φ : J → (ι → F) → LaurentPoly} (h : ∀ c, hasSizeBound s (Φ c)) :
    hasSizeBound (card J + (8 * 2 ^ card J + card J * (10 * s))) fun x => ∑ c, Φ c x := by
  have hInrIndicator := reindex_vars (representable_sign_table J fun b => indicator2 (∃ c, b = Pi.single c 1)) (Sum.inr : J → ι ⊕ J)
  have gate := prod_uniform fun c => conditional_rule _ _ _ _ (DependsOnOneCoord.coord3 (Sum.inr c : ι ⊕ J)) (reindex_vars (h c) Sum.inl)
  refine congr_fun2 (sum_aux_vars (hInrIndicator.mul gate)) fun x => ?_
  refine Fintype.sum_of_injective (fun c => Pi.single c (1 : F)) (fun c c' e => ?_) _ _ (fun b hb => ?_) fun c => ?_
  · by_contra hNonzero
    simpa [hNonzero] using congrFun e c
  · exact mul_eq_zero_of_left (bool_indicator_of_false fun ⟨c, e⟩ => hb ⟨c, e.symm⟩) _
  · rw [bool_indicator_of_true ⟨c, rfl⟩, one_mul, Fintype.prod_eq_single c fun c' hc => by simp [hc]]
    simp

namespace IsBoundedCubeFunction
variable {f g : (ι → LatticeExpression l) → LaurentPoly}

lemma mono (h : IsBoundedCubeFunction D j s f) (hs : s ≤ s') : IsBoundedCubeFunction D j s' f :=
  ⟨of_size_le h.1 hs, fun a => ⟨(h.2 a).1, (h.2 a).2.trans (pow_le_pow_right₀ one_le_two (by omega))⟩⟩

lemma congr (h : IsBoundedCubeFunction D j s f) (e : ∀ a, g a = f a) : IsBoundedCubeFunction D j s g := by rwa [funext e]

lemma comp [Nonempty κ] (h : IsBoundedCubeFunction D j s f) {t : (κ → LatticeExpression l) → ι →
    LatticeExpression l} (ht : ∀ i, IsCoordinateOrZero (t · i)) :
    IsBoundedCubeFunction D j s fun x => f (t x) := by
  refine ⟨hasSizeBound.comp h.1 (g := fun x q => t (fun k p => x (k, p)) q.1 q.2) fun q => ?_, fun a => h.2 _⟩
  obtain ⟨r, hr⟩ := ht q.1
  simp only [hr]
  cases r with
  | none => exact DependsOnOneCoord.const 0
  | some k => exact DependsOnOneCoord.coord3 (k, q.2)

lemma abelianProd {J : Type} [Fintype J] {f : J → (ι → LatticeExpression l) → LaurentPoly} (h : ∀ c, IsBoundedCubeFunction D j s (f c)) :
    IsBoundedCubeFunction D j (card J * s) fun x => ∏ c, f c x := by
  refine ⟨prod_uniform fun c => (h c).1, fun a => ⟨VarsInRange.abelianProd fun c _ => ((h c).2 a).1, (norm_prod_le ..).trans ?_⟩⟩
  refine (prod_le_prod₀ (fun c _ => normOf_nonneg ..) fun c _ => ((h c).2 a).2).trans_eq ?_
  rw [prod_const, ← pow_mul, card_univ]
  congr 1; ring

private lemma norm_sum_le_of_card_bound {J : Type} [Fintype J] {w : J → LaurentPoly} {n : ℕ} (hIndexJ : card J ≤ 2 ^ n)
    (h : ∀ c, norm2 D (w c) ≤ 2 ^ (2 * s)) (hs : n + 2 * s ≤ 2 * s') : norm2 D (∑ c, w c) ≤ 2 ^ (2 * s') := by
  refine (norm_sum_le2 ..).trans ((sum_le_card_nsmul _ _ _ fun c _ => h c).trans ?_)
  have hJ' : (card J : ℝ) ≤ 2 ^ n := by exact_mod_cast hIndexJ
  rw [card_univ, nsmul_eq_mul]
  calc _ ≤ (2 : ℝ) ^ n * 2 ^ (2 * s) := by gcongr
    _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ one_le_two hs

lemma sum2 {B : Type} [Fintype B] {f : (ι ⊕ B → LatticeExpression l) → LaurentPoly} (h : IsBoundedCubeFunction D j s f) :
    IsBoundedCubeFunction D j (card B * 2 ^ l + s) fun x => ∑ b : B → LatticeExpression l, f (Sum.elim x b) := by
  refine ⟨?_, fun a => ⟨VarsInRange.sum2 fun b _ => (h.2 _).1,
    norm_sum_le_of_card_bound (n := card B * 2 ^ l) (by simp [← pow_mul, mul_comm]) (fun b => (h.2 _).2) (by omega)⟩⟩
  refine congr_fun2 (of_size_le (sum_aux_vars (B := B × BinaryVector l) (reindex_vars h.1
    fun y => y.1.elim (fun i => .inl (i, y.2)) fun b => .inr (b, y.2))) (by simp)) fun x => ?_
  refine ((Equiv.curry B (BinaryVector l) F).sum_comp _).symm.trans (sum_congr rfl fun u _ => congrArg _ ?_)
  ext (i | i) <;> rfl

lemma add {J : Type} [Fintype J] {f : J → (ι → LatticeExpression l) → LaurentPoly} (h : ∀ c, IsBoundedCubeFunction D j s (f c)) :
    IsBoundedCubeFunction D j (card J + (8 * 2 ^ card J + card J * (10 * s))) fun x => ∑ c, f c x := by
  refine ⟨auxiliary_space_finset_sum2 fun c => (h c).1, fun a => ⟨VarsInRange.sum2 fun c _ => ((h c).2 a).1, ?_⟩⟩
  rcases isEmpty_or_nonempty J with _ | _
  · simp
  have := Nat.mul_le_mul_right (10 * s) (Fintype.card_pos (α := J))
  exact norm_sum_le_of_card_bound Nat.lt_two_pow_self.le (fun c => ((h c).2 a).2) (by omega)

lemma eq {J : Type} [Fintype J] (a b : J → ι) :
    IsBoundedCubeFunction D j (card J * 2 ^ l) fun x : ι → LatticeExpression l => indicator2 (∀ c, x (a c) = x (b c)) := by
  refine ⟨?_, fun x => ⟨(IsSign.indicator2 _).f670928, (norm_indicator_le_one _).trans (one_le_pow₀ one_le_two)⟩⟩
  refine congr_fun2 (of_size_le (indicator_forall fun c => indicator_forall fun p : BinaryVector l =>
      atom_relation (DependsOnOneCoord.coord3 (a c, p)) (DependsOnOneCoord.coord3 (b c, p))
    (DependsOnOneCoord.coord3 (a c, p)) fun u v _ => u = v) (by simp)) fun x => bool_indicator_congr ?_
  simp only [funext_iff]

end IsBoundedCubeFunction

end
end AuxiliaryTheory.SignedSumProduct.DecodeBudget
