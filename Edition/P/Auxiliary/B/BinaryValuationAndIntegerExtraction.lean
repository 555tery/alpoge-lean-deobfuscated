/- Reading edition
Encodes bounded valuations using sign bits and shifted binary exponents, then constructs
integer-valued representations of scaled rational evaluations under explicit height and
size bounds.
-/

module

public import P.Auxiliary.L.LocalCircuitsWithAdvice
import P.Auxiliary.V.ValuationSimulationByLookup
import P.Auxiliary.T.TranslationInvariantLossWeightFamilies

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

@[reducible] def Val.binaryValuation (r b D : ℕ) : Val := ⟨b + 2, Fin r, Fin.val, fun _ v =>
  (if v 0 = 0 then 0 else if v 1 = 0 then 1 else -1, (binaryEncode (fun k : Fin b => v k.succ.succ) : ℤ) - D)⟩

theorem representable_by_binary_valuation {V : Val} {T s α r b D : ℕ} {ι I : Type} {Φ : I → (BinaryVector T →
    ι → F) → LaurentPoly} (hV : V.withinBounds D 0 r)
    (h1 : card V.Index7 * 2 ^ V.a ≤ 2 ^ b) (h2 : 2 * D < 2 ^ b) (h : @hasFamilySizeWithAdvice V _ _ _ s α Φ) :
    @hasFamilySizeWithAdvice (Val.binaryValuation r b D) _ _ _ (10 ^ 5 * (s + 2 ^ b) * (b + 1) ^ 3) α Φ := by
  have hValuationStep : (Val.binaryValuation r b D).IsCompatibleEncoding V ((Val.binaryValuation (r + 1) b D).φ (0 :
      Fin (r + 1))) (encodeSignedExponent b D) :=
    ⟨fun t => ⟨(⟨V.var t, (hV t).2.1⟩ : Fin r), Function.Embedding.refl _, rfl, fun _ => rfl⟩,
      fun t v => decode_encodeSignedExponent h2 ((hV t).2.2 v)⟩
  exact hasFamilySizeWithAdvice.change_valuation hValuationStep h1 (Fintype.card_fin _) h

private lemma exists_binary_relation_decomposition {r b D : ℕ} (h4 : D ≤ 2 ^ b) (f : @LocalRelation (Val.binaryValuation (r + 1) b D)) :
    ∃ (j : Fin (r + 1)) (sg : (Fin 3 ⊕ Fin (b + 2) → F) → SignType) (nb : (Fin 3 ⊕ Fin (b + 2) → F) → Fin (b + 1) → F),
      hasPlainSizeBound 1 (fun x => (sg x : LaurentPoly)) ∧
      (∀ k, hasPlainSizeBound 1 fun x : (Fin 3 ⊕ Fin (b + 2)) ⊕ Unit → F => indicator2 (x (.inr ()) = nb (fun t => x (.inl t)) k)) ∧
      (∀ x, binaryEncode (nb x) ≤ 2 ^ b) ∧ ∀ x, @LocalRelation.ev (Val.binaryValuation (r + 1) b D) f x =
        AddMonoidAlgebra.single (Finsupp.single (j : ℕ) ((binaryEncode (nb x) : ℤ) - D)) (sg x : ℤ) := by
  let _ := Val.empty2
  let R := Fin 3 ⊕ Fin (b + 2)
  have hD : binaryEncode (binaryDecode (b + 1) D) = D := binaryEncode_binaryDecode (by have := Nat.two_pow_pos b; omega)
  rcases f with s | ⟨j, γ, l⟩
  · refine ⟨0, fun x => s fun t => x (.inl t), fun _ => binaryDecode (b + 1) D, ?_,
      fun k => atom_relation (ι := R ⊕ Unit) (DependsOnOneCoord.coord3 (.inr ())) (DependsOnOneCoord.const 0) (DependsOnOneCoord.const 0)
        fun o _ _ => o = binaryDecode (b + 1) D k, fun _ => hD.trans_le h4, fun x => ?_⟩
    · refine congr_fun2 (hasSizeBound.val (DependsOnOneCoord.coord3 (.inl 0)) (DependsOnOneCoord.coord3 (.inl 1))
        (DependsOnOneCoord.coord3 (.inl 2))
        fun p q o => (s ![p, q, o] : LaurentPoly)) fun x => ?_
      exact congrArg (fun v => (s v : LaurentPoly)) (funext fun t => by fin_cases t <;> rfl)
    · simp only [LocalRelation.ev, Sum.elim_inl, hD, sub_self, Finsupp.single_zero]
      generalize s _ = σ
      cases σ
      exacts [by simp, by simp [AddMonoidAlgebra.single_neg, AddMonoidAlgebra.one_def], rfl]
  · let sg : F → F → F → SignType := fun g p q =>
      if γ g = 1 then (if l 0 p = 0 then 0 else if l 1 q = 0 then 1 else -1) else 1
    let num : (R → F) → Fin b → F := fun x k => l k.succ.succ (x (.inr k.succ.succ))
    refine ⟨j, fun x => sg (x (.inl 0)) (x (.inr 0)) (x (.inr 1)),
      fun x k => if γ (x (.inl 0)) = 1 then tensorPow_regroup (b + 1) (num x) k else binaryDecode (b + 1) D k,
      hasSizeBound.val (DependsOnOneCoord.coord3 _) (DependsOnOneCoord.coord3 _) (DependsOnOneCoord.coord3 _) fun g p q =>
          (sg g p q : LaurentPoly),
      fun k => atom_relation (ι := R ⊕ Unit) (DependsOnOneCoord.coord3 (.inr ())) (DependsOnOneCoord.coord3 (.inl (.inl 0)))
        (dependsOnOneCoord_padTo (a := fun x => num fun t => x (.inl t)) (fun i => (DependsOnOneCoord.coord3 _).map (l i.succ.succ)) k)
        fun o g p => o = if γ g = 1 then p else binaryDecode (b + 1) D k, fun x => ?_, fun x => ?_⟩
    · by_cases hg : γ (x (.inl 0)) = 1 <;> simp only [hg, ite_true, ite_false]
      exacts [(binaryEncode_padTo b.le_succ _).trans_le (binaryEncode_lt_two_pow _).le, hD.trans_le h4]
    · by_cases hg : γ (x (.inl 0)) = 1 <;> simp only [LocalRelation.ev, Sum.elim_inr, sg, hg, ite_true, ite_false]
      · rw [show (fun k => tensorPow_regroup (b + 1) (num x) k) = tensorPow_regroup (b + 1) (num x) from rfl,
          binaryEncode_padTo b.le_succ]; rfl
      · rw [show (fun k => binaryDecode (b + 1) D k) = binaryDecode (b + 1) D from rfl, hD, sub_self, Finsupp.single_zero]; rfl

theorem exists_scaled_integer_representation {T s α r b D w h₀ : ℕ} {H : ℕ → ℕ} {ι I : Type} {Φ : I →
    (BinaryVector T → ι → F) → LaurentPoly} (hr : 1 ≤ r)
    (h0 : H 0 = h₀ * 2 ^ T + 1) (h1 : H (r - 1) = H 0) (h2 : ∀ j, H j < 2 ^ w) (h3 : (s + 1) * 2 ^ (b + T) + D < 2 ^ w)
    (h4 : D ≤ 2 ^ b) (h : @hasFamilySizeWithAdvice (Val.binaryValuation r b D) _ _ _ s α Φ) :
    ∃ Ψ : I → (BinaryVector T → ι → F) → ℤ, @hasFamilySizeWithAdvice Val.empty2 _ _ _
      (10 ^ 5 * (s * (b + 1) + r * (T + r + 1) * (w + r + 1) + h₀)) (α + T) (fun i x => (Ψ i x : LaurentPoly)) ∧
      ∀ i x, (Ψ i x : ℚ) = 2 ^ H 0 * frameEval H r (monomialOf (Finsupp.single 0 (H 0)) * Φ i x) := by
  let _ := Val.empty2
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  choose j sg nb c1 c2 finiteness_branch_of_auxiliary_results slotLabels using exists_binary_relation_decomposition (r := r) h4
  have hw : 0 < w := Nat.pos_of_ne_zero fun e => by have := h2 0; rw [e, h0] at this; omega
  have hm : 2 ^ T * (s * 2 ^ b) < 2 ^ w := by
    refine lt_of_le_of_lt ?_ h3
    rw [pow_add]; nlinarith [Nat.zero_le (2 ^ b * 2 ^ T)]
  obtain ⟨Ψ, hPsiSpec, hPsiAdvice⟩ := AdjointCharts2.exists_integer_family_with_advice (r := r) (V :=
      Val.binaryValuation (r + 1) b D) h1 h0 hw hm h4 ⟨j, sg, nb, c1, c2,
      finiteness_branch_of_auxiliary_results⟩ slotLabels h
  refine ⟨Ψ, hPsiSpec.mono ?_ le_rfl fun _ _ => rfl, hPsiAdvice⟩
  have a1 : s * (b + 1 + 1) ≤ 3 * (s * (b + 1)) := by
    rw [mul_left_comm]; exact Nat.mul_le_mul_left _ (by omega)
  have a2 : (r + 1) * (T + r + 5) * (w + 1) ≤ 3 * ((r + 1) * (T + (r + 1) + 1) * (w + (r + 1) + 1)) := by
    rw [← mul_assoc, mul_left_comm]
    gcongr <;> omega
  omega

end
end AuxiliaryTheory.SignedSumProduct
