/- Reading edition
Builds sign-encoded monomial tensors and role covers routing tagged values to deduction
nodes, bounding norms and variable ranges, and combines them to express products of signed
monomial sums as structured sums.
-/

module

public import P.Auxiliary.B.BinaryEncodedLaurentMonomials

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.MonomialEncoding
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow
    binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
noncomputable section

def signOf (a b : F) : SignType := if a = 1 then (if b = 1 then -1 else 1) else 0
def centeredMatrixOfCode (s : SignType) : Fin 2 → F := ![if s = 0 then 0 else 1, if s = -1 then 1 else 0]

lemma signDecode_encode (s : SignType) : signOf (centeredMatrixOfCode s 0) (centeredMatrixOfCode s 1) =
    s := by cases s <;> simp [signOf, centeredMatrixOfCode]

section IndexFamilies
variable {J AuxIndex3 Q N : Type}

structure IsRoleCover (role : Q × N → J ⊕ AuxIndex3) : Prop where
  joinShiftedUnit : ∀ j, ∃ p, role p = .inl j
  of_has_mono : ∀ q t, ∃ n, role (q, n) = .inr t

lemma exists_roleCover [Fintype J] [Fintype AuxIndex3] [Fintype Q] [Fintype N] [Nonempty AuxIndex3] {n : ℕ}
    (h1 : card J ≤ card Q * n) (h2 : card AuxIndex3 + n ≤ card N) : ∃ role : Q × N → J ⊕ AuxIndex3, IsRoleCover role := by
  obtain ⟨e⟩ : Nonempty (J ↪ Q × Fin n) := Function.Embedding.nonempty_of_card_le (by simpa using h1)
  obtain ⟨f⟩ : Nonempty (AuxIndex3 ⊕ Fin n ↪ N) := Function.Embedding.nonempty_of_card_le (by simpa using h2)
  obtain ⟨t₀⟩ := ‹Nonempty AuxIndex3›
  let extendedIndex : Q × Fin n → J ⊕ AuxIndex3 := Function.extend e .inl fun _ => .inr t₀
  let item (q : Q) : N → J ⊕ AuxIndex3 := Function.extend f (Sum.elim .inr fun a => extendedIndex (q, a)) fun _ => .inr t₀
  refine ⟨fun p => item p.1 p.2, fun j => ⟨((e j).1, f (.inr (e j).2)), ?_⟩, fun q t => ⟨f (.inl t), ?_⟩⟩
  · simp only [item, f.injective.extend_apply, Sum.elim_inr, extendedIndex, Prod.mk.eta, e.injective.extend_apply]
  · simp only [item, f.injective.extend_apply, Sum.elim_inl]

variable {CodeBit Kv : Type} {role : Q × N → J ⊕ (CodeBit → F)}

def nodeTag (role : Q × N → J ⊕ (CodeBit → F)) (tb : (CodeBit → F) → Kv → F) (tag : J → CodeBit → F) (val : J → Kv → F)
    (p : Q × N × (CodeBit ⊕ Kv)) : F :=
  (role (p.1, p.2.1)).elim (fun j => Sum.elim (tag j) (val j) p.2.2) fun t => Sum.elim t (tb t) p.2.2

lemma prod_deduction_nodeTag [Fintype J] [Fintype Q] (h : IsRoleCover role) (tb : (CodeBit → F) → Kv → F) (tag : J → CodeBit → F)
    (val : J → Kv → F) : ∏ q, Deduction2 (fun p => nodeTag role tb tag val (q, p)) = ∏ j, indicator2 (val j = tb (tag j)) := by
  simp only [Deduction2, prod_boolIndicator]
  refine bool_indicator_congr ⟨fun H j => ?_, fun H q a b e k => ?_⟩
  · obtain ⟨⟨q, a⟩, ha⟩ := h.joinShiftedUnit j
    obtain ⟨b, hb⟩ := h.of_has_mono q (tag j)
    funext k
    simpa [nodeTag, ha, hb] using H q a b (fun k => by simp [nodeTag, ha, hb]) k
  · have key : ∀ a, nodeTag role tb tag val (q, a, .inr k) = tb (fun k => nodeTag role tb tag val (q, a, .inl k)) k := by
      intro a
      simp only [nodeTag]
      cases role (q, a) <;> simp [H]
    rw [key, key, funext e]

lemma dependsOnOneCoord_nodeTag {ι : Type} [Nonempty ι] (tb : (CodeBit → F) → Kv → F) {tag : (ι → F) → J → CodeBit → F}
    {val : (ι → F) → J → Kv → F} (h1 : ∀ j k, DependsOnOneCoord (tag · j k)) (h2 : ∀ j k,
        DependsOnOneCoord (val · j k)) (p : Q × N × (CodeBit ⊕ Kv)) :
    DependsOnOneCoord fun x => nodeTag role tb (tag x) (val x) p := by
  obtain ⟨q, n, k⟩ := p
  simp only [nodeTag]
  cases role (q, n) with
  | inl j => cases k with
    | inl k => exact h1 j k
    | inr k => exact h2 j k
  | inr t => exact DependsOnOneCoord.const _
end IndexFamilies

section combinedTensor
variable {J GateInput CodeBit : Type} [Fintype J] {i d : ℕ}

abbrev AuxiliaryBitIndex (J : Type) (i d : ℕ) := Unit ⊕ J × (ComplexSubfield i d ⊕ Fin 2)

def signedEncodedMonomial (u : ComplexSubfield i d ⊕ Fin 2 → F) : LaurentPoly := encodedMonomial (fun a =>
    u (.inl a)) * (signOf (u (.inr 0)) (u (.inr 1)) : LaurentPoly)

def combinedTensor (y : (J × GateInput) ⊕ AuxiliaryBitIndex J i d → F) : LaurentPoly :=
  indicator2 (y (.inr (.inl ())) = 0) * ∏ j, signedEncodedMonomial fun a => y (.inr (.inr (j, a)))

lemma combined_tensor_cost [V : Val] (hV : ∀ j ≤ i, V.Has2 j (centeredExponent d)) :
    hasSizeBound (1 + card J * ((i + 1) * 1 + 1)) (combinedTensor (J := J) (GateInput := GateInput) (i := i) (d := d)) := by
  have hEvalDependsOnOne : ∀ a : (J × GateInput) ⊕ AuxiliaryBitIndex J i d, DependsOnOneCoord fun y :
      (J × GateInput) ⊕ AuxiliaryBitIndex J i d → F => y a := DependsOnOneCoord.coord3
  refine (hasSizeBound.one2 (hEvalDependsOnOne (.inr (.inl ()))) (hEvalDependsOnOne (.inr (.inl ())))
      (hEvalDependsOnOne (.inr (.inl ()))) fun a _ _ => a = 0).mul
    (prod_uniform fun j => hasSizeBound.mul ?_ ?_)
  · exact of_size_le (prod_uniform fun l : Fin (i + 1) => hasSizeBound.of_has_mono (hV l (Nat.lt_succ_iff.1 l.2))
      fun t => hEvalDependsOnOne (.inr (.inr (j, .inl (l, t))))) (by simp)
  · exact hasSizeBound.val (hEvalDependsOnOne (.inr (.inr (j, .inr 0)))) (hEvalDependsOnOne (.inr (.inr (j,
      .inr 1)))) (hEvalDependsOnOne (.inr (.inl ())))
      fun a b _ => (signOf a b : LaurentPoly)

lemma normFromZero_signedMonomial_le {D : ℕ} (hD : 2 ^ d ≤ D) (u : ComplexSubfield i d ⊕ Fin 2 →
    F) : norm2 D (signedEncodedMonomial u) ≤ 2 ^ (i + 1) :=
  calc _ ≤ _ := norm_mul_le2
    _ ≤ (2 : ℝ) ^ (i + 1) * 1 := mul_le_mul (normFromZero_encodedMonomial_le hD _) (IsSign.coe _).norm_from_zero_le
        (normOf_nonneg _ _) (by positivity)
    _ = _ := mul_one _

lemma normFromZero_combinedTensor_le {D : ℕ} (hD : 2 ^ d ≤ D) (y : (J × GateInput) ⊕ AuxiliaryBitIndex J i d → F) :
    norm2 D (combinedTensor y) ≤ 2 ^ (card J * (i + 1)) :=
  calc _ ≤ _ := norm_mul_le2
    _ ≤ 1 * ∏ _j : J, (2 : ℝ) ^ (i + 1) := mul_le_mul (norm_indicator_le_one _) ((norm_prod_le _ _).trans
        (prod_le_prod₀ (fun _ _ => normOf_nonneg _ _) fun _ _ => normFromZero_signedMonomial_le hD _)) (normOf_nonneg _ _) zero_le_one
    _ = _ := by rw [one_mul, prod_const, card_univ, ← pow_mul, mul_comm]

lemma varsInRange_combinedTensor (y : (J × GateInput) ⊕ AuxiliaryBitIndex J i d → F) : VarsInRange 0 (i + 1) (combinedTensor y) :=
  (IsSign.indicator2 _).f670928.mul (VarsInRange.abelianProd fun _ _ => (varsInRange_encodedMonomial _).mul (IsSign.coe _).f670928)

def encodeGateInput (e : GateInput ⊕ ComplexSubfield i d ↪ CodeBit) (y : (J × GateInput) ⊕ AuxiliaryBitIndex J i d →
    F) (j : J) : CodeBit → F :=
  Function.extend e (Sum.elim (fun k => y (.inl (j, k))) fun a => y (.inr (.inr (j, .inl a)))) 0

def encodedSignBits (e : GateInput ⊕ ComplexSubfield i d ↪ CodeBit) (β : (GateInput → F) → (ComplexSubfield i d →
    F) → SignType) (t : CodeBit → F) : Fin 2 → F :=
  centeredMatrixOfCode (β (fun k => t (e (.inl k))) fun a => t (e (.inr a)))

omit [Fintype J] in
lemma dependsOnOneCoord_laurentRepresentative (e : GateInput ⊕ ComplexSubfield i d ↪ CodeBit) (j : J) (k :
    CodeBit) : DependsOnOneCoord (encodeGateInput e · j k) := by
  by_cases h : ∃ a, e a = k
  · obtain ⟨a, rfl⟩ := h
    simp only [encodeGateInput, e.injective.extend_apply]
    cases a <;> exact DependsOnOneCoord.coord3 _
  · simp only [encodeGateInput, Function.extend_apply' _ _ _ h]
    exact DependsOnOneCoord.const _

omit [Fintype J] in
lemma optionKernel_laurentRepresentative (e : GateInput ⊕ ComplexSubfield i d ↪ CodeBit) (β : (GateInput →
    F) → (ComplexSubfield i d → F) → SignType)
    (y : (J × GateInput) ⊕ AuxiliaryBitIndex J i d → F) (j : J) :
    encodedSignBits e β (encodeGateInput e y j) = centeredMatrixOfCode (β (fun k => y (.inl (j, k))) fun a =>
        y (.inr (.inr (j, .inl a)))) := by
  simp only [encodedSignBits, encodeGateInput, e.injective.extend_apply, Sum.elim_inl, Sum.elim_inr]

lemma sum_signedMonomial_eq (β : (ComplexSubfield i d → F) → SignType) :
    ∑ u : ComplexSubfield i d ⊕ Fin 2 → F, signedEncodedMonomial u * indicator2 ((fun k => u (.inr k)) =
        centeredMatrixOfCode (β fun a => u (.inl a))) =
      ∑ φ, encodedMonomial φ * (β φ : LaurentPoly) := by
  rw [sum_sum_type_fun]
  refine sum_congr rfl fun φ _ => ?_
  simp only [signedEncodedMonomial, Sum.elim_inl, Sum.elim_inr, mul_comm _ (indicator2 _)]
  rw [sum_indicator_eq_mul_right (centeredMatrixOfCode (β φ)) fun v => encodedMonomial φ * (signOf (v 0) (v 1) :
      LaurentPoly), signDecode_encode]

variable {Q N : Type} [Fintype Q] {role : Q × N → J ⊕ (CodeBit → F)}

def combinedNodeTag (role : Q × N → J ⊕ (CodeBit → F)) (e : GateInput ⊕ ComplexSubfield i d ↪ CodeBit) (β : (GateInput →
    F) → (ComplexSubfield i d → F) → SignType)
    (y : (J × GateInput) ⊕ AuxiliaryBitIndex J i d → F) : Q × N × (CodeBit ⊕ Fin 2) → F :=
  nodeTag role (encodedSignBits e β) (encodeGateInput e y) fun j k => y (.inr (.inr (j, .inr k)))

lemma sum_combinedTensor_deduction (h : IsRoleCover role) (e : GateInput ⊕ ComplexSubfield i d ↪ CodeBit) (β :
    (GateInput → F) → (ComplexSubfield i d → F) → SignType) (x : J × GateInput → F) :
    ∑ u : AuxiliaryBitIndex J i d → F, combinedTensor (Sum.elim x u) * ∏ q, Deduction2 (fun p =>
        combinedNodeTag role e β (Sum.elim x u) (q, p)) =
      ∏ j, ∑ φ, encodedMonomial φ * (β (fun k => x (j, k)) φ : LaurentPoly) := by
  simp only [combinedNodeTag, prod_deduction_nodeTag h, optionKernel_laurentRepresentative, combinedTensor,
      Sum.elim_inl, Sum.elim_inr, mul_assoc, ← prod_mul_distrib,
    ← sum_signedMonomial_eq]
  rw [sum_sum_type_fun, ← sum_prod_pi, ← sum_uncurry]
  simp only [Sum.elim_inl, Sum.elim_inr, ← mul_sum, ← sum_mul]
  rw [sum_indicator_unique (Q := fun a : Unit → F => a () = 0) (p := True) (fun _ _ => trivial)
    fun _ => ⟨0, rfl, fun a ha => funext fun _ => ha⟩, boolIndicator_true, one_mul]
end combinedTensor

lemma normFromZero_prod_le_pow {T D n : ℕ} {f : BinaryVector T → LaurentPoly} (h : ∀ g, norm2 D (f g) ≤ 2 ^ n) :
    norm2 D (∏ g, f g) ≤ 2 ^ (n * 2 ^ T) :=
  calc _ ≤ _ := norm_prod_le _ _
    _ ≤ ∏ _g : BinaryVector T, (2 : ℝ) ^ n := prod_le_prod₀ (fun _ _ => normOf_nonneg _ _) fun g _ => h g
    _ = _ := by simp [← pow_mul]

lemma width_params_exist {k n W : ℕ} (hk : 3 ≤ k) (h : 2 * n ≤ W * 2 ^ (2 * k)) :
    n ≤ W * 2 ^ (2 * k - 1) ∧ 2 ^ (k - 2) + 2 ^ (2 * k - 1) ≤ 2 ^ (2 * k) := by
  have e : 2 ^ (2 * k) = 2 * 2 ^ (2 * k - 1) := by rw [← pow_succ']; congr 1; omega
  have l : 2 ^ (k - 2) ≤ 2 ^ (2 * k - 1) := Nat.pow_le_pow_right two_pos (by omega)
  rw [e, mul_left_comm] at h
  omega

theorem pre [V : Val] {Frame2 : Frame} {T i c h D₁ m d k W : ℕ} {J GateInput : Type} [Fintype J] [Fintype GateInput]
    {E : (GateInput → F) → LaurentPoly} (hE : ∀ x, norm2 D₁ (E x) ≤ 2 ^ m ∧ VarsInRange 0 i (E x)) (h0 : 0 < D₁) (h1 : D₁ * m + m < 2 ^ d)
    (h2 : 2 ^ d ≤ Frame2.D) (hV : ∀ j ≤ i, V.Has2 j (centeredExponent d)) (h3 : card GateInput + (i + 1) * (d + 1) + 3 ≤ k)
    (h4 : 2 * card J ≤ W * 2 ^ (2 * k)) (hF : Frame2.Flat i (i + 1) h) (hc : c + 2 * (card J * k + 1) * 2 ^ T + Frame2.s ≤ h) :
    FrameReduction Frame2 i c ⟨1, card J * k, 10 * (card J * k + 1), 0, card J * k + 1⟩ (prodGates (T := T) (J := J) E)
      (deductionProduct (Q := Fin W) (J := Fin (2 ^ (2 * k))) (CodeBit := Fin (k - 2)) (Kv := Fin 2)) := by
  choose β hβ using fun x => exists_signed_monomial_representation h0 (hE x).1 (hE x).2 h1
  obtain ⟨e⟩ : Nonempty (GateInput ⊕ ComplexSubfield i d ↪ Fin (k - 2)) := Function.Embedding.nonempty_of_card_le (by simp; omega)
  obtain ⟨r1, r2⟩ := width_params_exist (k := k) (by omega) h4
  obtain ⟨role, hr⟩ := exists_roleCover (J := J) (AuxIndex3 := Fin (k - 2) → F) (Q := Fin W) (N := Fin (2 ^ (2 * k)))
    (n := 2 ^ (2 * k - 1)) (by simpa using r1) (by simpa using r2)
  have hik : i + 2 ≤ k := by nlinarith [Nat.zero_le (i * d), Nat.zero_le (card GateInput)]
  have hA : card (AuxiliaryBitIndex J i d) ≤ card J * k + 1 := by
    have : card J * ((i + 1) * (d + 1) + 2) ≤ card J * k := Nat.mul_le_mul_left _ (by omega)
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    omega
  have hn : ∀ x : BinaryVector T → (J × GateInput) ⊕ AuxiliaryBitIndex J i d → F, norm2 Frame2.D (∏ g,
      combinedTensor (x g)) ≤ 2 ^ (card J * k * 2 ^ T) :=
    fun x => normFromZero_prod_le_pow fun g => (normFromZero_combinedTensor_le h2 _).trans
      (pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_left _ (by omega)))
  have he : ∀ x : BinaryVector T → (J × GateInput) ⊕ AuxiliaryBitIndex J i d → F, VarsInRange 0 (i + 1) (∏ g, combinedTensor (x g)) :=
    fun x => VarsInRange.abelianProd fun g _ => varsInRange_combinedTensor _
  have hs : ∀ x : BinaryVector T → Fin W × Fin (2 ^ (2 * k)) × (Fin (k - 2) ⊕ Fin 2) → F, IsSign (deductionProduct x) :=
    fun x => IsSign.abelianProd fun g => IsSign.abelianProd fun q => IsSign.indicator2 _
  refine ⟨AuxiliaryBitIndex J i d, inferInstance, fun x => ∏ g, combinedTensor (x g), combinedNodeTag role e β,
      hA, ?_, fun x => ⟨hn x, he x⟩,
    dependsOnOneCoord_nodeTag _ (dependsOnOneCoord_laurentRepresentative e) fun j t => DependsOnOneCoord.coord3 _, fun h' => ?_⟩
  · refine (hasFamilySizeWithAdvice.compare_of_coordinate_dependence (combined_tensor_cost hV)).mono ?_ le_rfl fun _ _ => rfl
    have : card J * ((i + 1) * 1 + 1) ≤ card J * k := Nat.mul_le_mul_left _ (by omega)
    show _ ≤ 10 * (card J * k + 1)
    omega
  refine kernelApprox.step_of_flat_evaluation (m := 2 * (card J * k + 1) * 2 ^ T) hF (fun z _ _ => ?_)
    (fun z _ _ => VarsInRange.sum2 fun u _ => (he _).mul (hs _).f670928) (fun z _ _ => ?_) hc
  · simp only [deductionProduct, ← prod_mul_distrib]
    rw [sum_prod_pi fun g u => combinedTensor (Sum.elim (z g) u) * ∏ q, Deduction2 fun p =>
        combinedNodeTag role e β (Sum.elim (z g) u) (q, p)]
    simp only [sum_combinedTensor_deduction hr]
    exact AgreesOffVar.abelianProd fun g _ => AgreesOffVar.abelianProd fun j _ => hβ _
  · have hu : (card (BinaryVector T → AuxiliaryBitIndex J i d → F) : ℝ) ≤ 2 ^ ((card J * k + 1) * 2 ^ T) := by
      have : card (BinaryVector T → AuxiliaryBitIndex J i d → F) = 2 ^ (card (AuxiliaryBitIndex J i d) * 2 ^ T) := by
        simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, pow_mul]
      rw [this]
      exact_mod_cast Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ hA)
    calc _ ≤ _ := norm_sum_le2 _ _
      _ ≤ ∑ _u : BinaryVector T → AuxiliaryBitIndex J i d → F, (2 : ℝ) ^ (card J * k * 2 ^ T) * 1 := sum_le_sum fun u _ =>
          norm_mul_le2.trans (mul_le_mul (hn _) (hs _).norm_from_zero_le (normOf_nonneg _ _) (by positivity))
      _ ≤ 2 ^ ((card J * k + 1) * 2 ^ T) * 2 ^ (card J * k * 2 ^ T) := by
          rw [sum_const, card_univ, nsmul_eq_mul, mul_one]
          gcongr
      _ ≤ _ := by
          rw [← pow_add, ← add_mul]
          exact pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right _ (by omega))

end
end AuxiliaryTheory.SignedSumProduct.MonomialEncoding
