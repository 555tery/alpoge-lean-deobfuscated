/- Reading edition
Uses the stabilizer of two embeddings and a uniform degree bound to show that an
invertible reduced compatibility generator intertwines their frame matrices J up to sign.
-/

module
public import P.Consequences.G.GaloisTransportOfCompatibleMatrices
public import P.Consequences.A.AnisotropicCentralizerSignRigidity
public import P.Consequences.S.ScalarFrameSubgroupPrimeBound
public import P.Consequences.F.FrameDeterminantIndependence
public import P.Consequences.F.FrameCompositionUpToSign

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type}
  [Field L] [NumberField L]

private theorem exists_galois_comp_eq [IsGalois ℚ L] (a b : F →+* L) :
    ∃ s : L ≃ₐ[ℚ] L, (s : L →+* L).comp a = b := by
  let χ : a.toRatAlgHom.fieldRange ≃ₐ[ℚ] b.toRatAlgHom.fieldRange :=
    (AlgHom.equivFieldRange a.toRatAlgHom).symm.trans (AlgHom.equivFieldRange b.toRatAlgHom)
  refine ⟨χ.liftNormal L, RingHom.ext fun y => ?_⟩
  have h := χ.liftNormal_commutes L (AlgHom.equivFieldRange a.toRatAlgHom y)
  have hχ : χ (AlgHom.equivFieldRange a.toRatAlgHom y) = AlgHom.equivFieldRange b.toRatAlgHom y := by
    simp [χ]
  rw [hχ] at h
  exact h

omit [NumberField F] in
private theorem frame_j_det_galois_invariant (f : Frame W p L) (s : L ≃ₐ[ℚ] L) (a : F →+* L) :
    (f.J ((s : L →+* L).comp a)).det = (f.J a).det := by
  have hS := frame_s_det_ne_zero f s a
  rcases f.semilinear s a with h | h
  · have h' := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_mul] at h'
    exact mul_left_cancel₀ hS (by linear_combination -h')
  · have h' := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_neg, Matrix.det_mul] at h'
    norm_num at h'
    exact mul_left_cancel₀ hS (by linear_combination -h')

private abbrev embeddingGaloisAction : MulAction (L ≃ₐ[ℚ] L) (F →+* L) where
  smul s a := (s : L →+* L).comp a
  one_smul _ := RingHom.ext fun _ => rfl
  mul_smul _ _ _ := RingHom.ext fun _ => rfl

private def embeddingPairStabilizer (a b : F →+* L) : Subgroup (L ≃ₐ[ℚ] L) :=
  letI := embeddingGaloisAction (F := F) (L := L)
  MulAction.stabilizer (L ≃ₐ[ℚ] L) (a, b)

omit [NumberField F] in
private theorem mem_embedding_pair_stabilizer_iff {a b : F →+* L} {s : L ≃ₐ[ℚ] L} :
    s ∈ embeddingPairStabilizer a b ↔ (s : L →+* L).comp a = a ∧ (s : L →+* L).comp b = b := by
  let _ := embeddingGaloisAction (F := F) (L := L)
  exact MulAction.mem_stabilizer_iff.trans Prod.ext_iff

private theorem embedding_pair_stabilizer_index_le (a b : F →+* L) {d : ℕ} (hd : finrank ℚ F ≤ d) :
    (embeddingPairStabilizer a b).index ≤ d ^ 2 := by
  let _ := embeddingGaloisAction (F := F) (L := L)
  have : Finite (F →+* L) := Finite.of_equiv _ (RingHom.equivRatAlgHom F L).symm
  have hc : Nat.card (F →+* L) ≤ d :=
    (Nat.card_congr (RingHom.equivRatAlgHom F L)).trans_le ((card_algHom_le_finrank ℚ F L).trans hd)
  change (MulAction.stabilizer (L ≃ₐ[ℚ] L) (a, b)).index ≤ d ^ 2
  rw [MulAction.index_stabilizer]
  calc (MulAction.orbit (L ≃ₐ[ℚ] L) (a, b)).ncard ≤ Nat.card ((F →+* L) × (F →+* L)) :=
        Set.ncard_le_card _
    _ = Nat.card (F →+* L) * Nat.card (F →+* L) := Nat.card_prod _ _
    _ ≤ d * d := Nat.mul_le_mul hc hc
    _ = d ^ 2 := (sq d).symm

private theorem fixed_field_finrank_eq_index [IsGalois ℚ L] (H : Subgroup (L ≃ₐ[ℚ] L)) :
    finrank ℚ (IntermediateField.fixedField H) = H.index := by
  have h2 := Module.finrank_mul_finrank ℚ (IntermediateField.fixedField H) L
  have hpos : 0 < Nat.card H := Nat.card_pos
  rw [IntermediateField.finrank_fixedField_eq_card H, ← IsGalois.card_aut_eq_finrank ℚ L,
    ← H.card_mul_index] at h2
  exact Nat.eq_of_mul_eq_mul_right hpos (h2.trans (mul_comm _ _))

private theorem commute_anticommute_contradiction (hp : p ≠ 2) {A J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hA : A.det ≠ 0) (hIndexJ : J.det ≠ 0) (h₁ : A * J = J * A) (h₂ : A * J = -(J * A)) : False := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h')
  have h0 : (2 : ZMod p) • (J * A) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h₁]
    rw [h₂, neg_add_cancel]
  have hExists5 : J * A = 0 := (smul_eq_zero.mp h0).resolve_left h2
  have h' := congrArg Matrix.det hExists5
  rw [Matrix.det_mul, Matrix.det_zero] at h'
  exact mul_ne_zero hIndexJ hA h'

private theorem intertwiner_conjugates_signed_commute {T Y g J : Matrix (Fin 2) (Fin 2) (ZMod p)} {k : ZMod p}
    (hT : T.det ≠ 0) (hY : Y.det ≠ 0) (h : T * Y = k • (Y * g))
    (hn : T * J = J * T ∨ T * J = -(J * T)) :
    g * (Y⁻¹ * J * Y) = Y⁻¹ * J * Y * g ∨ g * (Y⁻¹ * J * Y) = -(Y⁻¹ * J * Y * g) := by
  have hNondegB2 : IsUnit Y.det := isUnit_iff_ne_zero.mpr hY
  have hYPos : Y⁻¹ * Y = 1 := Matrix.nonsing_inv_mul Y hNondegB2
  have hIndep45 : Y * Y⁻¹ = 1 := Matrix.mul_nonsing_inv Y hNondegB2
  have hk : k ≠ 0 := by
    rintro rfl
    rw [zero_smul] at h
    have h' := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_zero] at h'
    exact mul_ne_zero hT hY h'
  have hg : g = k⁻¹ • (Y⁻¹ * T * Y) := by
    rw [Matrix.mul_assoc, h, Matrix.mul_smul, ← Matrix.mul_assoc, hYPos, Matrix.one_mul, smul_smul,
      inv_mul_cancel₀ hk, one_smul]
  have hc : ∀ X Z : Matrix (Fin 2) (Fin 2) (ZMod p), Y⁻¹ * X * Y * (Y⁻¹ * Z * Y) = Y⁻¹ * (X * Z) * Y := by
    intro X Z
    rw [show Y⁻¹ * X * Y * (Y⁻¹ * Z * Y) = Y⁻¹ * X * (Y * Y⁻¹) * Z * Y by simp only [Matrix.mul_assoc],
      hIndep45, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  rw [hg, Matrix.smul_mul, Matrix.mul_smul, hc, hc]
  rcases hn with hn | hn
  · left
    rw [hn]
  · right
    rw [hn, Matrix.mul_neg, Matrix.neg_mul, smul_neg]

private theorem exists_commuting_subgroup_index_le_two (hp : p ≠ 2) {Γ : Type} [Group Γ]
    (g : Γ → Matrix (Fin 2) (Fin 2) (ZMod p)) (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (hIndexJ : J.det ≠ 0)
    (hg : ∀ s, (g s).det ≠ 0)
    (hmul : ∀ s t, ∃ ε : ZMod p, (ε = 1 ∨ ε = -1) ∧ g (s * t) = ε • (g s * g t))
    (hn : ∀ s, g s * J = J * g s ∨ g s * J = -(J * g s)) :
    ∃ K : Subgroup Γ, K.index ≤ 2 ∧ ∀ s ∈ K, g s * J = J * g s := by
  have hCReal : ∀ A C : Matrix (Fin 2) (Fin 2) (ZMod p), A * J = J * A → C * J = J * C →
      A * C * J = J * (A * C) := by
    intro A C hA hC
    rw [Matrix.mul_assoc, hC, ← Matrix.mul_assoc, hA, Matrix.mul_assoc]
  have hNN : ∀ A C : Matrix (Fin 2) (Fin 2) (ZMod p), A * J = -(J * A) → C * J = -(J * C) →
      A * C * J = J * (A * C) := by
    intro A C hA hC
    rw [Matrix.mul_assoc, hC, Matrix.mul_neg, ← Matrix.mul_assoc, hA, Matrix.neg_mul, neg_neg,
      Matrix.mul_assoc]
  have hScaled : ∀ A C : Matrix (Fin 2) (Fin 2) (ZMod p), A * J = J * A → C * J = -(J * C) →
      A * C * J = -(J * (A * C)) := by
    intro A C hA hC
    rw [Matrix.mul_assoc, hC, Matrix.mul_neg, ← Matrix.mul_assoc, hA, Matrix.mul_assoc]
  have hConeValue : ∀ A C : Matrix (Fin 2) (Fin 2) (ZMod p), A * J = -(J * A) → C * J = J * C →
      A * C * J = -(J * (A * C)) := by
    intro A C hA hC
    rw [Matrix.mul_assoc, hC, ← Matrix.mul_assoc, hA, Matrix.neg_mul, Matrix.mul_assoc]
  have hsC : ∀ (ε : ZMod p) (A : Matrix (Fin 2) (Fin 2) (ZMod p)), A * J = J * A →
      ε • A * J = J * (ε • A) := by
    intro ε A hA
    rw [Matrix.smul_mul, Matrix.mul_smul, hA]
  have hsN : ∀ (ε : ZMod p) (A : Matrix (Fin 2) (Fin 2) (ZMod p)), A * J = -(J * A) →
      ε • A * J = -(J * (ε • A)) := by
    intro ε A hA
    rw [Matrix.smul_mul, Matrix.mul_smul, hA, smul_neg]
  have hex : ∀ s, g s * J = J * g s → g s * J = -(J * g s) → False := fun s h₁ h₂ =>
    commute_anticommute_contradiction hp (hg s) hIndexJ h₁ h₂
  have hMul12 : ∀ s t, (g s * J = J * g s ↔ g t * J = J * g t) → g (s * t) * J = J * g (s * t) := by
    intro s t hst
    obtain ⟨ε, -, h⟩ := hmul s t
    rw [h]
    rcases hn s with hs | hs
    · exact hsC ε _ (hCReal _ _ hs (hst.mp hs))
    · rcases hn t with ht | ht
      · exact (hex s (hst.mpr ht) hs).elim
      · exact hsC ε _ (hNN _ _ hs ht)
  have hMulMem8 : ∀ s t, g s * J = J * g s → g t * J = -(J * g t) →
      g (s * t) * J = -(J * g (s * t)) := by
    intro s t hs ht
    obtain ⟨ε, -, h⟩ := hmul s t
    rw [h]
    exact hsN ε _ (hScaled _ _ hs ht)
  have hAntiMulComm : ∀ s t, g s * J = -(J * g s) → g t * J = J * g t →
      g (s * t) * J = -(J * g (s * t)) := by
    intro s t hs ht
    obtain ⟨ε, -, h⟩ := hmul s t
    rw [h]
    exact hsN ε _ (hConeValue _ _ hs ht)
  have h1 : g 1 * J = J * g 1 := by
    have h := hMul12 1 1 Iff.rfl
    rwa [one_mul] at h
  have hinv : ∀ s, g s⁻¹ * J = J * g s⁻¹ ↔ g s * J = J * g s := by
    intro s
    constructor
    · intro h
      rcases hn s with hs | hs
      · exact hs
      · have h' := hMulMem8 s⁻¹ s h hs
        rw [inv_mul_cancel] at h'
        exact (hex 1 h1 h').elim
    · intro h
      rcases hn s⁻¹ with hs | hs
      · exact hs
      · have h' := hAntiMulComm s⁻¹ s hs h
        rw [inv_mul_cancel] at h'
        exact (hex 1 h1 h').elim
  let K : Subgroup Γ :=
    { carrier := {s | g s * J = J * g s}
      mul_mem' := fun {s t} hs ht => hMul12 s t (iff_of_true hs ht)
      one_mem' := h1
      inv_mem' := fun {s} hs => (hinv s).mpr hs }
  refine ⟨K, ?_, fun s hs => hs⟩
  by_cases imported_bound_spec : ∀ s, g s * J = J * g s
  · rw [show K = ⊤ from eq_top_iff.mpr fun s _ => imported_bound_spec s, Subgroup.index_top]
    norm_num
  push Not at imported_bound_spec
  obtain ⟨x, hx⟩ := imported_bound_spec
  have hsurj : Function.Surjective fun c : Bool => cond c (x : Γ ⧸ K) ((1 : Γ) : Γ ⧸ K) := by
    intro q
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
    by_cases hy : g y * J = J * g y
    · refine ⟨false, QuotientGroup.eq.mpr ?_⟩
      show g (1⁻¹ * y) * J = J * g (1⁻¹ * y)
      rw [inv_one, one_mul]
      exact hy
    · refine ⟨true, QuotientGroup.eq.mpr ?_⟩
      exact hMul12 _ _ (iff_of_false (fun h => hx ((hinv x).mp h)) hy)
  rw [Subgroup.index_eq_card]
  calc Nat.card (Γ ⧸ K) ≤ Nat.card Bool := Nat.card_le_card_of_surjective _ hsurj
    _ = 2 := by simp

private theorem intertwiner_respects_frame_j_up_to_sign {B : ℕ → ℕ} (hB : stableCyclicTorsionBound B) (f : Frame W p L)
    (hΔ : W.Δ ≠ 0) (hj : jInv2 W ≠ 0) (hj' : jInv2 W ≠ 1728) (hExpFactor : NoComplexMultiplication W) {d : ℕ}
    (hd : finrank ℚ F ≤ d) (hp : 1000 ≤ p) (hMonic : 1000 * B (60 * d ^ 2) < p) (a b : F →+* L)
    {Y : Matrix (Fin 2) (Fin 2) (ZMod p)} (hY : Y.det ≠ 0)
    (hrel : ∀ s ∈ embeddingPairStabilizer a b, ∃ k : ZMod p, f.S s b * Y = k • (Y * f.S s a)) :
    Y * f.J a = f.J b * Y ∨ Y * f.J a = -(f.J b * Y) := by
  have := f.twoVarietyResultProof
  have hp2 : p ≠ 2 := by omega
  have hNondegB2 : IsUnit Y := (Matrix.isUnit_iff_isUnit_det Y).mpr (isUnit_iff_ne_zero.mpr hY)
  have hYPos : Y * Y⁻¹ = 1 := Matrix.mul_nonsing_inv Y (isUnit_iff_ne_zero.mpr hY)
  have hDetNe18 : (f.J b).det = (f.J a).det := by
    obtain ⟨s₀, rfl⟩ := exists_galois_comp_eq a b
    exact frame_j_det_galois_invariant f s₀ a
  have hIndexJ : ∀ c, (f.J c).det ≠ 0 := fun c => by simpa using (f.height_radical_prime_bounds_hold c).2 0
  have hConjDet : (Y⁻¹ * f.J b * Y).det = (f.J a).det := by rw [Matrix.det_conj' hNondegB2, hDetNe18]
  have hConjAnisotropic : IsAnisotropicTraceless (Y⁻¹ * f.J b * Y) := by
    refine ⟨?_, fun x => ?_⟩
    · rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hYPos, Matrix.one_mul]
      exact (f.height_radical_prime_bounds_hold b).1
    · rw [Matrix.det_conj' hNondegB2]
      exact (f.height_radical_prime_bounds_hold b).2 x
  have hG : ∀ s : embeddingPairStabilizer a b, (s : L →+* L).comp a = a ∧ (s : L →+* L).comp b = b :=
    fun s => mem_embedding_pair_stabilizer_iff.mp s.2
  have hmul : ∀ s t : embeddingPairStabilizer a b, ∃ ε : ZMod p, (ε = 1 ∨ ε = -1) ∧
      f.S ↑(s * t) a = ε • (f.S s a * f.S t a) := by
    intro s t
    obtain ⟨ε, hε, h⟩ := frame_mul_eq_up_to_sign f hj hj' hp s t a
    rw [(hG t).1] at h
    exact ⟨ε, hε, h⟩
  obtain ⟨K₁, hK₁, hCommFirst⟩ := exists_commuting_subgroup_index_le_two hp2 (fun s : embeddingPairStabilizer a b => f.S s a)
    (f.J a) (hIndexJ a) (fun s => frame_s_det_ne_zero f s a) hmul fun s => by
      have h := f.semilinear s a
      rwa [(hG s).1] at h
  obtain ⟨K₂, hK₂, hCommSecond⟩ := exists_commuting_subgroup_index_le_two hp2 (fun s : embeddingPairStabilizer a b => f.S s a)
    (Y⁻¹ * f.J b * Y) (hConjDet ▸ hIndexJ a) (fun s => frame_s_det_ne_zero f s a) hmul fun s => by
      obtain ⟨k, hk⟩ := hrel s s.2
      have h := f.semilinear s b
      rw [(hG s).2] at h
      exact intertwiner_conjugates_signed_commute (frame_s_det_ne_zero f s b) hY hk h
  have hIntegralInv2 : ((K₁ ⊓ K₂).map (embeddingPairStabilizer a b).subtype).index ≤ 4 * d ^ 2 := by
    rw [Subgroup.index_map_subtype]
    calc (K₁ ⊓ K₂).index * (embeddingPairStabilizer a b).index ≤ (2 * 2) * d ^ 2 :=
          Nat.mul_le_mul (Subgroup.index_inf_le.trans (Nat.mul_le_mul hK₁ hK₂))
            (embedding_pair_stabilizer_index_le a b hd)
      _ = 4 * d ^ 2 := by norm_num
  have hdeg : finrank ℚ (IntermediateField.fixedField ((K₁ ⊓ K₂).map (embeddingPairStabilizer a b).subtype)) ≤
      60 * d ^ 2 := by
    rw [fixed_field_finrank_eq_index]
    omega
  by_cases hFourK : ∀ s ∈ (K₁ ⊓ K₂).map (embeddingPairStabilizer a b).subtype, IsScalarMatrix (f.S s a)
  · exfalso
    have h := prime_le_bound_of_scalar_subgroup hB f hΔ hj hj' hExpFactor hp a _
      (fun s hs => ⟨(mem_embedding_pair_stabilizer_iff.mp (Subgroup.map_subtype_le _ hs)).1, hFourK s hs⟩) hdeg
    omega
  push Not at hFourK
  obtain ⟨_, hs, hns⟩ := hFourK
  obtain ⟨t, ⟨ht₁, ht₂⟩, rfl⟩ := Subgroup.mem_map.mp hs
  rcases eq_or_neg_of_common_centralizer hp2 (f.height_radical_prime_bounds_hold a) hConjAnisotropic hConjDet
      (hCommFirst t ht₁) (hCommSecond t ht₂)
    hns with h | h
  · left
    rw [← h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hYPos, Matrix.one_mul]
  · right
    rw [← neg_neg (f.J a), ← h, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hYPos,
      Matrix.one_mul]

theorem generator_intertwines_frame_j {B : ℕ → ℕ} (hB : stableCyclicTorsionBound B) (f : Frame W p L) (hΔ : W.Δ ≠ 0)
    (hj : jInv2 W ≠ 0) (hj' : jInv2 W ≠ 1728) (hExpFactor : NoComplexMultiplication W) {d : ℕ} (hd : finrank ℚ F ≤ d)
    (hp : 1000 ≤ p) (hMonic : 1000 * B (60 * d ^ 2) < p) (a b : F →+* L) {X₀ : Matrix (Fin 2) (Fin 2) ℤ}
    (hXZero2 : IsMobiusTransform X₀ (f.τ a) (f.τ b)) (hgen : ∀ X, IsMobiusTransform X (f.τ a) (f.τ b) → ∃ k : ℤ, X = k • X₀)
    (hY : (X₀.map ((↑) : ℤ → ZMod p)).det ≠ 0) :
    X₀.map ((↑) : ℤ → ZMod p) * f.J a = f.J b * X₀.map ((↑) : ℤ → ZMod p) ∨ X₀.map ((↑) : ℤ → ZMod p) * f.J a =
        -(f.J b * X₀.map ((↑) : ℤ → ZMod p)) := by
  refine intertwiner_respects_frame_j_up_to_sign hB f hΔ hj hj' hExpFactor hd hp hMonic a b hY fun s hs => ?_
  obtain ⟨hsa, hsb⟩ := mem_embedding_pair_stabilizer_iff.mp hs
  have hX' : IsMobiusTransform X₀ (f.τ ((s : L →+* L).comp a)) (f.τ ((s : L →+* L).comp b)) := by
    rw [hsa, hsb]
    exact hXZero2
  obtain ⟨k, hk⟩ := galois_transport_compatible_matrix f hΔ hj hj' hp s a b hXZero2 (by rw [hsa, hsb]; exact hgen)
  exact ⟨k, hk⟩

end ArithmeticResults.DegreeTheory
