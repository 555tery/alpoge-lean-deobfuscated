/- Reading edition
Defines the rate predicate behind a valuation ν on rational tensors as the infimum of
certified rates, then proves monotonicity, additivity, tensor scaling, invariance under
asymptotic restriction, ν 1 = 1 and subadditivity.
-/

module

public import P.Auxiliary.W.WeightedTensorValuationDecompositionBounds

@[expose] public section

open Finset

namespace AuxiliaryTheory.TensorValuationBounds.ComparisonData
open TensorValuationExtension

variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] [Fintype Ω] (D : ComparisonData P Z Ω)
  {X : P → Type} {Y Y' Y'' : P ⊕ Z → Type} [∀ p, Fintype (X p)] [∀ v, Fintype (Y v)] [∀ v, Fintype (Y' v)]
  [∀ v, Fintype (Y'' v)]

def upperRate (U : (∀ v, Y v) → ℚ) (r : ℝ) : Prop :=
  ∃ (X : P → Type) (_ : ∀ p, Fintype (X p)) (B : (∀ p, X p) → ℚ) (Y' : P ⊕ Z → Type) (_ : ∀ v, Fintype (Y' v))
    (T : (∀ v, Y' v) → ℚ), Integral B ∧ B ≠ 0 ∧ AsympRestricts D.O (tensor2 (push Sum.inl B) U) T ∧
        D.HasIntegralDecomposition T (r * D.φ B)

variable {D} {U U' : (∀ v, Y v) → ℚ} {r r' : ℝ}

omit [∀ v, Fintype (Y v)] in
theorem upperRate.mono (h : D.upperRate U r) (hr : r ≤ r') : D.upperRate U r' :=
  let ⟨X, _, B, Y', _, T, hB, h0, hle, hT⟩ := h
  ⟨X, _, B, Y', _, T, hB, h0, hle, hT.mono (mul_le_mul_of_nonneg_right hr (D.phi_pos B).le)⟩

omit [∀ v, Fintype (Y v)] in
theorem upperRate.nonneg2 (h : D.upperRate U r) : 0 ≤ r :=
  let ⟨_, _, B, _, _, _, _, _, _, hT⟩ := h
  nonneg_of_mul_nonneg_left hT.nonneg2 (D.phi_pos B)

variable [Nonempty P]

theorem upperRate.upper_companion {W : (∀ v, Y' v) → ℚ} (h : D.upperRate U r) (hW : RatRestricts W U) : D.upperRate W r :=
  let ⟨X, _, B, Y', _, T, hB, h0, hle, hT⟩ := h
  ⟨X, _, B, Y', _, T, hB, h0, hle.ratRestricts_trans hT.curve_coordinates_integral_over_x ((RatRestricts.refl2 _).tensor2 hW), hT⟩

theorem exists_integral_equiv {V : Type} {A : V → Type} [Fintype V] [DecidableEq V] [Nonempty V]
    [∀ v, Fintype (A v)] (T : (∀ v, A v) → ℚ) : ∃ T' : (∀ v, A v) → ℚ, Integral T' ∧ RatRestricts T T' ∧ RatRestricts T' T := by
  obtain ⟨q, hq, hT⟩ := exists_integral_scaling T
  have := RatRestricts.smul (q : ℚ)⁻¹ ((q : ℚ) • T)
  rw [inv_smul_smul₀ (by exact_mod_cast hq.ne')] at this
  exact ⟨_, hT, this, RatRestricts.smul _ T⟩

theorem upperRate.self (U : (∀ v, Y v) → ℚ) : D.upperRate U (D.u U) := by
  obtain ⟨T, hT, h₁, h₂⟩ := exists_integral_equiv U
  refine ⟨fun _ => Unit, inferInstance, diagonalIndicator univ, Y, inferInstance, T, integral_diagonal _, diagonal_ne_zero _,
    AsympRestricts.of_ratRestricts hT (RatRestricts.trans ?_ h₁), (HasIntegralDecomposition.self hT).mono ?_⟩
  · exact RatRestricts.sub' (fun _ => Prod.snd) fun x => by simp [tensor2, push, diagonalIndicator]
  · rw [φ, D.F.scaleParameter]
    simpa using D.u_mono_of_ratRestricts h₂

theorem upperRate.add (h : D.upperRate U r) (h' : D.upperRate U' r') : D.upperRate (U + U') (r + r') := by
  rcases eq_or_ne U 0 with rfl | hU
  · simpa using h'.mono (le_add_of_nonneg_left h.nonneg2)
  rcases eq_or_ne U' 0 with rfl | hU'
  · simpa using h.mono (le_add_of_nonneg_right h'.nonneg2)
  obtain ⟨X, _, B, Y₁, _, T, hB, h0, hle, hT⟩ := h
  obtain ⟨X', _, B', Y₂, _, T', hB', hBSpec, hle', hT'⟩ := h'
  have hTNeZero : T ≠ 0 := fun e => tensor_ne_zero (push_ne_zero h0 _) hU (eq_zero_of_asympRestricts_zero (e ▸ hle))
  have hne' : T' ≠ 0 := fun e => tensor_ne_zero (push_ne_zero hBSpec _) hU' (eq_zero_of_asympRestricts_zero (e ▸ hle'))
  have p₁ := hT.tensor2 (hB'.push Sum.inl)
  have p₂ := hT'.tensor2 (hB.push Sum.inl)
  have l₁ : AsympRestricts D.O (tensor2 (push Sum.inl (tensor2 B B')) U) (tensor2 T (push Sum.inl B')) :=
    (hle.tensor2 _ (hB'.push _)).ratRestricts_trans p₁.curve_coordinates_integral_over_x <| RatRestricts.sub'
      (fun _ a => ((fun p => (a.1 p).1, a.2), fun p => (a.1 p).2)) fun x => mul_right_comm ..
  have l₂ : AsympRestricts D.O (tensor2 (push Sum.inl (tensor2 B B')) U') (tensor2 T' (push Sum.inl B)) :=
    (hle'.tensor2 _ (hB.push _)).ratRestricts_trans p₂.curve_coordinates_integral_over_x <| RatRestricts.sub'
      (fun _ a => ((fun p => (a.1 p).2, a.2), fun p => (a.1 p).1)) fun x => by simp only [tensor2, push]; ring
  obtain ⟨R, hR, hRSpec⟩ := p₁.asymp_restricts_add p₂ (tensor_ne_zero hTNeZero (push_ne_zero hBSpec _))
      (tensor_ne_zero hne' (push_ne_zero h0 _)) l₁ l₂
  refine ⟨_, inferInstance, tensor2 B B', _, inferInstance, R, hB.tensor2 hB', tensor_ne_zero h0 hBSpec, ?_, hRSpec.mono (le_of_eq ?_)⟩
  · rwa [show tensor2 (push Sum.inl (tensor2 B B')) (U + U') = _ + _ from funext fun _ => mul_add ..]
  · rw [D.u_push_inl_eq_phi h0, D.u_push_inl_eq_phi hBSpec, D.phi_tensor h0 hBSpec]
    ring

theorem upperRate.tensor_left (h : D.upperRate U r) (W : (∀ v, Y' v) → ℚ) : D.upperRate (tensor2 W U) (D.u W * r) := by
  obtain ⟨W', hW, h₁, h₂⟩ := exists_integral_equiv W
  obtain ⟨X, _, B, Y₁, _, T, hB, h0, hle, hT⟩ := h
  have p := hT.tensor2 hW
  refine upperRate.upper_companion (U := tensor2 W' U)
    ⟨X, inferInstance, B, _, _, _, hB, h0, (hle.tensor2 _ hW).ratRestricts_trans p.curve_coordinates_integral_over_x ?_,
        p.mono ?_⟩ (h₁.tensor2 (RatRestricts.refl2 U))
  · exact RatRestricts.sub' (fun _ a => ((a.1, a.2.2), a.2.1)) fun x => by simp only [tensor2]; ring
  · calc r * D.φ B * D.u W' ≤ r * D.φ B * D.u W := mul_le_mul_of_nonneg_left (D.u_mono_of_ratRestricts h₂) hT.nonneg2
      _ = _ := by ring

theorem upperRate.cancel_factor {T : (∀ p, X p) → ℚ} (h0 : T ≠ 0) (h : D.upperRate (tensor2 (push Sum.inl T) U) r) :
    D.upperRate U ((D.φ T)⁻¹ * r) := by
  obtain ⟨T', hT', h₁, h₂⟩ := exists_integral_equiv T
  obtain ⟨X', _, B, Y₁, _, R, hB, hB0, hle, hR⟩ := h.upper_companion ((h₂.push Sum.inl).tensor2 (RatRestricts.refl2 U))
  have hφ : D.φ T' = D.φ T := by rw [φ, φ, le_antisymm (D.F.upper_companion h₂ id) (D.F.upper_companion h₁ id)]
  refine ⟨_, inferInstance, tensor2 B T', Y₁, _, R, hB.tensor2 hT', tensor_ne_zero hB0 (h₁.ne_zero_of_ne_zero h0),
    hle.ratRestricts_trans hR.curve_coordinates_integral_over_x ?_, hR.mono (le_of_eq ?_)⟩
  · exact RatRestricts.sub' (fun _ a => (fun p => (a.1 p).1, fun p => (a.1 p).2, a.2)) fun x => mul_assoc ..
  · rw [D.phi_tensor hB0 (h₁.ne_zero_of_ne_zero h0), hφ]
    field_simp [(D.phi_pos T).ne']

theorem upperRate.of_asympRestricts {S : (∀ v, Y' v) → ℚ} {T : (∀ v, Y'' v) → ℚ} (hST : AsympRestricts D.O S T)
    (h : D.upperRate (tensor2 T U) r) :
    D.upperRate (tensor2 S U) r := by
  obtain ⟨U', hU', h₁, h₂⟩ := exists_integral_equiv U
  obtain ⟨X, _, B, Y₁, _, R, hB, h0, hle, hR⟩ := h.upper_companion ((RatRestricts.refl2 T).tensor2 h₂)
  refine upperRate.upper_companion (U := tensor2 S U') ⟨X, inferInstance, B, Y₁, _, R, hB, h0, ?_, hR⟩ ((RatRestricts.refl2 S).tensor2 h₁)
  have step := (hST.tensor2 _ ((hB.push Sum.inl).tensor2 hU')).trans hR.curve_coordinates_integral_over_x
      (hle.ratRestricts_trans hR.curve_coordinates_integral_over_x
    (RatRestricts.sub' (fun _ a => (a.2.1, a.1, a.2.2)) fun x => mul_left_comm ..))
  exact step.ratRestricts_trans hR.curve_coordinates_integral_over_x (RatRestricts.sub' (fun _ a => (a.2.1,
      a.1, a.2.2)) fun x => mul_left_comm ..)

theorem upperRate.one_le_height (h : D.upperRate (fun _ : P ⊕ Z → Unit => 1) r) : 1 ≤ r := by
  obtain ⟨X, _, B, Y₁, _, T, hB, h0, hle, hT⟩ := h
  have := hT.le h0 (hle.ratRestricts_trans hT.curve_coordinates_integral_over_x (RatRestricts.sub' (fun _ a =>
      (a, ())) fun x => (mul_one _).symm))
  exact (le_mul_iff_one_le_left (D.phi_pos B)).1 this

variable (D)

noncomputable def ν (U : TensorRestrictions.FiniteTensor ℚ (P ⊕ Z)) : ℝ := sInf {r | D.upperRate U.f r}

variable {D} {A A' : TensorRestrictions.FiniteTensor ℚ (P ⊕ Z)}

omit [Nonempty P] in
theorem nu_le_of_asympRestricts (h : D.upperRate A.f r) : D.ν A ≤ r := csInf_le ⟨0, fun _ h => upperRate.nonneg2 h⟩ h

theorem le_nu_of_forall (h : ∀ r', D.upperRate A.f r' → r ≤ r') : r ≤ D.ν A := le_csInf ⟨_, upperRate.self A.f⟩ h

theorem nu_le_mul_of_forall {c : ℝ} (hc : 0 < c) (h : ∀ r, D.upperRate A.f r → D.upperRate A'.f (c * r)) : D.ν A' ≤ c * D.ν A := by
  rw [← div_le_iff₀' hc]
  exact le_nu_of_forall fun r hr => (div_le_iff₀' hc).2 (nu_le_of_asympRestricts (h r hr))

theorem nu_subadditive_mono : TensorRestrictions.AsympRestriction D.ν where
  mono S T h := le_nu_of_forall fun _ hr => nu_le_of_asympRestricts (hr.upper_companion h)
  add X _ S T := by
    rw [← sub_le_iff_le_add]
    refine le_nu_of_forall fun r hr => ?_
    rw [sub_le_comm]
    exact le_nu_of_forall fun r' hr' => sub_le_iff_le_add'.2 (nu_le_of_asympRestricts (hr.add hr'))
  zero X _ := le_antisymm ((nu_le_of_asympRestricts (upperRate.self _)).trans_eq D.u_zero) (le_nu_of_forall fun _ h => h.nonneg2)

theorem nu_one : D.ν 1 = 1 := by
  refine le_antisymm ((nu_le_of_asympRestricts (upperRate.self _)).trans_eq ?_) (le_nu_of_forall fun _ h => h.one_le_height)
  have h1 : (fun _ : P ⊕ Z → Unit => (1 : ℚ)) ≠ 0 := fun e => one_ne_zero (congrFun e fun _ => ())
  exact (D.u_of_ne_zero h1).trans (by rw [firstMoment_one, zero_div, Real.exp_zero])

end AuxiliaryTheory.TensorValuationBounds.ComparisonData
