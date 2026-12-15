/- Reading edition
Counts cell and control assignments of a layered layout, bounds norms and variable ranges
of line weights, and combines these estimates to obtain controlled approximation and
near-integer multiplicity steps.
-/

module

public import P.Auxiliary.L.LaurentNormsAndHalfIdentityRank
public import P.Auxiliary.L.LayeredLayoutAndWirings

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.LayeredLineFamily
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Fintype (card)
noncomputable section
variable {𝓛 : LayeredLayout}

lemma card_cellAssignment : card 𝓛.CellAssignment = 2 ^ (card 𝓛.Cell2 * 2 ^ 𝓛.l * 2 ^ 𝓛.T) := by
  simp [pow_mul]

lemma card_controlAssignment : card 𝓛.ControlAssignment = 2 ^ ((𝓛.k₀ + card 𝓛.AuxIndex * 2 ^ (𝓛.l + 1)) * 2 ^ 𝓛.T) := by
  simp [pow_mul]

lemma normFromZero_leadingSpace_le {D degreeExponent2 : ℕ} {E : (𝓛.GateInput → F) → LaurentPoly} (hE : ∀ z,
    norm2 D (E z) ≤ 2 ^ degreeExponent2) (x : BinaryVector 𝓛.T → 𝓛.LayerInputIndex → F) :
    norm2 D (𝓛.leadingCoefficientSpace (prodGates E) x) ≤ 2 ^ (card 𝓛.BlockIndex * (card 𝓛.BoxRow * 2 ^ (𝓛.l +
        1) + degreeExponent2) * 2 ^ 𝓛.T) := by
  have hc : card (BinaryVector 𝓛.T → (𝓛.BlockIndex × 𝓛.BoxRow) × BinaryVector (𝓛.l + 1) → F) ≤
      2 ^ (card 𝓛.BlockIndex * card 𝓛.BoxRow * 2 ^ (𝓛.l + 1) * 2 ^ 𝓛.T) := by simp [pow_mul]
  refine norm_pow_two_mono (norm_sum_le_pow_two hc fun sl => norm_mul_le_pow_add (a := 0) (norm_sign_le_pow_two (IsSign.indicator2 _))
    (norm_mul_le_pow_add (a := 0) (norm_sign_le_pow_two (IsSign.indicator2 _))
      (norm_prod_le_pow_two fun g => norm_prod_le_pow_two fun j => hE _))) (le_of_eq ?_)
  simp only [Fintype.card_pi, ZMod.card, prod_const, card_univ, Fintype.card_fin]
  ring

lemma varsInRange_leadingSpace {i : ℕ} {E : (𝓛.GateInput → F) → LaurentPoly} (hE : ∀ z, VarsInRange 0 i (E z))
    (x : BinaryVector 𝓛.T → 𝓛.LayerInputIndex → F) :
    VarsInRange 0 i (𝓛.leadingCoefficientSpace (prodGates E) x) :=
  VarsInRange.sum2 fun _ _ => (IsSign.indicator2 _).f670928.mul ((IsSign.indicator2 _).f670928.mul
      (VarsInRange.abelianProd fun _ _ => VarsInRange.abelianProd fun _ _ => hE _))

abbrev LayerKernel (𝓛 : LayeredLayout) :=
  Fin (𝓛.H + 1) → (BinaryVector 𝓛.T → 𝓛.LayerInputIndex → F) → (BinaryVector 𝓛.T → 𝓛.RestIndex → F) →
      (BinaryVector 𝓛.T → 𝓛.RestIndex → F) → LaurentPoly

variable {x : ℕ} (P : WiringFamily 𝓛 x) (w : BinaryVector 𝓛.T × Fin 𝓛.layoutScale → LatticeExpression (𝓛.l + 1)) (h : ℕ)

def firstLineWeight (γ : 𝓛.ControlAssignment) (x s : 𝓛.CellAssignment) : LaurentPoly := zeroVarMonomial h *
    (indicator2 (P.good fun g k => γ g (.inl k)) *
  ((P.exists_routing fun g k => γ g (.inl k)).outputConstraint γ w * (P.exists_routing fun g k =>
      γ g (.inl k)).routingConstraint 0 γ x s))
def secondLineWeight (γ : 𝓛.ControlAssignment) (x s : 𝓛.CellAssignment) : LaurentPoly := (P.exists_routing fun g k =>
    γ g (.inl k)).routingConstraint 1 γ x s

lemma scaled_tripleForm_eq_lineFamily (squareSlot : LayerKernel 𝓛) (xl rightPoint : 𝓛.CellAssignment) :
    zeroVarMonomial h * P.tripleForm w squareSlot xl rightPoint =
    joinedRays 𝓛.splitCellAssignment (firstLineWeight P w h) (secondLineWeight P) (fun c z =>
        squareSlot c ((P.exists_routing fun g k => z.1 g (.inl k)).layerInput c z)) xl rightPoint :=
  mul_line_family ..

lemma isSign_secondLineWeight (γ : 𝓛.ControlAssignment) (x s : 𝓛.CellAssignment) : IsSign (secondLineWeight P γ x s) :=
    IsSign.indicator2 _

lemma varsInRange_firstLineWeight {i : ℕ} (hi : 1 ≤ i) (γ : 𝓛.ControlAssignment) (x s : 𝓛.CellAssignment) :
    VarsInRange 0 i (firstLineWeight P w h γ x s) :=
  ((vars_in_range_zero_monomial h).mono le_rfl hi).mul ((IsSign.indicator2 _).mul ((IsSign.indicator2 _).mul
      (IsSign.indicator2 _))).f670928

lemma normFromZero_firstLineWeight_le {D m : ℕ} (hD : 0 < D) (hm : h / D + 1 ≤ m) (γ : 𝓛.ControlAssignment) (x s : 𝓛.CellAssignment) :
    norm2 D (firstLineWeight P w h γ x s) ≤ 2 ^ m :=
  norm_mul_sign_le_pow_two (norm_pow_two_mono (norm_zero_monomial_le hD h) hm) ((IsSign.indicator2 _).mul
      ((IsSign.indicator2 _).mul (IsSign.indicator2 _)))

variable {Frame2 : Frame} {i k c m g r : ℕ} {squareSlot rightSlot : LayerKernel 𝓛}

lemma controlledApprox_lineFamily (H : ∀ j, kernelApprox Frame2 h (i + j.1 * k) k c (squareSlot j) (rightSlot j))
    (hi : 1 ≤ i) (hr : i + (𝓛.H + 1) * k ≤ r)
    (e : ∀ j z a b, VarsInRange 0 i (squareSlot j z a b)) (e' : ∀ j z a b, VarsInRange 0 (i + j.1 * k + k) (rightSlot j z a b))
    (n : ∀ j z a b, norm2 Frame2.D (squareSlot j z a b) ≤ 2 ^ m) (n' : ∀ j z a b, norm2 Frame2.D (rightSlot j z a b) ≤ 2 ^ m)
    (hm : h / Frame2.D + 1 ≤ m) (hΓ : card 𝓛.ControlAssignment ≤ 2 ^ g) (hS : card 𝓛.CellAssignment ≤ 2 ^ g)
        (hc : (𝓛.H + 3) * (g + m) ≤ c) :
    IsCompatible2 Frame2.s h ((𝓛.H + 1) * k) (((𝓛.H + 1) * k : ℕ) * (Frame2.ρ h r * card 𝓛.ControlAssignment *
        card 𝓛.CellAssignment / 2 ^ Frame2.Δ))
      (fun xl rightPoint => frameEval Frame2.H i (zeroVarMonomial h * P.tripleForm w squareSlot xl rightPoint))
      fun xl rightPoint => frameEval Frame2.H (i + (𝓛.H + 1) * k) (zeroVarMonomial h * P.tripleForm w rightSlot xl rightPoint) := by
  simp only [scaled_tripleForm_eq_lineFamily]
  obtain ⟨witness, d1, d2⟩ := controlled_approx_line_family 𝓛.splitCellAssignment (firstLineWeight P w h) (secondLineWeight P) _ _
    (fun j => kernel_approx_reindex (H j) fun z : 𝓛.ControlAssignment × 𝓛.ColumnAssignment × 𝓛.ColumnAssignment =>
        (P.exists_routing fun g k => z.1 g (.inl k)).layerInput j z)
    (varsInRange_firstLineWeight P w h hi) (fun _ _ _ => (isSign_secondLineWeight ..).f670928) (fun _ _ _ _ => e _ _ _ _)
    (fun _ _ _ _ => (e' _ _ _ _).mono le_rfl (le_of_eq (by ring))) (normFromZero_firstLineWeight_le P w h Frame2.D_pos hm)
    (fun _ _ _ => norm_sign_le_pow_two (isSign_secondLineWeight ..)) (fun _ _ _ _ => n _ _ _ _) (fun _ _ _ _ => n' _ _ _ _) hΓ hS hc
  refine ⟨witness, d1.trans ?_, d2⟩
  rw [← mul_div_assoc, ← mul_assoc, ← mul_assoc, Nat.cast_mul]
  gcongr
  exact rho_mono Frame2 h hr

lemma multiplicity_near_integer_step (hi : 1 ≤ i) (e : ∀ j z a b, VarsInRange 0 i (squareSlot j z a b)) (n :
    ∀ j z a b, norm2 Frame2.D (squareSlot j z a b) ≤ 2 ^ m)
    (hm : h / Frame2.D + 1 ≤ m) (hΓ : card 𝓛.ControlAssignment ≤ 2 ^ g) (hS : card 𝓛.CellAssignment ≤ 2 ^ g)
    (hc : (𝓛.H + 3) * (g + m) + Frame2.s ≤ Frame2.H i) (xl rightPoint : 𝓛.CellAssignment) :
    IsNearInteger (1 / 2 ^ Frame2.s) (frameEval Frame2.H i (zeroVarMonomial h * P.tripleForm w squareSlot xl rightPoint))
      (frameEval Frame2.H (i + 1) (zeroVarMonomial h * P.tripleForm w squareSlot xl rightPoint)) := by
  rw [scaled_tripleForm_eq_lineFamily]
  exact trunc ((vars_in_range_line_family _ (varsInRange_firstLineWeight P w h hi) (fun _ _ _ =>
      (isSign_secondLineWeight ..).f670928) (fun _ _ _ _ => e _ _ _ _)
    xl rightPoint).mono le_rfl i.le_succ) (norm_line_family_le _ (normFromZero_firstLineWeight_le P w h Frame2.D_pos hm)
    (fun _ _ _ => norm_sign_le_pow_two (isSign_secondLineWeight ..)) (fun _ _ _ _ => n _ _ _ _) hΓ hS xl rightPoint) hc

end
end AuxiliaryTheory.SignedSumProduct.LayeredLineFamily
