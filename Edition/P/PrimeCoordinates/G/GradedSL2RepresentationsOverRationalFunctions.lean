/- Reading edition
Extends a graded SL2 representation, polynomial in unipotent and torus parameters, to
rational function coefficients and shows the extension respects specialization at points
where all matrix entries are regular.
-/

module

public import P.PrimeCoordinates.S.SL2PresentationByUnipotents
import P.PrimeCoordinates.P.ProjectiveRationalFunctionValuationRings
import P.PrimeCoordinates.P.PolynomialSLTwoRepresentationExtension

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open Matrix TensorProduct
variable {K : Type} [Field K] {W : Type} [AddCommGroup W] [Module K W]
structure GradedSLTwoRepresentation (K W : Type) [Field K] [AddCommGroup W] [Module K W] (n : ℕ) where
  π : ℤ → Module.End K W
  U : ℕ → Module.End K W
  V : ℕ → Module.End K W
  ρ : SpecialLinearGroup (Fin 2) K →* (Module.End K W)ˣ
  rho_lower_unipotent : ∀ α, (ρ (lowerUnipotent α)).1 = ∑ l ∈ Finset.range (2 * n + 1), α ^ l • U l
  rho_upper_unipotent : ∀ β, (ρ (upperUnipotent β)).1 = ∑ l ∈ Finset.range (2 * n + 1), β ^ l • V l
  rho_diagonal_torus : ∀ t : Kˣ, (ρ (diagonalTorus t)).1 = ∑ i ∈ Finset.Ico (-(n : ℤ)) n, (t : K) ^ (-2 * i - 1) • π i
def RegularAt3 (s : OnePoint K) (r : RatFunc K) : Prop :=
  s.elim (r.intDegree ≤ 0) fun c => r.denom.eval c ≠ 0
def regularTensorSubmodule (s : OnePoint K) (S : Submodule K W) : Submodule K (RatFunc K ⊗[K] W) :=
  Submodule.span K {w | ∃ r x, RegularAt3 s r ∧ x ∈ S ∧ w = r ⊗ₜ x}
def SpecializesTo (c : K) (w : RatFunc K ⊗[K] W) (x : W) : Prop :=
  ∃ w' ∈ regularTensorSubmodule (c : OnePoint K) (⊤ : Submodule K W), w = 1 ⊗ₜ x + (RatFunc.X - RatFunc.C c) • w'
private theorem regular_at_iff_mem {s : OnePoint K} {r : RatFunc K} :
    RegularAt3 s r ↔ r ∈ RegularElements.reg2 s :=
  RegularElements.mem_reg_iff.symm
private theorem tmul_mem_regular_tensor {s : OnePoint K} {S : Submodule K W} {r : RatFunc K} {x : W}
    (hr : r ∈ RegularElements.reg2 s) (hx : x ∈ S) : r ⊗ₜ x ∈ regularTensorSubmodule s S :=
  Submodule.subset_span ⟨r, x, regular_at_iff_mem.2 hr, hx, rfl⟩
private theorem contraction_mem_regular {s : OnePoint K} {S : Submodule K W} (f : Module.Dual K W)
    {w : RatFunc K ⊗[K] W} (hw : w ∈ regularTensorSubmodule s S) :
    RegularElements.cycleContraction (RatFunc K) f w ∈ RegularElements.reg2 s := by
  induction hw using Submodule.span_induction with
  | mem w h =>
    obtain ⟨r, x, hr, -, rfl⟩ := h
    rw [RegularElements.contract_tmul]
    exact RegularElements.smul_mem_reg _ (regular_at_iff_mem.1 hr)
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ h h' => rw [map_add]; exact add_mem h h'
  | smul a _ _ h => rw [LinearMap.map_smul_of_tower]; exact RegularElements.smul_mem_reg a h
theorem SpecializesTo.unique2 {c : K} {w : RatFunc K ⊗[K] W} {x x' : W} (h : SpecializesTo c w x)
    (h' : SpecializesTo c w x') : x = x' := by
  obtain ⟨v, hWitness, rfl⟩ := h
  obtain ⟨v', hv', e⟩ := h'
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K]
  intro f
  have e := congrArg (RegularElements.cycleContraction (RatFunc K) f) e
  simp only [map_add, map_smul, RegularElements.contract_tmul, smul_eq_mul,
    RatFunc.smul_eq_C_mul, mul_one] at e
  refine RegularElements.const_eq_zero_of_eq_linear_mul (sub_mem (contraction_mem_regular f hv') (contraction_mem_regular f hWitness)) ?_
  rw [map_sub, map_sub]; linear_combination e
def GradedSLTwoRepresentation.BoundedTensorSublattice {n : ℕ} (R : GradedSLTwoRepresentation K W n) (S : Submodule K W) : Prop :=
  ∀ l, (∀ x ∈ S, R.U l x ∈ S) ∧ ∀ x ∈ S, R.V l x ∈ S
private theorem smul_base_change_mem_regular_tensor {s : OnePoint K} {S : Submodule K W} {r : RatFunc K}
    (hr : r ∈ RegularElements.reg2 s) {T : Module.End K W} (hT : ∀ x ∈ S, T x ∈ S)
    {w : RatFunc K ⊗[K] W} (hw : w ∈ regularTensorSubmodule s S) : r • T.baseChange (RatFunc K) w ∈ regularTensorSubmodule s S := by
  induction hw using Submodule.span_induction with
  | mem w h =>
    obtain ⟨r', x, hr', hx, rfl⟩ := h
    rw [LinearMap.baseChange_tmul, TensorProduct.smul_tmul', smul_eq_mul]
    exact tmul_mem_regular_tensor (mul_mem hr (regular_at_iff_mem.1 hr')) (hT x hx)
  | zero => simp
  | add _ _ _ _ h h' => rw [map_add, smul_add]; exact add_mem h h'
  | smul a _ _ h => rw [LinearMap.map_smul_of_tower, smul_comm]; exact Submodule.smul_mem _ a h
private theorem polynomial_action_mem_regular_tensor {s : OnePoint K} {S : Submodule K W} {r : RatFunc K}
    (hr : r ∈ RegularElements.reg2 s) (N : ℕ) {T : ℕ → Module.End K W}
    (hT : ∀ l, ∀ x ∈ S, T l x ∈ S) {w : RatFunc K ⊗[K] W} (hw : w ∈ regularTensorSubmodule s S) :
    (∑ l ∈ Finset.range N, r ^ l • (T l).baseChange (RatFunc K)) w ∈ regularTensorSubmodule s S := by
  rw [LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun l _ => smul_base_change_mem_regular_tensor (pow_mem hr l) (hT l) hw
private theorem SpecializesTo.zero2 (c : K) : SpecializesTo c (0 : RatFunc K ⊗[K] W) 0 :=
  ⟨0, zero_mem _, by simp⟩
private theorem SpecializesTo.add {c : K} {w w' : RatFunc K ⊗[K] W} {x x' : W} (h : SpecializesTo c w x)
    (h' : SpecializesTo c w' x') : SpecializesTo c (w + w') (x + x') := by
  obtain ⟨v, hWitness, rfl⟩ := h
  obtain ⟨v', hv', rfl⟩ := h'
  exact ⟨v + v', add_mem hWitness hv', by rw [TensorProduct.tmul_add, smul_add]; abel⟩
private theorem SpecializesTo.smul_base_change {c : K} (r : RegularElements.reg2 (c : OnePoint K))
    (T : Module.End K W) {w : RatFunc K ⊗[K] W} {x : W} (h : SpecializesTo c w x) :
    SpecializesTo c (r.1 • T.baseChange (RatFunc K) w) (RegularElements.ev c r • T x) := by
  obtain ⟨v, hWitness, rfl⟩ := h
  obtain ⟨r', hr', hr⟩ := RegularElements.exists_taylor_decomposition r
  have key : r.1 ⊗ₜ[K] T x =
      1 ⊗ₜ (RegularElements.ev c r • T x) + (RatFunc.X - RatFunc.C c) • (r' ⊗ₜ T x) := by
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', RatFunc.smul_eq_C_mul, mul_one,
      TensorProduct.smul_tmul', smul_eq_mul, ← add_tmul, ← hr]
  refine ⟨r' ⊗ₜ T x + r.1 • T.baseChange (RatFunc K) v, add_mem
    (tmul_mem_regular_tensor hr' Submodule.mem_top)
    (smul_base_change_mem_regular_tensor r.2 (fun _ _ => Submodule.mem_top) hWitness), ?_⟩
  rw [map_add, map_smul, LinearMap.baseChange_tmul, smul_add, TensorProduct.smul_tmul',
    smul_eq_mul, mul_one, key, smul_comm r.1, smul_add, add_assoc]
private theorem SpecializesTo.polynomial_action {c : K} (r : RegularElements.reg2 (c : OnePoint K)) (N : ℕ)
    (T : ℕ → Module.End K W) {w : RatFunc K ⊗[K] W} {x : W} (h : SpecializesTo c w x) :
    SpecializesTo c ((∑ l ∈ Finset.range N, r.1 ^ l • (T l).baseChange (RatFunc K)) w)
      ((∑ l ∈ Finset.range N, RegularElements.ev c r ^ l • T l) x) := by
  induction N with
  | zero => simpa using SpecializesTo.zero2 (W := W) c
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, LinearMap.add_apply, LinearMap.add_apply]
    simpa [map_pow] using ih.add (h.smul_base_change (r ^ N) (T N))
private theorem sl_two_induction_local_ring {A : Type} [CommRing A] [IsLocalRing A]
    {p : SpecialLinearGroup (Fin 2) A → Prop} (hl : ∀ a, p (lowerUnipotent a)) (hu : ∀ a, p (upperUnipotent a))
    (hm : ∀ g h, p g → p h → p (g * h)) (g : SpecialLinearGroup (Fin 2) A) : p g := by
  have h0 : lowerUnipotent (0 : A) = 1 :=
    RegularElements.sl2_ext_of_matrix (by simp [RegularElements.lowerUnipotent_coe, Matrix.one_fin_two])
  have hu0 : upperUnipotent (0 : A) = 1 :=
    RegularElements.sl2_ext_of_matrix (by simp [RegularElements.upperUnipotent_coe, Matrix.one_fin_two])
  have hg : g ∈ Subgroup.closure (Set.range (lowerUnipotent (A := A)) ∪ Set.range upperUnipotent) := by
    rw [closure_unipotents_eq_top]; exact Subgroup.mem_top g
  induction hg using Subgroup.closure_induction'' with
  | mem x hx => rcases hx with ⟨a, rfl⟩ | ⟨a, rfl⟩; exacts [hl a, hu a]
  | inv_mem x hx =>
    rcases hx with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · rw [inv_eq_of_mul_eq_one_right
        (by rw [← RegularElements.lowerUnipotent_add, add_neg_cancel, h0])]
      exact hl (-a)
    · rw [inv_eq_of_mul_eq_one_right
        (by rw [← RegularElements.upperUnipotent_add, add_neg_cancel, hu0])]
      exact hu (-a)
  | one => exact h0 ▸ hl 0
  | mul _ _ _ _ hx hy => exact hm _ _ hx hy
private theorem exists_lift_to_regular {s : OnePoint K} (g : SpecialLinearGroup (Fin 2) (RatFunc K))
    (hg : ∀ i j, RegularAt3 s (g i j)) :
    ∃ g' : SpecialLinearGroup (Fin 2) (RegularElements.reg2 s),
      SpecialLinearGroup.map (RegularElements.reg2 s).subtype g' = g := by
  let M : Matrix (Fin 2) (Fin 2) (RegularElements.reg2 s) :=
    fun i j => ⟨g i j, regular_at_iff_mem.1 (hg i j)⟩
  have hM : (RegularElements.reg2 s).subtype.mapMatrix M = g := Matrix.ext fun _ _ => rfl
  refine ⟨⟨M, Subtype.ext ?_⟩, RegularElements.sl2_ext_of_matrix hM⟩
  show (RegularElements.reg2 s).subtype M.det = 1
  rw [RingHom.map_det, hM, g.2]
private def GradedSLTwoRepresentation.rep {n : ℕ} (R : GradedSLTwoRepresentation K W n) :
    RegularElements.DegreeCompatible K (Module.End K W) where
  ρ := R.ρ
  u := ⟨2 * n + 1, R.U, fun a => R.ρ (lowerUnipotent a),
    fun a b => by rw [RegularElements.lowerUnipotent_add, map_mul], R.rho_lower_unipotent⟩
  v := ⟨2 * n + 1, R.V, fun a => R.ρ (upperUnipotent a),
    fun a b => by rw [RegularElements.upperUnipotent_add, map_mul], R.rho_upper_unipotent⟩
  lowerAction _ := rfl
  e_eq _ := rfl
private def baseChangeEndomorphism (F : Type) [Field F] [Algebra K F] :
    F ⊗[K] Module.End K W →ₐ[F] Module.End F (F ⊗[K] W) :=
  Algebra.TensorProduct.lift (Algebra.ofId F _) (Module.End.baseChangeHom K F W)
    fun _ _ => Algebra.commute_algebraMap_left _ _
private theorem unitCompatibility_tmul (F : Type) [Field F] [Algebra K F] (a : F) (T : Module.End K W) :
    baseChangeEndomorphism F (a ⊗ₜ T) = a • T.baseChange F := by simp only [baseChangeEndomorphism, Algebra.smul_def]; rfl
private theorem GradedSLTwoRepresentation.exists_scalar_extension [Infinite K] {n : ℕ} (R : GradedSLTwoRepresentation K W n) (F : Type)
    [Field F] [Algebra K F] :
    ∃ ϱ : SpecialLinearGroup (Fin 2) F →* (Module.End F (F ⊗[K] W))ˣ,
      (∀ g : SpecialLinearGroup (Fin 2) K,
        (ϱ (SpecialLinearGroup.map (algebraMap K F) g)).1 = (R.ρ g).1.baseChange F) ∧
      (∀ α, (ϱ (lowerUnipotent α)).1 = ∑ l ∈ Finset.range (2 * n + 1), α ^ l • (R.U l).baseChange F) ∧
      (∀ β, (ϱ (upperUnipotent β)).1 = ∑ l ∈ Finset.range (2 * n + 1), β ^ l • (R.V l).baseChange F) ∧
      ∀ t : Fˣ, (ϱ (diagonalTorus t)).1 =
        ∑ i ∈ Finset.Ico (-(n : ℤ)) n, (t : F) ^ (-2 * i - 1) • (R.π i).baseChange F := by
  obtain ⟨ϱ, hl, hu, hd, hc⟩ := (GradedSLTwoRepresentation.rep R).exists_graded_extension_with_bounds F
  refine ⟨(Units.map (baseChangeEndomorphism (K := K) (W := W) F : F ⊗[K] Module.End K W →* _)).comp ϱ,
    fun g => ?_, fun α => ?_, fun β => ?_, fun t => ?_⟩
  · simp [hc, unitCompatibility_tmul]; rfl
  · simp only [MonoidHom.comp_apply, Units.coe_map, hl, RegularElements.PolynomialOneParamFamily.scaleParameter_val,
      RegularElements.PolynomialOneParamFamily.tensorEval, MonoidHom.coe_coe, map_sum, unitCompatibility_tmul]; rfl
  · simp only [MonoidHom.comp_apply, Units.coe_map, hu, RegularElements.PolynomialOneParamFamily.scaleParameter_val,
      RegularElements.PolynomialOneParamFamily.tensorEval, MonoidHom.coe_coe, map_sum, unitCompatibility_tmul]; rfl
  · simp only [MonoidHom.comp_apply, Units.coe_map, hd, MonoidHom.coe_coe,
      (GradedSLTwoRepresentation.rep R).torusUnit_val_of_weights _ (fun i => -2 * i - 1) R.π R.rho_diagonal_torus t, map_sum, unitCompatibility_tmul,
      Units.val_zpow_eq_zpow_val]
theorem GradedSLTwoRepresentation.exists_graded_extension_with_bounds [Infinite K] {n : ℕ} (R : GradedSLTwoRepresentation K W n) :
    ∃ ϱ : SpecialLinearGroup (Fin 2) (RatFunc K) →*
        (Module.End (RatFunc K) (RatFunc K ⊗[K] W))ˣ,
      (∀ g : SpecialLinearGroup (Fin 2) K,
        (ϱ (SpecialLinearGroup.map (algebraMap K (RatFunc K)) g)).1 =
          (R.ρ g).1.baseChange (RatFunc K)) ∧
      (∀ β, (ϱ (upperUnipotent β)).1 =
        ∑ l ∈ Finset.range (2 * n + 1), β ^ l • (R.V l).baseChange (RatFunc K)) ∧
      (∀ t : (RatFunc K)ˣ, (ϱ (diagonalTorus t)).1 =
        ∑ i ∈ Finset.Ico (-(n : ℤ)) n,
          (t : RatFunc K) ^ (-2 * i - 1) • (R.π i).baseChange (RatFunc K)) ∧
      (∀ s (g : SpecialLinearGroup (Fin 2) (RatFunc K)), (∀ i j, RegularAt3 s (g i j)) →
        ∀ S, R.BoundedTensorSublattice S →
        ∀ w ∈ regularTensorSubmodule s S, (ϱ g).1 w ∈ regularTensorSubmodule s S) ∧
      ∀ (c : K) (g : SpecialLinearGroup (Fin 2) (RatFunc K))
        (g₀ : SpecialLinearGroup (Fin 2) K),
        (∀ i j, RegularAt3 (c : OnePoint K) (g i j) ∧
          g₀ i j = RatFunc.eval (RingHom.id K) c (g i j)) →
        ∀ w x, SpecializesTo c w x → SpecializesTo c ((ϱ g).1 w) ((R.ρ g₀).1 x) := by
  obtain ⟨ϱ, hc, hl, hu, hd⟩ := R.exists_scalar_extension (RatFunc K)
  refine ⟨ϱ, hc, hu, hd, fun s g hg S hS => ?_, fun c g g₀ hg => ?_⟩
  · obtain ⟨g', rfl⟩ := exists_lift_to_regular g hg
    clear hg
    induction g' using sl_two_induction_local_ring with
    | hl a =>
      intro w hw; rw [RegularElements.map_lowerUnipotent, hl]
      exact polynomial_action_mem_regular_tensor a.2 _ (fun l => (hS l).1) hw
    | hu a =>
      intro w hw; rw [RegularElements.map_upperUnipotent, hu]
      exact polynomial_action_mem_regular_tensor a.2 _ (fun l => (hS l).2) hw
    | hm g h hg hh =>
      intro w hw; rw [map_mul, map_mul, Units.val_mul, Module.End.mul_apply]; exact hg _ (hh w hw)
  · obtain ⟨g', rfl⟩ := exists_lift_to_regular g fun i j => (hg i j).1
    obtain rfl : g₀ = SpecialLinearGroup.map (RegularElements.ev c) g' :=
      RegularElements.sl2_ext_of_matrix (Matrix.ext fun i j => (hg i j).2)
    clear hg
    induction g' using sl_two_induction_local_ring with
    | hl a =>
      intro w x h; simp only [RegularElements.map_lowerUnipotent, hl, R.rho_lower_unipotent]; exact h.polynomial_action a _ _
    | hu a =>
      intro w x h; simp only [RegularElements.map_upperUnipotent, hu, R.rho_upper_unipotent]; exact h.polynomial_action a _ _
    | hm g h hg hh =>
      intro w x hw; simp only [map_mul, Units.val_mul, Module.End.mul_apply]
      exact hg _ _ (hh _ _ hw)
end AuxiliaryTheory.PrimeCoordinates
