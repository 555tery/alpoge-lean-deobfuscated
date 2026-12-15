/- Reading edition
Defines elementary weighted inequalities on formal generators and uses their stability
under finite renamings to obtain an invariant solution extending to an additive
functional.
-/

module

public import P.Auxiliary.E.EntropyBoundsInTheGrothendieckGroup
public import P.Auxiliary.I.InvariantAdditiveMajorants
public import P.Auxiliary.F.FiniteRenamingsAndCoordinateCopies
public import P.AdditionalResults.S.SingleModuleReexportH

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.GeneratedSubmoduleCone
open ArithmeticModel

variable {A : ArithmeticModel}

abbrev scaleParameter (a : EquivariantBasisChanges A) : EquivariantBasisChanges A →₀ ℤ := Finsupp.single a 1

inductive ElementaryConstraint (A : ArithmeticModel) : (EquivariantBasisChanges A →₀ ℤ) → ℝ → Prop
  | neg (t : EquivariantBasisChanges A) : ElementaryConstraint A (-scaleParameter t) 0
  | step {U : A.M.Sub Unit} (hU : U ∈ A.basicSubs) :
      ElementaryConstraint A (scaleParameter (weightLevelSet U (generated_of_mem hU))) (-Real.binEntropy (FiniteRankModel.size2 U))
  | add (a b : EquivariantBasisChanges A) : ElementaryConstraint A (scaleParameter (a + b) - (scaleParameter a + scaleParameter b)) 0
  | sub (a b : EquivariantBasisChanges A) : ElementaryConstraint A (scaleParameter a + scaleParameter b - scaleParameter (a + b)) 0
  | commutant_bound_of_pow_sub {ι κ : Type} [Fintype ι] [Fintype κ] {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec)
      {S : A.M.Sub ι} (h : A.Generated S) : ElementaryConstraint A (scaleParameter (weightLevelSet
          (commutant_bound_of_pow_sub g S) (generated_map _ h)) - scaleParameter (weightLevelSet S h))
        (A.tau2 g S - FiniteRankModel.size2 S * Real.log (matrixHeight g) - logRowSupport g)
  | cut {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub (ι ⊕ κ)} (h : A.Generated S) :
      ElementaryConstraint A (scaleParameter (weightLevelSet (flat S) (generated_comap _ h)) + scaleParameter
          (weightLevelSet (sharp_inequalities_and_all_degrees S) (generated_map _ h)) - scaleParameter
          (weightLevelSet S h))
        (A.tau2 (projLeft ι κ) S - Fintype.card (ι ⊕ κ) * Real.log 2)

theorem act_mem_basicSubs (g : finiteRenamingGroup CoordSlot) {U : A.M.Sub Unit} (hU : U ∈ A.basicSubs) :
    (A.act.hom g).app Unit U ∈ A.basicSubs := by
  obtain ⟨x, a, hx, rfl⟩ := hU
  exact ⟨x.move g.1, a, hx.move g.2, A.act_filtration_step g x a hx⟩

def move (g : finiteRenamingGroup CoordSlot) : (EquivariantBasisChanges A →₀ ℤ) →+ (EquivariantBasisChanges A →₀ ℤ) :=
    Finsupp.mapDomain.addMonoidHom (g • ·)

theorem move_single (g : finiteRenamingGroup CoordSlot) (a : EquivariantBasisChanges A) : move g (scaleParameter a) =
    scaleParameter (g • a) := Finsupp.mapDomain_single

theorem ElementaryConstraint.move (g : finiteRenamingGroup CoordSlot) {c : EquivariantBasisChanges A →₀ ℤ} {γ :
    ℝ} (h : ElementaryConstraint A c γ) : ElementaryConstraint A (move g c) γ := by
  cases h with
  | neg t => simpa only [map_neg, move_single] using ElementaryConstraint.neg (g • t)
  | step hU => simpa only [move_single, smul_class, A.hActDim] using ElementaryConstraint.step (act_mem_basicSubs g hU)
  | add a b => simpa only [map_sub, map_add, move_single,
      EquivariantBasisChanges.smul_add2] using ElementaryConstraint.add (g • a) (g • b)
  | sub a b => simpa only [map_sub, map_add, move_single,
      EquivariantBasisChanges.smul_add2] using ElementaryConstraint.sub (g • a) (g • b)
  | commutant_bound_of_pow_sub hg h =>
    simpa only [map_sub, move_single, smul_class, SubmoduleModel.Hom.mapComm, tau_act,
        A.hActDim] using ElementaryConstraint.commutant_bound_of_pow_sub hg (generated_action g h)
  | cut h =>
    simpa only [map_sub, map_add, move_single, smul_class, SubmoduleModel.Hom.mapComm, SubmoduleModel.Hom.comapComm, tau_act]
      using ElementaryConstraint.cut (generated_action g h)

def ExcessPairs (A : ArithmeticModel) : Type 1 := {r : (EquivariantBasisChanges A →₀ ℤ) × ℝ // ElementaryConstraint A r.1 r.2}

instance : SMul (finiteRenamingGroup CoordSlot) (ExcessPairs A) := ⟨fun g r => ⟨(move g r.1.1, r.1.2), r.2.move g⟩⟩

theorem move_one (c : EquivariantBasisChanges A →₀ ℤ) : move 1 c = c := by
  simp only [move, one_smul]
  exact Finsupp.mapDomain_id

theorem move_mul (g h : finiteRenamingGroup CoordSlot) (c : EquivariantBasisChanges A →₀ ℤ) : move (g * h) c = move g (move h c) := by
  simp only [move, mul_smul]
  exact Finsupp.mapDomain_comp (f := (h • ·)) (g := (g • ·))

instance : MulAction (finiteRenamingGroup CoordSlot) (ExcessPairs A) where
  one_smul _ := Subtype.ext (Prod.ext (move_one _) rfl)
  mul_smul g h _ := Subtype.ext (Prod.ext (move_mul g h _) rfl)

def toGroundRelation : (EquivariantBasisChanges A →₀ ℤ) →+ GroundRelation A := (Finsupp.linearCombination ℤ inducedMap).toAddMonoidHom

theorem toGroundRelation_single (a : EquivariantBasisChanges A) : toGroundRelation (scaleParameter a) =
    inducedMap a := (Finsupp.linearCombination_single ℤ 1 a).trans (one_smul _ _)

theorem ElementaryConstraint.to_ground_constraint {c : EquivariantBasisChanges A →₀ ℤ} {γ : ℝ} (h :
    ElementaryConstraint A c γ) : HasExcessBound (toGroundRelation c) γ := by
  cases h with
  | neg t => simpa only [map_neg, toGroundRelation_single] using HasExcessBound.neg2 t
  | step hU => simpa only [toGroundRelation_single] using HasExcessBound.remove_basic_tensor (.exists_power_series_correction hU)
  | add a b => simpa only [map_sub, map_add, toGroundRelation_single, sub_self] using HasExcessBound.topPath
  | sub a b => simpa only [map_sub, map_add, toGroundRelation_single, sub_self] using HasExcessBound.topPath
  | commutant_bound_of_pow_sub hg h => simpa only [map_sub,
      toGroundRelation_single] using HasExcessBound.of_polynomialAction (.commutant_bound_of_pow_sub hg h)
  | cut h => simpa only [map_sub, map_add, toGroundRelation_single] using HasExcessBound.of_polynomialAction (.cut2 h)

def constraintCoeffs (r : ExcessPairs A) : EquivariantBasisChanges A →₀ ℤ := r.1.1

theorem weightedGeneratorSum_add (n n' : ExcessPairs A →₀ ℕ) : AdditiveSeparation.trivial_of_quartic_vanish
    constraintCoeffs (n + n') = AdditiveSeparation.trivial_of_quartic_vanish constraintCoeffs n +
    AdditiveSeparation.trivial_of_quartic_vanish constraintCoeffs n' :=
  Finsupp.sum_add_index' (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _

theorem weightedGeneratorSum_single (r : ExcessPairs A) (k : ℕ) : AdditiveSeparation.trivial_of_quartic_vanish
    constraintCoeffs (Finsupp.single r k) = k • constraintCoeffs r :=
  Finsupp.sum_single_index (zero_smul _ _)

theorem weighted_sum_ground_constraint (n : ExcessPairs A →₀ ℕ) : HasExcessBound (toGroundRelation
    (AdditiveSeparation.trivial_of_quartic_vanish constraintCoeffs n)) (n.sum fun r k => (k : ℝ) * r.1.2) := by
  induction n using Finsupp.induction_linear with
  | zero => simpa [AdditiveSeparation.trivial_of_quartic_vanish] using HasExcessBound.topPath
  | add n n' h h' =>
    rw [weightedGeneratorSum_add, map_add, Finsupp.sum_add_index' (by simp) (by simp [add_mul])]
    exact h.add h'
  | single r k =>
    rw [weightedGeneratorSum_single, map_nsmul, Finsupp.sum_single_index (by simp)]
    exact r.2.to_ground_constraint.shift_nsmul k

def IsGeneratedByConstraints (c : EquivariantBasisChanges A →₀ ℤ) : Prop :=
    ∃ n, AdditiveSeparation.trivial_of_quartic_vanish constraintCoeffs n = c

theorem ElementaryConstraint.is_generated {c : EquivariantBasisChanges A →₀ ℤ} {γ : ℝ} (h : ElementaryConstraint A c γ) :
    IsGeneratedByConstraints c :=
  ⟨Finsupp.single ⟨(c, γ), h⟩ 1, (weightedGeneratorSum_single _ _).trans (one_smul _ _)⟩

theorem IsGeneratedByConstraints.add {c c' : EquivariantBasisChanges A →₀ ℤ} (h : IsGeneratedByConstraints c)
    (h' : IsGeneratedByConstraints c') : IsGeneratedByConstraints (c + c') := by
  obtain ⟨n, rfl⟩ := h
  obtain ⟨n', rfl⟩ := h'
  exact ⟨n + n', weightedGeneratorSum_add n n'⟩

theorem single_is_generated (a : EquivariantBasisChanges A) : IsGeneratedByConstraints (scaleParameter a) := by
  induction a using EquivariantBasisChanges.indicator2 with | _ ι S h
  refine generated_induction (P := fun ι _ S => ∀ h : A.Generated S, IsGeneratedByConstraints (scaleParameter
      (weightLevelSet S h))) ?_ ?_ ?_ ?_ ?_ h h
  · exact fun U hU _ => (ElementaryConstraint.step hU).is_generated
  · intro ι κ _ _ S S' h h' ih ih' _
    have := (ElementaryConstraint.add (weightLevelSet S h) (weightLevelSet S' h')).is_generated.add ((ih h).add (ih' h'))
    rwa [sub_add_cancel] at this
  · intro ι κ _ _ e S h ih _
    rw [class_reindex e h]
    exact ih h
  · intro ι κ _ _ g S h hg ih _
    have := (ElementaryConstraint.commutant_bound_of_pow_sub hg h).is_generated.add (ih h)
    rwa [sub_add_cancel] at this
  · intro ι κ _ _ S h ih
    have := (ElementaryConstraint.cut h).is_generated.add (ih h)
    rw [sub_add_cancel] at this
    refine ⟨fun _ => ?_, fun _ => ?_⟩
    · have h₁ := this.add (ElementaryConstraint.neg (weightLevelSet (sharp_inequalities_and_all_degrees S)
        (generated_map _ h))).is_generated
      rwa [add_neg_cancel_right] at h₁
    · have h₁ := this.add (ElementaryConstraint.neg (weightLevelSet (flat S) (generated_comap _ h))).is_generated
      rwa [add_neg_cancel_comm] at h₁

theorem exists_jacobian_solution (A : ArithmeticModel) : ∃ f : EquivariantBasisChanges A →
    ℝ, (∀ (g : finiteRenamingGroup CoordSlot) a, f (g • a) = f a) ∧
    ∃ φ : (EquivariantBasisChanges A →₀ ℤ) →+ ℝ, (∀ a, φ (scaleParameter a) = f a) ∧ ∀ c γ, ElementaryConstraint A c γ → γ ≤ φ c := by
  obtain ⟨f, hf, hg⟩ := AdditiveSeparation.exists_invariant_majorant (G :=
      finiteRenamingGroup CoordSlot) finiteRenamingGroup.finite_closure_finset
    (constraintCoeffs (A := A)) (fun r => r.1.2)
    (fun g r b => Finsupp.mapDomain_apply_of_injective (MulAction.injective g) _ _) (fun _ _ => rfl)
    (fun n hn => HasExcessBound.nonpos_of_zero (A := A) (by simpa only [hn, map_zero] using weighted_sum_ground_constraint n))
    single_is_generated (fun b => (ElementaryConstraint.neg b).is_generated)
  refine ⟨f, hg, (Finsupp.linearCombination ℤ f).toAddMonoidHom, fun a => by simp, fun c γ h => ?_⟩
  simpa [Finsupp.linearCombination_apply, constraintCoeffs] using hf ⟨(c, γ), h⟩

end AuxiliaryTheory.GeneratedSubmoduleCone
