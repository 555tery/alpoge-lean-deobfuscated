/- Reading edition
Quotients finitely indexed generated submodules by coordinate permutations and equips the
resulting classes with commutative direct-sum addition and a distributive renaming action.
-/

module

public import P.Auxiliary.S.SubmoduleBlockCalculusAndTau

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.GeneratedSubmoduleCone
open ArithmeticModel

structure AdmissibleData (A : ArithmeticModel) : Type 1 where
  ι : Type
  [fin : Fintype ι]
  S : A.M.Sub ι
  word : A.Generated S
attribute [instance] AdmissibleData.fin

variable {A : ArithmeticModel} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

instance (A : ArithmeticModel) : Setoid (AdmissibleData A) where
  r x y := ∃ e : x.ι ≃ y.ι, perm_matrix e x.S = y.S
  iseqv := {
    refl := fun x => ⟨.refl _, perm_matrix_refl _⟩
    symm := fun ⟨e, h⟩ => ⟨e.symm, by rw [← h, perm_matrix_trans, e.self_trans_symm, perm_matrix_refl]⟩
    trans := fun ⟨e, h⟩ ⟨f, h'⟩ => ⟨e.trans f, by rw [← perm_matrix_trans, h, h']⟩ }

def EquivariantBasisChanges (A : ArithmeticModel) : Type 1 := Quotient (inferInstance : Setoid (AdmissibleData A))

def weightLevelSet (S : A.M.Sub ι) (h : A.Generated S) : EquivariantBasisChanges A := Quotient.mk _ ⟨ι, S, h⟩

theorem weightLevelSet_eq_iff {S : A.M.Sub ι} {S' : A.M.Sub κ} {h h'} : weightLevelSet S h = weightLevelSet S' h' ↔
    ∃ e : ι ≃ κ, perm_matrix e S = S' :=
  Quotient.eq

theorem class_reindex (e : ι ≃ κ) {S : A.M.Sub ι} (h : A.Generated S) (h') : weightLevelSet (perm_matrix e S) h' = weightLevelSet S h :=
  (weightLevelSet_eq_iff.2 ⟨e, rfl⟩).symm

theorem class_eq_of_eventually_eq {S S' : A.M.Sub ι} (e : S = S') (h h') : weightLevelSet S h = weightLevelSet S' h' := by subst e; rfl

@[elab_as_elim]
theorem EquivariantBasisChanges.indicator2 {P : EquivariantBasisChanges A → Prop} (h : ∀ (ι : Type) [Fintype ι]
    (S : A.M.Sub ι) (h : A.Generated S), P (weightLevelSet S h))
    (a : EquivariantBasisChanges A) : P a := Quotient.ind (fun x => h x.ι x.S x.word) a

theorem directSum_respects_equiv ⦃x x' : AdmissibleData A⦄ (h : x ≈ x') ⦃y y' : AdmissibleData A⦄ (h' : y ≈ y') :
    (⟨_, blockSum2 x.S y.S, generated_direct_sum x.word y.word⟩ : AdmissibleData A) ≈ ⟨_, blockSum2 x'.S y'.S,
        generated_direct_sum x'.word y'.word⟩ := by
  obtain ⟨e, h⟩ := h
  obtain ⟨f, h'⟩ := h'
  exact ⟨e.sumCongr f, by rw [perm_matrix_sumCongr_directSum, h, h']⟩

instance : Add (EquivariantBasisChanges A) := ⟨Quotient.map₂ (fun x y => ⟨_, blockSum2 x.S y.S,
    generated_direct_sum x.word y.word⟩) directSum_respects_equiv⟩
instance : Zero (EquivariantBasisChanges A) := ⟨weightLevelSet (⊥ : A.M.Sub Empty) generated_bot⟩

theorem class_directSum {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : A.Generated S) (h' : A.Generated S') (h'') :
    weightLevelSet (blockSum2 S S') h'' = weightLevelSet S h + weightLevelSet S' h' := rfl

theorem EquivariantBasisChanges.add_comm2 (a b : EquivariantBasisChanges A) : a + b = b + a := by
  induction a using EquivariantBasisChanges.indicator2
  induction b using EquivariantBasisChanges.indicator2
  exact weightLevelSet_eq_iff.2 ⟨_, reindex_blockSum_comm _ _⟩

theorem EquivariantBasisChanges.add_assoc2 (a b c : EquivariantBasisChanges A) : a + b + c = a + (b + c) := by
  induction a using EquivariantBasisChanges.indicator2
  induction b using EquivariantBasisChanges.indicator2
  induction c using EquivariantBasisChanges.indicator2
  exact weightLevelSet_eq_iff.2 ⟨_, reindex_blockSum_assoc _ _ _⟩

theorem empty_class_add [IsEmpty ι] {S : A.M.Sub ι} (h : A.Generated S) (a : EquivariantBasisChanges A) : weightLevelSet S h + a = a := by
  induction a using EquivariantBasisChanges.indicator2
  exact weightLevelSet_eq_iff.2 ⟨_, reindex_empty_blockSum _ _⟩

instance : AddCommMonoid (EquivariantBasisChanges A) where
  add_assoc := EquivariantBasisChanges.add_assoc2
  add_comm := EquivariantBasisChanges.add_comm2
  zero_add := empty_class_add _
  add_zero a := (EquivariantBasisChanges.add_comm2 a 0).trans (empty_class_add _ a)
  nsmul := nsmulRec

theorem empty_class_eq_zero [IsEmpty ι] {S : A.M.Sub ι} (h : A.Generated S) : weightLevelSet S h = 0 :=
  (add_zero _).symm.trans (empty_class_add h 0)

theorem action_respects_equiv (g : finiteRenamingGroup CoordSlot) ⦃x y : AdmissibleData A⦄ (h : x ≈ y) :
    (⟨_, (A.act.hom g).app _ x.S, generated_action g x.word⟩ : AdmissibleData A) ≈ ⟨_, (A.act.hom g).app _ y.S,
        generated_action g y.word⟩ := by
  obtain ⟨e, h⟩ := h
  exact ⟨e, ((A.act.hom g).mapComm _ _).symm.trans (congrArg _ h)⟩

instance : SMul (finiteRenamingGroup CoordSlot) (EquivariantBasisChanges A) :=
  ⟨fun g => Quotient.map (fun x => ⟨_, (A.act.hom g).app _ x.S, generated_action g x.word⟩) (action_respects_equiv g)⟩

theorem smul_class (g : finiteRenamingGroup CoordSlot) {S : A.M.Sub ι} (h : A.Generated S) :
    g • weightLevelSet S h = weightLevelSet ((A.act.hom g).app ι S) (generated_action g h) := rfl

instance : MulAction (finiteRenamingGroup CoordSlot) (EquivariantBasisChanges A) where
  one_smul a := by
    induction a using EquivariantBasisChanges.indicator2
    exact class_eq_of_eventually_eq (A.act.one _ _) _ _
  mul_smul g h a := by
    induction a using EquivariantBasisChanges.indicator2
    exact class_eq_of_eventually_eq (A.act.mul g h _ _) _ _

theorem EquivariantBasisChanges.smul_add2 (g : finiteRenamingGroup CoordSlot) (a b : EquivariantBasisChanges A) :
    g • (a + b) = g • a + g • b := by
  induction a using EquivariantBasisChanges.indicator2
  induction b using EquivariantBasisChanges.indicator2
  exact class_eq_of_eventually_eq (app_blockSum _ _ _) _ _

end AuxiliaryTheory.GeneratedSubmoduleCone
