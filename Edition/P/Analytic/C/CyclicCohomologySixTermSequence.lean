/- Reading edition
Constructs connecting homomorphisms and proves a cyclic six-term exact sequence for the
two cohomology quotients of an equivariant short exact sequence.
-/

import Mathlib
import P.Analytic.C.CyclicTateCohomologyQuotient
import P.Analytic.C.CyclicCohomologyNormSumIdentities

namespace Deduction2

namespace RayNormReciprocity

namespace CyclicCohomology

variable {A : Type*} [AddCommGroup A]

private structure ShortExactSequenceWithOperators (X Y Z : Type*) [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] where
  f : X →+ Y
  g : Y →+ Z
  hf : Function.Injective f
  hg : Function.Surjective g
  hfg : Function.Exact f g
  PA : X →+ X
  QA : X →+ X
  PB : Y →+ Y
  QB : Y →+ Y
  PC : Z →+ Z
  QC : Z →+ Z
  fCommutesP : ∀ a, f (PA a) = PB (f a)
  fCommutesQ : ∀ a, f (QA a) = QB (f a)
  gCommutesP : ∀ b, g (PB b) = PC (g b)
  gCommutesQ : ∀ b, g (QB b) = QC (g b)
  left_mem2 : ∀ b, PB (QB b) = 0
  right_mem : ∀ b, QB (PB b) = 0

namespace ShortExactSequenceWithOperators

private def swap {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : ShortExactSequenceWithOperators X Y Z) : ShortExactSequenceWithOperators X Y Z where
  f := K.f
  g := K.g
  hf := K.hf
  hg := K.hg
  hfg := K.hfg
  PA := K.QA
  QA := K.PA
  PB := K.QB
  QB := K.PB
  PC := K.QC
  QC := K.PC
  fCommutesP := K.fCommutesQ
  fCommutesQ := K.fCommutesP
  gCommutesP := K.gCommutesQ
  gCommutesQ := K.gCommutesP
  left_mem2 := K.right_mem
  right_mem := K.left_mem2

private def leftKernelMap {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : ShortExactSequenceWithOperators X Y Z) : K.PA.ker →+ K.PB.ker :=
  AddMonoidHom.mk' (fun x => ⟨K.f (x : X), by
    rw [AddMonoidHom.mem_ker, ← K.fCommutesP, AddMonoidHom.mem_ker.mp x.2, map_zero]⟩)
    (fun x y => Subtype.ext (map_add K.f (x : X) y))

private def rightKernelMap {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : ShortExactSequenceWithOperators X Y Z) : K.PB.ker →+ K.PC.ker :=
  AddMonoidHom.mk' (fun x => ⟨K.g (x : Y), by
    rw [AddMonoidHom.mem_ker, ← K.gCommutesP, AddMonoidHom.mem_ker.mp x.2, map_zero]⟩)
    (fun x y => Subtype.ext (map_add K.g (x : Y) y))

private def inducedKernelQuotientMap {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : ShortExactSequenceWithOperators X Y Z) :
    (K.PA.ker ⧸ K.QA.range.addSubgroupOf K.PA.ker) →+
      (K.PB.ker ⧸ K.QB.range.addSubgroupOf K.PB.ker) :=
  QuotientAddGroup.map _ _ K.leftKernelMap (by
    intro x hx
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf]
    rw [AddSubgroup.mem_addSubgroupOf] at hx
    obtain ⟨a, ha⟩ := hx
    exact ⟨K.f a, by rw [← K.fCommutesQ, ha]; rfl⟩)

private def rightCohomologyMap {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : ShortExactSequenceWithOperators X Y Z) :
    (K.PB.ker ⧸ K.QB.range.addSubgroupOf K.PB.ker) →+
      (K.PC.ker ⧸ K.QC.range.addSubgroupOf K.PC.ker) :=
  QuotientAddGroup.map _ _ K.rightKernelMap (by
    intro x hx
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf]
    rw [AddSubgroup.mem_addSubgroupOf] at hx
    obtain ⟨a, ha⟩ := hx
    exact ⟨K.g a, by rw [← K.gCommutesQ, ha]; rfl⟩)

private theorem exists_lift_of_mem_kernel {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : ShortExactSequenceWithOperators X Y Z) (c : K.PC.ker) :
    ∃ p : X × Y, K.g p.2 = c ∧ K.f p.1 = K.PB p.2 := by
  obtain ⟨b, hb⟩ := K.hg c
  have h0 : K.g (K.PB b) = 0 := by rw [K.gCommutesP, hb, AddMonoidHom.mem_ker.mp c.2]
  obtain ⟨a, ha⟩ := (K.hfg (K.PB b)).mp h0
  exact ⟨(a, b), hb, ha⟩

private theorem lift_mem_second_kernel {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : ShortExactSequenceWithOperators X Y Z) (a : X) (b : Y) (h : K.f a = K.PB b) :
    a ∈ K.QA.ker := by
  rw [AddMonoidHom.mem_ker]
  apply K.hf
  rw [K.fCommutesQ, h, K.right_mem, map_zero]

private theorem lift_sub_mem_first_range {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : ShortExactSequenceWithOperators X Y Z) (a a' : X) (b b' : Y) (hb : K.g b = K.g b')
    (ha : K.f a = K.PB b) (ha' : K.f a' = K.PB b') : a - a' ∈ K.PA.range := by
  have h0 : K.g (b - b') = 0 := by rw [map_sub, hb, sub_self]
  obtain ⟨x, hx⟩ := (K.hfg (b - b')).mp h0
  refine ⟨x, K.hf ?_⟩
  rw [K.fCommutesP, hx, map_sub, map_sub, ha, ha']

private noncomputable def connectingClass {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : ShortExactSequenceWithOperators X Y Z) (c : K.PC.ker) :
    K.QA.ker ⧸ K.PA.range.addSubgroupOf K.QA.ker :=
  QuotientAddGroup.mk ⟨(Classical.choose (K.exists_lift_of_mem_kernel c)).1,
    K.lift_mem_second_kernel _ _ (Classical.choose_spec (K.exists_lift_of_mem_kernel c)).2⟩

private theorem connectingClass_eq_of_lift {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : ShortExactSequenceWithOperators X Y Z) (c : K.PC.ker) (a : X) (b : Y) (hb : K.g b = c)
    (ha : K.f a = K.PB b) :
    K.connectingClass c = QuotientAddGroup.mk ⟨a, K.lift_mem_second_kernel a b ha⟩ := by
  have hs := Classical.choose_spec (K.exists_lift_of_mem_kernel c)
  unfold connectingClass
  rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
  have := K.lift_sub_mem_first_range a _ b _ (hb.trans hs.1.symm) ha hs.2
  have e : (↑(-(⟨(Classical.choose (K.exists_lift_of_mem_kernel c)).1,
      K.lift_mem_second_kernel _ _ hs.2⟩ : K.QA.ker) + ⟨a, K.lift_mem_second_kernel a b ha⟩) : X) =
      a - (Classical.choose (K.exists_lift_of_mem_kernel c)).1 := by
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg]
    abel
  rw [e]
  exact this

private noncomputable def connectingKernelHom {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : ShortExactSequenceWithOperators X Y Z) :
    K.PC.ker →+ (K.QA.ker ⧸ K.PA.range.addSubgroupOf K.QA.ker) :=
  AddMonoidHom.mk' K.connectingClass (fun c c' => by
    have h1 := Classical.choose_spec (K.exists_lift_of_mem_kernel c)
    have h2 := Classical.choose_spec (K.exists_lift_of_mem_kernel c')
    rw [K.connectingClass_eq_of_lift (c + c') ((Classical.choose (K.exists_lift_of_mem_kernel c)).1 +
      (Classical.choose (K.exists_lift_of_mem_kernel c')).1)
      ((Classical.choose (K.exists_lift_of_mem_kernel c)).2 + (Classical.choose (K.exists_lift_of_mem_kernel c')).2)
      (by rw [map_add, h1.1, h2.1]; rfl) (by rw [map_add, map_add, h1.2, h2.2])]
    rfl)

private theorem connectingKernelHom_apply {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : ShortExactSequenceWithOperators X Y Z) (c : K.PC.ker) : K.connectingKernelHom c = K.connectingClass c := rfl

private noncomputable def delta {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : ShortExactSequenceWithOperators X Y Z) :
    (K.PC.ker ⧸ K.QC.range.addSubgroupOf K.PC.ker) →+
      (K.QA.ker ⧸ K.PA.range.addSubgroupOf K.QA.ker) :=
  QuotientAddGroup.lift _ K.connectingKernelHom (by
    intro c hc
    rw [AddSubgroup.mem_addSubgroupOf] at hc
    obtain ⟨c', hc'⟩ := hc
    obtain ⟨b', hb'⟩ := K.hg c'
    rw [AddMonoidHom.mem_ker, connectingKernelHom_apply,
      K.connectingClass_eq_of_lift c 0 (K.QB b') (by rw [K.gCommutesQ, hb', hc']) (by rw [map_zero, K.left_mem2])]
    rfl)


private theorem leftCohomologyMap_mk {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : ShortExactSequenceWithOperators X Y Z) (x : K.PA.ker) :
    K.inducedKernelQuotientMap (QuotientAddGroup.mk x) = QuotientAddGroup.mk (K.leftKernelMap x) := rfl

private theorem rightCohomologyMap_mk {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : ShortExactSequenceWithOperators X Y Z) (x : K.PB.ker) :
    K.rightCohomologyMap (QuotientAddGroup.mk x) = QuotientAddGroup.mk (K.rightKernelMap x) := rfl

private theorem delta_mk {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : ShortExactSequenceWithOperators X Y Z) (c : K.PC.ker) :
    K.delta (QuotientAddGroup.mk c) = K.connectingClass c := rfl

private theorem exact_left_right_cohomology {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : ShortExactSequenceWithOperators X Y Z) : Function.Exact K.inducedKernelQuotientMap K.rightCohomologyMap := by
  intro y
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
  constructor
  · intro h
    rw [rightCohomologyMap_mk, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h
    obtain ⟨c', hc'⟩ := h
    have hcEqGx : K.QC c' = K.g (x : Y) := hc'
    obtain ⟨b', hb'⟩ := K.hg c'
    have h0 : K.g ((x : Y) - K.QB b') = 0 := by rw [map_sub, K.gCommutesQ, hb', hcEqGx, sub_self]
    obtain ⟨a, ha⟩ := (K.hfg _).mp h0
    have hPa : K.PA a = 0 := K.hf (by
      rw [K.fCommutesP, ha, map_sub, K.left_mem2, AddMonoidHom.mem_ker.mp x.2, sub_zero, map_zero])
    refine ⟨QuotientAddGroup.mk ⟨a, hPa⟩, ?_⟩
    rw [leftCohomologyMap_mk, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
    refine ⟨b', ?_⟩
    show K.QB b' = -(K.f a) + (x : Y)
    rw [ha]
    abel
  · rintro ⟨z, hz⟩
    rw [← hz]
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective z
    rw [leftCohomologyMap_mk, rightCohomologyMap_mk, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    refine ⟨0, ?_⟩
    show K.QC 0 = K.g (K.f (a : X))
    rw [map_zero, (K.hfg (K.f (a : X))).mpr ⟨a, rfl⟩]

private theorem exact_right_cohomology_delta {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : ShortExactSequenceWithOperators X Y Z) : Function.Exact K.rightCohomologyMap K.delta := by
  intro y
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective y
  have hs := Classical.choose_spec (K.exists_lift_of_mem_kernel c)
  constructor
  · intro h
    rw [delta_mk, K.connectingClass_eq_of_lift c _ _ hs.1 hs.2, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_addSubgroupOf] at h
    obtain ⟨a'', ha''⟩ := h
    have haEqLift : K.PA a'' = (Classical.choose (K.exists_lift_of_mem_kernel c)).1 := ha''
    have hSubMemKer : (Classical.choose (K.exists_lift_of_mem_kernel c)).2 - K.f a'' ∈ K.PB.ker := by
      rw [AddMonoidHom.mem_ker, map_sub, ← K.fCommutesP, haEqLift, hs.2, sub_self]
    refine ⟨QuotientAddGroup.mk ⟨_, hSubMemKer⟩, ?_⟩
    rw [rightCohomologyMap_mk]
    congr 1
    apply Subtype.ext
    show K.g ((Classical.choose (K.exists_lift_of_mem_kernel c)).2 - K.f a'') = c
    rw [map_sub, hs.1, (K.hfg _).mpr ⟨a'', rfl⟩, sub_zero]
  · rintro ⟨z, hz⟩
    rw [← hz]
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective z
    rw [rightCohomologyMap_mk, delta_mk,
      K.connectingClass_eq_of_lift _ 0 (b : Y) rfl (by rw [map_zero, AddMonoidHom.mem_ker.mp b.2])]
    rfl

private theorem exact_delta_swap_left {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : ShortExactSequenceWithOperators X Y Z) : Function.Exact K.delta K.swap.inducedKernelQuotientMap := by
  intro y
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  constructor
  · intro h
    have h2 := (leftCohomologyMap_mk K.swap a).symm.trans h
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h2
    obtain ⟨b, hb⟩ := h2
    have hb' : K.f (a : X) = K.PB b := hb.symm
    have hc : K.g b ∈ K.PC.ker := by
      rw [AddMonoidHom.mem_ker, ← K.gCommutesP, ← hb', (K.hfg _).mpr ⟨_, rfl⟩]
    refine ⟨QuotientAddGroup.mk ⟨K.g b, hc⟩, ?_⟩
    rw [delta_mk, K.connectingClass_eq_of_lift _ (a : X) b rfl hb']
  · rintro ⟨z, hz⟩
    rw [← hz]
    obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective z
    have hs := Classical.choose_spec (K.exists_lift_of_mem_kernel c)
    rw [delta_mk, K.connectingClass_eq_of_lift c _ _ hs.1 hs.2]
    refine (leftCohomologyMap_mk K.swap ⟨(Classical.choose (K.exists_lift_of_mem_kernel c)).1,
      K.lift_mem_second_kernel _ _ hs.2⟩).trans ?_
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    exact ⟨(Classical.choose (K.exists_lift_of_mem_kernel c)).2, hs.2.symm⟩

end ShortExactSequenceWithOperators

theorem exists_cyclic_six_term_exact {B C : Type*} [AddCommGroup B] [AddCommGroup C]
    (σA : AddMonoid.End A) (sigmaMap2 : AddMonoid.End B) (sigmaC : AddMonoid.End C) (n : ℕ)
    (f : A →+ B) (g : B →+ C) (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : Function.Exact f g) (hfσ : ∀ a, f (σA a) = sigmaMap2 (f a)) (hgSigma : ∀ b, g (sigmaMap2 b) = sigmaC (g b))
    (hA : σA ^ n = 1) (hB : sigmaMap2 ^ n = 1) (hC : sigmaC ^ n = 1) :
    ∃ (f₀ : FixedPointsModNorm σA n →+ FixedPointsModNorm sigmaMap2 n) (f₁ : FixedPointsModNorm sigmaMap2 n →+ FixedPointsModNorm sigmaC n) (f₂ : FixedPointsModNorm sigmaC n →+ oddTateCohomology σA n)
      (f₃ : oddTateCohomology σA n →+ oddTateCohomology sigmaMap2 n) (f₄ : oddTateCohomology sigmaMap2 n →+ oddTateCohomology sigmaC n) (f₅ : oddTateCohomology sigmaC n →+ FixedPointsModNorm σA n),
      Function.Exact f₀ f₁ ∧ Function.Exact f₁ f₂ ∧ Function.Exact f₂ f₃ ∧
      Function.Exact f₃ f₄ ∧ Function.Exact f₄ f₅ ∧ Function.Exact f₅ f₀ := by
  have hpf : ∀ (i : ℕ) (a : A), f ((σA ^ i) a) = (sigmaMap2 ^ i) (f a) := by
    intro i
    induction i with
    | zero => intro a; rfl
    | succ i ih =>
      intro a
      rw [pow_succ', pow_succ']
      exact (hfσ _).trans (congrArg sigmaMap2 (ih a))
  have hpg : ∀ (i : ℕ) (b : B), g ((sigmaMap2 ^ i) b) = (sigmaC ^ i) (g b) := by
    intro i
    induction i with
    | zero => intro b; rfl
    | succ i ih =>
      intro b
      rw [pow_succ', pow_succ']
      exact (hgSigma _).trans (congrArg sigmaC (ih b))
  have hfGeomSumEq : ∀ (m : ℕ) (x : _), f ((∑ i ∈ Finset.range m, σA ^ i) x) =
      (∑ i ∈ Finset.range m, sigmaMap2 ^ i) (f x) := by
    intro m
    induction m with
    | zero =>
      intro x
      rw [Finset.sum_range_zero, Finset.sum_range_zero]
      exact map_zero f
    | succ m ih =>
      intro x
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      show f ((∑ i ∈ Finset.range m, σA ^ i) x + (σA ^ m) x) =
        (∑ i ∈ Finset.range m, sigmaMap2 ^ i) (f x) + (sigmaMap2 ^ m) (f x)
      rw [map_add, ih, hpf]
  have hsg : ∀ (m : ℕ) (x : _), g ((∑ i ∈ Finset.range m, sigmaMap2 ^ i) x) =
      (∑ i ∈ Finset.range m, sigmaC ^ i) (g x) := by
    intro m
    induction m with
    | zero =>
      intro x
      rw [Finset.sum_range_zero, Finset.sum_range_zero]
      exact map_zero g
    | succ m ih =>
      intro x
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      show g ((∑ i ∈ Finset.range m, sigmaMap2 ^ i) x + (sigmaMap2 ^ m) x) =
        (∑ i ∈ Finset.range m, sigmaC ^ i) (g x) + (sigmaC ^ m) (g x)
      rw [map_add, ih, hpg]
  let K : ShortExactSequenceWithOperators A B C :=
    { f := f, g := g, hf := hf, hg := hg, hfg := hfg
      PA := ((1 - σA : AddMonoid.End A) : A →+ A)
      QA := (normSumEnd σA n : A →+ A)
      PB := ((1 - sigmaMap2 : AddMonoid.End B) : B →+ B)
      QB := (normSumEnd sigmaMap2 n : B →+ B)
      PC := ((1 - sigmaC : AddMonoid.End C) : C →+ C)
      QC := (normSumEnd sigmaC n : C →+ C)
      fCommutesP := fun a => by
        show f (a - σA a) = f a - sigmaMap2 (f a)
        rw [map_sub, hfσ]
      fCommutesQ := fun a => hfGeomSumEq n a
      gCommutesP := fun b => by
        show g (b - sigmaMap2 b) = g b - sigmaC (g b)
        rw [map_sub, hgSigma]
      gCommutesQ := fun b => hsg n b
      left_mem2 := fun b => range_normSumEnd_le_ker_one_sub sigmaMap2 n hB ⟨b, rfl⟩
      right_mem := fun b => range_one_sub_le_ker_normSumEnd sigmaMap2 n hB ⟨b, rfl⟩ }
  exact ⟨K.inducedKernelQuotientMap, K.rightCohomologyMap, K.delta, K.swap.inducedKernelQuotientMap, K.swap.rightCohomologyMap, K.swap.delta, K.exact_left_right_cohomology,
    K.exact_right_cohomology_delta, K.exact_delta_swap_left, K.swap.exact_left_right_cohomology, K.swap.exact_right_cohomology_delta, K.swap.exact_delta_swap_left⟩

end CyclicCohomology

end RayNormReciprocity

end Deduction2
