/- Reading edition
Shows that spans of small coefficient vectors stay small and bounds their dimension by r
plus field degree times average log covolume, then concludes the small sections step.
-/

import P.Arithmetic.S.SmallSectionsDivisorBound

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.SmallSections

open IntermediateField Module
open scoped NNReal

variable {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} [AddCommGroup V] [Module Ω V]

theorem span_preserves_small_sections {N : FiniteIntermediateField L t} {ν : NormalizedPlace L t → V → ℝ≥0} {r s : ℕ} {e : Fin r → V}
    (ha : HasGaloisOrthonormalBasis ν (.span Ω (Set.range e))) {g : Fin s → Fin r → Ω} (hg : ∀ i j, g i j ∈ N.1)
    (hgν : ∀ b i, ν b (∑ j, g i j • e j) ≤ 1) :
    ∀ x ∈ Submodule.span L (Set.range g), (∀ j, x j ∈ N.1) ∧ ∀ b, ν b (∑ j, x j • e j) ≤ 1 := by
  have hmem : ∀ x : Fin r → Ω, ∑ j, x j • e j ∈ Submodule.span Ω (Set.range e) := fun x =>
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact ⟨hg i, fun b => hgν b i⟩
  | zero =>
    refine ⟨fun j => N.1.zero_mem, fun b => ?_⟩
    obtain ⟨_, f, -, hon⟩ := ha.1 b
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero]
    rw [hon.apply_zero2]
    exact zero_le_one
  | add x y _ _ hx hy =>
    refine ⟨fun j => N.1.add_mem (hx.1 j) (hy.1 j), fun b => ?_⟩
    obtain ⟨_, f, hs, hon⟩ := ha.1 b
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    exact (hon.norm_add_le_max6 (hs ▸ hmem x) (hs ▸ hmem y)).trans (max_le (hx.2 b) (hy.2 b))
  | smul c x _ hx =>
    have halg : algebraMap L Ω c ∈ N.1 := by
      rw [IsScalarTower.algebraMap_apply L L⟮t⟯ Ω]
      exact N.1.algebraMap_mem _
    refine ⟨fun j => ?_, fun b => ?_⟩
    · rw [Pi.smul_apply, Algebra.smul_def]
      exact N.1.mul_mem halg (hx.1 j)
    · obtain ⟨_, f, hs, hon⟩ := ha.1 b
      have h : ∑ j, (c • x) j • e j = algebraMap L Ω c • ∑ j, x j • e j := by
        simp only [Pi.smul_apply, Algebra.smul_def, mul_smul, Finset.smul_sum]
      rw [h, hon.smul _ (hs ▸ hmem x)]
      by_cases hc : c = 0
      · simp [hc]
      · rw [b.2.1 c hc, one_mul]
        exact hx.2 b

theorem finrank_small_sections_le (heightFacts : NormScalingInvarianceAll) (hC : FunctionFieldInputs) (hS : AdelicSubspaceRestricts) (hB : AdelicDegreeOfBasis)
    (hb : FunctionFieldBase L t) (hM : MeanValueAxioms L t) (N : FiniteIntermediateField L t) (ν : NormalizedPlace L t → V → ℝ≥0) :
    ∀ (r : ℕ) (e : Fin r → V), LinearIndependent Ω e → IsGaloisEquivariantNormFamily N ν e →
      HasGaloisOrthonormalBasis ν (.span Ω (Set.range e)) → (∀ b j, ν b (e j) ≤ 1) →
      ∀ U : Submodule L (Fin r → Ω), FiniteDimensional L U →
        (∀ x ∈ U, (∀ j, x j ∈ N.1) ∧ ∀ b, ν b (∑ j, x j • e j) ≤ 1) →
        (finrank L U : ℝ) ≤ r + finrank L⟮t⟯ N.1 * avgLogCovolume ν (.span Ω (Set.range e)) := by
  intro r
  induction r with
  | zero =>
    intro e he hr ha h1 U hU hx
    have hU3 : finrank L U = 0 := Module.finrank_zero_of_subsingleton
    have hWitness : ∀ b : NormalizedPlace L t, determinantNorm Ω (ν b) e = 1 := fun b => by simp [determinantNorm]
    have haDegreeBound : avgLogCovolume ν (Submodule.span Ω (Set.range e)) = 0 := by
      rw [(hB L Ω t hb V V V ν 0 e ha he).2.1]
      have hz : (fun b : NormalizedPlace L t => size2 (determinantNorm Ω (ν b) e)) = 0 := funext fun b => by
        rw [hWitness b, neg_log_one]
        rfl
      rw [hz]
      exact hM.linear2.map_zero10
    rw [hU3, haDegreeBound]
    simp
  | succ n ih =>
    intro e he hr ha h1 U hU hx
    obtain ⟨D, hD0, hDBound2, hPairNondeg⟩ := exists_divisor_bounding_last_coeff heightFacts hC hS hB hb hM N ν e he hr ha h1
    obtain ⟨hApproxCtl, -⟩ := hM.slot_optional_label_card_le N
    have := hApproxCtl
    have := hC.finiteDim L N.1 D
    let φ : U →ₗ[L] Ω := (LinearMap.proj (R := L) (φ := fun _ : Fin (n + 1) => Ω) (Fin.last n)).comp
      U.subtype
    have hrk := LinearMap.finrank_range_add_finrank_ker φ
    let ι : N.1 →ₗ[L] Ω :=
      { toFun := fun x => x
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hrange : LinearMap.range φ ≤ (riemannRochSpace2 L D).map ι := by
      rintro _ ⟨u, rfl⟩
      obtain ⟨hN, hν⟩ := hx u.1 u.2
      refine ⟨⟨u.1 (Fin.last n), hN _⟩, hPairNondeg _ ⟨fun i => u.1 i.castSucc, fun b => ?_⟩, rfl⟩
      have h := hν b
      rw [Fin.sum_univ_castSucc] at h
      exact h
    have hr1 : finrank L (LinearMap.range φ) ≤ finrank L (riemannRochSpace2 L D) :=
      (Submodule.finrank_mono hrange).trans (Submodule.finrank_map_le _ _)
    have hdim : (finrank L (riemannRochSpace2 L D) : ℝ) ≤ D.indexWeight + 1 := by exact_mod_cast hC.weightPos L N.1 D hD0
    let τ : LinearMap.ker φ →ₗ[L] (Fin n → Ω) :=
      (LinearMap.pi fun i : Fin n =>
        LinearMap.proj (R := L) (φ := fun _ : Fin (n + 1) => Ω) i.castSucc).comp
        (U.subtype.comp (LinearMap.ker φ).subtype)
    have hlast : ∀ k : LinearMap.ker φ, k.1.1 (Fin.last n) = 0 := fun k => LinearMap.mem_ker.mp k.2
    have hτ : Function.Injective τ := by
      intro k k' h
      apply Subtype.ext
      apply Subtype.ext
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · rw [hlast k, hlast k']
      · exact congrFun h i
    have hKer : finrank L (LinearMap.ker φ) = finrank L (LinearMap.range τ) :=
      (LinearMap.finrank_range_of_inj hτ).symm
    have hle : Submodule.span Ω (Set.range fun i : Fin n => e i.castSucc) ≤
        Submodule.span Ω (Set.range e) :=
      Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i.castSucc, rfl⟩)
    have hIH2 := ih (fun i => e i.castSucc) (he.comp Fin.castSucc (Fin.castSucc_injective n))
      (independent_sections_castSucc hr) (hS L Ω t hb V V V ν _ _ ha hle) (fun b j => h1 b _) (LinearMap.range τ)
      inferInstance (by
        rintro _ ⟨k, rfl⟩
        obtain ⟨hN, hν⟩ := hx k.1.1 k.1.2
        refine ⟨fun j => hN _, fun b => ?_⟩
        have h := hν b
        rw [Fin.sum_univ_castSucc, hlast k, zero_smul, add_zero] at h
        exact h)
    rw [← hrk, hKer]
    push_cast
    have hrAux5 : (finrank L (LinearMap.range φ) : ℝ) ≤ finrank L (riemannRochSpace2 L D) := by exact_mod_cast hr1
    linarith

end ArithmeticCore.ValuedFunctionFields.SmallSections

namespace ArithmeticCore.ValuedFunctionFields

open Module

theorem small_sections_step_holds : SmallSectionsStep := by
  intro heightFacts hAddBound2 hC hS hB _ L Ω _ _ _ t hb V V' V'' _ _ _ _ _ _ N ν r s e g he hr ha hg hgi hgν h1
  have h := SmallSections.finrank_small_sections_le heightFacts hC hS hB hb (hAddBound2 L Ω t hb) N ν r e he hr ha h1
    (Submodule.span L (Set.range g)) (FiniteDimensional.span_of_finite L (Set.finite_range g))
    (SmallSections.span_preserves_small_sections ha hg hgν)
  rwa [finrank_span_eq_card hgi, Fintype.card_fin] at h

end ArithmeticCore.ValuedFunctionFields
