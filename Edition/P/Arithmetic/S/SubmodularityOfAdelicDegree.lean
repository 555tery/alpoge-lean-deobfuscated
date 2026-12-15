/- Reading edition
Proves the adelic degree is submodular, so degrees of two subspaces sum to at most those
of their sum and intersection, after noting the zero subspace and constant one have
vanishing degree.
-/

import P.Arithmetic.A.AdelicGeometryStatementsOverScaledPoints
import P.Arithmetic.N.NegLogAndOrthonormalSpanLemmas

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields

open Module
open scoped NNReal

namespace Submodularity

variable {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] [AddCommGroup V] [Module Ω V] {t : Ω}

theorem degree_bot7 (hI : IsPlaceAverage (mean2 (L := L) (t := t))) (ν : NormalizedPlace L t → V → ℝ≥0) :
    avgLogCovolume ν (⊥ : Submodule Ω V) = 0 := by
  have : IsEmpty (Fin (finrank Ω (⊥ : Submodule Ω V))) := by rw [finrank_bot]; infer_instance
  have hWitness : ∀ b, determinantNorm Ω (ν b) (base_proof (⊥ : Submodule Ω V)) = 1 := fun b => by
    simp only [determinantNorm, Finset.univ_eq_empty, Finset.prod_empty, ciInf_const]
  unfold avgLogCovolume
  simp only [hWitness, neg_log_one]
  exact hI.map_zero10

theorem integral_neg_log_one_eq_zero (hI : IsPlaceAverage (mean2 (L := L) (t := t))) :
    mean2 (fun _ : NormalizedPlace L t => size2 1) = 0 := by
  simp only [neg_log_one]
  exact hI.map_zero10

end Submodularity

open Submodularity in
theorem adelic_degree_submodular : SubmodularityStep := by
  intro _ hM hS _ hP _ hL L Ω _ _ _ t hb V V' V'' _ _ _ _ _ _ ν A B hAB
  have hI := (hM L Ω t hb).linear2
  have hA : HasGaloisOrthonormalBasis ν A := hS L Ω t hb V V V ν (A ⊔ B) A hAB le_sup_left
  have hB : HasGaloisOrthonormalBasis ν B := hS L Ω t hb V V V ν (A ⊔ B) B hAB le_sup_right
  obtain ⟨hW, hTotalDegLe⟩ := hP L Ω t hb V V V ν ν A B hA hB
  set μ : NormalizedPlace L t → V × V → ℝ≥0 := fun b p => ν b p.1 ⊔ ν b p.2
  let f : V × V →ₗ[Ω] V := LinearMap.coprod LinearMap.id LinearMap.id
  have hf : ∀ p : V × V, f p = p.1 + p.2 := fun p => by simp [f]
  have hMapEq12 : (A.prod B).map f = A ⊔ B := by
    rw [LinearMap.map_coprod_prod, Submodule.map_id, Submodule.map_id]
  have hSimple : IsAdmissiblePlaceFunction (fun _ : NormalizedPlace L t => size2 1) := by simp only [neg_log_one]; exact hasFiniteDegreeSteps_zero
  have hsum : ∀ b, ∀ v ∈ A.prod B, ν b (f v) ≤ 1 * μ b v := by
    rintro b ⟨x, y⟩ hWitness
    obtain ⟨hx, hy⟩ := Submodule.mem_prod.mp hWitness
    obtain ⟨r, e, hs, hon⟩ := hAB.1 b
    rw [one_mul, hf]
    exact hon.norm_add_le_max6 (hs ▸ Submodule.mem_sup_left hx) (hs ▸ Submodule.mem_sup_right hy)
  have h1 := hL L Ω t hb (V × V) V V'' μ ν f (A.prod B) (fun _ => 1) hW (hMapEq12 ▸ hAB)
    (fun _ => one_pos) hSimple hsum
  set K := A.prod B ⊓ LinearMap.ker f
  have hKW : HasGaloisOrthonormalBasis μ K := hS L Ω t hb (V × V) V V μ (A.prod B) K hW inf_le_left
  have hMapFst : K.map (LinearMap.fst Ω V V) = A ⊓ B := by
    ext x
    constructor
    · rintro ⟨⟨x', y⟩, hWitness, rfl⟩
      obtain ⟨hWitness, hk⟩ := Submodule.mem_inf.mp hWitness
      obtain ⟨hx, hy⟩ := Submodule.mem_prod.mp hWitness
      have hxy : x' = -y := eq_neg_of_add_eq_zero_left (by rw [LinearMap.mem_ker, hf] at hk; exact hk)
      refine Submodule.mem_inf.mpr ⟨hx, ?_⟩
      simp only [LinearMap.fst_apply]
      rw [hxy]
      exact B.neg_mem hy
    · intro hx
      obtain ⟨hxA, hxB⟩ := Submodule.mem_inf.mp hx
      refine ⟨(x, -x), Submodule.mem_inf.mpr ⟨Submodule.mem_prod.mpr ⟨hxA, B.neg_mem hxB⟩, ?_⟩, rfl⟩
      rw [LinearMap.mem_ker, hf, add_neg_cancel]
  have hInfKerFst : K ⊓ LinearMap.ker (LinearMap.fst Ω V V) = ⊥ := by
    rw [eq_bot_iff]
    rintro ⟨x, y⟩ hWitness
    obtain ⟨hWitness, h0⟩ := Submodule.mem_inf.mp hWitness
    have hk := (Submodule.mem_inf.mp hWitness).2
    rw [LinearMap.mem_ker, hf] at hk
    rw [LinearMap.mem_ker, LinearMap.fst_apply] at h0
    simp only at hk h0
    subst h0
    rw [zero_add] at hk
    subst hk
    exact Submodule.zero_mem _
  have hfst : ∀ b, ∀ v ∈ K, ν b (LinearMap.fst Ω V V v) ≤ 1 * μ b v := fun b v _ => by
    rw [one_mul]
    exact le_sup_left
  have h2 := hL L Ω t hb (V × V) V V'' μ ν (LinearMap.fst Ω V V) K (fun _ => 1) hKW
    (hMapFst ▸ hS L Ω t hb V V V ν (A ⊔ B) (A ⊓ B) hAB inf_le_sup) (fun _ => one_pos) hSimple hfst
  rw [hMapEq12, integral_neg_log_one_eq_zero hI, mul_zero, add_zero] at h1
  rw [hMapFst, hInfKerFst, degree_bot7 hI, integral_neg_log_one_eq_zero hI, mul_zero, add_zero, sub_zero] at h2
  linarith

end ArithmeticCore.ValuedFunctionFields
