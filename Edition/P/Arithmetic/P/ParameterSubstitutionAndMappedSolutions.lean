/- Reading edition
Relates evaluation to parameter substitution and derives a solution transfer statement
using an algebra map and indices outside a selected subset.
-/

import P.Arithmetic.G.GenericPointStandardness
import P.Vojta.G.GenericRootSpecialization

noncomputable section
namespace ArithmeticCore.ExtendedVars.PointBounds2.PointBoundReduction
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.FourPointHypotheses.GenericSpecialization
open ArithmeticCore.V.Main7.SubstMap (subst)

namespace MappedSolutionTransfer

theorem eval_split_eq_aeval_subst2 {F γ ι S : Type} [Field F] [CommRing S] [Algebra F S] (c : γ → F) (t : ι → S)
    (f : MvPolynomial (γ ⊕ ι) ℤ) : evaluationHom2 (algebraMap F S ∘ c) t f = aeval t (subst c f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [evaluationHom2, subst]
  | add p q hp hq => simp only [subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    rcases k with k | k <;> simp [evaluationHom2, subst] at hp ⊢ <;> rw [hp]

end MappedSolutionTransfer

open MappedSolutionTransfer in
theorem mapped_solution_transfer : MappedSolutionTransfer := by
  intro F γ ι K _ _ _ _ _ A φ c hCInput hMemA hφc T ρ xA x hPhi hXCondition hx
  classical
  let J : {i // i ∉ T} → {i // i ∉ T} → A := fun i l => evaluationHom2 hCInput xA (pderiv (.inr l.1) (ρ i.1))
  have hFieldIdentity : ∀ {S : Type} [Field S] [Algebra F S] (y : ι → S) (i l : ι),
      aeval y (pderiv l (subst c (ρ i))) = evaluationHom2 (algebraMap F S ∘ c) y (pderiv (.inr l) (ρ i)) := by
    intro S _ _ y i l; rw [eval_split_eq_aeval_subst2, subst_pderiv_inr]
  have hK : ∀ i l, (A.subtype (J i l) : K) = aeval (fun l => (xA l : K)) (pderiv l.1 (subst c (ρ i.1))) := by
    intro i l
    simp only [J]; rw [hFieldIdentity, map_evalParamsVars4]
    have e1 : (A.subtype ∘ hCInput) = algebraMap F K ∘ c := funext hMemA
    rw [e1]; rfl
  have hQ : ∀ i l, φ (J i l) = aeval x (pderiv l.1 (subst c (ρ i.1))) := by
    intro i l
    simp only [J]; rw [hFieldIdentity, map_evalParamsVars4]
    have e1 : (φ ∘ hCInput) = algebraMap F F ∘ c := funext fun k => by simp [hφc k]
    have e2 : (φ ∘ xA) = x := funext hPhi
    rw [e1, e2]
  have hsum : ∀ (v : {i // i ∉ T} → F) (a : ι → F),
      ∑ l, (if h : l ∈ T then 0 else v ⟨l, h⟩) * a l = ∑ l : {i // i ∉ T}, v l * a l := by
    intro v a
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
    rw [Finset.sum_eq_zero (fun i _ => by rw [dite_eq_left i.2, zero_mul]), zero_add]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [dite_eq_right l.2]
  have hVanishOnTImp : ∀ (v : ι → K) (a : ι → K), (∀ l ∈ T, v l = 0) →
      ∑ l, v l * a l = ∑ l : {i // i ∉ T}, v l * a l := by
    intro v a hZeroOnT
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
    rw [Finset.sum_eq_zero (fun i _ => by rw [hZeroOnT i i.2, zero_mul]), zero_add]
  have hMappedJDetNeZero : (Matrix.of fun i l => φ (J i l)).det ≠ 0 := by
    intro h0
    obtain ⟨v, hWitness, hMulVec⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have hExtendedVecConclusion := hx.2 (fun l => if h : l ∈ T then 0 else v ⟨l, h⟩) (fun l hl => by simp [hl]) (fun i hi => by
      rw [hsum]
      have h1 := congrFun hMulVec ⟨i, hi⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, hQ, Pi.zero_apply] at h1
      rw [← h1]; exact Finset.sum_congr rfl fun l _ => mul_comm _ _)
    apply hWitness; funext l
    simpa [dite_eq_right l.2] using congrFun hExtendedVecConclusion l.1
  have hCastJDetNeZero : (Matrix.of fun i l => (J i l : K)).det ≠ 0 := by
    have e : (Matrix.of fun i l => (J i l : K)).det = A.subtype (Matrix.of J).det := by
      rw [RingHom.map_det]; rfl
    have e' : φ (Matrix.of J).det = (Matrix.of fun i l => φ (J i l)).det := by
      rw [RingHom.map_det]; rfl
    rw [e]; intro h0; apply hMappedJDetNeZero; rw [← e']
    have : (Matrix.of J).det = 0 := Subtype.ext (by simpa using h0)
    rw [this, map_zero]
  refine ⟨hXCondition, fun v hZeroOnT hWitness => ?_⟩
  have hw := Matrix.eq_zero_of_mulVec_eq_zero hCastJDetNeZero (v := fun l : {i // i ∉ T} => v l) (funext fun i => by
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    have h1 := hWitness i.1 i.2
    rw [hVanishOnTImp v _ hZeroOnT] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_comm, ← hK]; rfl)
  funext l
  by_cases hl : l ∈ T
  · exact hZeroOnT l hl
  · exact congrFun hw ⟨l, hl⟩

end ArithmeticCore.ExtendedVars.PointBounds2.PointBoundReduction
