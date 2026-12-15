/- Reading edition
Combines regular system lifting, specialization, tangent bases and simple root bounds to
construct a bounded refinement with nonexceptional free coordinates and a generic lift.
-/

module
public import P.Consequences.N.NonexceptionalRegularSubsystem

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2
open NumberField Height Module MvPolynomial

namespace Vojta
open ArithmeticCore.V.Vojta

structure EffectiveRegularLift (G w' : ℕ → ℕ) {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    (T₀ : Finset ι) (ρ₀ : ι → MvPolynomial ι ℤ) (x : ι → F) (m₀ : ℕ) : Type 1 where
  T : Finset ι
  ρ : ι → MvPolynomial ι ℤ
  m : ℕ
  le : m ≤ (eliminationStep w')^[Fintype.card ι] m₀
  params_bounds : m₀ ≤ m
  sub : T ⊆ T₀
  keep : ∀ i ∉ T₀, ρ i = ρ₀ i
  etale : IsRegularSystemAt T ρ x
  bounded : ∀ i ∉ T, Bounded2 m (ρ i)
  notExceptional : ¬ Exceptional2 (w' m) fun t : T => x t
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  w : ι → K
  hGenTop : gen w = ⊤
  spec : Specialises2 w x
  rel : ∀ i ∉ T, aeval w (ρ i) = 0
  indep : AlgebraicIndependent ℚ fun t : T => w t
  D : Basis T K (Derivation ℚ K K)
  dual : ∀ s t : T, D s (w t) = if s = t then 1 else 0
  size : ∀ i, AlgOfSize2 (G m) (fun t : T => w t) (w i)

attribute [instance] EffectiveRegularLift.field EffectiveRegularLift.charZero

private theorem jacobian_det_ne_zero_of_regular_system2 {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]
    {T : Finset ι} {ρ : ι → MvPolynomial ι ℤ} {w : ι → K} (h : IsRegularSystemAt T ρ w) :
    (Matrix.of fun i j : {l // l ∉ T} => aeval w (pderiv (j : ι) (ρ i))).det ≠ 0 := by
  intro hDetAux4
  obtain ⟨v, hWitness, hMulVecZero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hDetAux4
  let V : ι → K := fun l => if hl : l ∈ T then 0 else v ⟨l, hl⟩
  have hV : V = 0 := by
    refine h.2 V (fun l hl => by simp [V, hl]) fun i hi => ?_
    have hi' := congrFun hMulVecZero ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hi'
    rw [← hi', ← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
    rw [Finset.sum_eq_zero (fun l _ => by simp [V, l.2]), zero_add]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [V, l.2, mul_comm]
  apply hWitness
  funext j
  simpa [V, j.2] using congrFun hV j.1

theorem nonempty_effective_regular_lift {G : ℕ → ℕ} (w' : ℕ → ℕ)
    (hlift : Field.charZeroPolynomialStatement) (hgen : Field.JacobianStatement) (htan : Field.CharZeroFieldReduction)
    (hRegular5 : Size2.Unramified2 G) {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] [CharZero F]
    {T₀ : Finset ι} {ρ₀ : ι → MvPolynomial ι ℤ} {x : ι → F} {m₀ : ℕ} (hx : IsRegularSystemAt T₀ ρ₀ x)
    (hρ : ∀ i ∉ T₀, Bounded2 m₀ (ρ₀ i)) (hcard : Fintype.card ι ≤ m₀) :
    Nonempty (EffectiveRegularLift G w' T₀ ρ₀ x m₀) := by
  obtain ⟨j, T, ρ, hj, hT, hxScale, hb, hCancels, hex⟩ := exists_nonexceptional_regular_system hx hρ w'
  obtain ⟨K, _, _, w, hGenMem4, hspec, hrel, hind⟩ := hlift ι F T ρ x hxScale
  have hw : IsRegularSystemAt T ρ w := hgen ι K F T ρ w x hspec hrel hxScale
  have hDistLe2 : id ≤ eliminationStep w' := fun _ => le_max_left _ _
  have hm₀ : m₀ ≤ (eliminationStep w')^[j] m₀ := Function.id_le_iterate_of_id_le hDistLe2 j m₀
  have hPointInj : (eliminationStep w')^[j] m₀ ≤ (eliminationStep w')^[Fintype.card ι] m₀ :=
    Function.monotone_iterate_of_id_le hDistLe2 (hj.trans (Finset.card_le_univ T₀)) m₀
  let e := Equiv.sumCompl fun l => l ∈ T
  let ρ' : {l // l ∉ T} → MvPolynomial (T ⊕ {l // l ∉ T}) ℤ := fun i => rename e.symm (ρ i)
  let x' : T ⊕ {l // l ∉ T} → K := w ∘ e
  have hcomp : x' ∘ e.symm = w := by funext l; simp [x']
  have hVal2 (p : MvPolynomial ι ℤ) : aeval x' (rename e.symm p) = aeval w p := by
    rw [aeval_rename, hcomp]
  have hPartial2 (l : T ⊕ {l // l ∉ T}) (p : MvPolynomial ι ℤ) :
      pderiv l (rename e.symm p) = rename e.symm (pderiv (e l) p) := by
    conv_lhs => rw [← e.symm_apply_apply l]
    exact pderiv_rename e.symm.injective _ _
  have hGenAux2 : gen x' = ⊤ := by
    change IntermediateField.adjoin ℚ (Set.range (w ∘ e)) = ⊤
    rw [EquivLike.range_comp]
    exact hGenMem4
  have hSumZero3 (i : {l // l ∉ T}) : aeval x' (ρ' i) = 0 := by rw [hVal2]; exact hrel i i.2
  have hDetAux4 : (Matrix.of fun i j => aeval x' (pderiv (.inr j) (ρ' i))).det ≠ 0 := by
    convert jacobian_det_ne_zero_of_regular_system2 hw using 3
    ext i j
    simp only [ρ', hPartial2, hVal2]
    simp [e]
  have hIndep2 : AlgebraicIndependent ℚ (x' ∘ Sum.inl) := hind
  obtain ⟨shiftDerivation, hShiftSpec8⟩ := htan T {l // l ∉ T} K ρ' x' hGenAux2 hSumZero3 hDetAux4 hIndep2
  exact ⟨⟨T, ρ, (eliminationStep w')^[j] m₀, hPointInj, hm₀, hT, hCancels, hxScale, hb, hex, K, w, hGenMem4, hspec,
    hrel, hind, shiftDerivation, hShiftSpec8.2.2.1, fun l => hRegular5 _ ι K T ρ w (hcard.trans hm₀) hb hw l⟩⟩

end Vojta

end ArithmeticResults.GeneratedCotangent2
