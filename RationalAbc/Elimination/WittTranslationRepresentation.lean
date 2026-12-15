import RationalAbc.Auxiliary.Calculus
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Translation representation of the additive Witt group

Project 11, P.M21505:14–24,133–146.
Original mathematics: Alpöge–Anonymous–Claude.

This is the unrestricted polynomial-ring translation action. Its
multiplicativity and commutativity do not require the finite weight
cutoff. Restriction to a finite derivative-stable subspace and
coefficient extraction are separate steps.
-/

open MvPolynomial
open RationalAbcReading.WeightedCount.Support RationalAbcReading.Auxiliary
noncomputable section
namespace RationalAbcReading.Elimination

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}
    {K : Type} [Field K] [Infinite K]

-- Project 11 · P.M21505 · lines 14–24
omit [Fact p.Prime] in
theorem witt_evaluation_ext {P Q : WittCoordinatePolynomial K dep}
    (h : ∀ y : WittFamily p ι K, evalWitt K dep y P = evalWitt K dep y Q) :
    P = Q := by
  refine MvPolynomial.funext fun x => ?_
  let y : WittFamily p ι K := fun l =>
    WittVector.mk p fun j => if h : j < dep l then x ⟨(l, j), h⟩ else 0
  have hy : evalWitt K dep y = aeval x := by
    refine algHom_ext fun v => ?_
    rw [evalWitt_X, aeval_X]
    simp only [y, WittVector.coeff_mk, v.2, dite_true]
    rfl
  have hh := h y
  rwa [hy] at hh

-- Translation by a K-valued Witt point on the polynomial algebra.
def wittTranslation (y : WittFamily p ι K) :
    WittCoordinatePolynomial K dep →ₐ[K] WittCoordinatePolynomial K dep :=
  evalWitt K dep (wittVariables p dep K +
    mapFamily (algebraMap K (WittCoordinatePolynomial K dep)) y)

theorem eval_wittTranslation (x y : WittFamily p ι K)
    (Q : WittCoordinatePolynomial K dep) :
    evalWitt K dep x (wittTranslation y Q) = evalWitt K dep (x + y) Q := by
  rw [wittTranslation, map_evalWitt, mapFamily_add, mapFamily_comp]
  refine DFunLike.congr_fun (evalWitt_congr fun l => ?_) Q
  have hmap : mapFamily ((evalWitt K dep x : WittCoordinatePolynomial K dep →+* K).comp
      (algebraMap K (WittCoordinatePolynomial K dep))) y = y := by
    funext j
    ext k
    simp only [mapFamily, WittVector.map_coeff, RingHom.comp_apply]
    exact (evalWitt K dep x).commutes _
  rw [hmap, Pi.add_apply, Pi.add_apply, map_add, map_add, truncate_eval_variables]

theorem wittTranslation_zero :
    wittTranslation (dep := dep) (0 : WittFamily p ι K) = AlgHom.id K _ := by
  refine DFunLike.ext _ _ fun Q => ?_
  apply witt_evaluation_ext (p := p)
  intro x
  rw [eval_wittTranslation, add_zero, AlgHom.id_apply]

theorem wittTranslation_add (x y : WittFamily p ι K) :
    wittTranslation (dep := dep) (x + y) =
      (wittTranslation x).comp (wittTranslation y) := by
  refine DFunLike.ext _ _ fun Q => ?_
  apply witt_evaluation_ext (p := p)
  intro z
  rw [AlgHom.comp_apply, eval_wittTranslation, eval_wittTranslation,
    eval_wittTranslation, add_assoc]

-- The resulting endomorphisms commute before imposing any weight bound.
theorem wittTranslation_commute (x y : WittFamily p ι K)
    (Q : WittCoordinatePolynomial K dep) :
    wittTranslation x (wittTranslation y Q) =
      wittTranslation y (wittTranslation x Q) := by
  apply witt_evaluation_ext (p := p)
  intro z
  simp only [eval_wittTranslation]
  rw [add_right_comm]

end RationalAbcReading.Elimination
