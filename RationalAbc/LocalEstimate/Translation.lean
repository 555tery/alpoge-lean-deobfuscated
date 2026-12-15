import RationalAbc.Membership.FactorMembership

/-!
# Translation in Witt coordinates

Use Witt addition to move a prescribed point to the origin. The coefficients
of the resulting polynomial are the Witt derivatives at that point. Translation
can only lower p-weighted slot degrees and preserves them where the shift is zero.
-/

open MvPolynomial
open RationalAbcReading.Auxiliary RationalAbcReading.Certificates
open RationalAbcReading.WeightedCount.Support RationalAbcReading.WeightedPoint

noncomputable section

namespace RationalAbcReading.LocalEstimate

section Spaces
variable (p : ℕ) {ι : Type} (dep : ι → ℕ) (K : Type) [CommRing K]

-- Project 11 · P.M36453 · lines 44–44
def weightBelow (ω : ι → ℝ) (γ : ℝ) : Submodule K (WittCoordinatePolynomial K dep) :=
  restrictSupport K {a | indexWeight p ω a < γ}

-- Project 11 · P.M36453 · lines 46–46
def weightAbove (ω : ι → ℝ) (γ : ℝ) : Submodule K (WittCoordinatePolynomial K dep) :=
  restrictSupport K {a | γ < indexWeight p ω a}

-- Project 11 · P.M36453 · lines 49–49
abbrev truncatedSpace (T : ℝ) : Submodule K (WittCoordinatePolynomial K dep) := weightBelow p dep K 1 T

end Spaces

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}

section Maps
variable (K : Type) [CommRing K]

-- Project 11 · P.M36453 · lines 80–86
variable (dep) in
def translateWitt (y : WittFamily p ι K) : WittCoordinatePolynomial K dep →ₐ[K] WittCoordinatePolynomial K dep :=
  evalWitt K dep (mapFamily (C : K →+* WittCoordinatePolynomial K dep) y + wittVariables p dep K)

variable (dep) in
def translatedWeightAbove (y : WittFamily p ι K) (ω : ι → ℝ) (θ : ℝ) : Submodule K (WittCoordinatePolynomial K dep) :=
  (weightAbove p dep K ω θ).comap (translateWitt dep K y).toLinearMap

end Maps

variable {K : Type} [CommRing K] {S : Type} [CommRing S] [Algebra K S]

-- Project 11 · P.M44118 · lines 86–89
private theorem mapFamily_zero {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    mapFamily f (0 : WittFamily p ι A) = 0 := by
  funext l
  exact _root_.map_zero (WittVector.map f)

-- Project 11 · P.M44118 · lines 242–270
theorem eval_translate (y : WittFamily p ι K) (x : WittFamily p ι S) (Q : WittCoordinatePolynomial K dep) :
    evalWitt K dep x (translateWitt dep K y Q) = evalWitt K dep (mapFamily (algebraMap K S) y + x) Q := by
  rw [translateWitt, map_evalWitt, mapFamily_add, mapFamily_comp]
  refine DFunLike.congr_fun (evalWitt_congr fun l => ?_) Q
  have hC : (evalWitt K dep x : WittCoordinatePolynomial K dep →+* S).comp C = algebraMap K S :=
    (evalWitt K dep x).comp_algebraMap
  rw [Pi.add_apply, Pi.add_apply, map_add, map_add, truncate_eval_variables, hC]

theorem translate_zero : translateWitt dep K (0 : WittFamily p ι K) = AlgHom.id K _ := by
  refine AlgHom.ext fun Q => ?_
  rw [translateWitt, mapFamily_zero, zero_add, evalWitt_variables]
  rfl

theorem translate_add (y y' : WittFamily p ι K) (Q : WittCoordinatePolynomial K dep) :
    translateWitt dep K (y + y') Q = translateWitt dep K y (translateWitt dep K y' Q) := by
  conv_rhs => rw [translateWitt, eval_translate]
  rw [translateWitt, mapFamily_add, add_comm (mapFamily _ y), add_assoc]
  rfl

theorem translate_congr {y y' : WittFamily p ι K}
    (h : ∀ l, WittVector.truncate (dep l) (y l) = WittVector.truncate (dep l) (y' l)) :
    translateWitt dep K y = translateWitt dep K y' := by
  refine evalWitt_congr fun l => ?_
  rw [Pi.add_apply, Pi.add_apply, map_add, map_add]
  congr 1
  refine truncate_eq_iff_lt.2 fun j hj => ?_
  rw [mapFamily, mapFamily, WittVector.map_coeff, WittVector.map_coeff, truncate_eq_iff_lt.1 (h l) j hj]

theorem coeff_translate (y : WittFamily p ι K) (I : WittMultiIndex dep) (Q : WittCoordinatePolynomial K dep) :
    (translateWitt dep K y Q).coeff I = evalWitt K dep y (wittDerivative p K I Q) := by
  exact evalWitt_derivative y I Q

-- Project 11 · P.M44118 · lines 277–292
theorem support_translate [DecidableEq ι] {y : WittFamily p ι K} {a : WittMultiIndex dep} {Q : WittCoordinatePolynomial K dep}
    (ha : a ∈ (translateWitt dep K y Q).support) :
    ∃ b ∈ Q.support, (∀ l, slotDegree p a l ≤ slotDegree p b l) ∧ ∀ l, y l = 0 → slotDegree p a l = slotDegree p b l := by
  rw [mem_support_iff, coeff_translate, (wittDerivative p K a Q).as_sum, map_sum] at ha
  obtain ⟨c, hc, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  obtain ⟨b, hb, e⟩ := support_derivative hc
  refine ⟨b, hb, fun l => by rw [e]; exact Nat.le_add_left _ _, fun l hl => ?_⟩
  have h0 : slotDegree p c l = 0 := by
    rw [slotDegree, Finsupp.weight_apply]
    refine Finset.sum_eq_zero fun v hv => ?_
    have hneSlot : v.1.1 ≠ l := by
      rintro rfl
      refine hne ?_
      rw [evalWitt, aeval_monomial, Finsupp.prod, Finset.prod_eq_zero hv, mul_zero]
      rw [hl, WittVector.zero_coeff, zero_pow (Finsupp.mem_support_iff.1 hv)]
    simp [hneSlot]
  rw [e, Pi.add_apply, h0, zero_add]

end RationalAbcReading.LocalEstimate
