/- Reading edition
Proves every element is algebraic of some size over the transcendence basis, builds a
point expansion, and constructs injective generating coordinates containing 0, 1 and the
basis with bounded size.
-/

import P.Vojta.G.GrowthIterationAndJumpClosure
import P.Vojta.B.BoundedIntegerPolynomialClosure
import P.Arithmetic.D.DegreeBoundFromInvertedCoordinate
import P.Arithmetic.V.ValuativeTracePolynomiality
import P.Arithmetic.I.InvertingIndependentCoordinates
import P.GeometricBounds.D.DivisorialSectionBoundsAndSeparation

noncomputable section

namespace ArithmeticCore.MilnorWood2.Cone

open MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta CombinedExplicitBoundsForm
open MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta CombinedExplicitBoundsForm

namespace bounded_generating_coordinates

theorem exists_alg_of_size {n : ℕ} (X : DifferentialField n) (x : X.K) : ∃ g, AlgOfSize2 g X.τ x := by
  by_contra hno
  push Not at hno
  have hnot : ¬ AlgebraicIndependent ℤ (fun o : Option (Fin n) => o.elim x X.τ) := by
    intro h
    have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
    have hq : AlgebraicIndependent ℚ (fun o : Option (Fin n) => o.elim x X.τ) :=
      h.extendScalars ℚ
    exact (X.basis.1.option_iff_transcendental x).1 hq (X.basis.isAlgebraic.isAlgebraic x)
  apply hnot
  rw [algebraicIndependent_iff_injective_aeval]
  refine (injective_iff_map_eq_zero _).2 fun H hH => ?_
  by_contra hHNonneg
  exact hno (H.totalDegree + ∑ a ∈ H.support, (H.coeff a).natAbs)
    ⟨H, hHNonneg, ⟨Nat.le_add_right _ _, (Nat.le_add_left _ _).trans Nat.lt_two_pow_self.le⟩, hH⟩

theorem alg_of_size_mono2 {g g' : ℕ} {K : Type} [CommRing K] {n : ℕ} {y : Fin n → K} {x : K}
    (h : AlgOfSize2 g y x) (hg : g ≤ g') : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  exact ⟨H, hH, ((polynomial_bound_properties2 _ Empty g g' H 0).1 hg hb), he⟩

theorem exists_point_expansion {n : ℕ} (X : DifferentialField n) : ∃ s, HasBoundedFieldGenerators s X.τ := by
  classical
  obtain ⟨S, hS⟩ := X.fg
  choose g hg using exists_alg_of_size X
  refine ⟨n + S.card + ∑ x ∈ S, g x, X.basis.1, by omega, S.card, by omega,
    fun i => (S.equivFin.symm i : X.K), fun i => ?_, ?_⟩
  · refine alg_of_size_mono2 (hg (S.equivFin.symm i : X.K)) ?_
    have := Finset.single_le_sum (f := g) (fun _ _ => Nat.zero_le _) (S.equivFin.symm i).2
    omega
  · have hr : Set.range (fun i => (S.equivFin.symm i : X.K)) = ↑S := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        exact (S.equivFin.symm i).2
      · intro hx
        exact ⟨S.equivFin ⟨x, hx⟩, by simp⟩
    simp only [gen, hr, hS]

theorem alg_of_size_trivial_coordinate {n : ℕ} (X : DifferentialField n) (s : ℕ) (x : X.K)
    (hx : x = 0 ∨ x = 1 ∨ ∃ l, X.τ l = x) : AlgOfSize2 (2 * s + 2) X.τ x := by
  let V : Option (Fin n) → MvPolynomial (Option (Fin n)) ℤ := MvPolynomial.X
  have hB := polynomial_bound_properties2 (Option (Fin n)) Empty
  have hV : ∀ o, Bounded2 1 (V o) := (hB 1 1 0 0).2.2.1
  have hInd2 : ∀ P, Bounded2 2 P → Bounded2 (2 * s + 2) P := fun P =>
    (hB 2 (2 * s + 2) P 0).1 (by omega)
  rcases hx with rfl | rfl | ⟨l, rfl⟩
  · exact ⟨V none, MvPolynomial.X_ne_zero _, hInd2 _ ((hB 1 2 (V none) 0).1 (by omega) (hV _)),
      by simp [V]⟩
  · have hC : Bounded2 1 (C 1 : MvPolynomial (Option (Fin n)) ℤ) :=
      (hB 1 1 0 0).2.2.2.1 1 (by norm_num)
    have h2 : Bounded2 2 (V none + -C 1) :=
      (hB 1 1 (V none) (-C 1)).2.2.2.2.2.1 (hV _) ((hB 1 1 (C 1) 0).2.2.2.2.1 hC)
    refine ⟨V none + -C 1, fun h0 => ?_, hInd2 _ h2, by simp [V]⟩
    have := congrArg (MvPolynomial.eval fun _ => (0 : ℤ)) h0
    simp [V] at this
  · have h2 : Bounded2 2 (V none + -V (some l)) :=
      (hB 1 1 (V none) (-V (some l))).2.2.2.2.2.1 (hV _) ((hB 1 1 (V (some l)) 0).2.2.2.2.1 (hV _))
    refine ⟨V none + -V (some l), fun h0 => ?_, hInd2 _ h2, by simp [V]⟩
    have := congrArg (MvPolynomial.eval fun o : Option (Fin n) => o.elim (1 : ℤ) fun _ => 0) h0
    simp [V] at this

theorem exists_injective_graded_generators {n : ℕ} (X : DifferentialField n) (s : ℕ) (hs : HasBoundedFieldGenerators s X.τ) :
    ∃ (d : ℕ) (y : Fin (d + 2) → X.K) (T : Fin n → Fin (d + 2)), Function.Injective y ∧ y 0 = 0 ∧
      y 1 = 1 ∧ gen y = ⊤ ∧ y ∘ T = X.τ ∧ X.StructuralData (2 * s + 2) y := by
  classical
  obtain ⟨_, hn, k, hk, w, hw, hgen⟩ := hs
  set A : Finset X.K :=
    (Finset.univ.image X.τ ∪ Finset.univ.image w).filter (fun x => x ≠ 0 ∧ x ≠ 1) with hA
  have hPair2 : ∀ l, X.τ l ≠ 0 ∧ X.τ l ≠ 1 := fun l => by
    have ht := X.basis.1.transcendental l
    exact ⟨fun h => ht (h ▸ isAlgebraic_zero), fun h => ht (h ▸ isAlgebraic_one)⟩
  have hTauMem12 : ∀ l, X.τ l ∈ A := fun l => by
    simp only [hA, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and]
    exact ⟨Or.inl ⟨l, rfl⟩, hPair2 l⟩
  have hNeBot : ∀ x ∈ A, x ≠ 0 ∧ x ≠ 1 := fun x hx => (Finset.mem_filter.1 hx).2
  let e : Fin A.card ≃ A := A.equivFin.symm
  let f : Fin A.card → X.K := fun j => (e j : X.K)
  let y : Fin (A.card + 2) → X.K :=
    Fin.cons (α := fun _ => X.K) 0 (Fin.cons (α := fun _ => X.K) 1 f)
  have hyAux13 : ∀ j, y j.succ.succ = f j := fun j => by simp [y]
  refine ⟨A.card, y, fun l => (e.symm ⟨X.τ l, hTauMem12 l⟩).succ.succ, ?_, by simp [y], ?_, ?_, ?_,
    ?_⟩
  · refine Fin.cons_injective_iff.2 ⟨?_, Fin.cons_injective_iff.2 ⟨?_, ?_⟩⟩
    · rintro ⟨i, hi⟩
      cases i using Fin.cases with
      | zero => simp at hi
      | succ j => exact (hNeBot _ (e j).2).1 (by simpa [f] using hi)
    · rintro ⟨j, hj⟩
      exact (hNeBot _ (e j).2).2 hj
    · exact Subtype.val_injective.comp e.injective
  · show Fin.cons (α := fun _ => X.K) 0 (Fin.cons (α := fun _ => X.K) 1 f) (Fin.succ 0) = 1
    simp
  · rw [eq_top_iff, ← hgen]
    refine IntermediateField.adjoin.mono _ _ _ ?_
    rintro _ ⟨l, rfl⟩
    by_cases h0 : w l = 0
    · exact ⟨0, by simp [y, h0]⟩
    by_cases h1 : w l = 1
    · exact ⟨Fin.succ 0, by simp [y, h1]⟩
    have hwAux5 : w l ∈ A := by
      simp only [hA, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
        true_and]
      exact ⟨Or.inr ⟨l, rfl⟩, h0, h1⟩
    exact ⟨(e.symm ⟨w l, hwAux5⟩).succ.succ, by rw [hyAux13]; simp [f]⟩
  · funext l
    simp only [Function.comp_apply, hyAux13, f, Equiv.apply_symm_apply]
  · refine ⟨?_, fun i => ?_⟩
    · have h1 := Finset.card_filter_le (Finset.univ.image X.τ ∪ Finset.univ.image w)
        (fun x => x ≠ 0 ∧ x ≠ 1)
      have h2 := Finset.card_union_le (Finset.univ.image X.τ) (Finset.univ.image w)
      have h3 := Finset.card_image_le (s := (Finset.univ : Finset (Fin n))) (f := X.τ)
      have h4 := Finset.card_image_le (s := (Finset.univ : Finset (Fin k))) (f := w)
      simp only [Finset.card_univ, Fintype.card_fin] at h3 h4
      rw [← hA] at h1
      omega
    · cases i using Fin.cases with
      | zero => exact alg_of_size_trivial_coordinate X s _ (Or.inl (by simp [y]))
      | succ i =>
        cases i using Fin.cases with
        | zero => exact alg_of_size_trivial_coordinate X s _ (Or.inr (Or.inl (by simp [y])))
        | succ j =>
          rw [hyAux13]
          have hm := (Finset.mem_filter.1 (e j).2).1
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hm
          rcases hm with ⟨l, hl⟩ | ⟨l, hl⟩
          · exact alg_of_size_trivial_coordinate X s _ (Or.inr (Or.inr ⟨l, hl⟩))
          · show AlgOfSize2 _ _ (e j : X.K)
            rw [← hl]
            exact alg_of_size_mono2 (hw l) (by omega)

end bounded_generating_coordinates

theorem bounded_generating_coordinates : BoundedGeneratingCoordinates := fun _ X =>
  ⟨bounded_generating_coordinates.exists_point_expansion X, fun s hs =>
      bounded_generating_coordinates.exists_injective_graded_generators X s hs⟩

end ArithmeticCore.MilnorWood2.Cone
