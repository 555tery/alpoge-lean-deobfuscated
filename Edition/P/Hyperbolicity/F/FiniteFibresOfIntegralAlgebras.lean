/- Reading edition
Shows that k-algebra maps of a finite-type integral algebra into ℂ over a fixed base map
form a finite set, and that every nonzero integral element divides some nonzero base
element.
-/

import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.CosetCover

namespace ArithmeticCore.Hyperbolic2.ComplexPointApproximation

theorem finite_algHom_fibre_of_integral (k R A : Type*) [Field k] [CommRing R] [CommRing A] [Algebra k ℂ]
    [Algebra k A] [Algebra R A] [Algebra.FiniteType k A] [Algebra.IsIntegral R A] (φ : R →+* ℂ) :
    {w : A →ₐ[k] ℂ | (w : A →+* ℂ).comp (algebraMap R A) = φ}.Finite := by
  classical
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra k A).FG)
  choose P hPSpec22 hP using fun x : A => (Algebra.IsIntegral.isIntegral (R := R) x)
  let T : Set (s → ℂ) := Set.univ.pi fun x => ((((P x).map φ).roots.toFinset : Finset ℂ) : Set ℂ)
  have hT : T.Finite := Set.Finite.pi fun x => Finset.finite_toSet _
  refine (Set.Finite.preimage (f := fun (w : A →ₐ[k] ℂ) (x : s) => w x)
    (fun w₁ _ w₂ _ h => AlgHom.ext_of_adjoin_eq_top hs fun x hx => congr_fun h ⟨x, hx⟩) hT).subset
    ?_
  intro w hw
  rw [Set.mem_ofPred_eq] at hw
  simp only [Set.mem_preimage, Set.mem_univ_pi, T, Finset.mem_coe, Multiset.mem_toFinset]
  intro x
  rw [Polynomial.mem_roots ((hPSpec22 x).map φ).ne_zero, Polynomial.IsRoot, Polynomial.eval_map, ← hw]
  have := Polynomial.hom_eval₂ (P x) (algebraMap R A) (w : A →+* ℂ) x
  rw [hP x, map_zero] at this
  exact this.symm

theorem exists_separating_element_of_finite (k A : Type*) [Field k] [Infinite k] [CommRing A] [Algebra k A]
    [Algebra k ℂ] (z : A →ₐ[k] ℂ) {F : Set (A →ₐ[k] ℂ)} (hF : F.Finite) :
    ∃ u : A, ∀ w ∈ F, w ≠ z → w u ≠ z u := by
  classical
  let K : (A →ₐ[k] ℂ) → Submodule k A := fun w => LinearMap.ker (w.toLinearMap - z.toLinearMap)
  let s : Finset (Submodule k A) := (hF.toFinset.filter (· ≠ z)).image K
  have hs : ⊤ ∉ s := by
    simp only [s, Finset.mem_image, Finset.mem_filter, Set.Finite.mem_toFinset, not_exists,
      not_and]
    rintro w ⟨-, hwz⟩ htop
    apply hwz
    ext a
    have : a ∈ K w := htop ▸ Submodule.mem_top
    simpa [K, sub_eq_zero] using this
  obtain ⟨u, hu⟩ := (Set.ne_univ_iff_exists_notMem _).1 (Subspace.biUnion_ne_univ_of_top_notMem hs)
  refine ⟨u, fun w hw hwz hwu => hu ?_⟩
  simp only [Set.mem_iUnion]
  exact ⟨K w, Finset.mem_image_of_mem K (by simp [hw, hwz]), by simp [K, hwu]⟩

theorem exists_base_multiple_of_integral {R A : Type*} [CommRing R] [CommRing A] [IsDomain A] [Algebra R A]
    {h : A} (hh : h ≠ 0) (hint : IsIntegral R h) :
    ∃ N : R, N ≠ 0 ∧ h ∣ algebraMap R A N := by
  classical
  have : Nontrivial R := (algebraMap R A).domain_nontrivial
  have hex : ∃ n, ∃ P : Polynomial R, P.Monic ∧ P.natDegree = n ∧ Polynomial.aeval h P = 0 := by
    obtain ⟨P, hPSpec22, hP⟩ := hint
    exact ⟨_, P, hPSpec22, rfl, by rwa [Polynomial.aeval_def]⟩
  obtain ⟨P, hPSpec22, hNatDegEq, hP⟩ := Nat.find_spec hex
  refine ⟨P.coeff 0, fun h0 => ?_, ?_⟩
  · obtain ⟨S, rfl⟩ := Polynomial.X_dvd_iff.2 h0
    have hS3 : S.Monic := Polynomial.monic_X.of_mul_monic_left hPSpec22
    have hS : Polynomial.aeval h S = 0 := by
      rw [map_mul, Polynomial.aeval_X] at hP
      exact (mul_eq_zero.1 hP).resolve_left hh
    have hdeg : S.natDegree < Nat.find hex := by
      rw [← hNatDegEq, Polynomial.monic_X.natDegree_mul hS3, Polynomial.natDegree_X]
      omega
    exact Nat.find_min hex hdeg ⟨S, hS3, rfl, hS⟩
  · refine ⟨-Polynomial.aeval h P.divX, ?_⟩
    have := congrArg (Polynomial.aeval h) (Polynomial.X_mul_divX_add P)
    rw [hP, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at this
    rw [mul_neg, eq_neg_iff_add_eq_zero, add_comm]
    exact this

end ArithmeticCore.Hyperbolic2.ComplexPointApproximation
