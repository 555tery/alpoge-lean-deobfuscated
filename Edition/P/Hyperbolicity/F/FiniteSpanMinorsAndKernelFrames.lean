/- Reading edition
Constructs spanning families of prescribed size, extracts a nonzero minor of full rank and
finds independent vectors annihilated by a normalized functional.
-/

import P.Hyperbolicity.P.PolynomialTangentMapsFromMinors

noncomputable section

open Matrix ArithmeticCore.Hyperbolic2 ArithmeticCore.Hyperbolic2.PolynomialTangentMaps

namespace ArithmeticCore.Hyperbolic2.Log2.FiniteSpanMinorsAndKernelFrames

private lemma exists_independent_spanning_family3 {c P : ℕ} (W : Submodule ℂ (ComplexVec P)) (hW : Module.finrank ℂ W = c + 1) :
    ∃ s : Fin (c + 1) → ComplexVec P, LinearIndependent ℂ s ∧ (∀ i, s i ∈ W) ∧
      Submodule.span ℂ (Set.range s) = W := by
  let b := Module.finBasisOfFinrankEq ℂ W hW
  refine ⟨fun i => (b i : ComplexVec P), b.linearIndependent.map' W.subtype (Submodule.ker_subtype W),
    fun i => (b i).2, ?_⟩
  have h : Set.range (fun i => (b i : ComplexVec P)) = W.subtype '' Set.range b := by
    rw [← Set.range_comp]; rfl
  rw [h, Submodule.span_image, b.span_eq, Submodule.map_top, Submodule.range_subtype]

theorem exists_spanning_family_of_finrank {c P : ℕ} (W : Submodule ℂ (ComplexVec P)) (hW : Module.finrank ℂ W = c + 1) :
    ∃ s : Fin (c + 1) → ComplexVec P, Submodule.span ℂ (Set.range s) = W := by
  obtain ⟨s, -, -, hs⟩ := exists_independent_spanning_family3 W hW
  exact ⟨s, hs⟩

theorem exists_nonzero_minor_of_span_finrank {c R P : ℕ} (V : Fin R → ComplexVec P)
    (hV : Module.finrank ℂ (Submodule.span ℂ (Set.range V)) = c + 1) :
    ∃ p : (Fin (c + 1) → Fin R) × (Fin (c + 1) → Fin P), (Matrix.of fun a b => V (p.1 a) (p.2 b)).det ≠ 0 := by
  obtain ⟨s, hli, hsAux3, -⟩ := exists_independent_spanning_family3 _ hV
  choose lam hLamBound using fun a => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hsAux3 a)
  obtain ⟨β, hβ⟩ := exists_minor_ne_zero_of_linear_independent s hli
  by_contra hDetZero3
  simp only [not_exists, not_not] at hDetZero3
  apply hβ
  have hM : (Matrix.of fun a b => s a (β b)) = Matrix.of lam * Matrix.of (fun i b => V i (β b)) := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.of_apply]
    rw [← hLamBound a]
    simp [Finset.sum_apply]
  rw [hM, ← Matrix.det_transpose, Matrix.transpose_mul, det_mul_cauchyBinet]
  refine Finset.sum_eq_zero fun p _ => ?_
  have h : (Matrix.of fun a b => (Matrix.of (fun i b => V i (β b)))ᵀ a (p b)) =
      (Matrix.of fun a b => V (p a) (β b))ᵀ := by
    ext a b; simp
  rw [h, Matrix.det_transpose, show (Matrix.of fun a b => V (p a) (β b)).det = 0 from hDetZero3 (p, β), mul_zero]

theorem exists_independent_kernel_family {c P : ℕ} (W : Submodule ℂ (ComplexVec P)) (hW : Module.finrank ℂ W = c + 1)
    (a e : ComplexVec P) (he : e ∈ W) (hae : a ⬝ᵥ e = 1) :
    ∃ f : Fin c → ComplexVec P, LinearIndependent ℂ f ∧ ∀ j, f j ∈ W ∧ a ⬝ᵥ f j = 0 := by
  let φ : W →ₗ[ℂ] ℂ :=
    { toFun := fun w => a ⬝ᵥ (w : ComplexVec P)
      map_add' := fun x y => by simp [dotProduct_add]
      map_smul' := fun r x => by simp [dotProduct_smul] }
  have hrange : LinearMap.range φ = ⊤ := by
    refine eq_top_iff.2 fun t _ => ⟨t • ⟨e, he⟩, ?_⟩
    simp [φ, dotProduct_smul, hae]
  have hk : Module.finrank ℂ (LinearMap.ker φ) = c := by
    have h := LinearMap.finrank_range_add_finrank_ker φ
    rw [hrange, finrank_top, Module.finrank_self, hW] at h
    omega
  let b := Module.finBasisOfFinrankEq ℂ (LinearMap.ker φ) hk
  refine ⟨fun j => ((b j : W) : ComplexVec P), ?_, fun j => ⟨(b j : W).2, ?_⟩⟩
  · exact (b.linearIndependent.map' (LinearMap.ker φ).subtype (Submodule.ker_subtype _)).map' W.subtype
      (Submodule.ker_subtype W)
  · have h := (b j).2
    rw [LinearMap.mem_ker] at h
    exact h

end ArithmeticCore.Hyperbolic2.Log2.FiniteSpanMinorsAndKernelFrames
