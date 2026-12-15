/- Reading edition
Identifies the height of a number field element with the height of its projective
coordinate pair and proves invariance under embeddings and conjugacy.
-/

import P.Arithmetic.T.TangentSystemHeightIteration
import P.Roth.H.HeightUnderExtensionsAndAutomorphisms

namespace ArithmeticCore.UniformExplicitBoundsForm.Reduction19
open NumberField Module IntermediateField
open StatementData (ht)

theorem ht_eq_affine_height_pair {K : Type} [Field K] [NumberField K] (x : K) : ht x = ArithmeticCore.Roth2.Subspace2.absoluteLogProjectiveHeight ![x, 1] := by
  have h1 : (![x, 1] : Fin 2 → K) ≠ 0 := fun h => one_ne_zero (congrFun h 1)
  rw [ht, ArithmeticCore.Roth2.Subspace2.absoluteLogProjectiveHeight, ArithmeticCore.Roth2.Subspace2.relative_log_height_eq_mul_height2 h1, Height.logHeight₁_eq_log_mulHeight₁,
    Height.mulHeight₁_eq_mulHeight]

theorem ht_map {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] (φ : K →+* L) (x : K) :
    ht (φ x) = ht x := by
  have hMapVec : (fun i => φ ((![x, 1] : Fin 2 → K) i)) = ![φ x, 1] := by
    funext i
    fin_cases i <;> simp
  rw [ht_eq_affine_height_pair, ht_eq_affine_height_pair, ← hMapVec, ArithmeticCore.Roth2.Subspace2.affine_height_embedding_invariant2 K L φ 2 ![x, 1]]

theorem ht_eq_of_minpoly_root {k F L : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
    [Field L] [NumberField L] [Algebra k L] (x : F) (r : L)
    (hr : ((minpoly k x).map (algebraMap k L)).IsRoot r) : ht r = ht x := by
  have hx : IsIntegral k x := Algebra.IsIntegral.isIntegral x
  have hmem : r ∈ (minpoly k x).aroots L := by
    rw [Polynomial.mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero hx))]
    exact hr
  set φ := (algHomAdjoinIntegralEquiv k hx).symm ⟨r, hmem⟩
  have hφ : φ (AdjoinSimple.gen k x) = r := algHomAdjoinIntegralEquiv_symm_apply_gen k hx _
  have hGenVal : (k⟮x⟯).val (AdjoinSimple.gen k x) = x := rfl
  rw [← hφ]
  refine (ht_map (φ : k⟮x⟯ →+* L) (AdjoinSimple.gen k x)).trans ?_
  calc ht (AdjoinSimple.gen k x) = ht ((k⟮x⟯).val (AdjoinSimple.gen k x)) :=
        (ht_map ((k⟮x⟯).val : k⟮x⟯ →+* F) _).symm
    _ = ht x := by rw [hGenVal]

end ArithmeticCore.UniformExplicitBoundsForm.Reduction19
