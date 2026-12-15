/- Reading edition
Defines the recursive height constant and combines factorization, splitting, size,
vanishing, and auxiliary polynomial hypotheses to derive the squarefree form height bound,
including degree zero.
-/

module
public import P.Arithmetic.S.SquarefreeFormHeightAssemblyInputs
public import P.Arithmetic.C.ComputableBoundsFromUniformExposure

@[expose] public section

noncomputable section
namespace ArithmeticCore.Gadget
open ArithmeticCore.HeightElimination

def auxiliaryLengthBound (s : ℕ) (estimates_of_tangent_lift kf : ℕ → ℕ) (d q t : ℕ) : ℕ :=
  requiredInstanceSize s (estimates_of_tangent_lift (auxiliaryLength s q t)) (kf (auxiliaryLength s q t)) d q t

def squarefreeHeightConstant (cF : ℕ → ℕ → ℕ → ℕ) (B importedBlockSize : ℕ → ℕ) (s : ℕ) (estimates_of_tangent_lift kf : ℕ → ℕ) (d q t : ℕ) : ℕ :=
  parameterBound4 cF s (estimates_of_tangent_lift (auxiliaryLength s q t)) d q t (B (importedBlockSize (auxiliaryLengthBound s estimates_of_tangent_lift kf d q t)))
    ((B (importedBlockSize (auxiliaryLengthBound s estimates_of_tangent_lift kf d q t)) + 1) * importedBlockSize (auxiliaryLengthBound s estimates_of_tangent_lift kf d q t))

theorem squarefree_height_bound_degree_zero (q : ℕ) (δ A : ℝ) : squarefreeFormHeightBound 0 q δ A :=
  fun _ _ _ h => absurd h Module.finrank_pos.ne'

theorem squarefree_height_bound_of_components {cF : ℕ → ℕ → ℕ → ℕ} {B importedBlockSize estimates_of_tangent_lift kf : ℕ → ℕ} {s q : ℕ} (hG : HeightBoundReduction) (hF : IntegralTupleConstruction cF)
    (hA : nullMembershipStatement) (hR : WittFormSplitting) (hS : InstanceSizeBounds) (hB : uniformIntegerVanishing B) (hO : numberFieldVanishingReduction importedBlockSize) (hc : auxiliaryPolynomialFamilyExists q s estimates_of_tangent_lift kf)
    (hq : 3 ≤ q) (d t : ℕ) : squarefreeFormHeightBound d q (1 / (t + 1)) (squarefreeHeightConstant cF B importedBlockSize s estimates_of_tangent_lift kf d q t) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact squarefree_height_bound_degree_zero _ _ _
  obtain ⟨h1, h2, h3, h4, h5, -, -, -, -⟩ := hS s (estimates_of_tangent_lift (auxiliaryLength s q t)) (kf (auxiliaryLength s q t)) d q t hd hq
  refine hG cF hF hA hR s _ _ d q t _ _ hd hq (hc _) ?_
  unfold auxiliaryLengthBound
  generalize requiredInstanceSize s (estimates_of_tangent_lift (auxiliaryLength s q t)) (kf (auxiliaryLength s q t)) d q t = k at h1 h2 h3 h4 h5 ⊢
  have hs := hO.1 k
  have hKLe : k ≤ importedBlockSize k := le_trans (by nlinarith) hs
  exact hO.2 d _ _ _ _ k _ _ h2 (by rw [Fintype.card_fin]; omega) (by omega) (Nat.succ_pos _) h5 h4
    (hB _ _ _ _ _ _
      (by rw [Fintype.card_prod, Fintype.card_fin]; nlinarith [Nat.mul_le_mul h2 (show d ≤ k by omega)])
      (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; nlinarith [show d ≤ k by omega])
      (by rw [Fintype.card_unit]; omega) (Nat.succ_pos _) (h5.trans hKLe) (h4.trans hKLe))

end ArithmeticCore.Gadget
