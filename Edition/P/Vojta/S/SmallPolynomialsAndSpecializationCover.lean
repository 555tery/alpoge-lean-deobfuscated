/- Reading edition
Shows a weighted homogeneous integer polynomial is small with bound given by total degree
plus coefficient size, and combines model components to derive the specialization cover
statement.
-/

module
public import P.Vojta.B.BlockHeightBoundAssembly

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.CenteredGaussianCombinations
open HeightFunctions MvPolynomial

theorem small_of_weighted_homogeneous {ι B : Type} [DecidableEq B] (β : ι → B) (H : MvPolynomial ι ℤ)
    (h : ∃ k : B → ℕ, H.IsWeightedHomogeneous (fun l => Pi.single (β l) 1) k) :
    Small2 β (H.totalDegree + H.support.sup fun α => (H.coeff α).natAbs) H := by
  refine ⟨h, Nat.le_add_right _ _, fun α => ?_⟩
  by_cases hα : α ∈ H.support
  · exact (Finset.le_sup (f := fun α => (H.coeff α).natAbs) hα).trans (Nat.le_add_left _ _)
  · rw [MvPolynomial.notMem_support_iff.mp hα]
    simp

theorem specialization_cover_from_models_holds : specializationCoverFromModels := by
  intro components exit S lead hlead
  obtain ⟨k, M, hM⟩ := components S lead hlead
  refine ⟨k, M, fun G => ?_⟩
  choose e H hHNeZero5 hHs hExit2 using fun j => exit S lead hlead (M j) (G j)
  choose w hw using fun j => (hHs j).1
  refine ⟨_, ∏ j, H j, Finset.prod_ne_zero_iff.mpr fun j _ => hHNeZero5 j,
    small_of_weighted_homogeneous _ _
      ⟨∑ j, w j, IsWeightedHomogeneous.prod _ _ _ fun j _ => hw j⟩, ?_⟩
  intro F _ _ x v hx hn hH
  obtain ⟨j, φ, hφ⟩ := hM F x v hx hn
  have hxj : aeval (x ∘ Sum.inl) (H j) ≠ 0 := by
    rw [map_prod] at hH
    exact Finset.prod_ne_zero_iff.mp hH j (Finset.mem_univ j)
  have hVal2 : (fun s => φ ((M j).gen (.inl s))) = x ∘ Sum.inl := funext fun s => hφ (.inl s)
  obtain ⟨z, hG, hq, hX⟩ := hExit2 j F φ (hVal2 ▸ hxj)
  exact ⟨j, z, hG, hq, fun l => (hX l).imp fun _ h => h.trans (hφ l)⟩

end ArithmeticCore.V.CenteredGaussianCombinations
