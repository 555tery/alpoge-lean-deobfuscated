/- Reading edition
Converts bounded homogeneous expansions into bounded coordinates and derives scaled height
bounds for coefficients expressing an element in a finite spanning family.
-/

module
public import P.Arithmetic.B.BoundedHomogeneousProductExpansions
public import P.Arithmetic.B.BoundedLinearSystemSolutions
public import P.Arithmetic.L.LocalIntegralSpanAndBasisBounds

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration
open ArithmeticCore.V.Vojta NumberField StatementData

variable {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [Algebra F K] {J : ℝ} {α : Type} [Fintype α]
  {e : α → K} {m : ℕ} {G : ℕ → ℕ} {i b : ℕ}

private theorem coeffs_eq_of_sum_smul_eq {L V : Type} [Field L] [AddCommGroup V] [Module L V] {M : ℕ} {β : Fin M → V}
    (hβ : LinearIndependent L β) {y z : Fin M → L}
    (h : ∑ j, y j • β j = ∑ j, z j • β j) : y = z := by
  have := Fintype.linearIndependent_iff.mp hβ (y - z) (by simp [sub_smul, Finset.sum_sub_distrib, h])
  exact funext fun j => sub_eq_zero.mp (this j)

private theorem exists_bounded_expansion_coords (hG : Good G) (hα : Nat.card α ≤ G^[i] b) (hm : m ≤ G^[i] b) {M : ℕ}
    {β : Fin M → K} {T : (Fin m → α) → Fin M → F} (hT : ∀ τ j, ht (T τ j) ≤ J)
    (hETBound : ∀ τ, ∏ l, e (τ l) = ∑ j, T τ j • β j) {w : K} (hw : HasBoundedHomogeneousExpansion F J e m (G^[i] b) w) :
    ∃ y : Fin M → F, (∀ j, (scaledHeightSize F J).size (y j) ≤ G^[i + 3] b) ∧ w = ∑ j, y j • β j := by
  obtain ⟨c, hc, rfl⟩ := hw
  refine ⟨fun j => ∑ τ, c τ * T τ j, fun j => ?_, ?_⟩
  · have hcard : (Finset.univ : Finset (Fin m → α)).card ≤ G^[i + 2] b :=
      hG.up (hG.card_univ_le_iterate (hG.natCard_fun_le_iterate (hG.natCard_fin_le_iterate hm) hα)) (by omega)
    refine (scaledHeightSize F J).val_sum_le_log_card hG hcard fun τ _ => (scaledHeightSize F J).val_prod_le_add hG
        (hG.up (hc τ) (by omega)) ?_
    have hT1 : (scaledHeightSize F J).size (T τ j) ≤ 1 :=
      scaled_height_size_le_iff.mpr (by rw [Nat.cast_one, one_mul]; exact (hT τ j).trans (le_max_right 1 J))
    exact hT1.trans hG.one_le_bound3
  · simp only [hETBound, Finset.smul_sum, Finset.sum_smul, smul_smul]
    exact Finset.sum_comm

theorem HasBoundedProductCoordinates.exists_bounded_span_coeffs (hG : Good G) (he : HasBoundedProductCoordinates F m e J)
    (hα : Nat.card α ≤ G^[i] b)
    (hm : m ≤ G^[i] b) {ι : Type*} [Fintype ι] (hι : Nat.card ι ≤ G^[i] b) {u : ι → K} {w : K}
    (hu : ∀ a, HasBoundedHomogeneousExpansion F J e m (G^[i] b) (u a)) (hw : HasBoundedHomogeneousExpansion F J e m (G^[i] b) w)
    (h : w ∈ Submodule.span F (Set.range u)) :
    ∃ c : ι → F, (∀ a, (scaledHeightSize F J).size (c a) ≤ G^[i + 10] b) ∧ w = ∑ a, c a • u a := by
  classical
  obtain ⟨M, β, hβ, hT⟩ := he
  choose T hTLe3 hETBound using hT
  choose y hy hyComb using fun a => exists_bounded_expansion_coords hG hα hm hTLe3 hETBound (hu a)
  obtain ⟨z, hz, hzeq⟩ := exists_bounded_expansion_coords hG hα hm hTLe3 hETBound hw
  set A : Matrix (Fin M) ι F := Matrix.of fun j a => y a j
  have hAAux2 : ∀ d : ι → F, ∑ a, d a • u a = ∑ j, (A.mulVec d) j • β j := by
    intro d
    simp only [hyComb, Finset.smul_sum, smul_smul, Matrix.mulVec, dotProduct, Finset.sum_smul, A, Matrix.of_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by rw [mul_comm]
  obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp h
  have hSolvable : ∃ c, A.mulVec c = z := ⟨d, coeffs_eq_of_sum_smul_eq hβ (by rw [← hAAux2 d, hd, hzeq])⟩
  obtain ⟨c, hc, hMemA⟩ := exists_bounded_solution hG (i := i + 3) (A := A)
    (hG.up hι (by omega)) (fun k l => hy l k) hz hSolvable
  refine ⟨c, fun a => hG.up (hc a) (by omega), ?_⟩
  rw [hAAux2, hMemA, ← hzeq]

end ArithmeticCore.FrobeniusProjectiveFiltration
