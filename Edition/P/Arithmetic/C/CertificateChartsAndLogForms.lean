/- Reading edition
Constructs a pair from certificate coordinates and a derivation basis, establishes chart
membership of coordinate ratios, and applies a criterion for logarithmic forms.
-/

import P.Arithmetic.C.CertificatePolynomialSpecialization

noncomputable section

namespace ArithmeticCore.SearchHeights2.CertificateHeightBoundStep

open MvPolynomial V.SchemeSetting2 V.Vojta Module StatementData

theorem poly_ne_zero_of_pderiv_ne_zero (hL : SignedPolynomialCorrectness) {K : Type} [CommRing K] (Q : SearchProcedure2) (a : K) (y : ℕ → K)
    (h1 : (Q.partialDerivative 0).val (prepend a y) ≠ 0) : Q.val (prepend Polynomial.X fun i => Polynomial.C (y i)) ≠ 0 := by
  intro hq
  let w : ℕ → Polynomial K := prepend Polynomial.X fun i => Polynomial.C (y i)
  change Q.val w = 0 at hq
  have hw : ((Polynomial.aeval a : Polynomial K →ₐ[K] K) : Polynomial K →+* K) ∘ w = prepend a y := by
    funext i
    cases i <;> simp [w]
  have hd := derivation_val_sum hL (Polynomial.derivative' (R := K)) w {0} ?_ Q
  · rw [hq, map_zero, Finset.sum_singleton] at hd
    have h2 : (Q.partialDerivative 0).val w = 0 := by simpa [w] using hd.symm
    have h3 := ringHom_map_val ((Polynomial.aeval a : Polynomial K →ₐ[K] K) : Polynomial K →+* K) w (Q.partialDerivative 0)
    rw [h2, hw, map_zero] at h3
    exact h1 h3.symm
  · intro i hi
    cases i with
    | zero => simp at hi
    | succ i => simp [w]

theorem regularAt_of_mem_chart (P : Pair) (b : Fin (P.M + 1)) (q : PrimeSpectrum (P.chart2 b)) {y : P.K}
    (h : y ∈ P.chart2 b) : P.RegularAt2 b q y :=
  ⟨1, (Ideal.ne_top_iff_one _).1 q.isPrime.ne_top, by simpa using h⟩

variable {c : Certificate} {N : ℕ} {T : List ℕ} {η : ℕ → ℂ} (hWitness : c.IsValidCertificate N T η) (hT : ∀ i ∈ T, i < N)

include hWitness in
theorem length_pred_add_one : c.2.1.length - 1 + 1 = c.2.1.length := by
  have := hWeightPos hWitness
  omega

abbrev pair2 (δ : Basis (Fin T.length) (coordField c N T η) (Derivation ℚ (coordField c N T η) (coordField c N T η))) : Pair where
  K := coordField c N T η
  M := c.2.1.length - 1
  x j := coordElem c N T η j
  x_zero := by
    show coordElem c N T η ((0 : Fin _) : ℕ) = 1
    rw [Fin.val_zero]
    exact Subtype.ext hWitness.2.1
  x_ne b h := (hWitness.2.2.2.1 b (by have := b.2; have := hWeightPos hWitness; omega)).1 (congrArg Subtype.val h)
  auxProof := adjoin_fin_field_coords_eq_top c N T η (length_pred_add_one hWitness)
  n := T.length
  shiftDerivation := δ
  r := 1
  g _ := 1
  deg _ := 0
  homogeneous _ := isHomogeneous_one _ _
  proper := ⟨0, by simp⟩

variable (δ : Basis (Fin T.length) (coordField c N T η) (Derivation ℚ (coordField c N T η) (coordField c N T η)))
  (hδ : ∀ l a, δ l (etaElem hWitness hT a) = if l = a then 1 else 0)

theorem coord_div_mem_chart (b : Fin ((pair2 hWitness δ).M + 1)) (j : ℕ) :
    coordElem c N T η j / coordElem c N T η b ∈ (pair2 hWitness δ).chart2 b := by
  by_cases h : j < (pair2 hWitness δ).M + 1
  · exact Algebra.subset_adjoin ⟨⟨j, h⟩, rfl⟩
  · rw [field_coord_eq_zero_of_ge c N T η (by have := hWeightPos hWitness; have h2 : ¬ j < c.2.1.length - 1 + 1 := h; omega), zero_div]
    exact zero_mem _

include hδ in
theorem is_log_form_of_certificate (hL : SignedPolynomialCorrectness) (hLAuxiliary2 : PairLogFormCriterion) {i : ℕ} (hi : i < T.length + 1) :
    (pair2 hWitness δ).IsLogForm2 c.2.2.2.1 0 (fieldFormValue c N T η i) := by
  apply hLAuxiliary2
  intro b q
  have hb : (b : ℕ) < c.2.1.length := by
    have h2 : (b : ℕ) < c.2.1.length - 1 + 1 := b.2
    have := hWeightPos hWitness
    omega
  refine ⟨_, fun a => ((((c.2.2.2.2.2.2.getD i []).getD b (0, [])).1 : ℕ) + 1 : coordField c N T η)⁻¹ *
      (((c.2.2.2.2.2.2.getD i []).getD b (0, [])).2[a]).1.val (fun j => coordElem c N T η j / coordElem c N T η b),
    fun a k l => coordElem c N T η (((((c.2.2.2.2.2.2.getD i []).getD b (0, [])).2[a]).2.getD k []).getD l 0) /
      coordElem c N T η b, fun a => regularAt_of_mem_chart _ _ _ ?_, fun a k l => regularAt_of_mem_chart _ _ _ ?_,
    field_form_chart_expansion hWitness hT δ hδ hL hi hb⟩
  · refine mul_mem ?_ (val_mem_subalgebra _ _ (fun j => coord_div_mem_chart hWitness δ b j) _)
    have e : ((((c.2.2.2.2.2.2.getD i []).getD b (0, [])).1 : ℕ) + 1 : coordField c N T η)⁻¹ =
        algebraMap ℚ (coordField c N T η) ((((c.2.2.2.2.2.2.getD i []).getD b (0, [])).1 : ℚ) + 1)⁻¹ := by
      simp
    rw [e]
    exact Subalgebra.algebraMap_mem _ _
  · exact coord_div_mem_chart hWitness δ b _

end ArithmeticCore.SearchHeights2.CertificateHeightBoundStep
