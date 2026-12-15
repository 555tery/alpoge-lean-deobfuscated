/- Reading edition
Uses positive and negative weight filtrations to bound Witt coefficients and proves that a
truncated linear combination splits into a substitution and a relation correction.
-/

import P.ExplicitBounds.W.WittFinitePlaceResidualFamilies
import P.CoordinateModels.R.ReindexingAndWeightFiltrations
import P.CoordinateModels.W.WittTaylorOperatorsAndTranslation
import P.CoordinateModels.W.WittAdditionPullbackVariables
import Q.AdditionalResults.T.TeichmullerScalingAndFilteredWitt

noncomputable section
namespace ArithBounds.SubspaceTheorem2.AuxiliaryPolynomial
open ArithmeticCore ArithmeticCore.Roth2 ArithmeticCore.Roth2.Subspace2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore

section ImportedGeneralCase
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem truncate_map_ev_wittVariables {ι S : Type} [CommRing S] [Algebra K S] (n : ℕ) (z : CoordinateFamily p ι S)
    (l : ι) :
    WittVector.truncate n (WittVector.map (ev K (fun _ : ι => n) z : CoordPolynomial K (fun _ : ι => n) →+* S)
      (wittVariables p (fun _ : ι => n) K l)) = WittVector.truncate n (z l) := by
  refine AdditionPullback.truncate_eq_iff_coeff.2 fun j hj => ?_
  rw [WittVector.map_coeff]
  show ev K (fun _ : ι => n) z ((wittVariables p (fun _ : ι => n) K l).coeff j) = _
  rw [show (wittVariables p (fun _ : ι => n) K l).coeff j =
      X (⟨(l, j), hj⟩ : CoordIndex fun _ : ι => n) from dif_pos hj]
  exact ev_X z _

private theorem map_ev_map_C3 {ι S : Type} [CommRing S] [Algebra K S] (dep : ι → ℕ) (z : CoordinateFamily p ι S)
    (c : WittVector p K) :
    WittVector.map (ev K dep z : CoordPolynomial K dep →+* S) (WittVector.map (C : K →+* CoordPolynomial K dep) c) =
      WittVector.map (algebraMap K S) c := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
  exact aeval_C _ _

private theorem constant_witt_degree_zero {ι : Type} {dep : ι → ℕ} (Φ : WittAuxiliary.Filtration2 (CoordPolynomial K dep))
    (hΦ : ∀ c : K, C c ∈ Φ.F 0) (m : ℕ)
    (c : WittVector p K) : WittAuxiliary.HasWittDegreeBound Φ 0 m (WittVector.map (C : K →+* CoordPolynomial K dep) c) := fun j _ => by
  rw [WittVector.map_coeff, zero_mul]
  exact hΦ _

private theorem witt_degree_bound_linear_combination {ι κ : Type} [Fintype κ] {dep : ι →
    ℕ} (Φ : WittAuxiliary.Filtration2 (CoordPolynomial K dep))
    (hΦ : ∀ c : K, C c ∈ Φ.F 0) {γ : ℤ} {m : ℕ} (c : κ → WittVector p K)
    (w : κ → WittVector p (CoordPolynomial K dep))
    (hw : ∀ b, WittAuxiliary.HasWittDegreeBound Φ γ m (w b)) : WittAuxiliary.HasWittDegreeBound Φ γ m
        (∑ b, WittVector.map (C : K →+* CoordPolynomial K dep) (c b) * w b) :=
  WittAuxiliary.HasWittDegreeBound.sum2 fun b _ => ((constant_witt_degree_zero Φ hΦ m (c b)).mul (hw b)).of_eq2 (zero_add γ)

private theorem witt_degree_bound_map_ev_variable {ι ι' : Type} {depPrime : ι' →
    ℕ} (Φ : WittAuxiliary.Filtration2 (CoordPolynomial K depPrime))
    {γ : ℤ} {m : ℕ}
    (z : CoordinateFamily p ι (CoordPolynomial K depPrime)) (l : ι) (h : WittAuxiliary.HasWittDegreeBound Φ γ m (z l)) :
    WittAuxiliary.HasWittDegreeBound Φ γ m (WittVector.map (ev K (fun _ : ι => m + 1) z :
        CoordPolynomial K (fun _ : ι => m + 1) →+* CoordPolynomial K depPrime)
      (wittVariables p (fun _ : ι => m + 1) K l)) := fun j hj => by
  rw [AdditionPullback.truncate_eq_iff_coeff.1 (truncate_map_ev_wittVariables (m + 1) z l) j (Nat.lt_succ_of_le hj)]
  exact h j hj

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem witt_variable_weight_degree_one (m : ℕ) (l : ι) :
    WittAuxiliary.HasWittDegreeBound (weightFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m
        (wittVariables p (fun _ : ι => m + 1) K l) :=
  (genericWitt_degreeBound (p := p) (dep := fun _ : ι => m + 1) (K := K) Finset.univ l m).of_eq2 (by simp)

private theorem witt_variables_neg_weight_degree_bound2 (m : ℕ) (l : ι) :
    WittAuxiliary.HasWittDegreeBound (WittAuxiliary.weightFiltration2 K fun v : CoordIndex (fun _ : ι => m + 1) =>
        -(scaledCoordWeight p (m + 1) Finset.univ v : ℤ)) (-1) m
      (wittVariables p (fun _ : ι => m + 1) K l) := by
  intro j hj
  have hj' : j < m + 1 := Nat.lt_succ_of_le hj
  rw [show (wittVariables p (fun _ : ι => m + 1) K l).coeff j =
      X (⟨(l, j), hj'⟩ : CoordIndex fun _ : ι => m + 1) from dif_pos hj']
  have h := WittAuxiliary.X_mem_weightFiltration (R := K) (fun v : CoordIndex (fun _ : ι => m + 1) =>
      -(scaledCoordWeight p (m + 1) Finset.univ v : ℤ))
    ⟨(l, j), hj'⟩
  have hw : (-(scaledCoordWeight (dep := fun _ : ι => m + 1) p (m + 1) Finset.univ ⟨(l, j), hj'⟩ : ℤ)) =
      -1 * (p : ℤ) ^ j := by
    simp [scaledCoordWeight]
  rwa [hw] at h

private theorem weight_at_most_of_filtration_mem {m : ℕ} {P : CoordPolynomial K fun _ : ι => m + 1} {x : ℤ} {γ : ℝ}
    (hP : P ∈ (weightFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F x)
    (hx : (x : ℝ) * p / (p : ℝ) ^ (m + 1) ≤ γ) :
    P ∈ weightAtMost p (fun _ : ι => m + 1) K 1 γ := by
  have h := SevenSlotEmbedding.mem_weightAtMost_of_filtration (p := p) (fun _ => le_rfl) hP
  simp only [SevenSlotEmbedding.indicatorWeight_univ] at h
  exact mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 h a ha).trans hx

private theorem coeff_weight_of_witt_degree_bound {m : ℕ} {z : WittVector p (CoordPolynomial K fun _ : ι => m + 1)} {c : ℕ}
    (hz : WittAuxiliary.HasWittDegreeBound (weightFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ) (c : ℤ) m z) {l : ℕ}
    (hl : l < m + 1) :
    z.coeff l ∈ weightAtMost p (fun _ : ι => m + 1) K 1 (c * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1))) :=
  weight_at_most_of_filtration_mem (hz l (Nat.le_of_lt_succ hl)) (le_of_eq (by push_cast; ring))

private theorem coeff_exactWeight_of_two_bounds {m : ℕ} {z : WittVector p (CoordPolynomial K fun _ : ι => m + 1)}
    (hu : WittAuxiliary.HasWittDegreeBound (weightFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m z)
    (hd : WittAuxiliary.HasWittDegreeBound (WittAuxiliary.weightFiltration2 K fun v : CoordIndex (fun _ : ι => m + 1) =>
        -(scaledCoordWeight p (m + 1) Finset.univ v : ℤ)) (-1) m z)
    {l : ℕ} (hl : l < m + 1) :
    z.coeff l ∈ exactWeight p (fun _ : ι => m + 1) K 1 ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1)) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have h1 := hu l (Nat.le_of_lt_succ hl)
  have h2 := hd l (Nat.le_of_lt_succ hl)
  rw [show (1 : ℤ) * (p : ℤ) ^ l = ((p ^ l : ℕ) : ℤ) by push_cast; ring] at h1
  rw [show (-1 : ℤ) * (p : ℤ) ^ l = -((p ^ l : ℕ) : ℤ) by push_cast; ring] at h2
  have hFiltrationCondition := WittAuxiliary.mem_weightFiltration_iff_degree.1 h1
  have h2' := WittAuxiliary.mem_negWeightFiltration_iff_order.1 h2
  refine mem_exactWeight_iff.2 fun a ha => ?_
  have hw : Finsupp.weight (scaledCoordWeight p (m + 1) Finset.univ) a = p ^ l :=
      le_antisymm (hFiltrationCondition a ha) (h2' a ha)
  have h3 := scaled_weight_eq_index_weight_mul (p := p) (dep := fun _ : ι => m + 1) (n := m + 1)
      (fun _ => le_rfl) Finset.univ a
  simp only [SevenSlotEmbedding.indicatorWeight_univ, hw] at h3
  push_cast at h3
  rw [eq_div_iff (by positivity), pow_succ]
  linear_combination (-1 : ℝ) * h3

end ImportedGeneralCase

section Points
variable (p : ℕ) [Fact p.Prime] (N q d t : ℕ) {R : Type} [CommRing R]

private theorem is_unit_det_map_of_coeff_zero_ne_zero (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (hDetCoeffNeZero3 : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0) (i : Fin d)
    (f : Fin q) :
    IsUnit ((B f).map (σ i)).det := by
  have h : ((B f).map (σ i)).det = σ i (B f).det := ((σ i).map_det (B f)).symm
  rw [h]
  exact WittVector.isUnit_of_coeff_zero_ne_zero _ (hDetCoeffNeZero3 i f)

theorem inverse_matrix_det_coeff_zero_ne (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (hDetCoeffNeZero3 : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0) (i : Fin d)
    (f : Fin q) :
    (inverseWittMatrix p N q d σ B i f).det.coeff 0 ≠ 0 := by
  intro h0
  have h := congrArg (fun x : WittVector p (PrimeCoordinates.PrimeFieldClosure p) => x.coeff 0)
    (Matrix.det_nonsing_inv_mul_det _ (is_unit_det_map_of_coeff_zero_ne_zero p N q d σ B hDetCoeffNeZero3 i f))
  simp only [WittVector.mul_coeff_zero, WittVector.one_coeff_zero] at h
  unfold inverseWittMatrix at h0
  rw [h0, zero_mul] at h
  exact zero_ne_one h

private theorem scaled_y_combination_degree_bound (M : ℤ) (i : Fin d) (g : Fin q)
    (a : Fin (N - 1) → WittVector p (PrimeCoordinates.PrimeFieldClosure p)) (k : Fin N) :
    WittAuxiliary.HasWittDegreeBound (weightFiltration p (fun _ : PresentationVariable N q d × Fin d =>
        wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (wittOrder N q t + 1)
      Finset.univ) 1 (wittOrder N q t) (rescaledWittLinearCombination p N q d t M i g a k) :=
  witt_degree_bound_linear_combination _ (fun c => WittAuxiliary.C_mem_weightFiltration _ c) _ _ fun b =>
      witt_variable_weight_degree_one _ _

theorem scaled_y_coeff_mem_weightAtMost (M : ℤ) (i : Fin d) (g : Fin q)
    (a : Fin (N - 1) → WittVector p (PrimeCoordinates.PrimeFieldClosure p)) (k : Fin N) {l : ℕ} (hl : l < wittOrder N q t + 1) :
    (rescaledWittLinearCombination p N q d t M i g a k).coeff l ∈ weightAtMost p (fun _ :
        PresentationVariable N q d × Fin d => wittOrder N q t + 1)
      (PrimeCoordinates.PrimeFieldClosure p) 1 ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (wittOrder N q t + 1)) := by
  have h := coeff_weight_of_witt_degree_bound (c := 1) (scaled_y_combination_degree_bound p N q d t M i g a k) hl
  rwa [Nat.cast_one, one_mul] at h

theorem matrix_action_coeff_mem_weightAtMost {K : Type} [Field K] {m : ℕ}
    (matrix2 : Matrix (Fin N) (Fin N) (WittVector p K)) (k : Fin N) {l : ℕ}
    (hl : l < m + 1) :
    (matrixActionFamily p K m N matrix2 k).coeff l ∈ weightAtMost p (fun _ : Fin N => m + 1) K 1
        ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1)) := by
  have h := coeff_weight_of_witt_degree_bound (c := 1)
    (witt_degree_bound_linear_combination _ (fun c => WittAuxiliary.C_mem_weightFiltration _ c) (matrix2 k) _ fun b =>
        witt_variable_weight_degree_one (p := p) (K := K) m b) hl
  rwa [Nat.cast_one, one_mul] at h

theorem y_combination_coeff_mem_weightAtMost (i : Fin d) (a : Fin (N - 1) → WittVector p (PrimeCoordinates.PrimeFieldClosure p))
    (j : Fin N) {l : ℕ}
    (hl : l < wittOrder N q t + 1) :
    (wittLinearCombination p N q d (wittOrder N q t + 1) i a j).coeff l ∈
      weightAtMost p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) 1
        ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (wittOrder N q t + 1)) := by
  have h := coeff_weight_of_witt_degree_bound (c := 1)
    (witt_degree_bound_linear_combination _ (fun c => WittAuxiliary.C_mem_weightFiltration _ c) a _ fun b =>
        witt_variable_weight_degree_one (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) (ι :=
            PresentationVariable N q d × Fin d) _ (PresentationVariable.y b j, i)) hl
  rwa [Nat.cast_one, one_mul] at h

theorem formal_correction_coeff_exactWeight (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ) (i : Fin d) (g : Fin q)
    (a : Fin (N - 1) → WittVector p (PrimeCoordinates.PrimeFieldClosure p)) (j : Fin N) {l : ℕ} (hl : l < wittOrder N q t + 1) :
    (formalFinitePlaceResidualFamily p N q d t σ B M i g a j).coeff l ∈
      exactWeight p (fun _ : PresentationEquation N q d × Fin d => wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) 1
        ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (wittOrder N q t + 1)) :=
  coeff_exactWeight_of_two_bounds
    (witt_degree_bound_linear_combination _ (fun c => WittAuxiliary.C_mem_weightFiltration _ c) _ _ fun k =>
      witt_degree_bound_linear_combination _ (fun c => WittAuxiliary.C_mem_weightFiltration _ c) a _ fun b =>
          witt_variable_weight_degree_one (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) (ι :=
              PresentationEquation N q d × Fin d) _ _)
    (witt_degree_bound_linear_combination _ (fun c => WittAuxiliary.C_mem_weightFiltration _ c) _ _ fun k =>
      witt_degree_bound_linear_combination _ (fun c => WittAuxiliary.C_mem_weightFiltration _ c) a _ fun b =>
          witt_variables_neg_weight_degree_bound2 (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) (ι :=
              PresentationEquation N q d × Fin d) _ _) hl

private theorem map_ev_linear_combination {K : Type} [Field K] {ι ι' κ : Type} [Fintype κ] (dep : ι → ℕ)
    (depPrime : ι' → ℕ)
    (z : CoordinateFamily p ι (CoordPolynomial K depPrime)) (c : κ → WittVector p K) (w : κ → WittVector p (CoordPolynomial K dep)) :
    WittVector.map (ev K dep z : CoordPolynomial K dep →+* CoordPolynomial K depPrime)
        (∑ b, WittVector.map (C : K →+* CoordPolynomial K dep) (c b) * w b) =
      ∑ b, WittVector.map (C : K →+* CoordPolynomial K depPrime) (c b) * WittVector.map
          (ev K dep z : CoordPolynomial K dep →+* CoordPolynomial K depPrime) (w b) := by
  simp only [map_sum, map_mul, map_ev_map_C3, MvPolynomial.algebraMap_eq]

theorem substitution_coeff_mem_weightAtMost (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ) (i : Fin d) (g : Fin q)
    (a : Fin (N - 1) → WittVector p (PrimeCoordinates.PrimeFieldClosure p)) (j : Fin N) {l : ℕ} (hl : l < wittOrder N q t + 1) :
    (inverseMatrixScaledFamily p N q d t σ B M i g a j).coeff l ∈
      weightAtMost p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) 1
        ((substitutionPower N q t + 1) * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (wittOrder N q t + 1))) := by
  have hz : WittAuxiliary.HasWittDegreeBound (weightFiltration p (fun _ : PresentationVariable N q d × Fin d =>
      wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
      (wittOrder N q t + 1) Finset.univ)
      ((substitutionPower N q t + 1 : ℕ) : ℤ) (wittOrder N q t) (inverseMatrixScaledFamily p N q d t σ B M i g a j) := by
    simp only [inverseMatrixScaledFamily, matrixActionFamily, CoordinateFamily.map, AlgHom.toRingHom_eq_coe, map_ev_linear_combination]
    exact witt_degree_bound_linear_combination _ (fun c => WittAuxiliary.C_mem_weightFiltration _ c) _ _ fun k =>
        witt_degree_bound_map_ev_variable _ _ _
      ((((witt_variable_weight_degree_one _ _).pow _).mul (scaled_y_combination_degree_bound p N q d t M i g a k)).of_eq2
          (by push_cast; ring))
  have h := coeff_weight_of_witt_degree_bound hz hl
  push_cast at h
  exact h

private theorem sum_mul_eq_transformed_sum_add_remainder {A : Type} [CommRing A] {N n : ℕ} (c : Fin N → A)
    (β : Fin N → Fin N → A)
    (scaleFactor11 inverseScale : A) (u : Fin N → A) (a : Fin n → A) (y : Fin n → Fin N → A) (y' : Fin N → Fin n → A)
    (j : Fin N)
    (hm : scaleFactor11 * inverseScale = 1) (hLeftInverseRow2 : ∀ l, ∑ k, c k * β k l = if j = l then 1 else 0) :
    ∑ b, a b * y b j = ∑ k, c k * (u k * ∑ b, scaleFactor11 * a b * y' k b) +
      ∑ k, c k * scaleFactor11 * ∑ b, a b * (inverseScale * ∑ l, β k l * y b l - u k * y' k b) := by
  have h1 : ∀ k, c k * (u k * ∑ b, scaleFactor11 * a b * y' k b) +
      c k * scaleFactor11 * ∑ b, a b * (inverseScale * ∑ l, β k l * y b l - u k * y' k b) =
      ∑ b, a b * ∑ l, c k * β k l * y b l := by
    intro k
    have h2 : ∀ b, c k * (u k * (scaleFactor11 * a b * y' k b)) +
        c k * scaleFactor11 * (a b * (inverseScale * ∑ l, β k l * y b l - u k * y' k b)) = a b * ∑ l,
            c k * β k l * y b l := by
      intro b
      have hs : ∑ l, c k * β k l * y b l = c k * ∑ l, β k l * y b l := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [hs]
      linear_combination (c k * a b * ∑ l, β k l * y b l) * hm
    have e1 : c k * (u k * ∑ b, scaleFactor11 * a b * y' k b) = ∑ b, c k * (u k * (scaleFactor11 * a b * y' k b)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
    have e2 : c k * scaleFactor11 * ∑ b, a b * (inverseScale * ∑ l, β k l * y b l - u k * y' k b) =
        ∑ b, c k * scaleFactor11 * (a b * (inverseScale * ∑ l, β k l * y b l - u k * y' k b)) := by
      rw [Finset.mul_sum]
    rw [e1, e2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => h2 b
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  have h3 : ∀ l, ∑ k, c k * β k l * y b l = (if j = l then 1 else 0) * y b l := by
    intro l
    rw [← Finset.sum_mul, hLeftInverseRow2 l]
  simp only [h3, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

private theorem witt_relation_scaled_y_eq (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (matrixIndex : Fin d → Fin q) (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N)
    (i : Fin d)
    (g : Fin q) (k : Fin N) (b : Fin (N - 1)) :
    wittRelationFamily2 p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (wittOrder N q t + 1) (finitePlaceRelationIndex N q d g k b, i) =
      (M : WittVector p (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ :
          PresentationVariable N q d × Fin d => wittOrder N q t + 1)) ^ substitutionPower N q t *
          ∑ l, WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p)
              fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1) (σ i (B g k l)) *
            wittVariables p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1)
                (PrimeCoordinates.PrimeFieldClosure p) (PresentationVariable.y b l, i) -
        wittVariables p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
                (PresentationVariable.u g k, i) ^ substitutionPower N q t *
          wittVariables p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1)
              (PrimeCoordinates.PrimeFieldClosure p) (PresentationVariable.y' g k b, i) := by
  simp only [wittRelationFamily2, auxiliaryRelations, presentationEquationPolynomial, finitePlaceRelationIndex,
      matrixRowLinearForm, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X,
    eval₂_sum, RingHom.comp_apply]
  simp only [map_intCast]

private theorem truncate_substitution_eq_matrix_sum (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ) (i : Fin d) (g : Fin q)
    (a : Fin (N - 1) → WittVector p (PrimeCoordinates.PrimeFieldClosure p)) (j : Fin N) :
    WittVector.truncate (wittOrder N q t + 1) (inverseMatrixScaledFamily p N q d t σ B M i g a j) =
      WittVector.truncate (wittOrder N q t + 1) (∑ k,
          WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial
              (PrimeCoordinates.PrimeFieldClosure p) fun _ : PresentationVariable N q d × Fin d =>
              wittOrder N q t + 1) (inverseWittMatrix p N q d σ B i g j k) *
        (wittVariables p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
            (PresentationVariable.u g k, i) ^ substitutionPower N q t *
          ∑ b, WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ :
              PresentationVariable N q d × Fin d => wittOrder N q t + 1) (inverseIntegerPower p N q t M) * WittVector.map
                      (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial
                          (PrimeCoordinates.PrimeFieldClosure p) fun _ : PresentationVariable N q d × Fin d =>
                          wittOrder N q t + 1) (a b) * wittVariables p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1)
                              (PrimeCoordinates.PrimeFieldClosure p) (PresentationVariable.y' g k b, i))) := by
  simp only [inverseMatrixScaledFamily, matrixActionFamily, CoordinateFamily.map, AlgHom.toRingHom_eq_coe, map_ev_linear_combination]
  simp only [map_sum (WittVector.truncate _), map_mul (WittVector.truncate _), truncate_map_ev_wittVariables,
      rescaledWittLinearCombination,
    map_mul (WittVector.map _)]

private theorem truncate_correction_eq_matrix_sum (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (matrixIndex : Fin d → Fin q) (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N)
    (i : Fin d)
    (g : Fin q) (a : Fin (N - 1) → WittVector p (PrimeCoordinates.PrimeFieldClosure p)) (j : Fin N) :
    WittVector.truncate (wittOrder N q t + 1) (finitePlaceResidualFamily p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i g a j) =
      WittVector.truncate (wittOrder N q t + 1) (∑ k,
          WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial
              (PrimeCoordinates.PrimeFieldClosure p) fun _ : PresentationVariable N q d × Fin d =>
              wittOrder N q t + 1) (inverseWittMatrix p N q d σ B i g j k) * WittVector.map
                  (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ :
                      PresentationVariable N q d × Fin d =>
                      wittOrder N q t + 1) (inverseIntegerPower p N q t M) *
        ∑ b, WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial
            (PrimeCoordinates.PrimeFieldClosure p) fun _ : PresentationVariable N q d × Fin d =>
            wittOrder N q t + 1) (a b) * ((M : WittVector p
                (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : PresentationVariable N q d × Fin d =>
                    wittOrder N q t + 1)) ^ substitutionPower N q t *
          ∑ l, WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ :
              PresentationVariable N q d × Fin d => wittOrder N q t + 1) (σ i (B g k l)) * wittVariables p
                      (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1)
                          (PrimeCoordinates.PrimeFieldClosure p) (PresentationVariable.y b l, i) -
            wittVariables p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
                    (PresentationVariable.u g k, i) ^ substitutionPower N q t * wittVariables p (fun _ :
                        PresentationVariable N q d × Fin d => wittOrder N q t + 1)
                        (PrimeCoordinates.PrimeFieldClosure p) (PresentationVariable.y' g k b, i))) := by
  have hTruncateEq : WittVector.truncate (wittOrder N q t + 1) (finitePlaceResidualFamily p N q d t σ B
      matrixIndex M M₀ shiftCoeff2 j₁ j₂ i g a j) =
      WittVector.truncate (wittOrder N q t + 1)
        (∑ k, WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial
            (PrimeCoordinates.PrimeFieldClosure p) fun _ : PresentationVariable N q d × Fin d =>
            wittOrder N q t + 1) (inverseWittMatrix p N q d σ B i g j k * inverseIntegerPower p N q t M) *
          ∑ b, WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ :
              PresentationVariable N q d × Fin d => wittOrder N q t + 1) (a b) *
                  wittRelationFamily2 p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂
                      (wittOrder N q t + 1) (finitePlaceRelationIndex N q d g k b, i)) := by
    simp only [finitePlaceResidualFamily, formalFinitePlaceResidualFamily, CoordinateFamily.map,
        AlgHom.toRingHom_eq_coe, map_sum, map_mul, map_ev_map_C3,
      MvPolynomial.algebraMap_eq, truncate_map_ev_wittVariables]
  have hWittMapSumEq : (∑ k, WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial
      (PrimeCoordinates.PrimeFieldClosure p) fun _ :
      PresentationVariable N q d × Fin d => wittOrder N q t + 1) (inverseWittMatrix p N q d σ B i g j k * inverseIntegerPower p N q t M) *
      ∑ b, WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial
          (PrimeCoordinates.PrimeFieldClosure p) fun _ : PresentationVariable N q d × Fin d =>
          wittOrder N q t + 1) (a b) * wittRelationFamily2 p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (wittOrder N q t + 1)
              (finitePlaceRelationIndex N q d g k b, i)) = ∑ k,
                  WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial
                      (PrimeCoordinates.PrimeFieldClosure p) fun _ :
                      PresentationVariable N q d × Fin d => wittOrder N q t + 1)
                              (inverseWittMatrix p N q d σ B i g j k) * WittVector.map
                              (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial
                                  (PrimeCoordinates.PrimeFieldClosure p) fun _ : PresentationVariable N q d × Fin d =>
                                  wittOrder N q t + 1) (inverseIntegerPower p N q t M) *
        ∑ b, WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial
            (PrimeCoordinates.PrimeFieldClosure p) fun _ : PresentationVariable N q d × Fin d =>
            wittOrder N q t + 1) (a b) * ((M : WittVector p
                (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : PresentationVariable N q d × Fin d =>
                    wittOrder N q t + 1)) ^ substitutionPower N q t *
          ∑ l, WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ :
              PresentationVariable N q d × Fin d => wittOrder N q t + 1) (σ i (B g k l)) * wittVariables p
                      (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1)
                          (PrimeCoordinates.PrimeFieldClosure p) (PresentationVariable.y b l, i) -
            wittVariables p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
                    (PresentationVariable.u g k, i) ^ substitutionPower N q t * wittVariables p (fun _ :
                        PresentationVariable N q d × Fin d => wittOrder N q t + 1)
                        (PrimeCoordinates.PrimeFieldClosure p) (PresentationVariable.y' g k b, i)) := by
    simp only [map_mul, witt_relation_scaled_y_eq]
  rw [hTruncateEq, hWittMapSumEq]

theorem truncate_y_eq_substitution_add_error (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (matrixIndex : Fin d → Fin q) (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N)
    (hM : ¬ (p : ℤ) ∣ M) (hDetCoeffNeZero3 : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0) (i : Fin d) (g : Fin q)
    (a : Fin (N - 1) → WittVector p (PrimeCoordinates.PrimeFieldClosure p)) (j : Fin N) :
    WittVector.truncate (wittOrder N q t + 1) (wittLinearCombination p N q d (wittOrder N q t + 1) i a j) =
      WittVector.truncate (wittOrder N q t + 1)
        ((inverseMatrixScaledFamily p N q d t σ B M i g a + finitePlaceResidualFamily p N q d t σ B matrixIndex
            M M₀ shiftCoeff2 j₁ j₂ i g a) j) := by
  have hCoeffNe : (M : WittVector p (PrimeCoordinates.PrimeFieldClosure p)).coeff 0 ≠ 0 := by
    have h : (M : WittVector p (PrimeCoordinates.PrimeFieldClosure p)).coeff 0 = (M : PrimeCoordinates.PrimeFieldClosure p) :=
      map_intCast (WittVector.constantCoeff (p := p) (R := PrimeCoordinates.PrimeFieldClosure p)) M
    rw [h]
    exact fun h0 => hM ((CharP.intCast_eq_zero_iff (PrimeCoordinates.PrimeFieldClosure p) p M).1 h0)
  have hm : WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial
      (PrimeCoordinates.PrimeFieldClosure p) fun _ : PresentationVariable N q d × Fin d =>
      wittOrder N q t + 1) (inverseIntegerPower p N q t M) * (M : WittVector p
          (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : PresentationVariable N q d × Fin d =>
              wittOrder N q t + 1)) ^ substitutionPower N q t = 1 := by
    have h1 : inverseIntegerPower p N q t M * (M : WittVector p (PrimeCoordinates.PrimeFieldClosure p)) ^ substitutionPower N q t = 1 :=
      Ring.inverse_mul_cancel _ ((WittVector.isUnit_of_coeff_zero_ne_zero _ hCoeffNe).pow _)
    have h2 := congrArg (WittVector.map (p := p)
        (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ :
            PresentationVariable N q d × Fin d => wittOrder N q t + 1)) h1
    rwa [map_mul, map_pow, map_intCast, map_one] at h2
  have hLeftInverseRow2 : ∀ l, ∑ k, WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial
      (PrimeCoordinates.PrimeFieldClosure p) fun _ :
      PresentationVariable N q d × Fin d => wittOrder N q t + 1) (inverseWittMatrix p N q d σ B i g j k) * WittVector.map
              (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ :
                  PresentationVariable N q d × Fin d => wittOrder N q t + 1)
                  (σ i (B g k l)) = if j = l then 1 else 0 := by
    intro l
    have hinv : inverseWittMatrix p N q d σ B i g * (B g).map (σ i) = 1 :=
      Matrix.nonsing_inv_mul _ (is_unit_det_map_of_coeff_zero_ne_zero p N q d σ B hDetCoeffNeZero3 i g)
    have h := congrArg (fun A => WittVector.map
        (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ :
            PresentationVariable N q d × Fin d => wittOrder N q t + 1)
            (A j l)) hinv
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply, map_sum, map_mul] at h
    rw [h]
    split_ifs <;> simp
  have key : wittLinearCombination p N q d (wittOrder N q t + 1) i a j =
      (∑ k, WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial
          (PrimeCoordinates.PrimeFieldClosure p) fun _ : PresentationVariable N q d × Fin d =>
          wittOrder N q t + 1) (inverseWittMatrix p N q d σ B i g j k) *
        (wittVariables p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
            (PresentationVariable.u g k, i) ^ substitutionPower N q t *
          ∑ b, WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ :
              PresentationVariable N q d × Fin d => wittOrder N q t + 1) (inverseIntegerPower p N q t M) * WittVector.map
                      (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial
                          (PrimeCoordinates.PrimeFieldClosure p) fun _ : PresentationVariable N q d × Fin d =>
                          wittOrder N q t + 1) (a b) * wittVariables p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1)
                              (PrimeCoordinates.PrimeFieldClosure p) (PresentationVariable.y' g k b, i))) +
                                  (∑ k, WittVector.map
                                      (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial
                                          (PrimeCoordinates.PrimeFieldClosure p) fun _ :
                                          PresentationVariable N q d × Fin d =>
                                                  wittOrder N q t + 1)
                                                      (inverseWittMatrix p N q d σ B i g j k) * WittVector.map
                                                      (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial
                                                          (PrimeCoordinates.PrimeFieldClosure p) fun _ :
                                                          PresentationVariable N q d × Fin d =>
                                                                  wittOrder N q t + 1) (inverseIntegerPower p N q t M) *
        ∑ b, WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial
            (PrimeCoordinates.PrimeFieldClosure p) fun _ : PresentationVariable N q d × Fin d =>
            wittOrder N q t + 1) (a b) * ((M : WittVector p
                (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : PresentationVariable N q d × Fin d =>
                    wittOrder N q t + 1)) ^ substitutionPower N q t *
          ∑ l, WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ :
              PresentationVariable N q d × Fin d => wittOrder N q t + 1) (σ i (B g k l)) * wittVariables p
                      (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1)
                          (PrimeCoordinates.PrimeFieldClosure p) (PresentationVariable.y b l, i) -
            wittVariables p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
                    (PresentationVariable.u g k, i) ^ substitutionPower N q t * wittVariables p (fun _ :
                        PresentationVariable N q d × Fin d => wittOrder N q t + 1)
                        (PrimeCoordinates.PrimeFieldClosure p) (PresentationVariable.y' g k b, i))) := by
    simp only [wittLinearCombination]
    exact sum_mul_eq_transformed_sum_add_remainder (fun k => WittVector.map
        (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ :
            PresentationVariable N q d × Fin d => wittOrder N q t + 1)
            (inverseWittMatrix p N q d σ B i g j k)) (fun k l =>
                WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial
                    (PrimeCoordinates.PrimeFieldClosure p) fun _ :
                    PresentationVariable N q d × Fin d => wittOrder N q t + 1) (σ i (B g k l)))
      (WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial
          (PrimeCoordinates.PrimeFieldClosure p) fun _ : PresentationVariable N q d × Fin d =>
          wittOrder N q t + 1) (inverseIntegerPower p N q t M)) ((M :
              WittVector p (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ :
                  PresentationVariable N q d × Fin d => wittOrder N q t + 1)) ^ substitutionPower N q
                  t) (fun k => wittVariables p (fun _ : PresentationVariable N q d × Fin d =>
                      wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
                      (PresentationVariable.u g k, i) ^ substitutionPower N q t)
      (fun b => WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial
          (PrimeCoordinates.PrimeFieldClosure p) fun _ :
          PresentationVariable N q d × Fin d => wittOrder N q t + 1) (a b))
                  (fun b l => wittVariables p (fun _ : PresentationVariable N q d × Fin d =>
                      wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
                      (PresentationVariable.y b l, i)) (fun k b =>
                          wittVariables p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1)
                              (PrimeCoordinates.PrimeFieldClosure p)
                                  (PresentationVariable.y' g k b, i)) j hm hLeftInverseRow2
  rw [key, Pi.add_apply, map_add, map_add, truncate_substitution_eq_matrix_sum, truncate_correction_eq_matrix_sum]

private theorem scaled_y_relation_degree_bound (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (matrixIndex : Fin d → Fin q) (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N)
    (i : Fin d)
    (g : Fin q) (k : Fin N) (b : Fin (N - 1)) :
    WittAuxiliary.HasWittDegreeBound (weightFiltration p (fun _ : PresentationVariable N q d × Fin d =>
        wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (wittOrder N q t + 1)
      Finset.univ) ((substitutionPower N q t + 1 : ℕ) : ℤ) (wittOrder N q t)
      (wittRelationFamily2 p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (wittOrder N q t + 1)
          (finitePlaceRelationIndex N q d g k b, i)) := by
  rw [witt_relation_scaled_y_eq, sub_eq_add_neg]
  have hM' : WittAuxiliary.HasWittDegreeBound (weightFiltration p (fun _ : PresentationVariable N q d × Fin d =>
      wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
      (wittOrder N q t + 1) Finset.univ) 0 (wittOrder N q t)
      (M : WittVector p (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ :
          PresentationVariable N q d × Fin d => wittOrder N q t + 1)) := by
    rw [← map_intCast (WittVector.map (p := p) (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial
        (PrimeCoordinates.PrimeFieldClosure p)
      fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1)) M]
    exact constant_witt_degree_zero _ (fun c => WittAuxiliary.C_mem_weightFiltration _ c) _ _
  have h1 := (hM'.pow (substitutionPower N q t)).mul (witt_degree_bound_linear_combination _ (fun c =>
      WittAuxiliary.C_mem_weightFiltration _ c)
    (fun l => σ i (B g k l)) _ fun l => witt_variable_weight_degree_one (p := p) (K := PrimeCoordinates.PrimeFieldClosure p)
        (ι := PresentationVariable N q d × Fin d) (wittOrder N q t) (PresentationVariable.y b l, i))
  have h2 := ((witt_variable_weight_degree_one (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) (ι :=
      PresentationVariable N q d × Fin d) (wittOrder N q t)
      (PresentationVariable.u g k, i)).pow (substitutionPower N q t)).mul
    (witt_variable_weight_degree_one (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) (ι :=
        PresentationVariable N q d × Fin d) (wittOrder N q t)
        (PresentationVariable.y' g k b, i))
  refine (h1.mono SevenSlotEmbedding.filtration_mono ?_).add (h2.mono SevenSlotEmbedding.filtration_mono ?_).neg2
  · push_cast
    omega
  · push_cast
    omega

theorem correction_coeff_mem_weightAtMost (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (matrixIndex : Fin d → Fin q) (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N)
    (i : Fin d)
    (g : Fin q) (a : Fin (N - 1) → WittVector p (PrimeCoordinates.PrimeFieldClosure p)) (j : Fin N) {l : ℕ}
    (hl : l < wittOrder N q t + 1) :
    (finitePlaceResidualFamily p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i g a j).coeff l ∈
      weightAtMost p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) 1
        ((substitutionPower N q t + 1) * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (wittOrder N q t + 1))) := by
  have hz : WittAuxiliary.HasWittDegreeBound (weightFiltration p (fun _ : PresentationVariable N q d × Fin d =>
      wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
      (wittOrder N q t + 1) Finset.univ) ((substitutionPower N q t + 1 : ℕ) : ℤ) (wittOrder N q t)
      (finitePlaceResidualFamily p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i g a j) := by
    simp only [finitePlaceResidualFamily, formalFinitePlaceResidualFamily, CoordinateFamily.map,
        AlgHom.toRingHom_eq_coe, map_ev_linear_combination]
    exact witt_degree_bound_linear_combination _ (fun c => WittAuxiliary.C_mem_weightFiltration _ c) _ _ fun k =>
      witt_degree_bound_linear_combination _ (fun c => WittAuxiliary.C_mem_weightFiltration _ c) a _ fun b =>
        witt_degree_bound_map_ev_variable _ _ _ (scaled_y_relation_degree_bound p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i g k b)
  have h := coeff_weight_of_witt_degree_bound hz hl
  push_cast at h
  exact h
end Points

end ArithBounds.SubspaceTheorem2.AuxiliaryPolynomial
