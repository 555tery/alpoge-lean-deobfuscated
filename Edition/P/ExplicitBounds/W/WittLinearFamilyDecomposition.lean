/- Reading edition
Decomposes a truncated Witt linear family into an inverse matrix substitution and a
relation correction, with explicit coefficient weight bounds for both terms.
-/

import P.ExplicitBounds.W.WittDegreeAndExactCoordinateWeights

section
noncomputable section
namespace ArithBounds.SubspaceTheorem2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
section ImportedGeneralCase
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem ev_mem_weight_at_most_mul {ι' : Type} [Fintype ι'] [DecidableEq ι'] {m : ℕ}
    (z : CoordinateFamily p ι (CoordPolynomial K fun _ : ι' => m + 1)) (c : ℕ)
    (hz : ∀ l, WittAuxiliary.HasWittDegreeBound (weightFiltration p (fun _ : ι' => m + 1) K (m + 1) Finset.univ) (c : ℤ) m (z l))
    {Q : CoordPolynomial K fun _ : ι => m + 1} {γ : ℝ} (hQ : Q ∈ weightAtMost p (fun _ : ι => m + 1) K 1 γ) :
    ev K (fun _ : ι => m + 1) z Q ∈ weightAtMost p (fun _ : ι' => m + 1) K 1 (c * γ) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hmem : ev K (fun _ : ι => m + 1) z Q ∈
      (weightFiltration p (fun _ : ι' => m + 1) K (m + 1) Finset.univ).F ((c : ℤ) * ⌊γ * (p : ℝ) ^ m⌋) := by
    show aeval (fun v : CoordIndex (fun _ : ι => m + 1) => (z v.1.1).coeff v.1.2) Q ∈ _
    refine WittAuxiliary.Filtration2.aeval_mem_of_weight_le _ SevenSlotEmbedding.filtration_mono (fun c' =>
        SevenSlotEmbedding.algebraMap_mem_weightFiltration_zero c')
      (fun v : CoordIndex (fun _ : ι => m + 1) => (c : ℤ) * (scaledCoordWeight p (m + 1) Finset.univ v : ℤ)) _ _ Q
      (fun v _ => ?_) (fun a ha => ?_)
    · have h := hz v.1.1 v.1.2 (Nat.le_of_lt_succ v.2)
      have hw : (scaledCoordWeight p (m + 1) Finset.univ v : ℤ) = (p : ℤ) ^ v.1.2 := by simp [scaledCoordWeight]
      rw [hw]
      exact h
    · have h1 := scaled_weight_eq_index_weight_mul (p := p) (dep := fun _ : ι => m + 1) (n := m + 1) (fun _ =>
        le_rfl) Finset.univ a
      simp only [SevenSlotEmbedding.indicatorWeight_univ] at h1
      have h2 : indexWeight p 1 a ≤ γ := mem_weightAtMost_iff.1 hQ a ha
      have h3 : (Finsupp.weight (scaledCoordWeight p (m + 1) Finset.univ) a : ℝ) ≤ γ * (p : ℝ) ^ m := by
        have h4 : (Finsupp.weight (scaledCoordWeight p (m + 1) Finset.univ) a : ℝ) * p ≤ γ * (p : ℝ) ^ m * p := by
          rw [h1, mul_assoc, ← pow_succ]
          exact mul_le_mul_of_nonneg_right h2 (by positivity)
        exact le_of_mul_le_mul_right h4 hp
      have h5 : (Finsupp.weight (scaledCoordWeight p (m + 1) Finset.univ) a : ℤ) ≤ ⌊γ * (p : ℝ) ^ m⌋ :=
        Int.le_floor.2 (by exact_mod_cast h3)
      have hWeightEq : Finsupp.weight (fun v : CoordIndex (fun _ : ι => m + 1) => (c : ℤ) * (scaledCoordWeight p (m + 1)
          Finset.univ v : ℤ)) a =
          (c : ℤ) * (Finsupp.weight (scaledCoordWeight p (m + 1) Finset.univ) a : ℤ) := by
        simp [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Nat.cast_sum, mul_left_comm]
      rw [hWeightEq]
      exact mul_le_mul_of_nonneg_left h5 (by positivity)
  refine mem_weight_at_most_of_mem_filtration hmem ?_
  have hf := Int.floor_le (γ * (p : ℝ) ^ m)
  push_cast
  calc (c : ℝ) * ⌊γ * (p : ℝ) ^ m⌋ * p / (p : ℝ) ^ (m + 1) ≤ c * (γ * (p : ℝ) ^ m) * p / (p :
         ℝ) ^ (m + 1) := by
        gcongr
    _ = c * γ := by field_simp; ring
end ImportedGeneralCase

section PrimeFieldParameters
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K]

private theorem truncate_ev_power_scaled_matrix {S : Type} [CommRing S] [Algebra K S] (m N : ℕ) (e : Fin
    N → ℕ)
    (matrix2 : Matrix (Fin N) (Fin N) (WittVector p K)) (z : CoordinateFamily p (Fin (N + 1)) S) (j : Fin N) :
    WittVector.truncate (m + 1)
        (WittVector.map (ev K (fun _ : Fin (N + 1) => m + 1) z : CoordPolynomial K (fun _ : Fin (N + 1) => m +
            1) →+* S)
          (WittVector.map (ev K (fun _ : Fin N => m + 1) (twistFamily p K m N e) :
              CoordPolynomial K (fun _ : Fin N => m + 1) →+* CoordPolynomial K (fun _ : Fin (N + 1) => m + 1))
            (matrixActionFamily p K m N matrix2 j))) =
      WittVector.truncate (m + 1) (∑ k, WittVector.map (algebraMap K S) (matrix2 j k) * (z 0 ^ e k * z
          k.succ)) := by
  have hu : ∀ k, WittVector.truncate (m + 1)
      (WittVector.map (ev K (fun _ : Fin (N + 1) => m + 1) z : CoordPolynomial K (fun _ : Fin (N + 1) => m + 1)
          →+* S)
        (WittVector.map (ev K (fun _ : Fin N => m + 1) (twistFamily p K m N e) :
            CoordPolynomial K (fun _ : Fin N => m + 1) →+* CoordPolynomial K (fun _ : Fin (N + 1) => m + 1))
          (wittVariables p (fun _ : Fin N => m + 1) K k))) = WittVector.truncate (m + 1) (z 0 ^ e k * z
              k.succ) := by
    intro k
    rw [truncate_map_eq_of_truncate_eq _ (truncate_map_ev_witt_variables (m + 1) (twistFamily p K m N e) k)]
    simp only [twistFamily, map_mul, map_pow, truncate_map_ev_witt_variables]
  have hsum : WittVector.map (ev K (fun _ : Fin (N + 1) => m + 1) z : CoordPolynomial K (fun _ : Fin (N + 1) =>
      m + 1) →+* S)
        (WittVector.map (ev K (fun _ : Fin N => m + 1) (twistFamily p K m N e) :
            CoordPolynomial K (fun _ : Fin N => m + 1) →+* CoordPolynomial K (fun _ : Fin (N + 1) => m + 1))
          (matrixActionFamily p K m N matrix2 j)) =
      ∑ k, WittVector.map (algebraMap K S) (matrix2 j k) *
        WittVector.map (ev K (fun _ : Fin (N + 1) => m + 1) z : CoordPolynomial K (fun _ : Fin (N + 1) => m + 1)
            →+* S)
          (WittVector.map (ev K (fun _ : Fin N => m + 1) (twistFamily p K m N e) :
              CoordPolynomial K (fun _ : Fin N => m + 1) →+* CoordPolynomial K (fun _ : Fin (N + 1) => m + 1))
            (wittVariables p (fun _ : Fin N => m + 1) K k)) := by
    simp only [matrixActionFamily, map_sum, map_mul, map_ev_map_C2, MvPolynomial.algebraMap_eq]
  rw [hsum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_mul, hu k]

variable {p}

private theorem power_scaled_matrix_witt_degree_bound {m N : ℕ} (r : ℕ) (e : Fin N → ℕ) (he : ∀ k, e k ≤ r)
    (matrix2 : Matrix (Fin N) (Fin N) (WittVector p K)) (l : Fin N) :
    WittAuxiliary.HasWittDegreeBound (weightFiltration p (fun _ : Fin (N + 1) => m + 1) K (m + 1) Finset.univ) ((r + 1 : ℕ) : ℤ) m
      (CoordinateFamily.map (ev K (fun _ : Fin N => m + 1) (twistFamily p K m N e) :
          CoordPolynomial K (fun _ : Fin N => m + 1) →+* CoordPolynomial K (fun _ : Fin (N + 1) => m + 1)) (matrixActionFamily p K m N
                    matrix2) l) := by
  show WittAuxiliary.HasWittDegreeBound _ _ m (WittVector.map _ (∑ k, _))
  rw [map_sum]
  refine WittAuxiliary.HasWittDegreeBound.sum2 fun k _ => ?_
  rw [map_mul, map_ev_map_C2, MvPolynomial.algebraMap_eq]
  refine (WittAuxiliary.HasWittDegreeBound.mul (map_C_witt_degree_bound_zero _ (fun c =>
      WittAuxiliary.C_mem_weightFiltration _ c) m (matrix2 l k)) ?_).of_eq2 (zero_add _)
  refine map_ev_witt_variables_degree_bound _ (twistFamily p K m N e) k ?_
  have h := ((witt_variables_degree_bound2 (p := p) (K := K) m (0 : Fin (N + 1))).pow (e k)).mul (witt_variables_degree_bound2 (p :=
      p) (K := K) m k.succ)
  refine (h.mono SevenSlotEmbedding.filtration_mono ?_)
  have := he k
  push_cast
  omega
end PrimeFieldParameters

section H1
variable (p : ℕ) [Fact p.Prime] (N q d t : ℕ) {R : Type} [CommRing R]

theorem power_scaled_matrix_ev_weight_bound {K : Type} [Field K] (m : ℕ) (e : Fin N → ℕ) (he : ∀ k, e k ≤ importedKappa5 N t)
    (matrix2 : Matrix (Fin N) (Fin N) (WittVector p K)) {Q : CoordPolynomial K fun _ : Fin N => m + 1} {γ : ℝ}
    (hQ : Q ∈ weightAtMost p (fun _ : Fin N => m + 1) K 1 γ) :
    ev K (fun _ : Fin N => m + 1) (twistFamily p K m N e) (ev K (fun _ : Fin N => m + 1) (matrixActionFamily p K
        m N matrix2) Q) ∈
      weightAtMost p (fun _ : Fin (N + 1) => m + 1) K 1 ((importedKappa5 N t + 1) * γ) := by
  rw [ev_map_eq (ev K (fun _ : Fin N => m + 1) (twistFamily p K m N e)) (matrixActionFamily p K m N matrix2) Q]
  have h := ev_mem_weight_at_most_mul _ (importedKappa5 N t + 1) (power_scaled_matrix_witt_degree_bound
      (importedKappa5 N t) e he matrix2) hQ
  push_cast at h
  exact h

private theorem mapped_det_isUnit (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (hDetCoeffNeZero2 : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0) (i : Fin
        d) (f : Fin q) :
    IsUnit ((B f).map (σ i)).det := by
  have h : ((B f).map (σ i)).det = σ i (B f).det := ((σ i).map_det (B f)).symm
  rw [h]
  exact WittVector.isUnit_of_coeff_zero_ne_zero _ (hDetCoeffNeZero2 i f)

theorem mapped_inverse_det_coeff_zero_ne_zero (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (hDetCoeffNeZero2 : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0) (i : Fin
        d) (f : Fin q) :
    (inverseMappedMatrix p N q d σ B i f).det.coeff 0 ≠ 0 := by
  intro h0
  have h := congrArg (fun x : WittVector p (PrimeCoordinates.PrimeFieldClosure p) => x.coeff 0)
    (Matrix.det_nonsing_inv_mul_det _ (mapped_det_isUnit p N q d σ B hDetCoeffNeZero2 i f))
  simp only [WittVector.mul_coeff_zero, WittVector.one_coeff_zero] at h
  unfold inverseMappedMatrix at h0
  rw [h0, zero_mul] at h
  exact zero_ne_one h

private theorem substitution_family_witt_degree_one (M : ℤ) (i : Fin d) (g : MatrixMultiIndex N q (importedKappa5 N t))
    (a : Fin (N - 1) → WittVector p (PrimeCoordinates.PrimeFieldClosure p)) (k : Fin (N + 1)) :
    WittAuxiliary.HasWittDegreeBound (weightFiltration p (fun _ : MultiIndexPresentationVariable N q d
        (importedKappa5 N t) × Fin d => importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
        (importedKappa10 N q t + 1)
      Finset.univ) 1 (importedKappa10 N q t) (scaledWittInputFamily p N q d t M i g a k) := by
  refine Fin.cases ?_ (fun k => ?_) k
  · simp only [scaledWittInputFamily, Fin.cases_zero]
    exact witt_variables_degree_bound2 _ _
  · simp only [scaledWittInputFamily, Fin.cases_succ]
    exact witt_degree_bound_linear_combination _ (fun c => WittAuxiliary.C_mem_weightFiltration _ c) _ _ fun b =>
        witt_variables_degree_bound2 _ _

theorem substitution_family_coeff_weight_bound (M : ℤ) (i : Fin d) (g : MatrixMultiIndex N q (importedKappa5 N t))
    (a : Fin (N - 1) → WittVector p (PrimeCoordinates.PrimeFieldClosure p)) (k : Fin (N + 1)) {l : ℕ} (hl : l < importedKappa10 N q
        t + 1) :
    (scaledWittInputFamily p N q d t M i g a k).coeff l ∈ weightAtMost p (fun _ : MultiIndexPresentationVariable N q d
        (importedKappa5 N t) × Fin d => importedKappa10
        N q t + 1)
      (PrimeCoordinates.PrimeFieldClosure p) 1 ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (importedKappa10 N q t + 1)) := by
  have h := coeff_mem_weight_at_most_of_degree_bound (c := 1) (substitution_family_witt_degree_one p N q d t M i g a k) hl
  rwa [Nat.cast_one, one_mul] at h

theorem linear_family_coeff_weight_bound2 (i : Fin d) (a : Fin (N - 1) → WittVector p (PrimeCoordinates.PrimeFieldClosure p)) (j : Fin
    N) {l : ℕ}
    (hl : l < importedKappa10 N q t + 1) :
    (wittRowCombination p N q d t (importedKappa10 N q t + 1) i a j).coeff l ∈
      weightAtMost p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
          importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) 1
        ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (importedKappa10 N q t + 1)) := by
  have h := coeff_mem_weight_at_most_of_degree_bound (c := 1)
    (witt_degree_bound_linear_combination _ (fun c => WittAuxiliary.C_mem_weightFiltration _ c) a _ fun b =>
        witt_variables_degree_bound2 (p := p) (K :=
        PrimeCoordinates.PrimeFieldClosure p) (ι := MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d) _
            (MultiIndexPresentationVariable.y b j, i)) hl
  rwa [Nat.cast_one, one_mul] at h

theorem relation_linear_coeff_exact_weight (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ) (i : Fin d) (g : MatrixMultiIndex N q (importedKappa5 N t))
    (a : Fin (N - 1) → WittVector p (PrimeCoordinates.PrimeFieldClosure p)) (j : Fin N) {l : ℕ} (hl : l < importedKappa10 N q t + 1) :
    (scaledInverseMatrixFamily p N q d t σ B M i g a j).coeff l ∈
      exactWeight p (fun _ : MultiIndexRelationIndex N q d (importedKappa5 N t) × Fin d =>
          importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) 1
        ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (importedKappa10 N q t + 1)) :=
  coeff_mem_exact_weight_of_degree_bounds
    (witt_degree_bound_linear_combination _ (fun c => WittAuxiliary.C_mem_weightFiltration _ c) _ _ fun k =>
      witt_degree_bound_linear_combination _ (fun c => WittAuxiliary.C_mem_weightFiltration _ c) a _ fun b =>
          witt_variables_degree_bound2 (p := p) (K :=
          PrimeCoordinates.PrimeFieldClosure p) (ι := MultiIndexRelationIndex N q d (importedKappa5 N t) × Fin d) _ _)
    (witt_degree_bound_linear_combination _ (fun c => WittAuxiliary.C_mem_weightFiltration _ c) _ _ fun k =>
      witt_degree_bound_linear_combination _ (fun c => WittAuxiliary.C_mem_weightFiltration _ c) a _ fun b =>
          witt_variables_neg_weight_degree_bound (p := p) (K :=
          PrimeCoordinates.PrimeFieldClosure p) (ι := MultiIndexRelationIndex N q d (importedKappa5 N t) × Fin d) _ _) hl

theorem inverse_substitution_coeff_weight_bound (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ) (i : Fin d) (g : MatrixMultiIndex N q (importedKappa5 N t))
    (a : Fin (N - 1) → WittVector p (PrimeCoordinates.PrimeFieldClosure p)) (j : Fin N) {l : ℕ} (hl : l < importedKappa10 N q t + 1) :
    (composedWittMatrixFamily p N q d t σ B M i g a j).coeff l ∈
      weightAtMost p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
          importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) 1
        ((importedKappa5 N t + 1) * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (importedKappa10 N q t + 1))) := by
  have hX : X (⟨(j, l), hl⟩ : CoordIndex fun _ : Fin N => importedKappa10 N q t + 1) ∈
      weightAtMost p (fun _ : Fin N => importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) 1 ((p : ℝ) ^ (l + 1) / (p : ℝ) ^
              (importedKappa10 N q t + 1)) := by
    have h := WittAuxiliary.X_mem_weightFiltration (R := PrimeCoordinates.PrimeFieldClosure p)
      (fun v : CoordIndex (fun _ : Fin N => importedKappa10 N q t + 1) => (scaledCoordWeight p (importedKappa10 N q t + 1) Finset.univ v :
          ℤ)) ⟨(j, l), hl⟩
    have hw : (scaledCoordWeight (dep := fun _ : Fin N => importedKappa10 N q t + 1) p (importedKappa10 N q t + 1) Finset.univ ⟨(j, l),
        hl⟩ : ℤ) =
        (p : ℤ) ^ l := by
      simp [scaledCoordWeight]
    rw [hw] at h
    exact mem_weight_at_most_of_mem_filtration (x := (p : ℤ) ^ l) h (le_of_eq (by push_cast; ring))
  have h1 := power_scaled_matrix_ev_weight_bound p N t (importedKappa10 N q t) (fun k => (g.2 k : ℕ)) (fun k =>
      Nat.lt_succ_iff.mp (g.2 k).2)
    (inverseMappedMatrix p N q d σ B i g.1) hX
  have h2 := ev_mem_weight_at_most_mul _ 1 (substitution_family_witt_degree_one p N q d t M i g a) h1
  rw [Nat.cast_one, one_mul] at h2
  have he : (composedWittMatrixFamily p N q d t σ B M i g a j).coeff l =
      ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin (N + 1) => importedKappa10 N q t + 1)
          (scaledWittInputFamily p N q d t M i g a)
        (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin N => importedKappa10 N q t + 1)
          (twistFamily p (PrimeCoordinates.PrimeFieldClosure p) (importedKappa10 N q t) N fun k => (g.2 k : ℕ))
          (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin N => importedKappa10 N q t + 1)
            (matrixActionFamily p (PrimeCoordinates.PrimeFieldClosure p) (importedKappa10 N q t) N
                (inverseMappedMatrix p N q d σ B i g.1)) (X ⟨(j, l),
                hl⟩))) := by
    have hx : ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin N => importedKappa10 N q t + 1)
        (matrixActionFamily p (PrimeCoordinates.PrimeFieldClosure p) (importedKappa10 N q t) N
            (inverseMappedMatrix p N q d σ B i g.1)) (X ⟨(j, l), hl⟩) =
        (matrixActionFamily p (PrimeCoordinates.PrimeFieldClosure p) (importedKappa10 N q t) N
            (inverseMappedMatrix p N q d σ B i g.1) j).coeff l := ev_X _ _
    rw [hx]
    simp only [composedWittMatrixFamily, CoordinateFamily.map, WittVector.map_coeff]
    rfl
  rw [he]
  exact h2

private theorem linear_sum_eq_scaled_sum_add_error {A : Type} [CommRing A] {N n : ℕ} (c : Fin N → A) (β : Fin N → Fin
    N → A)
    (invScale scale8 u : A) (e : Fin N → ℕ) (a : Fin n → A) (y : Fin n → Fin N → A) (y' : Fin N → Fin n →
             A) (j : Fin N)
    (hm : invScale * scale8 = 1) (hLeftInverseRow : ∀ l, ∑ k, c k * β k l = if j = l then 1 else 0) :
    ∑ b, a b * y b j = ∑ k, c k * (u ^ e k * ∑ b, invScale * a b * y' k b) +
      ∑ k, c k * invScale * ∑ b, a b * (scale8 * ∑ l, β k l * y b l - u ^ e k * y' k b) := by
  have h1 : ∀ k, c k * (u ^ e k * ∑ b, invScale * a b * y' k b) +
      c k * invScale * ∑ b, a b * (scale8 * ∑ l, β k l * y b l - u ^ e k * y' k b) =
      ∑ b, a b * ∑ l, c k * β k l * y b l := by
    intro k
    have h2 : ∀ b, c k * (u ^ e k * (invScale * a b * y' k b)) +
        c k * invScale * (a b * (scale8 * ∑ l, β k l * y b l - u ^ e k * y' k b)) = a b * ∑ l, c k * β k l *
            y b l := by
      intro b
      have hs : ∑ l, c k * β k l * y b l = c k * ∑ l, β k l * y b l := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [hs]
      linear_combination (c k * a b * ∑ l, β k l * y b l) * hm
    have e1 : c k * (u ^ e k * ∑ b, invScale * a b * y' k b) = ∑ b, c k * (u ^ e k * (invScale * a b * y' k
        b)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
    have e2 : c k * invScale * ∑ b, a b * (scale8 * ∑ l, β k l * y b l - u ^ e k * y' k b) =
        ∑ b, c k * invScale * (a b * (scale8 * ∑ l, β k l * y b l - u ^ e k * y' k b)) := by
      rw [Finset.mul_sum]
    rw [e1, e2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => h2 b
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  have h3 : ∀ l, ∑ k, c k * β k l * y b l = (if j = l then 1 else 0) * y b l := by
    intro l
    rw [← Finset.sum_mul, hLeftInverseRow l]
  simp only [h3, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

private theorem power_relation_entry_eq (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (matrixIndex : Fin d → Fin q) (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin
        N) (i : Fin d)
    (g : MatrixMultiIndex N q (importedKappa5 N t)) (k : Fin N) (b : Fin (N - 1)) :
    wittRelationFamily p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (importedKappa10 N q t + 1)
        (auxiliaryMatrixVarIndex N q d t g k b, i) =
      (M : WittVector p (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ :
          MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d => importedKappa10 N q t +
          1)) ^ importedKappa5 N t *
          ∑ l, WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p)
              fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d => importedKappa10 N q t + 1) (σ i (B g.1 k l)) *
            wittVariables p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
                importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure
                    p) (MultiIndexPresentationVariable.y b l, i) -
        wittVariables p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
            importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (MultiIndexPresentationVariable.u g,
                i) ^ (g.2 k : ℕ) *
          wittVariables p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
              importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (MultiIndexPresentationVariable.y'
                  g k b, i) := by
  simp only [wittRelationFamily, specializedRelations, multiIndexRelations, auxiliaryMatrixVarIndex,
      matrixRowLinearForm2, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_C,
      eval₂_X,
    eval₂_sum, RingHom.comp_apply]
  simp only [map_intCast]

private theorem truncate_inverse_substitution_eq_sum (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ) (i : Fin d) (g : MatrixMultiIndex N q (importedKappa5 N t))
    (a : Fin (N - 1) → WittVector p (PrimeCoordinates.PrimeFieldClosure p)) (j : Fin N) :
    WittVector.truncate (importedKappa10 N q t + 1) (composedWittMatrixFamily p N q d t σ B M i g a j) =
      WittVector.truncate (importedKappa10 N q t + 1) (∑ k, WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial
          (PrimeCoordinates.PrimeFieldClosure p) fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
              importedKappa10 N q t + 1) (inverseMappedMatrix p N q
              d σ B i g.1 j k) *
        (wittVariables p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
            importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (MultiIndexPresentationVariable.u
            g, i) ^ (g.2 k : ℕ) *
          ∑ b, WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial
              (PrimeCoordinates.PrimeFieldClosure p) fun _ : MultiIndexPresentationVariable N q d (importedKappa5
              N t) × Fin d => importedKappa10 N q t + 1) (inverseKappaPower p N t M) * WittVector.map (C :
                  PrimeCoordinates.PrimeFieldClosure p
                  →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ :
                      MultiIndexPresentationVariable N q d (importedKappa5 N
                      t) × Fin d => importedKappa10 N q t + 1) (a b) * wittVariables p (fun _ :
                          MultiIndexPresentationVariable N q d (importedKappa5 N t) ×
                          Fin d => importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
                              (MultiIndexPresentationVariable.y' g k b, i))) := by
  have h := truncate_ev_power_scaled_matrix p (importedKappa10 N q t) N (fun k => (g.2 k : ℕ)) (inverseMappedMatrix p N q d σ B i
      g.1)
    (scaledWittInputFamily p N q d t M i g a) j
  have e1 : composedWittMatrixFamily p N q d t σ B M i g a j =
      WittVector.map (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin (N + 1) =>
          importedKappa10 N q t + 1) (scaledWittInputFamily p N q
          d t M i g a) :
          CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin (N + 1) =>
              importedKappa10 N q t + 1) →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure
              p) fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d => importedKappa10 N q t + 1)
        (WittVector.map (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin N => importedKappa10 N q t + 1)
            (twistFamily p (PrimeCoordinates.PrimeFieldClosure p) (importedKappa10 N q t) N fun k => (g.2 k : ℕ)) :
            CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin N => importedKappa10 N q t +
                1) →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ :
                Fin (N + 1) => importedKappa10 N q t + 1))
          (matrixActionFamily p (PrimeCoordinates.PrimeFieldClosure p) (importedKappa10 N q t) N
              (inverseMappedMatrix p N q d σ B i g.1) j)) := by
    simp only [composedWittMatrixFamily, CoordinateFamily.map, AlgHom.toRingHom_eq_coe]
  have e2 : ∑ k, WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial
      (PrimeCoordinates.PrimeFieldClosure p) fun _ : MultiIndexPresentationVariable N q
      d (importedKappa5 N t) × Fin d => importedKappa10 N q t + 1)) (inverseMappedMatrix p N q d σ B i g.1 j k) *
      (scaledWittInputFamily p N q d t M i g a 0 ^ (g.2 k : ℕ) * scaledWittInputFamily p N q d t M i g a
          k.succ) = ∑ k, WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial
              (PrimeCoordinates.PrimeFieldClosure p) fun _ : MultiIndexPresentationVariable N
              q d (importedKappa5 N t) × Fin d => importedKappa10 N q t + 1) (inverseMappedMatrix p N q d σ B i g.1 j k) *
        (wittVariables p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
            importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (MultiIndexPresentationVariable.u
            g, i) ^ (g.2 k : ℕ) *
          ∑ b, WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial
              (PrimeCoordinates.PrimeFieldClosure p) fun _ : MultiIndexPresentationVariable N q d (importedKappa5
              N t) × Fin d => importedKappa10 N q t + 1) (inverseKappaPower p N t M) * WittVector.map (C :
                  PrimeCoordinates.PrimeFieldClosure p
                  →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ :
                      MultiIndexPresentationVariable N q d (importedKappa5 N
                      t) × Fin d => importedKappa10 N q t + 1) (a b) * wittVariables p (fun _ :
                          MultiIndexPresentationVariable N q d (importedKappa5 N t) ×
                          Fin d => importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
                              (MultiIndexPresentationVariable.y' g k b, i)) := by
    simp only [scaledWittInputFamily, Fin.cases_zero, Fin.cases_succ, MvPolynomial.algebraMap_eq, map_mul]
  rw [e1, h, e2]

private theorem truncate_relation_correction_eq_sum (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (matrixIndex : Fin d → Fin q) (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin
        N) (i : Fin d)
    (g : MatrixMultiIndex N q (importedKappa5 N t)) (a : Fin (N - 1) → WittVector p (PrimeCoordinates.PrimeFieldClosure p)) (j : Fin N) :
    WittVector.truncate (importedKappa10 N q t + 1) (substitutedInverseMatrixFamily p N q d t σ B matrixIndex
        M M₀ shiftCoeff2 j₁ j₂ i g a j) =
      WittVector.truncate (importedKappa10 N q t + 1) (∑ k, WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial
          (PrimeCoordinates.PrimeFieldClosure p) fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
              importedKappa10 N q t + 1) (inverseMappedMatrix p N q
              d σ B i g.1 j k) * WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial
                  (PrimeCoordinates.PrimeFieldClosure p) fun _ :
                  MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d => importedKappa10 N q t +
                      1) (inverseKappaPower p N t M) *
        ∑ b, WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial
            (PrimeCoordinates.PrimeFieldClosure p) fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N
            t) × Fin d => importedKappa10 N q t + 1) (a b) * ((M : WittVector p (CoordPolynomial
                (PrimeCoordinates.PrimeFieldClosure p) fun _ :
                MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d => importedKappa10 N q t + 1)) ^ importedKappa5 N t *
          ∑ l, WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial
              (PrimeCoordinates.PrimeFieldClosure p) fun _ : MultiIndexPresentationVariable N q d (importedKappa5
              N t) × Fin d => importedKappa10 N q t + 1) (σ i (B g.1 k l)) * wittVariables p (fun _ :
                  MultiIndexPresentationVariable N q d (importedKappa5 N
                  t) × Fin d => importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
                      (MultiIndexPresentationVariable.y b l, i) -
            wittVariables p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
                importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure
                    p) (MultiIndexPresentationVariable.u g, i) ^ (g.2 k : ℕ) * wittVariables p (fun _ :
                        MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
                        importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
                            (MultiIndexPresentationVariable.y' g k b, i))) := by
  have hTruncEq : WittVector.truncate (importedKappa10 N q t + 1) (substitutedInverseMatrixFamily p N q d t σ
      B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i g a j) =
      WittVector.truncate (importedKappa10 N q t + 1)
        (∑ k, WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial
            (PrimeCoordinates.PrimeFieldClosure p) fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N
            t) × Fin d => importedKappa10 N q t + 1) (inverseMappedMatrix p N q d σ B i g.1 j k * inverseKappaPower p N t M) *
          ∑ b, WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial
              (PrimeCoordinates.PrimeFieldClosure p) fun _ : MultiIndexPresentationVariable N q d (importedKappa5
              N t) × Fin d => importedKappa10 N q t + 1) (a b) * wittRelationFamily p N q d t σ B matrixIndex
                  M M₀ shiftCoeff2 j₁ j₂ (importedKappa10 N
                  q t + 1) (auxiliaryMatrixVarIndex N q d t g k b, i)) := by
    simp only [substitutedInverseMatrixFamily, scaledInverseMatrixFamily, CoordinateFamily.map, AlgHom.toRingHom_eq_coe,
        map_sum, map_mul, map_ev_map_C2,
      MvPolynomial.algebraMap_eq, truncate_map_ev_witt_variables]
  have hSumEq : (∑ k, WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial
      (PrimeCoordinates.PrimeFieldClosure p) fun _ : MultiIndexPresentationVariable N q d
      (importedKappa5 N t) × Fin d => importedKappa10 N q t + 1) (inverseMappedMatrix p N q d σ B i g.1 j k * inverseKappaPower p N t M) *
      ∑ b, WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial
          (PrimeCoordinates.PrimeFieldClosure p) fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t)
          × Fin d => importedKappa10 N q t + 1) (a b) * wittRelationFamily p N q d t σ B matrixIndex M M₀
              shiftCoeff2 j₁ j₂ (importedKappa10 N q t +
              1) (auxiliaryMatrixVarIndex N q d t g k b, i)) = ∑ k, WittVector.map (C :
                  PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial
                  (PrimeCoordinates.PrimeFieldClosure p) fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N
                      t) × Fin d => importedKappa10 N q t + 1) (inverseMappedMatrix p N q d σ B i g.1 j
                          k) * WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial
                              (PrimeCoordinates.PrimeFieldClosure p) fun _ :
                              MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
                                  importedKappa10 N q t + 1) (inverseKappaPower p N t M) *
        ∑ b, WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial
            (PrimeCoordinates.PrimeFieldClosure p) fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N
            t) × Fin d => importedKappa10 N q t + 1) (a b) * ((M : WittVector p (CoordPolynomial
                (PrimeCoordinates.PrimeFieldClosure p) fun _ :
                MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d => importedKappa10 N q t + 1)) ^ importedKappa5 N t *
          ∑ l, WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial
              (PrimeCoordinates.PrimeFieldClosure p) fun _ : MultiIndexPresentationVariable N q d (importedKappa5
              N t) × Fin d => importedKappa10 N q t + 1) (σ i (B g.1 k l)) * wittVariables p (fun _ :
                  MultiIndexPresentationVariable N q d (importedKappa5 N
                  t) × Fin d => importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
                      (MultiIndexPresentationVariable.y b l, i) -
            wittVariables p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
                importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure
                    p) (MultiIndexPresentationVariable.u g, i) ^ (g.2 k : ℕ) * wittVariables p (fun _ :
                        MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
                        importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
                            (MultiIndexPresentationVariable.y' g k b, i)) := by
    simp only [map_mul, power_relation_entry_eq]
  rw [hTruncEq, hSumEq]

theorem truncate_linear_family_decomposition (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (matrixIndex : Fin d → Fin q) (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N)
    (hM : ¬ (p : ℤ) ∣ M) (hDetCoeffNeZero2 : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0) (i : Fin d) (g : MatrixMultiIndex N q
        (importedKappa5 N t))
    (a : Fin (N - 1) → WittVector p (PrimeCoordinates.PrimeFieldClosure p)) (j : Fin N) :
    WittVector.truncate (importedKappa10 N q t + 1) (wittRowCombination p N q d t (importedKappa10 N q t + 1) i a j) =
      WittVector.truncate (importedKappa10 N q t + 1)
        ((composedWittMatrixFamily p N q d t σ B M i g a + substitutedInverseMatrixFamily p N q d t σ B
            matrixIndex M M₀ shiftCoeff2 j₁ j₂ i g a) j) := by
  have hCoeffNe : (M : WittVector p (PrimeCoordinates.PrimeFieldClosure p)).coeff 0 ≠ 0 := by
    have h : (M : WittVector p (PrimeCoordinates.PrimeFieldClosure p)).coeff 0 = (M : PrimeCoordinates.PrimeFieldClosure p) :=
      map_intCast (WittVector.constantCoeff (p := p) (R := PrimeCoordinates.PrimeFieldClosure p)) M
    rw [h]
    exact fun h0 => hM ((CharP.intCast_eq_zero_iff (PrimeCoordinates.PrimeFieldClosure p) p M).1 h0)
  have hm : WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial
      (PrimeCoordinates.PrimeFieldClosure p) fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N
      t) × Fin d => importedKappa10 N q t + 1) (inverseKappaPower p N t M) * (M : WittVector p (CoordPolynomial
          (PrimeCoordinates.PrimeFieldClosure p) fun _
          : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d => importedKappa10 N q t +
              1)) ^ importedKappa5 N t = 1 := by
    have h1 : inverseKappaPower p N t M * (M : WittVector p (PrimeCoordinates.PrimeFieldClosure p)) ^ importedKappa5 N t = 1 :=
      Ring.inverse_mul_cancel _ ((WittVector.isUnit_of_coeff_zero_ne_zero _ hCoeffNe).pow _)
    have h2 := congrArg (WittVector.map (p := p) (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial
        (PrimeCoordinates.PrimeFieldClosure p) fun _
        : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d => importedKappa10 N q t + 1)) h1
    rwa [map_mul, map_pow, map_intCast, map_one] at h2
  have hLeftInverseRow : ∀ l, ∑ k, WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial
      (PrimeCoordinates.PrimeFieldClosure p) fun _ : MultiIndexPresentationVariable N q
      d (importedKappa5 N t) × Fin d => importedKappa10 N q t + 1) (inverseMappedMatrix p N q d σ B i g.1 j k) * WittVector.map (C :
          PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ :
              MultiIndexPresentationVariable N q d (importedKappa5 N
              t) × Fin d => importedKappa10 N q t + 1) (σ i (B g.1 k l)) = if j = l then 1 else 0 := by
    intro l
    have hinv : inverseMappedMatrix p N q d σ B i g.1 * (B g.1).map (σ i) = 1 :=
      Matrix.nonsing_inv_mul _ (mapped_det_isUnit p N q d σ B hDetCoeffNeZero2 i g.1)
    have h := congrArg (fun A => WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial
        (PrimeCoordinates.PrimeFieldClosure p) fun _ :
        MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d => importedKappa10 N q t + 1) (A j l)) hinv
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply, map_sum, map_mul] at h
    rw [h]
    split_ifs <;> simp
  have key : wittRowCombination p N q d t (importedKappa10 N q t + 1) i a j = (∑ k, WittVector.map (C :
      PrimeCoordinates.PrimeFieldClosure p
      →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : MultiIndexPresentationVariable N q d
          (importedKappa5 N t) × Fin d => importedKappa10 N q t + 1) (inverseMappedMatrix p N
          q d σ B i g.1 j k) *
        (wittVariables p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
            importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (MultiIndexPresentationVariable.u
            g, i) ^ (g.2 k : ℕ) *
          ∑ b, WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial
              (PrimeCoordinates.PrimeFieldClosure p) fun _ : MultiIndexPresentationVariable N q d (importedKappa5
              N t) × Fin d => importedKappa10 N q t + 1) (inverseKappaPower p N t M) * WittVector.map (C :
                  PrimeCoordinates.PrimeFieldClosure p
                  →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ :
                      MultiIndexPresentationVariable N q d (importedKappa5 N
                      t) × Fin d => importedKappa10 N q t + 1) (a b) * wittVariables p (fun _ :
                          MultiIndexPresentationVariable N q d (importedKappa5 N t) ×
                          Fin d => importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
                              (MultiIndexPresentationVariable.y' g k b, i))) + (∑ k,
                              WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial
                                  (PrimeCoordinates.PrimeFieldClosure p) fun _ :
                                  MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
                                      importedKappa10 N q t + 1) (inverseMappedMatrix p N q d
                                      σ B i g.1 j k) * WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial
                                          (PrimeCoordinates.PrimeFieldClosure p) fun _ :
                                              MultiIndexPresentationVariable N q d (importedKappa5 N
                                              t) × Fin d => importedKappa10 N q t + 1) (inverseKappaPower p N t M) *
        ∑ b, WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial
            (PrimeCoordinates.PrimeFieldClosure p) fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N
            t) × Fin d => importedKappa10 N q t + 1) (a b) * ((M : WittVector p (CoordPolynomial
                (PrimeCoordinates.PrimeFieldClosure p) fun _ :
                MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d => importedKappa10 N q t + 1)) ^ importedKappa5 N t *
          ∑ l, WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial
              (PrimeCoordinates.PrimeFieldClosure p) fun _ : MultiIndexPresentationVariable N q d (importedKappa5
              N t) × Fin d => importedKappa10 N q t + 1) (σ i (B g.1 k l)) * wittVariables p (fun _ :
                  MultiIndexPresentationVariable N q d (importedKappa5 N
                  t) × Fin d => importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
                      (MultiIndexPresentationVariable.y b l, i) -
            wittVariables p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
                importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure
                    p) (MultiIndexPresentationVariable.u g, i) ^ (g.2 k : ℕ) * wittVariables p (fun _ :
                        MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
                        importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
                            (MultiIndexPresentationVariable.y' g k b, i))) := by
    simp only [wittRowCombination]
    exact linear_sum_eq_scaled_sum_add_error (fun k => WittVector.map (C :
        PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _
        : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d => importedKappa10 N q t + 1)
            (inverseMappedMatrix p N q d σ B i g.1 j k)) (fun k
            l => WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial
                (PrimeCoordinates.PrimeFieldClosure p) fun _ : MultiIndexPresentationVariable N q d
                (importedKappa5 N t) × Fin d => importedKappa10 N q t + 1) (σ i (B g.1 k l)))
      (WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial
          (PrimeCoordinates.PrimeFieldClosure p) fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) ×
          Fin d => importedKappa10 N q t + 1) (inverseKappaPower p N t M)) ((M : WittVector p (CoordPolynomial
              (PrimeCoordinates.PrimeFieldClosure p) fun _ :
              MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d => importedKappa10 N q t +
                  1)) ^ importedKappa5 N t) (wittVariables p (fun _ : MultiIndexPresentationVariable N
                  q d (importedKappa5 N t) × Fin d => importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
                      (MultiIndexPresentationVariable.u g, i)) (fun k
                      => (g.2 k : ℕ))
      (fun b => WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial
          (PrimeCoordinates.PrimeFieldClosure p) fun _ : MultiIndexPresentationVariable N q d (importedKappa5
          N t) × Fin d => importedKappa10 N q t + 1) (a b)) (fun b l => wittVariables p (fun _ :
              MultiIndexPresentationVariable N q d (importedKappa5 N t) ×
              Fin d => importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
                  (MultiIndexPresentationVariable.y b l, i)) (fun k b => wittVariables p (fun _ :
                  MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d => importedKappa10 N q t +
                      1) (PrimeCoordinates.PrimeFieldClosure p) (MultiIndexPresentationVariable.y' g k b,
                      i)) j hm hLeftInverseRow
  rw [key, Pi.add_apply, map_add, map_add, truncate_inverse_substitution_eq_sum, truncate_relation_correction_eq_sum]

private theorem map_ev_witt_linear_combination {K : Type} [Field K] {ι ι' κ : Type} [Fintype κ] (dep : ι →
    ℕ) (depPrime : ι' → ℕ)
    (z : CoordinateFamily p ι (CoordPolynomial K depPrime)) (c : κ → WittVector p K) (w : κ → WittVector p (CoordPolynomial K dep)) :
    WittVector.map (ev K dep z : CoordPolynomial K dep →+* CoordPolynomial K depPrime) (∑ b, WittVector.map (C :
        K →+* CoordPolynomial K dep) (c
        b) * w b) =
      ∑ b, WittVector.map (C : K →+* CoordPolynomial K depPrime) (c b) * WittVector.map (ev K dep z :
          CoordPolynomial K dep →+* CoordPolynomial
          K depPrime) (w b) := by
  simp only [map_sum, map_mul, map_ev_map_C2, MvPolynomial.algebraMap_eq]

private theorem power_relation_witt_degree_bound (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (matrixIndex : Fin d → Fin q) (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin
        N) (i : Fin d)
    (g : MatrixMultiIndex N q (importedKappa5 N t)) (k : Fin N) (b : Fin (N - 1)) :
    WittAuxiliary.HasWittDegreeBound (weightFiltration p (fun _ : MultiIndexPresentationVariable N q d
        (importedKappa5 N t) × Fin d => importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
        (importedKappa10 N q t + 1)
      Finset.univ) ((importedKappa5 N t + 1 : ℕ) : ℤ) (importedKappa10 N q t)
      (wittRelationFamily p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (importedKappa10 N q t + 1)
          (auxiliaryMatrixVarIndex N q d t g k b, i)) := by
  rw [power_relation_entry_eq, sub_eq_add_neg]
  have hM' : WittAuxiliary.HasWittDegreeBound (weightFiltration p (fun _ : MultiIndexPresentationVariable N q d
      (importedKappa5 N t) × Fin d => importedKappa10 N q t + 1)
      (PrimeCoordinates.PrimeFieldClosure p)
      (importedKappa10 N q t + 1) Finset.univ) 0 (importedKappa10 N q t)
      (M : WittVector p (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ :
          MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d => importedKappa10 N q t +
          1)) := by
    rw [← map_intCast (WittVector.map (p := p) (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial
        (PrimeCoordinates.PrimeFieldClosure p)
      fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d => importedKappa10 N q t + 1)) M]
    exact map_C_witt_degree_bound_zero _ (fun c => WittAuxiliary.C_mem_weightFiltration _ c) _ _
  have h1 := (hM'.pow (importedKappa5 N t)).mul (witt_degree_bound_linear_combination _ (fun c =>
      WittAuxiliary.C_mem_weightFiltration _ c)
    (fun l => σ i (B g.1 k l)) _ fun l => witt_variables_degree_bound2 (p := p) (K :=
        PrimeCoordinates.PrimeFieldClosure p) (ι := MultiIndexPresentationVariable N
        q d (importedKappa5 N t) × Fin d) (importedKappa10 N q t) (MultiIndexPresentationVariable.y b l, i))
  have h2 := ((witt_variables_degree_bound2 (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) (ι :=
      MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d)
      (importedKappa10 N q t) (MultiIndexPresentationVariable.u g, i)).pow (g.2 k : ℕ)).mul
    (witt_variables_degree_bound2 (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) (ι :=
        MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d) (importedKappa10 N q t)
        (MultiIndexPresentationVariable.y' g k b, i))
  have hg : (g.2 k : ℕ) ≤ importedKappa5 N t := Nat.lt_succ_iff.mp (g.2 k).2
  refine (h1.mono SevenSlotEmbedding.filtration_mono ?_).add (h2.mono SevenSlotEmbedding.filtration_mono ?_).neg2
  · push_cast
    omega
  · push_cast
    omega

theorem relation_correction_coeff_weight_bound (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (matrixIndex : Fin d → Fin q) (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin
        N) (i : Fin d)
    (g : MatrixMultiIndex N q (importedKappa5 N t)) (a : Fin (N - 1) →
        WittVector p (PrimeCoordinates.PrimeFieldClosure p)) (j : Fin N) {l :
        ℕ}
    (hl : l < importedKappa10 N q t + 1) :
    (substitutedInverseMatrixFamily p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i g a j).coeff l ∈
      weightAtMost p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
          importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) 1
        ((importedKappa5 N t + 1) * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (importedKappa10 N q t + 1))) := by
  have hz : WittAuxiliary.HasWittDegreeBound (weightFiltration p (fun _ : MultiIndexPresentationVariable N q d
      (importedKappa5 N t) × Fin d => importedKappa10 N q t + 1)
      (PrimeCoordinates.PrimeFieldClosure p)
      (importedKappa10 N q t + 1) Finset.univ) ((importedKappa5 N t + 1 : ℕ) : ℤ) (importedKappa10 N q t)
      (substitutedInverseMatrixFamily p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i g a j) := by
    simp only [substitutedInverseMatrixFamily, scaledInverseMatrixFamily, CoordinateFamily.map, AlgHom.toRingHom_eq_coe,
        map_ev_witt_linear_combination]
    exact witt_degree_bound_linear_combination _ (fun c => WittAuxiliary.C_mem_weightFiltration _ c) _ _ fun k =>
      witt_degree_bound_linear_combination _ (fun c => WittAuxiliary.C_mem_weightFiltration _ c) a _ fun b =>
        map_ev_witt_variables_degree_bound _ _ _ (power_relation_witt_degree_bound p N q d t σ B matrixIndex
            M M₀ shiftCoeff2 j₁ j₂ i g k b)
  have h := coeff_mem_weight_at_most_of_degree_bound hz hl
  push_cast at h
  exact h
end H1

end ArithBounds.SubspaceTheorem2
