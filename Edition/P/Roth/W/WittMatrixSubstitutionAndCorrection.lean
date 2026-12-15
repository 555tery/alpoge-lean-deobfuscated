/- Reading edition
Derives coefficient weight bounds for Witt matrix substitutions and decomposes truncated
linear combinations into an inverse matrix substitution and a correction from the
relations.
-/

module
public import P.Roth.S.ScaledWittMatrixSubstitutions
public import P.CoordinateModels.R.ReindexingAndWeightFiltrations
public import P.CoordinateModels.W.WittTaylorOperatorsAndTranslation
public import P.CoordinateModels.W.WittAdditionPullbackVariables
public import Q.AdditionalResults.T.TeichmullerScalingAndFilteredWitt

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore

section ImportedGeneralCase
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem truncate_map_eq_of_truncate_eq {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {n : ℕ}
    {x y : WittVector p A} (h : WittVector.truncate n x = WittVector.truncate n y) :
    WittVector.truncate n (WittVector.map f x) = WittVector.truncate n (WittVector.map f y) := by
  rw [AdditionPullback.truncate_eq_iff_coeff] at h ⊢
  intro j hj
  rw [WittVector.map_coeff, WittVector.map_coeff, h j hj]

private theorem truncate_map_ev_wittVariables {ι S : Type} [CommRing S] [Algebra K S] (n : ℕ) (z : CoordinateFamily p ι S) (l : ι) :
    WittVector.truncate n (WittVector.map (ev K (fun _ : ι => n) z : CoordPolynomial K (fun _ : ι => n) →+* S)
      (wittVariables p (fun _ : ι => n) K l)) = WittVector.truncate n (z l) := by
  refine AdditionPullback.truncate_eq_iff_coeff.2 fun j hj => ?_
  rw [WittVector.map_coeff]
  show ev K (fun _ : ι => n) z ((wittVariables p (fun _ : ι => n) K l).coeff j) = _
  rw [show (wittVariables p (fun _ : ι => n) K l).coeff j = X (⟨(l, j), hj⟩ : CoordIndex fun _ : ι => n) from dif_pos hj]
  exact ev_X z _

private theorem map_ev_map_C4 {ι S : Type} [CommRing S] [Algebra K S] (dep : ι → ℕ) (z : CoordinateFamily p ι S)
    (c : WittVector p K) :
    WittVector.map (ev K dep z : CoordPolynomial K dep →+* S) (WittVector.map (C : K →+* CoordPolynomial K dep) c) =
      WittVector.map (algebraMap K S) c := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
  exact aeval_C _ _

private theorem hasWittDegreeBound_map_C3 {ι : Type} {dep : ι → ℕ} (Φ : WittAuxiliary.Filtration2 (CoordPolynomial K dep)) (hΦ : ∀ c : K, C c ∈ Φ.F 0) (m : ℕ)
    (c : WittVector p K) : WittAuxiliary.HasWittDegreeBound Φ 0 m (WittVector.map (C : K →+* CoordPolynomial K dep) c) := fun j _ => by
  rw [WittVector.map_coeff, zero_mul]
  exact hΦ _

private theorem hasWittDegreeBound_sum_C_mul {ι κ : Type} [Fintype κ] {dep : ι → ℕ} (Φ : WittAuxiliary.Filtration2 (CoordPolynomial K dep))
    (hΦ : ∀ c : K, C c ∈ Φ.F 0) {γ : ℤ} {m : ℕ} (c : κ → WittVector p K) (w : κ → WittVector p (CoordPolynomial K dep))
    (hw : ∀ b, WittAuxiliary.HasWittDegreeBound Φ γ m (w b)) : WittAuxiliary.HasWittDegreeBound Φ γ m (∑ b, WittVector.map (C : K →+* CoordPolynomial K dep) (c b) * w b) :=
  WittAuxiliary.HasWittDegreeBound.sum2 fun b _ => ((hasWittDegreeBound_map_C3 Φ hΦ m (c b)).mul (hw b)).of_eq2 (zero_add γ)

private theorem hasWittDegreeBound_map_ev_wittVariables {ι ι' : Type} {depPrime : ι' → ℕ} (Φ : WittAuxiliary.Filtration2 (CoordPolynomial K depPrime)) {γ : ℤ} {m : ℕ}
    (z : CoordinateFamily p ι (CoordPolynomial K depPrime)) (l : ι) (h : WittAuxiliary.HasWittDegreeBound Φ γ m (z l)) :
    WittAuxiliary.HasWittDegreeBound Φ γ m (WittVector.map (ev K (fun _ : ι => m + 1) z : CoordPolynomial K (fun _ : ι => m + 1) →+* CoordPolynomial K depPrime)
      (wittVariables p (fun _ : ι => m + 1) K l)) := fun j hj => by
  rw [AdditionPullback.truncate_eq_iff_coeff.1 (truncate_map_ev_wittVariables (m + 1) z l) j (Nat.lt_succ_of_le hj)]
  exact h j hj

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem hasWittDegreeBound_wittVariables2 (m : ℕ) (l : ι) :
    WittAuxiliary.HasWittDegreeBound (weightFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m (wittVariables p (fun _ : ι => m + 1) K l) :=
  (genericWitt_degreeBound (p := p) (dep := fun _ : ι => m + 1) (K := K) Finset.univ l m).of_eq2 (by simp)

private theorem hasWittDegreeBound_neg_scaledCoordWeight (m : ℕ) (l : ι) :
    WittAuxiliary.HasWittDegreeBound (WittAuxiliary.weightFiltration2 K fun v : CoordIndex (fun _ : ι => m + 1) => -(scaledCoordWeight p (m + 1) Finset.univ v : ℤ)) (-1) m
      (wittVariables p (fun _ : ι => m + 1) K l) := by
  intro j hj
  have hj' : j < m + 1 := Nat.lt_succ_of_le hj
  rw [show (wittVariables p (fun _ : ι => m + 1) K l).coeff j = X (⟨(l, j), hj'⟩ : CoordIndex fun _ : ι => m + 1) from dif_pos hj']
  have h := WittAuxiliary.X_mem_weightFiltration (R := K) (fun v : CoordIndex (fun _ : ι => m + 1) => -(scaledCoordWeight p (m + 1) Finset.univ v : ℤ))
    ⟨(l, j), hj'⟩
  have hw : (-(scaledCoordWeight (dep := fun _ : ι => m + 1) p (m + 1) Finset.univ ⟨(l, j), hj'⟩ : ℤ)) = -1 * (p : ℤ) ^ j := by
    simp [scaledCoordWeight]
  rwa [hw] at h

private theorem mem_weightAtMost_of_mem_filtration {m : ℕ} {P : CoordPolynomial K fun _ : ι => m + 1} {x : ℤ} {γ : ℝ}
    (hP : P ∈ (weightFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F x) (hx : (x : ℝ) * p / (p : ℝ) ^ (m + 1) ≤ γ) :
    P ∈ weightAtMost p (fun _ : ι => m + 1) K 1 γ := by
  have h := SevenSlotEmbedding.mem_weightAtMost_of_filtration (p := p) (fun _ => le_rfl) hP
  simp only [SevenSlotEmbedding.indicatorWeight_univ] at h
  exact mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 h a ha).trans hx

private theorem coeff_mem_weightAtMost_of_degreeBound {m : ℕ} {z : WittVector p (CoordPolynomial K fun _ : ι => m + 1)} {c : ℕ}
    (hz : WittAuxiliary.HasWittDegreeBound (weightFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ) (c : ℤ) m z) {l : ℕ} (hl : l < m + 1) :
    z.coeff l ∈ weightAtMost p (fun _ : ι => m + 1) K 1 (c * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1))) :=
  mem_weightAtMost_of_mem_filtration (hz l (Nat.le_of_lt_succ hl)) (le_of_eq (by push_cast; ring))

private theorem coeff_mem_exactWeight_of_bounds {m : ℕ} {z : WittVector p (CoordPolynomial K fun _ : ι => m + 1)}
    (hu : WittAuxiliary.HasWittDegreeBound (weightFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m z)
    (hd : WittAuxiliary.HasWittDegreeBound (WittAuxiliary.weightFiltration2 K fun v : CoordIndex (fun _ : ι => m + 1) => -(scaledCoordWeight p (m + 1) Finset.univ v : ℤ)) (-1) m z)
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
  have hw : Finsupp.weight (scaledCoordWeight p (m + 1) Finset.univ) a = p ^ l := le_antisymm (hFiltrationCondition a ha) (h2' a ha)
  have h3 := scaled_weight_eq_index_weight_mul (p := p) (dep := fun _ : ι => m + 1) (n := m + 1) (fun _ => le_rfl) Finset.univ a
  simp only [SevenSlotEmbedding.indicatorWeight_univ, hw] at h3
  push_cast at h3
  rw [eq_div_iff (by positivity), pow_succ]
  linear_combination (-1 : ℝ) * h3

private theorem ev_mem_weightAtMost_of_degreeBound {ι' : Type} [Fintype ι'] [DecidableEq ι'] {m : ℕ}
    (z : CoordinateFamily p ι (CoordPolynomial K fun _ : ι' => m + 1)) (c : ℕ)
    (hz : ∀ l, WittAuxiliary.HasWittDegreeBound (weightFiltration p (fun _ : ι' => m + 1) K (m + 1) Finset.univ) (c : ℤ) m (z l))
    {Q : CoordPolynomial K fun _ : ι => m + 1} {γ : ℝ} (hQ : Q ∈ weightAtMost p (fun _ : ι => m + 1) K 1 γ) :
    ev K (fun _ : ι => m + 1) z Q ∈ weightAtMost p (fun _ : ι' => m + 1) K 1 (c * γ) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hmem : ev K (fun _ : ι => m + 1) z Q ∈
      (weightFiltration p (fun _ : ι' => m + 1) K (m + 1) Finset.univ).F ((c : ℤ) * ⌊γ * (p : ℝ) ^ m⌋) := by
    show aeval (fun v : CoordIndex (fun _ : ι => m + 1) => (z v.1.1).coeff v.1.2) Q ∈ _
    refine WittAuxiliary.Filtration2.aeval_mem_of_weight_le _ SevenSlotEmbedding.filtration_mono (fun c' => SevenSlotEmbedding.algebraMap_mem_weightFiltration_zero c')
      (fun v : CoordIndex (fun _ : ι => m + 1) => (c : ℤ) * (scaledCoordWeight p (m + 1) Finset.univ v : ℤ)) _ _ Q
      (fun v _ => ?_) (fun a ha => ?_)
    · have h := hz v.1.1 v.1.2 (Nat.le_of_lt_succ v.2)
      have hw : (scaledCoordWeight p (m + 1) Finset.univ v : ℤ) = (p : ℤ) ^ v.1.2 := by simp [scaledCoordWeight]
      rw [hw]
      exact h
    · have h1 := scaled_weight_eq_index_weight_mul (p := p) (dep := fun _ : ι => m + 1) (n := m + 1) (fun _ => le_rfl) Finset.univ a
      simp only [SevenSlotEmbedding.indicatorWeight_univ] at h1
      have h2 : indexWeight p 1 a ≤ γ := mem_weightAtMost_iff.1 hQ a ha
      have h3 : (Finsupp.weight (scaledCoordWeight p (m + 1) Finset.univ) a : ℝ) ≤ γ * (p : ℝ) ^ m := by
        have h4 : (Finsupp.weight (scaledCoordWeight p (m + 1) Finset.univ) a : ℝ) * p ≤ γ * (p : ℝ) ^ m * p := by
          rw [h1, mul_assoc, ← pow_succ]
          exact mul_le_mul_of_nonneg_right h2 (by positivity)
        exact le_of_mul_le_mul_right h4 hp
      have h5 : (Finsupp.weight (scaledCoordWeight p (m + 1) Finset.univ) a : ℤ) ≤ ⌊γ * (p : ℝ) ^ m⌋ :=
        Int.le_floor.2 (by exact_mod_cast h3)
      have hWeightEq : Finsupp.weight (fun v : CoordIndex (fun _ : ι => m + 1) => (c : ℤ) * (scaledCoordWeight p (m + 1) Finset.univ v : ℤ)) a =
          (c : ℤ) * (Finsupp.weight (scaledCoordWeight p (m + 1) Finset.univ) a : ℤ) := by
        simp [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Nat.cast_sum, mul_left_comm]
      rw [hWeightEq]
      exact mul_le_mul_of_nonneg_left h5 (by positivity)
  refine mem_weightAtMost_of_mem_filtration hmem ?_
  have hf := Int.floor_le (γ * (p : ℝ) ^ m)
  push_cast
  calc (c : ℝ) * ⌊γ * (p : ℝ) ^ m⌋ * p / (p : ℝ) ^ (m + 1) ≤ c * (γ * (p : ℝ) ^ m) * p / (p : ℝ) ^ (m + 1) := by
        gcongr
    _ = c * γ := by field_simp; ring
end ImportedGeneralCase

section PrimeFieldParameters
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K]

private theorem truncate_map_ev_matrixActionFamily {S : Type} [CommRing S] [Algebra K S] (m N : ℕ) (e : Fin N → ℕ)
    (squareSite : Matrix (Fin N) (Fin N) (WittVector p K)) (z : CoordinateFamily p (Fin (N + 1)) S) (j : Fin N) :
    WittVector.truncate (m + 1)
        (WittVector.map (ev K (fun _ : Fin (N + 1) => m + 1) z : CoordPolynomial K (fun _ : Fin (N + 1) => m + 1) →+* S)
          (WittVector.map (ev K (fun _ : Fin N => m + 1) (weightedHomogenizedWittFamily p K m N e) :
              CoordPolynomial K (fun _ : Fin N => m + 1) →+* CoordPolynomial K (fun _ : Fin (N + 1) => m + 1))
            (matrixWittFamily p K m N squareSite j))) =
      WittVector.truncate (m + 1) (∑ k, WittVector.map (algebraMap K S) (squareSite j k) * (z 0 ^ e k * z k.succ)) := by
  have hu : ∀ k, WittVector.truncate (m + 1)
      (WittVector.map (ev K (fun _ : Fin (N + 1) => m + 1) z : CoordPolynomial K (fun _ : Fin (N + 1) => m + 1) →+* S)
        (WittVector.map (ev K (fun _ : Fin N => m + 1) (weightedHomogenizedWittFamily p K m N e) :
            CoordPolynomial K (fun _ : Fin N => m + 1) →+* CoordPolynomial K (fun _ : Fin (N + 1) => m + 1))
          (wittVariables p (fun _ : Fin N => m + 1) K k))) = WittVector.truncate (m + 1) (z 0 ^ e k * z k.succ) := by
    intro k
    rw [truncate_map_eq_of_truncate_eq _ (truncate_map_ev_wittVariables (m + 1) (weightedHomogenizedWittFamily p K m N e) k)]
    simp only [weightedHomogenizedWittFamily, map_mul, map_pow, truncate_map_ev_wittVariables]
  have hsum : WittVector.map (ev K (fun _ : Fin (N + 1) => m + 1) z : CoordPolynomial K (fun _ : Fin (N + 1) => m + 1) →+* S)
        (WittVector.map (ev K (fun _ : Fin N => m + 1) (weightedHomogenizedWittFamily p K m N e) :
            CoordPolynomial K (fun _ : Fin N => m + 1) →+* CoordPolynomial K (fun _ : Fin (N + 1) => m + 1))
          (matrixWittFamily p K m N squareSite j)) =
      ∑ k, WittVector.map (algebraMap K S) (squareSite j k) *
        WittVector.map (ev K (fun _ : Fin (N + 1) => m + 1) z : CoordPolynomial K (fun _ : Fin (N + 1) => m + 1) →+* S)
          (WittVector.map (ev K (fun _ : Fin N => m + 1) (weightedHomogenizedWittFamily p K m N e) :
              CoordPolynomial K (fun _ : Fin N => m + 1) →+* CoordPolynomial K (fun _ : Fin (N + 1) => m + 1))
            (wittVariables p (fun _ : Fin N => m + 1) K k)) := by
    simp only [matrixWittFamily, map_sum, map_mul, map_ev_map_C4, MvPolynomial.algebraMap_eq]
  rw [hsum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_mul, hu k]

variable {p}

private theorem hasWittDegreeBound_twisted_matrixAction {m N : ℕ} (r : ℕ) (e : Fin N → ℕ) (he : ∀ k, e k ≤ r)
    (squareSite : Matrix (Fin N) (Fin N) (WittVector p K)) (l : Fin N) :
    WittAuxiliary.HasWittDegreeBound (weightFiltration p (fun _ : Fin (N + 1) => m + 1) K (m + 1) Finset.univ) ((r + 1 : ℕ) : ℤ) m
      (CoordinateFamily.map (ev K (fun _ : Fin N => m + 1) (weightedHomogenizedWittFamily p K m N e) :
          CoordPolynomial K (fun _ : Fin N => m + 1) →+* CoordPolynomial K (fun _ : Fin (N + 1) => m + 1)) (matrixWittFamily p K m N squareSite) l) := by
  show WittAuxiliary.HasWittDegreeBound _ _ m (WittVector.map _ (∑ k, _))
  rw [map_sum]
  refine WittAuxiliary.HasWittDegreeBound.sum2 fun k _ => ?_
  rw [map_mul, map_ev_map_C4, MvPolynomial.algebraMap_eq]
  refine (WittAuxiliary.HasWittDegreeBound.mul (hasWittDegreeBound_map_C3 _ (fun c => WittAuxiliary.C_mem_weightFiltration _ c) m (squareSite l k)) ?_).of_eq2 (zero_add _)
  refine hasWittDegreeBound_map_ev_wittVariables _ (weightedHomogenizedWittFamily p K m N e) k ?_
  have h := ((hasWittDegreeBound_wittVariables2 (p := p) (K := K) m (0 : Fin (N + 1))).pow (e k)).mul (hasWittDegreeBound_wittVariables2 (p := p) (K := K) m k.succ)
  refine (h.mono SevenSlotEmbedding.filtration_mono ?_)
  have := he k
  push_cast
  omega
end PrimeFieldParameters

section H1
variable (p : ℕ) [Fact p.Prime] (N q d t : ℕ) {R : Type} [CommRing R]

theorem twist_matrixAction_mem_weightAtMost {K : Type} [Field K] (m : ℕ) (e : Fin N → ℕ) (he : ∀ k, e k ≤ rankBound2 N t)
    (squareSite : Matrix (Fin N) (Fin N) (WittVector p K)) {Q : CoordPolynomial K fun _ : Fin N => m + 1} {γ : ℝ}
    (hQ : Q ∈ weightAtMost p (fun _ : Fin N => m + 1) K 1 γ) :
    ev K (fun _ : Fin N => m + 1) (weightedHomogenizedWittFamily p K m N e) (ev K (fun _ : Fin N => m + 1) (matrixWittFamily p K m N squareSite) Q) ∈
      weightAtMost p (fun _ : Fin (N + 1) => m + 1) K 1 ((rankBound2 N t + 1) * γ) := by
  rw [ev_map_eq (ev K (fun _ : Fin N => m + 1) (weightedHomogenizedWittFamily p K m N e)) (matrixWittFamily p K m N squareSite) Q]
  have h := ev_mem_weightAtMost_of_degreeBound _ (rankBound2 N t + 1) (hasWittDegreeBound_twisted_matrixAction (rankBound2 N t) e he squareSite) hQ
  push_cast at h
  exact h

private theorem isUnit_det_map (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (hDetAux4 : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0) (i : Fin d) (f : Fin q) :
    IsUnit ((B f).map (σ i)).det := by
  have h : ((B f).map (σ i)).det = σ i (B f).det := ((σ i).map_det (B f)).symm
  rw [h]
  exact WittVector.isUnit_of_coeff_zero_ne_zero _ (hDetAux4 i f)

theorem inverseMappedMatrix_det_coeff_ne_zero (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (hDetAux4 : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0) (i : Fin d) (f : Fin q) :
    (inverseMappedMatrix p N q d σ B i f).det.coeff 0 ≠ 0 := by
  intro h0
  have h := congrArg (fun x : WittVector p (PrimeCoordinates.PrimeFieldClosure p) => x.coeff 0)
    (Matrix.det_nonsing_inv_mul_det _ (isUnit_det_map p N q d σ B hDetAux4 i f))
  simp only [WittVector.mul_coeff_zero, WittVector.one_coeff_zero] at h
  unfold inverseMappedMatrix at h0
  rw [h0, zero_mul] at h
  exact zero_ne_one h

private theorem hasWittDegreeBound_scaledWittInput (M : ℤ) (i : Fin d) (g : ControlIndex N q (rankBound2 N t))
    (a : Fin (N - 1) → WittVector p (PrimeCoordinates.PrimeFieldClosure p)) (k : Fin (N + 1)) :
    WittAuxiliary.HasWittDegreeBound (weightFiltration p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (wittLength N q t + 1)
      Finset.univ) 1 (wittLength N q t) (scaledMultiIndexFamily p N q d t M i g a k) := by
  refine Fin.cases ?_ (fun k => ?_) k
  · simp only [scaledMultiIndexFamily, Fin.cases_zero]
    exact hasWittDegreeBound_wittVariables2 _ _
  · simp only [scaledMultiIndexFamily, Fin.cases_succ]
    exact hasWittDegreeBound_sum_C_mul _ (fun c => WittAuxiliary.C_mem_weightFiltration _ c) _ _ fun b => hasWittDegreeBound_wittVariables2 _ _

theorem scaledWittInputFamily_coeff_mem (M : ℤ) (i : Fin d) (g : ControlIndex N q (rankBound2 N t))
    (a : Fin (N - 1) → WittVector p (PrimeCoordinates.PrimeFieldClosure p)) (k : Fin (N + 1)) {l : ℕ} (hl : l < wittLength N q t + 1) :
    (scaledMultiIndexFamily p N q d t M i g a k).coeff l ∈ weightAtMost p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1)
      (PrimeCoordinates.PrimeFieldClosure p) 1 ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (wittLength N q t + 1)) := by
  have h := coeff_mem_weightAtMost_of_degreeBound (c := 1) (hasWittDegreeBound_scaledWittInput p N q d t M i g a k) hl
  rwa [Nat.cast_one, one_mul] at h

theorem wittRowCombination_coeff_mem (i : Fin d) (a : Fin (N - 1) → WittVector p (PrimeCoordinates.PrimeFieldClosure p)) (j : Fin N) {l : ℕ}
    (hl : l < wittLength N q t + 1) :
    (wittRowCombination p N q d t (wittLength N q t + 1) i a j).coeff l ∈
      weightAtMost p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) 1
        ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (wittLength N q t + 1)) := by
  have h := coeff_mem_weightAtMost_of_degreeBound (c := 1)
    (hasWittDegreeBound_sum_C_mul _ (fun c => WittAuxiliary.C_mem_weightFiltration _ c) a _ fun b => hasWittDegreeBound_wittVariables2 (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) (ι := VariableIndex2 N q d (rankBound2 N t) × Fin d) _ (VariableIndex2.y b j, i)) hl
  rwa [Nat.cast_one, one_mul] at h

theorem scaledInverseMatrixFamily_coeff_mem (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ) (i : Fin d) (g : ControlIndex N q (rankBound2 N t))
    (a : Fin (N - 1) → WittVector p (PrimeCoordinates.PrimeFieldClosure p)) (j : Fin N) {l : ℕ} (hl : l < wittLength N q t + 1) :
    (multiIndexRelationCombination p N q d t σ B M i g a j).coeff l ∈
      exactWeight p (fun _ : RelationIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) 1
        ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (wittLength N q t + 1)) :=
  coeff_mem_exactWeight_of_bounds
    (hasWittDegreeBound_sum_C_mul _ (fun c => WittAuxiliary.C_mem_weightFiltration _ c) _ _ fun k =>
      hasWittDegreeBound_sum_C_mul _ (fun c => WittAuxiliary.C_mem_weightFiltration _ c) a _ fun b => hasWittDegreeBound_wittVariables2 (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) (ι := RelationIndex2 N q d (rankBound2 N t) × Fin d) _ _)
    (hasWittDegreeBound_sum_C_mul _ (fun c => WittAuxiliary.C_mem_weightFiltration _ c) _ _ fun k =>
      hasWittDegreeBound_sum_C_mul _ (fun c => WittAuxiliary.C_mem_weightFiltration _ c) a _ fun b => hasWittDegreeBound_neg_scaledCoordWeight (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) (ι := RelationIndex2 N q d (rankBound2 N t) × Fin d) _ _) hl

theorem composedWittMatrixFamily_coeff_mem (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ) (i : Fin d) (g : ControlIndex N q (rankBound2 N t))
    (a : Fin (N - 1) → WittVector p (PrimeCoordinates.PrimeFieldClosure p)) (j : Fin N) {l : ℕ} (hl : l < wittLength N q t + 1) :
    (multiIndexInverseTwistFamily p N q d t σ B M i g a j).coeff l ∈
      weightAtMost p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) 1
        ((rankBound2 N t + 1) * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (wittLength N q t + 1))) := by
  have hX : X (⟨(j, l), hl⟩ : CoordIndex fun _ : Fin N => wittLength N q t + 1) ∈
      weightAtMost p (fun _ : Fin N => wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) 1 ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (wittLength N q t + 1)) := by
    have h := WittAuxiliary.X_mem_weightFiltration (R := PrimeCoordinates.PrimeFieldClosure p)
      (fun v : CoordIndex (fun _ : Fin N => wittLength N q t + 1) => (scaledCoordWeight p (wittLength N q t + 1) Finset.univ v : ℤ)) ⟨(j, l), hl⟩
    have hw : (scaledCoordWeight (dep := fun _ : Fin N => wittLength N q t + 1) p (wittLength N q t + 1) Finset.univ ⟨(j, l), hl⟩ : ℤ) =
        (p : ℤ) ^ l := by
      simp [scaledCoordWeight]
    rw [hw] at h
    exact mem_weightAtMost_of_mem_filtration (x := (p : ℤ) ^ l) h (le_of_eq (by push_cast; ring))
  have h1 := twist_matrixAction_mem_weightAtMost p N t (wittLength N q t) (fun k => (g.2 k : ℕ)) (fun k => Nat.lt_succ_iff.mp (g.2 k).2)
    (inverseMappedMatrix p N q d σ B i g.1) hX
  have h2 := ev_mem_weightAtMost_of_degreeBound _ 1 (hasWittDegreeBound_scaledWittInput p N q d t M i g a) h1
  rw [Nat.cast_one, one_mul] at h2
  have he : (multiIndexInverseTwistFamily p N q d t σ B M i g a j).coeff l =
      ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin (N + 1) => wittLength N q t + 1) (scaledMultiIndexFamily p N q d t M i g a)
        (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin N => wittLength N q t + 1)
          (weightedHomogenizedWittFamily p (PrimeCoordinates.PrimeFieldClosure p) (wittLength N q t) N fun k => (g.2 k : ℕ))
          (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin N => wittLength N q t + 1)
            (matrixWittFamily p (PrimeCoordinates.PrimeFieldClosure p) (wittLength N q t) N (inverseMappedMatrix p N q d σ B i g.1)) (X ⟨(j, l), hl⟩))) := by
    have hx : ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin N => wittLength N q t + 1)
        (matrixWittFamily p (PrimeCoordinates.PrimeFieldClosure p) (wittLength N q t) N (inverseMappedMatrix p N q d σ B i g.1)) (X ⟨(j, l), hl⟩) =
        (matrixWittFamily p (PrimeCoordinates.PrimeFieldClosure p) (wittLength N q t) N (inverseMappedMatrix p N q d σ B i g.1) j).coeff l := ev_X _ _
    rw [hx]
    simp only [multiIndexInverseTwistFamily, CoordinateFamily.map, WittVector.map_coeff]
    rfl
  rw [he]
  exact h2

private theorem row_combination_split_identity {A : Type} [CommRing A] {N n : ℕ} (c : Fin N → A) (β : Fin N → Fin N → A)
    (scaleFactorAux scaleFactor7 u : A) (e : Fin N → ℕ) (a : Fin n → A) (y : Fin n → Fin N → A) (y' : Fin N → Fin n → A) (j : Fin N)
    (hm : scaleFactorAux * scaleFactor7 = 1) (hBetaStep2 : ∀ l, ∑ k, c k * β k l = if j = l then 1 else 0) :
    ∑ b, a b * y b j = ∑ k, c k * (u ^ e k * ∑ b, scaleFactorAux * a b * y' k b) +
      ∑ k, c k * scaleFactorAux * ∑ b, a b * (scaleFactor7 * ∑ l, β k l * y b l - u ^ e k * y' k b) := by
  have h1 : ∀ k, c k * (u ^ e k * ∑ b, scaleFactorAux * a b * y' k b) +
      c k * scaleFactorAux * ∑ b, a b * (scaleFactor7 * ∑ l, β k l * y b l - u ^ e k * y' k b) =
      ∑ b, a b * ∑ l, c k * β k l * y b l := by
    intro k
    have h2 : ∀ b, c k * (u ^ e k * (scaleFactorAux * a b * y' k b)) +
        c k * scaleFactorAux * (a b * (scaleFactor7 * ∑ l, β k l * y b l - u ^ e k * y' k b)) = a b * ∑ l, c k * β k l * y b l := by
      intro b
      have hs : ∑ l, c k * β k l * y b l = c k * ∑ l, β k l * y b l := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [hs]
      linear_combination (c k * a b * ∑ l, β k l * y b l) * hm
    have e1 : c k * (u ^ e k * ∑ b, scaleFactorAux * a b * y' k b) = ∑ b, c k * (u ^ e k * (scaleFactorAux * a b * y' k b)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
    have e2 : c k * scaleFactorAux * ∑ b, a b * (scaleFactor7 * ∑ l, β k l * y b l - u ^ e k * y' k b) =
        ∑ b, c k * scaleFactorAux * (a b * (scaleFactor7 * ∑ l, β k l * y b l - u ^ e k * y' k b)) := by
      rw [Finset.mul_sum]
    rw [e1, e2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => h2 b
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  have h3 : ∀ l, ∑ k, c k * β k l * y b l = (if j = l then 1 else 0) * y b l := by
    intro l
    rw [← Finset.sum_mul, hBetaStep2 l]
  simp only [h3, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

private theorem wittRelationFamily_apply (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (matrixIndex : Fin d → Fin q) (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N) (i : Fin d)
    (g : ControlIndex N q (rankBound2 N t)) (k : Fin N) (b : Fin (N - 1)) :
    specializedWittRelations p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (wittLength N q t + 1) (multiIndexLinearRelationIdx N q d t g k b, i) =
      (M : WittVector p (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1)) ^ rankBound2 N t *
          ∑ l, WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p)
              fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (σ i (B g.1 k l)) *
            wittVariables p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (VariableIndex2.y b l, i) -
        wittVariables p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (VariableIndex2.u g, i) ^ (g.2 k : ℕ) *
          wittVariables p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (VariableIndex2.y' g k b, i) := by
  simp only [specializedWittRelations, presentationRelations, relationFamily2, multiIndexLinearRelationIdx, linearForm5, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X,
    eval₂_sum, RingHom.comp_apply]
  simp only [map_intCast]

private theorem truncate_composedWittMatrixFamily_eq (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ) (i : Fin d) (g : ControlIndex N q (rankBound2 N t))
    (a : Fin (N - 1) → WittVector p (PrimeCoordinates.PrimeFieldClosure p)) (j : Fin N) :
    WittVector.truncate (wittLength N q t + 1) (multiIndexInverseTwistFamily p N q d t σ B M i g a j) =
      WittVector.truncate (wittLength N q t + 1) (∑ k, WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (inverseMappedMatrix p N q d σ B i g.1 j k) *
        (wittVariables p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (VariableIndex2.u g, i) ^ (g.2 k : ℕ) *
          ∑ b, WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (inverseIntegerPower2 p N t M) * WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (a b) * wittVariables p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (VariableIndex2.y' g k b, i))) := by
  have h := truncate_map_ev_matrixActionFamily p (wittLength N q t) N (fun k => (g.2 k : ℕ)) (inverseMappedMatrix p N q d σ B i g.1)
    (scaledMultiIndexFamily p N q d t M i g a) j
  have e1 : multiIndexInverseTwistFamily p N q d t σ B M i g a j =
      WittVector.map (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin (N + 1) => wittLength N q t + 1) (scaledMultiIndexFamily p N q d t M i g a) :
          CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin (N + 1) => wittLength N q t + 1) →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1)
        (WittVector.map (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin N => wittLength N q t + 1)
            (weightedHomogenizedWittFamily p (PrimeCoordinates.PrimeFieldClosure p) (wittLength N q t) N fun k => (g.2 k : ℕ)) :
            CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin N => wittLength N q t + 1) →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin (N + 1) => wittLength N q t + 1))
          (matrixWittFamily p (PrimeCoordinates.PrimeFieldClosure p) (wittLength N q t) N (inverseMappedMatrix p N q d σ B i g.1) j)) := by
    simp only [multiIndexInverseTwistFamily, CoordinateFamily.map, AlgHom.toRingHom_eq_coe]
  have e2 : ∑ k, WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1)) (inverseMappedMatrix p N q d σ B i g.1 j k) *
      (scaledMultiIndexFamily p N q d t M i g a 0 ^ (g.2 k : ℕ) * scaledMultiIndexFamily p N q d t M i g a k.succ) = ∑ k, WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (inverseMappedMatrix p N q d σ B i g.1 j k) *
        (wittVariables p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (VariableIndex2.u g, i) ^ (g.2 k : ℕ) *
          ∑ b, WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (inverseIntegerPower2 p N t M) * WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (a b) * wittVariables p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (VariableIndex2.y' g k b, i)) := by
    simp only [scaledMultiIndexFamily, Fin.cases_zero, Fin.cases_succ, MvPolynomial.algebraMap_eq, map_mul]
  rw [e1, h, e2]

private theorem truncate_substitutedInverse_eq (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (matrixIndex : Fin d → Fin q) (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N) (i : Fin d)
    (g : ControlIndex N q (rankBound2 N t)) (a : Fin (N - 1) → WittVector p (PrimeCoordinates.PrimeFieldClosure p)) (j : Fin N) :
    WittVector.truncate (wittLength N q t + 1) (evaluatedMultiIndexCorrection p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i g a j) =
      WittVector.truncate (wittLength N q t + 1) (∑ k, WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (inverseMappedMatrix p N q d σ B i g.1 j k) * WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (inverseIntegerPower2 p N t M) *
        ∑ b, WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (a b) * ((M : WittVector p (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1)) ^ rankBound2 N t *
          ∑ l, WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (σ i (B g.1 k l)) * wittVariables p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (VariableIndex2.y b l, i) -
            wittVariables p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (VariableIndex2.u g, i) ^ (g.2 k : ℕ) * wittVariables p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (VariableIndex2.y' g k b, i))) := by
  have hTruncEq : WittVector.truncate (wittLength N q t + 1) (evaluatedMultiIndexCorrection p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i g a j) =
      WittVector.truncate (wittLength N q t + 1)
        (∑ k, WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (inverseMappedMatrix p N q d σ B i g.1 j k * inverseIntegerPower2 p N t M) *
          ∑ b, WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (a b) * specializedWittRelations p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (wittLength N q t + 1) (multiIndexLinearRelationIdx N q d t g k b, i)) := by
    simp only [evaluatedMultiIndexCorrection, multiIndexRelationCombination, CoordinateFamily.map, AlgHom.toRingHom_eq_coe, map_sum, map_mul, map_ev_map_C4,
      MvPolynomial.algebraMap_eq, truncate_map_ev_wittVariables]
  have hSumMap : (∑ k, WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (inverseMappedMatrix p N q d σ B i g.1 j k * inverseIntegerPower2 p N t M) *
      ∑ b, WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (a b) * specializedWittRelations p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (wittLength N q t + 1) (multiIndexLinearRelationIdx N q d t g k b, i)) = ∑ k, WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (inverseMappedMatrix p N q d σ B i g.1 j k) * WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (inverseIntegerPower2 p N t M) *
        ∑ b, WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (a b) * ((M : WittVector p (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1)) ^ rankBound2 N t *
          ∑ l, WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (σ i (B g.1 k l)) * wittVariables p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (VariableIndex2.y b l, i) -
            wittVariables p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (VariableIndex2.u g, i) ^ (g.2 k : ℕ) * wittVariables p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (VariableIndex2.y' g k b, i)) := by
    simp only [map_mul, wittRelationFamily_apply]
  rw [hTruncEq, hSumMap]

theorem truncate_rowCombination_decomposition (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (matrixIndex : Fin d → Fin q) (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N)
    (hM : ¬ (p : ℤ) ∣ M) (hDetAux4 : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0) (i : Fin d) (g : ControlIndex N q (rankBound2 N t))
    (a : Fin (N - 1) → WittVector p (PrimeCoordinates.PrimeFieldClosure p)) (j : Fin N) :
    WittVector.truncate (wittLength N q t + 1) (wittRowCombination p N q d t (wittLength N q t + 1) i a j) =
      WittVector.truncate (wittLength N q t + 1)
        ((multiIndexInverseTwistFamily p N q d t σ B M i g a + evaluatedMultiIndexCorrection p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i g a) j) := by
  have hCoeffNe : (M : WittVector p (PrimeCoordinates.PrimeFieldClosure p)).coeff 0 ≠ 0 := by
    have h : (M : WittVector p (PrimeCoordinates.PrimeFieldClosure p)).coeff 0 = (M : PrimeCoordinates.PrimeFieldClosure p) :=
      map_intCast (WittVector.constantCoeff (p := p) (R := PrimeCoordinates.PrimeFieldClosure p)) M
    rw [h]
    exact fun h0 => hM ((CharP.intCast_eq_zero_iff (PrimeCoordinates.PrimeFieldClosure p) p M).1 h0)
  have hm : WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (inverseIntegerPower2 p N t M) * (M : WittVector p (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1)) ^ rankBound2 N t = 1 := by
    have h1 : inverseIntegerPower2 p N t M * (M : WittVector p (PrimeCoordinates.PrimeFieldClosure p)) ^ rankBound2 N t = 1 :=
      Ring.inverse_mul_cancel _ ((WittVector.isUnit_of_coeff_zero_ne_zero _ hCoeffNe).pow _)
    have h2 := congrArg (WittVector.map (p := p) (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1)) h1
    rwa [map_mul, map_pow, map_intCast, map_one] at h2
  have hBetaStep2 : ∀ l, ∑ k, WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (inverseMappedMatrix p N q d σ B i g.1 j k) * WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (σ i (B g.1 k l)) = if j = l then 1 else 0 := by
    intro l
    have hinv : inverseMappedMatrix p N q d σ B i g.1 * (B g.1).map (σ i) = 1 :=
      Matrix.nonsing_inv_mul _ (isUnit_det_map p N q d σ B hDetAux4 i g.1)
    have h := congrArg (fun A => WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (A j l)) hinv
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply, map_sum, map_mul] at h
    rw [h]
    split_ifs <;> simp
  have key : wittRowCombination p N q d t (wittLength N q t + 1) i a j = (∑ k, WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (inverseMappedMatrix p N q d σ B i g.1 j k) *
        (wittVariables p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (VariableIndex2.u g, i) ^ (g.2 k : ℕ) *
          ∑ b, WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (inverseIntegerPower2 p N t M) * WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (a b) * wittVariables p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (VariableIndex2.y' g k b, i))) + (∑ k, WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (inverseMappedMatrix p N q d σ B i g.1 j k) * WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (inverseIntegerPower2 p N t M) *
        ∑ b, WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (a b) * ((M : WittVector p (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1)) ^ rankBound2 N t *
          ∑ l, WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (σ i (B g.1 k l)) * wittVariables p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (VariableIndex2.y b l, i) -
            wittVariables p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (VariableIndex2.u g, i) ^ (g.2 k : ℕ) * wittVariables p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (VariableIndex2.y' g k b, i))) := by
    simp only [wittRowCombination]
    exact row_combination_split_identity (fun k => WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (inverseMappedMatrix p N q d σ B i g.1 j k)) (fun k l => WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (σ i (B g.1 k l)))
      (WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (inverseIntegerPower2 p N t M)) ((M : WittVector p (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1)) ^ rankBound2 N t) (wittVariables p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (VariableIndex2.u g, i)) (fun k => (g.2 k : ℕ))
      (fun b => WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (a b)) (fun b l => wittVariables p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (VariableIndex2.y b l, i)) (fun k b => wittVariables p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (VariableIndex2.y' g k b, i)) j hm hBetaStep2
  rw [key, Pi.add_apply, map_add, map_add, truncate_composedWittMatrixFamily_eq, truncate_substitutedInverse_eq]

private theorem map_ev_sum_C_mul {K : Type} [Field K] {ι ι' κ : Type} [Fintype κ] (dep : ι → ℕ) (depPrime : ι' → ℕ)
    (z : CoordinateFamily p ι (CoordPolynomial K depPrime)) (c : κ → WittVector p K) (w : κ → WittVector p (CoordPolynomial K dep)) :
    WittVector.map (ev K dep z : CoordPolynomial K dep →+* CoordPolynomial K depPrime) (∑ b, WittVector.map (C : K →+* CoordPolynomial K dep) (c b) * w b) =
      ∑ b, WittVector.map (C : K →+* CoordPolynomial K depPrime) (c b) * WittVector.map (ev K dep z : CoordPolynomial K dep →+* CoordPolynomial K depPrime) (w b) := by
  simp only [map_sum, map_mul, map_ev_map_C4, MvPolynomial.algebraMap_eq]

private theorem hasWittDegreeBound_wittRelationFamily (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (matrixIndex : Fin d → Fin q) (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N) (i : Fin d)
    (g : ControlIndex N q (rankBound2 N t)) (k : Fin N) (b : Fin (N - 1)) :
    WittAuxiliary.HasWittDegreeBound (weightFiltration p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (wittLength N q t + 1)
      Finset.univ) ((rankBound2 N t + 1 : ℕ) : ℤ) (wittLength N q t)
      (specializedWittRelations p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (wittLength N q t + 1) (multiIndexLinearRelationIdx N q d t g k b, i)) := by
  rw [wittRelationFamily_apply, sub_eq_add_neg]
  have hM' : WittAuxiliary.HasWittDegreeBound (weightFiltration p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
      (wittLength N q t + 1) Finset.univ) 0 (wittLength N q t)
      (M : WittVector p (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1)) := by
    rw [← map_intCast (WittVector.map (p := p) (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p)
      fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1)) M]
    exact hasWittDegreeBound_map_C3 _ (fun c => WittAuxiliary.C_mem_weightFiltration _ c) _ _
  have h1 := (hM'.pow (rankBound2 N t)).mul (hasWittDegreeBound_sum_C_mul _ (fun c => WittAuxiliary.C_mem_weightFiltration _ c)
    (fun l => σ i (B g.1 k l)) _ fun l => hasWittDegreeBound_wittVariables2 (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) (ι := VariableIndex2 N q d (rankBound2 N t) × Fin d) (wittLength N q t) (VariableIndex2.y b l, i))
  have h2 := ((hasWittDegreeBound_wittVariables2 (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) (ι := VariableIndex2 N q d (rankBound2 N t) × Fin d) (wittLength N q t) (VariableIndex2.u g, i)).pow (g.2 k : ℕ)).mul
    (hasWittDegreeBound_wittVariables2 (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) (ι := VariableIndex2 N q d (rankBound2 N t) × Fin d) (wittLength N q t) (VariableIndex2.y' g k b, i))
  have hg : (g.2 k : ℕ) ≤ rankBound2 N t := Nat.lt_succ_iff.mp (g.2 k).2
  refine (h1.mono SevenSlotEmbedding.filtration_mono ?_).add (h2.mono SevenSlotEmbedding.filtration_mono ?_).neg2
  · push_cast
    omega
  · push_cast
    omega

theorem substitutedInverseMatrixFamily_coeff_mem (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (matrixIndex : Fin d → Fin q) (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N) (i : Fin d)
    (g : ControlIndex N q (rankBound2 N t)) (a : Fin (N - 1) → WittVector p (PrimeCoordinates.PrimeFieldClosure p)) (j : Fin N) {l : ℕ}
    (hl : l < wittLength N q t + 1) :
    (evaluatedMultiIndexCorrection p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i g a j).coeff l ∈
      weightAtMost p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) 1
        ((rankBound2 N t + 1) * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (wittLength N q t + 1))) := by
  have hz : WittAuxiliary.HasWittDegreeBound (weightFiltration p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
      (wittLength N q t + 1) Finset.univ) ((rankBound2 N t + 1 : ℕ) : ℤ) (wittLength N q t)
      (evaluatedMultiIndexCorrection p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i g a j) := by
    simp only [evaluatedMultiIndexCorrection, multiIndexRelationCombination, CoordinateFamily.map, AlgHom.toRingHom_eq_coe, map_ev_sum_C_mul]
    exact hasWittDegreeBound_sum_C_mul _ (fun c => WittAuxiliary.C_mem_weightFiltration _ c) _ _ fun k =>
      hasWittDegreeBound_sum_C_mul _ (fun c => WittAuxiliary.C_mem_weightFiltration _ c) a _ fun b =>
        hasWittDegreeBound_map_ev_wittVariables _ _ _ (hasWittDegreeBound_wittRelationFamily p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i g k b)
  have h := coeff_mem_weightAtMost_of_degreeBound hz hl
  push_cast at h
  exact h
end H1

end ArithmeticCore.Roth2.Subspace2
