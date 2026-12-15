/- Reading edition
Proves that Witt evaluation and linear combinations preserve degree bounds and derives
exact coordinate weights from bounds for opposite weight filtrations.
-/

import P.ExplicitBounds.S.ScaledWittMatrixSubstitutions
import P.CoordinateModels.R.ReindexingAndWeightFiltrations
import P.CoordinateModels.W.WittTaylorOperatorsAndTranslation
import P.CoordinateModels.W.WittAdditionPullbackVariables
import Q.AdditionalResults.T.TeichmullerScalingAndFilteredWitt
section

noncomputable section
namespace ArithBounds.SubspaceTheorem2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

section ImportedGeneralCase
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem truncate_map_eq_of_truncate_eq {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {n : ℕ}
    {x y : WittVector p A} (h : WittVector.truncate n x = WittVector.truncate n y) :
    WittVector.truncate n (WittVector.map f x) = WittVector.truncate n (WittVector.map f y) := by
  rw [AdditionPullback.truncate_eq_iff_coeff] at h ⊢
  intro j hj
  rw [WittVector.map_coeff, WittVector.map_coeff, h j hj]

theorem truncate_map_ev_witt_variables {ι S : Type} [CommRing S] [Algebra K S] (n : ℕ) (z : CoordinateFamily p ι
    S) (l : ι) :
    WittVector.truncate n (WittVector.map (ev K (fun _ : ι => n) z : CoordPolynomial K (fun _ : ι => n) →+* S)
      (wittVariables p (fun _ : ι => n) K l)) = WittVector.truncate n (z l) := by
  refine AdditionPullback.truncate_eq_iff_coeff.2 fun j hj => ?_
  rw [WittVector.map_coeff]
  show ev K (fun _ : ι => n) z ((wittVariables p (fun _ : ι => n) K l).coeff j) = _
  rw [show (wittVariables p (fun _ : ι => n) K l).coeff j = X (⟨(l, j), hj⟩ : CoordIndex fun _ : ι => n) from
      dif_pos hj]
  exact ev_X z _

theorem map_ev_map_C2 {ι S : Type} [CommRing S] [Algebra K S] (dep : ι → ℕ) (z : CoordinateFamily p ι S)
    (c : WittVector p K) :
    WittVector.map (ev K dep z : CoordPolynomial K dep →+* S) (WittVector.map (C : K →+* CoordPolynomial K dep) c) =
      WittVector.map (algebraMap K S) c := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
  exact aeval_C _ _

theorem map_C_witt_degree_bound_zero {ι : Type} {dep : ι → ℕ} (Φ : WittAuxiliary.Filtration2 (CoordPolynomial K dep)) (hΦ : ∀ c : K, C c ∈
    Φ.F 0) (m : ℕ)
    (c : WittVector p K) : WittAuxiliary.HasWittDegreeBound Φ 0 m (WittVector.map (C : K →+* CoordPolynomial K dep) c) := fun j _ => by
  rw [WittVector.map_coeff, zero_mul]
  exact hΦ _

theorem witt_degree_bound_linear_combination {ι κ : Type} [Fintype κ] {dep : ι →
    ℕ} (Φ : WittAuxiliary.Filtration2 (CoordPolynomial K dep))
    (hΦ : ∀ c : K, C c ∈ Φ.F 0) {γ : ℤ} {m : ℕ} (c : κ → WittVector p K) (w : κ → WittVector p (CoordPolynomial
        K dep))
    (hw : ∀ b, WittAuxiliary.HasWittDegreeBound Φ γ m (w b)) : WittAuxiliary.HasWittDegreeBound Φ γ m (∑ b,
        WittVector.map (C : K →+* CoordPolynomial K dep) (c b)
        * w b) :=
  WittAuxiliary.HasWittDegreeBound.sum2 fun b _ => ((map_C_witt_degree_bound_zero Φ hΦ m (c b)).mul (hw b)).of_eq2 (zero_add γ)

theorem map_ev_witt_variables_degree_bound {ι ι' : Type} {depPrime : ι' → ℕ} (Φ : WittAuxiliary.Filtration2
    (CoordPolynomial K depPrime)) {γ : ℤ} {m :
    ℕ}
    (z : CoordinateFamily p ι (CoordPolynomial K depPrime)) (l : ι) (h : WittAuxiliary.HasWittDegreeBound Φ γ m (z l)) :
    WittAuxiliary.HasWittDegreeBound Φ γ m (WittVector.map (ev K (fun _ : ι => m + 1) z : CoordPolynomial K (fun _ : ι =>
        m + 1) →+* CoordPolynomial K
        depPrime)
      (wittVariables p (fun _ : ι => m + 1) K l)) := fun j hj => by
  rw [AdditionPullback.truncate_eq_iff_coeff.1 (truncate_map_ev_witt_variables (m + 1) z l) j (Nat.lt_succ_of_le hj)]
  exact h j hj

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem witt_variables_degree_bound2 (m : ℕ) (l : ι) :
    WittAuxiliary.HasWittDegreeBound (weightFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m
        (wittVariables p (fun _ : ι => m + 1)
        K l) :=
  (genericWitt_degreeBound (p := p) (dep := fun _ : ι => m + 1) (K := K) Finset.univ l m).of_eq2 (by simp)

omit [Fact p.Prime] in
theorem witt_variables_neg_weight_degree_bound (m : ℕ) (l : ι) :
    WittAuxiliary.HasWittDegreeBound (WittAuxiliary.weightFiltration2 K fun v : CoordIndex (fun _ : ι =>
        m + 1) => -(scaledCoordWeight p (m + 1) Finset.univ v :
        ℤ)) (-1) m
      (wittVariables p (fun _ : ι => m + 1) K l) := by
  intro j hj
  have hj' : j < m + 1 := Nat.lt_succ_of_le hj
  rw [show (wittVariables p (fun _ : ι => m + 1) K l).coeff j = X (⟨(l, j), hj'⟩ : CoordIndex fun _ : ι => m + 1)
      from dif_pos hj']
  have h := WittAuxiliary.X_mem_weightFiltration (R := K) (fun v : CoordIndex (fun _ : ι => m + 1) => -(scaledCoordWeight p (m + 1)
      Finset.univ v : ℤ))
    ⟨(l, j), hj'⟩
  have hw : (-(scaledCoordWeight (dep := fun _ : ι => m + 1) p (m + 1) Finset.univ ⟨(l, j), hj'⟩ : ℤ)) = -1 * (p
      : ℤ) ^ j := by
    simp [scaledCoordWeight]
  rwa [hw] at h

theorem mem_weight_at_most_of_mem_filtration {m : ℕ} {P : CoordPolynomial K fun _ : ι => m + 1} {x : ℤ} {γ : ℝ}
    (hP : P ∈ (weightFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F x) (hx : (x : ℝ) * p / (p :
        ℝ) ^ (m + 1) ≤ γ) :
    P ∈ weightAtMost p (fun _ : ι => m + 1) K 1 γ := by
  have h := SevenSlotEmbedding.mem_weightAtMost_of_filtration (p := p) (fun _ => le_rfl) hP
  simp only [SevenSlotEmbedding.indicatorWeight_univ] at h
  exact mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 h a ha).trans hx

theorem coeff_mem_weight_at_most_of_degree_bound {m : ℕ} {z : WittVector p (CoordPolynomial K fun _ : ι => m + 1)} {c : ℕ}
    (hz : WittAuxiliary.HasWittDegreeBound (weightFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ) (c : ℤ) m z) {l : ℕ} (hl :
        l < m + 1) :
    z.coeff l ∈ weightAtMost p (fun _ : ι => m + 1) K 1 (c * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1))) :=
  mem_weight_at_most_of_mem_filtration (hz l (Nat.le_of_lt_succ hl)) (le_of_eq (by push_cast; ring))

theorem coeff_mem_exact_weight_of_degree_bounds {m : ℕ} {z : WittVector p (CoordPolynomial K fun _ : ι => m + 1)}
    (hu : WittAuxiliary.HasWittDegreeBound (weightFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m z)
    (hd : WittAuxiliary.HasWittDegreeBound (WittAuxiliary.weightFiltration2 K fun v : CoordIndex (fun _ : ι =>
        m + 1) => -(scaledCoordWeight p (m + 1) Finset.univ v :
        ℤ)) (-1) m z)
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
  have hw : Finsupp.weight (scaledCoordWeight p (m + 1) Finset.univ) a = p ^ l := le_antisymm (hFiltrationCondition a ha) (h2' a
      ha)
  have h3 := scaled_weight_eq_index_weight_mul (p := p) (dep := fun _ : ι => m + 1) (n := m + 1) (fun _ =>
      le_rfl) Finset.univ a
  simp only [SevenSlotEmbedding.indicatorWeight_univ, hw] at h3
  push_cast at h3
  rw [eq_div_iff (by positivity), pow_succ]
  linear_combination (-1 : ℝ) * h3

end ImportedGeneralCase
end ArithBounds.SubspaceTheorem2
