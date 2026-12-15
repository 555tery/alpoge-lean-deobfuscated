/- Reading edition
Defines perturbation weights and a coefficientwise filtration, relates integer weights to
normalized Witt index weights, and bounds monomial evaluations using filtered Witt
coordinates.
-/

module
public import P.Vojta.M.ModelEliminationStatementChain
public import P.CoordinateModels.F.FrobeniusDescentForWittPolynomials
public import P.CoordinateModels.D.DepthReductionViaFrobeniusEmbedding
public import P.CoordinateModels.W.WittTaylorOperatorsAndTranslation
public import P.CoordinateModels.W.WittWeightFiltrationsAndAnnihilators
public import Q.AdditionalResults.T.TeichmullerScalingAndFilteredWitt

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.WittConstruction.TruncCongr
open AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open ArithmeticCore.UniformSelection.SplitGadget (JetCoeffIndex)

section weights

def pPowerWeight3 (p : ℕ) {ι : Type} {dep : ι → ℕ} (v : CoordIndex dep) : ℤ := (p : ℤ) ^ v.1.2

theorem weight_const_mul3 {σ : Type} (γ : ℤ) (w : σ → ℤ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => γ * w v) a = γ * Finsupp.weight w a := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable {p : ℕ} [Fact p.Prime]

theorem perturbationWeight_nonneg {ι : Type} {dep : ι → ℕ} (a : WittMultiIndex dep) :
    0 ≤ Finsupp.weight (pPowerWeight3 p) a := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_nonneg fun v _ => by simp only [pPowerWeight3, nsmul_eq_mul]; positivity

theorem one_le_weight_of_ne_zero {ι : Type} {dep : ι → ℕ} {a : WittMultiIndex dep} (ha : a ≠ 0) :
    1 ≤ Finsupp.weight (pPowerWeight3 p) a := by
  obtain ⟨v, hmem⟩ := Finsupp.support_nonempty_iff.2 ha
  have hCoeffNe := Finsupp.mem_support_iff.1 hmem
  rw [Finsupp.weight_apply, Finsupp.sum]
  have hnn : ∀ w ∈ a.support, 0 ≤ a w • pPowerWeight3 p w := fun w _ => by
    simp only [pPowerWeight3, nsmul_eq_mul]; positivity
  refine le_trans ?_ (Finset.single_le_sum hnn hmem)
  simp only [pPowerWeight3, nsmul_eq_mul]
  have h1 : (1 : ℤ) ≤ a v := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hCoeffNe
  have h2 : (1 : ℤ) ≤ (p : ℤ) ^ v.1.2 := one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  nlinarith

theorem indexWeight_mul_pow_pred {ι : Type} {n : ℕ} (hn : 0 < n) (a : WittMultiIndex fun _ : ι => n) :
    indexWeight p 1 a * (p : ℝ) ^ (n - 1) = (Finsupp.weight (pPowerWeight3 p) a : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = p * p ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
  induction a using Finsupp.induction_linear with
  | zero => simp [indexWeight]
  | add a b ha hb => rw [multiIndexWeight_add, add_mul, ha, hb, map_add, Int.cast_add]
  | single v k =>
    rw [indexWeight, Finsupp.weight_single, Finsupp.weight_single]
    simp only [Pi.one_apply, one_mul, coordWeight, pPowerWeight3, nsmul_eq_mul]
    push_cast
    rw [hpn, pow_succ]
    field_simp

theorem weight_le_of_indexWeight_le {ι : Type} {n : ℕ} (hn : 0 < n) {a : WittMultiIndex fun _ : ι => n} {c : ℕ}
    (h : indexWeight p 1 a ≤ c) : Finsupp.weight (pPowerWeight3 p) a ≤ c * (p : ℤ) ^ (n - 1) := by
  have h1 := indexWeight_mul_pow_pred (p := p) hn a
  have hp : (0 : ℝ) ≤ (p : ℝ) ^ (n - 1) := by positivity
  have h2 : (Finsupp.weight (pPowerWeight3 p) a : ℝ) ≤ (c : ℝ) * (p : ℝ) ^ (n - 1) := by
    rw [← h1]; exact mul_le_mul_of_nonneg_right h hp
  exact_mod_cast h2

theorem indexWeight_le_of_weight_le {ι : Type} {n : ℕ} (hn : 0 < n) {a : WittMultiIndex fun _ : ι => n} {c : ℕ}
    (h : Finsupp.weight (pPowerWeight3 p) a ≤ c * (p : ℤ) ^ (n - 1)) : indexWeight p 1 a ≤ c := by
  have h1 := indexWeight_mul_pow_pred (p := p) hn a
  have hp : (0 : ℝ) < (p : ℝ) ^ (n - 1) := by have := (Fact.out : p.Prime).pos; positivity
  have h2 : (Finsupp.weight (pPowerWeight3 p) a : ℝ) ≤ (c : ℝ) * (p : ℝ) ^ (n - 1) := by exact_mod_cast h
  rw [← h1] at h2
  exact le_of_mul_le_mul_right h2 hp

theorem coeff_mem_weightAtMost {K : Type} [Field K] {ι : Type} {n : ℕ} (hn : 0 < n) {f : JetCoeffIndex K n ι} {x : ℤ}
    {c : ℕ} (hf : f ∈ (WittAuxiliary.weightFiltration2 K (pPowerWeight3 p)).F x) (hx : x ≤ c * (p : ℤ) ^ (n - 1)) :
    f ∈ weightAtMost p _ K 1 c :=
  mem_weightAtMost_iff.2 fun a ha => indexWeight_le_of_weight_le hn ((WittAuxiliary.mem_weightFiltration_iff.1 hf a ha).trans hx)

end weights

section weightedFiltration5
variable {σ τ : Type} (K : Type) [CommRing K] (wz : τ → ℤ) (ws : σ → ℤ)

def weightedFiltration5 : WittAuxiliary.Filtration2 (MvPolynomial σ (MvPolynomial τ K)) where
  F x :=
    { carrier := {f | ∀ b, f.coeff b ∈ (WittAuxiliary.weightFiltration2 K wz).F (x - Finsupp.weight ws b)}
      zero_mem' := by
        intro b
        have h0 : (0 : MvPolynomial σ (MvPolynomial τ K)).coeff b = 0 := rfl
        rw [h0]
        exact zero_mem _
      add_mem' := by
        intro f g hf hg b
        rw [MvPolynomial.coeff_add]
        exact add_mem (hf b) (hg b)
      neg_mem' := by
        intro f hf b
        rw [coeff_neg]
        exact neg_mem (hf b) }
  one := by
    intro b
    classical
    rw [coeff_one]
    split_ifs with h
    · rw [← h, map_zero, sub_zero]
      exact (WittAuxiliary.weightFiltration2 K wz).one
    · exact zero_mem _
  mul := by
    intro x y f g hf hg b
    classical
    rw [coeff_mul]
    refine sum_mem fun c hc => ?_
    have e : x + y - Finsupp.weight ws b = (x - Finsupp.weight ws c.1) + (y - Finsupp.weight ws c.2) := by
      have hb : c.1 + c.2 = b := Finset.HasAntidiagonal.mem_antidiagonal.1 hc
      rw [← hb, map_add]
      ring
    rw [e]
    exact (WittAuxiliary.weightFiltration2 K wz).mul (hf c.1) (hg c.2)

variable {K wz ws}

theorem weightedFiltration_mono2 : Monotone (weightedFiltration5 K wz ws).F := by
  intro x y hxy f hf b
  exact WittAuxiliary.weightFiltration_monotone wz (sub_le_sub_right hxy _) (hf b)

theorem C_mem_weightedFiltration2 {x : ℤ} {a : MvPolynomial τ K} (ha : a ∈ (WittAuxiliary.weightFiltration2 K wz).F x) :
    (C a : MvPolynomial σ (MvPolynomial τ K)) ∈ (weightedFiltration5 K wz ws).F x := by
  intro b
  classical
  rw [coeff_C]
  split_ifs with h
  · rw [← h, map_zero, sub_zero]
    exact ha
  · exact zero_mem _

theorem X_mem_weightedFiltration2 (v : σ) : (X v : MvPolynomial σ (MvPolynomial τ K)) ∈ (weightedFiltration5 K wz ws).F (ws v) := by
  intro b
  classical
  rw [coeff_X']
  split_ifs with h
  · rw [← h, Finsupp.weight_single, one_smul, sub_self]
    exact (WittAuxiliary.weightFiltration2 K wz).one
  · exact zero_mem _

end weightedFiltration5

section taylor
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem ev_map_C {ι σ : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B] (x : CoordinateFamily p ι B)
    (R : CoordPolynomial K dep) : ev K dep (CoordinateFamily.map (C : B →+* MvPolynomial σ B) x) R = C (ev K dep x R) := by
  have h := ev_map_eq (IsScalarTower.toAlgHom K B (MvPolynomial σ B)) x R
  rw [IsScalarTower.coe_toAlgHom, algebraMap_eq, IsScalarTower.toAlgHom_apply, algebraMap_eq] at h
  exact h.symm

theorem ev_wittVariables_monomial {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B] (I : WittMultiIndex dep) :
    ev K dep (wittVariables p dep B) (monomial I (1 : K)) = monomial I 1 := by
  have h := ev_witt_variables (p := p) (K := B) (dep := dep) (monomial I (1 : B))
  simp only [ev, aeval_monomial, map_one, one_mul] at h ⊢
  exact h

theorem coeff_ev_add_wittVariables {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B] (x : CoordinateFamily p ι B)
    (R : CoordPolynomial K dep) (I : WittMultiIndex dep) :
    (ev K dep (CoordinateFamily.map (C : B →+* CoordPolynomial B dep) x + wittVariables p dep B) R).coeff I = ev K dep x (D p K I R) := by
  classical
  rw [ev_add_taylor (CoordinateFamily.map C x) (wittVariables p dep B) R (s := insert I (wittAdditionPullback p dep K R).support) (Finset.subset_insert _ _),
    coeff_sum, Finset.sum_eq_single I]
  · rw [ev_map_C, ev_wittVariables_monomial, coeff_C_mul, coeff_monomial, if_pos rfl, mul_one]
  · intro J _ hJNe
    rw [ev_map_C, ev_wittVariables_monomial, coeff_C_mul, coeff_monomial, if_neg hJNe, mul_zero]
  · intro h
    exact absurd (Finset.mem_insert_self _ _) h

theorem hasWittDegreeBound_wittVariables_of_X_mem {ι : Type} {dep : ι → ℕ} {R : Type} [CommRing R] (Φ : WittAuxiliary.Filtration2 (CoordPolynomial R dep)) {γ : ℤ} (l : ι)
    (m : ℕ) (h : ∀ v : CoordIndex dep, v.1.1 = l → X v ∈ Φ.F (γ * (p : ℤ) ^ v.1.2)) :
    WittAuxiliary.HasWittDegreeBound Φ γ m (wittVariables p dep R l) := by
  intro j _
  by_cases hj : j < dep l
  · have hc : (wittVariables p dep R l).coeff j = X ⟨(l, j), hj⟩ := by simp [wittVariables, hj]
    rw [hc]
    exact h ⟨(l, j), hj⟩ rfl
  · have hc : (wittVariables p dep R l).coeff j = 0 := by simp [wittVariables, hj]
    rw [hc]
    exact zero_mem _

theorem ev_monomial_mem_filtration {ι S : Type} {n : ℕ} [CommRing S] [Algebra K S] (Φ : WittAuxiliary.Filtration2 S) (hm : Monotone Φ.F)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) {z : CoordinateFamily p ι S} {γ : ℤ} (hz : ∀ l, WittAuxiliary.HasWittDegreeBound Φ γ (n - 1) (z l))
    (a : WittMultiIndex fun _ : ι => n) :
    ev K _ z (monomial a (1 : K)) ∈ Φ.F (γ * Finsupp.weight (pPowerWeight3 p) a) := by
  unfold ev
  refine Φ.aeval_mem_of_weight_le hm hK (fun v => γ * pPowerWeight3 p v) _ _ _
    (fun v _ => hz v.1.1 v.1.2 (Nat.le_sub_one_of_lt v.2)) ?_
  intro b hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb), weight_const_mul3]

end taylor

end ArithmeticCore.V.WittConstruction.TruncCongr
