/- Reading edition
Combines rescaled filtration laws, polynomial degree bounds, and weighted span estimates
to place Witt substitution coefficients in the evaluated filtration at level (c + k + 2)⁴.
-/

import P.Arithmetic.F.FilteredWittCoefficientCalculus
import P.Arithmetic.W.WittIncrementSpecialisation

noncomputable section
namespace ArithmeticCore.FixedDegree2.WittGroundRelation
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.UniformSelection.SplitGadget (JetCoeffIndex evalWittPolynomial)
open ArithmeticCore.V.PeriodRepresentation (evalSpace WittWeightBound)
open Fintype (card)

private theorem total_degree_pderiv_le {ι R : Type} [CommRing R] (i : ι) (f : MvPolynomial ι R) :
    (pderiv i f).totalDegree ≤ f.totalDegree := by
  classical
  refine Finset.sup_le fun a ha => ?_
  rw [mem_support_iff, coeff_pderiv] at ha
  have h1 : a + Finsupp.single i 1 ∈ f.support := mem_support_iff.2 (left_ne_zero_of_mul ha)
  refine le_trans ?_ (le_totalDegree h1)
  show a.degree ≤ (a + Finsupp.single i 1).degree
  rw [map_add]; exact Nat.le_add_right _ _

section Span
variable (p m : ℕ) [Fact p.Prime] (K : Type) [Field K] {S η μ : Type} [CommRing S] [Algebra K S]

def scaledEvaluatedFiltration (w : η → WittVector p S) (c : ℕ) : ℤ → Submodule K (CoordPolynomial S fun _ : μ => m + 1) :=
  weightedCoeffSubmodule p m fun n _ => evalSpace p K (m + 1) w ((c : ℝ) * n / (p : ℝ) ^ m)

variable {p m K}

theorem mem_rescaledEvaluatedFiltration_iff {w : η → WittVector p S} {c : ℕ} {n : ℤ} {f : CoordPolynomial S fun _ : μ => m + 1} :
    f ∈ scaledEvaluatedFiltration p m K w c n ↔ ∀ d, f.coeff d ∈ evalSpace p K (m + 1) w ((c : ℝ) * n / (p : ℝ) ^ m) :=
  Iff.rfl

theorem rescaledEvaluatedFiltration_laws [CharP K p] (hSLLe : PeriodRepresentation.weightedSpanLawsStatement) (w : η → WittVector p S) (c : ℕ) :
    IsMultiplicativeFiltration (scaledEvaluatedFiltration p m K (μ := μ) w c) := by
  obtain ⟨hmono, h1, hmul, -⟩ := hSLLe p K (m + 1) η S w
  refine coeffwiseFiltration_isMultiplicative (fun U a b hab => hmono ?_) ?_ (fun a b U U' => ?_)
  · have : (a : ℝ) ≤ b := by exact_mod_cast hab
    gcongr
  · simpa using h1
  · rw [Submodule.mul_le]
    intro y hy z hz
    have := hmul _ _ y z hy hz
    convert this using 2
    push_cast
    ring

theorem C_mem_rescaledEvaluatedFiltration {w : η → WittVector p S} {c : ℕ} {n : ℤ} {s : S}
    (hs : s ∈ evalSpace p K (m + 1) w ((c : ℝ) * n / (p : ℝ) ^ m)) :
    (C s : CoordPolynomial S fun _ : μ => m + 1) ∈ scaledEvaluatedFiltration p m K w c n := by
  classical
  rw [mem_rescaledEvaluatedFiltration_iff]
  intro d
  rw [coeff_C]
  split_ifs
  · exact hs
  · exact zero_mem _

theorem X_mem_rescaledEvaluatedFiltration [CharP K p] (hSLLe : PeriodRepresentation.weightedSpanLawsStatement) {w : η → WittVector p S} {c : ℕ} {n : ℤ}
    (hn : 0 ≤ n) (v : CoordIndex fun _ : μ => m + 1) : (X v : CoordPolynomial S fun _ : μ => m + 1) ∈ scaledEvaluatedFiltration p m K w c n := by
  classical
  obtain ⟨hmono, h1, -⟩ := hSLLe p K (m + 1) η S w
  rw [mem_rescaledEvaluatedFiltration_iff]
  intro d
  rw [coeff_X']
  split_ifs
  · refine hmono ?_ h1
    have : (0 : ℝ) ≤ n := by exact_mod_cast hn
    positivity
  · exact zero_mem _
end Span

section Frame
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S σ ν κ : Type} [Field K] [CharP K p] [CommRing S]
  [Algebra K S] [Fintype σ] [Fintype ν] [Fintype κ] [DecidableEq κ] {η : Type}

theorem ground_relation_of_coeff_mem_rescaled (w : η → WittVector p S) (c : ℕ) (A : Finset κ) {R : Type} [CommRing R]
    (f : R →+* AuxiliaryWittPolynomial2 m S ν κ A) (g : R → S) (hf : ∀ r, f r = C (C (g r))) {γ : ℤ}
    (y : WittVector p R) (hy : ∀ j ≤ m, g (y.coeff j) ∈
      evalSpace p K (m + 1) w ((c : ℝ) * ((p : ℝ) ^ j * (2 * j - γ)) / (p : ℝ) ^ m)) :
    GroundRelation p m (scaledEvaluatedFiltration p m K (μ := ν × A) w c) 0 γ (WittVector.map f y) := by
  classical
  intro j hj I
  rw [WittVector.map_coeff, hf, coeff_C]
  split_ifs with h
  · subst h
    refine C_mem_rescaledEvaluatedFiltration ?_
    convert hy j hj using 3
    simp only [map_zero, zero_sub]
    push_cast
    ring
  · exact zero_mem _

theorem coeff_mem_of_weightedSpanBound (hSLLe : PeriodRepresentation.weightedSpanLawsStatement) {w : η → WittVector p S} {c : ℕ}
    {a : WittVector p S} (ha : WittWeightBound p K (m + 1) w c a) {j : ℕ} (hj : j ≤ m) :
    a.coeff j ∈ evalSpace p K (m + 1) w
      ((c : ℝ) * ((p : ℝ) ^ j * (2 * j - ((-1 : ℤ) : ℝ))) / (p : ℝ) ^ m) := by
  obtain ⟨hmono, -⟩ := hSLLe p K (m + 1) η S w
  refine hmono ?_ (ha j (Nat.lt_succ_of_le hj))
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [div_le_div_iff₀ (pow_pos hp _) (pow_pos hp _)]
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  calc (c : ℝ) * (p : ℝ) ^ (j + 1) * (p : ℝ) ^ m = c * p ^ j * p ^ m * p * 1 := by ring
    _ ≤ c * p ^ j * p ^ m * p * (2 * j + 1) := by gcongr; linarith
    _ = c * (p ^ j * (2 * j - ((-1 : ℤ) : ℝ))) * p ^ (m + 1) := by push_cast; ring

theorem coeff_mem_coord_filtration (hSLLe : PeriodRepresentation.weightedSpanLawsStatement) (hSub : WittFiltrationCriterion) {η : Type} (w : η → WittVector p S) {c k : ℕ}
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : CoordinateFamily p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (I' : WittMultiIndex fun _ : σ ⊕ ν => m + 1)
    (I : WittMultiIndex fun _ : κ => m + 1) (d : WittMultiIndex fun _ : ν × A => m + 1)
    (hk : m + 2 ≤ k) (hρ : ∀ i, (ρ i).totalDegree ≤ k)
    (hx : ∀ l, WittWeightBound p K (m + 1) w c (x l) ∧ ∀ a, WittWeightBound p K (m + 1) w c (v l a))
    (hI : Finsupp.weight (fun q : CoordIndex fun _ : σ ⊕ ν => m + 1 => p ^ q.1.2) I' ≤ k * p ^ m) :
    ((ev (CoordPolynomial S fun _ : ν × A => m + 1) (fun _ : σ ⊕ ν => m + 1) (formalWittSubstitution ρ x v A)
      (monomial I' 1)).coeff I).coeff d ∈ evalSpace p K (m + 1) w ((c + k + 2) ^ 4 : ℕ) := by
  classical
  have hΦ : IsMultiplicativeFiltration (scaledEvaluatedFiltration p m K (μ := ν × A) w c) := rescaledEvaluatedFiltration_laws hSLLe w c
  obtain ⟨hmono, h1, -⟩ := hSLLe p K (m + 1) η S w
  have hMulVal : ∀ {γ γ' δ : ℤ} {a b : WittVector p (AuxiliaryWittPolynomial2 m S ν κ A)}, δ ≤ γ + γ' →
      GroundRelation p m (scaledEvaluatedFiltration p m K (μ := ν × A) w c) 0 γ a →
      GroundRelation p m (scaledEvaluatedFiltration p m K (μ := ν × A) w c) 0 γ' b →
      GroundRelation p m (scaledEvaluatedFiltration p m K (μ := ν × A) w c) 0 δ (a * b) :=
    fun h ha hb => GroundRelation.mono hΦ h (GroundRelation.mul hSub hΦ ha hb)
  have hK : ∀ b : WittVector p K, GroundRelation p m (scaledEvaluatedFiltration p m K (μ := ν × A) w c) 0 0
      (WittVector.map (algebraMap K (AuxiliaryWittPolynomial2 m S ν κ A)) b) := fun b =>
    ground_relation_of_coeff_mem_rescaled w c A _ (algebraMap K S) (fun r => by simp [MvPolynomial.algebraMap_apply]) b
      fun j _ => by
        refine hmono ?_ (by rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ _ h1)
        simp only [Int.cast_zero, sub_zero]
        positivity
  have hS : ∀ s : WittVector p S, (∀ j ≤ m, s.coeff j ∈ evalSpace p K (m + 1) w
      ((c : ℝ) * ((p : ℝ) ^ j * (2 * j - ((-1 : ℤ) : ℝ))) / (p : ℝ) ^ m)) →
      GroundRelation p m (scaledEvaluatedFiltration p m K (μ := ν × A) w c) 0 (-1)
        (WittVector.map (algebraMap S (AuxiliaryWittPolynomial2 m S ν κ A)) s) := fun s hs =>
    ground_relation_of_coeff_mem_rescaled w c A _ id (fun r => by simp [MvPolynomial.algebraMap_apply]) s hs
  have hX : ∀ l, GroundRelation p m (scaledEvaluatedFiltration p m K (μ := ν × A) w c) 0 (-1)
      (WittVector.map (algebraMap S (AuxiliaryWittPolynomial2 m S ν κ A)) (x l)) := fun l =>
    hS _ fun j hj => coeff_mem_of_weightedSpanBound hSLLe (hx l).1 hj
  have hV : ∀ l a, GroundRelation p m (scaledEvaluatedFiltration p m K (μ := ν × A) w c) 0 (-1)
      (WittVector.map (algebraMap S (AuxiliaryWittPolynomial2 m S ν κ A)) (v l a)) := fun l a =>
    hS _ fun j hj => coeff_mem_of_weightedSpanBound hSLLe ((hx l).2 a) hj
  have hu : ∀ a : κ, GroundRelation p m (scaledEvaluatedFiltration p m K (μ := ν × A) w c) 0 0
      (wittVariables p (fun _ : κ => m + 1) (CoordPolynomial S fun _ : ν × A => m + 1) a) := fun a =>
    GroundRelation.wittVariables hΦ a fun j _ => by
      change (p : ℤ) ^ j * ((0 : ℤ) - 2 * j) ≤ 0
      have : (0 : ℤ) ≤ (p : ℤ) ^ j * j := by positivity
      nlinarith
  have hT : ∀ q, GroundRelation p m (scaledEvaluatedFiltration p m K (μ := ν × A) w c) 0 0
      (WittVector.map C (formalDirectionalDerivative (m := m) ρ x v A q)) := fun q =>
    GroundRelation.map_C2 (κ := κ) (ω := 0) _ fun j hj => by
      rw [formalDirectionalDerivative, WittVector.coeff_mk, dif_pos (Nat.lt_succ_of_le hj)]
      refine X_mem_rescaledEvaluatedFiltration hSLLe ?_ _
      have : (0 : ℤ) ≤ (p : ℤ) ^ j * j := by positivity
      nlinarith
  have hfr : ∀ l, GroundRelation p m (scaledEvaluatedFiltration p m K (μ := ν × A) w c) 0 (-1) (liftedLinearIncrement (m := m) v A l) :=
    fun l => GroundRelation.sum2 hSub hΦ _ _ fun a _ => hMulVal (by norm_num) (hV l a) (hu a)
  have hE : ∀ z : σ ⊕ ν → WittVector p (AuxiliaryWittPolynomial2 m S ν κ A),
      (∀ l, GroundRelation p m (scaledEvaluatedFiltration p m K (μ := ν × A) w c) 0 (-1) (z l)) →
      ∀ F : MvPolynomial (σ ⊕ ν) (WittVector p K), F.totalDegree ≤ k →
      GroundRelation p m (scaledEvaluatedFiltration p m K (μ := ν × A) w c) 0 (-(k : ℤ))
        (eval₂ (WittVector.map (algebraMap K (AuxiliaryWittPolynomial2 m S ν κ A))) z F) :=
    fun z hz F hF => GroundRelation.eval_of_totalDegree_le hSub hΦ _ z hK hz F hF
  have hsum : ∀ l, GroundRelation p m (scaledEvaluatedFiltration p m K (μ := ν × A) w c) 0 (-1)
      (WittVector.map (algebraMap S (AuxiliaryWittPolynomial2 m S ν κ A)) (x l) + liftedLinearIncrement (m := m) v A l) :=
    fun l => (GroundRelation.add hSub hΦ (hX l) (hfr l)).1
  have hGround : ∀ l, GroundRelation p m (scaledEvaluatedFiltration p m K (μ := ν × A) w c) 0 (-((k : ℤ) + 1))
      (formalWittSubstitution ρ x v A l) := by
    intro l
    cases l with
    | inl s =>
      simp only [formalWittSubstitution, Sum.elim_inl]
      exact GroundRelation.mono hΦ (by linarith) (hfr (.inl s))
    | inr i =>
      simp only [formalWittSubstitution, Sum.elim_inr]
      refine (GroundRelation.add hSub hΦ (GroundRelation.add hSub hΦ (GroundRelation.sub2 hSub hΦ (GroundRelation.sub2 hSub hΦ ?_ ?_) ?_) ?_).1 ?_).1
      · exact GroundRelation.mono hΦ (by linarith) (hE _ hsum _ (hρ i))
      · exact GroundRelation.mono hΦ (by linarith) (hE _ hX _ (hρ i))
      · exact GroundRelation.sum2 hSub hΦ _ _ fun l _ =>
          hMulVal (by linarith) (hE _ hX _ ((total_degree_pderiv_le _ _).trans (hρ i))) (hfr l)
      · exact GroundRelation.sum2 hSub hΦ _ _ fun a _ => hMulVal (δ := -((k : ℤ) + 1)) (by linarith)
          (GroundRelation.sum2 hSub hΦ _ _ fun l _ => hMulVal (δ := -((k : ℤ) + 1)) (by linarith)
            (hE _ hX _ ((total_degree_pderiv_le _ _).trans (hρ i))) (hV l a)) (hu a)
      · exact GroundRelation.sum2 hSub hΦ _ _ fun a _ => hMulVal (by linarith) (hT _) (hu a)
  have hSubst := GroundRelation.ev_monomial_coeff_mem hSub hΦ (fun _ => -((k : ℤ) + 1)) (formalWittSubstitution ρ x v A) hGround I' I
  rw [mem_rescaledEvaluatedFiltration_iff] at hSubst
  refine hmono ?_ (hSubst d)
  beta_reduce
  have h0 : Finsupp.weight (0 : (CoordIndex fun _ : κ => m + 1) → ℤ) I = 0 := by simp [Finsupp.weight_apply]
  have hN : -Finsupp.weight (fun v : CoordIndex fun _ : σ ⊕ ν => m + 1 =>
        (p : ℤ) ^ v.1.2 * (-((k : ℤ) + 1) - 2 * v.1.2)) I' ≤
      ((k : ℤ) + 1 + 2 * m) *
        ((Finsupp.weight (fun q : CoordIndex fun _ : σ ⊕ ν => m + 1 => p ^ q.1.2) I' : ℕ) : ℤ) := by
    simp only [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, smul_eq_mul, Nat.cast_sum,
      Nat.cast_mul, Nat.cast_pow, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun q _ => ?_
    have hq : (q.1.2 : ℤ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ q.2
    have hIP : (0 : ℤ) ≤ (I' q : ℤ) * (p : ℤ) ^ q.1.2 := by positivity
    nlinarith [mul_nonneg hIP (sub_nonneg.mpr hq)]
  have hW : ((Finsupp.weight (fun q : CoordIndex fun _ : σ ⊕ ν => m + 1 => p ^ q.1.2) I' : ℕ) : ℤ) ≤
      k * p ^ m := by exact_mod_cast hI
  have hArith : c * (k + 1 + 2 * m) * k ≤ (c + k + 2) ^ 4 := by
    have e1 : c * (k + 1 + 2 * m) * k ≤ (c + k + 2) * (3 * (c + k + 2)) * (c + k + 2) := by
      gcongr <;> omega
    have h3 : 3 ≤ c + k + 2 := by omega
    calc c * (k + 1 + 2 * m) * k ≤ (c + k + 2) * (3 * (c + k + 2)) * (c + k + 2) := e1
      _ = 3 * ((c + k + 2) * (c + k + 2) * (c + k + 2)) := by ring
      _ ≤ (c + k + 2) * ((c + k + 2) * (c + k + 2) * (c + k + 2)) := Nat.mul_le_mul_right _ h3
      _ = (c + k + 2) ^ 4 := by ring
  have hWeightEq : (c : ℤ) * (Finsupp.weight (0 : (CoordIndex fun _ : κ => m + 1) → ℤ) I -
      Finsupp.weight (fun v : CoordIndex fun _ : σ ⊕ ν => m + 1 =>
        (p : ℤ) ^ v.1.2 * (-((k : ℤ) + 1) - 2 * v.1.2)) I') ≤
      (((c + k + 2) ^ 4 : ℕ) : ℤ) * (p : ℤ) ^ m := by
    rw [h0, zero_sub]
    have hc : (0 : ℤ) ≤ c := by positivity
    have hNonneg : (0 : ℤ) ≤ (k : ℤ) + 1 + 2 * m := by positivity
    have hArithInt : (c : ℤ) * (k + 1 + 2 * m) * k ≤ (((c + k + 2) ^ 4 : ℕ) : ℤ) := by
      exact_mod_cast hArith
    have hPowNonneg : (0 : ℤ) ≤ (p : ℤ) ^ m := by positivity
    calc (c : ℤ) * -Finsupp.weight (fun v : CoordIndex fun _ : σ ⊕ ν => m + 1 =>
          (p : ℤ) ^ v.1.2 * (-((k : ℤ) + 1) - 2 * v.1.2)) I'
        ≤ c * (((k : ℤ) + 1 + 2 * m) * (k * p ^ m)) :=
          mul_le_mul_of_nonneg_left (hN.trans (mul_le_mul_of_nonneg_left hW hNonneg)) hc
      _ = (c * (k + 1 + 2 * m) * k) * p ^ m := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hArithInt hPowNonneg
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  rw [div_le_iff₀ hp]
  have := (Int.cast_le (R := ℝ)).mpr hWeightEq
  push_cast at this ⊢
  linarith

end Frame

end ArithmeticCore.FixedDegree2.WittGroundRelation
