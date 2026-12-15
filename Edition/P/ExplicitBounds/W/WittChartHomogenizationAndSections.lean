/- Reading edition
Combines Witt coordinate evaluation, weight estimates, and polynomial homogenization to
construct bounded families of chart relations under a linear defining polynomial
hypothesis.
-/

import P.ExplicitBounds.W.WeightedWittRelationsAndProducts
import P.ExplicitBounds.W.WittConstantFrobeniusPower
import P.ExplicitBounds.S.SpecializationAndIntegralHeightBounds
import P.CoordinateModels.W.WeightSubmoduleMonotonicity
import P.ExplicitBounds.W.WittVectorAndLatticeBoundInputs
import P.ExplicitBounds.W.WittPolynomialWeightFiltration

noncomputable section

namespace ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open Construction6 (TruncWittPoly wittEval renameWittVariables denominatorPower vanishesOnGraph)

section PrimeDefects

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

private def zerothCoordIndex {ι : Type} (hn : 0 < n) (l : ι) : CoordIndex fun _ : ι => n := ⟨(l, 0), hn⟩

omit [Fact p.Prime] in
private theorem witt_variables_coeff_zero2 {ι : Type} (hn : 0 < n) (l : ι) :
    (wittVariables p (fun _ : ι => n) K l).coeff 0 = X (zerothCoordIndex hn l) := by
  simp [wittVariables, hn, zerothCoordIndex]

omit [Fact p.Prime] in
private theorem ev_wittVariables_coeff_zero {ι S : Type} [CommRing S] [Algebra K S] (hn : 0 < n)
    (x : CoordinateFamily p ι S) (l : ι) : ev K _ x ((wittVariables p (fun _ : ι => n) K l).coeff 0) = (x l).coeff 0 := by
  rw [witt_variables_coeff_zero2 hn]
  exact ev_X (K := K) x _

theorem ev_frobenius_coord {ι S : Type} [CommRing S] [Algebra K S] [CharP S p] (hn : 0 < n)
    (x : CoordinateFamily p ι S) (l : ι) : ev K _ x (frobeniusVariable p K n l) = frobeniusConstantCoeff3 p n S (x l) := by
  rw [frobeniusVariable, map_pow, ev_wittVariables_coeff_zero hn, frobenius_constant_coeff_apply2]

theorem frobenius_coord_mem_weightAtMost {ι : Type} (hn : 0 < n) (ω : ι → ℝ) (l : ι) :
    frobeniusVariable p K n l ∈ weightAtMost p (fun _ : ι => n) K ω (ω l) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [frobeniusVariable, witt_variables_coeff_zero2 hn, X_pow_eq_monomial]
  refine mem_weightAtMost_iff.2 fun a ha => le_of_eq ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), indexWeight, Finsupp.weight_apply,
    Finsupp.sum_single_index (by simp)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  simp only [coordWeight, zerothCoordIndex, nsmul_eq_mul, add_tsub_cancel_right, zero_add, pow_one]
  push_cast
  field_simp
  ring

theorem frobenius_coord_mem_unit_weight {ι : Type} (hn : 0 < n) (l : ι) :
    frobeniusVariable p K n l ∈ weightAtMost p (fun _ : ι => n) K 1 1 :=
  frobenius_coord_mem_weightAtMost hn 1 l

theorem weightAtMost_of_exactWeight_and_le {ι : Type} {ω : ι → ℝ} {A : TruncWittPoly K n ι} {c t₀ : ℝ}
    (hω : ∀ l, ω l ≤ t₀) (h : A ∈ exactWeight p _ K 1 c) : A ∈ weightAtMost p _ K ω (t₀ * c) := by
  refine WeightBounds.relax_weight_bound (ω' := fun _ => t₀) hω le_rfl
    (mem_weightAtMost_iff.2 fun a ha => le_of_eq ?_)
  rw [← mem_exactWeight_iff.1 h a ha]
  simp only [indexWeight, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul, Pi.one_apply]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem ev_witt_eval_coeff_zero {α ι S : Type} [CommRing S] [Algebra K S] (hn : 0 < n)
    (e : α → ι) (x : CoordinateFamily p ι S) (F : MvPolynomial α (WittVector p K)) :
    ev K _ x ((wittEval p K (fun a => wittVariables p (fun _ : ι => n) K (e a)) F).coeff 0) =
      (wittEval p K (x ∘ e) F).coeff 0 := by
  have h : ((ev K (fun _ : ι => n) x).toRingHom.comp WittVector.constantCoeff).comp
        (wittEval p K (fun a => wittVariables p (fun _ : ι => n) K (e a))) =
      WittVector.constantCoeff.comp (wittEval p K (x ∘ e)) := by
    refine ringHom_ext (fun c => ?_) fun a => ?_
    · simp [wittEval, WittVector.map_coeff]
    · simp [wittEval, ev_wittVariables_coeff_zero hn]
  exact DFunLike.congr_fun h F

theorem witt_eval_specialize {γ α S : Type} [CommRing S] [Algebra K S]
    (c : γ → WittVector p K) (x : α → WittVector p S) (F : MvPolynomial (γ ⊕ α) ℤ) :
    wittEval p K x (specialize c F) =
      evalParamsAndVars (fun g => WittVector.map (algebraMap K S) (c g)) x F := by
  have h : (wittEval p K x).comp (aeval (Sum.elim (fun g => C (c g)) X) :
        MvPolynomial (γ ⊕ α) ℤ →ₐ[ℤ] MvPolynomial α (WittVector p K)).toRingHom =
      evalParamsAndVars (fun g => WittVector.map (algebraMap K S) (c g)) x :=
    ringHom_ext (fun r => by simp) fun l => by cases l <;> simp [wittEval, evalParamsAndVars]
  exact DFunLike.congr_fun h F

theorem ev_frobenius_lift {ι S : Type} [CommRing S] [Algebra K S] [CharP S p] (hn : 0 < n)
    (x : CoordinateFamily p ι S) (h : MvPolynomial ι K) :
    ev K _ x (wittFrobeniusSubstitution p (fun _ : ι => n) K h) = aeval (fun l => frobeniusConstantCoeff3 p n S (x l)) h := by
  have : (ev K _ x).comp (wittFrobeniusSubstitution p (fun _ : ι => n) K) = aeval fun l => frobeniusConstantCoeff3 p n S (x l) := by
    refine algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, wittFrobeniusSubstitution, aeval_X, aeval_X]
    exact ev_frobenius_coord hn x l
  exact DFunLike.congr_fun this h

theorem frobenius_coeff_zero_weight_le_degree [CharP K p] {α : Type} (hn : 0 < n)
    (F : MvPolynomial α (WittVector p K)) :
    (wittEval p K (fun a => wittVariables p (fun _ : α => n) K a) F).coeff 0 ^ p ^ (n - 1) ∈
      weightAtMost p (fun _ : α => n) K 1 F.totalDegree := by
  have h : (wittEval p K (fun a => wittVariables p (fun _ : α => n) K a) F).coeff 0 ^ p ^ (n - 1) =
      eval₂ ((frobeniusConstantCoeff3 p n (TruncWittPoly K n α)).comp
          (WittVector.map (algebraMap K (TruncWittPoly K n α))))
        (fun a => frobeniusVariable p K n a) F := by
    rw [← frobenius_constant_coeff_apply2, wittEval, coe_eval₂Hom, eval₂_comp_left]
    rfl
  rw [h, eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hc : ((frobeniusConstantCoeff3 p n (TruncWittPoly K n α)).comp
      (WittVector.map (algebraMap K (TruncWittPoly K n α)))) (F.coeff a) =
        C ((F.coeff a).coeff 0 ^ p ^ (n - 1)) := by
    simp [frobenius_constant_coeff_apply2, WittVector.map_coeff]
  rw [hc, C_mul']
  refine Submodule.smul_mem _ _ (mem_weight_at_most_of_le
    (ArithBounds.WittPolynomials.prod_mem_weightAtMost _ _ (fun l => (a l : ℝ) * 1)
      fun l _ => pow_mem_weight_le (frobenius_coord_mem_unit_weight hn l) _) ?_)
  simp only [mul_one]
  exact_mod_cast le_totalDegree ha

end PrimeDefects

section Homogenize

variable {K : Type} [Field K] {σ : Type}

def homogenizeToDegree2 (e : ℕ) (h : MvPolynomial σ K) : MvPolynomial (Option σ) K :=
  ∑ a ∈ h.support, monomial (a.mapDomain some + Finsupp.single none (e - a.degree)) (h.coeff a)

private theorem support_degree_le_of_totalDegree_le {e : ℕ} {h : MvPolynomial σ K} (he : h.totalDegree ≤ e)
    {a : σ →₀ ℕ} (ha : a ∈ h.support) : a.degree ≤ e := by
  rw [Finsupp.degree_apply]
  exact (le_totalDegree ha).trans he

theorem is_homogeneous_homogenize_to_degree {e : ℕ} {h : MvPolynomial σ K}
    (he : h.totalDegree ≤ e) : (homogenizeToDegree2 e h).IsHomogeneous e :=
  IsHomogeneous.sum _ _ _ fun a ha => isHomogeneous_monomial _ (by
    have := support_degree_le_of_totalDegree_le he ha
    rw [map_add, Finsupp.degree_mapDomain, Finsupp.degree_single]
    omega)

theorem aeval_homogenize_to_degree {S : Type} [CommRing S] [Algebra K S] {e : ℕ}
    {h : MvPolynomial σ K} (he : h.totalDegree ≤ e) (x : Option σ → S) (t : σ → S)
    (hx : ∀ l, x (some l) = x none * t l) : aeval x (homogenizeToDegree2 e h) = x none ^ e * aeval t h := by
  conv_rhs => rw [h.as_sum]
  rw [homogenizeToDegree2, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hd := support_degree_le_of_totalDegree_le he ha
  rw [aeval_monomial, aeval_monomial,
    Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_mapDomain_index_inj (Option.some_injective σ),
    Finsupp.prod_single_index (h := fun i k => x i ^ k) (pow_zero _)]
  simp only [hx, mul_pow]
  rw [Finsupp.prod_mul]
  have hp : (a.prod fun _ k => x none ^ k) = x none ^ a.degree := by
    rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
  rw [hp]
  calc _ = x none ^ (a.degree + (e - a.degree)) *
        ((algebraMap K S) (h.coeff a) * a.prod fun l k => t l ^ k) := by ring
    _ = _ := by rw [Nat.add_sub_cancel' hd]

theorem homogenizeWith_ne_zero {e : ℕ} {h : MvPolynomial σ K} (he : h.totalDegree ≤ e)
    (h0 : h ≠ 0) : homogenizeToDegree2 e h ≠ 0 := by
  intro H
  have := aeval_homogenize_to_degree (S := MvPolynomial σ K) he (fun o => Option.elim o 1 X) X
    (fun l => by simp)
  simp only [H, map_zero, Option.elim_none, one_pow, one_mul, aeval_X_left_apply] at this
  exact h0 this.symm

end Homogenize

section System

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

theorem chart_vanishing_of_algClosed {α β : Type} {den : MvPolynomial α (WittVector p K)}
    {num : β → MvPolynomial α (WittVector p K)} {A : TruncWittPoly K n (α ⊕ β)}
    (h : ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra K S] (x : CoordinateFamily p (α ⊕ β) S),
      (wittEval p K (x ∘ Sum.inl) den).coeff 0 ≠ 0 →
      (∀ l, wittEval p K (x ∘ Sum.inl) den * x (.inr l) =
        wittEval p K (x ∘ Sum.inl) (num l)) →
      ev K _ x A = 0) :
    vanishesOnGraph p K n den num A := by
  intro S _ _ x h0 hrel
  let j : S →ₐ[K] AlgebraicClosure S := IsScalarTower.toAlgHom K S (AlgebraicClosure S)
  have hj : Function.Injective j := j.toRingHom.injective
  have hEvalMapInl : ∀ F, wittEval p K (CoordinateFamily.map (j : S →+* AlgebraicClosure S) x ∘ Sum.inl) F =
      WittVector.map (j : S →+* AlgebraicClosure S) (wittEval p K (x ∘ Sum.inl) F) := by
    intro F
    have : wittEval p K (CoordinateFamily.map (j : S →+* AlgebraicClosure S) x ∘ Sum.inl) =
        (WittVector.map (j : S →+* AlgebraicClosure S)).comp (wittEval p K (x ∘ Sum.inl)) := by
      refine ringHom_ext (fun c => ?_) fun a => ?_
      · ext i
        simp [wittEval, WittVector.map_coeff]
      · simp [wittEval, CoordinateFamily.map]
    rw [this]
    rfl
  have key := h (AlgebraicClosure S) (CoordinateFamily.map (j : S →+* AlgebraicClosure S) x)
    (by rw [hEvalMapInl, WittVector.map_coeff]; exact (map_ne_zero_iff _ hj).2 h0)
    (fun l => by rw [hEvalMapInl, hEvalMapInl, ← hrel l, map_mul]; rfl)
  rw [← ev_map_eq] at key
  exact hj (by rw [key, map_zero])

theorem mul_inv_mul_cancel_of_eq_one {R : Type} [CommRing R] {u v : R} (h : v * u = 1) (y : R) :
    u * (v * y) = y := by
  rw [← mul_assoc, mul_comm u v, h, one_mul]

theorem coeff_zero_ne_zero_of_isUnit2 {S : Type} [Field S] {y : WittVector p S} (hy : IsUnit y) :
    y.coeff 0 ≠ 0 :=
  (hy.map (WittVector.constantCoeff (p := p) (R := S))).ne_zero

theorem chart_coord_injective {σ ν φ : Type} :
    Function.Injective (AuxiliaryVariable.baseVariable2 (σ := σ) (ν := ν) (φ := φ)) := by
  rintro (_ | a) (_ | b) h <;> simp_all [AuxiliaryVariable.baseVariable2]

def sectionCoord {ι ζ φ : Type} (s : Bool) (f : φ) :
    Option ζ → AuxiliaryVariable ι φ ⊕ ChartOutputIndex ζ φ
  | none => .inl (AuxiliaryVariable.sideVariable f s)
  | some i => .inr (some (f, s, i))

theorem sectionCoord_injective {ι ζ φ : Type} (s : Bool) (f : φ) :
    Function.Injective (sectionCoord (ι := ι) (ζ := ζ) s f) := by
  rintro (_ | a) (_ | b) h <;> simp_all [sectionCoord]

variable (p K n) {ι ζ φ : Type} [Fintype φ]

def weightedSectionSum (j : Fin 4) (s : Bool) (R' : φ → TruncWittPoly K n (Option ζ)) :
    TruncWittPoly K n (AuxiliaryVariable ι φ ⊕ ChartOutputIndex ζ φ) :=
  ∑ f, frobeniusVariable p K n (.inl (.inr (.inl (f, j)))) * renameWittVariables p K n (sectionCoord s f) (R' f)

def scaledTrueSectionSum (R' : φ → TruncWittPoly K n (Option ζ)) :
    TruncWittPoly K n (AuxiliaryVariable ι φ ⊕ ChartOutputIndex ζ φ) :=
  frobeniusVariable p K n (.inl (.inr (.inr 1))) * weightedSectionSum p K n 2 true R'

def combinedSectionSum (R' : φ → TruncWittPoly K n (Option ζ)) :
    TruncWittPoly K n (AuxiliaryVariable ι φ ⊕ ChartOutputIndex ζ φ) :=
  weightedSectionSum p K n 3 false R' + frobeniusVariable p K n (.inr none) * weightedSectionSum p K n 2 true R'

def cofactorSection {γ σ ν : Type} (c' : Option γ → WittVector p K)
    (cof : MvPolynomial (Option γ ⊕ AuxiliaryVariable (σ ⊕ ν) φ) ℤ) (A' : TruncWittPoly K n (Option σ)) :
    TruncWittPoly K n (AuxiliaryVariable (σ ⊕ ν) φ) :=
  (wittEval p K (fun a => wittVariables p _ K a) (specialize c' cof)).coeff 0 ^ p ^ (n - 1) *
    renameWittVariables p K n AuxiliaryVariable.baseVariable2 A'

end System

theorem bounded_family_of_linear_chart {γ σ ν ζ φ : Type} [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
    (𝒜 : MonicEquationData γ (σ ⊕ ν) ζ φ) (n k e : ℕ)
    (den cof : MvPolynomial (Option γ ⊕ AuxiliaryVariable (σ ⊕ ν) φ) ℤ)
    (num : ChartOutputIndex ζ φ → MvPolynomial (Option γ ⊕ AuxiliaryVariable (σ ⊕ ν) φ) ℤ) (hn : 0 < n)
    (hW : 𝒜.W.natDegree = 1) (hP : AuxiliaryPresentationCondition 𝒜 (n * k) e den cof num) :
    ∃ k' : ℕ, ∀ (p : ℕ) [Fact p.Prime] (c' : Option γ → WittVector p (PrimeCoordinates.PrimeFieldClosure p))
      (c : γ → WittVector p (PrimeCoordinates.PrimeFieldClosure p)), (∀ g, c' (some g) = c' none * c g) →
      ∀ (m : ℕ) (Q A : Fin m → TruncWittPoly (PrimeCoordinates.PrimeFieldClosure p) n σ)
        (R : Fin m → φ → TruncWittPoly (PrimeCoordinates.PrimeFieldClosure p) n ζ) (h : MvPolynomial σ
            (PrimeCoordinates.PrimeFieldClosure p)),
        h ≠ 0 → h.totalDegree ≤ e → wittFrobeniusSubstitution p _ _ h = ∑ i, A i * Q i →
      (∀ i, A i ∈ weightAtMost p _ _ 1 k ∧
        ∀ f, R i f ∈ weightAtMost p _ _ 1 k ∧ 𝒜.wittEvaluationIdentity p n c f (Q i) (R i f)) →
      ∀ (τ : AuxiliaryVariable (σ ⊕ ν) φ ⊕ ChartOutputIndex ζ φ → ℝ) (s s' : ℝ), 0 ≤ s →
        (∀ f, τ (.inl (AuxiliaryVariable.sideVariable f true)) ≤ s ∧ τ (.inl (.inr (.inl (f, 2)))) ≤ s' ∧
          ∀ i, τ (.inr (some (f, true, i))) ≤ s) →
      ∀ k'' ≥ k', CoordinateDualityTransfer p _ n (specialize c' den) (fun l => specialize c' (num l))
        AuxiliaryVariable.baseVariable2 (.inr (.inr 0)) τ (τ (.inl (.inr (.inr 1))) + s' + (n * k : ℕ) * s) e
        k'' := by
  classical
  obtain ⟨degBound, hDegBound, -⟩ := specialize_degree_and_logHouse_bounds (Option γ) (AuxiliaryVariable (σ ⊕ ν) φ) cof
  refine ⟨n * k + 2 + degBound, fun p _ c' c hc m Q A R h h0 he hInputAux hInputBound τ s s' hs hτ k'' hk'' => ?_⟩
  obtain ⟨-, -, -, hCoordAux, hCoordSpec⟩ := witt_coordinate_results p (PrimeCoordinates.PrimeFieldClosure p) n
  choose R' hR' using fun i f => hCoordSpec k (R i f) hn ((hInputBound i).2 f).1
  choose A' hA' using fun i => hCoordSpec k (A i) hn (hInputBound i).1
  have hk : ((n * k + 2 + degBound : ℕ) : ℝ) ≤ k'' := by exact_mod_cast hk''
  simp only [Nat.cast_add, Nat.cast_ofNat] at hk
  have hDegBoundNonneg : (0 : ℝ) ≤ degBound := Nat.cast_nonneg _
  have hnk : (0 : ℝ) ≤ ((n * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have hBlockMem : ∀ i f b, renameWittVariables p _ n (sectionCoord (ι := σ ⊕ ν) b f) (R' i f) ∈
      weightAtMost p (fun _ => n) (PrimeCoordinates.PrimeFieldClosure p) 1 ((n * k : ℕ) : ℝ) := fun i f b =>
    (hCoordAux _ (sectionCoord_injective b f)).1 1 _ _ (by
      rw [Pi.one_comp]; exact WeightBounds.exactWeight_implies_upper_bound (hR' i f).1)
  have hComponentMem : ∀ i j b, weightedSectionSum p (PrimeCoordinates.PrimeFieldClosure p) n (ι := σ ⊕ ν) j b (R' i) ∈
      weightAtMost p (fun _ => n) (PrimeCoordinates.PrimeFieldClosure p) 1 (1 + ((n * k : ℕ) : ℝ)) := fun i j b =>
    Submodule.sum_mem _ fun f _ => mul_mem_weightAtMost (frobenius_coord_mem_unit_weight hn _) (hBlockMem i f b)
  have hTrueBlockMem : ∀ i f, renameWittVariables p _ n (sectionCoord (ι := σ ⊕ ν) true f) (R' i f) ∈
      weightAtMost p (fun _ => n) (PrimeCoordinates.PrimeFieldClosure p) τ (s * ((n * k : ℕ) : ℝ)) := fun i f =>
    (hCoordAux _ (sectionCoord_injective true f)).1 τ _ _ (weightAtMost_of_exactWeight_and_le (fun o => by
      cases o with
      | none => exact (hτ f).1
      | some j => exact (hτ f).2.2 j) (hR' i f).1)
  have key : ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (PrimeCoordinates.PrimeFieldClosure p) S]
      (x : CoordinateFamily p (AuxiliaryVariable (σ ⊕ ν) φ ⊕ ChartOutputIndex ζ φ) S),
      (wittEval p _ (x ∘ Sum.inl) (specialize c' den)).coeff 0 ≠ 0 →
      (∀ l, wittEval p _ (x ∘ Sum.inl) (specialize c' den) * x (.inr l) =
        wittEval p _ (x ∘ Sum.inl) (specialize c' (num l))) →
      (∀ i, ev (PrimeCoordinates.PrimeFieldClosure p) _ x (scaledTrueSectionSum p _ n (R' i) -
        frobeniusVariable p _ n (.inl (.inr (.inr 0))) * combinedSectionSum p _ n (R' i)) = 0) ∧
      ev (PrimeCoordinates.PrimeFieldClosure p) _ x (denominatorPower p _ n (β := ChartOutputIndex ζ φ) (specialize c' den) *
          wittFrobeniusSubstitution p _ _ (rename (fun s => Sum.inl (AuxiliaryVariable.baseVariable2 s)) (homogenizeToDegree2 e h)) -
        ∑ i, renameWittVariables p _ n Sum.inl (cofactorSection p _ n c' cof (A' i)) * scaledTrueSectionSum p _ n (R' i)) =
        0 := by
    intro S _ _ _ x h0 hrel
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (PrimeCoordinates.PrimeFieldClosure p) S).injective p
    simp only [witt_eval_specialize] at h0 hrel
    set cS : Option γ → WittVector p S :=
      fun g => WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) S) (c' g)
    set cc : γ → WittVector p S :=
      fun g => WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) S) (c g)
    have hden : IsUnit (evalParamsAndVars cS (x ∘ Sum.inl) den) :=
      WittVector.isUnit_of_coeff_zero_ne_zero _ h0
    obtain ⟨-, hN⟩ := (hP (WittVector p S) cS (x ∘ Sum.inl)).1 hden
    obtain ⟨targetValue, hInverse⟩ := hN.exists_left_inv
    have hTargetMulEqOne : targetValue * x (.inl (.inl none)) = 1 := hInverse
    set t : σ ⊕ ν → WittVector p S := fun l => targetValue * x (.inl (.inl (some l)))
    have hCoeffFactor : ∀ g, cS (some g) = cS none * cc g := fun g => by
      simp only [cS, cc, hc g, map_mul]
    have ht' : ∀ l, x (.inl (.inl (some l))) = x (.inl (.inl none)) * t l := fun l => by
      simp only [t]; linear_combination -(x (.inl (.inl (some l)))) * hTargetMulEqOne
    have ht : ∀ l, (x ∘ Sum.inl) (.inl (some l)) = (x ∘ Sum.inl) (.inl none) * t l := ht'
    set Θ : WittVector p S := -evalParamsAndVars cc t (𝒜.W.coeff 0) with hThetaDef2
    have hΘ : evalAtRoot cc t Θ 𝒜.W = 0 := by
      rw [evalAtRoot, 𝒜.monic.eq_X_add_C hW]
      simp [hThetaDef2]
    obtain ⟨hunit, hAuxBlockCompatibility, hComponents⟩ := (hP (WittVector p S) cS (x ∘ Sum.inl)).2 cc t Θ hCoeffFactor ht hΘ
    obtain ⟨-, -, hD, hB, hUnitAux, -, -⟩ := hunit.1 hden
    obtain ⟨hz, hComponentEq⟩ := (hComponents hden (x ∘ Sum.inr)).1 hrel
    simp only [Function.comp_apply] at hz hComponentEq hAuxBlockCompatibility hUnitAux
    obtain ⟨denInv, hDenInv⟩ := hD.exists_left_inv
    have hQ : ∀ i f, ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => t (.inl l)) (Q i) =
        frobeniusConstantCoeff3 p n S (denInv * evalAtRoot cc t Θ (𝒜.β f)) *
          ev (PrimeCoordinates.PrimeFieldClosure p) _
              (fun j => denInv * evalAtRoot cc t Θ (𝒜.z f j)) (R i f) := fun i f =>
      ((hInputBound i).2 f).2 S t Θ _ _ (coeff_zero_ne_zero_of_isUnit2 hD) hΘ
        (fun j => mul_inv_mul_cancel_of_eq_one hDenInv _) (mul_inv_mul_cancel_of_eq_one hDenInv _)
    have hAuxCoordEq : ∀ f b j, x (.inr (some (f, b, j))) =
        x (.inl (AuxiliaryVariable.sideVariable f b)) * (denInv * evalAtRoot cc t Θ (𝒜.z f j)) :=
            fun f b j => by
      linear_combination denInv * hz f b j - x (.inr (some (f, b, j))) * hDenInv
    have hBlockEval : ∀ i f b, ev (PrimeCoordinates.PrimeFieldClosure p) _ x (renameWittVariables p _ n (sectionCoord b f) (R' i f)) =
        frobeniusConstantCoeff3 p n S (x (.inl (AuxiliaryVariable.sideVariable f b))) ^ (n * k) *
          ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun j => denInv * evalAtRoot cc t Θ (𝒜.z f j)) (R i f) :=
      fun i f b => by
      rw [(hCoordAux _ (sectionCoord_injective b f)).2.2.1 S x]
      exact (hR' i f).2.2 S (x ∘ sectionCoord b f) _ (coeff_zero_ne_zero_of_isUnit2 (hUnitAux f b))
        (fun j => hAuxCoordEq f b j)
    have hd : frobeniusConstantCoeff3 p n S denInv * frobeniusConstantCoeff3 p n S (evalParamsAndVars cc t 𝒜.D) = 1 := by
      rw [← map_mul, hDenInv, map_one]
    have hBlockEvalMul : ∀ i f b, ev (PrimeCoordinates.PrimeFieldClosure p) _ x (renameWittVariables p _ n (sectionCoord b f) (R' i f)) *
        frobeniusConstantCoeff3 p n S (evalAtRoot cc t Θ (𝒜.β f)) =
          frobeniusConstantCoeff3 p n S (x (.inl (AuxiliaryVariable.sideVariable f b))) ^ (n * k) *
          frobeniusConstantCoeff3 p n S (evalParamsAndVars cc t 𝒜.D) * ev (PrimeCoordinates.PrimeFieldClosure p) _
              (fun l => t (.inl l)) (Q i) :=
      fun i f b => by
      rw [hBlockEval, hQ i f, map_mul]
      linear_combination -(frobeniusConstantCoeff3 p n S (x (.inl (AuxiliaryVariable.sideVariable f b))) ^ (n * k) *
        frobeniusConstantCoeff3 p n S (evalAtRoot cc t Θ (𝒜.β f)) *
        ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun j => denInv * evalAtRoot cc t Θ (𝒜.z f j)) (R i f)) * hd
    have hL : ∀ i (j : Fin 4) b, (∑ f, frobeniusConstantCoeff3 p n S (x (.inl (.inr (.inl (f, j))))) *
        ev (PrimeCoordinates.PrimeFieldClosure p) _ x (renameWittVariables p _ n (sectionCoord b f) (R' i f))) *
          ∏ f, frobeniusConstantCoeff3 p n S (evalAtRoot cc t Θ (𝒜.β f)) =
        frobeniusConstantCoeff3 p n S (clearedWeightedSum (n * k) (x ∘ Sum.inl) (evalParamsAndVars cc t 𝒜.D)
          (fun f => evalAtRoot cc t Θ (𝒜.β f)) j b) *
          ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => t (.inl l)) (Q i) := fun i j b => by
      simp only [clearedWeightedSum, map_sum, map_mul, map_pow, map_prod, Finset.sum_mul,
        Function.comp_apply]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ f)]
      linear_combination (frobeniusConstantCoeff3 p n S (x (.inl (.inr (.inl (f, j))))) *
        ∏ f' ∈ Finset.univ.erase f, frobeniusConstantCoeff3 p n S (evalAtRoot cc t Θ (𝒜.β f'))) * hBlockEvalMul i f b
    have hBetaProdNeZero : ∏ f, frobeniusConstantCoeff3 p n S (evalAtRoot cc t Θ (𝒜.β f)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun f _ => ((hB f).map (frobeniusConstantCoeff3 p n S)).ne_zero
    have hMappedComponentEq := congrArg (frobeniusConstantCoeff3 p n S) hComponentEq
    have hMappedBlockEq := congrArg (frobeniusConstantCoeff3 p n S) hAuxBlockCompatibility
    simp only [map_mul, map_add, map_pow, map_prod] at hMappedComponentEq hMappedBlockEq
    have hComponentEval : ∀ i (j : Fin 4) b,
        ev (PrimeCoordinates.PrimeFieldClosure p) _ x (weightedSectionSum p _ n (ι := σ ⊕ ν) j b (R' i)) =
        ∑ f, frobeniusConstantCoeff3 p n S (x (.inl (.inr (.inl (f, j))))) *
          ev (PrimeCoordinates.PrimeFieldClosure p) _ x (renameWittVariables p _ n (sectionCoord b f) (R' i f)) :=
              fun i j b => by
      simp only [weightedSectionSum, map_sum, map_mul, ev_frobenius_coord hn]
    refine ⟨fun i => ?_, ?_⟩
    · rw [map_sub, map_mul, scaledTrueSectionSum, combinedSectionSum, map_mul, map_add, map_mul, hComponentEval, hComponentEval,
        ev_frobenius_coord hn, ev_frobenius_coord hn, ev_frobenius_coord hn]
      refine (mul_left_inj' hBetaProdNeZero).1 ?_
      rw [zero_mul]
      linear_combination frobeniusConstantCoeff3 p n S (x (.inl (.inr (.inr 1)))) * hL i 2 true -
        frobeniusConstantCoeff3 p n S (x (.inl (.inr (.inr 0)))) * hL i 3 false -
        frobeniusConstantCoeff3 p n S (x (.inl (.inr (.inr 0)))) * frobeniusConstantCoeff3 p n S (x (.inr none)) * hL i 2 true +
        ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => t (.inl l)) (Q i) * hMappedComponentEq
    ·
      have hDenEval : ev (PrimeCoordinates.PrimeFieldClosure p) _ x
          (denominatorPower p _ n (β := ChartOutputIndex ζ φ) (specialize c' den)) =
          frobeniusConstantCoeff3 p n S (evalParamsAndVars cS (x ∘ Sum.inl) den) := by
        rw [denominatorPower, map_pow, ev_witt_eval_coeff_zero hn Sum.inl,
            witt_eval_specialize]
        rfl
      have hEvalAtT := ev_frobenius_lift (K := PrimeCoordinates.PrimeFieldClosure p) hn (fun l => t (.inl l)) h
      have hFullEval : ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : AuxiliaryVariable (σ ⊕ ν) φ ⊕ ChartOutputIndex ζ φ => n) x
          (wittFrobeniusSubstitution p _ _ (rename (fun s => Sum.inl (AuxiliaryVariable.baseVariable2 s)) (homogenizeToDegree2 e h))) =
          frobeniusConstantCoeff3 p n S (x (.inl (.inl none))) ^ e *
            ∑ i, ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => t (.inl l)) (A i) *
              ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => t (.inl l)) (Q i) := by
        rw [ev_frobenius_lift hn, aeval_rename, aeval_homogenize_to_degree he _ (fun l => frobeniusConstantCoeff3 p n S (t (.inl l)))
          (fun l => by
            change frobeniusConstantCoeff3 p n S (x (.inl (.inl (some (.inl l))))) =
              frobeniusConstantCoeff3 p n S (x (.inl (.inl none))) * frobeniusConstantCoeff3 p n S (t (.inl l))
            rw [ht', map_mul])]
        rw [← hEvalAtT, hInputAux, map_sum]
        simp only [map_mul]
        rfl
      have hAv : ∀ i, ev (PrimeCoordinates.PrimeFieldClosure p) _ x
          (renameWittVariables p _ n Sum.inl (cofactorSection p _ n c' cof (A' i))) =
          frobeniusConstantCoeff3 p n S (evalParamsAndVars cS (x ∘ Sum.inl) cof) *
            (frobeniusConstantCoeff3 p n S (x (.inl (.inl none))) ^ (n * k) *
              ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => t (.inl l)) (A i)) := fun i => by
        rw [(hCoordAux _ Sum.inl_injective).2.2.1, cofactorSection, map_mul, map_pow,
          ev_witt_eval_coeff_zero hn (fun a => a), (hCoordAux _ chart_coord_injective).2.2.1,
          witt_eval_specialize, (hA' i).2.2 S ((x ∘ Sum.inl) ∘ AuxiliaryVariable.baseVariable2)
            (fun l => t (.inl l)) (coeff_zero_ne_zero_of_isUnit2 hN) (fun l => ht' (.inl l))]
        rfl
      rw [map_sub, map_mul, hDenEval, hFullEval, map_sum]
      simp only [map_mul, hAv, scaledTrueSectionSum, ev_frobenius_coord hn, hComponentEval]
      refine (mul_left_inj' hBetaProdNeZero).1 ?_
      rw [zero_mul]
      have hs : (∑ i, frobeniusConstantCoeff3 p n S (evalParamsAndVars cS (x ∘ Sum.inl) cof) *
            (frobeniusConstantCoeff3 p n S (x (.inl (.inl none))) ^ (n * k) *
              ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => t (.inl l)) (A i)) *
            (frobeniusConstantCoeff3 p n S (x (.inl (.inr (.inr 1)))) *
            ∑ f, frobeniusConstantCoeff3 p n S (x (.inl (.inr (.inl (f, 2))))) *
              ev (PrimeCoordinates.PrimeFieldClosure p) _ x (renameWittVariables p _ n (sectionCoord true f) (R' i f)))) *
            ∏ f, frobeniusConstantCoeff3 p n S (evalAtRoot cc t Θ (𝒜.β f)) =
          frobeniusConstantCoeff3 p n S (evalParamsAndVars cS (x ∘ Sum.inl) cof) * frobeniusConstantCoeff3 p n S (x (.inl (.inl none))) ^
            (n * k) * frobeniusConstantCoeff3 p n S (x (.inl (.inr (.inr 1)))) *
            frobeniusConstantCoeff3 p n S (clearedWeightedSum (n * k) (x ∘ Sum.inl) (evalParamsAndVars cc t 𝒜.D)
              (fun f => evalAtRoot cc t Θ (𝒜.β f)) 2 true) *
            ∑ i, ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => t (.inl l)) (A i) *
              ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => t (.inl l)) (Q i) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        linear_combination (frobeniusConstantCoeff3 p n S (evalParamsAndVars cS (x ∘ Sum.inl) cof) *
          frobeniusConstantCoeff3 p n S (x (.inl (.inl none))) ^ (n * k) *
          ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => t (.inl l)) (A i) *
          frobeniusConstantCoeff3 p n S (x (.inl (.inr (.inr 1))))) * hL i 2 true
      linear_combination (∑ i, ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => t (.inl l)) (A i) *
        ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => t (.inl l)) (Q i)) * hMappedBlockEq - hs
  refine ⟨m, fun i => scaledTrueSectionSum p _ n (R' i), fun i => combinedSectionSum p _ n (R' i),
    fun i => cofactorSection p _ n c' cof (A' i), homogenizeToDegree2 e h, fun i => ⟨?_, ?_, ?_, ?_, ?_⟩,
    homogenizeWith_ne_zero he h0, is_homogeneous_homogenize_to_degree he,
    chart_vanishing_of_algClosed fun S _ _ _ x h0 hrel => (key S x h0 hrel).2⟩
  ·
    refine mem_weight_at_most_of_le (mul_mem_weightAtMost (frobenius_coord_mem_weightAtMost hn τ _) (Submodule.sum_mem _ fun f _ =>
      mul_mem_weightAtMost (mem_weight_at_most_of_le (frobenius_coord_mem_weightAtMost hn τ _) (hτ f).2.1)
          (hTrueBlockMem i f))) (le_of_eq ?_)
    ring
  · exact mem_weight_at_most_of_le (mul_mem_weightAtMost (frobenius_coord_mem_unit_weight hn _) (hComponentMem i 2 true)) (by linarith)
  · exact add_mem (mem_weight_at_most_of_le (hComponentMem i 3 false) (by linarith))
      (mem_weight_at_most_of_le (mul_mem_weightAtMost (frobenius_coord_mem_unit_weight hn _) (hComponentMem i 2 true)) (by linarith))
  · refine mem_weight_at_most_of_le (mul_mem_weightAtMost (frobenius_coeff_zero_weight_le_degree hn _)
      ((hCoordAux _ chart_coord_injective).1 1 _ _ (by
        rw [Pi.one_comp]; exact WeightBounds.exactWeight_implies_upper_bound (hA' i).1))) ?_
    have := hDegBound (WittVector p (PrimeCoordinates.PrimeFieldClosure p)) c'
    have : ((specialize c' cof).totalDegree : ℝ) ≤ degBound := by exact_mod_cast this
    linarith
  · exact chart_vanishing_of_algClosed fun S _ _ _ x h0 hrel => (key S x h0 hrel).1 i

end ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds
