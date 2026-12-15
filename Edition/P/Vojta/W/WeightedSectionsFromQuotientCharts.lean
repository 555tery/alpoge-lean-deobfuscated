/- Reading edition
Combines Frobenius weight estimates, homogenization and chart vanishing with
specialization bounds to derive a conditional result on weighted sections for quotient
representations.
-/

module
public import P.Vojta.I.IndependentSectionsFromPeriodBounds
public import P.CoordinateModels.W.WeightSubmoduleMonotonicity

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.QuotientClosure.periodWeightedCopyConstruction
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.SplitGadget ArithmeticCore.V

variable {p : ℕ} [Fact p.Prime]

def frobeniusMap (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Type) [CommRing S] [CharP S p] : WittVector p S →+* S :=
  (iterateFrobenius S p (n - 1)).comp WittVector.constantCoeff

theorem coeff_map_frobenius {n : ℕ} {S : Type} [CommRing S] [CharP S p] (y : WittVector p S) :
    frobeniusMap p n S y = y.coeff 0 ^ p ^ (n - 1) := rfl

def coordVar (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {ι : Type} (l : ι) : JetCoeffIndex K n ι :=
  (wittVariables p (fun _ : ι => n) K l).coeff 0 ^ p ^ (n - 1)

variable {K : Type} [Field K] {n : ℕ}

def zeroCoordIndex5 {ι : Type} (hn : 0 < n) (l : ι) : CoordIndex fun _ : ι => n := ⟨(l, 0), hn⟩

omit [Fact p.Prime] in
theorem witt_variables_coeff_zero_eq_variable {ι : Type} (hn : 0 < n) (l : ι) :
    (wittVariables p (fun _ : ι => n) K l).coeff 0 = X (zeroCoordIndex5 hn l) := by
  simp [wittVariables, hn, zeroCoordIndex5]

omit [Fact p.Prime] in
theorem ev_witt_variables_coeff_zero {ι S : Type} [CommRing S] [Algebra K S] (hn : 0 < n) (x : CoordinateFamily p ι S) (l : ι) :
    ev K _ x ((wittVariables p (fun _ : ι => n) K l).coeff 0) = (x l).coeff 0 := by
  rw [witt_variables_coeff_zero_eq_variable hn]
  exact ev_X (K := K) x _

theorem ev_coord_var_eq_frobenius_map {ι S : Type} [CommRing S] [Algebra K S] [CharP S p] (hn : 0 < n) (x : CoordinateFamily p ι S) (l : ι) :
    ev K _ x (coordVar p K n l) = frobeniusMap p n S (x l) := by
  rw [coordVar, map_pow, ev_witt_variables_coeff_zero hn, coeff_map_frobenius]

theorem coord_var_mem_weight_at_most {ι : Type} (hn : 0 < n) (ω : ι → ℝ) (l : ι) :
    coordVar p K n l ∈ weightAtMost p (fun _ : ι => n) K ω (ω l) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [coordVar, witt_variables_coeff_zero_eq_variable hn, X_pow_eq_monomial]
  refine mem_weightAtMost_iff.2 fun a ha => le_of_eq ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), indexWeight, Finsupp.weight_apply,
    Finsupp.sum_single_index (by simp)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  simp only [coordWeight, zeroCoordIndex5, nsmul_eq_mul, add_tsub_cancel_right, zero_add, pow_one]
  push_cast
  field_simp
  ring

theorem coord_var_mem_weight_at_most_one2 {ι : Type} (hn : 0 < n) (l : ι) : coordVar p K n l ∈ weightAtMost p (fun _ : ι => n) K 1 1 :=
  coord_var_mem_weight_at_most hn 1 l

theorem mem_weight_at_most_of_le15 {ι : Type} {ω : ι → ℝ} {a b : ℝ} {A : JetCoeffIndex K n ι} (h : A ∈ weightAtMost p _ K ω a) (hab : a ≤ b) :
    A ∈ weightAtMost p _ K ω b :=
  mem_weightAtMost_iff.2 fun c hc => (mem_weightAtMost_iff.1 h c hc).trans hab

theorem mem_weight_at_most_of_exact_weight3 {ι : Type} {ω : ι → ℝ} {A : JetCoeffIndex K n ι} {c t₀ : ℝ} (hω : ∀ l, ω l ≤ t₀)
    (h : A ∈ exactWeight p _ K 1 c) : A ∈ weightAtMost p _ K ω (t₀ * c) := by
  refine WeightBounds.relax_weight_bound (ω' := fun _ => t₀) hω le_rfl (mem_weightAtMost_iff.2 fun a ha => le_of_eq ?_)
  rw [← mem_exactWeight_iff.1 h a ha]
  simp only [indexWeight, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul, Pi.one_apply]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem prod_mem_weight_at_most_sum10 {ι α : Type} (s : Finset α) (A : α → JetCoeffIndex K n ι) (d : α → ℝ)
    (h : ∀ a ∈ s, A a ∈ weightAtMost p _ K 1 (d a)) : ∏ a ∈ s, A a ∈ weightAtMost p _ K 1 (∑ a ∈ s, d a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pow_mem_weight_le (Submodule.zero_mem (weightAtMost p (fun _ : ι => n) K 1 0)) 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mul_mem_weightAtMost (h a (Finset.mem_insert_self _ _)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem ev_eval_witt_polynomial_coeff_zero {α ι S : Type} [CommRing S] [Algebra K S] (hn : 0 < n) (e : α → ι) (x : CoordinateFamily p ι S)
    (F : MvPolynomial α (WittVector p K)) :
    ev K _ x ((evalWittPolynomial p K (fun a => wittVariables p (fun _ : ι => n) K (e a)) F).coeff 0) =
      (evalWittPolynomial p K (x ∘ e) F).coeff 0 := by
  have h : ((ev K (fun _ : ι => n) x).toRingHom.comp WittVector.constantCoeff).comp
        (evalWittPolynomial p K (fun a => wittVariables p (fun _ : ι => n) K (e a))) =
      WittVector.constantCoeff.comp (evalWittPolynomial p K (x ∘ e)) := by
    refine ringHom_ext (fun c => ?_) fun a => ?_
    · simp [evalWittPolynomial, WittVector.map_coeff]
    · simp [evalWittPolynomial, ev_witt_variables_coeff_zero hn]
  exact DFunLike.congr_fun h F

theorem eval_witt_polynomial_specialize {γ α S : Type} [CommRing S] [Algebra K S] (c : γ → WittVector p K)
    (x : α → WittVector p S) (F : MvPolynomial (γ ⊕ α) ℤ) :
    evalWittPolynomial p K x (specialize c F) = evaluationHom2 (fun g => WittVector.map (algebraMap K S) (c g)) x F := by
  have h : (evalWittPolynomial p K x).comp (aeval (Sum.elim (fun g => C (c g)) X) :
        MvPolynomial (γ ⊕ α) ℤ →ₐ[ℤ] MvPolynomial α (WittVector p K)).toRingHom =
      evaluationHom2 (fun g => WittVector.map (algebraMap K S) (c g)) x :=
    ringHom_ext (fun r => by simp) fun l => by cases l <;> simp [evalWittPolynomial, evaluationHom2]
  exact DFunLike.congr_fun h F

theorem ev_frobenius_lift2 {ι S : Type} [CommRing S] [Algebra K S] [CharP S p] (hn : 0 < n) (x : CoordinateFamily p ι S)
    (h : MvPolynomial ι K) : ev K _ x (wittFrobeniusSubstitution p (fun _ : ι => n) K h) = aeval (fun l => frobeniusMap p n S (x l)) h := by
  have : (ev K _ x).comp (wittFrobeniusSubstitution p (fun _ : ι => n) K) = aeval fun l => frobeniusMap p n S (x l) := by
    refine algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, wittFrobeniusSubstitution, aeval_X, aeval_X]
    show ev K _ x (coordVar p K n l) = _
    exact ev_coord_var_eq_frobenius_map hn x l
  exact DFunLike.congr_fun this h

theorem eval_witt_coeff_zero_pow_mem_weight_at_most [CharP K p] {α : Type} (hn : 0 < n) (F : MvPolynomial α (WittVector p K)) :
    (evalWittPolynomial p K (fun a => wittVariables p (fun _ : α => n) K a) F).coeff 0 ^ p ^ (n - 1) ∈
      weightAtMost p (fun _ : α => n) K 1 F.totalDegree := by
  have h : (evalWittPolynomial p K (fun a => wittVariables p (fun _ : α => n) K a) F).coeff 0 ^ p ^ (n - 1) =
      eval₂ ((frobeniusMap p n (JetCoeffIndex K n α)).comp (WittVector.map (algebraMap K (JetCoeffIndex K n α))))
        (fun a => coordVar p K n a) F := by
    rw [← coeff_map_frobenius, evalWittPolynomial, coe_eval₂Hom, eval₂_comp_left]
    rfl
  rw [h, eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hc : ((frobeniusMap p n (JetCoeffIndex K n α)).comp (WittVector.map (algebraMap K (JetCoeffIndex K n α)))) (F.coeff a) =
      C ((F.coeff a).coeff 0 ^ p ^ (n - 1)) := by
    simp [coeff_map_frobenius, WittVector.map_coeff]
  rw [hc, C_mul']
  refine Submodule.smul_mem _ _ (mem_weight_at_most_of_le15 (prod_mem_weight_at_most_sum10 _ _ (fun l => (a l : ℝ) * 1)
    fun l _ => pow_mem_weight_le (coord_var_mem_weight_at_most_one2 hn l) _) ?_)
  simp only [mul_one]
  exact_mod_cast le_totalDegree ha

section Homogenize
variable {σ : Type}

def homogenizeToDegree8 (e : ℕ) (h : MvPolynomial σ K) : MvPolynomial (Option σ) K :=
  ∑ a ∈ h.support, monomial (a.mapDomain some + Finsupp.single none (e - a.degree)) (h.coeff a)

theorem degree_le_of_mem_support2 {e : ℕ} {h : MvPolynomial σ K} (he : h.totalDegree ≤ e) {a : σ →₀ ℕ}
    (ha : a ∈ h.support) : a.degree ≤ e := by
  rw [Finsupp.degree_apply]
  exact (le_totalDegree ha).trans he

theorem homogenize_to_degree_is_homogeneous2 {e : ℕ} {h : MvPolynomial σ K} (he : h.totalDegree ≤ e) :
    (homogenizeToDegree8 e h).IsHomogeneous e :=
  IsHomogeneous.sum _ _ _ fun a ha => isHomogeneous_monomial _ (by
    have := degree_le_of_mem_support2 he ha
    rw [map_add, Finsupp.degree_mapDomain, Finsupp.degree_single]
    omega)

theorem aeval_homogenize_to_degree2 {S : Type} [CommRing S] [Algebra K S] {e : ℕ} {h : MvPolynomial σ K}
    (he : h.totalDegree ≤ e) (x : Option σ → S) (t : σ → S) (hx : ∀ l, x (some l) = x none * t l) :
    aeval x (homogenizeToDegree8 e h) = x none ^ e * aeval t h := by
  conv_rhs => rw [h.as_sum]
  rw [homogenizeToDegree8, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hd := degree_le_of_mem_support2 he ha
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_mapDomain_index_inj (Option.some_injective σ), Finsupp.prod_single_index (h := fun i k => x i ^ k) (pow_zero _)]
  simp only [hx, mul_pow]
  rw [Finsupp.prod_mul]
  have hp : (a.prod fun _ k => x none ^ k) = x none ^ a.degree := by
    rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
  rw [hp]
  calc _ = x none ^ (a.degree + (e - a.degree)) * ((algebraMap K S) (h.coeff a) * a.prod fun l k => t l ^ k) := by
        ring
    _ = _ := by rw [Nat.add_sub_cancel' hd]

theorem homogenize_to_degree_ne_zero {e : ℕ} {h : MvPolynomial σ K} (he : h.totalDegree ≤ e) (h0 : h ≠ 0) :
    homogenizeToDegree8 e h ≠ 0 := by
  intro H
  have := aeval_homogenize_to_degree2 (S := MvPolynomial σ K) he (fun o => Option.elim o 1 X) X (fun l => by simp)
  simp only [H, map_zero, Option.elim_none, one_pow, one_mul, aeval_X_left_apply] at this
  exact h0 this.symm
end Homogenize

theorem jet_relation_of_vanishes_on_graph {α β : Type} {den : MvPolynomial α (WittVector p K)}
    {num : β → MvPolynomial α (WittVector p K)} {A : JetCoeffIndex K n (α ⊕ β)}
    (h : ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra K S] (x : CoordinateFamily p (α ⊕ β) S),
      (evalWittPolynomial p K (x ∘ Sum.inl) den).coeff 0 ≠ 0 →
      (∀ l, evalWittPolynomial p K (x ∘ Sum.inl) den * x (.inr l) = evalWittPolynomial p K (x ∘ Sum.inl) (num l)) →
      ev K _ x A = 0) :
    VanishesOnGraph p K n den num A := by
  intro S _ _ x h0 hrel
  let j : S →ₐ[K] AlgebraicClosure S := IsScalarTower.toAlgHom K S (AlgebraicClosure S)
  have hj : Function.Injective j := j.toRingHom.injective
  have hEvalMapInl : ∀ F, evalWittPolynomial p K (CoordinateFamily.map (j : S →+* AlgebraicClosure S) x ∘ Sum.inl) F =
      WittVector.map (j : S →+* AlgebraicClosure S) (evalWittPolynomial p K (x ∘ Sum.inl) F) := by
    intro F
    have : evalWittPolynomial p K (CoordinateFamily.map (j : S →+* AlgebraicClosure S) x ∘ Sum.inl) =
        (WittVector.map (j : S →+* AlgebraicClosure S)).comp (evalWittPolynomial p K (x ∘ Sum.inl)) := by
      refine ringHom_ext (fun c => ?_) fun a => ?_
      · ext i
        simp [evalWittPolynomial, WittVector.map_coeff]
      · simp [evalWittPolynomial, CoordinateFamily.map]
    rw [this]
    rfl
  have key := h (AlgebraicClosure S) (CoordinateFamily.map (j : S →+* AlgebraicClosure S) x)
    (by rw [hEvalMapInl, WittVector.map_coeff]; exact (map_ne_zero_iff _ hj).2 h0)
    (fun l => by rw [hEvalMapInl, hEvalMapInl, ← hrel l, map_mul]; rfl)
  rw [← ev_map_eq] at key
  exact hj (by rw [key, map_zero])

theorem mul_mul_cancel_of_mul_eq_one {R : Type} [CommRing R] {u v : R} (h : v * u = 1) (y : R) : u * (v * y) = y := by
  rw [← mul_assoc, mul_comm u v, h, one_mul]

theorem coeff_zero_ne_zero_of_is_unit {S : Type} [Field S] {y : WittVector p S} (hy : IsUnit y) : y.coeff 0 ≠ 0 :=
  (hy.map (WittVector.constantCoeff (p := p) (R := S))).ne_zero

theorem grid_boundary_coord_index_injective {σ ν φ : Type} : Function.Injective (GridBoundary.coordinate8 (σ := σ) (ν := ν) (φ := φ)) := by
  rintro (_ | a) (_ | b) h <;> simp_all [GridBoundary.coordinate8]

def gridBlockIndex {ι ζ φ : Type} (s : Bool) (f : φ) : Option ζ → GridBoundary ι φ ⊕ HasTranscendenceBound ζ φ
  | none => .inl (GridBoundary.exists_shift_large_norm_denominator f s)
  | some i => .inr (some (f, s, i))

theorem grid_block_index_injective {ι ζ φ : Type} (s : Bool) (f : φ) : Function.Injective (gridBlockIndex (ι := ι) (ζ := ζ) s f) := by
  rintro (_ | a) (_ | b) h <;> simp_all [gridBlockIndex]

section Approximation3
variable (p K n) {ι ζ φ : Type} [Fintype φ]

def gridWeightedSum (j : Fin 4) (s : Bool) (R' : φ → JetCoeffIndex K n (Option ζ)) : JetCoeffIndex K n (GridBoundary ι φ ⊕ HasTranscendenceBound ζ φ) :=
  ∑ f, coordVar p K n (.inl (.inr (.inl (f, j)))) * pull p K n (gridBlockIndex s f) (R' f)

def scaledGridSum (R' : φ → JetCoeffIndex K n (Option ζ)) : JetCoeffIndex K n (GridBoundary ι φ ⊕ HasTranscendenceBound ζ φ) :=
  coordVar p K n (.inl (.inr (.inr 1))) * gridWeightedSum p K n 2 true R'

def gridSumCombination (R' : φ → JetCoeffIndex K n (Option ζ)) : JetCoeffIndex K n (GridBoundary ι φ ⊕ HasTranscendenceBound ζ φ) :=
  gridWeightedSum p K n 3 false R' + coordVar p K n (.inr none) * gridWeightedSum p K n 2 true R'

def cofactorFrobeniusMulPull {γ σ ν : Type} (c' : Option γ → WittVector p K) (cof : MvPolynomial (Option γ ⊕ GridBoundary (σ ⊕ ν) φ) ℤ)
    (A' : JetCoeffIndex K n (Option σ)) : JetCoeffIndex K n (GridBoundary (σ ⊕ ν) φ) :=
  (evalWittPolynomial p K (fun a => wittVariables p _ K a) (specialize c' cof)).coeff 0 ^ p ^ (n - 1) *
    pull p K n GridBoundary.coordinate8 A'
end Approximation3

end ArithmeticCore.V.QuotientClosure.periodWeightedCopyConstruction

namespace ArithmeticCore.V.QuotientClosure
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.SplitGadget ArithmeticCore.V periodWeightedCopyConstruction

open Classical in
theorem weighted_sections_of_quotient_bounds : periodWeightedCopyReduction := by
  intro hAuxiliary bound γ σ ν ζ φ _ _ _ _ 𝒜 n k e den cof num hn hW hP
  obtain ⟨hBoundaryBound, hBoundaryCondition, -⟩ := bound (Option γ) (GridBoundary (σ ⊕ ν) φ) cof
  refine ⟨n * k + 2 + hBoundaryBound, fun p _ c' c hc m Q A R h h0 he hInputAux hInputBound τ s s' hs hτ k'' hk'' => ?_⟩
  obtain ⟨-, -, -, hResidueCondition, hResidueBound⟩ := hAuxiliary p (PrimeCoordinates.PrimeFieldClosure p) n
  choose R' hR' using fun i f => hResidueBound k (R i f) hn ((hInputBound i).2 f).1
  choose A' hA' using fun i => hResidueBound k (A i) hn (hInputBound i).1
  have hk : ((n * k + 2 + hBoundaryBound : ℕ) : ℝ) ≤ k'' := by exact_mod_cast hk''
  simp only [Nat.cast_add, Nat.cast_ofNat] at hk
  have hDegBoundNonneg : (0 : ℝ) ≤ hBoundaryBound := Nat.cast_nonneg _
  have hnk : (0 : ℝ) ≤ ((n * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have hPullMem : ∀ i f b, pull p _ n (gridBlockIndex (ι := σ ⊕ ν) b f) (R' i f) ∈
      weightAtMost p (fun _ => n) (PrimeCoordinates.PrimeFieldClosure p) 1 ((n * k : ℕ) : ℝ) := fun i f b =>
    (hResidueCondition _ (grid_block_index_injective b f)).1 1 _ _ (by
      rw [Pi.one_comp]; exact WeightBounds.exactWeight_implies_upper_bound (hR' i f).1)
  have hComponentMem : ∀ i j b, gridWeightedSum p (PrimeCoordinates.PrimeFieldClosure p) n (ι := σ ⊕ ν) j b (R' i) ∈
      weightAtMost p (fun _ => n) (PrimeCoordinates.PrimeFieldClosure p) 1 (1 + ((n * k : ℕ) : ℝ)) := fun i j b =>
    Submodule.sum_mem _ fun f _ => mul_mem_weightAtMost (coord_var_mem_weight_at_most_one2 hn _) (hPullMem i f b)
  have hTruePullMem : ∀ i f, pull p _ n (gridBlockIndex (ι := σ ⊕ ν) true f) (R' i f) ∈
      weightAtMost p (fun _ => n) (PrimeCoordinates.PrimeFieldClosure p) τ (s * ((n * k : ℕ) : ℝ)) := fun i f =>
    (hResidueCondition _ (grid_block_index_injective true f)).1 τ _ _ (mem_weight_at_most_of_exact_weight3 (fun o => by
      cases o with
      | none => exact (hτ f).1
      | some j => exact (hτ f).2.2 j) (hR' i f).1)
  have key : ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (PrimeCoordinates.PrimeFieldClosure p) S]
      (x : CoordinateFamily p (GridBoundary (σ ⊕ ν) φ ⊕ HasTranscendenceBound ζ φ) S),
      (evalWittPolynomial p _ (x ∘ Sum.inl) (specialize c' den)).coeff 0 ≠ 0 →
      (∀ l, evalWittPolynomial p _ (x ∘ Sum.inl) (specialize c' den) * x (.inr l) =
        evalWittPolynomial p _ (x ∘ Sum.inl) (specialize c' (num l))) →
      (∀ i, ev (PrimeCoordinates.PrimeFieldClosure p) _ x (scaledGridSum p _ n (R' i) -
        coordVar p _ n (.inl (.inr (.inr 0))) * gridSumCombination p _ n (R' i)) = 0) ∧
      ev (PrimeCoordinates.PrimeFieldClosure p) _ x (denominatorFrobeniusPower p _ n (β := HasTranscendenceBound ζ φ) (specialize c' den) *
          wittFrobeniusSubstitution p _ _ (rename (fun s => Sum.inl (GridBoundary.coordinate8 s)) (homogenizeToDegree8 e h)) -
        ∑ i, pull p _ n Sum.inl (cofactorFrobeniusMulPull p _ n c' cof (A' i)) * scaledGridSum p _ n (R' i)) = 0 := by
    intro S _ _ _ x h0 hrel
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (PrimeCoordinates.PrimeFieldClosure p) S).injective p
    simp only [eval_witt_polynomial_specialize] at h0 hrel
    set cS : Option γ → WittVector p S := fun g => WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) S) (c' g) with hSRel
    set cc : γ → WittVector p S := fun g => WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) S) (c g) with hcc
    have hden : IsUnit (evaluationHom2 cS (x ∘ Sum.inl) den) := WittVector.isUnit_of_coeff_zero_ne_zero _ h0
    obtain ⟨-, hN⟩ := (hP (WittVector p S) cS (x ∘ Sum.inl)).1 hden
    obtain ⟨targetValue, hInverse⟩ := hN.exists_left_inv
    have hTargetMulEqOne : targetValue * x (.inl (.inl none)) = 1 := hInverse
    set t : σ ⊕ ν → WittVector p S := fun l => targetValue * x (.inl (.inl (some l))) with htDef
    have hCoeffFactor : ∀ g, cS (some g) = cS none * cc g := fun g => by simp only [cS, cc, hc g, map_mul]
    have ht' : ∀ l, x (.inl (.inl (some l))) = x (.inl (.inl none)) * t l := fun l => by
      simp only [t]; linear_combination -(x (.inl (.inl (some l)))) * hTargetMulEqOne
    have ht : ∀ l, (x ∘ Sum.inl) (.inl (some l)) = (x ∘ Sum.inl) (.inl none) * t l := ht'
    set Θ : WittVector p S := -evaluationHom2 cc t (𝒜.W.coeff 0) with hThetaDef2
    have hΘ : evalCoeffPoly cc t Θ 𝒜.W = 0 := by
      rw [evalCoeffPoly, 𝒜.monic.eq_X_add_C hW]
      simp [hThetaDef2]
    obtain ⟨hunit, hAuxBlockCompatibility, hComponents⟩ := (hP (WittVector p S) cS (x ∘ Sum.inl)).2 cc t Θ hCoeffFactor ht hΘ
    obtain ⟨-, -, hD, hB, hUnitAux, -, -⟩ := hunit.1 hden
    obtain ⟨hz, hComponentEq⟩ := (hComponents hden (x ∘ Sum.inr)).1 hrel
    simp only [Function.comp_apply] at hz hComponentEq hAuxBlockCompatibility hUnitAux
    obtain ⟨denInv, hDenInv⟩ := hD.exists_left_inv
    have hQ : ∀ i f, ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => t (.inl l)) (Q i) =
        frobeniusMap p n S (denInv * evalCoeffPoly cc t Θ (𝒜.β f)) *
          ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun j => denInv * evalCoeffPoly cc t Θ (𝒜.z f j)) (R i f) := fun i f =>
      ((hInputBound i).2 f).2 S t Θ _ _ (coeff_zero_ne_zero_of_is_unit hD) hΘ
        (fun j => mul_mul_cancel_of_mul_eq_one hDenInv _) (mul_mul_cancel_of_mul_eq_one hDenInv _)
    have hRightCoordEq : ∀ f b j, x (.inr (some (f, b, j))) =
        x (.inl (GridBoundary.exists_shift_large_norm_denominator f b)) * (denInv * evalCoeffPoly cc t Θ (𝒜.z f j)) := fun f b j => by
      linear_combination denInv * hz f b j - x (.inr (some (f, b, j))) * hDenInv
    have hEvalPullEq : ∀ i f b, ev (PrimeCoordinates.PrimeFieldClosure p) _ x (pull p _ n (gridBlockIndex b f) (R' i f)) =
        frobeniusMap p n S (x (.inl (GridBoundary.exists_shift_large_norm_denominator f b))) ^ (n * k) *
          ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun j => denInv * evalCoeffPoly cc t Θ (𝒜.z f j)) (R i f) := fun i f b => by
      rw [(hResidueCondition _ (grid_block_index_injective b f)).2.2.1 S x]
      exact (hR' i f).2.2 S (x ∘ gridBlockIndex b f) _ (coeff_zero_ne_zero_of_is_unit (hUnitAux f b)) (fun j => hRightCoordEq f b j)
    have hd : frobeniusMap p n S denInv * frobeniusMap p n S (evaluationHom2 cc t 𝒜.D) = 1 := by
      rw [← map_mul, hDenInv, map_one]
    have hEvalPullMul : ∀ i f b, ev (PrimeCoordinates.PrimeFieldClosure p) _ x (pull p _ n (gridBlockIndex b f) (R' i f)) *
        frobeniusMap p n S (evalCoeffPoly cc t Θ (𝒜.β f)) = frobeniusMap p n S (x (.inl (GridBoundary.exists_shift_large_norm_denominator f b))) ^ (n * k) *
          frobeniusMap p n S (evaluationHom2 cc t 𝒜.D) * ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => t (.inl l)) (Q i) := fun i f b => by
      rw [hEvalPullEq, hQ i f, map_mul]
      linear_combination -(frobeniusMap p n S (x (.inl (GridBoundary.exists_shift_large_norm_denominator f b))) ^ (n * k) *
        frobeniusMap p n S (evalCoeffPoly cc t Θ (𝒜.β f)) *
        ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun j => denInv * evalCoeffPoly cc t Θ (𝒜.z f j)) (R i f)) * hd
    have hL : ∀ i (j : Fin 4) b, (∑ f, frobeniusMap p n S (x (.inl (.inr (.inl (f, j))))) *
        ev (PrimeCoordinates.PrimeFieldClosure p) _ x (pull p _ n (gridBlockIndex b f) (R' i f))) *
          ∏ f, frobeniusMap p n S (evalCoeffPoly cc t Θ (𝒜.β f)) =
        frobeniusMap p n S (gridCofactorSum (n * k) (x ∘ Sum.inl) (evaluationHom2 cc t 𝒜.D) (fun f => evalCoeffPoly cc t Θ (𝒜.β f)) j b) *
          ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => t (.inl l)) (Q i) := fun i j b => by
      simp only [gridCofactorSum, map_sum, map_mul, map_pow, map_prod, Finset.sum_mul, Function.comp_apply]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ f)]
      linear_combination (frobeniusMap p n S (x (.inl (.inr (.inl (f, j))))) *
        ∏ f' ∈ Finset.univ.erase f, frobeniusMap p n S (evalCoeffPoly cc t Θ (𝒜.β f'))) * hEvalPullMul i f b
    have hProductNeZero : ∏ f, frobeniusMap p n S (evalCoeffPoly cc t Θ (𝒜.β f)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun f _ => ((hB f).map (frobeniusMap p n S)).ne_zero
    have hMappedComponentEq := congrArg (frobeniusMap p n S) hComponentEq
    have hMappedBlockEq := congrArg (frobeniusMap p n S) hAuxBlockCompatibility
    simp only [map_mul, map_add, map_pow, map_prod] at hMappedComponentEq hMappedBlockEq
    have hComponentEval : ∀ i (j : Fin 4) b, ev (PrimeCoordinates.PrimeFieldClosure p) _ x (gridWeightedSum p _ n (ι := σ ⊕ ν) j b (R' i)) =
        ∑ f, frobeniusMap p n S (x (.inl (.inr (.inl (f, j))))) *
          ev (PrimeCoordinates.PrimeFieldClosure p) _ x (pull p _ n (gridBlockIndex b f) (R' i f)) := fun i j b => by
      simp only [gridWeightedSum, map_sum, map_mul, ev_coord_var_eq_frobenius_map hn]
    refine ⟨fun i => ?_, ?_⟩
    · rw [map_sub, map_mul, scaledGridSum, gridSumCombination, map_mul, map_add, map_mul, hComponentEval, hComponentEval, ev_coord_var_eq_frobenius_map hn,
        ev_coord_var_eq_frobenius_map hn, ev_coord_var_eq_frobenius_map hn]
      refine (mul_left_inj' hProductNeZero).1 ?_
      rw [zero_mul]
      linear_combination frobeniusMap p n S (x (.inl (.inr (.inr 1)))) * hL i 2 true -
        frobeniusMap p n S (x (.inl (.inr (.inr 0)))) * hL i 3 false -
        frobeniusMap p n S (x (.inl (.inr (.inr 0)))) * frobeniusMap p n S (x (.inr none)) * hL i 2 true +
        ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => t (.inl l)) (Q i) * hMappedComponentEq
    ·
      have hEvalDenEq : ev (PrimeCoordinates.PrimeFieldClosure p) _ x (denominatorFrobeniusPower p _ n (β := HasTranscendenceBound ζ φ) (specialize c' den)) =
          frobeniusMap p n S (evaluationHom2 cS (x ∘ Sum.inl) den) := by
        rw [denominatorFrobeniusPower, map_pow, ev_eval_witt_polynomial_coeff_zero hn Sum.inl, eval_witt_polynomial_specialize]
        rfl
      have hEvalAtT := ev_frobenius_lift2 (K := PrimeCoordinates.PrimeFieldClosure p) hn (fun l => t (.inl l)) h
      have hEvalSpecialization : ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : GridBoundary (σ ⊕ ν) φ ⊕ HasTranscendenceBound ζ φ => n) x
          (wittFrobeniusSubstitution p _ _ (rename (fun s => Sum.inl (GridBoundary.coordinate8 s)) (homogenizeToDegree8 e h))) =
          frobeniusMap p n S (x (.inl (.inl none))) ^ e * ∑ i, ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => t (.inl l)) (A i) *
            ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => t (.inl l)) (Q i) := by
        rw [ev_frobenius_lift2 hn, aeval_rename, aeval_homogenize_to_degree2 he _ (fun l => frobeniusMap p n S (t (.inl l))) (fun l => by
          show frobeniusMap p n S (x (.inl (.inl (some (.inl l))))) =
            frobeniusMap p n S (x (.inl (.inl none))) * frobeniusMap p n S (t (.inl l))
          rw [ht', map_mul])]
        rw [← hEvalAtT, hInputAux, map_sum]
        simp only [map_mul]
        rfl
      have hAv : ∀ i, ev (PrimeCoordinates.PrimeFieldClosure p) _ x (pull p _ n Sum.inl (cofactorFrobeniusMulPull p _ n c' cof (A' i))) =
          frobeniusMap p n S (evaluationHom2 cS (x ∘ Sum.inl) cof) * (frobeniusMap p n S (x (.inl (.inl none))) ^ (n * k) *
            ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => t (.inl l)) (A i)) := fun i => by
        rw [(hResidueCondition _ Sum.inl_injective).2.2.1, cofactorFrobeniusMulPull, map_mul, map_pow,
          ev_eval_witt_polynomial_coeff_zero hn (fun a => a), (hResidueCondition _ grid_boundary_coord_index_injective).2.2.1, eval_witt_polynomial_specialize,
          (hA' i).2.2 S ((x ∘ Sum.inl) ∘ GridBoundary.coordinate8) (fun l => t (.inl l)) (coeff_zero_ne_zero_of_is_unit hN)
            (fun l => ht' (.inl l))]
        rfl
      rw [map_sub, map_mul, hEvalDenEq, hEvalSpecialization, map_sum]
      simp only [map_mul, hAv, scaledGridSum, ev_coord_var_eq_frobenius_map hn, hComponentEval]
      refine (mul_left_inj' hProductNeZero).1 ?_
      rw [zero_mul]
      have hs : (∑ i, frobeniusMap p n S (evaluationHom2 cS (x ∘ Sum.inl) cof) * (frobeniusMap p n S (x (.inl (.inl none))) ^ (n * k) *
            ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => t (.inl l)) (A i)) * (frobeniusMap p n S (x (.inl (.inr (.inr 1)))) *
            ∑ f, frobeniusMap p n S (x (.inl (.inr (.inl (f, 2))))) *
              ev (PrimeCoordinates.PrimeFieldClosure p) _ x (pull p _ n (gridBlockIndex true f) (R' i f)))) *
            ∏ f, frobeniusMap p n S (evalCoeffPoly cc t Θ (𝒜.β f)) =
          frobeniusMap p n S (evaluationHom2 cS (x ∘ Sum.inl) cof) * frobeniusMap p n S (x (.inl (.inl none))) ^ (n * k) *
            frobeniusMap p n S (x (.inl (.inr (.inr 1)))) * frobeniusMap p n S (gridCofactorSum (n * k) (x ∘ Sum.inl)
              (evaluationHom2 cc t 𝒜.D) (fun f => evalCoeffPoly cc t Θ (𝒜.β f)) 2 true) *
            ∑ i, ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => t (.inl l)) (A i) * ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => t (.inl l)) (Q i) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        linear_combination (frobeniusMap p n S (evaluationHom2 cS (x ∘ Sum.inl) cof) * frobeniusMap p n S (x (.inl (.inl none))) ^ (n * k) *
          ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => t (.inl l)) (A i) * frobeniusMap p n S (x (.inl (.inr (.inr 1))))) * hL i 2 true
      linear_combination (∑ i, ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => t (.inl l)) (A i) *
        ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => t (.inl l)) (Q i)) * hMappedBlockEq - hs
  refine ⟨m, fun i => scaledGridSum p _ n (R' i), fun i => gridSumCombination p _ n (R' i),
    fun i => cofactorFrobeniusMulPull p _ n c' cof (A' i), homogenizeToDegree8 e h, fun i => ⟨?_, ?_, ?_, ?_, ?_⟩,
    homogenize_to_degree_ne_zero he h0, homogenize_to_degree_is_homogeneous2 he,
    jet_relation_of_vanishes_on_graph fun S _ _ _ x h0 hrel => (key S x h0 hrel).2⟩
  ·
    refine mem_weight_at_most_of_le15 (mul_mem_weightAtMost (coord_var_mem_weight_at_most hn τ _) (Submodule.sum_mem _ fun f _ =>
      mul_mem_weightAtMost (mem_weight_at_most_of_le15 (coord_var_mem_weight_at_most hn τ _) (hτ f).2.1) (hTruePullMem i f))) (le_of_eq ?_)
    ring
  · exact mem_weight_at_most_of_le15 (mul_mem_weightAtMost (coord_var_mem_weight_at_most_one2 hn _) (hComponentMem i 2 true)) (by linarith)
  · exact add_mem (mem_weight_at_most_of_le15 (hComponentMem i 3 false) (by linarith))
      (mem_weight_at_most_of_le15 (mul_mem_weightAtMost (coord_var_mem_weight_at_most_one2 hn _) (hComponentMem i 2 true)) (by linarith))
  · refine mem_weight_at_most_of_le15 (mul_mem_weightAtMost (eval_witt_coeff_zero_pow_mem_weight_at_most hn _)
      ((hResidueCondition _ grid_boundary_coord_index_injective).1 1 _ _ (by rw [Pi.one_comp]; exact WeightBounds.exactWeight_implies_upper_bound (hA' i).1))) ?_
    have := hBoundaryCondition (WittVector p (PrimeCoordinates.PrimeFieldClosure p)) c'
    have : ((specialize c' cof).totalDegree : ℝ) ≤ hBoundaryBound := by exact_mod_cast this
    linarith
  · exact jet_relation_of_vanishes_on_graph fun S _ _ _ x h0 hrel => (key S x h0 hrel).1 i

end ArithmeticCore.V.QuotientClosure
