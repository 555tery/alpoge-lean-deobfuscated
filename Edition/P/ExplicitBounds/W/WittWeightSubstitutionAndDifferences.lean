/- Reading edition
Develops substitution rules for exact and bounded Witt weights and applies them to
coordinate differences involving a homogeneous binary form and an additional Witt
variable.
-/

import P.ExplicitBounds.W.WittEvaluationExactWeightProperty
import P.CoordinateModels.R.ReindexingAndWeightFiltrations

noncomputable section
namespace ArithBounds.RothTheorem2
open ArithmeticCore ArithmeticCore.WeightedFormValues
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

section degrees
variable {p : ℕ} [Fact p.Prime] {ι ι' : Type} {dep : ι → ℕ} {depPrime : ι' → ℕ} {K : Type} [CommRing K]

omit [Fact p.Prime] in
theorem index_weight_eq_support_sum (ω : ι → ℝ) (a : WittMultiIndex dep) :
    indexWeight p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * coordWeight p v) := by
  simp only [indexWeight, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

omit [Fact p.Prime] in
theorem index_weight_scale (c : ℝ) (ω : ι → ℝ) (a : WittMultiIndex dep) :
    indexWeight p (fun l => c * ω l) a = c * indexWeight p ω a := by
  rw [index_weight_eq_support_sum, index_weight_eq_support_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem const_mem_exact_weight_zero (ω : ι → ℝ) (x : K) : (C x : CoordPolynomial K dep) ∈ exactWeight p dep K ω 0 := by
  classical
  refine mem_exactWeight_iff.2 fun b hb => ?_
  rw [mem_support_iff, coeff_C] at hb
  split_ifs at hb with h
  · subst h
    simp [indexWeight]
  · exact absurd rfl hb

theorem monomial_mem_exactWeight (ω : ι → ℝ) (a : WittMultiIndex dep) (x : K) :
    (monomial a x : CoordPolynomial K dep) ∈ exactWeight p dep K ω (indexWeight p ω a) :=
  mem_exactWeight_iff.2 fun b hb => by rw [Finset.mem_singleton.1 (support_monomial_subset hb)]

theorem weight_at_least_of_exact_weight {ω : ι → ℝ} {γ γ' : ℝ} {Q : CoordPolynomial K dep} (hQ : Q ∈ exactWeight p dep K ω γ)
    (h : γ' ≤ γ) :
    Q ∈ weightAtLeast p dep K ω γ' :=
  mem_weightedDegGeOne.2 fun b hb => by rw [mem_exactWeight_iff.1 hQ b hb]; exact h

theorem mem_weight_at_most_of_exact_weight_of_le {ω : ι → ℝ} {γ γ' : ℝ} {Q : CoordPolynomial K dep} (hQ : Q ∈ exactWeight p dep K ω γ)
    (h : γ ≤ γ') :
    Q ∈ weightAtMost p dep K ω γ' :=
  mem_weightAtMost_iff.2 fun b hb => by rw [mem_exactWeight_iff.1 hQ b hb]; exact h

theorem mem_weight_at_most_of_le5 {ω : ι → ℝ} {γ γ' : ℝ} {Q : CoordPolynomial K dep} (hQ : Q ∈ weightAtMost p dep K ω γ) (h : γ ≤ γ') :
    Q ∈ weightAtMost p dep K ω γ' :=
  mem_weightAtMost_iff.2 fun b hb => (mem_weightAtMost_iff.1 hQ b hb).trans h

theorem weight_at_most_of_weights_le {ω ω' : ι → ℝ} {γ : ℝ} {Q : CoordPolynomial K dep} (hω : ∀ l, ω' l ≤ ω l)
    (hQ : Q ∈ weightAtMost p dep K ω γ) : Q ∈ weightAtMost p dep K ω' γ :=
  mem_weightAtMost_iff.2 fun b hb => (indexWeight_mono hω b).trans (mem_weightAtMost_iff.1 hQ b hb)

theorem prod_mem_exactWeight {β : Type} (s : Finset β) (f : β → CoordPolynomial K dep) (g : β → ℝ) {ω : ι → ℝ}
    (h : ∀ b ∈ s, f b ∈ exactWeight p dep K ω (g b)) : ∏ b ∈ s, f b ∈ exactWeight p dep K ω (∑ b ∈ s, g b) := by
  classical
  revert h
  refine Finset.induction_on s (fun _ => ?_) (@fun b s hb ih h => ?_)
  · rw [Finset.prod_empty, Finset.sum_empty, ← C_1]
    exact const_mem_exact_weight_zero ω 1
  · rw [Finset.prod_insert hb, Finset.sum_insert hb]
    exact weightedHomog_mul_mem (h b (Finset.mem_insert_self b s))
        (ih fun c hc => h c (Finset.mem_insert_of_mem hc))

theorem prod_mem_weight_at_most3 {β : Type} (s : Finset β) (f : β → CoordPolynomial K dep) (g : β → ℝ) {ω : ι → ℝ}
    (h : ∀ b ∈ s, f b ∈ weightAtMost p dep K ω (g b)) : ∏ b ∈ s, f b ∈ weightAtMost p dep K ω (∑ b ∈ s, g b) := by
  classical
  revert h
  refine Finset.induction_on s (fun _ => ?_) (@fun b s hb ih h => ?_)
  · rw [Finset.prod_empty, Finset.sum_empty, ← C_1]
    exact mem_weight_at_most_of_exact_weight_of_le (const_mem_exact_weight_zero ω 1) le_rfl
  · rw [Finset.prod_insert hb, Finset.sum_insert hb]
    exact mul_mem_weightAtMost (h b (Finset.mem_insert_self b s))
        (ih fun c hc => h c (Finset.mem_insert_of_mem hc))

theorem aeval_monomial_mem_exact_weight (φ : CoordIndex dep → CoordPolynomial K depPrime) (c : ι → ℝ) {ω : ι' → ℝ}
    (hφ : ∀ v, φ v ∈ exactWeight p depPrime K ω (c v.1.1 * coordWeight p v)) (a : WittMultiIndex dep) (x : K) :
    aeval φ (monomial a x) ∈ exactWeight p depPrime K ω (indexWeight p c a) := by
  rw [aeval_monomial, index_weight_eq_support_sum, Finsupp.prod, algebraMap_eq]
  have h := weightedHomog_mul_mem (const_mem_exact_weight_zero (p := p) ω x) (prod_mem_exactWeight a.support (fun v => φ v ^ a v)
    (fun v => (a v : ℝ) * (c v.1.1 * coordWeight p v)) fun v _ => weightedHomog_pow_mem (hφ v) (a v))
  rwa [zero_add] at h

theorem aeval_monomial_mem_weight_at_most (φ : CoordIndex dep → CoordPolynomial K depPrime) (c : ι → ℝ) {ω : ι' → ℝ}
    (hφ : ∀ v, φ v ∈ weightAtMost p depPrime K ω (c v.1.1 * coordWeight p v)) (a : WittMultiIndex dep) (x : K) :
    aeval φ (monomial a x) ∈ weightAtMost p depPrime K ω (indexWeight p c a) := by
  rw [aeval_monomial, index_weight_eq_support_sum, Finsupp.prod, algebraMap_eq]
  have h := mul_mem_weightAtMost (mem_weight_at_most_of_exact_weight_of_le (const_mem_exact_weight_zero (p :=
      p) ω x) le_rfl) (prod_mem_weight_at_most3 a.support
    (fun v => φ v ^ a v) (fun v => (a v : ℝ) * (c v.1.1 * coordWeight p v)) fun v _ => pow_mem_weight_le (hφ v) (a v))
  rwa [zero_add] at h

theorem aeval_mem_exact_weight (φ : CoordIndex dep → CoordPolynomial K depPrime) (c : ι → ℝ) {ω : ι' → ℝ}
    (hφ : ∀ v, φ v ∈ exactWeight p depPrime K ω (c v.1.1 * coordWeight p v)) {Q : CoordPolynomial K dep} {γ : ℝ}
        (hQ : Q ∈ exactWeight p dep K c γ) :
    aeval φ Q ∈ exactWeight p depPrime K ω γ := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [← mem_exactWeight_iff.1 hQ a ha]
  exact aeval_monomial_mem_exact_weight φ c hφ a _

theorem aeval_mem_weight_at_least (φ : CoordIndex dep → CoordPolynomial K depPrime) (c : ι → ℝ) {ω : ι' → ℝ}
    (hφ : ∀ v, φ v ∈ exactWeight p depPrime K ω (c v.1.1 * coordWeight p v)) {Q : CoordPolynomial K dep} {γ : ℝ}
        (hQ : Q ∈ weightAtLeast p dep K c γ) :
    aeval φ Q ∈ weightAtLeast p depPrime K ω γ := by
  rw [Q.as_sum, map_sum]
  exact Submodule.sum_mem _ fun a ha =>
    weight_at_least_of_exact_weight (aeval_monomial_mem_exact_weight φ c hφ a _) (mem_weightedDegGeOne.1 hQ a ha)

omit [Fact p.Prime] in
theorem rename_mem_exact_weight {κ : Type} {deg2 : κ → ℕ} {φ : κ → ι}
    (h : ∀ k, deg2 k = dep (φ k)) {ω : ι → ℝ}
    {c : κ → ℝ} (hω : ∀ k, ω (φ k) = c k) {γ : ℝ} {Q : CoordPolynomial K deg2} (hQ : Q ∈ exactWeight p deg2 K c γ) :
    rename (SevenSlotEmbedding.mapCoordIndex φ h) Q ∈ exactWeight p dep K ω γ := by
  classical
  have hc : (fun k => ω (φ k)) = c := funext hω
  intro a ha
  obtain ⟨b, rfl, hb⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.1 ha)
  show indexWeight p ω _ = γ
  rw [SevenSlotEmbedding.indexWeight_mapDomain_reindex, hc]
  exact hQ (mem_support_iff.2 hb)

theorem eq_zero_of_exact_weight_absent {ω : ι → ℝ} {γ : ℝ} {Q : CoordPolynomial K dep} (hQ : Q ∈ exactWeight p dep K ω γ)
    (hNonzero : ∀ b ∈ Q.support, indexWeight p ω b ≠ γ) : Q = 0 := by
  by_contra h0
  obtain ⟨b, hb⟩ := (MvPolynomial.ne_zero_iff).1 h0
  exact hNonzero b (mem_support_iff.2 hb) (mem_exactWeight_iff.1 hQ b (mem_support_iff.2 hb))

theorem aeval_mul_monomial_factor {σ : Type} (φ₁ φ₂ : σ → CoordPolynomial K depPrime) (a : σ →₀ ℕ) (x : K) :
    aeval (fun v => φ₁ v * φ₂ v) (monomial a x) = aeval φ₁ (monomial a (1 : K)) * aeval φ₂
        (monomial a x) := by
  simp only [aeval_monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib, map_one, one_mul]
  ring

end degrees

section WittPrime
variable {p : ℕ} [Fact p.Prime]

theorem sub_coeff_eq_of_coeff_eq_below {R : Type} [CommRing R] {n : ℕ} (z x y : WittVector p R)
    (h : ∀ i < n, x.coeff i = y.coeff i) {j : ℕ} (hj : j < n) : (z - x).coeff j =
        (z - y).coeff j := by
  have ht : WittVector.truncate n x = WittVector.truncate n y := by
    ext i
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, h i i.2]
  have h2 : WittVector.truncate n (z - x) = WittVector.truncate n (z - y) := by
    rw [map_sub, map_sub, ht]
  have h3 := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) h2
  rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at h3

theorem witt_map_aeval_int {σ R S : Type} [CommRing R] [CommRing S] (g : R →+* S)
    (x : σ → WittVector p R)
    (G : MvPolynomial σ ℤ) : WittVector.map g (aeval x G) = aeval
        (fun i => WittVector.map g (x i)) G := by
  exact AlgHom.congr_fun (MvPolynomial.comp_aeval (f := x) (WittVector.map g).toIntAlgHom) G

theorem sub_vars_weighted_homogeneous (e : ℕ) :
    (X 0 - X 1 : MvPolynomial (Fin 2) ℤ).IsWeightedHomogeneous (fun _ => e) e := by
  have h0 := isWeightedHomogeneous_X ℤ (fun _ : Fin 2 => e) 0
  have h1 := isWeightedHomogeneous_X ℤ (fun _ : Fin 2 => e) 1
  have h : (X 0 - X 1 : MvPolynomial (Fin 2) ℤ) ∈ weightedHomogeneousSubmodule ℤ
      (fun _ : Fin 2 => e) e :=
    Submodule.sub_mem _ ((mem_weightedHomogeneousSubmodule _ _ _ _).2 h0)
      ((mem_weightedHomogeneousSubmodule _ _ _ _).2 h1)
  exact (mem_weightedHomogeneousSubmodule _ _ _ _).1 h

end WittPrime

abbrev extendedDepth (n : ℕ) : Option (Fin 3) → ℕ := fun _ => n

def extendWeights (ω : Fin 3 → ℝ) (c : ℝ) : Option (Fin 3) → ℝ := fun o => o.elim c ω

def ternaryWeights (a b : ℝ) : Fin 3 → ℝ := fun l => if l = 2 then b else a

def normalizedSlotDegree (p n : ℕ) (a : WittMultiIndex (extendedDepth n)) (o : Option (Fin 3)) : ℝ := (slotDegree p a o : ℝ) * p / (p :
    ℝ) ^ n

theorem p_weighted_sum_nonneg (p n : ℕ) (a : WittMultiIndex (extendedDepth n)) (o : Option (Fin
    3)) : 0 ≤ normalizedSlotDegree p n a o :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (pow_nonneg (Nat.cast_nonneg _) _)

theorem index_weight_extended_eq_sum {p : ℕ} [Fact p.Prime] {n : ℕ} (ω : Fin 3 → ℝ) (c : ℝ) (a : WittMultiIndex (extendedDepth
    n)) :
    indexWeight p (extendWeights ω c) a = ω 0 * normalizedSlotDegree p n a (some 0) + ω 1 * normalizedSlotDegree p n a (some
            1) + ω 2 * normalizedSlotDegree p n a
            (some 2) +
      c * normalizedSlotDegree p n a none := by
  rw [indexWeight_eq_sum, Fintype.sum_option, Fin.sum_univ_three]
  simp only [extendWeights, Option.elim_none, Option.elim_some, normalizedSlotDegree]
  ring

theorem ternary_weights_zero (a b : ℝ) : ternaryWeights a b 0 = a := if_neg (by decide)
theorem ternary_weights_one (a b : ℝ) : ternaryWeights a b 1 = a := if_neg (by decide)
theorem ternary_weights_two (a b : ℝ) : ternaryWeights a b 2 = b := if_pos rfl

theorem extend_weights_nonneg {ω : Fin 3 → ℝ} {c : ℝ} (hω : ∀ l, 0 ≤ ω l) (hc : 0 ≤ c) (o : Option
    (Fin 3)) :
    0 ≤ extendWeights ω c o := by
  cases o
  · exact hc
  · exact hω _

theorem ternary_weights_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (l : Fin
    3) : 0 ≤ ternaryWeights a b l := by
  unfold ternaryWeights
  split_ifs
  · exact hb
  · exact ha

section relation
variable (p : ℕ) [Fact p.Prime] (n : ℕ) (F : MvPolynomial (Fin 2) ℤ)

def embedBinaryInExtended : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p)
    (constDepth n) →ₐ[PrimeCoordinates.PrimeFieldClosure p] CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p)
    (extendedDepth
    n) :=
  rename (SevenSlotEmbedding.mapCoordIndex (dep := extendedDepth n) (depPrime := constDepth n)
      (fun i => some (Fin.castSucc i)) fun _ => rfl)

def embedDifferenceInExtended : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin 2 =>
    n) →ₐ[PrimeCoordinates.PrimeFieldClosure p] CoordPolynomial (PrimeCoordinates.PrimeFieldClosure
    p)
    (extendedDepth n) :=
  rename (SevenSlotEmbedding.mapCoordIndex (dep := extendedDepth n) (depPrime := fun _ : Fin 2 => n)
    (fun i => if i = 0 then some 2 else none) fun _ => rfl)

def binaryWittDifference : WittVector p (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin 2 => n)) :=
  wittVariables p (fun _ : Fin 2 => n) (PrimeCoordinates.PrimeFieldClosure p) 0 - wittVariables p (fun _ : Fin 2 =>
      n) (PrimeCoordinates.PrimeFieldClosure p) 1

def extendedWittDifference : WittVector p (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (extendedDepth n)) :=
  wittVariables p (extendedDepth n) (PrimeCoordinates.PrimeFieldClosure p) (some 2) - wittVariables p (extendedDepth n)
      (PrimeCoordinates.PrimeFieldClosure p) none

def embeddedWittForm : WittVector p (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : Fin 3 => n) :=
  WittVector.map (embedTwoIntoThree p n).toRingHom (wittEvalForm p n F)

def extraFactorCoord (v : CoordIndex (extendedDepth n)) : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : Unit => n :=
  v.1.1.elim (X ⟨((), v.1.2), v.2⟩) fun _ => 1

def specializeNoneToOne (v : CoordIndex (extendedDepth n)) : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : Fin 3 => n :=
  v.1.1.elim 1 fun l => X ⟨(l, v.1.2), v.2⟩

def extendedSubstitutionCoord (v : CoordIndex (extendedDepth n)) : CoordPolynomial
    (PrimeCoordinates.PrimeFieldClosure p) fun _ : Fin 3 => n :=
  ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Unit => n) (graphWittFamily p n F) (extraFactorCoord p n v) *
      specializeNoneToOne p n v

def extendedSubstitution : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p)
    (extendedDepth n) →ₐ[PrimeCoordinates.PrimeFieldClosure p] CoordPolynomial
    (PrimeCoordinates.PrimeFieldClosure p) fun _ : Fin 3 => n :=
  aeval (extendedSubstitutionCoord p n F)

def differenceSubstitution : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin 2 =>
    n) →ₐ[PrimeCoordinates.PrimeFieldClosure p] CoordPolynomial
    (PrimeCoordinates.PrimeFieldClosure p) fun _ : Fin 3 => n :=
  aeval fun v => if v.1.1 = 0 then X ⟨(2, v.1.2), v.2⟩ else (embeddedWittForm p n F).coeff v.1.2

theorem extended_substitution_coord_none (j : ℕ) (hj : j < n) : extendedSubstitutionCoord p n F ⟨(none, j), hj⟩ =
    (graphWittFamily p n F ()).coeff j := by
  show ev _ _ _ (X _) * 1 = _
  rw [mul_one]
  exact aeval_X _ _

theorem extended_substitution_coord_some (l : Fin 3) (j : ℕ) (hj : j < n) : extendedSubstitutionCoord p n F ⟨(some l, j),
    hj⟩ = X
    ⟨(l, j), hj⟩ := by
  show ev _ _ _ 1 * X _ = _
  rw [map_one, one_mul]

theorem embed_binary_in_ternary_X (v : CoordIndex (constDepth n)) :
    embedTwoIntoThree p n (X v) =
        (X ⟨(Fin.castSucc v.1.1, v.1.2), v.2⟩ : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : Fin 3 => n) :=
  rename_X _ _

theorem extended_substitution_embed_binary (q : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p)
    (constDepth n)) : extendedSubstitution p n F
    (embedBinaryInExtended p n q) = embedTwoIntoThree p n q := by
  have h : (extendedSubstitution p n F).comp (embedBinaryInExtended p n) = embedTwoIntoThree p n := by
    refine MvPolynomial.algHom_ext fun v => ?_
    rw [AlgHom.comp_apply, embedBinaryInExtended, rename_X, extendedSubstitution, aeval_X, embed_binary_in_ternary_X]
    exact extended_substitution_coord_some p n F (Fin.castSucc v.1.1) v.1.2 v.2
  exact AlgHom.congr_fun h q

theorem map_binary_witt_variables (i : Fin 2) :
    WittVector.map (embedTwoIntoThree p n).toRingHom (wittVariables p (constDepth n) (PrimeCoordinates.PrimeFieldClosure p) i) =
      wittVariables p (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p) (Fin.castSucc i) :=
  SevenSlotEmbedding.wittMap_rename_genericWitt (dep := fun _ : Fin 3 => n) (depPrime := constDepth n) (φ := Fin.castSucc)
      (fun _ => rfl) i

theorem witt_relation_eq_sub_embedded_form : graphWittFamily p n F () = wittVariables p (fun _ : Fin 3 => n)
    (PrimeCoordinates.PrimeFieldClosure p) 2 - embeddedWittForm p n F := by
  simp only
      [graphWittFamily, graphRelationPoly, embeddedWittForm, wittEvalForm, witt_map_aeval_int, map_binary_witt_variables, map_sub,
      aeval_X, aeval_rename] <;> rfl

theorem extended_substitution_difference_coeff {j : ℕ} (hj : j < n) :
    extendedSubstitution p n F ((extendedWittDifference p n).coeff j) = (embeddedWittForm p n F).coeff j := by
  have hm : WittVector.map (extendedSubstitution p n F).toRingHom (wittVariables p (extendedDepth n)
      (PrimeCoordinates.PrimeFieldClosure p) (some
      2)) =
      wittVariables p (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p) 2 := by
    ext1 i
    simp only [WittVector.map_coeff, wittVariables, WittVector.coeff_mk]
    split_ifs with hi
    · exact (aeval_X (extendedSubstitutionCoord p n F) _).trans (extended_substitution_coord_some p n F 2 i hi)
    · exact map_zero _
  have hg : ∀ i < n,
      (WittVector.map (extendedSubstitution p n F).toRingHom (wittVariables p (extendedDepth n) (PrimeCoordinates.PrimeFieldClosure p)
          none)).coeff i =
      (graphWittFamily p n F ()).coeff i := by
    intro i hi
    simp only [WittVector.map_coeff, wittVariables, WittVector.coeff_mk, dif_pos hi]
    exact (aeval_X (extendedSubstitutionCoord p n F) _).trans (extended_substitution_coord_none p n F i hi)
  calc extendedSubstitution p n F ((extendedWittDifference p n).coeff j)
      = (WittVector.map (extendedSubstitution p n F).toRingHom (extendedWittDifference p n)).coeff j :=
        (WittVector.map_coeff (extendedSubstitution p n F).toRingHom (extendedWittDifference p n) j).symm
    _ = (wittVariables p (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p) 2 -
          WittVector.map (extendedSubstitution p n F).toRingHom (wittVariables p (extendedDepth n)
              (PrimeCoordinates.PrimeFieldClosure p) none)).coeff
              j := by
        rw [extendedWittDifference, map_sub, hm]
    _ = (wittVariables p (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p) 2 - graphWittFamily p n F ()).coeff j :=
        sub_coeff_eq_of_coeff_eq_below _ _ _ hg hj
    _ = (embeddedWittForm p n F).coeff j := by rw [witt_relation_eq_sub_embedded_form, sub_sub_cancel]

variable {p n F}

theorem witt_relation_coeff_exact_weight (hW : wittEvaluationExactWeight) {d : ℕ} (hF : F.IsHomogeneous d) {j : ℕ} (hj : j < n) :
    (graphWittFamily p n F ()).coeff j ∈
      exactWeight p (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p) (ternaryWeights 1 d)
              ((d : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  have hD := hW p (Fin 2) (fun _ => d) n d j (X 0 - X 1) (sub_vars_weighted_homogeneous d) hj
  rw [map_sub, aeval_X, aeval_X] at hD
  have h0 : WittVector.map (differenceSubstitution p n F).toRingHom (wittVariables p (fun _ : Fin 2 =>
      n) (PrimeCoordinates.PrimeFieldClosure p)
      0) =
      wittVariables p (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p) 2 := by
    ext1 i
    simp only [WittVector.map_coeff, wittVariables, WittVector.coeff_mk]
    split_ifs with hi
    · exact (aeval_X _ _).trans (if_pos rfl)
    · exact map_zero _
  have h1 : ∀ i < n,
      (WittVector.map (differenceSubstitution p n F).toRingHom
      (wittVariables p (fun _ : Fin 2 => n) (PrimeCoordinates.PrimeFieldClosure p) 1)).coeff i =
      (embeddedWittForm p n F).coeff i := by
    intro i hi
    simp only [WittVector.map_coeff, wittVariables, WittVector.coeff_mk, dif_pos hi]
    exact (aeval_X _ _).trans (if_neg (by simp))
  have hr : (graphWittFamily p n F ()).coeff j = differenceSubstitution p n F
      ((wittVariables p (fun _ : Fin 2 => n) (PrimeCoordinates.PrimeFieldClosure p) 0 -
      wittVariables p (fun _ : Fin 2 => n) (PrimeCoordinates.PrimeFieldClosure p) 1).coeff j) := by
    calc (graphWittFamily p n F ()).coeff j
        = (wittVariables p (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p) 2 - embeddedWittForm p n F).coeff j :=
            by rw [witt_relation_eq_sub_embedded_form]
      _ = (wittVariables p (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p) 2 -
            WittVector.map (differenceSubstitution p n F).toRingHom
                (wittVariables p (fun _ : Fin 2 => n) (PrimeCoordinates.PrimeFieldClosure p) 1)).coeff j :=
          (sub_coeff_eq_of_coeff_eq_below _ _ _ h1 hj).symm
      _ = (WittVector.map (differenceSubstitution p n F).toRingHom (wittVariables p (fun _ : Fin 2 =>
          n) (PrimeCoordinates.PrimeFieldClosure p) 0 -
            wittVariables p (fun _ : Fin 2 => n) (PrimeCoordinates.PrimeFieldClosure p) 1)).coeff j := by rw [map_sub, h0]
      _ = _ := WittVector.map_coeff _ _ _
  rw [hr, differenceSubstitution]
  refine aeval_mem_exact_weight _ (fun _ => (d : ℝ)) ?_ hD
  rintro ⟨⟨l, i⟩, hi⟩
  by_cases hl : l = 0
  · subst hl
    have h := SevenSlotEmbedding.X_pow_mem_weightedHomog (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) (dep := fun _ : Fin 3 => n)
        (ω := ternaryWeights 1 d)
      ⟨(2, i), hi⟩ 1
    rw [pow_one, Nat.cast_one, one_mul, ternary_weights_two] at h
    show (if (0 : Fin 2) = 0 then _ else _) ∈ _
    rw [if_pos rfl]
    exact h
  · have hf := hW p (Fin 2) 1 n d i F hF hi
    have hw : ∀ k : Fin 2, ternaryWeights 1 d (Fin.castSucc k) = (((1 : Fin 2 → ℕ) k : ℕ) : ℝ) := by
      intro k
      fin_cases k <;> simp [ternaryWeights, Fin.ext_iff]
    have he := rename_mem_exact_weight (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) (dep := fun _ : Fin 3 => n)
        (deg2 := constDepth n)
      (φ := Fin.castSucc) (ω := ternaryWeights 1 d) (fun _ => rfl) hw hf
    rw [mul_div_assoc] at he
    show (if l = 0 then _ else _) ∈ _
    rw [if_neg hl, embeddedWittForm, WittVector.map_coeff]
    exact he

theorem extended_difference_coeff_exact_weight (hW : wittEvaluationExactWeight) (e : ℕ) {w : Option (Fin 3) → ℝ} (hm : w (some 2) = e)
    (hg : w none = e) {j : ℕ} (hj : j < n) :
    (extendedWittDifference p n).coeff j ∈ exactWeight p (extendedDepth n) (PrimeCoordinates.PrimeFieldClosure p) w
        ((e : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  have hD := hW p (Fin 2) (fun _ => e) n e j (X 0 - X 1) (sub_vars_weighted_homogeneous e) hj
  rw [map_sub, aeval_X, aeval_X] at hD
  have hw : ∀ k : Fin 2, w (if k = 0 then some 2 else none) = (e : ℝ) := by
    intro k
    by_cases hk : k = 0
    · rw [if_pos hk, hm]
    · rw [if_neg hk, hg]
  have hWittMapEq : WittVector.map (embedDifferenceInExtended p n).toRingHom (binaryWittDifference p n) = extendedWittDifference p n := by
    rw [binaryWittDifference, map_sub, embedDifferenceInExtended, SevenSlotEmbedding.wittMap_rename_genericWitt,
        SevenSlotEmbedding.wittMap_rename_genericWitt] <;> rfl
  rw [← hWittMapEq, WittVector.map_coeff]
  exact rename_mem_exact_weight (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) (dep := extendedDepth n) (deg2 := fun _ : Fin 2 =>
      n)
    (φ := fun i : Fin 2 => if i = 0 then some 2 else none) (ω := w) (c := fun _ => (e : ℝ))
        (fun _ => rfl) hw hD

end relation

end ArithBounds.RothTheorem2

end
