/- Reading edition
Constructs lifts of homogeneous Witt polynomials through a difference of Witt variables
while preserving exact weight and a prescribed lower weight bound.
-/

module
public import P.Roth.A.AuxiliaryVariableSubstitution
public import P.Roth.W.WeightedHomogeneityOfWittCoordinates

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

section
variable (p : ℕ) [Fact p.Prime]

def renameBinaryToExtended (n : ℕ) :
    CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n) →ₐ[PrimeCoordinates.PrimeFieldClosure
        p] CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Option (Fin 3) => n) :=
  rename fun v => (⟨(some (Fin.castSucc v.1.1), v.1.2), v.2⟩ : CoordIndex (fun _ : Option (Fin 3) => n))

def wittValueDifference (n : ℕ) : WittVector p (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Option (Fin 3) => n)) :=
  wittVariables p _ (PrimeCoordinates.PrimeFieldClosure p) (some 2) - wittVariables p _ (PrimeCoordinates.PrimeFieldClosure p) none

def extendedGraphWeight (R d : ℕ) : FactorSystemVar R → ℕ := fun l => if l = Sum.inl 2 then d else 1

def differenceSlotWeight : Option (Fin 3) → ℕ := fun l => if l = some 2 ∨ l = none then 1 else 0

theorem witt_variables_coeff_of_lt2 {ι : Type} (dep : ι → ℕ) (K : Type) [CommRing K] (l : ι) {j : ℕ} (h : j < dep l) :
    (wittVariables p dep K l).coeff j = X (⟨(l, j), h⟩ : CoordIndex dep) := by
  rw [wittVariables, WittVector.coeff_mk, dif_pos h]
  rfl

theorem wittVariables_coeff_of_not_lt {ι : Type} (dep : ι → ℕ) (K : Type) [CommRing K] (l : ι) {j : ℕ}
    (h : ¬ j < dep l) : (wittVariables p dep K l).coeff j = 0 := by
  simp [wittVariables, h]

theorem X_mem_exact_weight {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] (ω : ι → ℝ) (v : CoordIndex dep) :
    (X v : CoordPolynomial K dep) ∈ exactWeight p dep K ω (ω v.1.1 * coordWeight p v) := by
  rw [mem_exactWeight_iff]
  intro a ha
  rw [support_X, Finset.mem_singleton] at ha
  subst ha
  simp [indexWeight, Finsupp.weight_apply, Finsupp.sum_single_index]

theorem map_monomial_mem_exactWeight {ι ι' : Type} {dep : ι → ℕ} {depPrime : ι' → ℕ} {K : Type} [Field K]
    (φ : CoordPolynomial K dep →ₐ[K] CoordPolynomial K depPrime) {ω : ι → ℝ} {ω' : ι' → ℝ}
    (h : ∀ v : CoordIndex dep, φ (X v) ∈ exactWeight p depPrime K ω' (ω v.1.1 * coordWeight p v)) (a : WittMultiIndex dep) (c : K) :
    φ (monomial a c) ∈ exactWeight p depPrime K ω' (indexWeight p ω a) := by
  classical
  have hC : φ (C c) ∈ exactWeight p depPrime K ω' 0 := by
    have e : φ (C c) = C c := by simpa [algebraMap_eq] using φ.commutes c
    rw [e, mem_exactWeight_iff]
    intro b hb
    rw [mem_support_iff, coeff_C] at hb
    split_ifs at hb with h0
    · subst h0
      simp [indexWeight]
    · exact absurd rfl hb
  have h1 : (1 : CoordPolynomial K depPrime) ∈ exactWeight p depPrime K ω' 0 := by
    simpa using weightedHomog_pow_mem (Submodule.zero_mem _ : (0 : CoordPolynomial K depPrime) ∈ exactWeight p depPrime K ω' 0) 0
  have key : ∀ s : Finset (CoordIndex dep), (∏ v ∈ s, φ (X v ^ a v)) ∈
      exactWeight p depPrime K ω' (∑ v ∈ s, (a v : ℝ) * (ω v.1.1 * coordWeight p v)) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · simpa using h1
    · intro v s hWitness ih
      rw [Finset.prod_insert hWitness, Finset.sum_insert hWitness]
      exact weightedHomog_mul_mem (by rw [map_pow]; exact weightedHomog_pow_mem (h v) _) ih
  have hdeg : indexWeight p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * coordWeight p v) := by
    simp [indexWeight, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
  rw [monomial_eq, map_mul, Finsupp.prod, map_prod, hdeg, ← zero_add (∑ v ∈ a.support, _)]
  exact weightedHomog_mul_mem hC (key _)

theorem map_mem_exactWeight_of_X {ι ι' : Type} {dep : ι → ℕ} {depPrime : ι' → ℕ} {K : Type} [Field K]
    (φ : CoordPolynomial K dep →ₐ[K] CoordPolynomial K depPrime) {ω : ι → ℝ} {ω' : ι' → ℝ}
    (h : ∀ v : CoordIndex dep, φ (X v) ∈ exactWeight p depPrime K ω' (ω v.1.1 * coordWeight p v)) {Q : CoordPolynomial K dep} {γ : ℝ}
    (hQ : Q ∈ exactWeight p dep K ω γ) : φ Q ∈ exactWeight p depPrime K ω' γ := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [← mem_exactWeight_iff.1 hQ a ha]
  exact map_monomial_mem_exactWeight p φ h a _

end


section
variable (p : ℕ) [Fact p.Prime]

theorem rename_eq_aeval_X {σ τ : Type} (f : σ → τ) (G : MvPolynomial σ ℤ) :
    rename f G = aeval (fun i => (X (f i) : MvPolynomial τ ℤ)) G := by
  induction G using MvPolynomial.induction_on <;> simp_all

theorem graph_relation_weightedHomogeneous (R d : ℕ) (F : MvPolynomial (Fin 2) ℤ) (hF : F.IsHomogeneous d) :
    IsWeightedHomogeneous (extendedGraphWeight R d) (factorRelations F R (Sum.inl 0)) d := by
  simp only [factorRelations, Sum.elim_inl, Matrix.cons_val_zero]
  refine IsWeightedHomogeneous.sub ?_ ?_
  · simpa [extendedGraphWeight] using isWeightedHomogeneous_X ℤ (extendedGraphWeight R d) (Sum.inl 2 : FactorSystemVar R)
  · rw [rename_eq_aeval_X]
    refine WittHomogeneity.isWeightedHomogeneous_aeval2 hF fun i => ?_
    have hi : binaryVarEmbedding R i ≠ Sum.inl 2 := by fin_cases i <;> simp [binaryVarEmbedding, Fin.ext_iff]
    simpa [extendedGraphWeight, hi] using isWeightedHomogeneous_X ℤ (extendedGraphWeight R d) (binaryVarEmbedding R i)

theorem graph_substitution_X_exactWeight (n R d : ℕ) (F : MvPolynomial (Fin 2) ℤ) (hF : F.IsHomogeneous d)
    (v : CoordIndex (fun _ : Option (Fin 3) => n)) :
    substitutionHom p n R F (X v) ∈ exactWeight p (fun _ : FactorSystemVar R =>
        n) (PrimeCoordinates.PrimeFieldClosure p) (fun l => (extendedGraphWeight R d l : ℝ))
      (degreeWeights d v.1.1 * coordWeight p v) := by
  obtain ⟨⟨l, j⟩, hj⟩ := v
  cases l with
  | none =>
    have h := witt_aeval_coeff_exact_weight p (FactorSystemVar R) (extendedGraphWeight R d) n d j (factorRelations F R (Sum.inl 0))
      (graph_relation_weightedHomogeneous R d F hF) hj
    have e : degreeWeights d (none : Option (Fin 3)) * coordWeight p (dep := fun _ : Option (Fin 3) => n) ⟨(none, j), hj⟩ =
        (d : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by
      simp only [degreeWeights, coordWeight]
      simp
      ring
    have hx : substitutionHom p n R F (X ⟨(none, j), hj⟩) = (wittFactorRelations p n R F (Sum.inl 0)).coeff j := by
      exact aeval_X _ _
    rw [e, hx]
    exact h
  | some i =>
    have e : degreeWeights d (some i) * coordWeight p (dep := fun _ : Option (Fin 3) => n) ⟨(some i, j), hj⟩ =
        (extendedGraphWeight R d (baseCoordIndex R i) : ℝ) *
          coordWeight p (dep := fun _ : FactorSystemVar R => n) ⟨(baseCoordIndex R i, j), hj⟩ := by
      have hw : degreeWeights d (some i) = (extendedGraphWeight R d (baseCoordIndex R i) : ℝ) := by
        fin_cases i <;> simp [degreeWeights, extendedGraphWeight, baseCoordIndex, Fin.ext_iff]
      rw [hw]
      rfl
    have hx : substitutionHom p n R F (X ⟨(some i, j), hj⟩) =
        X (R := PrimeCoordinates.PrimeFieldClosure p) (σ := CoordIndex (fun _ : FactorSystemVar R =>
            n)) ⟨(baseCoordIndex R i, j), hj⟩ := by
      exact aeval_X _ _
    rw [e, hx]
    exact X_mem_exact_weight p (K := PrimeCoordinates.PrimeFieldClosure p) (fun l => (extendedGraphWeight R d l : ℝ))
      (dep := fun _ : FactorSystemVar R => n) ⟨(baseCoordIndex R i, j), hj⟩

theorem graph_substitution_comp_binary_rename (n R : ℕ) (F : MvPolynomial (Fin 2) ℤ) :
    (substitutionHom p n R F).comp (renameBinaryToExtended p n) = renameBinaryToFactorSystem p n R := by
  apply MvPolynomial.algHom_ext
  intro v
  rw [AlgHom.comp_apply]
  erw [rename_X, rename_X, aeval_X] <;> rfl

theorem witt_map_aeval_int2 {σ S S' : Type} [CommRing S] [CommRing S'] (g : S →+* S') (x : σ → WittVector p S)
    (G : MvPolynomial σ ℤ) : WittVector.map g (aeval x G) = aeval (fun i => WittVector.map g (x i)) G := by
  induction G using MvPolynomial.induction_on <;> simp_all

end

section
variable (p : ℕ) [Fact p.Prime]

theorem witt_map_binary_rename (n R : ℕ) (i : Fin 2) :
    WittVector.map (renameBinaryToFactorSystem p n R).toRingHom (wittVariables p (binaryDepth n)
        (PrimeCoordinates.PrimeFieldClosure p) i) =
      wittVariables p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p) (binaryVarEmbedding R i) := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff]
  by_cases h : j < n
  · rw [witt_variables_coeff_of_lt2 p (binaryDepth n) _ i h, witt_variables_coeff_of_lt2 p (fun _ : FactorSystemVar R =>
      n) _ (binaryVarEmbedding R i) h]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact rename_X (R := PrimeCoordinates.PrimeFieldClosure p) _ _
  · rw [wittVariables_coeff_of_not_lt p (binaryDepth n) _ i h,
      wittVariables_coeff_of_not_lt p (fun _ : FactorSystemVar R => n) _ (binaryVarEmbedding R i) h, map_zero]

theorem witt_map_graph_value_variable (n R : ℕ) (F : MvPolynomial (Fin 2) ℤ) :
    WittVector.map (substitutionHom p n R F).toRingHom (wittVariables p (fun _ : Option (Fin 3) =>
        n) (PrimeCoordinates.PrimeFieldClosure p) (some 2)) =
      wittVariables p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p) (Sum.inl 2) := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff]
  by_cases h : j < n
  · rw [witt_variables_coeff_of_lt2 p (fun _ : Option (Fin 3) => n) _ (some 2) h,
      witt_variables_coeff_of_lt2 p (fun _ : FactorSystemVar R => n) _ (Sum.inl 2) h]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact aeval_X _ _
  · rw [wittVariables_coeff_of_not_lt p (fun _ : Option (Fin 3) => n) _ (some 2) h,
      wittVariables_coeff_of_not_lt p (fun _ : FactorSystemVar R => n) _ (Sum.inl 2) h, map_zero]

theorem graph_substitution_difference_coeff (n R : ℕ) (F : MvPolynomial (Fin 2) ℤ) {j : ℕ} (hj : j < n) :
    substitutionHom p n R F ((wittValueDifference p n).coeff j) = renameBinaryToFactorSystem p n R
        ((binaryFormWittEval p n F).coeff j) := by
  set U := wittVariables p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p)
  have hg : WittVector.truncate n (WittVector.map (substitutionHom p n R F).toRingHom
      (wittVariables p (fun _ : Option (Fin 3) => n) (PrimeCoordinates.PrimeFieldClosure p) none)) =
      WittVector.truncate n (wittFactorRelations p n R F (Sum.inl 0)) := by
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff,
      witt_variables_coeff_of_lt2 p (fun _ : Option (Fin 3) => n) _ none i.2]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact aeval_X _ _
  have hrel : wittFactorRelations p n R F (Sum.inl 0) = U (Sum.inl 2) - aeval (fun i => U (binaryVarEmbedding R i)) F := by
    simp only [wittFactorRelations, factorRelations, Sum.elim_inl, Matrix.cons_val_zero, map_sub, aeval_X, aeval_rename]
    rfl
  have hEvalEq6 : WittVector.map (renameBinaryToFactorSystem p n R).toRingHom (binaryFormWittEval p n F) =
      aeval (fun i => U (binaryVarEmbedding R i)) F := by
    rw [binaryFormWittEval, witt_map_aeval_int2]
    simp only [witt_map_binary_rename, U]
  calc substitutionHom p n R F ((wittValueDifference p n).coeff j)
      = (WittVector.map (substitutionHom p n R F).toRingHom (wittValueDifference p n)).coeff j :=
        (WittVector.map_coeff _ _ _).symm
    _ = (WittVector.truncate n (WittVector.map (substitutionHom p n R F).toRingHom (wittValueDifference p n))).coeff ⟨j, hj⟩ :=
        by rw [WittVector.coeff_truncate]
    _ = (WittVector.truncate n (U (Sum.inl 2) - wittFactorRelations p n R F (Sum.inl 0))).coeff ⟨j, hj⟩ := by
        rw [wittValueDifference, map_sub, map_sub, map_sub, hg, witt_map_graph_value_variable]
    _ = (U (Sum.inl 2) - wittFactorRelations p n R F (Sum.inl 0)).coeff j := by
        rw [WittVector.coeff_truncate]
    _ = renameBinaryToFactorSystem p n R ((binaryFormWittEval p n F).coeff j) := by
        rw [hrel, sub_sub_cancel, ← hEvalEq6, WittVector.map_coeff]
        rfl

end

section
variable (p : ℕ) [Fact p.Prime]

theorem difference_coeff_mem_exactWeight (n : ℕ) {j : ℕ} (hj : j < n) :
    (wittValueDifference p n).coeff j ∈
      exactWeight p (fun _ : Option (Fin 3) => n) (PrimeCoordinates.PrimeFieldClosure p) fiberWeights ((p :
          ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  have h1 : IsWeightedHomogeneous differenceSlotWeight (X (some 2) : MvPolynomial (Option (Fin 3)) ℤ) 1 := by
    simpa [differenceSlotWeight] using isWeightedHomogeneous_X ℤ differenceSlotWeight (some 2 : Option (Fin 3))
  have h2 : IsWeightedHomogeneous differenceSlotWeight (X none : MvPolynomial (Option (Fin 3)) ℤ) 1 := by
    simpa [differenceSlotWeight] using isWeightedHomogeneous_X ℤ differenceSlotWeight (none : Option (Fin 3))
  have h := witt_aeval_coeff_exact_weight p (Option (Fin 3)) differenceSlotWeight n 1 j _ (h1.sub h2) hj
  have e1 : aeval (wittVariables p (fun _ : Option (Fin 3) => n) (PrimeCoordinates.PrimeFieldClosure p))
      (X (some 2) - X none : MvPolynomial (Option (Fin 3)) ℤ) = wittValueDifference p n := by
    simp [wittValueDifference]
  have e2 : (fun l => (differenceSlotWeight l : ℝ)) = fiberWeights := by
    funext l
    simp only [differenceSlotWeight, fiberWeights]
    split_ifs <;> simp
  rw [e1, e2, Nat.cast_one, one_mul] at h
  exact h

theorem nonempty_lift_int (n R t : ℕ) (F : MvPolynomial (Fin 2) ℤ) {B : CoordPolynomial
    (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n)}
    (hB : B ∈ weightIdeal2 p (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n) n (binaryFormWittEval p n F) t) :
    ∃ Q ∈ weightAtLeast p (fun _ : Option (Fin 3) => n) (PrimeCoordinates.PrimeFieldClosure p) fiberWeights t,
      substitutionHom p n R F Q = renameBinaryToFactorSystem p n R B := by
  have hnn : ∀ l, 0 ≤ fiberWeights l := fun l => by
    simp only [fiberWeights]
    split_ifs <;> norm_num
  induction hB using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨quadRelation, hPairAux3, rfl⟩ := hx
    refine ⟨ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Unit => n) (fun _ => wittValueDifference p n) quadRelation, ?_, ?_⟩
    · rw [quadRelation.as_sum, map_sum]
      refine Submodule.sum_mem _ fun a ha => ?_
      have hm := map_monomial_mem_exactWeight p (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Unit =>
          n) (fun _ => wittValueDifference p n))
        (ω := 1) (ω' := fiberWeights) (fun v => by
          have e : ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Unit => n) (fun _ => wittValueDifference p n) (X v) =
              (wittValueDifference p n).coeff v.1.2 := aeval_X _ _
          rw [e]
          simpa [coordWeight] using difference_coeff_mem_exactWeight p n v.2) a (quadRelation.coeff a)
      rw [mem_weightedDegGeOne]
      intro b hb
      rw [mem_exactWeight_iff.1 hm b hb]
      exact mem_weightedDegGeOne.1 hPairAux3 a ha
    · have hc : (substitutionHom p n R F).comp (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Unit =>
        n) (fun _ => wittValueDifference p n)) =
          (renameBinaryToFactorSystem p n R).comp (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Unit =>
              n) (fun _ => binaryFormWittEval p n F)) := by
        apply MvPolynomial.algHom_ext
        intro v
        rw [AlgHom.comp_apply, AlgHom.comp_apply]
        erw [aeval_X, aeval_X]
        exact graph_substitution_difference_coeff p n R F v.2
      exact AlgHom.congr_fun hc quadRelation
  | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨Q, hQ, hQx⟩ := hx
    obtain ⟨Q', hQ', hQLe8⟩ := hy
    exact ⟨Q + Q', add_mem hQ hQ', by rw [map_add, map_add, hQx, hQLe8]⟩
  | smul c x _ hx =>
    obtain ⟨Q, hQ, hQx⟩ := hx
    refine ⟨renameBinaryToExtended p n c * Q, ?_, ?_⟩
    · have h0 : renameBinaryToExtended p n c ∈ weightAtLeast p (fun _ : Option (Fin 3) =>
        n) (PrimeCoordinates.PrimeFieldClosure p) fiberWeights 0 :=
        mem_weightedDegGeOne.2 fun b _ => indexWeight_nonneg hnn b
      simpa using mul_mem_weight_ge h0 hQ
    · rw [map_mul, ← AlgHom.comp_apply, graph_substitution_comp_binary_rename, hQx, smul_eq_mul, map_mul]

end

theorem exists_homogeneous_witt_lift : LiftExistsStatement := by
  intro p _ n d t R F A E hF hA hApprox
  classical
  obtain ⟨Q, hQLe2, hQLeAux⟩ := nonempty_lift_int p n R t F hApprox
  set PolynomialNormalForm := ∑ a ∈ Q.support.filter (fun a => indexWeight p (degreeWeights d) a = E),
      monomial a (Q.coeff a) with hQEstimate2
  set scaleVal := ∑ a ∈ Q.support.filter (fun a => ¬ indexWeight p (degreeWeights d) a = E), monomial a (Q.coeff a) with hQReal
  have hsplit : Q = PolynomialNormalForm + scaleVal := by
    rw [hQEstimate2, hQReal, Finset.sum_filter_add_sum_filter_not]
    exact Q.as_sum
  have hgr := graph_substitution_X_exactWeight p n R d F hF
  have hsupp : ∀ (a : WittMultiIndex (fun _ : Option (Fin 3) => n)) (c : PrimeCoordinates.PrimeFieldClosure p),
      ∀ b ∈ (monomial a c : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Option (Fin 3) => n)).support, b = a :=
    fun a c b hb => Finset.mem_singleton.1 (support_monomial_subset hb)
  have hWeightE : PolynomialNormalForm ∈ exactWeight p (fun _ : Option (Fin 3) =>
      n) (PrimeCoordinates.PrimeFieldClosure p) (degreeWeights d) E := by
    rw [hQEstimate2]
    refine Submodule.sum_mem _ fun a ha => ?_
    rw [mem_exactWeight_iff]
    intro b hb
    rw [hsupp a _ b hb]
    exact (Finset.mem_filter.1 ha).2
  have hWeightMem8 : PolynomialNormalForm ∈ weightAtLeast p (fun _ : Option (Fin 3) =>
      n) (PrimeCoordinates.PrimeFieldClosure p) fiberWeights t := by
    rw [hQEstimate2]
    refine Submodule.sum_mem _ fun a ha => ?_
    rw [mem_weightedDegGeOne]
    intro b hb
    rw [hsupp a _ b hb]
    exact mem_weightedDegGeOne.1 hQLe2 a (Finset.mem_filter.1 ha).1
  refine ⟨PolynomialNormalForm, Submodule.mem_inf.2 ⟨hWeightE, hWeightMem8⟩, ?_⟩
  have hAuxBound3 : renameBinaryToFactorSystem p n R A ∈
      exactWeight p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p) (fun l =>
          (extendedGraphWeight R d l : ℝ)) E := by
    refine map_mem_exactWeight_of_X p (renameBinaryToFactorSystem p n R) (ω := 1) (fun v => ?_) hA
    obtain ⟨⟨i, j⟩, hj⟩ := v
    have hw : (extendedGraphWeight R d (binaryVarEmbedding R i) : ℝ) = 1 := by
      fin_cases i <;> simp [extendedGraphWeight, binaryVarEmbedding, Fin.ext_iff]
    have hx : renameBinaryToFactorSystem p n R (X ⟨(i, j), hj⟩) =
        X (R := PrimeCoordinates.PrimeFieldClosure p) (σ := CoordIndex (fun _ : FactorSystemVar R =>
            n)) ⟨(binaryVarEmbedding R i, j), hj⟩ :=
      rename_X (R := PrimeCoordinates.PrimeFieldClosure p) _ _
    have key := X_mem_exact_weight p (K := PrimeCoordinates.PrimeFieldClosure p) (fun l => (extendedGraphWeight R d l : ℝ))
      (dep := fun _ : FactorSystemVar R => n) ⟨(binaryVarEmbedding R i, j), hj⟩
    rw [hx]
    convert key using 2
    show (1 : Fin 2 → ℝ) i * _ = (extendedGraphWeight R d (binaryVarEmbedding R i) : ℝ) * _
    rw [hw]
    rfl
  have hMappedExactWeight : substitutionHom p n R F PolynomialNormalForm ∈
      exactWeight p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p) (fun l =>
          (extendedGraphWeight R d l : ℝ)) E :=
    map_mem_exactWeight_of_X p (substitutionHom p n R F) hgr hWeightE
  have hMappedSupport : substitutionHom p n R F scaleVal ∈ restrictSupport (PrimeCoordinates.PrimeFieldClosure p)
      {b | indexWeight p (fun l => (extendedGraphWeight R d l : ℝ)) b ≠ E} := by
    rw [hQReal, map_sum]
    refine Submodule.sum_mem _ fun a ha => ?_
    have h1 := map_monomial_mem_exactWeight p (substitutionHom p n R F) hgr a (Q.coeff a)
    rw [mem_restrictSupport_iff]
    intro b hb
    rw [Set.mem_setOf_eq, mem_exactWeight_iff.1 h1 b hb]
    exact (Finset.mem_filter.1 ha).2
  have hsum : substitutionHom p n R F PolynomialNormalForm + substitutionHom p n R F scaleVal = renameBinaryToFactorSystem p n R A := by
    rw [← map_add, ← hsplit, hQLeAux]
  have hDataZ : substitutionHom p n R F PolynomialNormalForm - renameBinaryToFactorSystem p n R A =
      -substitutionHom p n R F scaleVal := by
    rw [← hsum]
    ring
  have hOneLeZ := sub_mem hMappedExactWeight hAuxBound3
  have hZ2 : substitutionHom p n R F PolynomialNormalForm - renameBinaryToFactorSystem p n R A ∈ restrictSupport
      (PrimeCoordinates.PrimeFieldClosure p)
      {b | indexWeight p (fun l => (extendedGraphWeight R d l : ℝ)) b ≠ E} := by
    rw [hDataZ]
    exact neg_mem hMappedSupport
  have hZPos : substitutionHom p n R F PolynomialNormalForm - renameBinaryToFactorSystem p n R A = 0 := by
    ext b
    rw [MvPolynomial.coeff_zero]
    by_contra hNonzero
    have hb : b ∈ (substitutionHom p n R F PolynomialNormalForm - renameBinaryToFactorSystem p n R A).support :=
        mem_support_iff.2 hNonzero
    exact ((mem_restrictSupport_iff _).1 hZ2 (Finset.mem_coe.2 hb)) (mem_exactWeight_iff.1 hOneLeZ b hb)
  exact sub_eq_zero.1 hZPos

end ArithmeticCore.Roth2
