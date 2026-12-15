/- Reading edition
Establishes weight bounds for Witt polynomial substitutions and products, defines a
low-weight expansion, and relates evaluation to a matrix pullback at a corrected Witt
family.
-/

module
public import P.Roth.W.WittHomogenizationAndSubstitutionSpecs
public import P.Roth.W.WittEvaluationWeightsAndRemainder
public import P.Roth.W.WittVectorApproxInverseProof
public import P.CoordinateModels.W.WittAdditionPullbackVariables

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore

variable {p : ℕ} [Fact p.Prime]
section DependencySection
variable {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem index_weight_eq_sum_support5 (ω : ι → ℝ) (a : WittMultiIndex dep) :
    indexWeight p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * coordWeight p v) := by
  rw [indexWeight, Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_congr rfl fun v _ => by rw [nsmul_eq_mul]

theorem one_mem_weight_at_most_zero13 (ω : ι → ℝ) : (1 : CoordPolynomial K dep) ∈ weightAtMost p dep K ω 0 := by
  simpa using pow_mem_weight_le (Submodule.zero_mem (weightAtMost p dep K ω 0)) 0

theorem mem_weight_at_most_mono7 {ω : ι → ℝ} {γ γ' : ℝ} (hγ : γ ≤ γ') {Q : CoordPolynomial K dep} (hQ : Q ∈ weightAtMost p dep K ω γ) :
    Q ∈ weightAtMost p dep K ω γ' :=
  mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hQ a ha).trans hγ

theorem prod_pow_mem_weight_at_most2 (ω : ι → ℝ) {σ : Type} (s : Finset σ) (f : σ → CoordPolynomial K dep) (e : σ → ℕ) (β : σ → ℝ)
    (h : ∀ v ∈ s, f v ∈ weightAtMost p dep K ω (β v)) : ∏ v ∈ s, f v ^ e v ∈ weightAtMost p dep K ω (∑ v ∈ s, e v * β v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_weight_at_most_zero13 (p := p) (K := K) (dep := dep) ω
  | insert v s hWitness ih =>
    rw [Finset.prod_insert hWitness, Finset.sum_insert hWitness]
    exact mul_mem_weightAtMost (pow_mem_weight_le (h v (Finset.mem_insert_self v s)) (e v))
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))

theorem ev_mem_weight_at_most_of_coeff {ι' : Type} {depPrime : ι' → ℕ} (ω : ι' → ℝ) (W : ι →
    ℝ) (z : CoordinateFamily p ι (CoordPolynomial K depPrime))
    (hz : ∀ l, ∀ j < dep l, (z l).coeff j ∈ weightAtMost p depPrime K ω (W l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (dep l))))
    {Q : CoordPolynomial K dep} {γ : ℝ} (hQ : Q ∈ weightAtMost p dep K W γ) : ev K dep z Q ∈ weightAtMost p depPrime K ω γ := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [ev, aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (mem_weight_at_most_mono7 ?_ (prod_pow_mem_weight_at_most2 ω a.support _ a
    (fun v => W v.1.1 * coordWeight p v) fun v _ => hz v.1.1 v.1.2 v.2))
  rw [← index_weight_eq_sum_support5]
  exact mem_weightAtMost_iff.1 hQ a ha

theorem ev_mem_weight_at_most_of_coeff_on_support {ι' : Type} {depPrime : ι' → ℕ} (ω : ι' → ℝ) (W : ι → ℝ) (S : Set ι)
    (z : CoordinateFamily p ι (CoordPolynomial K depPrime))
    (hz : ∀ l ∈ S, ∀ j < dep l, (z l).coeff j ∈ weightAtMost p depPrime K ω (W l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (dep l))))
    {Q : CoordPolynomial K dep} {γ : ℝ} (hQ : Q ∈ weightAtMost p dep K W γ) (hS : ∀ a ∈ Q.support, ∀ v ∈ a.support, v.1.1 ∈ S) :
    ev K dep z Q ∈ weightAtMost p depPrime K ω γ := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [ev, aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (mem_weight_at_most_mono7 ?_ (prod_pow_mem_weight_at_most2 ω a.support _ a
    (fun v => W v.1.1 * coordWeight p v) fun v hWitness => hz v.1.1 (hS a ha v hWitness) v.1.2 v.2))
  rw [← index_weight_eq_sum_support5]
  exact mem_weightAtMost_iff.1 hQ a ha

theorem index_weight_eq_mul_of_const_on_support (ω : ι → ℝ) (W : ℝ) (a : WittMultiIndex dep) (h : ∀ v ∈ a.support, ω v.1.1 = W) :
    indexWeight p ω a = W * indexWeight p 1 a := by
  rw [index_weight_eq_sum_support5, index_weight_eq_sum_support5, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v hWitness => by rw [h v hWitness, Pi.one_apply]; ring

theorem mem_weight_at_most_of_mem_exact_weight {ω : ι → ℝ} {γ : ℝ} {Q : CoordPolynomial K dep} (hQ :
    Q ∈ exactWeight p dep K ω γ) : Q ∈ weightAtMost p dep K ω γ :=
  mem_weightAtMost_iff.2 fun a ha => (mem_exactWeight_iff.1 hQ a ha).le

end DependencySection

section ParameterSection
variable (N q d t u : ℕ)

theorem kappa_thirteen_mul_kappa_twelve : approxDenominator N q d t * relationDegree N q d t =
    d * ((wittLength N q t + 1) * degreeProduct N q d t + relationDegree N q d t) := by
  unfold approxDenominator degreeProduct; ring

theorem one_le_kappa_thirteen {d : ℕ} (hd : 1 ≤ d) : 1 ≤ approxDenominator N q d t := by
  unfold approxDenominator
  simpa using Nat.mul_le_mul hd (Nat.le_add_left 1 ((wittLength N q t + 1) * N * (exponentScale N q t + logOffset2 N q)))

theorem four_add_four_mul_dim_le_kappa_twelve : 4 + 4 * d * N ≤ relationDegree N q d t := by
  have hs : 1 ≤ exponentScale N q t + logOffset2 N q := by unfold logOffset2; omega
  have hN : N ≤ N ^ 2 * (exponentScale N q t + logOffset2 N q) :=
    calc N ≤ N * N := Nat.le_mul_self N
      _ = N ^ 2 * 1 := by ring
      _ ≤ N ^ 2 * (exponentScale N q t + logOffset2 N q) := Nat.mul_le_mul_left _ hs
  have h2 := Nat.mul_le_mul_left d hN
  unfold relationDegree heightParam2
  nlinarith [Nat.zero_le ((4 * wittLength N q t + 1) * (wittLength N q t + 1) * (rankBound2 N t + 1))]

theorem stage_degree_le_evaluation_weight_bound : relationDegree N q d t * (approxDenominator N q d t + 1) +
    degreeProduct N q d t + 1 ≤ relationMultiplierWeightBound N q d t := by
  unfold relationMultiplierWeightBound
  set S := relationDegree N q d t * (approxDenominator N q d t + 1) + degreeProduct N q d t + maxExponent2 N q t + controlCount N q t + 4
  calc relationDegree N q d t * (approxDenominator N q d t + 1) + degreeProduct N q d t + 1 ≤ S := by omega
    _ ≤ S ^ 4 := Nat.le_self_pow (by norm_num) S

theorem depth_mul_degree_le_relation_bound : (wittLength N q t + 1) * degreeProduct N q d t ≤ totalSize N q d t u := by
  have key : ∀ S : ℕ, wittLength N q t + 1 ≤ S → degreeProduct N q d t ≤ S → (wittLength N q t + 1) * degreeProduct N q d t ≤ S ^ 8 :=
    fun S h1 h2 => calc (wittLength N q t + 1) * degreeProduct N q d t ≤ S * S := Nat.mul_le_mul h1 h2
      _ = S ^ 2 := (sq S).symm
      _ ≤ S ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  unfold totalSize
  exact key _ (by omega) (by omega)

theorem one_le_multi_index_relation_bound : 1 ≤ totalSize N q d t u := by
  unfold totalSize
  exact Nat.one_le_pow _ _ (by omega)

theorem stage_weight_bound_zero_div_dim {d : ℕ} (hd : 1 ≤ d) (h' : ℝ) :
    slotHeightSeq N q d t u h' 0 / d = (2 * heightParam2 N q d t * approxDenominator N q d t + heightParam2 N q d t +
        1) * relationDegree N q d t := by
  have : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  simp only [slotHeightSeq]
  field_simp
end ParameterSection

section DependencyBounds
variable {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem submodule_mul_mono_right {M M' M'' : Submodule K (CoordPolynomial K dep)} (h : M' ≤ M'') : M * M' ≤ M * M'' :=
  Submodule.mul_le.2 fun _ hm _ hn => Submodule.mul_mem_mul hm (h hn)

theorem mul_mem_mul_weight_at_most_add2 {M : Submodule K (CoordPolynomial K dep)} {x y : ℝ} {F G :
    CoordPolynomial K dep} (hF : F ∈ M * weightAtMost p dep K 1 x)
    (hG : G ∈ weightAtMost p dep K 1 y) : G * F ∈ M * weightAtMost p dep K 1 (x + y) := by
  refine Submodule.mul_induction_on hF (fun m hm r hr => ?_) (fun a b ha hb => ?_)
  · rw [show G * (m * r) = m * (r * G) by ring]
    exact Submodule.mul_mem_mul hm (mul_mem_weightAtMost hr hG)
  · rw [mul_add]; exact add_mem ha hb

theorem mem_mul_weight_at_most_mono3 {M : Submodule K (CoordPolynomial K dep)} {x y : ℝ} (hxy : x ≤ y) {F : CoordPolynomial K dep}
    (hF : F ∈ M * weightAtMost p dep K 1 x) : F ∈ M * weightAtMost p dep K 1 y :=
  submodule_mul_mono_right (fun _ h => mem_weight_at_most_mono7 hxy h) hF

theorem pow_sub_pow_mul_mem_mul_weight_at_most {M : Submodule K (CoordPolynomial K dep)} {x y F :
    CoordPolynomial K dep} {c c' : ℝ} (hc : 0 ≤ c)
    (hx : x ∈ weightAtMost p dep K 1 c) (hy : y ∈ weightAtMost p dep K 1 c) (hF : F ∈ weightAtMost p dep K 1 c') (h : x - y ∈ M) (T : ℕ) :
    (x ^ T - y ^ T) * F ∈ M * weightAtMost p dep K 1 ((T - 1 : ℝ) * c + c') := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp
  rw [← geom_sum₂_mul, mul_comm _ (x - y), mul_assoc]
  refine Submodule.mul_mem_mul h (mul_mem_weightAtMost (Submodule.sum_mem _ fun a ha => ?_) hF)
  have ha := Finset.mem_range.1 ha
  refine mem_weight_at_most_mono7 ?_ (mul_mem_weightAtMost (pow_mem_weight_le hx a) (pow_mem_weight_le hy (T - 1 - a)))
  have : ((a : ℕ) : ℝ) + ((T - 1 - a : ℕ) : ℝ) = (T - 1 : ℝ) := by
    rw [← Nat.cast_add, show a + (T - 1 - a) = T - 1 by omega, Nat.cast_sub (by omega), Nat.cast_one]
  nlinarith
end DependencyBounds

section objects
variable (p) (N q d t : ℕ)

abbrev PresentationWittPolynomial : Type := CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ :
    VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1

abbrev RelationWittPolynomial2 : Type := CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ :
    RelationIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1

def presentationZerothCoord (l : VariableIndex2 N q d (rankBound2 N t) × Fin d) : CoordIndex fun _ :
    VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1 :=
  ⟨(l, 0), Nat.succ_pos _⟩

def linearPresentationFamily (i ρ : Fin d) (a : Fin (N - 1) → WittVector p (PrimeCoordinates.PrimeFieldClosure p)) :
    CoordinateFamily p (Fin (N + 1)) (PresentationWittPolynomial p N q d t) :=
  Fin.cases (motive := fun _ => WittVector p (PresentationWittPolynomial p N q d t))
    (wittVariables p _ (PrimeCoordinates.PrimeFieldClosure p) (VariableIndex2.f670928 ρ, i)) fun k =>
      ∑ b, WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* PresentationWittPolynomial p N q d t) (a b) *
        wittVariables p _ (PrimeCoordinates.PrimeFieldClosure p) (VariableIndex2.n ρ k b, i)

def linearRelationCorrectionFamily (i ρ : Fin d) (a : Fin (N - 1) → WittVector p (PrimeCoordinates.PrimeFieldClosure p)) :
    CoordinateFamily p (Fin (N + 1)) (RelationWittPolynomial2 p N q d t) :=
  Fin.cases (motive := fun _ => WittVector p (RelationWittPolynomial2 p N q d t)) 0 fun k =>
    ∑ b, WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* RelationWittPolynomial2 p N q d t) (-a b) *
      wittVariables p _ (PrimeCoordinates.PrimeFieldClosure p) ((.inl (ρ, k, b) : RelationIndex2 N q d (rankBound2 N t)), i)

variable {R : Type} [CommRing R]

def inverseMatrixCofactorTransform (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p))) (B : Fin q →
    Matrix (Fin N) (Fin N) R)
    (i : Fin d) (f : Fin q) (P : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : Fin N => wittLength N q t + 1) :
    CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : Fin (N + 1) => wittLength N q t + 1 :=
  ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin N => wittLength N q t + 1) (cofactorFamily p
      (PrimeCoordinates.PrimeFieldClosure p) (wittLength N q t) N)
    (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin N => wittLength N q t + 1)
      (matrixWittFamily p (PrimeCoordinates.PrimeFieldClosure p) (wittLength N q t) N (inverseMappedMatrix p N q d σ B i f)) P)

def evaluatedLinearCorrectionFamily (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p))) (B : Fin q →
    Matrix (Fin N) (Fin N) R)
    (matrixIndex : Fin d → Fin q) (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N) (i ρ : Fin d)
    (a : Fin (N - 1) → WittVector p (PrimeCoordinates.PrimeFieldClosure p)) : CoordinateFamily p (Fin (N + 1))
        (PresentationWittPolynomial p N q d t) :=
  CoordinateFamily.map (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : RelationIndex2 N q d (rankBound2 N t) × Fin d =>
      wittLength N q t + 1)
    (specializedWittRelations p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (wittLength N q t +
        1))).toRingHom (linearRelationCorrectionFamily p N q d t i ρ a)

def linearCorrectionTaylorTerm (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p))) (B : Fin q →
    Matrix (Fin N) (Fin N) R)
    (matrixIndex : Fin d → Fin q) (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N) (i ρ : Fin d)
    (a : Fin (N - 1) → WittVector p (PrimeCoordinates.PrimeFieldClosure p)) (P : CoordPolynomial
        (PrimeCoordinates.PrimeFieldClosure p) fun _ : Fin N => wittLength N q t + 1) :
    PresentationWittPolynomial p N q d t :=
  ∑ I ∈ (wittAdditionPullback p _ (PrimeCoordinates.PrimeFieldClosure p) (inverseMatrixCofactorTransform p N q d t σ B i
      (matrixIndex ρ) P)).support with indexWeight p 1 I < 1,
    ev (PrimeCoordinates.PrimeFieldClosure p) _ (linearPresentationFamily p N q d t i ρ a)
        (D p (PrimeCoordinates.PrimeFieldClosure p) I (inverseMatrixCofactorTransform p N q d t σ B i
        (matrixIndex ρ) P)) *
      ev (PrimeCoordinates.PrimeFieldClosure p) _ (evaluatedLinearCorrectionFamily p N q d t σ B matrixIndex
          M M₀ shiftCoeff2 j₁ j₂ i ρ a) (monomial I 1)
end objects

section chain

theorem map_teichmuller_cofactor {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (n : ℕ) (y : WittVector p S) :
    WittVector.map f (teichmullerCofactor p n y) = teichmullerCofactor p n (WittVector.map f y) := by
  simp only [teichmullerCofactor, map_sum, map_mul, map_pow, map_neg, map_sub, WittVector.map_teichmuller,
    WittVector.map_coeff]

theorem truncate_teichmuller_cofactor_congr {S : Type} [CommRing S] {n k : ℕ} (hn : 0 < n) {y y' : WittVector p S}
    (h : WittVector.truncate n y = WittVector.truncate n y') :
    WittVector.truncate n (teichmullerCofactor p k y) = WittVector.truncate n (teichmullerCofactor p k y') := by
  have hc : y.coeff 0 = y'.coeff 0 := (AdditionPullback.truncate_eq_iff_coeff.1 h) 0 hn
  simp only [teichmullerCofactor, map_sum, map_mul, map_pow, map_neg, map_sub, h, hc]

theorem truncate_cofactor_mul_eq_teichmuller_pow {S : Type} [CommRing S] [CharP S p] (n : ℕ) (y : WittVector p S) :
    WittVector.truncate n (teichmullerCofactor p n y * y) = WittVector.truncate n (WittVector.teichmuller p (y.coeff 0 ^ n)) := by
  refine AdditionPullback.truncate_eq_iff_coeff.2 fun j hj => ?_
  rw [mul_comm (teichmullerCofactor p n y) y, map_pow]
  exact approx_inverse_spec p S n y j hj

theorem truncate_map_ev_witt_variables2 {K ι S : Type} [Field K] [CommRing S] [Algebra K S] (n : ℕ) (z : CoordinateFamily p ι S)
    (l : ι) : WittVector.truncate n (WittVector.map (ev K (fun _ : ι => n) z : CoordPolynomial K (fun _ : ι => n) →+* S)
      (wittVariables p (fun _ : ι => n) K l)) = WittVector.truncate n (z l) :=
  truncate_map_ev_genericWitt (dep := fun _ : ι => n) (K := K) z l

theorem map_ev_map_C5 {K ι S : Type} [Field K] [CommRing S] [Algebra K S] {dep : ι → ℕ} (z : CoordinateFamily p ι S)
    (c : WittVector p K) : WittVector.map (ev K dep z : CoordPolynomial K dep →+* S) (WittVector.map (C :
        K →+* CoordPolynomial K dep) c) =
      WittVector.map (algebraMap K S) c := by
  ext j
  rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
  exact (ev K dep z).commutes (c.coeff j)

theorem witt_variables_coeff_zero8 {K ι : Type} [Field K] (m : ℕ) (l : ι) :
    (wittVariables p (fun _ : ι => m + 1) K l).coeff 0 = X (⟨(l, 0), Nat.succ_pos m⟩ : CoordIndex fun _ : ι => m + 1) := by
  simp only [wittVariables, WittVector.coeff_mk, dif_pos (Nat.succ_pos m)]
  try rfl

theorem witt_relation_family_linear_entry {R : Type} [CommRing R] (N q d t : ℕ) (σ : Fin d →
    (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (matrixIndex : Fin d → Fin q) (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N) (i ρ : Fin d)
    (k : Fin N) (b : Fin (N - 1)) :
    specializedWittRelations p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (wittLength N q t + 1) ((.inl (ρ,
        k, b) : RelationIndex2 N q d (rankBound2 N t)), i) =
      wittVariables p _ (PrimeCoordinates.PrimeFieldClosure p) (VariableIndex2.n ρ k b,
          i) - wittVariables p _ (PrimeCoordinates.PrimeFieldClosure p) (VariableIndex2.f670928 ρ, i) *
        ∑ j, WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* PresentationWittPolynomial p N q d t)
            (σ i (B (matrixIndex ρ) k j)) *
          wittVariables p _ (PrimeCoordinates.PrimeFieldClosure p) (VariableIndex2.y b j, i) := by
  simp only [specializedWittRelations, presentationRelations, relationFamily2, linearForm5, eval₂_sub, eval₂_mul,
      eval₂_X, eval₂_sum, eval₂_C, RingHom.comp_apply]

end chain

section CoefficientSection
variable (N q d t : ℕ) {R : Type} [CommRing R]

theorem ev_eq_ev_corrected_inverse_transform (hF : InverseMatrixActionCancellation) (σ : Fin d →
    (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (matrixIndex : Fin d → Fin q) (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N) (i ρ : Fin d)
    (hDetAux4 : (σ i (B (matrixIndex ρ)).det).coeff 0 ≠ 0) (a : Fin (N - 1) → WittVector p (PrimeCoordinates.PrimeFieldClosure p))
    (P : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : Fin N => wittLength N q t + 1) (W : ℕ)
    (hW : ∀ (S : Type) [CommRing S] [Algebra (PrimeCoordinates.PrimeFieldClosure p) S] (z : CoordinateFamily p (Fin N) S) (x : S),
      ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin N => wittLength N q t + 1) (fun j => WittVector.teichmuller p x * z j) P =
        x ^ W * ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin N => wittLength N q t + 1) z P) :
    X (presentationZerothCoord N q d t (VariableIndex2.f670928 ρ, i)) ^ ((wittLength N q t + 1) * W) *
        ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin N => wittLength N q t + 1)
            (wittRowCombination p N q d t (wittLength N q t + 1) i a) P =
      ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin (N + 1) => wittLength N q t + 1)
        (linearPresentationFamily p N q d t i ρ a + evaluatedLinearCorrectionFamily p N q d t σ B matrixIndex
            M M₀ shiftCoeff2 j₁ j₂ i ρ a)
        (inverseMatrixCofactorTransform p N q d t σ B i (matrixIndex ρ) P) := by
  classical
  set z := linearPresentationFamily p N q d t i ρ a + evaluatedLinearCorrectionFamily p N q d t σ B matrixIndex
      M M₀ shiftCoeff2 j₁ j₂ i ρ a with hz
  set ε : WittVector p (PresentationWittPolynomial p N q d t) := wittVariables p _ (PrimeCoordinates.PrimeFieldClosure p)
      (VariableIndex2.f670928 ρ, i) with hε
  set x := wittRowCombination p N q d t (wittLength N q t + 1) i a with hx
  set mappedMatrix : Matrix (Fin N) (Fin N) (WittVector p (PrimeCoordinates.PrimeFieldClosure p)) :=
      (B (matrixIndex ρ)).map (σ i) with hBLe
  have hdet' : mappedMatrix.det.coeff 0 ≠ 0 := by
    rw [hBLe, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact hDetAux4
  set w : CoordinateFamily p (Fin N) (PresentationWittPolynomial p N q d t) := fun j =>
      teichmullerCofactor p (wittLength N q t + 1) ε * ε * x j with hw
  have hε0 : ε.coeff 0 = X (presentationZerothCoord N q d t (VariableIndex2.f670928 ρ, i)) :=
      witt_variables_coeff_zero8 (wittLength N q t) _
  have h1 : ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin N => (wittLength N q t + 1)) w P =
      X (presentationZerothCoord N q d t (VariableIndex2.f670928 ρ, i)) ^ ((wittLength N q t + 1) * W) *
      ev (PrimeCoordinates.PrimeFieldClosure p) _ x P := by
    have e1 : ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin N => (wittLength N q t + 1)) w =
        ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun j => WittVector.teichmuller p (X (presentationZerothCoord N q d t
            (VariableIndex2.f670928 ρ, i)) ^ (wittLength N q t + 1)) * x j) := by
      refine ev_eq_of_truncate_eq fun j => ?_
      show WittVector.truncate (wittLength N q t + 1) (teichmullerCofactor p (wittLength N q t + 1) ε * ε * x j) =
          WittVector.truncate (wittLength N q t + 1) (WittVector.teichmuller p _ * x j)
      rw [map_mul, truncate_cofactor_mul_eq_teichmuller_pow, hε0, ← map_mul]
    rw [e1, pow_mul]
    exact hW _ _ _
  have h2 := hF p (PrimeCoordinates.PrimeFieldClosure p) (wittLength N q t) N mappedMatrix hdet'
      (PresentationWittPolynomial p N q d t) w P
  have hZZero : z 0 = ε := by
    simp [hz, linearPresentationFamily, evaluatedLinearCorrectionFamily, linearRelationCorrectionFamily, CoordinateFamily.map, hε]
  have hSizeBound18 : ∀ k : Fin N, WittVector.truncate (wittLength N q t + 1) (z k.succ) = WittVector.truncate (wittLength N q t + 1)
      (∑ b, WittVector.map (C : (PrimeCoordinates.PrimeFieldClosure p) →+* PresentationWittPolynomial p N q d t) (a b) * (ε *
        ∑ j, WittVector.map (C : (PrimeCoordinates.PrimeFieldClosure p) →+* PresentationWittPolynomial p N q d t)
            (σ i (B (matrixIndex ρ) k j)) *
          wittVariables p _ (PrimeCoordinates.PrimeFieldClosure p) (VariableIndex2.y b j, i))) := by
    intro k
    have e2 : ∑ b, WittVector.map (C : (PrimeCoordinates.PrimeFieldClosure p) →+* PresentationWittPolynomial p N q d t) (a b) * (ε *
        ∑ j, WittVector.map (C : (PrimeCoordinates.PrimeFieldClosure p) →+* PresentationWittPolynomial p N q d t)
            (σ i (B (matrixIndex ρ) k j)) * wittVariables p _ (PrimeCoordinates.PrimeFieldClosure p)
            (VariableIndex2.y b j, i)) =
        ∑ b, WittVector.map (C : (PrimeCoordinates.PrimeFieldClosure p) →+* PresentationWittPolynomial p N q d t)
            (a b) * wittVariables p _ (PrimeCoordinates.PrimeFieldClosure p) (VariableIndex2.n ρ k b, i) +
        ∑ b, WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) (PresentationWittPolynomial p N q d t)) (-a b) *
          specializedWittRelations p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (wittLength N q t + 1) ((.inl (ρ,
              k, b) : RelationIndex2 N q d (rankBound2 N t)), i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [witt_relation_family_linear_entry, map_neg, MvPolynomial.algebraMap_eq]
      ring
    rw [e2]
    simp only [hz, Pi.add_apply, linearPresentationFamily, evaluatedLinearCorrectionFamily,
        linearRelationCorrectionFamily, CoordinateFamily.map, Fin.cases_succ, map_add, map_sum,
      map_mul, AlgHom.toRingHom_eq_coe, map_ev_map_C5, truncate_map_ev_witt_variables2]
  have h3 : ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin N => (wittLength N q t + 1))
      (CoordinateFamily.map (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin (N + 1) =>
      (wittLength N q t + 1)) z : (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : Fin (N + 1) =>
      wittLength N q t + 1) →+* PresentationWittPolynomial p N q d t)
      (cofactorFamily p (PrimeCoordinates.PrimeFieldClosure p) (wittLength N q t) N)) =
      ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun k => ∑ j, WittVector.map (algebraMap
          (PrimeCoordinates.PrimeFieldClosure p) (PresentationWittPolynomial p N q d t)) (mappedMatrix k j) * w j) := by
    refine ev_eq_of_truncate_eq fun k => ?_
    show WittVector.truncate (wittLength N q t + 1) (WittVector.map (ev (PrimeCoordinates.PrimeFieldClosure p)
        (fun _ : Fin (N + 1) => (wittLength N q t + 1)) z : (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ :
        Fin (N + 1) => wittLength N q t + 1) →+* PresentationWittPolynomial p N q d t)
      (teichmullerCofactor p (wittLength N q t + 1) (wittVariables p _ (PrimeCoordinates.PrimeFieldClosure p) 0) *
          wittVariables p _ (PrimeCoordinates.PrimeFieldClosure p) k.succ)) = _
    rw [map_mul, map_teichmuller_cofactor, map_mul, truncate_teichmuller_cofactor_congr (Nat.succ_pos _)
        (truncate_map_ev_witt_variables2 (wittLength N q t + 1) z 0),
      truncate_map_ev_witt_variables2 (wittLength N q t + 1) z k.succ, hZZero, hSizeBound18 k, ← map_mul]
    congr 1
    simp only [hw, hx, wittRowCombination, hBLe, Matrix.map_apply, MvPolynomial.algebraMap_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [inverseMatrixCofactorTransform, ev_map_eq, h3, show inverseMappedMatrix p N q d σ B i (matrixIndex ρ) =
      mappedMatrix⁻¹ from rfl, h2, h1]
end CoefficientSection

end ArithmeticCore.Roth2.Subspace2
