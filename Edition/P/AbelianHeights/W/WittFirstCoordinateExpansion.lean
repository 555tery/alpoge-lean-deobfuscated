/- Reading edition
Computes the first Witt-vector coordinate of integer polynomials evaluated at Witt
variables, giving explicit addition and multiplication carry formulas and a
degree-controlled Frobenius-plus-derivative expansion proved by induction on monomials.
-/

module
public import P.AbelianHeights.W.WittChartCertificatesAndHeightBounds

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore

namespace WittChartReduction2

variable {ι : Type}

def zeroWittCoordIdx3 (l : ι) : CoordIndex (fun _ : ι => 2) := ⟨(l, 0), by norm_num⟩

def fiberCoordinate (l : ι) : CoordIndex (fun _ : ι => 2) := ⟨(l, 1), by norm_num⟩

def baseEmbedding2 (K : Type) [CommRing K] :
    MvPolynomial ι K →ₐ[K] CoordPolynomial K (fun _ : ι => 2) :=
  aeval fun l => X (zeroWittCoordIdx3 l)

def twoLevelEval (K : Type) [CommRing K] :
    MvPolynomial ι (MvPolynomial ι K) →+* CoordPolynomial K (fun _ : ι => 2) :=
  eval₂Hom (baseEmbedding2 K).toRingHom fun l => X (fiberCoordinate l)

def firstWittCoordMonomial (K : Type) [CommRing K] (m : ι →₀ ℕ) : CoordPolynomial K (fun _ : ι => 2) :=
  m.prod fun l e => X (fiberCoordinate l) ^ e

variable (p : ℕ) [Fact p.Prime]

theorem total_degree_map_le14 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (q : MvPolynomial ι R) : (map f q).totalDegree ≤ q.totalDegree :=
  Finset.sup_mono (support_map_subset _ _)

theorem mem_weight_at_most_mono9 {p : ℕ} [Fact p.Prime] {ι : Type} {K : Type} [CommRing K] {γ γ' : ℝ}
    {Q : CoordPolynomial K (fun _ : ι => 2)} (hQ : Q ∈ weightAtMost p (fun _ : ι => 2) K 1 γ) (h : γ ≤ γ') :
    Q ∈ weightAtMost p (fun _ : ι => 2) K 1 γ' :=
  mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hQ a ha).trans h

theorem baseEmbedding_eq_rename (K : Type) [CommRing K] (f : MvPolynomial ι K) :
    baseEmbedding2 K f = rename zeroWittCoordIdx3 f := by
  have h : baseEmbedding2 K = (rename zeroWittCoordIdx3 : MvPolynomial ι K →ₐ[K] _) :=
    algHom_ext fun l => by simp [baseEmbedding2]
  rw [h]

theorem baseCoordinate_injective :
    Function.Injective (zeroWittCoordIdx3 : ι → CoordIndex (fun _ : ι => 2)) := fun l l' h => by
  simpa [zeroWittCoordIdx3] using congrArg (fun v : CoordIndex (fun _ : ι => 2) => v.1.1) h

theorem baseEmbedding_mem_weight (K : Type) [CommRing K] (f : MvPolynomial ι K) :
    baseEmbedding2 K f ∈ weightAtMost p (fun _ : ι => 2) K 1 (f.totalDegree / p) := by
  classical
  rw [mem_weightAtMost_iff]
  intro a ha
  rw [baseEmbedding_eq_rename, support_rename_of_injective baseCoordinate_injective] at ha
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hdeg : indexWeight p 1 (Finsupp.mapDomain zeroWittCoordIdx3 b) = (b.degree : ℝ) / p := by
    simp only [indexWeight, Finsupp.weight_apply]
    rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by simp [add_smul])]
    simp only [zeroWittCoordIdx3, coordWeight, Pi.one_apply, one_mul, nsmul_eq_mul]
    rw [Finsupp.degree_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ => ?_
    field_simp
    ring
  rw [hdeg]
  gcongr
  exact_mod_cast le_totalDegree hb

theorem fiberCoordinate_mem_weight_one (K : Type) [CommRing K] (l : ι) :
    (X (fiberCoordinate l) : CoordPolynomial K (fun _ : ι => 2)) ∈ weightAtMost p (fun _ : ι => 2) K 1 1 := by
  rw [mem_weightAtMost_iff]
  intro a ha
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  classical
  rw [X, support_monomial] at ha
  split_ifs at ha with h
  · exact absurd ha (Finset.notMem_empty _)
  · rw [Finset.mem_singleton] at ha
    subst ha
    simp only [indexWeight, Finsupp.weight_apply]
    rw [Finsupp.sum_single_index (by simp)]
    simp [coordWeight, fiberCoordinate, hp0]

theorem one_mem_weight_at_most_zero19 (K : Type) [CommRing K] :
    (1 : CoordPolynomial K (fun _ : ι => 2)) ∈ weightAtMost p (fun _ : ι => 2) K 1 0 := by
  rw [mem_weightAtMost_iff]
  intro a ha
  classical
  rw [← C_1, support_C] at ha
  split_ifs at ha
  · exact absurd ha (Finset.notMem_empty _)
  · rw [Finset.mem_singleton] at ha
    subst ha
    simp [indexWeight]

theorem eisensteinMonomial_mem_weight (K : Type) [CommRing K] (m : ι →₀ ℕ) :
    firstWittCoordMonomial K m ∈ weightAtMost p (fun _ : ι => 2) K 1 m.degree := by
  classical
  have key : ∀ s : Finset ι, ∏ l ∈ s, (X (fiberCoordinate l) : CoordPolynomial K (fun _ : ι => 2)) ^ m l ∈
      weightAtMost p (fun _ : ι => 2) K 1 (∑ l ∈ s, (m l : ℝ)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using one_mem_weight_at_most_zero19 p K
    | insert l s hl ih =>
      rw [Finset.prod_insert hl, Finset.sum_insert hl]
      have h := pow_mem_weight_le (fiberCoordinate_mem_weight_one p K l) (m l)
      rw [mul_one] at h
      exact mul_mem_weightAtMost h ih
  have h := key m.support
  rw [Finsupp.degree_apply, Nat.cast_sum]
  exact h

theorem twoLevelEval_eq_sum (K : Type) [CommRing K] (Q : MvPolynomial ι (MvPolynomial ι K)) :
    twoLevelEval K Q = ∑ m ∈ Q.support, baseEmbedding2 K (Q.coeff m) * firstWittCoordMonomial K m := by
  rw [twoLevelEval, coe_eval₂Hom, eval₂_eq]
  rfl

variable [Fintype ι] [DecidableEq ι] (V : JacobianPresentation ι)

omit [Fintype ι] [DecidableEq ι] in
theorem aeval_pow_char {R : Type} [CommRing R] [CharP R p] (x : ι → R)
    (G : MvPolynomial ι ℤ) : aeval x G ^ p = aeval (fun l => x l ^ p) G := by
  induction G using MvPolynomial.induction_on with
  | C n =>
    rw [← frobenius_def]
    simp only [eq_intCast, map_intCast]
  | add f g hf hg => rw [map_add, map_add, add_pow_char, hf, hg]
  | mul_X f l hf => rw [map_mul, map_mul, mul_pow, hf, aeval_X, aeval_X]

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem baseEmbedding_map_int (K : Type) [CommRing K] (G : MvPolynomial ι ℤ) :
    baseEmbedding2 K (map (Int.castRingHom K) G) = aeval (fun l => X (zeroWittCoordIdx3 l)) G := by
  rw [baseEmbedding2, ← algebraMap_int_eq, aeval_map_algebraMap]

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem witt_variables_coeff_zero10 (K : Type) [CommRing K] (l : ι) :
    (wittVariables p (fun _ : ι => 2) K l).coeff 0 = X (zeroWittCoordIdx3 l) := by
  simp [wittVariables, zeroWittCoordIdx3]

omit [Fintype ι] in
theorem frobeniusDelta_eq_pow :
    V.frobeniusDelta p = baseEmbedding2 (PrimeCoordinates.PrimeFieldClosure p) (map (Int.castRingHom _) V.Δ) ^ p := by
  have hPowBound8 := aeval_pow_char p (R := CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2))
    (fun l => X (zeroWittCoordIdx3 l)) V.Δ
  rw [baseEmbedding_map_int]
  refine Eq.trans ?_ hPowBound8.symm
  rw [JacobianPresentation.frobeniusDelta, wittFrobeniusSubstitution, ← algebraMap_int_eq, aeval_map_algebraMap]
  simp only [witt_variables_coeff_zero10, Nat.add_one_sub_one, pow_one]
  rfl

omit [Fintype ι] in
theorem differenceChartEquations_coeff_zero (i : V.dependent) :
    (V.differenceChartEquations p i).coeff 0 =
      baseEmbedding2 (PrimeCoordinates.PrimeFieldClosure p) (map (Int.castRingHom _) (V.eqn i)) := by
  rw [baseEmbedding_map_int, JacobianPresentation.differenceChartEquations, ← WittVector.constantCoeff_apply, map_aeval,
    coe_eval₂Hom, aeval_def]
  congr 1
  exact RingHom.ext_int _ _

def wittAddCarry2 : MvPolynomial (Fin 2) ℤ :=
  aeval (fun v : Fin 2 × ℕ => if v.2 = 0 then (X v.1 : MvPolynomial (Fin 2) ℤ) else 0)
    (WittVector.wittAdd p 1)

theorem prime_cast_mv_polynomial_ne_zero3 (τ : Type) : (p : MvPolynomial τ ℤ) ≠ 0 := by
  rw [← map_natCast (C : ℤ →+* MvPolynomial τ ℤ) p]
  exact (map_ne_zero_iff _ (C_injective τ ℤ)).mpr
    (by exact_mod_cast (Fact.out : p.Prime).ne_zero)

theorem p_mul_wittAdd_one :
    (p : MvPolynomial (Fin 2 × ℕ) ℤ) * WittVector.wittAdd p 1 =
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) +
        (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (1, 1) +
        (X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p +
        (X (1, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p -
        ((X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) + X (1, 0)) ^ p := by
  have h := wittStructureInt_prop p (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) 1
  simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right, rename_X,
    map_natCast] at h
  have h0 : wittStructureInt p (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) 0 = X (0, 0) + X (1, 0) :=
    WittVector.wittAdd_zero (p := p)
  change (p : MvPolynomial (Fin 2 × ℕ) ℤ) * wittStructureInt p (X 0 + X 1) 1 = _
  rw [h0] at h
  linear_combination h

theorem p_mul_wittAddCarry :
    (p : MvPolynomial (Fin 2) ℤ) * wittAddCarry2 p =
      (X 0 : MvPolynomial (Fin 2) ℤ) ^ p + (X 1 : MvPolynomial (Fin 2) ℤ) ^ p -
        ((X 0 : MvPolynomial (Fin 2) ℤ) + X 1) ^ p := by
  have h := congrArg
    (aeval (fun v : Fin 2 × ℕ => if v.2 = 0 then (X v.1 : MvPolynomial (Fin 2) ℤ) else 0))
    (p_mul_wittAdd_one p)
  simpa [wittAddCarry2] using h

theorem witt_add_one_eq3 :
    WittVector.wittAdd p 1 = (X (0, 1) : MvPolynomial (Fin 2 × ℕ) ℤ) + X (1, 1) +
      rename (fun i : Fin 2 => (i, (0 : ℕ))) (wittAddCarry2 p) := by
  apply mul_left_cancel₀ (prime_cast_mv_polynomial_ne_zero3 p _)
  have h1 := congrArg (rename (fun i : Fin 2 => (i, (0 : ℕ)))) (p_mul_wittAddCarry p)
  simp only [map_mul, map_natCast, map_add, map_sub, map_pow, rename_X] at h1
  rw [p_mul_wittAdd_one]
  linear_combination -h1

theorem p_mul_wittMul_one2 :
    (p : MvPolynomial (Fin 2 × ℕ) ℤ) * WittVector.wittMul p 1 =
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) *
        ((X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (1, 1) +
        (X (1, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (0, 1) +
        (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) * X (1, 1)) := by
  have h := wittStructureInt_prop p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) 1
  simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right, rename_X,
    map_natCast] at h
  have h0 : wittStructureInt p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) 0 = X (0, 0) * X (1, 0) :=
    WittVector.wittMul_zero (p := p)
  change (p : MvPolynomial (Fin 2 × ℕ) ℤ) * wittStructureInt p (X 0 * X 1) 1 = _
  rw [h0] at h
  linear_combination h

theorem witt_mul_one_eq3 :
    WittVector.wittMul p 1 = (X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (1, 1) +
      (X (1, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (0, 1) +
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) * X (1, 1) :=
  mul_left_cancel₀ (prime_cast_mv_polynomial_ne_zero3 p _) (p_mul_wittMul_one2 p)

theorem witt_add_coeff_one {R : Type} [CommRing R] (x y : WittVector p R) :
    (x + y).coeff 1 = x.coeff 1 + y.coeff 1 +
      eval₂Hom (Int.castRingHom R) ![x.coeff 0, y.coeff 0] (wittAddCarry2 p) := by
  rw [WittVector.add_coeff, witt_add_one_eq3]
  have hf : (Function.uncurry ![x.coeff, y.coeff] ∘ fun i : Fin 2 => (i, (0 : ℕ))) =
      ![x.coeff 0, y.coeff 0] := by
    funext i; fin_cases i <;> rfl
  simp only [WittVector.peval, map_add, aeval_X, aeval_rename, hf]
  rfl

theorem witt_mul_coeff_one_of_char_p4 {R : Type} [CommRing R] [CharP R p] (x y : WittVector p R) :
    (x * y).coeff 1 = x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 := by
  rw [WittVector.mul_coeff, witt_mul_one_eq3]
  simp [WittVector.peval, Function.uncurry]

theorem wittAddCarry_totalDegree_le : (wittAddCarry2 p).totalDegree ≤ p := by
  by_cases h0 : wittAddCarry2 p = 0
  · rw [h0, totalDegree_zero]; exact Nat.zero_le _
  have h := p_mul_wittAddCarry p
  have hC : (p : MvPolynomial (Fin 2) ℤ) = C (p : ℤ) := by simp
  rw [hC] at h
  have e : (C (p : ℤ) * wittAddCarry2 p).totalDegree = (wittAddCarry2 p).totalDegree := by
    rw [totalDegree_mul_of_isDomain (by
      rw [Ne, C_eq_zero]; exact_mod_cast (Fact.out : p.Prime).ne_zero) h0, totalDegree_C,
      zero_add]
  rw [← e, h]
  refine (totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
  · exact (totalDegree_pow _ _).trans (by rw [totalDegree_X]; simp)
  · exact (totalDegree_pow _ _).trans (by rw [totalDegree_X]; simp)
  · refine (totalDegree_pow _ _).trans ?_
    have := totalDegree_add (X 0 : MvPolynomial (Fin 2) ℤ) (X 1)
    rw [totalDegree_X, totalDegree_X] at this
    simpa using Nat.mul_le_mul_left p this

omit [Fintype ι] [DecidableEq ι] in
theorem total_degree_eval_hom_le_mul {σ K : Type} [CommRing K] (q : MvPolynomial σ ℤ)
    (v : σ → MvPolynomial ι K) (D : ℕ) (hWitness : ∀ s, (v s).totalDegree ≤ D) :
    (eval₂Hom (Int.castRingHom _) v q).totalDegree ≤ q.totalDegree * D := by
  classical
  conv_lhs => rw [q.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [coe_eval₂Hom, eval₂_monomial]
  refine (totalDegree_mul _ _).trans ?_
  have h1 : ((Int.castRingHom (MvPolynomial ι K)) (q.coeff m)).totalDegree = 0 := by
    rw [eq_intCast, ← map_intCast (C : K →+* MvPolynomial ι K), totalDegree_C]
  rw [h1, zero_add, Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ s ∈ m.support, (v s ^ m s).totalDegree ≤ ∑ s ∈ m.support, m s * D :=
        Finset.sum_le_sum fun s _ => (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hWitness s))
    _ = m.degree * D := by rw [← Finset.sum_mul]; rfl
    _ ≤ q.totalDegree * D := Nat.mul_le_mul_right _ (le_totalDegree hm)

omit [Fintype ι] [DecidableEq ι] in
theorem aeval_map_int_eq_eval2 {R : Type} [CommRing R] [Algebra (PrimeCoordinates.PrimeFieldClosure p) R]
    (g : ι → R) (f : MvPolynomial ι ℤ) :
    aeval g (map (Int.castRingHom (PrimeCoordinates.PrimeFieldClosure p)) f) = eval₂Hom (Int.castRingHom R) g f := by
  rw [aeval_def, eval₂_map, coe_eval₂Hom]
  congr 1
  exact RingHom.ext_int _ _

omit [Fintype ι] [DecidableEq ι] in
theorem frobeniusLift_map_int (f : MvPolynomial ι ℤ) :
    wittFrobeniusSubstitution p (fun _ : ι => 2) (PrimeCoordinates.PrimeFieldClosure p) (map (Int.castRingHom _) f) =
      baseEmbedding2 (PrimeCoordinates.PrimeFieldClosure p) (map (Int.castRingHom _) f) ^ p := by
  have hu : ∀ l : ι, (wittVariables p (fun _ : ι => 2) (PrimeCoordinates.PrimeFieldClosure p) l).coeff 0 ^ p ^ (2 - 1) =
      (X (zeroWittCoordIdx3 l) : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2)) ^ p := by
    intro l
    simp [wittVariables, WittVector.coeff_mk, zeroWittCoordIdx3]
  have hf : ∀ y : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2),
      y ^ p = frobenius (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2)) p y := fun y =>
    (frobenius_def _ _).symm
  rw [wittFrobeniusSubstitution, baseEmbedding2, aeval_map_int_eq_eval2, aeval_map_int_eq_eval2, hf, coe_eval₂Hom,
    coe_eval₂Hom, hom_eval₂]
  congr 1
  · exact RingHom.ext_int _ _
  · funext l; rw [hu l]; exact hf _

def firstCoeffControlled (D : ℕ) (G : MvPolynomial ι ℤ) : Prop :=
  (aeval (wittVariables p (fun _ : ι => 2) (PrimeCoordinates.PrimeFieldClosure p)) G).coeff 0 =
      baseEmbedding2 (PrimeCoordinates.PrimeFieldClosure p) (map (Int.castRingHom _) G) ∧
    (map (Int.castRingHom (PrimeCoordinates.PrimeFieldClosure p)) G).totalDegree ≤ D ∧
    ∃ h : MvPolynomial ι (PrimeCoordinates.PrimeFieldClosure p), h.totalDegree ≤ p * D ∧
      (aeval (wittVariables p (fun _ : ι => 2) (PrimeCoordinates.PrimeFieldClosure p)) G).coeff 1 =
        ∑ j : ι, wittFrobeniusSubstitution p (fun _ : ι => 2) (PrimeCoordinates.PrimeFieldClosure p) (map (Int.castRingHom _) (pderiv j G)) *
          X (fiberCoordinate j) + baseEmbedding2 (PrimeCoordinates.PrimeFieldClosure p) h

omit [DecidableEq ι] in
theorem firstCoeffControlled.mono {D D' : ℕ} {G : MvPolynomial ι ℤ} (hG : firstCoeffControlled p D G)
    (h : D ≤ D') : firstCoeffControlled p D' G := by
  obtain ⟨h0, hd, q, hq, h1⟩ := hG
  exact ⟨h0, hd.trans h, q, hq.trans (Nat.mul_le_mul_left _ h), h1⟩

omit [DecidableEq ι] in
theorem firstCoeffControlled_const (c : ℤ) : firstCoeffControlled p 0 (C c : MvPolynomial ι ℤ) := by
  have e : (aeval (wittVariables p (fun _ : ι => 2) (PrimeCoordinates.PrimeFieldClosure p)) (C c : MvPolynomial ι ℤ)) =
      WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2)))
        (c : WittVector p (PrimeCoordinates.PrimeFieldClosure p)) := by
    rw [aeval_C, map_intCast]; rfl
  refine ⟨?_, ?_, C ((c : WittVector p (PrimeCoordinates.PrimeFieldClosure p)).coeff 1), ?_, ?_⟩
  · rw [e, WittVector.map_coeff, map_C, baseEmbedding2, aeval_C]
    congr 1
    rw [← WittVector.constantCoeff_apply, map_intCast]
    simp
  · rw [map_C, totalDegree_C]
  · rw [totalDegree_C]; exact Nat.zero_le _
  · rw [e, WittVector.map_coeff, baseEmbedding2, aeval_C]
    simp

omit [DecidableEq ι] in
theorem firstCoeffControlled_X (l : ι) : firstCoeffControlled p 1 (X l) := by
  refine ⟨?_, ?_, 0, by simp, ?_⟩
  · simp [wittVariables, WittVector.coeff_mk, baseEmbedding2, zeroWittCoordIdx3]
  · rw [map_X]; exact (totalDegree_X _).le
  · rw [aeval_X, map_zero, add_zero, Finset.sum_eq_single l]
    · simp [wittVariables, WittVector.coeff_mk, fiberCoordinate]
    · intro j _ hj
      rw [pderiv_X_of_ne (Ne.symm hj)]
      simp
    · simp

omit [Fintype ι] [DecidableEq ι] in
theorem baseEmbedding_eval2 {σ : Type} (q : MvPolynomial σ ℤ)
    (v : σ → MvPolynomial ι (PrimeCoordinates.PrimeFieldClosure p)) :
    baseEmbedding2 (PrimeCoordinates.PrimeFieldClosure p) (eval₂Hom (Int.castRingHom _) v q) =
      eval₂Hom (Int.castRingHom _) (fun s => baseEmbedding2 (PrimeCoordinates.PrimeFieldClosure p) (v s)) q := by
  change (baseEmbedding2 (PrimeCoordinates.PrimeFieldClosure p)).toRingHom (eval₂ _ v q) = eval₂ _ _ q
  rw [hom_eval₂]
  congr 1
  exact RingHom.ext_int _ _

omit [DecidableEq ι] in
theorem firstCoeffControlled.add {D : ℕ} {G H : MvPolynomial ι ℤ} (hG : firstCoeffControlled p D G)
    (hH : firstCoeffControlled p D H) : firstCoeffControlled p D (G + H) := by
  obtain ⟨hGEq20, hGTotDeg, hQMajorant, hGBound14, hGMap⟩ := hG
  obtain ⟨hHEq6, hHTotDeg, hqLeH, hHBound8, hHMap2⟩ := hH
  have hWitness : (fun s => baseEmbedding2 (PrimeCoordinates.PrimeFieldClosure p)
      (![map (Int.castRingHom (PrimeCoordinates.PrimeFieldClosure p)) G, map (Int.castRingHom (PrimeCoordinates.PrimeFieldClosure p)) H] s)) =
      ![(aeval (wittVariables p (fun _ : ι => 2) (PrimeCoordinates.PrimeFieldClosure p)) G).coeff 0,
        (aeval (wittVariables p (fun _ : ι => 2) (PrimeCoordinates.PrimeFieldClosure p)) H).coeff 0] := by
    funext s; fin_cases s
    · exact hGEq20.symm
    · exact hHEq6.symm
  refine ⟨?_, ?_, hQMajorant + hqLeH + eval₂Hom (Int.castRingHom _)
    ![map (Int.castRingHom (PrimeCoordinates.PrimeFieldClosure p)) G, map (Int.castRingHom (PrimeCoordinates.PrimeFieldClosure p)) H]
    (wittAddCarry2 p), ?_, ?_⟩
  · rw [map_add, WittVector.add_coeff_zero, hGEq20, hHEq6, map_add, map_add]
  · rw [map_add]; exact (totalDegree_add _ _).trans (max_le hGTotDeg hHTotDeg)
  · refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans
      (max_le hGBound14 hHBound8)) ?_)
    refine (total_degree_eval_hom_le_mul _ _ D ?_).trans
      (Nat.mul_le_mul_right _ (wittAddCarry_totalDegree_le p))
    intro s; fin_cases s
    · exact hGTotDeg
    · exact hHTotDeg
  · rw [map_add, witt_add_coeff_one, hGMap, hHMap2, map_add, map_add, baseEmbedding_eval2, hWitness]
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    ring

omit [DecidableEq ι] in
theorem firstCoeffControlled.mul {D E : ℕ} {G H : MvPolynomial ι ℤ} (hG : firstCoeffControlled p D G)
    (hH : firstCoeffControlled p E H) : firstCoeffControlled p (D + E) (G * H) := by
  obtain ⟨hGEq20, hGTotDeg, hQMajorant, hGBound14, hGMap⟩ := hG
  obtain ⟨hHEq6, hHTotDeg, hqLeH, hHBound8, hHMap2⟩ := hH
  refine ⟨?_, ?_, map (Int.castRingHom (PrimeCoordinates.PrimeFieldClosure p)) G ^ p * hqLeH +
    map (Int.castRingHom (PrimeCoordinates.PrimeFieldClosure p)) H ^ p * hQMajorant, ?_, ?_⟩
  · rw [map_mul, WittVector.mul_coeff_zero, hGEq20, hHEq6, map_mul, map_mul]
  · rw [map_mul]; exact (totalDegree_mul _ _).trans (Nat.add_le_add hGTotDeg hHTotDeg)
  · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      have := (totalDegree_pow (map (Int.castRingHom (PrimeCoordinates.PrimeFieldClosure p)) G) p).trans
        (Nat.mul_le_mul_left p hGTotDeg)
      nlinarith
    · refine (totalDegree_mul _ _).trans ?_
      have := (totalDegree_pow (map (Int.castRingHom (PrimeCoordinates.PrimeFieldClosure p)) H) p).trans
        (Nat.mul_le_mul_left p hHTotDeg)
      nlinarith
  · rw [map_mul, witt_mul_coeff_one_of_char_p4, hGEq20, hHEq6, hGMap, hHMap2, ← frobeniusLift_map_int,
      ← frobeniusLift_map_int]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul,
      Finset.sum_add_distrib, frobeniusLift_map_int]
    simp only [Finset.mul_sum, mul_add]
    simp only [mul_assoc, map_pow]
    ring

omit [DecidableEq ι] in
theorem firstCoeffControlled_X_pow (l : ι) (e : ℕ) :
    firstCoeffControlled p e ((X l : MvPolynomial ι ℤ) ^ e) := by
  induction e with
  | zero => rw [pow_zero, ← C_1]; exact firstCoeffControlled_const p 1
  | succ e ih => rw [pow_succ]; exact ih.mul p (firstCoeffControlled_X p l)

omit [DecidableEq ι] in
theorem firstCoeffControlled_monomial (m : ι →₀ ℕ) (c : ℤ) :
    firstCoeffControlled p m.degree (monomial m c) := by
  classical
  rw [monomial_eq, Finsupp.prod]
  have hProdBound : ∀ s : Finset ι, firstCoeffControlled p (∑ l ∈ s, m l)
      (∏ l ∈ s, (X l : MvPolynomial ι ℤ) ^ m l) := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [Finset.prod_empty, Finset.sum_empty, ← C_1]; exact firstCoeffControlled_const p 1
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact (firstCoeffControlled_X_pow p a (m a)).mul p ih
  have := (firstCoeffControlled_const p c).mul p (hProdBound m.support)
  rw [zero_add] at this
  exact this

omit [DecidableEq ι] in
theorem firstCoeffControlled_totalDegree (G : MvPolynomial ι ℤ) :
    firstCoeffControlled p G.totalDegree G := by
  classical
  conv => enter [3]; rw [G.as_sum]
  have h0 := (firstCoeffControlled_const (ι := ι) p 0).mono p (Nat.zero_le G.totalDegree)
  rw [C_0] at h0
  exact Finset.sum_induction _ (firstCoeffControlled p G.totalDegree) (fun _ _ ha hb => ha.add p hb) h0
    fun m hm => (firstCoeffControlled_monomial p m _).mono p (le_totalDegree hm)

theorem differenceChartEquations_coeff_one (i : V.dependent) :
    ∃ h : MvPolynomial ι (PrimeCoordinates.PrimeFieldClosure p), h.totalDegree ≤ p * (V.eqn i).totalDegree ∧
      (V.differenceChartEquations p i).coeff 1 = ∑ j, wittFrobeniusSubstitution p (fun _ : ι => 2) (PrimeCoordinates.PrimeFieldClosure p)
        (map (Int.castRingHom _) (pderiv j (V.eqn i))) * X (fiberCoordinate j) +
        baseEmbedding2 (PrimeCoordinates.PrimeFieldClosure p) h := by
  obtain ⟨-, -, h, hh, he⟩ := firstCoeffControlled_totalDegree p (V.eqn i)
  exact ⟨h, hh, he⟩

end WittChartReduction2

end ArithmeticCore.AbelianHeights2
