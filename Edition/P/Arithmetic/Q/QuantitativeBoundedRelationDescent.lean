/- Reading edition
Combines explicit integer and polynomial bounds with specialization and root lifting to
turn a bounded relation into a descent state with one fewer free coordinate.
-/

module
public import P.Arithmetic.I.IntegralBoundsAndDescentBasisChange
public import P.Arithmetic.B.BoundedShearAndLeadingCoefficient

@[expose] public section

namespace ArithmeticCore.UniformSelection.PolyNorms.QuantitativeMatrixDescent
open MvPolynomial IntermediateField

def constantCoeffExponent (b : ℕ) : ℕ := b + b * (b + 1)

def integralSizeExponent (b : ℕ) : ℕ := constantCoeffExponent b + b * constantCoeffExponent b + 1

def generatorSizeExponent (b : ℕ) : ℕ := (b * b + 1) * integralSizeExponent b + (b * b + 1) + 1

def scaledIntegralSizeBound (b : ℕ) : ℕ := constantCoeffExponent b * b + b + integralSizeExponent b

def relationHeightExponent (b : ℕ) : ℕ :=
  b * (b * b * (scaledIntegralSizeBound b + generatorSizeExponent b) + b * b) + 3 * b + (constantCoeffExponent b * b + b)

theorem stage_le_bound (b : ℕ) : constantCoeffExponent b ≤ integralSizeExponent b :=
  (Nat.le_add_right (constantCoeffExponent b) (b * constantCoeffExponent b)).trans (Nat.le_succ _)

theorem succ_le_pow_of_two_le {X : ℕ} (hX : 2 ≤ X) : ∀ b : ℕ, b + 1 ≤ X ^ b
  | 0 => by simp
  | b + 1 => by
    have := succ_le_pow_of_two_le hX b
    rw [pow_succ]; nlinarith

theorem natAbs_sub_mul_le_pow {X b e : ℕ} {x y : ℤ} (hX : 2 ≤ X) (he : e ≤ b) (hx : x.natAbs ≤ X ^ b)
    (hy : y.natAbs ≤ X ^ b) : (x - e * y).natAbs ≤ X ^ (2 * b) := by
  have h1 : (x - e * y).natAbs ≤ x.natAbs + e * y.natAbs := by
    simpa [Int.natAbs_mul] using Int.natAbs_sub_le x (e * y)
  have h2 := Nat.mul_le_mul_right (X ^ b) (succ_le_pow_of_two_le hX b)
  have h3 := Nat.mul_le_mul he hy
  rw [two_mul, pow_add]
  nlinarith

theorem nat_abs_monomial_eval_bound {X b s : ℕ} {x : ℤ} {e : Fin s → ℕ} {y : Fin s → ℤ} (hX : 2 ≤ X) (hs : s ≤ b)
    (he : ∀ i, e i ≤ b) (hx : x.natAbs ≤ X ^ b) (hy : ∀ i, (y i).natAbs ≤ X ^ b) :
    (x + ∑ i, (e i : ℤ) * y i).natAbs ≤ X ^ (3 * b) := by
  have hy' : ∀ i, |y i| ≤ (X : ℤ) ^ b := fun i => by have := hy i; zify at this; exact this
  have hx' : |x| ≤ (X : ℤ) ^ b := by zify at hx; exact hx
  have hP : (b : ℤ) + 1 ≤ (X : ℤ) ^ b := by exact_mod_cast succ_le_pow_of_two_le hX b
  have hs' : (s : ℤ) ≤ b := by exact_mod_cast hs
  have hP0 : (0 : ℤ) ≤ (X : ℤ) ^ b := by positivity
  have hsum : |∑ i, (e i : ℤ) * y i| ≤ s * (b * (X : ℤ) ^ b) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ i ∈ Finset.univ, |(e i : ℤ) * y i| ≤ b * (X : ℤ) ^ b := fun i _ => by
      rw [abs_mul, Nat.abs_cast]
      exact mul_le_mul (by exact_mod_cast he i) (hy' i) (abs_nonneg _) (by positivity)
    refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
    simp
  zify
  have h3 : (X : ℤ) ^ (3 * b) = (X : ℤ) ^ b * (X : ℤ) ^ b * (X : ℤ) ^ b := by
    rw [show 3 * b = b + b + b by ring, pow_add, pow_add]
  rw [h3]
  have hsq : 1 + (b : ℤ) * b ≤ (X : ℤ) ^ b * (X : ℤ) ^ b := by nlinarith
  have hMulLe61 : (s : ℤ) * (b * (X : ℤ) ^ b) ≤ b * (b * (X : ℤ) ^ b) :=
    mul_le_mul_of_nonneg_right hs' (by positivity)
  calc |x + ∑ i, (e i : ℤ) * y i| ≤ |x| + |∑ i, (e i : ℤ) * y i| := abs_add_le _ _
    _ ≤ (X : ℤ) ^ b + b * (b * (X : ℤ) ^ b) := add_le_add hx' (hsum.trans hMulLe61)
    _ = (1 + (b : ℤ) * b) * (X : ℤ) ^ b := by ring
    _ ≤ (X : ℤ) ^ b * (X : ℤ) ^ b * (X : ℤ) ^ b := mul_le_mul_of_nonneg_right hsq hP0

theorem nat_abs_pow_mul_le_pow {X B m b' : ℕ} {h c : ℤ} (hX : 2 ≤ X) (hh : h.natAbs ≤ X ^ B)
    (hc : c.natAbs ≤ X ^ b') (hm : m ≤ b') : (h ^ m * c).natAbs ≤ X ^ (B * b' + b') := by
  rw [Int.natAbs_mul, Int.natAbs_pow, pow_add]
  refine Nat.mul_le_mul ((Nat.pow_le_pow_left hh m).trans ?_) hc
  rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ hm)

theorem nat_degree_integral_normalization_le {R : Type} [CommRing R] (p : Polynomial R) :
    (Polynomial.integralNormalization p).natDegree ≤ p.natDegree := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN => ?_
  rw [Polynomial.integralNormalization_coeff, ite_eq_right, Polynomial.coeff_eq_zero_of_natDegree_lt hN, zero_mul]
  intro h
  have := Polynomial.natDegree_eq_of_degree_eq_some h
  omega

theorem coeff_monic_sum {R : Type} [CommRing R] (n : ℕ) (z : ℕ → R) (j : ℕ) :
    (Polynomial.X ^ n + ∑ k ∈ Finset.range n, Polynomial.C (z k) * Polynomial.X ^ k).coeff j =
      if j = n then 1 else if j < n then z j else 0 := by
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  by_cases h1 : j = n <;> by_cases h2 : j < n <;> first | omega | simp [h1, h2, Finset.mem_range]

theorem specialization_map_eq {s : ℕ} (χ : IntegralFunctionRing s →+* ℂ) (t' : Fin s → ℚ)
    (hχ : χ.comp integralClosureInclusion = (algebraMap ℚ ℂ).comp (aeval t').toRingHom) (y : IntegralFunctionRing s) (v : ℚ)
    (hy : χ y = algebraMap ℚ ℂ v) : (minpoly (IntegerPolynomialRing s) y).eval₂ (aeval t').toRingHom v = 0 := by
  apply (algebraMap ℚ ℂ).injective
  rw [map_zero, Polynomial.hom_eval₂, ← hχ, ← hy, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def,
    minpoly.aeval, map_zero]

theorem height_bound_of_relation (hSC : SmallPolynomialProperties) (hIntegral59 : ComplexGrowthBoundProperties) (hExistsCharacter : ComplexSpecializationExists) (hInput35 : MonicRootGrowthBound)
    (hRLtL : PolynomialRootLifting) (hClosure23 : MinpolyAndComplementaryFactorBounds) {G : ℕ → ℕ} (hG : ∀ b, relationHeightExponent b ≤ G b) {X b s r d : ℕ}
    {a : Fin d → ℚ} (S : SumProductState X b (s + 1) r a) (hd : s + 1 + r = d) (hX : 2 ≤ X) (hdb : d ≤ b)
    (hrel : HasBoundedRelation X b S.leftCoordinateMap) : Nonempty (SumProductState X (G b) s (r + 1) a) := by
  obtain ⟨H, hRelSpec, hHs, hHeightBound⟩ := hrel
  have hb : 1 ≤ b := by omega
  have hMulLe61 : s + 1 ≤ b := by omega
  have hX1 : 1 ≤ X := by omega
  have hCoeffBound := hG b
  have hThreeLe : 3 * b ≤ G b := ((Nat.le_add_left (3 * b) _).trans (Nat.le_add_right _ _)).trans hCoeffBound
  have hMulAddLe : constantCoeffExponent b * b + b ≤ G b := (Nat.le_add_left _ _).trans hCoeffBound
  have hbound : ∀ β, β ≤ scaledIntegralSizeBound b + generatorSizeExponent b → (s + 1) * (b * b * β + b * b) ≤ G b := fun β hβ =>
    (Nat.mul_le_mul hMulLe61 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hβ) _)).trans
      (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans hCoeffBound)
  obtain ⟨e, h₀, he, hh₀, hlc⟩ := exists_bounded_shear_constant_lead H hRelSpec
  have heLe : ∀ i, e i ≤ b := fun i => (he i).trans hHs.1
  obtain ⟨hPolyBounds, hHeadCoeff⟩ := small_shear_and_degree_le hSC e H hX heLe hHs
  have hShearEq := eval_shear_sub_mul e H S.leftCoordinateMap
  rw [hHeightBound] at hShearEq
  set t' : Fin s → ℚ := fun i => S.leftCoordinateMap i.succ - e i * S.leftCoordinateMap 0 with ht'
  have hConstLe : h₀.natAbs ≤ X ^ constantCoeffExponent b := by
    have h := hPolyBounds.2 (shearMatrix e H).natDegree
    rw [Polynomial.coeff_natDegree, hlc] at h
    exact natAbs_le_of_constant_bound h
  have hD : 1 ≤ (shearMatrix e H).natDegree := by
    by_contra h0
    have hNatDegZero : (shearMatrix e H).natDegree = 0 := by omega
    have hc0 : (shearMatrix e H).coeff 0 = C h₀ := by rw [← hNatDegZero, Polynomial.coeff_natDegree, hlc]
    rw [Polynomial.eq_C_of_natDegree_eq_zero hNatDegZero, hc0, Polynomial.eval₂_C] at hShearEq
    simp at hShearEq
    exact hh₀ hShearEq
  obtain ⟨χ, hChiSpec⟩ := hExistsCharacter s fun i => algebraMap ℚ ℂ (t' i)
  have hχ : χ.comp integralClosureInclusion = (algebraMap ℚ ℂ).comp (aeval t').toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · exact RingHom.congr_fun (RingHom.ext_int ((χ.comp integralClosureInclusion).comp C)
        (((algebraMap ℚ ℂ).comp (aeval t').toRingHom).comp C)) c
    · simp [hChiSpec]
  have hChiEmbedEval : ∀ P : IntegerPolynomialRing s, χ (integralClosureInclusion P) = algebraMap ℚ ℂ (aeval t' P) := fun P => RingHom.congr_fun hχ P
  have hChiEmbedConst : ∀ c : ℤ, χ (integralClosureInclusion (C c)) = (c : ℂ) := fun c => by rw [hChiEmbedEval]; simp
  have hShearNe : shearMatrix e H ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hD; omega
  have hqm : ((Polynomial.integralNormalization (shearMatrix e H)).map integralClosureInclusion).Monic :=
    (Polynomial.monic_integralNormalization hShearNe).map _
  have hChiLeadingCoeff : (χ.comp integralClosureInclusion) (shearMatrix e H).leadingCoeff = (h₀ : ℂ) := by rw [hlc, RingHom.comp_apply, hChiEmbedConst]
  have hNormRoot : (((Polynomial.integralNormalization (shearMatrix e H)).map integralClosureInclusion).map χ).IsRoot
      ((h₀ : ℂ) * algebraMap ℚ ℂ (S.leftCoordinateMap 0)) := by
    rw [Polynomial.IsRoot.def, Polynomial.map_map, Polynomial.eval_map, ← hChiLeadingCoeff,
      Polynomial.integralNormalization_eval₂_leadingCoeff_mul hD, hχ, ← Polynomial.hom_eval₂, hShearEq, map_zero,
      mul_zero]
  obtain ⟨τ, hTauRoot, hTauSpec⟩ := hRLtL s _ χ _ hqm hNormRoot
  have hTauBound : HasComplexGrowthBound X (integralSizeExponent b) τ := by
    refine hInput35 X (constantCoeffExponent b + b * constantCoeffExponent b) s _ τ hX hqm (fun j => ?_) hTauRoot
    rw [Polynomial.coeff_map, Polynomial.integralNormalization_coeff]
    split_ifs
    · rw [map_one]; exact integral_size_mono hIntegral59 hX (integral_size_one hIntegral59 hX) (Nat.zero_le _)
    · rw [hlc, map_mul, map_pow]
      refine integral_size_mono hIntegral59 hX (integral_size_mul hIntegral59 hX (integral_size_of_small_poly hIntegral59 hX (hPolyBounds.2 j))
        (integral_size_pow hIntegral59 hX (integral_size_of_small_poly hIntegral59 hX (small_poly_C (σ := Fin s) hConstLe)) _)) ?_
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  have hMappedNormalizationDegree : (((Polynomial.integralNormalization (shearMatrix e H)).map integralClosureInclusion).map (IntegralFunctionRing s).val.toRingHom).natDegree
      ≤ b := le_trans (by apply Polynomial.natDegree_map_le) (le_trans (by apply Polynomial.natDegree_map_le)
        ((nat_degree_integral_normalization_le _).trans hHeadCoeff))
  have hValEq : ∀ y : IntegralFunctionRing s, (IntegralFunctionRing s).val.toRingHom y = (y : FunctionFieldAlgebraicClosure s) := fun _ => rfl
  obtain ⟨intermediateField, -, hExtension, hFieldSpec, hExtensionFamily⟩ := exists_finite_extension (⊥ : IntermediateField (RationalFunctionField4 s) (FunctionFieldAlgebraicClosure s)) b
    (τ : FunctionFieldAlgebraicClosure s) _ (hqm.map _) hMappedNormalizationDegree
    (fun j => by
      rw [Polynomial.coeff_map, Polynomial.coeff_map, hValEq, coe_int_poly_embed]
      exact IntermediateField.algebraMap_mem _ _)
    (Polynomial.IsRoot.map hTauRoot)
  rw [IntermediateField.finrank_bot, one_mul] at hExtensionFamily
  have hScaledBound : HasComplexGrowthBound X (scaledIntegralSizeBound b) (integralClosureInclusion (C (h₀ ^ (b - 1) * S.scale)) * τ) :=
    integral_size_mul hIntegral59 hX (integral_size_of_small_poly hIntegral59 hX (small_poly_C (nat_abs_pow_mul_le_pow hX hConstLe S.leadingBound.2 (by omega)))) hTauBound
  have hMemField : ((integralClosureInclusion (C (h₀ ^ (b - 1) * S.scale)) * τ : IntegralFunctionRing s) : FunctionFieldAlgebraicClosure s) ∈ intermediateField := by
    have hc : ((integralClosureInclusion (C (h₀ ^ (b - 1) * S.scale)) : IntegralFunctionRing s) : FunctionFieldAlgebraicClosure s) ∈ intermediateField := by
      rw [coe_int_poly_embed]; exact IntermediateField.algebraMap_mem _ _
    rw [MulMemClass.coe_mul]; exact mul_mem hc hExtension
  have hPowSplit : (h₀ : ℂ) ^ b = (h₀ : ℂ) ^ (b - 1) * h₀ := by rw [← pow_succ, Nat.sub_add_cancel hb]
  have hChiScaled : χ (integralClosureInclusion (C (h₀ ^ (b - 1) * S.scale)) * τ) =
      algebraMap ℚ ℂ ((h₀ : ℚ) ^ b * S.scale * S.leftCoordinateMap 0) := by
    rw [map_mul, hChiEmbedConst, hTauSpec, map_mul, map_mul, map_pow, map_intCast, map_intCast, hPowSplit]
    push_cast; ring
  have hExistsY : ∀ j : Fin r, ∃ y : IntegralFunctionRing s, HasComplexGrowthBound X (generatorSizeExponent b) y ∧
      (∃ E : IntermediateField (RationalFunctionField4 s) (FunctionFieldAlgebraicClosure s), (y : FunctionFieldAlgebraicClosure s) ∈ E ∧ FiniteDimensional (RationalFunctionField4 s) E ∧
        Module.finrank (RationalFunctionField4 s) E ≤ b * b) ∧
      χ y = algebraMap ℚ ℂ ((h₀ : ℚ) ^ b * S.scale * ∑ l, (S.left (Sum.inr j) l : ℚ) * a l) := by
    intro j
    obtain ⟨hMLe, hMs, hMAux⟩ := S.entries2 j
    generalize S.eqn j = M at hMLe hMs hMAux
    generalize ∑ l, (S.left (Sum.inr j) l : ℚ) * a l = u at hMAux ⊢
    have hEvalZero : M.eval₂ (aeval S.leftCoordinateMap).toRingHom (S.scale * u) = 0 := hMAux
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hMLe.coeff_natDegree, map_one, one_mul] at hEvalZero
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hEvalZero
    have hz : ∀ k : ℕ, ∃ z : IntegralFunctionRing s,
        HasComplexGrowthBound X ((b * (M.natDegree - k) + 1) * integralSizeExponent b + (b * (M.natDegree - k) + 1)) z ∧
        (z : FunctionFieldAlgebraicClosure s) ∈ (RationalFunctionField4 s)⟮(τ : FunctionFieldAlgebraicClosure s)⟯ ∧
        ∀ (χ' : IntegralFunctionRing s →+* ℂ) (c : ℂ), χ' τ = h₀ * c →
          χ' z = h₀ ^ (b * (M.natDegree - k)) * (shearMatrix e (M.coeff k)).eval₂ (χ'.comp integralClosureInclusion) c := by
      intro k
      obtain ⟨hCoeffBounds, hCoeffSpec⟩ := small_shear_and_degree_le hSC e (M.coeff k) hX heLe (hMs.2 k)
      refine integral_size_scaled_eval hIntegral59 hX _ (hCoeffBounds.mono hX1 le_rfl (stage_le_bound b)) ?_ h₀
        (hConstLe.trans (Nat.pow_le_pow_right hX1 (stage_le_bound b))) τ hTauBound
      rcases lt_or_ge k M.natDegree with hk | hk
      · exact hCoeffSpec.trans (Nat.le_mul_of_pos_right b (by omega))
      · rcases eq_or_lt_of_le hk with hk' | hk'
        · rw [← hk', hMLe.coeff_natDegree]; simp [shearMatrix]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk']; simp [shearMatrix]
    choose z hHEval2 hAlgebraic hChi2 using hz
    have hnb : M.natDegree ≤ b := hMs.1
    generalize M.natDegree = n at hEvalZero hHEval2 hChi2 hnb
    have hChiZ : ∀ k, χ (z k) = algebraMap ℚ ℂ ((h₀ : ℚ) ^ (b * (n - k)) * aeval S.leftCoordinateMap (M.coeff k)) := by
      intro k
      rw [hChi2 k χ _ hTauSpec, hχ, ← Polynomial.hom_eval₂, ht', eval_shear_sub_mul, map_mul, map_pow, map_intCast]
    have key : ((h₀ : ℚ) ^ b * S.scale * u) ^ n + ∑ k ∈ Finset.range n,
        (h₀ : ℚ) ^ (b * (n - k)) * aeval S.leftCoordinateMap (M.coeff k) * ((h₀ : ℚ) ^ b * S.scale * u) ^ k = 0 := by
      have e1 : ∀ k ∈ Finset.range n, (h₀ : ℚ) ^ (b * (n - k)) * aeval S.leftCoordinateMap (M.coeff k) *
          ((h₀ : ℚ) ^ b * S.scale * u) ^ k = (h₀ : ℚ) ^ (b * n) * (aeval S.leftCoordinateMap (M.coeff k) * (S.scale * u) ^ k) := by
        intro k hk
        have hk' : k ≤ n := (Finset.mem_range.mp hk).le
        have : (h₀ : ℚ) ^ (b * n) = (h₀ : ℚ) ^ (b * (n - k)) * (h₀ : ℚ) ^ (b * k) := by
          rw [← pow_add, ← mul_add, Nat.sub_add_cancel hk']
        rw [this]; ring
      have h2 : ((h₀ : ℚ) ^ b * S.scale * u) ^ n = (h₀ : ℚ) ^ (b * n) * (S.scale * u) ^ n := by ring
      rw [Finset.sum_congr rfl e1, ← Finset.mul_sum, h2, ← mul_add, add_comm, hEvalZero, mul_zero]
    set Q : Polynomial (IntegralFunctionRing s) := Polynomial.X ^ n + ∑ k ∈ Finset.range n, Polynomial.C (z k) * Polynomial.X ^ k
      with hQ
    have hQCoeff : ∀ j, Q.coeff j = if j = n then 1 else if j < n then z j else 0 := coeff_monic_sum n z
    have hQDeg : Q.natDegree ≤ n := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN => by
      rw [hQCoeff, ite_eq_right (by omega), ite_eq_right (by omega)]
    have hQMonic : Q.Monic := Polynomial.monic_of_natDegree_le_of_coeff_eq_one n hQDeg (by rw [hQCoeff, ite_eq_left rfl])
    have hQRoot : (Q.map χ).IsRoot (algebraMap ℚ ℂ ((h₀ : ℚ) ^ b * S.scale * u)) := by
      rw [Polynomial.IsRoot.def, Polynomial.eval_map, hQ]
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul,
        Polynomial.eval₂_C, hChiZ]
      rw [← map_zero (algebraMap ℚ ℂ), ← key]
      simp only [map_add, map_sum, map_mul, map_pow]
    obtain ⟨y, hYBound, hYSpec⟩ := hRLtL s Q χ _ hQMonic hQRoot
    refine ⟨y, ?_, ?_, hYSpec⟩
    · refine hInput35 X ((b * b + 1) * integralSizeExponent b + (b * b + 1)) s Q y hX hQMonic (fun k => ?_) hYBound
      rw [hQCoeff]
      split_ifs with h1 h2
      · exact integral_size_mono hIntegral59 hX (integral_size_one hIntegral59 hX) (Nat.zero_le _)
      · have hm : b * (n - k) ≤ b * b := Nat.mul_le_mul_left b (by omega)
        exact integral_size_mono hIntegral59 hX (hHEval2 k)
          (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.succ_le_succ hm)) (Nat.succ_le_succ hm))
      · exact integralSize_zero hIntegral59 hX _
    · have hle : (RationalFunctionField4 s)⟮(τ : FunctionFieldAlgebraicClosure s)⟯ ≤ intermediateField := IntermediateField.adjoin_simple_le_iff.mpr hExtension
      obtain ⟨E, -, hE9, hDeg19, hE⟩ := exists_finite_extension intermediateField n (y : FunctionFieldAlgebraicClosure s) (Q.map (IntegralFunctionRing s).val.toRingHom)
        (hQMonic.map _) (le_trans (by apply Polynomial.natDegree_map_le) hQDeg)
        (fun k => by
          rw [Polynomial.coeff_map, hQCoeff]
          split_ifs
          · rw [map_one]; exact one_mem _
          · rw [hValEq]; exact hle (hAlgebraic k)
          · rw [map_zero]; exact zero_mem _)
        (Polynomial.IsRoot.map hYBound)
      exact ⟨E, hE9, hDeg19, hE.trans (Nat.mul_le_mul hExtensionFamily hnb)⟩
  choose elems2 hEntryBound2 hSpec53 hEntryEval using hExistsY
  have hLeftEq : (fun j : Fin s => ∑ l, (((inverseShearMatrix3 (r := r) e * S.left) (Sum.inl j) l : ℤ) : ℚ) * a l) = t' := by
    funext j
    simp only [mul_shift_inl_apply, Int.cast_sub, Int.cast_mul, Int.cast_natCast, sub_mul, Finset.sum_sub_distrib,
      mul_assoc, ← Finset.mul_sum]
    rfl
  have hRowSumEq : ∑ l, (((inverseShearMatrix3 (r := r) e * S.left) (Sum.inr 0) l : ℤ) : ℚ) * a l = S.leftCoordinateMap 0 := by
    simp only [row_update_apply, Fin.cons_zero]; rfl
  have hInrSucc : ∀ j : Fin r, ∑ l, (((inverseShearMatrix3 (r := r) e * S.left) (Sum.inr j.succ) l : ℤ) : ℚ) * a l =
      ∑ l, (S.left (Sum.inr j) l : ℚ) * a l := fun j => by simp only [row_update_apply, Fin.cons_succ]
  refine ⟨{
    left := inverseShearMatrix3 (r := r) e * S.left
    right := S.right * basisMatrix (r := r) e
    inv := ⟨?_, ?_, ?_, ?_⟩
    scale := h₀ ^ b * S.scale
    leadingBound := ⟨mul_ne_zero (pow_ne_zero _ hh₀) S.leadingBound.1,
      (nat_abs_pow_mul_le_pow hX hConstLe S.leadingBound.2 le_rfl).trans (Nat.pow_le_pow_right hX1 hMulAddLe)⟩
    eqn := Fin.cons (minpoly (IntegerPolynomialRing s) (integralClosureInclusion (C (h₀ ^ (b - 1) * S.scale)) * τ)) fun j => minpoly (IntegerPolynomialRing s) (elems2 j)
    entries2 := fun i => ?_ }⟩
  · show inverseShearMatrix3 (r := r) e * S.left * (S.right * basisMatrix (r := r) e) = 1
    calc inverseShearMatrix3 (r := r) e * S.left * (S.right * basisMatrix (r := r) e) = inverseShearMatrix3 (r := r) e * (S.left * S.right) * basisMatrix (r := r) e := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [S.inv.1, Matrix.mul_one, matrix_mul_inverse_eq_one]
  · show S.right * basisMatrix (r := r) e * (inverseShearMatrix3 (r := r) e * S.left) = 1
    calc S.right * basisMatrix (r := r) e * (inverseShearMatrix3 (r := r) e * S.left) = S.right * (basisMatrix (r := r) e * inverseShearMatrix3 (r := r) e) * S.left := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [basis_matrix_mul_inverse, Matrix.mul_one, S.inv.2.1]
  · intro x l
    rcases x with i | j
    · rw [mul_shift_inl_apply]
      exact (natAbs_sub_mul_le_pow hX (heLe i) (S.inv.2.2.1 _ _) (S.inv.2.2.1 _ _)).trans
        (Nat.pow_le_pow_right hX1 (by omega))
    · rw [row_update_apply]
      exact (S.inv.2.2.1 _ _).trans (Nat.pow_le_pow_right hX1 (by omega))
  · intro l x
    rcases x with i | j
    · rw [column_update_succ]
      exact (S.inv.2.2.2 _ _).trans (Nat.pow_le_pow_right hX1 (by omega))
    · refine Fin.cases ?_ (fun j' => ?_) j
      · rw [column_update_zero]
        exact (nat_abs_monomial_eval_bound hX (by omega) heLe (S.inv.2.2.2 _ _) (fun _ => S.inv.2.2.2 _ _)).trans
          (Nat.pow_le_pow_right hX1 hThreeLe)
      · rw [mul_shift_inr_succ]
        exact (S.inv.2.2.2 _ _).trans (Nat.pow_le_pow_right hX1 (by omega))
  · refine Fin.cases ?_ (fun j => ?_) i
    · refine ⟨minpoly.monic (integralClosure.isIntegral _), ?_, ?_⟩
      · exact (@hClosure23 X (scaledIntegralSizeBound b) (b * b) s intermediateField hFieldSpec _ hMemField hX (hExtensionFamily.trans (Nat.le_mul_of_pos_left b hb))
          hScaledBound).1.mono hX1 le_rfl (hbound _ (Nat.le_add_right _ _))
      · simp only [Fin.cons_zero]
        rw [hLeftEq, hRowSumEq, show ((h₀ ^ b * S.scale : ℤ) : ℚ) * S.leftCoordinateMap 0 =
          (h₀ : ℚ) ^ b * S.scale * S.leftCoordinateMap 0 by push_cast; ring]
        exact specialization_map_eq χ t' hχ _ _ hChiScaled
    · refine ⟨minpoly.monic (integralClosure.isIntegral _), ?_, ?_⟩
      · obtain ⟨E, hE9, hDeg19, hE⟩ := hSpec53 j
        exact (@hClosure23 X (generatorSizeExponent b) (b * b) s E hDeg19 _ hE9 hX hE (hEntryBound2 j)).1.mono hX1 le_rfl
          (hbound _ (Nat.le_add_left _ _))
      · simp only [Fin.cons_succ]
        rw [hLeftEq, hInrSucc, show ((h₀ ^ b * S.scale : ℤ) : ℚ) * ∑ l, (S.left (Sum.inr j) l : ℚ) * a l =
          (h₀ : ℚ) ^ b * S.scale * ∑ l, (S.left (Sum.inr j) l : ℚ) * a l by push_cast; ring]
        exact specialization_map_eq χ t' hχ _ _ (hEntryEval j)

end ArithmeticCore.UniformSelection.PolyNorms.QuantitativeMatrixDescent

namespace ArithmeticCore.UniformSelection.PolyNorms
open QuantitativeMatrixDescent

theorem effective_bound_of_auxiliary_data : specializationFromInputs := by
  intro hSC hIntegral59 hExistsCharacter hInput35 _ hRLtL _ hClosure23
  exact ⟨relationHeightExponent, fun G _ hG X b s r d a S hd hX hdb hrel =>
    height_bound_of_relation hSC hIntegral59 hExistsCharacter hInput35 hRLtL hClosure23 hG S hd hX hdb hrel⟩

end ArithmeticCore.UniformSelection.PolyNorms
