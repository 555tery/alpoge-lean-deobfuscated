/- Reading edition
Develops Witt weight-filtration, growth-iteration, section difference-power scaling, and
Frobenius-lift evaluation lemmas to combine effective hypotheses into a forward-step bound
for Witt section families.
-/

import P.ExplicitBounds.L.LaurentFramesAndWittEliminationConditions

section

noncomputable section
namespace ArithBounds.ProjectiveEstimates.OrderedLevels
open ArithmeticCore ArithmeticCore.V AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.V.Vojta
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

section Degrees
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

omit [Fact p.Prime] in
private theorem indexWeight_add3 (ω : ι → ℝ) (a b : WittMultiIndex dep) : indexWeight p ω (a + b) = indexWeight p ω a + indexWeight p ω b
    := by
  simp [indexWeight, map_add]

private theorem mem_weightAtMost_of_le2 {ω : ι → ℝ} {x y : ℝ} {Q : CoordPolynomial K dep} (hQ : Q ∈ weightAtMost p dep K ω x) (h : x
    ≤ y) :
    Q ∈ weightAtMost p dep K ω y :=
  mem_weightAtMost_iff.2 fun b hb => (mem_weightAtMost_iff.1 hQ b hb).trans h

private theorem mul_mem_weightAtMost2 {ω : ι → ℝ} {x y : ℝ} {P Q : CoordPolynomial K dep} (hP : P ∈ weightAtMost p dep K ω x)
    (hQ : Q ∈ weightAtMost p dep K ω y) : P * Q ∈ weightAtMost p dep K ω (x + y) := by
  classical
  rw [mem_weightAtMost_iff] at hP hQ ⊢
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.1 (support_mul P Q ha)
  rw [indexWeight_add3]
  exact add_le_add (hP b hb) (hQ c hc)

private theorem one_mem_weight_at_most_zero5 (ω : ι → ℝ) : (1 : CoordPolynomial K dep) ∈ weightAtMost p dep K ω 0 := by
  rw [mem_weightAtMost_iff]
  intro a ha
  rw [← C_1, C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  simp [indexWeight]

private theorem pow_mem_weight_at_most3 {ω : ι → ℝ} {x : ℝ} {P : CoordPolynomial K dep} (hP : P ∈ weightAtMost p dep K ω x) (k :
    ℕ) :
    P ^ k ∈ weightAtMost p dep K ω (k * x) := by
  induction k with
  | zero => simpa using one_mem_weight_at_most_zero5 ω
  | succ k ih =>
    rw [pow_succ]
    have h := mul_mem_weightAtMost2 ih hP
    rwa [show (k : ℝ) * x + x = ((k + 1 : ℕ) : ℝ) * x by push_cast; ring] at h

private theorem X_mem_weightAtMost (ω : ι → ℝ) (v : CoordIndex dep) : (X v : CoordPolynomial K dep) ∈ weightAtMost p dep K ω (ω v.1.1 *
    coordWeight p v) := by
  rw [mem_weightAtMost_iff]
  intro a ha
  have ha' : a ∈ (monomial (Finsupp.single v 1) (1 : K)).support := ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha')]
  simp [indexWeight, Finsupp.weight_apply, Finsupp.sum_single_index]

omit [Fact p.Prime] in
private theorem indexWeight_one_nonneg (a : WittMultiIndex dep) : 0 ≤ indexWeight p (1 : ι → ℝ) a := by
  unfold indexWeight
  rw [Finsupp.weight_apply]
  exact Finset.sum_nonneg fun v _ =>
    nsmul_nonneg (by simp only [Pi.one_apply, one_mul, coordWeight]; positivity) _

end Degrees

section Growth
variable {a : ℕ} {G : ℕ → ℕ}

private theorem add_two_sq_le_growth2 (hG : AdmissibleGrowth a G) (x : ℕ) : (x + 2) ^ 2 ≤ G x := by
  calc (x + 2) ^ 2 ≤ (a + x + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ (a + x + 2) ^ (a + 10) ^ 2 :=
      Nat.pow_le_pow_right (by omega) (le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 10 ≤
          a + 10) 2))
    _ = baseGrowth a x := rfl
    _ ≤ G x := hG.2 x

private theorem add_add_mul_le_growth (hG : AdmissibleGrowth a G) {u v z : ℕ} (hu : u ≤ z) (hWitness : v ≤ z) : u + v + u *
    v ≤ G z := by
  have := add_two_sq_le_growth2 hG z
  nlinarith [Nat.mul_le_mul hu hWitness]

private theorem iterate_le_iterate_of_le_of_le (hG : AdmissibleGrowth a G) {i j x y : ℕ} (hij : i ≤ j) (hxy : x ≤ y) :
    G^[i] x ≤ G^[j] y := by
  have hIterateLeSucc : ∀ k z, G^[k] z ≤ G^[k + 1] z := fun k z => by
    rw [Function.iterate_succ_apply']
    have := add_two_sq_le_growth2 hG (G^[k] z)
    nlinarith
  calc G^[i] x ≤ G^[i] y := (hG.1.iterate i) hxy
    _ ≤ G^[j] y := by
      induction hij with
      | refl => exact le_rfl
      | step _ ih => exact ih.trans (hIterateLeSucc _ _)

private theorem growth_le_succ_iterate (hG : AdmissibleGrowth a G) {i x y : ℕ} (h : x ≤ G^[i] y) : G x ≤ G^[i + 1] y
    := by
  rw [Function.iterate_succ_apply']
  exact hG.1 h

end Growth

section Points
variable {p : ℕ} [Fact p.Prime] {γ Φ : Type} {s : ℕ}

private theorem ideal_vanishing_witt_map {I : Ideal (MvPolynomial γ ℤ)} {c : γ → WittVector p (PrimeFieldClosure p)} (hc :
    vanishesOnIdeal I c)
    (S : Type) [CommRing S] [Algebra (PrimeFieldClosure p) S] :
    vanishesOnIdeal I fun g => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c g) := by
  intro f hf
  have h := congrArg (WittVector.map (algebraMap (PrimeFieldClosure p) S)) (hc f hf)
  rw [map_zero] at h
  rw [← h, MvPolynomial.aeval_def, MvPolynomial.aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

end Points

section IterateGrowth
variable {a : ℕ} {G : ℕ → ℕ}

private theorem fourth_pow_le_growth (hG : AdmissibleGrowth a G) (x : ℕ) : (a + x + 2) ^ 4 ≤ G x := by
  calc (a + x + 2) ^ 4 ≤ (a + x + 2) ^ (a + 10) ^ 2 :=
      Nat.pow_le_pow_right (by omega) (le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 10 ≤
          a + 10) 2))
    _ = baseGrowth a x := rfl
    _ ≤ G x := hG.2 x

private theorem le_iterate_of_le_iterate_of_index_le (hG : AdmissibleGrowth a G) {u i j x : ℕ} (h : u ≤ G^[i] x) (hij : i ≤ j) : u
    ≤ G^[j] x :=
  h.trans (iterate_le_iterate_of_le_of_le hG hij le_rfl)

private theorem add_le_iterate_succ (hG : AdmissibleGrowth a G) {u v i x : ℕ} (hu : u ≤ G^[i] x) (hWitness : v ≤ G^[i] x) :
    u + v ≤ G^[i + 1] x := by
  have := add_add_mul_le_growth hG hu hWitness
  rw [Function.iterate_succ_apply']
  omega

private theorem mul_le_iterate_succ4 (hG : AdmissibleGrowth a G) {u v i x : ℕ} (hu : u ≤ G^[i] x) (hWitness : v ≤ G^[i] x) :
    u * v ≤ G^[i + 1] x := by
  have := add_add_mul_le_growth hG hu hWitness
  rw [Function.iterate_succ_apply']
  omega

private theorem le_growth_iterate5 (hG : AdmissibleGrowth a G) (i x : ℕ) : x ≤ G^[i] x :=
  iterate_le_iterate_of_le_of_le hG (Nat.zero_le i) le_rfl

end IterateGrowth

section DegreeBounds3
variable {γ Φ : Type} {s : ℕ}

private theorem bounded_mono15 {σ : Type} {P : MvPolynomial σ ℤ} {g g' : ℕ} (h : g ≤ g') (hP :
    Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem univariateCoefficientBound_mono {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)} {g g' : ℕ} (h :
    g ≤ g')
    (hq : UnivariateCoefficientBound g q) : UnivariateCoefficientBound g' q :=
  ⟨hq.1.trans h, fun k => bounded_mono15 h (hq.2 k)⟩

private theorem is_standard_mono [Fintype γ] [Fintype Φ] {𝓜 : Construction6.FrameSpecialization γ s Φ Unit} {I : Ideal
    (MvPolynomial
    γ ℤ)} {g g' : ℕ}
    (hV : IsStandard g 𝓜 I) (h : g ≤ g') : IsStandard g' 𝓜 I :=
  ⟨hV.1, hV.2.1, hV.2.2.1.trans h, bounded_mono15 h hV.2.2.2.1, univariateCoefficientBound_mono h hV.2.2.2.2.1,
    fun f => univariateCoefficientBound_mono h (hV.2.2.2.2.2.1 f), fun β => bounded_mono15 h (hV.2.2.2.2.2.2
        β)⟩

private theorem totalDegree_eval2_le_of_linear {σ τ R : Type} [CommRing R] (F : MvPolynomial σ ℤ)
    (x : σ → MvPolynomial τ R) (hx : ∀ i, (x i).totalDegree ≤ 1) :
    (eval₂ (Int.castRingHom _) x F).totalDegree ≤ F.totalDegree := by
  rw [eval₂_eq]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  have h0 : ((Int.castRingHom (MvPolynomial τ R)) (F.coeff d)).totalDegree = 0 := by
    rw [eq_intCast, ← map_intCast (C : R →+* MvPolynomial τ R), totalDegree_C]
  calc _ ≤ 0 + ∑ i ∈ d.support, (x i ^ d i).totalDegree :=
        (totalDegree_mul _ _).trans (add_le_add h0.le (totalDegree_finsetProd _ _))
    _ ≤ ∑ i ∈ d.support, d i := by
        rw [zero_add]
        exact Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans (by nlinarith [hx i])
    _ ≤ F.totalDegree := le_totalDegree hd

end DegreeBounds3

section Sections
variable {p : ℕ} [Fact p.Prime] {γ Φ η ψ ζ : Type} [Fintype η] {s : ℕ} {𝓜 : Construction6.FrameSpecialization γ s
    Φ Unit}
  {I : Ideal (MvPolynomial γ ℤ)} {𝒞 : LaurentFrameData Φ η ψ ζ} {n : ℕ} {c : γ → WittVector p (PrimeFieldClosure p)}

private def zeroCoordIdx2 {ι : Type} (hn : 0 < n) (l : ι) : CoordIndex fun _ : ι => n := ⟨(l, 0), hn⟩

private theorem X_zeroCoord_mem_weightAtMost {ι : Type} (hn : 0 < n) (l : ι) :
    (X (zeroCoordIdx2 hn l) : Construction6.TruncWittPoly (PrimeFieldClosure p) n ι) ∈ weightAtMost p
        (fun _ : ι => n) (PrimeFieldClosure p) 1 (1 / (p : ℝ) ^ (n - 1))
        := by
  have h := X_mem_weightAtMost (p := p) (K := PrimeFieldClosure p) (1 : ι → ℝ) (zeroCoordIdx2 (n := n) hn l)
  convert h using 1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [Pi.one_apply, one_mul, coordWeight, zeroCoordIdx2, zero_add, pow_one, Nat.add_sub_cancel]
  congr 1
  rw [one_div, ← inv_pow, eq_div_iff (pow_ne_zero _ hp), inv_pow, pow_succ, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ hp), one_mul]

private theorem coeff_zero_pow3 {S : Type} [CommRing S] (x : WittVector p S) (k : ℕ) :
    (x ^ k).coeff 0 = x.coeff 0 ^ k := map_pow WittVector.constantCoeff x k

private theorem isSection_mono_weight {b D k k' : ℕ} {P : Construction6.TruncWittPoly (PrimeFieldClosure p) n Φ} (hP :
    IsSection2 𝓜 𝒞 p n c b D
    k P)
    (hk : k ≤ k') : IsSection2 𝓜 𝒞 p n c b D k' P := fun f =>
  let ⟨R, hR, hWitness⟩ := hP f
  ⟨R, mem_weightAtMost_of_le2 hR (by exact_mod_cast hk), hWitness⟩

private theorem scale_diff_pow_identity {S : Type} [CommRing S] (A E Y W x₁ x₂ : S) (D r q i N : ℕ) (hN : r *
    q = i + N)
    (hYW : Y * W = 1) : (A * Y ^ D) ^ q * E * (x₁ - x₂) ^ i =
      (A * Y ^ (D + r)) ^ q * (E * ((x₁ * W - x₂ * W) ^ i * W ^ N)) := by
  have key : Y ^ (r * q) * W ^ i * W ^ N = 1 := by
    rw [mul_assoc, ← pow_add, ← hN, ← mul_pow, hYW, one_pow]
  have e1 : (A * Y ^ (D + r)) ^ q = (A * Y ^ D) ^ q * Y ^ (r * q) := by
    rw [pow_add, ← mul_assoc, mul_pow (A * Y ^ D), ← pow_mul]
  have e2 : (x₁ * W - x₂ * W) ^ i = (x₁ - x₂) ^ i * W ^ i := by rw [← sub_mul, mul_pow]
  rw [e1, e2]
  linear_combination (-((A * Y ^ D) ^ q * E * (x₁ - x₂) ^ i)) * key

private theorem isSection_mul_diff_pow (hn : 0 < n) (hH : satisfiesFrameIdentities 𝓜 I) (hc :
    vanishesOnIdeal I c) {b D
    k : ℕ}
    {P : Construction6.TruncWittPoly (PrimeFieldClosure p) n Φ} (hP : IsSection2 𝓜 𝒞 p n c b D k P) (a₁ a₂ : Φ) {i r : ℕ}
        (hir : i ≤ r) :
    IsSection2 𝓜 𝒞 p n c b (D + r) (k + r) (P * (X (zeroCoordIdx2 hn a₁) - X (zeroCoordIdx2 hn a₂)) ^ i)
        := by
  intro f
  obtain ⟨R, hR, hRSpec⟩ := hP f
  have hOneLePow : 1 ≤ p ^ (n - 1) := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have hILeMulPow : i ≤ r * p ^ (n - 1) := hir.trans (Nat.le_mul_of_pos_right r hOneLePow)
  let Z : Option Φ → Construction6.TruncWittPoly (PrimeFieldClosure p) n (ζ ⊕ Option Φ) :=
      fun o => X (zeroCoordIdx2 hn (Sum.inr o))
  refine ⟨R * ((Z (some a₁) - Z (some a₂)) ^ i * Z none ^ (r * p ^ (n - 1) - i)), ?_, ?_⟩
  · have hw := fun o => X_zeroCoord_mem_weightAtMost (p := p) hn (Sum.inr o : ζ ⊕ Option Φ)
    have h := mul_mem_weightAtMost2 hR (mul_mem_weightAtMost2 (pow_mem_weight_at_most3 (Submodule.sub_mem _ (hw (some
        a₁)) (hw (some a₂))) i)
      (pow_mem_weight_at_most3 (hw none) (r * p ^ (n - 1) - i)))
    refine mem_weightAtMost_of_le2 h (le_of_eq ?_)
    have hp : (p : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out :
        p.Prime).ne_zero)
    rw [Nat.cast_sub hILeMulPow]
    push_cast
    field_simp
    ring
  · intro S _ _ T Θ v u hParams8
    have hinv := (hH _ _ T Θ v (ideal_vanishing_witt_map hc S) hParams8.1 hParams8.2.1 hParams8.2.2).2.1 f.2
    have hYW : (v f.2).coeff 0 * (v (𝓜.inv f.2)).coeff 0 = 1 := by
      rw [← WittVector.mul_coeff_zero, hinv, WittVector.one_coeff_zero]
    obtain ⟨N, hN⟩ : ∃ N, r * p ^ (n - 1) = i + N := ⟨_, (Nat.add_sub_cancel' hILeMulPow).symm⟩
    rw [map_mul, map_pow, map_sub, hRSpec S T Θ v u hParams8, hN, Nat.add_sub_cancel_left]
    simp only [leadingProduct, LaurentFrameData.homogeneousFactor, LaurentFrameData.extendedCoordinates, WittVector.mul_coeff_zero,
        coeff_zero_pow3, Z,
      map_mul, map_pow, map_sub, ev_X]
    simp only [zeroCoordIdx2, Sum.elim_inr, Option.elim_some, Option.elim_none,
        WittVector.mul_coeff_zero, one_mul]
    exact scale_diff_pow_identity _ _ _ _ _ _ _ _ _ _ _ hN hYW

end Sections

section Discriminant
variable {p : ℕ} [Fact p.Prime] {γ Φ : Type} {s : ℕ} {n : ℕ}

private def dlEvalCoeffZeroPow (𝓜 : Construction6.FrameSpecialization γ s Φ Unit) (c : γ → WittVector p (PrimeFieldClosure p)) (q : ℕ) :
    MvPolynomial (Fin
    s) (PrimeFieldClosure p) :=
  eval₂ (Int.castRingHom _) (Sum.elim (fun g => C ((c g).coeff 0 ^ q)) X) 𝓜.dl

private theorem totalDegree_dlEvalCoeffZeroPow_le (𝓜 : Construction6.FrameSpecialization γ s Φ Unit) (c : γ →
    WittVector p (PrimeFieldClosure
    p)) (q : ℕ) :
    (dlEvalCoeffZeroPow 𝓜 c q).totalDegree ≤ 𝓜.dl.totalDegree :=
  totalDegree_eval2_le_of_linear _ _ fun i => by
    cases i with
    | inl g => simp only [Sum.elim_inl, totalDegree_C, zero_le_one]
    | inr l => simp only [Sum.elim_inr, totalDegree_X, le_refl]

private theorem ev_frobeniusLift (hn : 0 < n) {S : Type} [CommRing S] [Algebra (PrimeFieldClosure p) S] (T : CoordinateFamily p (Fin s)
    S)
    (h : MvPolynomial (Fin s) (PrimeFieldClosure p)) :
    ev (PrimeFieldClosure p) (fun _ : Fin s => n) T (wittFrobeniusSubstitution p (fun _ : Fin s => n) (PrimeFieldClosure p) h) =
      aeval (fun l => (T l).coeff 0 ^ p ^ (n - 1)) h := by
  have : (ev (PrimeFieldClosure p) (fun _ : Fin s => n) T).comp (wittFrobeniusSubstitution p (fun _ : Fin s => n) (PrimeFieldClosure p)) =
      aeval fun l => (T l).coeff 0 ^ p ^ (n - 1) := by
    refine algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, wittFrobeniusSubstitution, aeval_X, aeval_X, map_pow]
    congr 1
    have hu : (wittVariables p (fun _ : Fin s => n) (PrimeFieldClosure p) l).coeff 0 = X (zeroCoordIdx2 hn l) := by
      simp [wittVariables, hn, zeroCoordIdx2]
    rw [hu, ev_X]
    rfl
  exact DFunLike.congr_fun this h

private theorem ev_frobeniusLift_dlEvalCoeffZeroPow (hn : 0 < n) (𝓜 : Construction6.FrameSpecialization γ s Φ Unit) (c : γ → WittVector
    p (PrimeFieldClosure p)) {S
    : Type}
    [CommRing S] [Algebra (PrimeFieldClosure p) S] [CharP S p] (T : CoordinateFamily p (Fin s) S) :
    ev (PrimeFieldClosure p) (fun _ : Fin s => n) T (wittFrobeniusSubstitution p (fun _ : Fin s =>
        n) (PrimeFieldClosure p) (dlEvalCoeffZeroPow 𝓜 c (p ^ (n - 1))))
        =
      (evalParamsAndVars
          (fun g => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c g)) T 𝓜.dl).coeff 0 ^ p ^ (n - 1)
          := by
  have : ExpChar S p := ExpChar.prime (Fact.out : p.Prime)
  rw [ev_frobeniusLift hn, dlEvalCoeffZeroPow]
  have key : (aeval (fun l => (T l).coeff 0 ^ p ^ (n - 1)) : MvPolynomial (Fin s) (PrimeFieldClosure p) →ₐ[PrimeFieldClosure p]
      S).toRingHom.comp
      (eval₂Hom (Int.castRingHom _) (Sum.elim (fun g => C ((c g).coeff 0 ^ p ^ (n - 1))) X)) =
      (iterateFrobenius S p (n - 1)).comp (WittVector.constantCoeff.comp
        (evalParamsAndVars (fun g => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c g)) T)) := by
    refine ringHom_ext (fun r => by simp) fun l => ?_
    cases l with
    | inl g => simp [evalParamsAndVars, iterateFrobenius_def, WittVector.map_coeff]
    | inr l => simp [evalParamsAndVars, iterateFrobenius_def]
  have := DFunLike.congr_fun key 𝓜.dl
  rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, iterateFrobenius_def] at this
  exact this

end Discriminant

section LiftedModels
variable {p : ℕ} [Fact p.Prime] {γ Φ η ψ ζ : Type} [Fintype η] {s : ℕ} {𝓜 : Construction6.FrameSpecialization γ s
    Φ Unit}
  {𝒞 : LaurentFrameData Φ η ψ ζ} {n : ℕ} {c : γ → WittVector p (PrimeFieldClosure p)}

omit [Fact p.Prime] in
private theorem indexWeight_le_of_mem_antidiagonal {J : WittMultiIndex fun _ : Fin s => n}
    {q : (WittMultiIndex fun _ : Fin s => n) × (WittMultiIndex fun _ : Fin s => n)} (hq : q ∈
        Finset.HasAntidiagonal.antidiagonal J) : indexWeight p 1 q.1 ≤ indexWeight p 1 J ∧ indexWeight p 1 q.2 ≤ indexWeight p 1 J
        := by
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
  rw [← hq, indexWeight_add3]
  exact ⟨le_add_of_nonneg_right (indexWeight_one_nonneg _), le_add_of_nonneg_left (indexWeight_one_nonneg _)⟩

private theorem section_decomp_of_frobeniusLift {Y : Type} [Fintype Y] {b D e : ℕ} (A : Y →
    Construction6.TruncWittPoly (PrimeFieldClosure p) n (Fin
    s))
    (P : Y → Construction6.TruncWittPoly (PrimeFieldClosure p) n Φ) (h : MvPolynomial (Fin s) (PrimeFieldClosure p))
        (h0 : h ≠ 0) (hIndexWeightEq
        : h.totalDegree ≤
        e)
    (hA : ∀ y, A y ∈ weightAtMost p _ _ 1 e) (hP : ∀ y, IsSection2 𝓜 𝒞 p n c b D e (P y))
    (hValEq14 : ∀ (S : Type) [CommRing S] [Algebra (PrimeFieldClosure p) S] T Θ (v : CoordinateFamily p Φ S),
        isWittFrameRealization 𝓜 p c T Θ v
        →
      ev (PrimeFieldClosure p) _ T (wittFrobeniusSubstitution p (fun _ : Fin s => n) _ h) = ∑ y,
          ev (PrimeFieldClosure p) _ T (A y) * ev (PrimeFieldClosure p) _ v (P
          y)) :
    boundedFrobeniusDecomposition 𝓜 𝒞 p n c b D e := by
  let indexEquiv := Fintype.equivFin Y
  refine ⟨Fintype.card Y, fun i => A (indexEquiv.symm i), fun i => P (indexEquiv.symm i), h, h0, hIndexWeightEq,
    fun i => ⟨hA _, hP _⟩, ?_⟩
  intro S _ _ T Θ v hParams8
  rw [hValEq14 S T Θ v hParams8]
  exact (Equiv.sum_comp indexEquiv.symm fun y => ev (PrimeFieldClosure p) _ T (A y) * ev (PrimeFieldClosure p) _ v (P y)).symm

end LiftedModels

theorem witt_section_family_step : decompositionFromBoundedOperators := by
  intro hAux a G G' hEnergy hJC hJDef hST hESpec γ Φ η ψ ζ _ _ _ _ s 𝓜 I 𝒞 n g hV hn hns
  have hG := hEnergy.1
  obtain ⟨hH, ⟨a₁, a₂, f₁, f₂, hΘ⟩, hB⟩ := id hV
  obtain ⟨D', hD', hDSpec⟩ := hST γ Φ s 𝓜 I n (2 * (s + 1) * n) g hV hn
  have hgt : g + n + 2 * (s + 1) * n ≤ G g := by
    have h4 := fourth_pow_le_growth hG g
    have h1 : n ≤ a + g + 2 := by omega
    have h2 : s + 1 ≤ a + g + 2 := by omega
    have h3 : g ≤ a + g + 2 := by omega
    have h5 : 2 ≤ a + g + 2 := by omega
    have hIterLe8 : 2 * (s + 1) * n ≤ 2 * ((a + g + 2) * (a + g + 2)) := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul h2 h1)
    have h7 : 2 * (a + g + 2) ≤ (a + g + 2) * (a + g + 2) := Nat.mul_le_mul_right _ h5
    have hFourSqLeFourth : 4 * ((a + g + 2) * (a + g + 2)) ≤ (a + g + 2) ^ 4 := by
      rw [show (a + g + 2) ^ 4 = ((a + g + 2) * (a + g + 2)) * ((a + g + 2) * (a + g + 2)) by ring]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h5 h5)
    omega
  have hDLeIterTwo : D' ≤ G^[2] g := hD'.trans (hG.1 hgt)
  have hg2 : 2 * g + g ≤ G^[2] g := by
    have := add_two_sq_le_growth2 hG g
    have := le_iterate_of_le_iterate_of_index_le hG (i := 1) (j := 2) (x := g) (u := G g) le_rfl (by norm_num)
    nlinarith
  refine ⟨2 * g + D' + g, ?_, ?_⟩
  · have h := add_le_iterate_succ hG hg2 hDLeIterTwo
    have hIterateBound := le_iterate_of_le_iterate_of_index_le hG h (by norm_num : 2 + 1 ≤ 9)
    have := hEnergy.2 g
    omega
  intro b p _ hp c hc hGAux
  have hx0 : g ≤ G^[0] (g + b) := by simp
  have hBLeIterZero : b ≤ G^[0] (g + b) := by simp
  have hg₁ : b * g + 2 * g ≤ G^[1] (g + b) := by
    have := add_add_mul_le_growth hG (le_refl (g + b)) (le_refl (g + b))
    simp only [Function.iterate_one]
    nlinarith
  have hGSumLeIterTwo : G (b * g + 2 * g) ≤ G^[2] (g + b) := growth_le_succ_iterate hG hg₁
  have hDLeIterTwoAdd : D' ≤ G^[2] (g + b) := hDLeIterTwo.trans (iterate_le_iterate_of_le_of_le hG le_rfl (by omega))
  have hg₂ : G (b * g + 2 * g) + D' ≤ G^[3] (g + b) := add_le_iterate_succ hG hGSumLeIterTwo hDLeIterTwoAdd
  have hgx : ∀ i, g ≤ G^[i] (g + b) := fun i => (by omega : g ≤ g + b).trans (le_growth_iterate5 hG i
      _)
  have hfin : ∀ u, u ≤ G^[9] (g + b) → u ≤ G' (g + b) := fun u hu => hu.trans (hEnergy.2 _)
  obtain ⟨P, hPdeg, hPSpec, hPAux⟩ := hAux γ Φ η ψ ζ s 𝓜 I 𝒞 n g g b hV hn p c hc hGAux
  have hGLeSum : g ≤ b * g + 2 * g := by nlinarith
  obtain ⟨N, hNatDeg, P', hPPrimeDegree, hNBound, hNormAux⟩ :=
    hJDef γ Φ s 𝓜 I n (b * g + 2 * g) (is_standard_mono hV hGLeSum) hn (by omega) p c hc P hPdeg hPSpec
  obtain ⟨e₁, he₁, hExists⟩ := hESpec s n (G (b * g + 2 * g)) (by omega) hn
  have hELeIterThree : e₁ ≤ G^[3] (g + b) := he₁.trans (growth_le_succ_iterate hG hGSumLeIterTwo)
  have hpe : e₁ < p := (hfin _ (le_iterate_of_le_iterate_of_index_le hG hELeIterThree (by norm_num))).trans_lt hp
  obtain ⟨m, J, A, h, hHeightNonneg, hDegreeBound, hFrob, hExists2⟩ := hExists p hpe (PrimeFieldClosure p) N hNBound hNatDeg
  obtain ⟨Δ, hΔ⟩ := hDSpec p c hc
  have hGLeGSumAddD : g ≤ G (b * g + 2 * g) + D' := by
    have h1 : b * g + 2 * g ≤ G (b * g + 2 * g) := by
      have := add_two_sq_le_growth2 hG (b * g + 2 * g); nlinarith
    omega
  obtain ⟨E, hE, hEProperty⟩ := hJC γ Φ s 𝓜 I n (G (b * g + 2 * g) + D') (is_standard_mono hV hGLeGSumAddD) hn (by
      omega)
  choose! B hBDegree hMatVecAux using hEProperty p c hc
  have hELeIterFour : E ≤ G^[4] (g + b) := hE.trans (growth_le_succ_iterate hG hg₂)
  have hWDegreeLeG : 𝓜.W.natDegree ≤ g := hB.2.2.1.1
  let coordDiff : Construction6.TruncWittPoly (PrimeFieldClosure p) n Φ := X (zeroCoordIdx2 hn a₁) - X (zeroCoordIdx2 hn a₂)
  by_cases hδ : dlEvalCoeffZeroPow 𝓜 c (p ^ (n - 1)) = 0
  ·
    refine ⟨0, Fin.elim0, Fin.elim0, 1, one_ne_zero, by simp, fun i => i.elim0, ?_⟩
    intro S _ _ T Θ v hParams8
    rcases subsingleton_or_nontrivial S with hS | hS
    · exact Subsingleton.elim _ _
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (PrimeFieldClosure p) S).injective p
    exfalso
    have hu : IsUnit ((evalParamsAndVars
        (fun g => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c g)) T 𝓜.dl).coeff
        0 ^
        p ^ (n - 1)) := (hParams8.1.map WittVector.constantCoeff).pow _
    rw [← ev_frobeniusLift_dlEvalCoeffZeroPow hn 𝓜 c T, hδ, map_zero, map_zero] at hu
    exact not_isUnit_zero hu
  refine section_decomp_of_frobeniusLift (Y := Σ i : Fin m, {q // q ∈ Finset.HasAntidiagonal.antidiagonal (J
      i)} ×
      Fin 𝓜.W.natDegree) (fun y => A y.1 * B (Δ y.2.1.1.2 P') y.2.2) (fun y => Δ y.2.1.1.1 P * coordDiff
          ^ (y.2.2 : ℕ))
    (h * dlEvalCoeffZeroPow 𝓜 c (p ^ (n - 1)) ^ E) (mul_ne_zero hHeightNonneg (pow_ne_zero _ hδ)) ?_ ?_ ?_ ?_
  ·
    refine (totalDegree_mul _ _).trans ((add_le_add hDegreeBound ((totalDegree_pow _ _).trans
      (Nat.mul_le_mul_left _ ((totalDegree_dlEvalCoeffZeroPow_le 𝓜 c _).trans hB.2.1.1)))).trans (hfin _ ?_))
    have h5 := mul_le_iterate_succ4 hG hELeIterFour (hgx 4)
    have hIterLe8 := add_le_iterate_succ hG (le_iterate_of_le_iterate_of_index_le hG hELeIterThree (by norm_num : 3 ≤ 5)) h5
    exact le_iterate_of_le_iterate_of_index_le hG hIterLe8 (by norm_num)
  ·
    intro y
    have hq := indexWeight_le_of_mem_antidiagonal (p := p) y.2.1.2
    have hmem := (hΔ _ (hq.2.trans (hExists2 y.1).1)).1 _ P' hPPrimeDegree
    refine mem_weightAtMost_of_le2 (mul_mem_weightAtMost2 (hExists2 y.1).2 (hBDegree _ hmem y.2.2)) ?_
    have h4 := growth_le_succ_iterate hG hg₂
    have h5 := add_le_iterate_succ hG (le_iterate_of_le_iterate_of_index_le hG hELeIterThree (by norm_num : 3 ≤ 4)) h4
    exact_mod_cast hfin _ (le_iterate_of_le_iterate_of_index_le hG h5 (by norm_num))
  ·
    intro y
    have hq := indexWeight_le_of_mem_antidiagonal (p := p) y.2.1.2
    have h1 := (hΔ _ (hq.1.trans (hExists2 y.1).1)).2.1 η ψ ζ 𝒞 b (2 * g) (b * g + 2 * g) P hPAux
    have h2 := isSection_mul_diff_pow hn hH hc h1 a₁ a₂ (i := y.2.2) (r := g) (y.2.2.2.le.trans hWDegreeLeG)
    refine isSection_mono_weight h2 (hfin _ ?_)
    have h3 := add_le_iterate_succ hG (le_iterate_of_le_iterate_of_index_le hG hg₁ (by norm_num : 1 ≤ 2)) hDLeIterTwoAdd
    have h4 := add_le_iterate_succ hG h3 (hgx 3)
    exact le_iterate_of_le_iterate_of_index_le hG h4 (by norm_num)
  ·
    intro S _ _ T Θ v hParams8
    rcases subsingleton_or_nontrivial S with hS | hS
    · exact Subsingleton.elim _ _
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (PrimeFieldClosure p) S).injective p
    have hThetaCoeffZero : Θ.coeff 0 = ev (PrimeFieldClosure p) _ v coordDiff := by
      have hd := (hΘ (WittVector p S) _ T Θ v (ideal_vanishing_witt_map hc S) hParams8.1 hParams8.2.1 hParams8.2.2).1
      rw [← hd, map_sub, ev_X, ev_X]
      change WittVector.constantCoeff (v a₁ - v a₂) =
        WittVector.constantCoeff (v a₁) - WittVector.constantCoeff (v a₂)
      exact map_sub _ _ _
    rw [map_mul, map_mul, map_pow, map_pow, ev_frobeniusLift_dlEvalCoeffZeroPow hn 𝓜 c T, hFrob, map_sum, Finset.sum_mul,
      Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, (hΔ (J i) (hExists2 i).1).2.2 N P P' hNormAux S T Θ v hParams8, Fintype.sum_prod_type,
      ← Finset.sum_coe_sort (Finset.HasAntidiagonal.antidiagonal (J i)), Finset.mul_sum,
          Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hq := indexWeight_le_of_mem_antidiagonal (p := p) q.2
    have hEvalAux := hMatVecAux _ ((hΔ _ (hq.2.trans (hExists2 i).1)).1 _ P' hPPrimeDegree) S T Θ v hParams8
    calc _ = ev (PrimeFieldClosure p) _ T (A i) * ev (PrimeFieldClosure p) _ v (Δ q.1.1 P) *
          ((evalParamsAndVars
              (fun g => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c g)) T 𝓜.dl).coeff 0 ^ (E * p
              ^ (n - 1)) *
            ev (PrimeFieldClosure p) _ v (Δ q.1.2 P')) := by
          rw [← pow_mul, Nat.mul_comm (p ^ (n - 1)) E]
          ring
      _ = _ := by
          rw [hEvalAux, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_mul, map_mul, map_pow, hThetaCoeffZero]
          ring

end ArithBounds.ProjectiveEstimates.OrderedLevels
