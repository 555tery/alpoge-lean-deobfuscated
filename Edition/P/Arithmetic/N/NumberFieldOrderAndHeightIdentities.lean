/- Reading edition
Combines prime ideal multiplicities, logarithmic norm formulas and local inequalities for
triples to establish number field order and height estimates.
-/

import P.Arithmetic.E.ExplicitAbcArithmeticStatements
import P.Arithmetic.H.HeightFromNormAndFinitePlaces

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.Flat.ExplicitAbc
open NumberField HeightElimination ArithmeticCore.NumberFields Module IsDedekindDomain

namespace LocalPlaceBounds
variable {F : Type} [Field F] [NumberField F]

theorem total_nonneg (v : HeightOneSpectrum (𝓞 F)) : 0 ≤ mass2 v := Real.log_natCast_nonneg _

theorem mem_ideal_pow_iff_le_prime_multiplicity (v : HeightOneSpectrum (𝓞 F)) {z : 𝓞 F} (hz : z ≠ 0) (n : ℕ) :
    z ∈ v.asIdeal ^ n ↔ n ≤ primeMultiplicity2 v z := by
  have hs : Ideal.span {z} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  rw [← Ideal.dvd_span_singleton, primeMultiplicity2]
  exact (FiniteMultiplicity.of_prime_left (HeightOneSpectrum.prime v) hs).pow_dvd_iff_le_multiplicity

theorem min_prime_multiplicity_le_add (v : HeightOneSpectrum (𝓞 F)) {x y : 𝓞 F} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0) :
    min (primeMultiplicity2 v x) (primeMultiplicity2 v y) ≤ primeMultiplicity2 v (x + y) := by
  rw [← mem_ideal_pow_iff_le_prime_multiplicity v hxy]
  exact Ideal.add_mem _ ((mem_ideal_pow_iff_le_prime_multiplicity v hx _).2 (min_le_left _ _))
      ((mem_ideal_pow_iff_le_prime_multiplicity v hy _).2 (min_le_right _ _))

theorem prime_multiplicity_neg (v : HeightOneSpectrum (𝓞 F)) (z : 𝓞 F) : primeMultiplicity2 v (-z) = primeMultiplicity2 v z := by
  unfold primeMultiplicity2
  rw [Ideal.span_singleton_neg]

theorem sum_multiplicity_mass_eq_log_absNorm {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hS : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ I → v ∈ S) :
    ∑ v ∈ S, (multiplicity v.asIdeal I : ℝ) * mass2 v = Real.log (Ideal.absNorm I) := by
  have hfac := Ideal.finprod_heightOneSpectrum_pow_multiplicity hI
  have hsupp : Function.mulSupport (fun v : HeightOneSpectrum (𝓞 F) => v.asIdeal ^ multiplicity v.asIdeal I) ⊆
      (S : Set (HeightOneSpectrum (𝓞 F))) := by
    intro v hWitness
    apply hS
    by_contra h
    apply hWitness
    have h0 : multiplicity v.asIdeal I = 0 := by
      by_contra h0
      exact h (dvd_trans (dvd_pow_self _ h0) (pow_multiplicity_dvd _ _))
    simp only [h0, pow_zero]
  rw [finprod_eq_prod_of_mulSupport_subset _ hsupp] at hfac
  have hN : (Ideal.absNorm I : ℝ) = ∏ v ∈ S, (Ideal.absNorm v.asIdeal : ℝ) ^ multiplicity v.asIdeal I := by
    calc (Ideal.absNorm I : ℝ) = (Ideal.absNorm (∏ v ∈ S, v.asIdeal ^ multiplicity v.asIdeal I) : ℝ) := by
          rw [hfac]
      _ = _ := by rw [map_prod, Nat.cast_prod]; simp only [map_pow, Nat.cast_pow]
  have hNonzero : ∀ v : HeightOneSpectrum (𝓞 F), (Ideal.absNorm v.asIdeal : ℝ) ≠ 0 := fun v h =>
    v.ne_bot (Ideal.absNorm_eq_zero_iff.mp (by exact_mod_cast h))
  rw [hN, Real.log_prod (fun v _ => pow_ne_zero _ (hNonzero v))]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Real.log_pow, mass2]

theorem sum_order_mass_eq_log_abs_norm {z : 𝓞 F} (hz : z ≠ 0) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hS : ∀ v : HeightOneSpectrum (𝓞 F), z ∈ v.asIdeal → v ∈ S) :
    ∑ v ∈ S, (primeMultiplicity2 v z : ℝ) * mass2 v = Real.log |((Algebra.norm ℤ z : ℤ) : ℝ)| := by
  have hs : Ideal.span {z} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have h := sum_multiplicity_mass_eq_log_absNorm hs S (fun v hWitness => hS v (Ideal.dvd_span_singleton.mp hWitness))
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs] at h
  exact h

theorem log_abs_norm_eq_sum_mult_mul_log {z : 𝓞 F} (hz : z ≠ 0) :
    Real.log |((Algebra.norm ℤ z : ℤ) : ℝ)| = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (z : F)) := by
  have h := InfinitePlace.prod_eq_abs_norm (z : F)
  have hq : ((Algebra.norm ℤ z : ℤ) : ℚ) = Algebra.norm ℚ (z : F) := Algebra.coe_norm_int z
  have hpos : ∀ w : InfinitePlace F, 0 < w (z : F) := fun w => w.pos_iff.mpr (by exact_mod_cast hz)
  have e : |((Algebra.norm ℤ z : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (z : F) ^ w.mult := by
    rw [h, ← hq]
    push_cast
    rfl
  rw [e, Real.log_prod (fun w _ => (pow_pos (hpos w) _).ne')]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Real.log_pow]

theorem infinite_place_le_house10 (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_embedding_le_house x _

theorem infinite_place_add_le2 (w : InfinitePlace F) (x y : F) : w (x + y) ≤ w x + w y := by
  simp only [← InfinitePlace.norm_embedding_eq, map_add]
  exact norm_add_le _ _

theorem infinite_place_sub_le3 (w : InfinitePlace F) (x y : F) : w (x - y) ≤ w x + w y := by
  simp only [← InfinitePlace.norm_embedding_eq, map_sub]
  exact norm_sub_le _ _

theorem log_triangle_triple_bounds {X Y Z M θ : ℝ} (hX : 0 < X) (hY : 0 < Y) (hDataZ : 0 < Z) (hAddTriangle : Z ≤ X + Y)
    (hRightTriangle : Y ≤ Z + X) (hProductAux14 : X ≤ Z + Y) (hLogXLe3 : Real.log X ≤ θ) (hLogYLe4 : Real.log Y ≤ θ)
    (hZTheta : Real.log Z ≤ θ) (hM : M = X ∨ M = Y ∨ M = Z) (hMatchesTorsion : M ≤ X) (hSmallProd : M ≤ Y) (hMBound4 : M ≤ Z)
    (hNegOne2 : θ - 3 ≤ Real.log (max X Y)) :
    θ - 4 ≤ Real.log (max X Z) ∧
    3 * Real.log (max X Z) - 8 ≤ Real.log X + Real.log Y + Real.log Z + (θ - Real.log M) ∧
    Real.log X + Real.log Y + Real.log Z + (θ - Real.log M) ≤ 3 * θ := by
  have h2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hl : ∀ {U V : ℝ}, 0 < U → 0 < V → U ≤ 2 * V → Real.log U ≤ Real.log 2 + Real.log V := by
    intro U V hU hV h
    rw [← Real.log_mul two_ne_zero hV.ne']
    exact Real.log_le_log hU h
  have hMaxXZPos : 0 < max X Z := lt_max_of_lt_left hX
  have hMaxXYPos : 0 < max X Y := lt_max_of_lt_left hX
  refine ⟨?_, ?_, ?_⟩
  · have hle : max X Y ≤ 2 * max X Z :=
      max_le (by linarith [le_max_left X Z]) (by linarith [le_max_left X Z, le_max_right X Z])
    have := hl hMaxXYPos hMaxXZPos hle
    linarith
  · rcases hM with rfl | rfl | rfl
    · have hZ2 : Z ≤ 2 * Y := by linarith
      have := hl hDataZ hY hZ2
      rw [max_eq_right hMBound4]
      linarith
    · have hX2 : X ≤ 2 * Z := by linarith
      have hZ2 : Z ≤ 2 * X := by linarith
      have h1 := hl hX hDataZ hX2
      have h3 := hl hDataZ hX hZ2
      rcases le_total X Z with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith
    · have hX2 : X ≤ 2 * Y := by linarith
      have := hl hX hY hX2
      rw [max_eq_left hMatchesTorsion]
      linarith
  · rcases hM with rfl | rfl | rfl <;> linarith

theorem order_triple_gap_bounds {A B C o p m : ℕ} (k : Fin 3) (ho : ![A, B, C] k = o) (hp : ![B, A, A] k = p)
    (hA : A ≤ o) (hB : B ≤ o) (hC : C ≤ o) (he : o = p + m) (u1 : min A B ≤ C) (hLeMul3 : min C A ≤ B)
    (hLeU : min C B ≤ A) :
    A + B + C ≤ m + 3 * min A C ∧ min A C ≤ p ∧ (A = C → B = C → m = 0) := by
  fin_cases k <;> simp at ho hp <;> omega

theorem valuation_order_triple_apply (v : HeightOneSpectrum (𝓞 F)) (a b c : 𝓞 F) (k : Fin 3) :
    primeMultiplicity2 v (![a, b, c] k) = ![primeMultiplicity2 v a, primeMultiplicity2 v b, primeMultiplicity2 v c] k := by
  fin_cases k <;> rfl

theorem infinite_place_triple_apply (w : InfinitePlace F) (a b c : 𝓞 F) (k : Fin 3) :
    w ((![a, b, c] k : 𝓞 F) : F) = ![w (a : F), w (b : F), w (c : F)] k := by
  fin_cases k <;> rfl

theorem triple_apply_eq_one_of_three (X Y Z : ℝ) (k : Fin 3) : ![X, Y, Z] k = X ∨ ![X, Y, Z] k = Y ∨ ![X, Y, Z] k = Z := by
  fin_cases k <;> simp

end LocalPlaceBounds

open LocalPlaceBounds in
theorem number_field_order_height_formulas : LocalPlaceBounds := by
  intro F _ _ x θ a b S j m j' hB hS hj hj'
  dsimp only
  obtain ⟨hxe, hNonzero⟩ := hB.eq
  have ha : a ≠ 0 := fun h => hNonzero (by simp [h])
  have hb : b ≠ 0 := fun h => hNonzero (by simp [h])
  have hc : a + b ≠ 0 := fun h => hNonzero (by simp [h])
  have hcF : ((a + b : 𝓞 F) : F) ≠ 0 := by exact_mod_cast hc
  have haF : (a : F) ≠ 0 := by exact_mod_cast ha
  have hbF : (b : F) ≠ 0 := by exact_mod_cast hb
  have hx : x = (a : F) / ((a + b : 𝓞 F) : F) := eq_div_of_mul_eq hcF hxe
  subst hx
  set d : ℝ := (finrank ℚ F : ℝ) with hd
  have hdPos : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
  have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) = d := by
    rw [hd, ← InfinitePlace.sum_mult_eq, Nat.cast_sum]
  have hmn : ∀ w : InfinitePlace F, (0 : ℝ) ≤ w.mult := fun w => Nat.cast_nonneg _
  have hSBound3 : ∀ v : HeightOneSpectrum (𝓞 F), a ∈ v.asIdeal → v ∈ S := fun v h =>
    (hS v).2 (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h))
  have hSAux2 : ∀ v : HeightOneSpectrum (𝓞 F), b ∈ v.asIdeal → v ∈ S := fun v h =>
    (hS v).2 (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h))
  have hSc : ∀ v : HeightOneSpectrum (𝓞 F), a + b ∈ v.asIdeal → v ∈ S := fun v h =>
    (hS v).2 (Ideal.mul_mem_left _ _ h)
  have haAux3 := sum_order_mass_eq_log_abs_norm ha S hSBound3
  rw [log_abs_norm_eq_sum_mult_mul_log ha] at haAux3
  have hNAux := sum_order_mass_eq_log_abs_norm hb S hSAux2
  rw [log_abs_norm_eq_sum_mult_mul_log hb] at hNAux
  have hContN := sum_order_mass_eq_log_abs_norm hc S hSc
  rw [log_abs_norm_eq_sum_mult_mul_log hc] at hContN
  have hSetAux7 := sum_order_mass_eq_log_abs_norm hNonzero S (fun v h => (hS v).2 h)
  rw [log_abs_norm_eq_sum_mult_mul_log hNonzero] at hSetAux7
  have hpa : ∀ w : InfinitePlace F, 0 < w (a : F) := fun w => w.pos_iff.mpr haF
  have hpb : ∀ w : InfinitePlace F, 0 < w (b : F) := fun w => w.pos_iff.mpr hbF
  have hpc : ∀ w : InfinitePlace F, 0 < w ((a + b : 𝓞 F) : F) := fun w => w.pos_iff.mpr hcF
  have hWeightedSumEq2 : ∑ v ∈ S, (primeMultiplicity2 v (a * b * (a + b)) : ℝ) * mass2 v =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (a : F)) +
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (b : F)) +
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w ((a + b : 𝓞 F) : F)) := by
    rw [hSetAux7, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    have e : ((a * b * (a + b) : 𝓞 F) : F) = (a : F) * (b : F) * ((a + b : 𝓞 F) : F) := by push_cast; ring
    rw [e, map_mul, map_mul, Real.log_mul (mul_pos (hpa w) (hpb w)).ne' (hpc w).ne',
      Real.log_mul (hpa w).ne' (hpb w).ne']
    ring
  have hDivAux := ArithmeticCore.F.height_norm_formula F a (a + b) hc
  unfold ArithmeticCore.F.logNorm2 at hDivAux
  rw [log_abs_norm_eq_sum_mult_mul_log hc] at hDivAux
  have hmax : ∀ w : InfinitePlace F, Real.log (w ((a + b : 𝓞 F) : F)) +
      Real.log (max 1 (w ((a : F) / ((a + b : 𝓞 F) : F)))) =
      Real.log (max (w (a : F)) (w ((a + b : 𝓞 F) : F))) := by
    intro w
    have e : max 1 (w ((a : F) / ((a + b : 𝓞 F) : F))) =
        max (w (a : F)) (w ((a + b : 𝓞 F) : F)) / w ((a + b : 𝓞 F) : F) := by
      rw [map_div₀, ← max_div_div_right (hpc w).le, div_self (hpc w).ne', max_comm]
    rw [e, Real.log_div (lt_max_of_lt_left (hpa w)).ne' (hpc w).ne']
    ring
  have hLocAux : d * StatementData.ht ((a : F) / ((a + b : 𝓞 F) : F)) + Real.log (Ideal.absNorm (Ideal.span {a, a + b})) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (a : F)) (w ((a + b : 𝓞 F) : F))) := by
    rw [hDivAux, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← mul_add, hmax w]
  have hSpan : Ideal.span {a, a + b} ≠ ⊥ := by
    intro h
    have hm : a + b ∈ Ideal.span {a, a + b} := Ideal.subset_span (by simp)
    rw [h, Ideal.mem_bot] at hm
    exact hc hm
  have hG := sum_multiplicity_mass_eq_log_absNorm hSpan S
    (fun v hWitness => hSc v ((Ideal.dvd_iff_le.mp hWitness) (Ideal.subset_span (by simp))))
  have hMult : ∀ v : HeightOneSpectrum (𝓞 F),
      multiplicity v.asIdeal (Ideal.span {a, a + b}) = min (primeMultiplicity2 v a) (primeMultiplicity2 v (a + b)) := by
    intro v
    have h1 : Ideal.span {a} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
    have h2 : Ideal.span {a + b} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
    rw [Ideal.span_insert, HeightOneSpectrum.multiplicity_sup v h1 h2]
    rfl
  simp only [hMult] at hG
  have hAux : ∀ v ∈ S, (primeMultiplicity2 v a + primeMultiplicity2 v b + primeMultiplicity2 v (a + b) ≤ m v +
      3 * min (primeMultiplicity2 v a) (primeMultiplicity2 v (a + b))) ∧
      min (primeMultiplicity2 v a) (primeMultiplicity2 v (a + b)) ≤ primeMultiplicity2 v (![b, a, a] (j v)) ∧
      (primeMultiplicity2 v a = primeMultiplicity2 v (a + b) → primeMultiplicity2 v b = primeMultiplicity2 v (a + b) → m v = 0) := by
    intro v hWitness
    obtain ⟨h1, h2⟩ := hj v hWitness
    have u1 := min_prime_multiplicity_le_add v ha hb hc
    have hLeMul3 : min (primeMultiplicity2 v (a + b)) (primeMultiplicity2 v a) ≤ primeMultiplicity2 v b := by
      have h := min_prime_multiplicity_le_add v hc (neg_ne_zero.mpr ha) (by rw [show a + b + -a = b by ring]; exact hb)
      rwa [prime_multiplicity_neg, show a + b + -a = b by ring] at h
    have hLeU : min (primeMultiplicity2 v (a + b)) (primeMultiplicity2 v b) ≤ primeMultiplicity2 v a := by
      have h := min_prime_multiplicity_le_add v hc (neg_ne_zero.mpr hb) (by rw [show a + b + -b = a by ring]; exact ha)
      rwa [prime_multiplicity_neg, show a + b + -b = a by ring] at h
    exact order_triple_gap_bounds (j v) (valuation_order_triple_apply v a b (a + b) (j v)).symm
        (valuation_order_triple_apply v b a a (j v)).symm
      (h1 0) (h1 1) (h1 2) h2 u1 hLeMul3 hLeU
  have hKey2 : ∀ w : InfinitePlace F,
      θ - 4 ≤ Real.log (max (w (a : F)) (w ((a + b : 𝓞 F) : F))) ∧
      3 * Real.log (max (w (a : F)) (w ((a + b : 𝓞 F) : F))) - 8 ≤
        Real.log (w (a : F)) + Real.log (w (b : F)) + Real.log (w ((a + b : 𝓞 F) : F)) +
        (θ - Real.log (w ((![a, b, a + b] (j' w) : 𝓞 F) : F))) ∧
      Real.log (w (a : F)) + Real.log (w (b : F)) + Real.log (w ((a + b : 𝓞 F) : F)) +
        (θ - Real.log (w ((![a, b, a + b] (j' w) : 𝓞 F) : F))) ≤ 3 * θ := by
    intro w
    have hAddTriangle : w ((a + b : 𝓞 F) : F) ≤ w (a : F) + w (b : F) := by
      push_cast; exact infinite_place_add_le2 w _ _
    have hRightTriangle : w (b : F) ≤ w ((a + b : 𝓞 F) : F) + w (a : F) := by
      have h := infinite_place_sub_le3 w ((a + b : 𝓞 F) : F) (a : F)
      rwa [show ((a + b : 𝓞 F) : F) - (a : F) = (b : F) by push_cast; ring] at h
    have hProductAux14 : w (a : F) ≤ w ((a + b : 𝓞 F) : F) + w (b : F) := by
      have h := infinite_place_sub_le3 w ((a + b : 𝓞 F) : F) (b : F)
      rwa [show ((a + b : 𝓞 F) : F) - (b : F) = (a : F) by push_cast; ring] at h
    have hθ : ∀ z : 𝓞 F, 0 < w (z : F) → logHouse z ≤ θ → Real.log (w (z : F)) ≤ θ := fun z hz hl =>
      (Real.log_le_log hz ((infinite_place_le_house10 w _).trans (le_max_right 1 _))).trans hl
    have hM : w ((![a, b, a + b] (j' w) : 𝓞 F) : F) = w (a : F) ∨
        w ((![a, b, a + b] (j' w) : 𝓞 F) : F) = w (b : F) ∨
        w ((![a, b, a + b] (j' w) : 𝓞 F) : F) = w ((a + b : 𝓞 F) : F) := by
      rw [infinite_place_triple_apply]; exact triple_apply_eq_one_of_three _ _ _ _
    have hNegOne2 : θ - 3 ≤ Real.log (max (w (a : F)) (w (b : F))) := by
      have h := Real.log_le_log (Real.exp_pos _) (hB.ge w)
      rwa [Real.log_exp] at h
    exact log_triangle_triple_bounds (hpa w) (hpb w) (hpc w) hAddTriangle hRightTriangle hProductAux14 (hθ a (hpa w) hB.le.1)
      (hθ b (hpb w) hB.le.2.1) (hθ (a + b) (hpc w) hB.le.2.2.1) hM (hj' w 0) (hj' w 1) (hj' w 2) hNegOne2
  have degreeAndJoinDefectBounds : d * (θ - 4) ≤
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (a : F)) (w ((a + b : 𝓞 F) : F))) := by
    rw [← hsum, Finset.sum_mul]
    exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hKey2 w).1 (hmn w)
  have two_mul_I_ne_zero : 3 * ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (a : F)) (w ((a + b : 𝓞 F) : F))) -
      d * 8 ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (a : F)) +
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (b : F)) +
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w ((a + b : 𝓞 F) : F)) +
      ∑ w : InfinitePlace F, (w.mult : ℝ) * (θ - Real.log (w ((![a, b, a + b] (j' w) : 𝓞 F) : F))) := by
    rw [← hsum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    have h := mul_le_mul_of_nonneg_left (hKey2 w).2.1 (hmn w)
    calc _ = (w.mult : ℝ) * (3 * Real.log (max (w (a : F)) (w ((a + b : 𝓞 F) : F))) - 8) := by ring
      _ ≤ _ := h
      _ = _ := by ring
  have lowWeightIndices : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (a : F)) +
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (b : F)) +
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w ((a + b : 𝓞 F) : F)) +
      ∑ w : InfinitePlace F, (w.mult : ℝ) * (θ - Real.log (w ((![a, b, a + b] (j' w) : 𝓞 F) : F))) ≤
      d * (3 * θ) := by
    rw [← hsum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    have h := mul_le_mul_of_nonneg_left (hKey2 w).2.2 (hmn w)
    calc _ = (w.mult : ℝ) * (Real.log (w (a : F)) + Real.log (w (b : F)) + Real.log (w ((a + b : 𝓞 F) : F)) +
          (θ - Real.log (w ((![a, b, a + b] (j' w) : 𝓞 F) : F)))) := by ring
      _ ≤ _ := h
      _ = _ := by ring
  have K1 : ∑ v ∈ S, ((min (primeMultiplicity2 v a) (primeMultiplicity2 v (a + b)) : ℕ) : ℝ) * mass2 v ≤
      ∑ v ∈ S, (primeMultiplicity2 v (![b, a, a] (j v)) : ℝ) * mass2 v := by
    refine Finset.sum_le_sum fun v hWitness => mul_le_mul_of_nonneg_right ?_ (total_nonneg v)
    exact_mod_cast (hAux v hWitness).2.1
  have K2 : ∑ v ∈ S, (primeMultiplicity2 v a : ℝ) * mass2 v + ∑ v ∈ S, (primeMultiplicity2 v b : ℝ) * mass2 v +
      ∑ v ∈ S, (primeMultiplicity2 v (a + b) : ℝ) * mass2 v ≤
      ∑ v ∈ S, (m v : ℝ) * mass2 v + 3 * ∑ v ∈ S, ((min (primeMultiplicity2 v a) (primeMultiplicity2 v (a + b)) : ℕ) : ℝ) * mass2 v := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v hWitness => ?_
    have h : ((primeMultiplicity2 v a + primeMultiplicity2 v b + primeMultiplicity2 v (a + b) : ℕ) :
        ℝ) ≤ ((m v + 3 * min (primeMultiplicity2 v a) (primeMultiplicity2 v (a + b)) : ℕ) : ℝ) := by
      exact_mod_cast (hAux v hWitness).1
    have h' := mul_le_mul_of_nonneg_right h (total_nonneg v)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h'
    calc _ = ((primeMultiplicity2 v a : ℝ) + primeMultiplicity2 v b + primeMultiplicity2 v (a + b)) * mass2 v := by ring
      _ ≤ _ := h'
      _ = _ := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · rw [hWeightedSumEq2]
    linarith
  ·
    have hvx : ∀ v : HeightOneSpectrum (𝓞 F),
        v.valuation F ((a : F) / ((a + b : 𝓞 F) : F)) = v.intValuation a / v.intValuation (a + b) ∧
        v.valuation F ((a : F) / ((a + b : 𝓞 F) : F) - 1) = v.intValuation b / v.intValuation (a + b) := by
      intro v
      have e : (a : F) / ((a + b : 𝓞 F) : F) - 1 = ((-b : 𝓞 F) : F) / ((a + b : 𝓞 F) : F) := by
        rw [div_sub_one hcF]
        congr 1
        push_cast
        ring
      rw [e, map_div₀, map_div₀]
      refine ⟨?_, ?_⟩ <;>
        simp only [RingOfIntegers.coe_eq_algebraMap, HeightOneSpectrum.valuation_of_algebraMap, Valuation.map_neg]
    have hNLe2 : ∀ v : HeightOneSpectrum (𝓞 F), (v.valuation F ((a : F) / ((a + b : 𝓞 F) : F)) ≠ 1 ∨
        v.valuation F ((a : F) / ((a + b : 𝓞 F) : F) - 1) ≠ 1) → v ∈ S := by
      intro v hWitness
      by_contra hMem
      have h := mt (hS v).2 hMem
      have h3 : a + b ∉ v.asIdeal := fun h' => h (Ideal.mul_mem_left _ _ h')
      have h2 : b ∉ v.asIdeal := fun h' => h (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h'))
      have h1 : a ∉ v.asIdeal := fun h' => h (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h'))
      rw [← HeightOneSpectrum.intValuation_eq_one_iff] at h1 h2 h3
      obtain ⟨e1, e2⟩ := hvx v
      rw [e1, e2, h1, h2, h3, div_one] at hWitness
      simp at hWitness
    have hpos : ∀ v ∈ S, 1 ≤ m v → (v.valuation F ((a : F) / ((a + b : 𝓞 F) : F)) ≠ 1 ∨
        v.valuation F ((a : F) / ((a + b : 𝓞 F) : F) - 1) ≠ 1) := by
      intro v hWitness hm
      by_contra hcon
      push_neg at hcon
      obtain ⟨h1, h2⟩ := hcon
      obtain ⟨e1, e2⟩ := hvx v
      have hcSpec : v.intValuation (a + b) ≠ 0 := v.intValuation_ne_zero _ hc
      rw [e1, div_eq_one_iff_eq hcSpec, v.intValuation_eq_exp_neg_multiplicity ha,
        v.intValuation_eq_exp_neg_multiplicity hc, WithZero.exp_inj] at h1
      rw [e2, div_eq_one_iff_eq hcSpec, v.intValuation_eq_exp_neg_multiplicity hb,
        v.intValuation_eq_exp_neg_multiplicity hc, WithZero.exp_inj] at h2
      have := (hAux v hWitness).2.2 (by unfold primeMultiplicity2; omega) (by unfold primeMultiplicity2; omega)
      omega
    have hfin : {v : HeightOneSpectrum (𝓞 F) | v.valuation F ((a : F) / ((a + b : 𝓞 F) : F)) ≠ 1 ∨
        v.valuation F ((a : F) / ((a + b : 𝓞 F) : F) - 1) ≠ 1}.Finite :=
      S.finite_toSet.subset fun v hWitness => hNLe2 v hWitness
    have hRadicalLe2 : d * StatementData.logarithmicRadical2 ((a : F) / ((a + b : 𝓞 F) : F)) =
        ∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) | v.valuation F ((a : F) / ((a + b : 𝓞 F) : F)) ≠ 1 ∨
          v.valuation F ((a : F) / ((a + b : 𝓞 F) : F) - 1) ≠ 1}, Real.log (Ideal.absNorm v.asIdeal) := by
      unfold StatementData.logarithmicRadical2
      rw [← hd, mul_comm, div_mul_cancel₀ _ hdPos.ne']
      rfl
    rw [hRadicalLe2, finsum_mem_eq_finite_toFinset_sum _ hfin]
    calc ∑ v ∈ S, ((min (m v) 1 : ℕ) : ℝ) * mass2 v ≤ ∑ v ∈ S.filter (fun v => 1 ≤ m v), mass2 v := by
          rw [Finset.sum_filter]
          refine Finset.sum_le_sum fun v _ => ?_
          split_ifs with h
          · rw [Nat.min_eq_right h]; simp
          · have h0 : m v = 0 := by omega
            simp [h0]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun v hWitness => by
            rw [Finset.mem_filter] at hWitness
            rw [Set.Finite.mem_toFinset]
            exact hpos v hWitness.1 hWitness.2) (fun v _ _ => total_nonneg v)
  ·
    classical
    have hD : differentIdeal ℤ (𝓞 F) ≠ ⊥ := by
      intro h
      have hN := NumberField.absNorm_differentIdeal F (𝓞 F)
      rw [h, Ideal.absNorm_bot] at hN
      exact NumberField.discr_ne_zero F (Int.natAbs_eq_zero.mp hN.symm)
    have hT := Ideal.finite_factors (I := differentIdeal ℤ (𝓞 F)) hD
    have hSumD := sum_multiplicity_mass_eq_log_absNorm hD (S ∪ hT.toFinset)
      (fun v hWitness => Finset.mem_union_right _ (by rw [Set.Finite.mem_toFinset]; exact hWitness))
    calc ∑ v ∈ S, (differentOrder v : ℝ) * mass2 v ≤ ∑ v ∈ S ∪ hT.toFinset, (differentOrder v : ℝ) * mass2 v :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
            (fun v _ _ => mul_nonneg (Nat.cast_nonneg _) (total_nonneg v))
      _ = Real.log (Ideal.absNorm (differentIdeal ℤ (𝓞 F))) := hSumD
      _ = d * logRootDiscriminant F := by
          rw [NumberField.absNorm_differentIdeal F (𝓞 F), Nat.cast_natAbs, Int.cast_abs]
          unfold logRootDiscriminant
          rw [← hd, mul_comm, div_mul_cancel₀ _ hdPos.ne']

end ArithmeticCore.Flat.ExplicitAbc
