/- Reading edition
Develops algebraicity criteria for roots of quartics and curve relations, showing that a
transcendental curve coordinate forces transcendental ratios of parametrised octic
coordinates.
-/

import P.Arithmetic.E.ExceptionalQuadrupleFiniteness
import P.Arithmetic.P.PlaneOcticReductionStatements

noncomputable section

namespace ArithmeticCore.PlaneOctic2

open NumberField IsDedekindDomain Height Module ArithmeticCore.DiophantineExamples
    ArithmeticCore.DiophantineExamples.Field ArithmeticCore.PadicCubicGrowth ArithmeticCore.GaussNorm

section Reduction15

variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem isAlgebraic_of_quartic_root {x : L} (slotLabels finiteness_branch_of_auxiliary_results c2 c1 c0 :
    L) (hMulLeftLe : IsAlgebraic k slotLabels)
    (a3 : IsAlgebraic k finiteness_branch_of_auxiliary_results) (a2 : IsAlgebraic k c2) (a1 : IsAlgebraic k c1)
    (a0 : IsAlgebraic k c0) (hNonzero : slotLabels ≠ 0 ∨ finiteness_branch_of_auxiliary_results ≠ 0)
    (h : slotLabels * x ^ 4 + finiteness_branch_of_auxiliary_results * x ^ 3 + c2 * x ^ 2 + c1 * x + c0 = 0) : IsAlgebraic k x := by
  by_contra hx
  have ht : Transcendental (algebraicClosure k L) x := Transcendental.algebraicClosure hx
  let e : ∀ c : L, IsAlgebraic k c → algebraicClosure k L :=
    fun c hc => ⟨c, mem_algebraicClosure_iff.mpr hc⟩
  let p : Polynomial (algebraicClosure k L) :=
    Polynomial.C (e slotLabels hMulLeftLe) * Polynomial.X ^ 4 + Polynomial.C (e finiteness_branch_of_auxiliary_results a3) *
        Polynomial.X ^ 3 +
      Polynomial.C (e c2 a2) * Polynomial.X ^ 2 + Polynomial.C (e c1 a1) * Polynomial.X +
        Polynomial.C (e c0 a0)
  have hp : Polynomial.aeval x p = 0 := by simpa [p, e] using h
  have h0 := (transcendental_iff.mp ht) p hp
  have h4 : p.coeff 4 = e slotLabels hMulLeftLe := by simp [p]
  have h3 : p.coeff 3 = e finiteness_branch_of_auxiliary_results a3 := by simp [p]
  rw [h0, Polynomial.coeff_zero] at h4 h3
  rcases hNonzero with hNonzero | hNonzero
  · exact hNonzero (congrArg Subtype.val h4).symm
  · exact hNonzero (congrArg Subtype.val h3).symm

theorem not_transcendental_ratio_of_zero {a : Fin 4 → L} (h : ∀ i, a i = 0) : ¬ HasTranscendentalRatio k a := by
  rintro ⟨i, j, hij⟩
  exact hij (by rw [h i, zero_div]; exact isAlgebraic_zero)

theorem not_transcendental_ratio_of_pow_zero {N : ℕ} (hN : 0 < N) {a : Fin 4 → L}
    (σ : Equiv.Perm (Fin 4)) (h : ∀ i, a (σ i) ^ N = 0) : ¬ HasTranscendentalRatio k a :=
  not_transcendental_ratio_of_zero fun i => by
    have := h (σ.symm i)
    rw [σ.apply_symm_apply] at this
    exact (pow_eq_zero_iff hN.ne').mp this

theorem not_transcendental_ratio_of_algebraic {N : ℕ} (hN : 0 < N) {a : Fin 4 → L}
    (σ : Equiv.Perm (Fin 4)) (m : Fin 4) (hm : a (σ m) ≠ 0)
    (h : ∀ i, IsAlgebraic k (a (σ i) ^ N / a (σ m) ^ N)) : ¬ HasTranscendentalRatio k a := by
  have h' : ∀ i, IsAlgebraic k (a i / a (σ m)) := fun i => by
    have := h (σ.symm i)
    rw [σ.apply_symm_apply, ← div_pow] at this
    exact this.of_pow hN
  rintro ⟨i, j, hij⟩
  apply hij
  by_cases hj : a j = 0
  · rw [hj, div_zero]; exact isAlgebraic_zero
  have e : a i / a j = (a i / a (σ m)) * (a j / a (σ m))⁻¹ := by field_simp
  rw [e]
  exact (h' i).mul (h' j).inv

theorem octic_map_comm {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (u : Fin 4 → R) : planeOcticForm (fun i => f (u i)) = f (planeOcticForm u) := by
  simp [planeOcticForm, octicAuxiliaryPolynomial, map_ofNat f]

theorem curvePointMap_map_apply {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (P : R × R) (i : Fin 4) : ellipticToOctic (f P.1, f P.2) i = f (ellipticToOctic P i) := by
  fin_cases i <;> simp [ellipticToOctic, map_ofNat f]

theorem isAlgebraic_natCast2 {E : Type} [Field E] [Algebra k E] (n : ℕ) :
    IsAlgebraic k (n : E) := by
  simpa using isAlgebraic_algebraMap (R := k) (A := E) (n : k)

theorem isAlgebraic_curvePointMap {E : Type} [Field E] [Algebra k E] {P : E × E}
    (h1 : IsAlgebraic k P.1) (h2 : IsAlgebraic k P.2) (i : Fin 4) :
    IsAlgebraic k (ellipticToOctic P i) := by
  have c2 : IsAlgebraic k (2 : E) := by simpa using isAlgebraic_natCast2 (k := k) (E := E) 2
  have finiteness_branch_of_auxiliary_results : IsAlgebraic k (3 : E) := by simpa using isAlgebraic_natCast2 (k := k) (E := E) 3
  have hAlg32 : IsAlgebraic k (32 : E) := by
    simpa using isAlgebraic_natCast2 (k := k) (E := E) 32
  fin_cases i
  · exact (((h1.pow 2).add finiteness_branch_of_auxiliary_results).sub (c2.mul h2)).pow 2
  · exact (((h1.pow 2).add finiteness_branch_of_auxiliary_results).add (c2.mul h2)).pow 2
  · exact c2.neg.mul ((h1.add isAlgebraic_one).pow 4)
  · exact hAlg32.neg


theorem isAlgebraic_ofNat (n : ℕ) [n.AtLeastTwo] :
    IsAlgebraic k (OfNat.ofNat n : L) := by
  convert isAlgebraic_natCast2 (k := k) (E := L) n using 1

variable [CharZero L]

theorem algebraic_x_of_square_relation {x y w : L} (hxy : y ^ 2 = x ^ 3 + x + 2)
    (hw : IsAlgebraic k w) (hrel : (x ^ 2 + 3 - w) ^ 2 = 4 * y ^ 2) : IsAlgebraic k x := by
  refine isAlgebraic_of_quartic_root 1 (-4) (6 - 2 * w) (-4) ((3 - w) ^ 2 - 8)
    ?_ ?_ ?_ ?_ ?_ (Or.inl one_ne_zero) (by linear_combination hrel + 4 * hxy)
  all_goals
    repeat'
      first
      | exact isAlgebraic_one
      | assumption
      | apply isAlgebraic_ofNat
      | apply IsAlgebraic.neg
      | apply IsAlgebraic.add
      | apply IsAlgebraic.sub
      | apply IsAlgebraic.mul
      | apply IsAlgebraic.pow

theorem algebraic_x_of_linear_relation {x y r : L} (hxy : y ^ 2 = x ^ 3 + x + 2)
    (hr : IsAlgebraic k r) (hrel : (1 - r) * (x ^ 2 + 3) = 2 * (1 + r) * y) :
    IsAlgebraic k x := by
  refine isAlgebraic_of_quartic_root ((1 - r) ^ 2) (-4 * (1 + r) ^ 2) (6 * (1 - r) ^ 2)
    (-4 * (1 + r) ^ 2) (9 * (1 - r) ^ 2 - 8 * (1 + r) ^ 2) ?_ ?_ ?_ ?_ ?_ ?_
    (by linear_combination ((1 - r) * (x ^ 2 + 3) + 2 * (1 + r) * y) * hrel +
      4 * (1 + r) ^ 2 * hxy)
  rotate_left 5
  · by_contra hc
    push Not at hc
    obtain ⟨h1, h2⟩ := hc
    have : r = 1 := by
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1
      linear_combination -this
    rw [this] at h2
    norm_num at h2
  all_goals
    repeat'
      first
      | exact isAlgebraic_one
      | assumption
      | apply isAlgebraic_ofNat
      | apply IsAlgebraic.neg
      | apply IsAlgebraic.add
      | apply IsAlgebraic.sub
      | apply IsAlgebraic.mul
      | apply IsAlgebraic.pow

theorem algebraic_x_of_quadratic_relation {x y s : L} (hxy : y ^ 2 = x ^ 3 + x + 2)
    (hs : IsAlgebraic k s) (hrel : ((1 - s) * x ^ 2 - 2 * s * x + (3 - s)) ^ 2 = 4 * y ^ 2) :
    IsAlgebraic k x := by
  refine isAlgebraic_of_quartic_root ((1 - s) ^ 2) (-4 * s * (1 - s) - 4)
    (4 * s ^ 2 + 2 * (1 - s) * (3 - s)) (-4 * s * (3 - s) - 4) ((3 - s) ^ 2 - 8)
    ?_ ?_ ?_ ?_ ?_ ?_ (by linear_combination hrel + 4 * hxy)
  rotate_left 5
  · by_contra hc
    push Not at hc
    obtain ⟨h1, h2⟩ := hc
    have : s = 1 := by
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1
      linear_combination -this
    rw [this] at h2
    norm_num at h2
  all_goals
    repeat'
      first
      | exact isAlgebraic_one
      | assumption
      | apply isAlgebraic_ofNat
      | apply IsAlgebraic.neg
      | apply IsAlgebraic.add
      | apply IsAlgebraic.sub
      | apply IsAlgebraic.mul
      | apply IsAlgebraic.pow

theorem transcendental_curvePointMap_ratio {x y : L} (hxy : y ^ 2 = x ^ 3 + x + 2)
    (hxt : Transcendental k x) (i j : Fin 4) (hij : i ≠ j) :
    Transcendental k (ellipticToOctic (x, y) i / ellipticToOctic (x, y) j) := by
  have hX : x + 1 ≠ 0 := fun h => hxt (by
    have : x = -1 := by linear_combination h
    rw [this]; exact isAlgebraic_one.neg)
  have swapLabel : ∀ p q : L, IsAlgebraic k (p / q) → IsAlgebraic k (q / p) := fun p q h => by
    rw [← inv_div]; exact h.inv
  have c2 : IsAlgebraic k (2 : L) := by simpa using isAlgebraic_natCast2 (k := k) (E := L) 2
  have hSmallConst : IsAlgebraic k (16 : L) := by
    simpa using isAlgebraic_natCast2 (k := k) (E := L) 16
  have hAlg32 : IsAlgebraic k (32 : L) := by
    simpa using isAlgebraic_natCast2 (k := k) (E := L) 32
  have p0 : ellipticToOctic (x, y) 0 = (x ^ 2 + 3 - 2 * y) ^ 2 := rfl
  have p1 : ellipticToOctic (x, y) 1 = (x ^ 2 + 3 + 2 * y) ^ 2 := rfl
  have p2 : ellipticToOctic (x, y) 2 = -2 * (x + 1) ^ 4 := rfl
  have hStep16 : ellipticToOctic (x, y) 3 = -32 := rfl
  have hKey23 : IsAlgebraic k (ellipticToOctic (x, y) 2 / ellipticToOctic (x, y) 3) → IsAlgebraic k x := fun h => by
    rw [p2, hStep16] at h
    have h1 : IsAlgebraic k ((x + 1) ^ 4) := by
      have e : (x + 1) ^ 4 = 16 * (-2 * (x + 1) ^ 4 / -32) := by ring
      rw [e]; exact hSmallConst.mul h
    have e : x = (x + 1) - 1 := by ring
    rw [e]; exact (h1.of_pow (by norm_num)).sub isAlgebraic_one
  have hKeyZeroThree : IsAlgebraic k (ellipticToOctic (x, y) 0 / ellipticToOctic (x, y) 3) → IsAlgebraic k x := fun h => by
    rw [p0, hStep16] at h
    have hw : IsAlgebraic k (x ^ 2 + 3 - 2 * y) := by
      have e : (x ^ 2 + 3 - 2 * y) ^ 2 = -32 * ((x ^ 2 + 3 - 2 * y) ^ 2 / -32) := by ring
      exact IsAlgebraic.of_pow two_pos (by rw [e]; exact hAlg32.neg.mul h)
    exact algebraic_x_of_square_relation hxy hw (by ring)
  have hRatio11 : IsAlgebraic k (ellipticToOctic (x, y) 1 / ellipticToOctic (x, y) 3) → IsAlgebraic k x := fun h => by
    rw [p1, hStep16] at h
    have hw : IsAlgebraic k (x ^ 2 + 3 + 2 * y) := by
      have e : (x ^ 2 + 3 + 2 * y) ^ 2 = -32 * ((x ^ 2 + 3 + 2 * y) ^ 2 / -32) := by ring
      exact IsAlgebraic.of_pow two_pos (by rw [e]; exact hAlg32.neg.mul h)
    exact algebraic_x_of_square_relation hxy hw (by ring)
  have hKeyZeroOne : IsAlgebraic k (ellipticToOctic (x, y) 0 / ellipticToOctic (x, y) 1) → IsAlgebraic k x := fun h => by
    rw [p0, p1, ← div_pow] at h
    by_cases hw1 : x ^ 2 + 3 + 2 * y = 0
    · exact algebraic_x_of_square_relation (w := 0) hxy isAlgebraic_zero
        (by linear_combination (x ^ 2 + 3 - 2 * y) * hw1)
    · have hr := div_mul_cancel₀ (x ^ 2 + 3 - 2 * y) hw1
      exact algebraic_x_of_linear_relation hxy (h.of_pow two_pos) (by linear_combination -hr)
  have hKey02 : IsAlgebraic k (ellipticToOctic (x, y) 0 / ellipticToOctic (x, y) 2) → IsAlgebraic k x := fun h => by
    rw [p0, p2] at h
    set s := (x ^ 2 + 3 - 2 * y) / (x + 1) ^ 2 with hsDef2
    have hSqrtLe4 : s ^ 2 = -2 * ((x ^ 2 + 3 - 2 * y) ^ 2 / (-2 * (x + 1) ^ 4)) := by
      rw [hsDef2]; field_simp
    have hs : s * (x + 1) ^ 2 = x ^ 2 + 3 - 2 * y := div_mul_cancel₀ _ (pow_ne_zero 2 hX)
    refine algebraic_x_of_quadratic_relation hxy (s := s)
      (IsAlgebraic.of_pow two_pos (by rw [hSqrtLe4]; exact c2.neg.mul h)) ?_
    linear_combination -((1 - s) * x ^ 2 - 2 * s * x + (3 - s) + 2 * y) * hs
  have hPair12Aux : IsAlgebraic k (ellipticToOctic (x, y) 1 / ellipticToOctic (x, y) 2) → IsAlgebraic k x := fun h => by
    rw [p1, p2] at h
    set s := (x ^ 2 + 3 + 2 * y) / (x + 1) ^ 2 with hsDef2
    have hSqrtLe4 : s ^ 2 = -2 * ((x ^ 2 + 3 + 2 * y) ^ 2 / (-2 * (x + 1) ^ 4)) := by
      rw [hsDef2]; field_simp
    have hs : s * (x + 1) ^ 2 = x ^ 2 + 3 + 2 * y := div_mul_cancel₀ _ (pow_ne_zero 2 hX)
    refine algebraic_x_of_quadratic_relation hxy (s := s)
      (IsAlgebraic.of_pow two_pos (by rw [hSqrtLe4]; exact c2.neg.mul h)) ?_
    linear_combination -((1 - s) * x ^ 2 - 2 * s * x + (3 - s) - 2 * y) * hs
  intro h
  apply hxt
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd rfl hij
    | exact hKeyZeroOne h | exact hKey02 h | exact hKeyZeroThree h | exact hPair12Aux h | exact hRatio11 h | exact hKey23 h
    | exact hKeyZeroOne (swapLabel _ _ h) | exact hKey02 (swapLabel _ _ h) | exact hKeyZeroThree (swapLabel _ _ h)
    | exact hPair12Aux (swapLabel _ _ h) | exact hRatio11 (swapLabel _ _ h) | exact hKey23 (swapLabel _ _ h)

end Reduction15

theorem transcendental_case_input : OcticRigidityFromGenusObstruction := by
  intro hRightInvertible hEquivCriterion hRadical5 k L _ _ _ _ N a hN hC hg hMain17 hsum hPEq11
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  obtain ⟨j, hj⟩ := hPEq11
  set σ := swapOneSucc j with hσ
  have hNBound : 0 < N := by omega
  let b : Fin 4 → L := fun i => a (σ i) ^ N
  have hSumZero7 : ∑ i, b i = 0 := (Equiv.sum_comp σ (fun i => a i ^ N)).trans hsum
  have hbo : planeOcticForm b = 0 := hj
  let f := algebraMap L (AlgebraicClosure L)
  have : CharZero (AlgebraicClosure L) := charZero_of_injective_algebraMap f.injective
  obtain ⟨c, hc⟩ := (hRightInvertible (AlgebraicClosure L) (fun i => f (b i))).mp
    ⟨by rw [← map_sum, hSumZero7, map_zero], by rw [octic_map_comm, hbo, map_zero]⟩
  have hZeroTerm : (∀ i, b i = 0) → False := fun h =>
    not_transcendental_ratio_of_pow_zero hNBound σ h hMain17
  have c2 : IsAlgebraic k (2 : L) := by simpa using isAlgebraic_natCast2 (k := k) (E := L) 2
  have hAlg32 : IsAlgebraic k (32 : L) := by
    simpa using isAlgebraic_natCast2 (k := k) (E := L) 32
  rcases hc with hc | ⟨P, hP, hc⟩
  · exfalso
    have e0 : f (b 0) = c * 1 := congrFun hc 0
    have e1 : f (b 1) = c * 1 := congrFun hc 1
    have e2 : f (b 2) = c * -2 := congrFun hc 2
    have e3 : f (b 3) = c * 0 := congrFun hc 3
    have first_index_card_le_two_pow_T : b 3 = 0 := f.injective (by rw [e3, mul_zero, map_zero])
    have b1 : b 1 = b 0 := f.injective (by rw [e1, e0])
    have b2 : b 2 = -2 * b 0 := f.injective (by rw [e2, map_mul, e0, map_neg, map_ofNat]; ring)
    by_cases h0 : b 0 = 0
    · apply hZeroTerm
      intro i
      fin_cases i
      · exact h0
      · exact b1.trans h0
      · exact b2.trans (by rw [h0, mul_zero])
      · exact first_index_card_le_two_pow_T
    · have hm : a (σ 0) ≠ 0 := fun h => h0 (by show a (σ 0) ^ N = 0; rw [h, zero_pow hNBound.ne'])
      refine not_transcendental_ratio_of_algebraic hNBound σ 0 hm (fun i => ?_) hMain17
      fin_cases i
      · show IsAlgebraic k (b 0 / b 0); rw [div_self h0]; exact isAlgebraic_one
      · show IsAlgebraic k (b 1 / b 0); rw [b1, div_self h0]; exact isAlgebraic_one
      · show IsAlgebraic k (b 2 / b 0); rw [b2, mul_div_assoc, div_self h0, mul_one]
        exact c2.neg
      · show IsAlgebraic k (b 3 / b 0); rw [first_index_card_le_two_pow_T, zero_div]; exact isAlgebraic_zero
  · have e : ∀ i, f (b i) = c * ellipticToOctic P i := fun i => congrFun hc i
    have h32 : ellipticToOctic P 3 = -32 := rfl
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hZeroTerm fun i => f.injective (by rw [e i, zero_mul, map_zero])
    have hBBound : b 3 ≠ 0 := by
      intro h
      have := e 3
      rw [h, map_zero, h32] at this
      exact hc0 (by linear_combination this / 32)
    have hCubeLe : a (σ 3) ≠ 0 := fun h => hBBound (by show a (σ 3) ^ N = 0; rw [h, zero_pow hNBound.ne'])
    let v : Fin 4 → L := fun i => -32 * b i / b 3
    have hWitness : ∀ i, ellipticToOctic P i = f (v i) := by
      intro i
      show ellipticToOctic P i = f (-32 * b i / b 3)
      simp only [map_div₀, map_mul, map_neg, map_ofNat]
      rw [e i, e 3, h32, eq_div_iff (mul_ne_zero hc0 (by norm_num))]
      ring
    have hwAux7 : ∀ i, IsAlgebraic k (v i) → IsAlgebraic k (a (σ i) ^ N / a (σ 3) ^ N) := by
      intro i h
      have e' : a (σ i) ^ N / a (σ 3) ^ N = (-32 : L)⁻¹ * v i := by
        show b i / b 3 = (-32 : L)⁻¹ * (-32 * b i / b 3)
        rw [mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ (by norm_num), one_mul]
      rw [e']
      exact hAlg32.neg.inv.mul h
    obtain ⟨d, hdNonneg, hd⟩ := hEquivCriterion
    by_cases hdP : Polynomial.aeval P.1 d = 0
    · exfalso
      have hIsAlgebraic : IsAlgebraic ℚ P.1 := ⟨d, hdNonneg, hdP⟩
      have h1 : IsAlgebraic k P.1 := hIsAlgebraic.tower_top k
      have hAlgTwo : IsAlgebraic k (2 : AlgebraicClosure L) := by
        simpa using isAlgebraic_natCast2 (k := k) (E := AlgebraicClosure L) 2
      have h2 : IsAlgebraic k P.2 := IsAlgebraic.of_pow two_pos (by
        rw [show P.2 ^ 2 = P.1 ^ 3 + P.1 + 2 from hP]
        exact ((h1.pow 3).add h1).add hAlgTwo)
      have hNormLe : ∀ i, IsAlgebraic k (v i) := fun i => (isAlgebraic_algebraMap_iff f.injective).mp
        (by rw [← hWitness i]; exact isAlgebraic_curvePointMap h1 h2 i)
      exact not_transcendental_ratio_of_algebraic hNBound σ 3 hCubeLe (fun i => hwAux7 i (hNormLe i)) hMain17
    obtain ⟨hx, hy⟩ := hd (AlgebraicClosure L) f.fieldRange P hP hdP
      (fun i => RingHom.mem_fieldRange.mpr ⟨v i, (hWitness i).symm⟩)
    obtain ⟨x, hx⟩ := RingHom.mem_fieldRange.mp hx
    obtain ⟨y, hy⟩ := RingHom.mem_fieldRange.mp hy
    have hxy : y ^ 2 = x ^ 3 + x + 2 := f.injective (by
      simp only [map_pow, map_add, map_ofNat]
      rw [hx, hy]
      exact hP)
    have hvAux6 : ∀ i, ellipticToOctic (x, y) i = v i := fun i => f.injective (by
      rw [← curvePointMap_map_apply, ← hWitness]
      congr 1
      exact Prod.ext hx hy)
    have hxt : Transcendental k x := fun hxa => by
      have hya : IsAlgebraic k y := IsAlgebraic.of_pow two_pos (by
        rw [hxy]; exact ((hxa.pow 3).add hxa).add c2)
      exact not_transcendental_ratio_of_algebraic hNBound σ 3 hCubeLe
        (fun i => hwAux7 i (hvAux6 i ▸ isAlgebraic_curvePointMap (P := (x, y)) hxa hya i)) hMain17
    have hX : x + 1 ≠ 0 := fun h => hxt (by
      have : x = -1 := by linear_combination h
      rw [this]; exact isAlgebraic_one.neg)
    have hz : (a (σ 2) / a (σ 3)) ^ N = (x + 1) ^ 4 / 16 := by
      rw [div_pow]
      have h2 : -2 * (x + 1) ^ 4 = -32 * b 2 / b 3 := hvAux6 2
      change b 2 / b 3 = _
      rw [eq_div_iff hBBound] at h2
      rw [div_eq_div_iff hBBound (by norm_num)]
      linear_combination h2 / 2
    rcases (show N = 7 ∨ N = 8 ∨ 9 ≤ N by omega) with h7 | hMulLe33 | hGrowth
    · exfalso
      have := hRadical5 k L (x, y) ((a (σ 2) / a (σ 3)) ^ 2 / (x + 1)) (1 / 256) 1 7 hC hxy hxt
        (by norm_num) (by norm_num) (by norm_num) (by
          rw [h7] at hz
          rw [Algebra.smul_def, div_pow, ← pow_mul, show 2 * 7 = 7 * 2 by norm_num, pow_mul, hz]
          dsimp only
          simp only [map_div₀, map_one, map_ofNat, pow_one]
          field_simp
          ring)
      omega
    · refine ⟨hMulLe33, ?_⟩
      subst hMulLe33
      intro i j hij
      have key : ∀ i' j', i' ≠ j' → Transcendental k (a (σ i') / a (σ j')) := by
        intro i' j' hij' halg
        have hInvPow8 : IsAlgebraic k (b i' / b j') := by
          have := halg.pow 8
          rwa [div_pow] at this
        have e' : b i' / b j' = ellipticToOctic (x, y) i' / ellipticToOctic (x, y) j' := by
          rw [hvAux6, hvAux6]
          show b i' / b j' = (-32 * b i' / b 3) / (-32 * b j' / b 3)
          rw [div_div_div_cancel_right₀ hBBound, mul_div_mul_left _ _ (by norm_num : (-32 : L) ≠ 0)]
        exact transcendental_curvePointMap_ratio hxy hxt i' j' hij' (e' ▸ hInvPow8)
      have := key (σ.symm i) (σ.symm j) (fun h => hij (σ.symm.injective h))
      simpa using this
    · exfalso
      have := hRadical5 k L (x, y) (a (σ 2) / a (σ 3)) (1 / 16) 4 N hC hxy hxt
        (by norm_num) (by norm_num) (by omega) (by
          rw [hz, Algebra.smul_def]
          dsimp only
          simp only [map_div₀, map_one, map_ofNat]
          ring)
      omega

end ArithmeticCore.PlaneOctic2
