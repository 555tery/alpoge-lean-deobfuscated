/- Reading edition
Tracks degree bounds with prescribed top coefficients through polynomial arithmetic and
Wronskians, then uses the rational form of the shifted abscissa to show coordinate
nonvanishing and that a finite subgroup is determined by its data.
-/

import Mathlib
import P.AdditionalResults.S.SubgroupIsogenyCoordinateIdentities

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.V.CoordinateDetermination

open Polynomial

noncomputable section

variable {K : Type*} [Field K]

def degLeCoeff (p : K[X]) (d : ℕ) (c : K) : Prop := p.natDegree ≤ d ∧ p.coeff d = c

theorem degLeCoeff_mul {p q : K[X]} {a b : ℕ} {α β : K} (hp : degLeCoeff p a α) (hq : degLeCoeff q b β) :
    degLeCoeff (p * q) (a + b) (α * β) :=
  ⟨natDegree_mul_le_of_le hp.1 hq.1, by rw [coeff_mul_add_eq_of_natDegree_le hp.1 hq.1, hp.2, hq.2]⟩

theorem degLeCoeff_add {p q : K[X]} {d : ℕ} {α β : K} (hp : degLeCoeff p d α) (hq : degLeCoeff q d β) :
    degLeCoeff (p + q) d (α + β) :=
  ⟨(natDegree_add_le p q).trans (max_le hp.1 hq.1), by rw [coeff_add, hp.2, hq.2]⟩

theorem degLeCoeff_sub {p q : K[X]} {d : ℕ} {α β : K} (hp : degLeCoeff p d α) (hq : degLeCoeff q d β) :
    degLeCoeff (p - q) d (α - β) :=
  ⟨(natDegree_sub_le p q).trans (max_le hp.1 hq.1), by rw [coeff_sub, hp.2, hq.2]⟩

theorem degLeCoeff_zero_of_lt {p : K[X]} {d : ℕ} (h : p.natDegree < d) : degLeCoeff p d 0 :=
  ⟨h.le, coeff_eq_zero_of_natDegree_lt h⟩

theorem degLeCoeff_succ_zero {p : K[X]} {d : ℕ} {α : K} (h : degLeCoeff p d α) : degLeCoeff p (d + 1) 0 :=
  degLeCoeff_zero_of_lt (Nat.lt_succ_of_le h.1)

theorem degLeCoeff_congr {p : K[X]} {d d' : ℕ} {α α' : K} (h : degLeCoeff p d α) (hd : d = d') (ha : α = α') :
    degLeCoeff p d' α' := hd ▸ ha ▸ h

theorem degLeCoeff_C (a : K) : degLeCoeff (C a) 0 a := ⟨(natDegree_C a).le, coeff_C_zero⟩

theorem degLeCoeff_X : degLeCoeff (X : K[X]) 1 1 := ⟨natDegree_X_le, coeff_X_one⟩

theorem degLeCoeff_of_monic {p : K[X]} (h : p.Monic) : degLeCoeff p p.natDegree 1 := ⟨le_rfl, h⟩

theorem degLeCoeff_zero_poly {d : ℕ} {α : K} (h : degLeCoeff (0 : K[X]) d α) : α = 0 := by
  rw [← h.2, coeff_zero]

theorem degLeCoeff_derivative_mul {p q : K[X]} {a b D : ℕ} {α β : K} (hp : degLeCoeff p a α) (hq : degLeCoeff q b β)
    (hD : D + 1 = a + b) : degLeCoeff (derivative p * q) D ((a : K) * α * β) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have : derivative p = 0 := derivative_of_natDegree_zero (Nat.le_zero.1 hp.1)
    rw [this, zero_mul]; simp only [Nat.cast_zero, zero_mul]
    exact ⟨by simp, by simp⟩
  · have hd : degLeCoeff (derivative p) (a - 1) ((a : K) * α) := by
      refine ⟨(natDegree_derivative_le p).trans (Nat.sub_le_sub_right hp.1 1), ?_⟩
      rw [coeff_derivative, Nat.sub_add_cancel ha, hp.2]
      rw [show ((a - 1 : ℕ) : K) + 1 = a by rw [Nat.cast_sub ha]; simp]
      ring
    exact degLeCoeff_congr (degLeCoeff_mul hd hq) (by omega) (by ring)

theorem degLeCoeff_wronskian {p q : K[X]} {a b D : ℕ} {α β : K} (hp : degLeCoeff p a α) (hq : degLeCoeff q b β)
    (hD : D + 1 = a + b) :
    degLeCoeff (derivative p * q - p * derivative q) D (((a : K) - b) * α * β) := by
  have h1 := degLeCoeff_derivative_mul hp hq hD
  have h2 := degLeCoeff_derivative_mul hq hp (D := D) (by omega)
  rw [show p * derivative q = derivative q * p by ring]
  exact degLeCoeff_congr (degLeCoeff_sub h1 h2) rfl (by ring)

theorem ratFuncDerivative_div (p q : K[X]) (hq : q ≠ 0) :
    ratFuncDerivative (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) =
      algebraMap K[X] (RatFunc K) (derivative p * q - p * derivative q) /
        (algebraMap K[X] (RatFunc K) q) ^ 2 := by
  set z := algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q with hzDef
  have hWitness : z.denom ≠ 0 := RatFunc.denom_ne_zero z
  have hq' := RatFunc.algebraMap_ne_zero hq
  have hv' := RatFunc.algebraMap_ne_zero hWitness
  have key : z.num * q = p * z.denom := by
    apply RatFunc.algebraMap_injective K
    have hz := RatFunc.num_div_denom z
    rw [hzDef, div_eq_div_iff hv' hq'] at hz
    rw [map_mul, map_mul]; exact hz
  have hDerivativeEq := congrArg derivative key
  simp only [derivative_mul] at hDerivativeEq
  unfold ratFuncDerivative
  rw [div_eq_div_iff (pow_ne_zero 2 hv') (pow_ne_zero 2 hq'), ← map_pow, ← map_pow, ← map_mul,
    ← map_mul]
  congr 1
  linear_combination (z.denom * q) * hDerivativeEq - (derivative z.denom * q + derivative q * z.denom) * key

theorem ratFuncDerivative_sub (z w : RatFunc K) : ratFuncDerivative (z - w) = ratFuncDerivative z - ratFuncDerivative w := by
  obtain ⟨u, v, hWitness, rfl⟩ : ∃ u v : K[X], v ≠ 0 ∧
      z = algebraMap K[X] (RatFunc K) u / algebraMap K[X] (RatFunc K) v :=
    ⟨_, _, RatFunc.denom_ne_zero z, (RatFunc.num_div_denom z).symm⟩
  obtain ⟨u', v', hDenomNeZero, rfl⟩ : ∃ u v : K[X], v ≠ 0 ∧
      w = algebraMap K[X] (RatFunc K) u / algebraMap K[X] (RatFunc K) v :=
    ⟨_, _, RatFunc.denom_ne_zero w, (RatFunc.num_div_denom w).symm⟩
  have h1 := RatFunc.algebraMap_ne_zero hWitness
  have h2 := RatFunc.algebraMap_ne_zero hDenomNeZero
  have e : algebraMap K[X] (RatFunc K) u / algebraMap K[X] (RatFunc K) v -
      algebraMap K[X] (RatFunc K) u' / algebraMap K[X] (RatFunc K) v' =
      algebraMap K[X] (RatFunc K) (u * v' - v * u') / algebraMap K[X] (RatFunc K) (v * v') := by
    rw [div_sub_div _ _ h1 h2]; simp only [map_mul, map_sub]
  rw [e, ratFuncDerivative_div _ _ (mul_ne_zero hWitness hDenomNeZero), ratFuncDerivative_div _ _ hWitness, ratFuncDerivative_div _ _ hDenomNeZero]
  simp only [derivative_mul, map_sub, map_mul, map_add]
  field_simp
  ring

theorem sum_proper_fractions_proper {ι : Type*} (s : Finset ι) (h : ι → RatFunc K)
    (hh : ∀ i ∈ s, ∃ u v : K[X], v.Monic ∧ u.degree < v.degree ∧
      h i = algebraMap K[X] (RatFunc K) u / algebraMap K[X] (RatFunc K) v) :
    ∃ U B : K[X], B.Monic ∧ U.degree < B.degree ∧
      ∑ i ∈ s, h i = algebraMap K[X] (RatFunc K) U / algebraMap K[X] (RatFunc K) B := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 1, monic_one, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨U, B, hB, hSpan24, hs⟩ := ih (fun i hi => hh i (Finset.mem_insert_of_mem hi))
    obtain ⟨u, v, hWitness, huv, hi⟩ := hh a (Finset.mem_insert_self a s)
    refine ⟨u * B + U * v, v * B, hWitness.mul hB, ?_, ?_⟩
    · have hB0 : B.degree ≠ ⊥ := degree_ne_bot.2 hB.ne_zero
      have hVDegreeNeBot : v.degree ≠ ⊥ := degree_ne_bot.2 hWitness.ne_zero
      refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · rw [degree_mul, degree_mul]; exact WithBot.add_lt_add_right hB0 huv
      · rw [degree_mul, degree_mul, add_comm v.degree]; exact WithBot.add_lt_add_right hVDegreeNeBot hSpan24
    · rw [Finset.sum_insert ha, hs, hi, div_add_div _ _ (RatFunc.algebraMap_ne_zero hWitness.ne_zero)
        (RatFunc.algebraMap_ne_zero hB.ne_zero)]
      simp only [map_mul, map_add]
      ring

theorem monic_eq_of_wronskian_zero {P Q : K[X]} [CharZero K] (hP : P.Monic) (hQ : Q.Monic)
    (h : derivative P * Q = P * derivative Q) : P = Q := by
  have hNatDegreeEq : P.natDegree = Q.natDegree := by
    rcases Nat.eq_zero_or_pos (P.natDegree + Q.natDegree) with h0 | h0
    · omega
    · have t := degLeCoeff_wronskian (degLeCoeff_of_monic hP) (degLeCoeff_of_monic hQ) (D := P.natDegree + Q.natDegree - 1) (by omega)
      rw [h, sub_self] at t
      have := degLeCoeff_zero_poly t
      simp only [mul_one, sub_eq_zero, Nat.cast_inj] at this
      exact this
  by_contra hNonzero
  have hW : P - Q ≠ 0 := sub_ne_zero.2 hNonzero
  have hlt : (P - Q).degree < P.degree :=
    degree_sub_lt_left (by rw [degree_eq_natDegree hP.ne_zero, degree_eq_natDegree hQ.ne_zero, hNatDegreeEq])
      hP.ne_zero (by rw [hP.leadingCoeff, hQ.leadingCoeff])
  have hj : (P - Q).natDegree < Q.natDegree := by
    rw [← hNatDegreeEq]; exact natDegree_lt_natDegree hW hlt
  have hDiffLeadingCoeff : degLeCoeff (P - Q) (P - Q).natDegree (P - Q).leadingCoeff := ⟨le_rfl, rfl⟩
  have t := degLeCoeff_wronskian hDiffLeadingCoeff (degLeCoeff_of_monic hQ) (D := (P - Q).natDegree + Q.natDegree - 1)
    (by omega)
  have e : derivative (P - Q) * Q - (P - Q) * derivative Q = 0 := by
    rw [derivative_sub]; linear_combination h
  rw [e] at t
  have := degLeCoeff_zero_poly t
  rw [mul_one, mul_eq_zero, sub_eq_zero, Nat.cast_inj] at this
  rcases this with h1 | h1
  · omega
  · exact hW (leadingCoeff_eq_zero.1 h1)


section AlgebraicCurveData

variable {SampleDomain : Type} [Field SampleDomain] [CharZero SampleDomain] [DecidableEq SampleDomain]

theorem nonzeroPoints_finite (l : SampleDomain) (C : AddSubgroup (legendreCurveAt l).toAffine.Point) [Finite C] :
    (nonzeroSubgroupPoints l C).Finite :=
  Set.Finite.subset (@Set.toFinite _ (C : Set (legendreCurveAt l).toAffine.Point) (inferInstanceAs (Finite C)))
    Set.sdiff_subset

theorem term_is_proper_fraction (a b c : SampleDomain) : ∃ u v : SampleDomain[X], v.Monic ∧ u.degree < v.degree ∧
    algebraMap SampleDomain (RatFunc SampleDomain) a / (RatFunc.X - algebraMap SampleDomain (RatFunc SampleDomain) b) +
      2 * algebraMap SampleDomain (RatFunc SampleDomain) c / (RatFunc.X - algebraMap SampleDomain (RatFunc SampleDomain) b) ^ 2 =
    algebraMap SampleDomain[X] (RatFunc SampleDomain) u / algebraMap SampleDomain[X] (RatFunc SampleDomain) v := by
  refine ⟨C a * (X - C b) + C (2 * c), (X - C b) ^ 2, (monic_X_sub_C b).pow 2, ?_, ?_⟩
  · have h1 : (C a * (X - C b) + C (2 * c)).degree ≤ 1 := by compute_degree
    refine h1.trans_lt ?_
    rw [degree_pow, degree_X_sub_C]
    decide
  · have hNonzero : (RatFunc.X - algebraMap SampleDomain (RatFunc SampleDomain) b) ≠ 0 := by
      rw [← RatFunc.algebraMap_X, RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C, ← map_sub]
      exact RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero b)
    simp only [map_add, map_mul, map_sub, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
      ← RatFunc.algebraMap_eq_C, map_ofNat]
    field_simp

theorem shiftedX_eq_proper_form (l : SampleDomain) (C : AddSubgroup (legendreCurveAt l).toAffine.Point) [Finite C] :
    ∃ U B : SampleDomain[X], B.Monic ∧ U.degree < B.degree ∧
      translationSum l C = algebraMap SampleDomain[X] (RatFunc SampleDomain) (X * B + U) / algebraMap SampleDomain[X] (RatFunc SampleDomain) B := by
  obtain ⟨U, B, hB, hSpan24, hs⟩ := sum_proper_fractions_proper (nonzeroPoints_finite l C).toFinset
    (fun T => algebraMap SampleDomain (RatFunc SampleDomain) ((derivative (f l)).eval (pointX2 T)) /
        (RatFunc.X - algebraMap SampleDomain (RatFunc SampleDomain) (pointX2 T)) +
      2 * algebraMap SampleDomain (RatFunc SampleDomain) ((f l).eval (pointX2 T)) /
        (RatFunc.X - algebraMap SampleDomain (RatFunc SampleDomain) (pointX2 T)) ^ 2) (fun T _ => term_is_proper_fraction _ _ _)
  refine ⟨U, B, hB, hSpan24, ?_⟩
  rw [translationSum, finsum_mem_eq_finite_toFinset_sum _ (nonzeroPoints_finite l C), hs, map_add, map_mul,
    RatFunc.algebraMap_X, add_div, mul_div_cancel_right₀ _ (RatFunc.algebraMap_ne_zero hB.ne_zero)]

theorem monic4 (l : SampleDomain) (C : AddSubgroup (legendreCurveAt l).toAffine.Point) [Finite C] : (subgroupXProduct l C).Monic := by
  rw [subgroupXProduct, finprod_mem_eq_finite_toFinset_prod _ (nonzeroPoints_finite l C)]
  exact monic_prod_of_monic _ _ (fun T _ => monic_X_sub_C _)

theorem eval_eq_zero_iff_exists_xCoord (l : SampleDomain) (C : AddSubgroup (legendreCurveAt l).toAffine.Point) [Finite C] (t : SampleDomain) :
    (subgroupXProduct l C).eval t = 0 ↔ ∃ T ∈ nonzeroSubgroupPoints l C, t = pointX2 T := by
  rw [subgroupXProduct, finprod_mem_eq_finite_toFinset_prod _ (nonzeroPoints_finite l C), eval_prod,
    Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

theorem degLeCoeff_legendre_cubic (l : SampleDomain) : degLeCoeff (f l) 3 1 := by
  have h1 : degLeCoeff (X - 1 : SampleDomain[X]) 1 1 :=
    degLeCoeff_congr (degLeCoeff_sub degLeCoeff_X (degLeCoeff_zero_of_lt (p := (1 : SampleDomain[X])) (by simp))) rfl (by ring)
  have h2 : degLeCoeff (X - C l) 1 1 := degLeCoeff_congr (degLeCoeff_sub degLeCoeff_X (degLeCoeff_zero_of_lt (by simp))) rfl (by ring)
  exact degLeCoeff_congr (degLeCoeff_mul (degLeCoeff_mul degLeCoeff_X h1) h2) rfl (by ring)

theorem legendre_cubic_squarefree {l : SampleDomain} (hNe19 : l ≠ 0) (hNeZero33 : l ≠ 1) : Squarefree (f l) := by
  have e : f l = (X - C 0) * (X - C 1) * (X - C l) := by simp [f]
  rw [e]
  refine Separable.squarefree ((separable_X_sub_C.mul separable_X_sub_C ?_).mul separable_X_sub_C ?_)
  · exact isCoprime_X_sub_C_of_isUnit_sub (by norm_num : (0 : SampleDomain) - 1 ≠ 0).isUnit
  · exact IsCoprime.mul_left
      (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 (Ne.symm hNe19)).isUnit)
      (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 (Ne.symm hNeZero33)).isUnit)

theorem card_cast_ne_zero4 (l : SampleDomain) (C : AddSubgroup (legendreCurveAt l).toAffine.Point) [Finite C] :
    (legendreSubgroupCard l C : SampleDomain) ≠ 0 :=
  Nat.cast_ne_zero.2 (Nat.card_pos (α := C)).ne'

end AlgebraicCurveData

theorem hDvdFactor [CharZero K] {f A B : K[X]} (c : K) (hf : Squarefree f) (hcop : IsCoprime A B)
    (hA : 0 < A.natDegree)
    (h : f * (derivative A * B - A * derivative B) ^ 2 = A ^ 2 * (A + C c * B) * B) : False := by
  have hANe4 : A ≠ 0 := by rintro rfl; simp at hA
  have hANotUnit : ¬ IsUnit A := fun hu => by
    rw [natDegree_eq_zero_of_isUnit hu] at hA; exact lt_irrefl 0 hA
  obtain ⟨π, hπ, hPiDvdA⟩ := WfDvdMonoid.exists_irreducible_factor hANotUnit hANe4
  obtain ⟨k, u, hu, hAFactor⟩ := WfDvdMonoid.max_power_factor hANe4 hπ
  have hPiNotDvdB : ¬ π ∣ B := fun hB => hπ.not_isUnit (hcop.isUnit_of_dvd' hPiDvdA hB)
  have hp : Prime π := hπ.prime
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := by
    rcases k with _ | j
    · exfalso; rw [pow_zero, one_mul] at hAFactor; exact hu (hAFactor ▸ hPiDvdA)
    · exact ⟨j, rfl⟩
  set w := C ((j : K) + 1) * derivative π * u * B + π * (derivative u * B - u * derivative B)
    with hw
  have hW : derivative A * B - A * derivative B = π ^ j * w := by
    rw [hAFactor, hw]
    simp only [derivative_mul, derivative_pow, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring
  have hPiNotDvdW : ¬ π ∣ w := by
    intro hd
    have h1 : π ∣ C ((j : K) + 1) * derivative π * u * B := by
      have := dvd_sub hd (dvd_mul_right π (derivative u * B - u * derivative B))
      rwa [hw, add_sub_cancel_right] at this
    have hPiNatDegreePos : 0 < π.natDegree := natDegree_pos_iff_degree_pos.2 (degree_pos_of_irreducible hπ)
    rcases hp.dvd_or_dvd h1 with h1 | h1
    · rcases hp.dvd_or_dvd h1 with h1 | h1
      · rcases hp.dvd_or_dvd h1 with h1 | h1
        · have hu1 : IsUnit (C ((j : K) + 1)) := isUnit_C.2 (Ne.isUnit (Nat.cast_add_one_ne_zero j))
          exact hπ.not_isUnit (isUnit_of_dvd_unit h1 hu1)
        · have hDerivativePiNeZero : derivative π ≠ 0 := fun h0 => by
            rw [derivative_eq_zero.1 h0] at hPiNatDegreePos; exact lt_irrefl 0 hPiNatDegreePos
          have := natDegree_le_of_dvd h1 hDerivativePiNeZero
          have := natDegree_derivative_le π
          omega
      · exact hu h1
    · exact hPiNotDvdB h1
  rw [hW] at h
  have h' : π ^ (2 * j) * (f * w ^ 2) = π ^ (2 * j) * (π ^ 2 * (u ^ 2 * (A + C c * B) * B)) := by
    linear_combination h + (A + π ^ (j + 1) * u) * (A + C c * B) * B * hAFactor
  have h2 := mul_left_cancel₀ (pow_ne_zero _ hp.ne_zero) h'
  have hSquaresCoprime : IsCoprime (π ^ 2) (w ^ 2) := ((hπ.coprime_iff_not_dvd).2 hPiNotDvdW).pow
  have hf2 : π ^ 2 ∣ f := hSquaresCoprime.dvd_of_dvd_mul_right ⟨_, h2⟩
  exact hπ.not_isUnit (hf π (by rw [← sq]; exact hf2))

theorem nonvanishing_of_cubic_identity (hIntermediate2 : ShiftedXCubicIdentity) : MainBoundStatement := by
  intro SampleDomain _ _ _ l hNe19 hNeZero33 C _ hD
  have hQR : Q l C ^ 3 = R l C ^ 2 := by
    simp [qCubeSubRSquare, qVar, rVar, legendreFiveTuple] at hD
    linear_combination hD
  have hn := card_cast_ne_zero4 l C
  obtain ⟨r, hQ, hR⟩ : ∃ r : SampleDomain, Q l C = r ^ 2 ∧ R l C = r ^ 3 := by
    by_cases hq : Q l C = 0
    · refine ⟨0, by simp [hq], ?_⟩
      have : R l C ^ 2 = 0 := by rw [← hQR, hq]; ring
      simpa using this
    · refine ⟨R l C / Q l C, ?_, ?_⟩
      · field_simp
        linear_combination hQR
      · field_simp
        linear_combination R l C * hQR
  obtain ⟨e, he⟩ : ∃ e : SampleDomain, e = (legendreSubgroupCard l C : SampleDomain) * r - legendreA2Coeff l / 3 := ⟨_, rfl⟩
  obtain ⟨e2, hETwoEq⟩ : ∃ e2 : SampleDomain, e2 = -(legendreA2Coeff l / 3) - 2 * (legendreSubgroupCard l C : SampleDomain) * r := ⟨_, rfl⟩
  have hScaledQEq : 9 * (legendreSubgroupCard l C : SampleDomain) ^ 2 * Q l C = legendreA2Coeff l ^ 2 - 3 * (l - 5 * subgroupDerivativeSum l C) := by
    unfold Q; field_simp
  have hScaledREq : 2 * (legendreSubgroupCard l C : SampleDomain) ^ 3 * R l C =
      2 * legendreA2Coeff l ^ 3 / 27 - legendreA2Coeff l * (l - 5 * subgroupDerivativeSum l C) / 3 + (-4 * legendreA2Coeff l * subgroupDerivativeSum l C - 7 * subgroupCubicMoment l C) := by
    unfold R; field_simp
  have c1 : l - 5 * subgroupDerivativeSum l C = e ^ 2 + 2 * e * e2 := by
    rw [he, hETwoEq]; linear_combination (1 / 3 : SampleDomain) * hScaledQEq - 3 * (legendreSubgroupCard l C : SampleDomain) ^ 2 * hQ
  have c0 : -4 * legendreA2Coeff l * subgroupDerivativeSum l C - 7 * subgroupCubicMoment l C = -(e ^ 2 * e2) := by
    have := c1
    rw [he, hETwoEq] at this ⊢
    linear_combination -hScaledREq + 2 * (legendreSubgroupCard l C : SampleDomain) ^ 3 * hR + (legendreA2Coeff l / 3) * this
  have c2 : legendreA2Coeff l = -(2 * e + e2) := by rw [he, hETwoEq]; ring
  have hg : g l C = (X - Polynomial.C e) ^ 2 * (X - Polynomial.C e2) := by
    rw [g, c0, c1, c2]
    simp only [map_neg, map_add, map_mul, map_pow, map_ofNat]
    ring
  obtain ⟨U, B, hB, hSpan24, hX⟩ := shiftedX_eq_proper_form l C
  have h2 := hIntermediate2 SampleDomain l hNe19 hNeZero33 C
  rw [hg] at h2
  simp only [map_mul, map_pow, map_sub, aeval_X, aeval_C] at h2
  set A := X * B + U - Polynomial.C e * B with hA
  have hB0 := hB.ne_zero
  have hNatDegreeA : A.natDegree = B.natDegree + 1 := by
    have hXB : (X * B).natDegree = B.natDegree + 1 := by
      exact natDegree_X_mul hB0
    have hSubNatDegreeLt : (U - Polynomial.C e * B).natDegree < (X * B).natDegree := by
      rw [hXB]
      have := natDegree_le_natDegree hSpan24.le
      have := natDegree_C_mul_le e B
      have := natDegree_sub_le U (Polynomial.C e * B)
      omega
    rw [show A = X * B + (U - Polynomial.C e * B) by rw [hA]; ring,
      natDegree_add_eq_left_of_natDegree_lt hSubNatDegreeLt, hXB]
  have hANe4 : A ≠ 0 := by intro h0; rw [h0] at hNatDegreeA; simp at hNatDegreeA
  obtain ⟨A1, hA1⟩ := gcd_dvd_left A B
  obtain ⟨bQuotient, hB1⟩ := gcd_dvd_right A B
  have hQuotientsCoprime := isCoprime_div_gcd_div_gcd (p := A) hB0
  have hGcdNeZero : gcd A B ≠ 0 := gcd_ne_zero_of_right hB0
  generalize gcd A B = G at hA1 hB1 hQuotientsCoprime hGcdNeZero
  have hcop : IsCoprime A1 bQuotient := by
    rw [hA1, hB1, mul_div_cancel_left₀ _ hGcdNeZero, mul_div_cancel_left₀ _ hGcdNeZero] at hQuotientsCoprime
    exact hQuotientsCoprime
  have hAOneNeZero : A1 ≠ 0 := by rintro rfl; rw [mul_zero] at hA1; exact hANe4 hA1
  have hBOneNeZero : bQuotient ≠ 0 := by rintro rfl; rw [mul_zero] at hB1; exact hB0 hB1
  have hNatDegreeAOne : A1.natDegree = bQuotient.natDegree + 1 := by
    rw [hA1, natDegree_mul hGcdNeZero hAOneNeZero] at hNatDegreeA
    rw [hB1, natDegree_mul hGcdNeZero hBOneNeZero] at hNatDegreeA
    omega
  have hShiftedXEq2 : translationSum l C = algebraMap SampleDomain[X] (RatFunc SampleDomain) (A1 + Polynomial.C e * bQuotient) /
      algebraMap SampleDomain[X] (RatFunc SampleDomain) bQuotient := by
    rw [hX, show X * B + U = G * (A1 + Polynomial.C e * bQuotient) by
        linear_combination hA1 - hA + Polynomial.C e * hB1,
      hB1, map_mul, map_mul, mul_div_mul_left _ _ (RatFunc.algebraMap_ne_zero hGcdNeZero)]
  rw [hShiftedXEq2, ratFuncDerivative_div _ _ hBOneNeZero] at h2
  have hMappedDenomNeZero := RatFunc.algebraMap_ne_zero hBOneNeZero
  refine hDvdFactor (e - e2) (legendre_cubic_squarefree hNe19 hNeZero33) hcop (by omega) ?_
  apply RatFunc.algebraMap_injective SampleDomain
  simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add] at h2
  simp only [map_mul, map_pow, map_add, map_sub, RatFunc.algebraMap_C,
    ← RatFunc.algebraMap_eq_C] at h2 ⊢
  field_simp at h2
  linear_combination h2

theorem degLeCoeff_sq {p : K[X]} {a : ℕ} {α : K} (h : degLeCoeff p a α) : degLeCoeff (p ^ 2) (a + a) (α * α) := by
  rw [sq]; exact degLeCoeff_mul h h

theorem wronskian_difference_identity (f N B N' B' : K[X]) (a c1 c0 : K)
    (hKPow : f * (derivative N * B - N * derivative B) ^ 2 =
      (N ^ 3 + C a * N ^ 2 * B + C c1 * N * B ^ 2 + C c0 * B ^ 3) * B)
    (E2 : f * (derivative N' * B' - N' * derivative B') ^ 2 =
      (N' ^ 3 + C a * N' ^ 2 * B' + C c1 * N' * B' ^ 2 + C c0 * B' ^ 3) * B') :
    f * (derivative (N * B' - N' * B) * (B * B') - (N * B' - N' * B) * derivative (B * B')) *
        ((derivative N * B - N * derivative B) * B' ^ 2 +
          (derivative N' * B' - N' * derivative B') * B ^ 2) =
      (N * B' - N' * B) * (N ^ 2 * B' ^ 2 + N * N' * (B * B') + N' ^ 2 * B ^ 2 +
        C a * (N * B' + N' * B) * (B * B') + C c1 * (B * B') ^ 2) * (B * B') := by
  simp only [derivative_mul, derivative_sub]
  linear_combination B' ^ 4 * hKPow - B ^ 4 * E2

section SubgroupDeterminedByData

variable {SampleDomain : Type} [Field SampleDomain] [CharZero SampleDomain] [DecidableEq SampleDomain]

theorem numerator_differential_equation (hIntermediate2 : ShiftedXCubicIdentity) (l : SampleDomain) (hNe19 : l ≠ 0) (hNeZero33 : l ≠ 1)
    (C : AddSubgroup (legendreCurveAt l).toAffine.Point) [Finite C] {U B : SampleDomain[X]} (hB : B.Monic)
    (hX : translationSum l C = algebraMap SampleDomain[X] (RatFunc SampleDomain) (X * B + U) / algebraMap SampleDomain[X] (RatFunc SampleDomain) B) :
    f l * (derivative (X * B + U) * B - (X * B + U) * derivative B) ^ 2 =
      ((X * B + U) ^ 3 + Polynomial.C (legendreA2Coeff l) * (X * B + U) ^ 2 * B +
        Polynomial.C (l - 5 * subgroupDerivativeSum l C) * (X * B + U) * B ^ 2 +
        Polynomial.C (-4 * legendreA2Coeff l * subgroupDerivativeSum l C - 7 * subgroupCubicMoment l C) * B ^ 3) * B := by
  have h := hIntermediate2 SampleDomain l hNe19 hNeZero33 C
  rw [hX, ratFuncDerivative_div _ _ hB.ne_zero, g] at h
  have hB' := RatFunc.algebraMap_ne_zero hB.ne_zero
  apply RatFunc.algebraMap_injective SampleDomain
  simp only [map_add, map_mul, map_pow, map_sub, aeval_X, aeval_C] at h
  simp only [map_mul, map_pow, map_add, map_sub, RatFunc.algebraMap_C,
    ← RatFunc.algebraMap_eq_C] at h ⊢
  field_simp at h
  linear_combination h

theorem le_of_kernelPoly_eq {l : SampleDomain} (C C' : AddSubgroup (legendreCurveAt l).toAffine.Point) [Finite C] [Finite C']
    (h : subgroupXProduct l C = subgroupXProduct l C') : C ≤ C' := by
  intro T hT
  by_cases h0 : T = 0
  · rw [h0]; exact C'.zero_mem
  obtain ⟨T', ⟨hTPrimeMem, hTPrimeNeZero⟩, hx⟩ := (eval_eq_zero_iff_exists_xCoord l C' (pointX2 T)).1
    (by rw [← h]; exact (eval_eq_zero_iff_exists_xCoord l C (pointX2 T)).2 ⟨T, ⟨hT, h0⟩, rfl⟩)
  cases T with
  | zero => exact absurd rfl h0
  | some x y hxy =>
    cases T' with
    | zero => exact absurd (Set.mem_singleton_iff.2 rfl) hTPrimeNeZero
    | some x' y' hxy' =>
      simp only [pointX2] at hx
      subst hx
      rcases WeierstrassCurve.Affine.Y_eq_of_X_eq hxy.1 hxy'.1 rfl with hy | hy
      · subst hy; exact hTPrimeMem
      · subst hy
        have := C'.neg_mem hTPrimeMem
        rwa [WeierstrassCurve.Affine.Point.neg_some] at this

theorem subgroup_determined_of_identities (hInitial10 : NormalizedShiftedXDecomposition) (hIntermediate2 : ShiftedXCubicIdentity) (hConclusionAux3 : AffineLinearImageRigidity) : SubgroupDeterminedByData := by
  intro SampleDomain _ _ _ l hNe19 hNeZero33 C C' _ _ hn hWitness
  have hP : P l C = P l C' := by simpa [legendreFiveTuple] using congrFun hWitness 2
  have hQ : Q l C = Q l C' := by simpa [legendreFiveTuple] using congrFun hWitness 3
  have hR : R l C = R l C' := by simpa [legendreFiveTuple] using congrFun hWitness 4
  have hOrderQNeZero := card_cast_ne_zero4 l C
  have hOrderQPrimeNeZero := card_cast_ne_zero4 l C'
  have hQParamEq : subgroupDerivativeSum l C = subgroupDerivativeSum l C' := by
    unfold Q at hQ; rw [hn] at hQ
    have := (div_left_inj' (mul_ne_zero (by norm_num) (pow_ne_zero _ hOrderQPrimeNeZero))).1 hQ
    linear_combination this / 15
  have hRParamEq : subgroupCubicMoment l C = subgroupCubicMoment l C' := by
    unfold R at hR; rw [hn, hQParamEq] at hR
    have := (div_left_inj' (mul_ne_zero (by norm_num) (pow_ne_zero _ hOrderQPrimeNeZero))).1 hR
    linear_combination -this / 7
  have hp : p l C = p l C' := by unfold P at hP; linear_combination hP
  obtain ⟨U, B, hB, hSpan24, hX⟩ := shiftedX_eq_proper_form l C
  obtain ⟨U', B', hB', hUPrimeSpec, hX'⟩ := shiftedX_eq_proper_form l C'
  have hKPow := numerator_differential_equation hIntermediate2 l hNe19 hNeZero33 C hB hX
  have E2 := numerator_differential_equation hIntermediate2 l hNe19 hNeZero33 C' hB' hX'
  rw [← hQParamEq, ← hRParamEq] at E2
  have hComparison := wronskian_difference_identity _ _ _ _ _ _ _ _ hKPow E2
  have hShiftedXEq : translationSum l C = translationSum l C' := by
    by_contra hNonzero
    set W := (X * B + U) * B' - (X * B' + U') * B with hW17
    have hWNeZero : W ≠ 0 := by
      intro h0; apply hNonzero
      rw [hX, hX', div_eq_div_iff (RatFunc.algebraMap_ne_zero hB.ne_zero)
        (RatFunc.algebraMap_ne_zero hB'.ne_zero), ← map_mul, ← map_mul]
      congr 1; linear_combination h0
    have hProdNatDegree : (B * B').natDegree = B.natDegree + B'.natDegree := hB.natDegree_mul hB'
    have hj : W.natDegree < B.natDegree + B'.natDegree := by
      rw [← hProdNatDegree]
      refine natDegree_lt_natDegree hWNeZero ?_
      have hW : W = U * B' - U' * B := by rw [hW17]; ring
      rw [hW]
      have hB0 : B.degree ≠ ⊥ := degree_ne_bot.2 hB.ne_zero
      have hBPrimeDegreeNeBot : B'.degree ≠ ⊥ := degree_ne_bot.2 hB'.ne_zero
      refine (degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
      · rw [degree_mul, degree_mul]; exact WithBot.add_lt_add_right hBPrimeDegreeNeBot hSpan24
      · rw [degree_mul, degree_mul, add_comm B.degree]; exact WithBot.add_lt_add_right hB0 hUPrimeSpec
    have hN : degLeCoeff (X * B + U) (B.natDegree + 1) 1 := by
      have := natDegree_le_natDegree hSpan24.le
      exact degLeCoeff_congr (degLeCoeff_add (degLeCoeff_mul degLeCoeff_X (degLeCoeff_of_monic hB)) (degLeCoeff_zero_of_lt (by omega))) (by omega)
        (by ring)
    have hN' : degLeCoeff (X * B' + U') (B'.natDegree + 1) 1 := by
      have := natDegree_le_natDegree hUPrimeSpec.le
      exact degLeCoeff_congr (degLeCoeff_add (degLeCoeff_mul degLeCoeff_X (degLeCoeff_of_monic hB')) (degLeCoeff_zero_of_lt (by omega))) (by omega)
        (by ring)
    have hNBound := degLeCoeff_wronskian hN (degLeCoeff_of_monic hB) (D := B.natDegree + B.natDegree) (by omega)
    have hNPrimeBound := degLeCoeff_wronskian hN' (degLeCoeff_of_monic hB') (D := B'.natDegree + B'.natDegree) (by omega)
    have hS := degLeCoeff_add (degLeCoeff_mul hNBound (degLeCoeff_sq (degLeCoeff_of_monic hB')))
      (degLeCoeff_congr (degLeCoeff_mul hNPrimeBound (degLeCoeff_sq (degLeCoeff_of_monic hB))) (add_comm _ _) rfl)
    have hProdLeadingCoeff := degLeCoeff_mul (degLeCoeff_of_monic hB) (degLeCoeff_of_monic hB')
    have hWLeadingCoeff : degLeCoeff W W.natDegree W.leadingCoeff := ⟨le_rfl, rfl⟩
    have hWBound := degLeCoeff_wronskian hWLeadingCoeff hProdLeadingCoeff (D := W.natDegree + (B.natDegree + B'.natDegree) - 1) (by omega)
    have hL := degLeCoeff_mul (degLeCoeff_mul (degLeCoeff_legendre_cubic l) hWBound) hS
    have hS1 := degLeCoeff_mul (degLeCoeff_sq hN) (degLeCoeff_sq (degLeCoeff_of_monic hB'))
    have hS2 := degLeCoeff_mul (degLeCoeff_mul hN hN') hProdLeadingCoeff
    have hSquaredProd := degLeCoeff_mul (degLeCoeff_sq hN') (degLeCoeff_sq (degLeCoeff_of_monic hB))
    have hScaledProdSum := degLeCoeff_succ_zero (degLeCoeff_mul (degLeCoeff_mul (degLeCoeff_C (legendreA2Coeff l))
      (degLeCoeff_add (degLeCoeff_mul hN (degLeCoeff_of_monic hB')) (degLeCoeff_congr (degLeCoeff_mul hN' (degLeCoeff_of_monic hB)) (by omega) rfl)))
      hProdLeadingCoeff)
    have hWeightedSum := degLeCoeff_succ_zero (degLeCoeff_succ_zero (degLeCoeff_mul (degLeCoeff_C (l - 5 * subgroupDerivativeSum l C)) (degLeCoeff_sq hProdLeadingCoeff)))
    have hSig := degLeCoeff_add (degLeCoeff_add (degLeCoeff_add (degLeCoeff_add hS1 (degLeCoeff_congr hS2 (by omega) rfl))
      (degLeCoeff_congr hSquaredProd (by omega) rfl)) (degLeCoeff_congr hScaledProdSum (by omega) rfl)) (degLeCoeff_congr hWeightedSum (by omega) rfl)
    have hWProd := degLeCoeff_mul (degLeCoeff_mul hWLeadingCoeff hSig) hProdLeadingCoeff
    rw [← hComparison] at hWProd
    have hc := hWProd.2.symm.trans (degLeCoeff_congr hL (by omega) rfl).2
    have hlc : W.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hWNeZero
    have hcast : ((2 * W.natDegree : ℕ) : SampleDomain) = ((2 * (B.natDegree + B'.natDegree) + 3 : ℕ) : SampleDomain) := by
      push_cast at hc ⊢
      apply mul_left_cancel₀ hlc
      linear_combination -hc
    have := Nat.cast_injective hcast
    omega
  have hM : M l (subgroupLogDerivative l C - subgroupLogDerivative l C') = 0 := by
    have h1 := hInitial10 SampleDomain l C
    have h2 := hInitial10 SampleDomain l C'
    have hNormalizedShiftedXEq : weightedPointHeight l C = weightedPointHeight l C' := by unfold weightedPointHeight; rw [hShiftedXEq, hn]
    rw [hNormalizedShiftedXEq, h2, hp] at h1
    unfold M at h1 ⊢
    rw [ratFuncDerivative_sub]
    linear_combination h1
  have hL := (hConclusionAux3 SampleDomain l hNe19 hNeZero33 (subgroupLogDerivative l C - subgroupLogDerivative l C') 0 0 (by simp [hM])).1
  rw [sub_eq_zero] at hL
  have hnR : ((legendreSubgroupCard l C' : ℕ) : RatFunc SampleDomain) ≠ 0 := by
    rw [← map_natCast (algebraMap SampleDomain (RatFunc SampleDomain))]
    exact (_root_.map_ne_zero _).2 hOrderQPrimeNeZero
  have hD0 := RatFunc.algebraMap_ne_zero (monic4 l C).ne_zero
  have hMappedPolyNeZero := RatFunc.algebraMap_ne_zero (monic4 l C').ne_zero
  unfold subgroupLogDerivative at hL
  rw [hn, div_eq_div_iff (mul_ne_zero hnR hD0) (mul_ne_zero hnR hMappedPolyNeZero)] at hL
  have hDerivativeCrossEq : derivative (subgroupXProduct l C) * subgroupXProduct l C' = subgroupXProduct l C * derivative (subgroupXProduct l C') := by
    apply RatFunc.algebraMap_injective SampleDomain
    rw [map_mul, map_mul]
    apply mul_left_cancel₀ hnR
    linear_combination hL
  have hSubgroupPolyEq := monic_eq_of_wronskian_zero (monic4 l C) (monic4 l C') hDerivativeCrossEq
  exact le_antisymm (le_of_kernelPoly_eq C C' hSubgroupPolyEq) (le_of_kernelPoly_eq C' C hSubgroupPolyEq.symm)

end SubgroupDeterminedByData

theorem coordinate_growth_of_cubic_identity (hIntermediate2 : ShiftedXCubicIdentity) : SubgroupCoordinateGrowth := by
  intro SampleDomain _ _ _ l hNe19 hNeZero33 C _
  refine ⟨?_, nonvanishing_of_cubic_identity hIntermediate2 SampleDomain l hNe19 hNeZero33 C⟩
  have h1 : l - 1 ≠ 0 := sub_ne_zero.2 hNeZero33
  simp [inverseScaleRelation, lambdaVar, aVar, legendreFiveTuple, a]
  field_simp
  ring

end

end CyclicIsogenyBounds.V.CoordinateDetermination
