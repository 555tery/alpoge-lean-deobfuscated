/- Reading edition
Proves injectivity of an augmented Jacobian, constructs successive power series
corrections using a first-order expansion, and combines linear independence and numerical
height estimates.
-/

import P.Arithmetic.C.CharpolyTangentHeightDescent
import P.Arithmetic.F.FactorialAndProjectiveHeightGrowth

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta
open ArithmeticCore.V.HeightBounds3.SubstMap (subst)

section CoordinateSection
variable {k : Type} [Field k] {d : ℕ} (𝓛 : RationalPolynomialData (Fin d) 0) (c : 𝓛.γ → k) (a : Fin d → k)

def augmentedJacobian : Matrix (Fin d) (Fin d) k := Matrix.of fun i l =>
  if i ∈ Finset.univ.map 𝓛.e then (if i = l then 1 else 0)
  else evalParamsVars c a (pderiv (.inr l) (𝓛.R i))

theorem aeval_subst_eq_eval_params_vars2 (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) :
    aeval a (subst c P) = evalParamsVars c a P := by
  induction P using MvPolynomial.induction_on with
  | C z => simp [subst, evalParamsVars]
  | add P Q hP hQ => simp only [subst, map_add] at *; rw [hP, hQ]
  | mul_X P v hP =>
    simp only [subst, map_mul] at *
    rw [hP]
    rcases v with v | v <;> simp [evalParamsVars]

theorem pderiv_subst (l : Fin d) (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) :
    pderiv l (subst c P) = subst c (pderiv (.inr l) P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C z => simp [subst]
  | add P Q hP hQ => simp only [subst, map_add] at *; rw [hP, hQ]
  | mul_X P v hP =>
    simp only [subst, map_mul, map_add, Derivation.leibniz, smul_eq_mul] at *
    rw [hP]
    rcases v with v | v <;> simp [pderiv_X, Pi.single_apply, apply_ite (aeval _)]

theorem aeval_pderiv_subst (i l : Fin d) :
    aeval a (pderiv l (subst c (𝓛.R i))) = evalParamsVars c a (pderiv (.inr l) (𝓛.R i)) := by
  rw [pderiv_subst, aeval_subst_eq_eval_params_vars2]

theorem augmented_jacobian_injective (h : isRegularAtPoint 𝓛 c a) :
    Function.Injective (augmentedJacobian 𝓛 c a).mulVecLin := by
  unfold isRegularAtPoint IsRegularSystemAt at h
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro w hw
  refine h.2 w (fun l hl => ?_) (fun i hi => ?_)
  · have hl' := congrFun hw l
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, augmentedJacobian, Matrix.of_apply,
      hl, ↓reduceIte, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      Pi.zero_apply] at hl'
    exact hl'
  · have hi' := congrFun hw i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, augmentedJacobian, Matrix.of_apply,
      hi, ↓reduceIte, Pi.zero_apply] at hi'
    rw [← hi']
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [aeval_pderiv_subst, mul_comm]

end CoordinateSection

theorem tangent_vectors_of_regular_system : CharZeroFieldReduction := by
  intro k _ d 𝓛 c a h
  have hs :=
    LinearMap.injective_iff_surjective.mp (augmented_jacobian_injective 𝓛 c a h)
  choose v hWitness using fun b : Fin 𝓛.s => hs (Pi.single (𝓛.e b) 1)
  refine ⟨v, fun i j => ?_, fun b i hi => ?_⟩
  · have hij' := congrFun (hWitness i) (𝓛.e j)
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, augmentedJacobian, Matrix.of_apply,
      Finset.mem_map_of_mem 𝓛.e (Finset.mem_univ j), ↓reduceIte, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ] at hij'
    rw [hij']
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [𝓛.e.injective.ne (Ne.symm hij), hij]
  · have hiNe : i ≠ 𝓛.e b := fun h' =>
      hi (h' ▸ Finset.mem_map_of_mem 𝓛.e (Finset.mem_univ b))
    have hb := congrFun (hWitness b) i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, augmentedJacobian, Matrix.of_apply,
      hi, ↓reduceIte] at hb
    simp [hb, hiNe]

end ArithmeticCore.UniformExplicitBoundsForm

end

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm
open MvPolynomial ArithmeticCore.V.Vojta
open PowerSeries (constantCoeff coeff X_pow_dvd_iff X_dvd_iff coeff_X_pow_mul'
  coeff_zero_eq_constantCoeff_apply coeff_mk)

namespace PowerSeriesLifting

theorem dvd_aeval_sub_of_dvd_sub {R S σ : Type} [CommRing R] [CommRing S] [Algebra R S] (e : S)
    {x y : σ → S}
    (h : ∀ l, e ∣ x l - y l) (p : MvPolynomial σ R) : e ∣ aeval x p - aeval y p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    have hpq : aeval x (p + q) - aeval y (p + q) =
        (aeval x p - aeval y p) + (aeval x q - aeval y q) := by
      simp only [map_add]; ring
    rw [hpq]
    exact dvd_add hp hq
  | mul_X p n hp =>
    have hpn : aeval x (p * X n) - aeval y (p * X n) =
        (aeval x p - aeval y p) * x n + aeval y p * (x n - y n) := by
      simp only [map_mul, aeval_X]; ring
    rw [hpn]
    exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right (h n) _)

theorem directional_derivative_X {R S σ : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype σ]
    (x h : σ → S)
    (n : σ) : ∑ l, h l * aeval x (pderiv l (X n : MvPolynomial σ R)) = h n := by
  classical
  rw [Finset.sum_eq_single n (fun l _ hl => by rw [pderiv_X_of_ne (Ne.symm hl), map_zero, mul_zero])
    (fun hn => absurd (Finset.mem_univ n) hn)]
  rw [pderiv_X_self, map_one, mul_one]

theorem sq_dvd_first_order_remainder {R S σ : Type} [CommRing R] [CommRing S] [Algebra R S]
    [Fintype σ] (e : S)
    (x h : σ → S) (hh : ∀ l, e ∣ h l) (p : MvPolynomial σ R) :
    e ^ 2 ∣ aeval (x + h) p - aeval x p - ∑ l, h l * aeval x (pderiv l p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    have hpq : aeval (x + h) (p + q) - aeval x (p + q) - ∑ l, h l * aeval x (pderiv l (p + q)) =
        (aeval (x + h) p - aeval x p - ∑ l, h l * aeval x (pderiv l p)) +
        (aeval (x + h) q - aeval x q - ∑ l, h l * aeval x (pderiv l q)) := by
      simp only [map_add, mul_add, Finset.sum_add_distrib]; ring
    rw [hpq]
    exact dvd_add hp hq
  | mul_X p n hp =>
    have hsum : ∑ l, h l * aeval x (pderiv l (p * X n)) =
        (∑ l, h l * aeval x (pderiv l p)) * x n + aeval x p * h n := by
      rw [← directional_derivative_X (R := R) x h n, Finset.sum_mul, Finset.mul_sum,
          ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [pderiv_mul, map_add, map_mul, aeval_X]
      ring
    have hpn : aeval (x + h) (p * X n) - aeval x (p * X n) - ∑ l,
        h l * aeval x (pderiv l (p * X n)) =
        (aeval (x + h) p - aeval x p - ∑ l, h l * aeval x (pderiv l p)) * x n +
        (aeval (x + h) p - aeval x p) * h n := by
      rw [hsum]
      simp only [map_mul, aeval_X, Pi.add_apply]
      ring
    rw [hpn]
    refine dvd_add (dvd_mul_of_dvd_left hp _) ?_
    rw [sq]
    refine mul_dvd_mul ?_ (hh n)
    exact dvd_aeval_sub_of_dvd_sub e (fun l => by simpa using hh l) p

theorem constant_coeff_aeval {k σ : Type} [CommRing k] (x : σ → PowerSeries k)
    (p : MvPolynomial σ k) :
    constantCoeff (aeval x p) = aeval (fun l => constantCoeff (x l)) p := by
  rw [aeval_def, aeval_def, eval₂_comp_left]
  congr 1

theorem exists_jacobian_solution {k ι : Type} [Field k] [Fintype ι] {T : Finset ι} {ρ : ι → MvPolynomial ι k}
    {a : ι → k}
    (ha : IsRegularSystemAt T ρ a) (c : ι → k) : ∃ δ : ι → k, ∀ i ∉ T, ∑ l, δ l * aeval a (pderiv l (ρ i)) =
        c i := by
  classical
  let M : Matrix {i // i ∉ T} {l // l ∉ T} k := Matrix.of fun i l => aeval a (pderiv (l : ι) (ρ i))
  let ext : ({l // l ∉ T} → k) → ι → k := fun w l => if hl : l ∈ T then 0 else w ⟨l, hl⟩
  have hExtZeroOnT : ∀ w l, l ∈ T → ext w l = 0 := fun w l hl => by simp [ext, hl]
  have hsum : ∀ w (i : {i // i ∉ T}), ∑ l, ext w l * aeval a (pderiv l (ρ i)) = (M.mulVec w) i := by
    intro w i
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T),
      Finset.sum_eq_zero (fun l _ => by rw [hExtZeroOnT w l l.2, zero_mul]), zero_add]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [ext, M, l.2, mul_comm]
  have hDetOne5 : M.det ≠ 0 := by
    intro hDetOne5
    obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hDetOne5
    have hWitness : ext w = 0 := ha.2 (ext w) (hExtZeroOnT w) fun i hi => by rw [hsum w ⟨i, hi⟩, hw]; rfl
    exact hw0 (funext fun l => by simpa [ext, l.2] using congrFun hWitness l)
  obtain ⟨w, hw⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hDetOne5))) fun i => c i
  exact ⟨ext w, fun i hi => by rw [hsum w ⟨i, hi⟩, hw]⟩

theorem exists_power_series_correction {k ι : Type} [Field k] [Fintype ι] {T : Finset ι} {ρ : ι → MvPolynomial ι k}
    {a : ι → k}
    (ha : IsRegularSystemAt T ρ a) {m : ℕ} (hm : 0 < m) (x : ι → PowerSeries k)
    (hx0 : ∀ l, constantCoeff (x l) = a l)
    (hx : ∀ i ∉ T, PowerSeries.X ^ m ∣ aeval x (ρ i)) : ∃ y : ι → PowerSeries k,
        (∀ l, PowerSeries.X ^ m ∣ y l - x l) ∧
      (∀ l, constantCoeff (y l) = a l) ∧ ∀ i ∉ T, PowerSeries.X ^ (m + 1) ∣ aeval y (ρ i) := by
  obtain ⟨δ, hδ⟩ := exists_jacobian_solution ha fun i => -coeff m (aeval x (ρ i))
  have hxa : (fun l => constantCoeff (x l)) = a := funext hx0
  refine ⟨x + fun l => PowerSeries.C (δ l) * PowerSeries.X ^ m, fun l => ?_, fun l => ?_,
      fun i hi => ?_⟩
  · simp only [Pi.add_apply, add_sub_cancel_left]
    exact dvd_mul_left _ _
  · simp [hx0, hm.ne']
  · obtain ⟨A, hA⟩ := hx i hi
    obtain ⟨E, hE⟩ := sq_dvd_first_order_remainder (PowerSeries.X ^ m) x
        (fun l => PowerSeries.C (δ l) * PowerSeries.X ^ m) (fun l => dvd_mul_left _ _) (ρ i)
    have key : aeval (x + fun l => PowerSeries.C (δ l) * PowerSeries.X ^ m) (ρ i) =
        PowerSeries.X ^ m * (A + ∑ l, PowerSeries.C (δ l) * aeval x
            (pderiv l (ρ i)) + PowerSeries.X ^ m * E) := by
      rw [sub_sub, sub_eq_iff_eq_add] at hE
      rw [hE, hA, mul_add, mul_add, Finset.mul_sum]
      have hs : ∑ l, PowerSeries.C (δ l) * PowerSeries.X ^ m * aeval x (pderiv l (ρ i)) =
          ∑ l, PowerSeries.X ^ m * (PowerSeries.C (δ l) * aeval x (pderiv l (ρ i))) :=
        Finset.sum_congr rfl fun l _ => by ring
      rw [hs]
      ring
    have hConstantCoeffEqCoeff : constantCoeff A = coeff m (aeval x (ρ i)) := by
      rw [hA, coeff_X_pow_mul']
      simp
    rw [key, pow_succ]
    refine mul_dvd_mul_left _ (X_dvd_iff.mpr ?_)
    simp only [map_add, map_sum, map_mul, PowerSeries.constantCoeff_C, constant_coeff_aeval, hxa,
        hConstantCoeffEqCoeff, hδ i hi, map_pow,
      PowerSeries.constantCoeff_X, zero_pow hm.ne', zero_mul, add_zero]
    ring

end PowerSeriesLifting

open PowerSeriesLifting in
theorem power_series_lifting : PowerSeriesLifting := by
  intro k ι _ _ T ρ a u ha hu
  have hLiftStep : ∀ (n : ℕ) (x : ι → PowerSeries k),
      ((∀ l, constantCoeff (x l) = a l) ∧ ∀ i ∉ T, PowerSeries.X ^ (n + 2) ∣ aeval x (ρ i)) →
      ∃ y : ι → PowerSeries k, ((∀ l, constantCoeff (y l) = a l) ∧ ∀ i ∉ T,
          PowerSeries.X ^ (n + 3) ∣ aeval y (ρ i)) ∧
        ∀ l, PowerSeries.X ^ (n + 2) ∣ y l - x l := fun n x hx => by
    obtain ⟨y, h1, h2, h3⟩ := exists_power_series_correction ha (m := n + 2) (by omega) x hx.1 hx.2
    exact ⟨y, ⟨h2, h3⟩, h1⟩
  choose! next hnext using hLiftStep
  let x0 : ι → PowerSeries k := (fun l => PowerSeries.C (a l)) + fun l =>
      PowerSeries.C (u l) * PowerSeries.X
  have h0 : (∀ l, constantCoeff (x0 l) = a l) ∧ ∀ i ∉ T,
      PowerSeries.X ^ (0 + 2) ∣ aeval x0 (ρ i) := by
    refine ⟨fun l => by simp [x0], fun i hi => ?_⟩
    obtain ⟨E, hE⟩ := sq_dvd_first_order_remainder (PowerSeries.X : PowerSeries k)
        (fun l => PowerSeries.C (a l)) (fun l => PowerSeries.C (u l) * PowerSeries.X)
      (fun l => dvd_mul_left _ _) (ρ i)
    have hC : ∀ p : MvPolynomial ι k, aeval (fun l => PowerSeries.C (a l)) p =
        PowerSeries.C (aeval a p) :=
      fun p => MvPolynomial.aeval_algebraMap_apply (R := k) (A := k) (B := PowerSeries k) a p
    have hs : ∑ l, PowerSeries.C (u l) * PowerSeries.X * aeval (fun l => PowerSeries.C (a l))
        (pderiv l (ρ i)) = 0 := by
      simp_rw [hC]
      rw [show ∑ l, PowerSeries.C (u l) * PowerSeries.X * PowerSeries.C (aeval a (pderiv l (ρ i))) =
          PowerSeries.X * PowerSeries.C (∑ l, u l * aeval a (pderiv l (ρ i))) by
        rw [map_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by rw [map_mul]; ring, hu i hi, map_zero, mul_zero]
    rw [hC, ha.1 i hi, map_zero, hs, sub_zero, sub_zero] at hE
    exact ⟨E, hE⟩
  let s : ℕ → ι → PowerSeries k := fun n => Nat.rec x0 (fun n x => next n x) n
  have hs : ∀ n, (∀ l, constantCoeff (s n l) = a l) ∧ ∀ i ∉ T,
      PowerSeries.X ^ (n + 2) ∣ aeval (s n) (ρ i) := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih => exact (hnext n (s n) ih).1
  have hsucc : ∀ n l, PowerSeries.X ^ (n + 2) ∣ s (n + 1) l - s n l :=
      fun n => (hnext n (s n) (hs n)).2
  have hcoeff : ∀ j n l, j ≤ n → coeff j (s n l) = coeff j (s j l) := by
    intro j n l hjn
    induction n, hjn using Nat.le_induction with
    | base => rfl
    | succ n hjn ih =>
      rw [← ih]
      have h := X_pow_dvd_iff.mp (hsucc n l) j (by omega)
      rwa [map_sub, sub_eq_zero] at h
  let γ : ι → PowerSeries k := fun l => PowerSeries.mk fun j => coeff j (s j l)
  have hγ : ∀ n l, PowerSeries.X ^ (n + 1) ∣ γ l - s n l :=
      fun n l => X_pow_dvd_iff.mpr fun j hj => by
    rw [map_sub, coeff_mk, hcoeff j n l (by omega), sub_self]
  refine ⟨γ, fun l => ⟨?_, ?_⟩, fun i hi => ?_⟩
  · rw [coeff_mk]
    simp [s, x0]
  · rw [coeff_mk]
    have h := X_pow_dvd_iff.mp (hsucc 0 l) 1 (by omega)
    rw [map_sub, sub_eq_zero] at h
    rw [show (1 : ℕ) = 0 + 1 from rfl, h]
    simp [s, x0]
  · ext n
    have h1 := dvd_aeval_sub_of_dvd_sub _ (hγ n) (ρ i)
    have h2 := dvd_trans (pow_dvd_pow PowerSeries.X (Nat.le_succ (n + 1))) ((hs n).2 i hi)
    have h3 := X_pow_dvd_iff.mp (by simpa using dvd_add h1 h2) n (Nat.lt_succ_self n)
    simpa using h3

end ArithmeticCore.UniformExplicitBoundsForm

end

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm
open MvPolynomial NumberField Module ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta ArithmeticCore.One ArithmeticCore.NumberFields
  ArithmeticCore.NumberFields.Constants2
open StatementData (ht)

namespace HeightComparison

theorem ht_nonneg {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem one_le_height2 {K γ : Type} [Field K] [NumberField K] [Fintype γ] (c : γ → K) : 1 ≤
    parameterHeight c := by
  unfold parameterHeight
  linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => ht_nonneg (c k)]

theorem bounded_mono140 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : ArithmeticCore.V.Vojta.Bounded2 g P)
    (hg : g ≤ g') :
    ArithmeticCore.V.Vojta.Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem system_size_mono {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} {𝓛 : RationalPolynomialData σ r} {g g' : ℕ}
    (h : 𝓛.Size2 g)
    (hg : g ≤ g') : 𝓛.Size2 g' :=
  ⟨h.1.trans hg, fun i => bounded_mono140 (h.2.1 i) hg, fun i => bounded_mono140 (h.2.2 i) hg⟩

theorem relation_height_bound_mono {σ K : Type} [Field K] [NumberField K] {e e' : ℕ} {r r' : ℝ} {t : σ → K}
    (h : HasBoundedRelation e r t) (he : e ≤ e') (hr : r ≤ r') : HasBoundedRelation e' r' t := by
  obtain ⟨H, hH, hHRel, hc, hHSpec⟩ := h
  exact ⟨H, hH, hHRel.trans he, fun α => (hc α).trans hr, hHSpec⟩

theorem relation_of_zero_coordinate {K : Type} [Field K] [NumberField K] {s e : ℕ} {r : ℝ}
    {t : Fin s → K} (i : Fin s)
    (hi : t i = 0) (he : 1 ≤ e) (hr : 0 ≤ r) : HasBoundedRelation e r t := by
  classical
  refine ⟨X i, X_ne_zero i, by rw [totalDegree_X]; exact he, fun α => ?_, by simp [hi]⟩
  rw [coeff_X]
  split_ifs <;> simp [StatementData.ht, Height.logHeight₁_one, Height.logHeight₁_zero, hr]

theorem tangent_rows_linear_independent {k : Type} [Field k] {d : ℕ} {𝓛 : RationalPolynomialData (Fin d) 0}
    {c : 𝓛.γ → k}
    {a : Fin d → k} {v : Matrix (Fin 𝓛.s) (Fin d) k} (hWitness : IsCompatible4 𝓛 c a v) :
        LinearIndependent k v.row := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have h0 := congrFun hg (𝓛.e j)
  simp only [Matrix.row, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hWitness.1, Pi.zero_apply] at h0
  simpa using h0

theorem half_quotient_le_mul_sub {J A C : ℝ} {n s : ℕ} (hs : 0 < s) (hJNonneg : 0 ≤ J) (hWitness : J / (n + 2) ≤ A)
    (hC : 2 * (n + 2) * C ≤ J) : J / ((2 * (n + 2) : ℕ) : ℝ) ≤ s * A - C := by
  have hANonneg : 0 ≤ A := le_trans (div_nonneg hJNonneg (by positivity)) hWitness
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hsA : A ≤ s * A := le_mul_of_one_le_left hANonneg hs1
  have hDivJHalves : J / (n + 2) = J / (2 * (n + 2)) + J / (2 * (n + 2)) := by
    field_simp; ring
  have hCLeHalfQuotient : C ≤ J / (2 * (n + 2)) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  push_cast
  linarith

theorem sum_le_cube_mul_height {ι : Type} [Fintype ι] (h : ι → ℝ) {C d : ℕ} {J : ℝ}
    (hValLe7 : ∀ i, h i ≤ (C : ℝ) * (d : ℝ) ^ 2 * (J + 1) + C) (hcard : Fintype.card ι ≤ 2 * C)
    (hC : 6 ≤ C)
    (hD : 16 * d ^ 2 ≤ C) (hIndexJ : 1 ≤ J) : ∑ i, h i ≤ ((C ^ 3 : ℕ) : ℝ) * J := by
  have hC' : (6 : ℝ) ≤ C := by exact_mod_cast hC
  have hD' : 16 * (d : ℝ) ^ 2 ≤ C := by exact_mod_cast hD
  have hCardReal : (Fintype.card ι : ℝ) ≤ 2 * C := by exact_mod_cast hcard
  have hBoundNonneg : 0 ≤ (C : ℝ) * (d : ℝ) ^ 2 * (J + 1) + C := by
    have : (0 : ℝ) ≤ J + 1 := by linarith
    positivity
  have h1 : (C : ℝ) * (d : ℝ) ^ 2 * (J + 1) ≤ C * C * J / 8 :=
    calc (C : ℝ) * (d : ℝ) ^ 2 * (J + 1) ≤ C * (C / 16) * (2 * J) := by
          gcongr
          · linarith
          · linarith
      _ = C * C * J / 8 := by ring
  have h2 : 6 * (C : ℝ) ^ 2 ≤ (C : ℝ) ^ 3 * J := by
    have hCubeBound18 : 6 * (C : ℝ) ^ 2 ≤ (C : ℝ) ^ 3 := by
      have : (0 : ℝ) ≤ (C : ℝ) ^ 2 := by positivity
      nlinarith
    nlinarith
  have h3 : 2 * (C : ℝ) * ((C : ℝ) * (d : ℝ) ^ 2 * (J + 1)) ≤ 2 * C * (C * C * J / 8) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  push_cast
  calc ∑ i, h i ≤ ∑ _i : ι, ((C : ℝ) * (d : ℝ) ^ 2 * (J + 1) + C) :=
        Finset.sum_le_sum fun i _ => hValLe7 i
    _ = (Fintype.card ι : ℝ) * ((C : ℝ) * (d : ℝ) ^ 2 * (J + 1) + C) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ 2 * (C : ℝ) * ((C : ℝ) * (d : ℝ) ^ 2 * (J + 1) + C) := mul_le_mul_of_nonneg_right hCardReal hBoundNonneg
    _ ≤ (C : ℝ) ^ 3 * J := by nlinarith

theorem growth_mul_le_height_div {G Q M : ℕ} {H S J : ℝ} (hG : G ≤ 2 ^ 2 ^ M) (hH : 0 ≤ H) (hS : 0 ≤ S)
    (hIndexJ : (((Q + 2) ^ 2 ^ 2 ^ M : ℕ) : ℝ) * (H + S) ≤ J) : (G : ℝ) * H ≤ J / (Q + 1) := by
  have h1 : (((Q + 1) * G : ℕ) : ℝ) ≤ ((Q + 2) ^ 2 ^ 2 ^ M : ℕ) := by
    exact_mod_cast mul_le_pow_double_exp hG
  push_cast at h1 hIndexJ
  rw [le_div_iff₀ (by positivity)]
  calc (G : ℝ) * H * (Q + 1) = ((Q : ℝ) + 1) * G * H := by ring
    _ ≤ ((Q : ℝ) + 2) ^ 2 ^ 2 ^ M * H := mul_le_mul_of_nonneg_right h1 hH
    _ ≤ ((Q : ℝ) + 2) ^ 2 ^ 2 ^ M * (H + S) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ J := hIndexJ

theorem parameter_and_one_le_height {Q M : ℕ} {H S J : ℝ} (hH : 1 ≤ H) (hS : 0 ≤ S)
    (hIndexJ : (((Q + 2) ^ 2 ^ 2 ^ M : ℕ) : ℝ) * (H + S) ≤ J) : (M : ℝ) ≤ J ∧ 1 ≤ J := by
  have hP : (M : ℝ) ≤ ((Q + 2) ^ 2 ^ 2 ^ M : ℕ) := by exact_mod_cast self_le_pow_double_exp Q M
  have hP1 : (1 : ℝ) ≤ ((Q + 2) ^ 2 ^ 2 ^ M : ℕ) := by exact_mod_cast Nat.one_le_pow _ _ (by omega)
  have hle : (((Q + 2) ^ 2 ^ 2 ^ M : ℕ) : ℝ) ≤ ((Q + 2) ^ 2 ^ 2 ^ M : ℕ) * (H + S) :=
    le_mul_of_one_le_right (by positivity) (by linarith)
  exact ⟨by linarith, by linarith⟩

end HeightComparison

theorem height_estimate_of_lifting_data : HeightIterationStep := by
  intro hSL hFAux3 hTB hA4 hAuxiliaryBound hCAux4 hGM hTranslate2 hPeriodAux k F _ _ _ _ _ d n L Q x₀ 𝓛 c hd hx0 hx1 hsize hCoeffCondition2
      hs hL hNoPair
    hIndexJ
  have hSixLe : 6 ≤ factorialBound d := HeightComparison.six_le_invariantSizeBound d
  have hSixteenDSq : 16 * d ^ 2 ≤ factorialBound d := HeightComparison.sixteen_mul_sq_le_invariantSizeBound d
  have hSizeLe : 4 * (n + 2) * factorialBound d ≤ factorialTowerBound d n L := (HeightComparison.levelParameter_lower_bounds d n L).2
  have hS0 : 0 ≤ logDegreeDiscScale (2 ^ 2 ^ factorialTowerBound d n L) k := le_trans zero_le_one ((hSL k).2 _).1
  obtain ⟨hJ0, hJ1⟩ := HeightComparison.parameter_and_one_le_height (HeightComparison.one_le_height2 c) hS0 hIndexJ
  have hJNonneg : 0 ≤ ht x₀ := by linarith
  by_cases hz : ∃ i, lmulCharpolyCoeffs k d x₀ (𝓛.e i) = 0
  · obtain ⟨i, hi⟩ := hz
    exact HeightComparison.relation_of_zero_coordinate (t := lmulCharpolyCoeffs k d x₀ ∘ 𝓛.e) i hi Nat.one_le_two_pow
      (div_nonneg hJNonneg (by positivity))
  simp only [not_exists] at hz
  obtain ⟨v, hWitness⟩ := hTB k d 𝓛 c _ hCoeffCondition2
  obtain ⟨N, ξ, hN, hξ, hTranslateSpec⟩ := hTranslate2 d
  have hg1 : 2 ^ 2 ^ L ≤ max (2 ^ 2 ^ L) (factorialBound d) := le_max_left _ _
  have hg2 : factorialBound d ≤ max (2 ^ 2 ^ L) (factorialBound d) := le_max_right _ _
  have hsize' := HeightComparison.system_size_mono hsize hg1
  rcases hA4 d k d _ N 𝓛 c _ v ξ le_rfl hsize' hCoeffCondition2 hWitness fun i =>
      HeightComparison.bounded_mono140 (hξ i) hg2 with
    hrel | hLocal9
  ·
    have hFAuxInst := HeightComparison.projective_level_le_double_exp hFAux3 d n L
    exact HeightComparison.relation_height_bound_mono hrel hFAuxInst
      (HeightComparison.growth_mul_le_height_div hFAuxInst (by linarith [HeightComparison.one_le_height2 c]) hS0 hIndexJ)
  have hG := hTranslateSpec k F x₀ 𝓛.s v hd hx0 hx1 (HeightComparison.tangent_rows_linear_independent hWitness) hLocal9
  obtain ⟨r, extendedSystem, c', x, V, A, f, hr, hsr, hSystemSpec, hSystemSize, hc', hApprox, hfAux, hxf, hxP⟩ :=
    hAuxiliaryBound k d _ (factorialBound d) N 𝓛 c _ v ξ (by omega) hg2 hsize' hCoeffCondition2 hWitness hξ hz
  have hHeightLower : 2 * ((n : ℝ) + 2) * (factorialBound d : ℝ) ≤ ht x₀ := by
    have h4 : ((4 * (n + 2) * factorialBound d : ℕ) : ℝ) ≤ (factorialTowerBound d n L : ℝ) := by exact_mod_cast hSizeLe
    push_cast at h4
    have : 0 ≤ ((n : ℝ) + 2) * (factorialBound d : ℝ) := by positivity
    nlinarith
  have hle : ht x₀ / ((2 * (n + 2) : ℕ) : ℝ) ≤ 𝓛.s * symmetricTowerExcess x₀ - factorialBound d :=
    HeightComparison.half_quotient_le_mul_sub hs hJNonneg hNoPair hHeightLower
  have hG' : HasHeightGap x V (ht x₀ / ((2 * (n + 2) : ℕ) : ℝ)) := by
    refine hGM k (Fin 𝓛.s) _ _ f x V _ _ hle ?_
    have e1 : x ∘ f = fun i : {i // aeval (lmulCharpolyCoeffs k d x₀) (ξ i) ≠ 0} =>
        aeval (lmulCharpolyCoeffs k d x₀) (ξ i) :=
      funext fun i => (hxf i).1
    have e2 : V.submatrix id f = Matrix.of fun b (i : {i // aeval (lmulCharpolyCoeffs k d x₀) (ξ i) ≠ 0}) =>
        ∑ l, aeval (lmulCharpolyCoeffs k d x₀) (pderiv l (ξ i)) * v b l := by
      ext b i
      simp [Matrix.submatrix_apply, (hxf i).2 b]
    rw [e1, e2]
    exact hG
  have hValLe7 : ∀ l, ht (x l) ≤ (factorialBound d : ℝ) * (d : ℝ) ^ 2 * (ht x₀ + 1) + factorialBound d := by
    intro l
    obtain ⟨P, hP, hPx⟩ := hxP l
    rw [hPx]
    exact (hCAux4 k F d x₀ hd).2 _ P hP
  have hDLeSq : d ≤ d ^ 2 := Nat.le_self_pow two_ne_zero d
  have hcard : Fintype.card (Fin 𝓛.s ⊕ Fin r) ≤ 2 * factorialBound d := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have hsum := HeightComparison.sum_le_cube_mul_height _ hValLe7 hcard hSixLe hSixteenDSq hJ1
  have hCubeBound18 : 2 * factorialBound d ≤ factorialBound d ^ 3 := by
    have e : factorialBound d ^ 3 = factorialBound d * factorialBound d * factorialBound d := by ring
    rw [e]
    exact Nat.mul_le_mul_right _ (le_trans (by omega) (Nat.mul_le_mul hSixLe hSixLe))
  have hrel := hPeriodAux k (factorialBound d ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) Q 𝓛.s r extendedSystem c' x V A (ht x₀)
      (by omega)
    (HeightComparison.two_mul_add_two_le_pow d n L hL) hs hr (by omega) hSystemSpec
    (HeightComparison.system_size_mono hSystemSize (HeightComparison.twice_max_factorial_add_one_le d L)) hApprox
        (by rw [hc']; exact hIndexJ) hsum hG'
  rw [hfAux] at hrel
  exact hrel

end ArithmeticCore.UniformExplicitBoundsForm

end
