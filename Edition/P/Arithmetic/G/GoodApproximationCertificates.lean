/- Reading edition
Defines good approximants with controlled height, exceptional primes and reductions near
combination systems, together with scale hypotheses and approximation certificates, and
shows scale hypotheses produce certificates with explicit error terms.
-/

import P.Auxiliary.S.ScaleHypothesesAndApproxCertificates
import P.CoordinateModels.S.ScaleMomentFrameApproximation
import P.Arithmetic.S.ScaleLiftMonotonicityAndPrimeSystems

section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticCore.E.scaleParams
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm AuxiliaryTheory.EffectiveMixedShimuraModelForm.ScaleAssembly MetricCone

abbrev etaOfScale (t : ℝ) : ℝ := t⁻¹ ^ 2
theorem eta_of_scale_bounds {t : ℝ} (h : 3 ≤ t) : 0 < etaOfScale t ∧ etaOfScale t < 1 / 4 := by
  refine ⟨by positivity, ?_⟩
  rw [etaOfScale, inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]
  nlinarith
abbrev ceilLogPow (b : ℕ) (t : ℝ) : ℕ := ⌈t ^ b⌉₊
theorem log_pow_le_ceil {b : ℕ} {t : ℝ} : t ^ b ≤ ceilLogPow b t := Nat.le_ceil _
abbrev PrimeSchemeFamily (A : ArithmeticModel) (n : ℕ) (J t : ℝ) (Λ : Finset ℝ) : Type 1 :=
  ∀ p : Nat.Primes, J ^ 10 ≤ (p : ℕ) → (p : ℕ) ≤ 2 * J ^ 10 →
      PrimeCoordinates.CombinationSystem (p := p) (A.res p) n (etaOfScale t) Λ

variable {A : ArithmeticModel} (d : DegreeTheory A) {n : ℕ} {J t : ℝ} {Λ : Finset ℝ} (𝒥 : PrimeSchemeFamily A n J t Λ)

open Classical in
def GoodApprox (C : ℕ) (l : Λ) (j : Fin n) (z : ℝ) (L : SampleDomain → ℤ) (y : A.M.F) (badLocus : Finset ℕ) : Prop :=
  A.isFiniteBasic y ∧ y.mean2 = 0 ∧ y.step (t + 2) = ⊥ ∧ y.step (-(t + 2)) = ⊤ ∧
    d.D y ≤ (1 + 3 / √t) * (j + 1) * PrimeCoordinates.lo (etaOfScale t) l * PrimeCoordinates.dyadicScale (etaOfScale t) * z + t ^ C ∧
    (badLocus.card : ℝ) ≤ t⁻¹ ^ 5 * primeDivisors J ∧
    ∀ (p : Nat.Primes) h h', p.1 ∉ badLocus → ∀ (E : SampleDomain → ZMod ((p : ℕ) ^ n)) (I : Finset CoordSlot), Uniform2 E →
      CoordIndex.On2 (Setoid.ker E) I → CoordIndex.On2 (Setoid.ker L) I → PrimeCoordinates.finiteProb I (fun ω => E ω ≠ L ω) ≤
          J⁻¹ ^ 4 →
      dist (A.restrictValue p y) ((𝒥 p h h').comb (fun _ : Unit => E) fun q => if q.2 =
          (l, j) then 1 else 0) ≤
        2 * t⁻¹ ^ 5

abbrev ackermannBound2 (t : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, PrimeCoordinates.lo (etaOfScale t) l ^ 2 * PrimeCoordinates.dyadicScale (etaOfScale t)
abbrev linearBudget (t : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, PrimeCoordinates.lo (etaOfScale t) l * PrimeCoordinates.dyadicScale (etaOfScale t)

structure ScaleHypotheses (b C : ℕ) (J t : ℝ) (Λ : Finset ℝ)
    (ζ : ∀ P : Nat.Primes, PrimePowerCombination (p := P) (A.res P) n) : Prop where
  hLogLarge : 3 ≤ t
  mem : ∀ l ∈ Λ, 0 < l ∧ PrimeCoordinates.upperWindow (etaOfScale t) l ≤ t ^ b
  card : (Λ.card : ℝ) ≤ 2 * t ^ 2
  spanningFamily : ∃ 𝒥 : PrimeSchemeFamily A n J t Λ, (∀ P h h', (𝒥 P h h').SatisfiesFiberIdentity ∧ @ζ P =
      @schemeTensor _ _ _ _ _ _ _ (𝒥 P h h')) ∧
    ∀ (l : Λ) (j : Fin n) (z : ℝ) (L : SampleDomain → ℤ), C * t ≤ z → z ≤ 2 * J → PrimeCoordinates.BoxLaw J z L →
      ∃ y badLocus, GoodApprox d 𝒥 C l j z L y badLocus

structure ApproxCertificate (c : ℝ) (b C : ℕ) (J t κ : ℝ) (ζ : ∀ P : Nat.Primes, PrimePowerCombination (p := P) (A.res P) n)
    (j : Fin n) (z : ℝ)
    (L : SampleDomain → ℤ) (y : A.M.F) (badLocus : Finset ℕ) (err : Nat.Primes → ℝ) : Prop where
  mean : |y.mean2| ≤ 4 * t ^ 2
  low_digit_sum_nonneg : ∀ P, 0 ≤ err P
  height : ∀ T : Finset Nat.Primes, d.D y + ∑ P ∈ T, err P * Real.log P ≤
    (1 + 3 / √t) * (j + 1) * κ * z +
      2 * t ^ 2 * (t ^ b * t ^ C + 2 * c * (t ^ (b + 5)) ^ 2)
  hBadLocusCard : (badLocus.card : ℝ) ≤ 2 * t⁻¹ ^ 3 * primeDivisors J
  red : ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 → P.1 ∉ badLocus →
    ∀ E : Unit → SampleDomain → ZMod ((P : ℕ) ^ n), (Uniform2 fun ω α => E α ω) →
    (prob fun ω => ∃ α, E α ω ≠ (L ω : ZMod _)) ≤ J⁻¹ ^ 4 →
             dist (A.restrictValue P y) (ζ P E (Pi.single ((), j) 1)) ≤
      2 * t ^ 2 * (2 + t ^ b * (2 * t⁻¹ ^ 5) + √(8 * t ^ (b + 5) * err P))

variable {d 𝒥} {C : ℕ} {l : Λ} {j : Fin n} {z : ℝ} {L : SampleDomain → ℤ} {y : A.M.F} {badLocus : Finset ℕ}

theorem GoodApprox.bounded2 (h : GoodApprox d 𝒥 C l j z L y badLocus) : y.SupportedIn (t + 2) :=
  ⟨fun _ ha => top_le_iff.1 (h.2.2.2.1.ge.trans (y.anti ha)),
    fun _ ha => le_bot_iff.1 ((y.anti ha.le).trans h.2.2.1.le)⟩

open Classical in
theorem GoodApprox.reduce2 (h : GoodApprox d 𝒥 C l j z L y badLocus) (hL : Loc L) {P : Nat.Primes} (h₁ h₂)
    (hP : P.1 ∉ badLocus)
    {E : Unit → SampleDomain → ZMod ((P : ℕ) ^ n)} (hE : Uniform2 fun ω α => E α ω)
    (hat : (prob fun ω => ∃ α, E α ω ≠ (L ω : ZMod _)) ≤ J⁻¹ ^ 4) :
    dist (A.restrictValue P y) ((𝒥 P h₁ h₂).comb E fun q => if q.2 = (l, j) then 1 else 0) ≤
        2 * t⁻¹ ^ 5 := by
  have hEUnit : Uniform2 (E ()) := (PrimeCoordinates.nondegenerate_family_iff.1 hE).1 ()
  obtain ⟨I, hI⟩ := hEUnit.1.pair2 hL
  have hEDepends : DependsOn (E ()) (I : Set CoordSlot) := fun _ _ e => congrArg Prod.fst (hI e)
  have hLDepends : DependsOn L (I : Set CoordSlot) := fun _ _ e => congrArg Prod.snd (hI e)
  have dep : DependsOn (fun ω => E () ω ≠ L ω) (I : Set CoordSlot) := fun _ _ e => by
    simp only [hEDepends e, hLDepends e]
  refine h.2.2.2.2.2.2 P h₁ h₂ hP (E ()) I hEUnit (PrimeCoordinates.dependsOn_iff_kerOn.1 hEDepends)
      (PrimeCoordinates.dependsOn_iff_kerOn.1 hLDepends) ?_
  rw [← PrimeCoordinates.prob_eq_local dep]
  exact (ModularEquidistribution.prob_mono fun ω hω => ⟨(), hω⟩).trans hat

theorem ScaleHypotheses.exists_certificate {c : ℝ} (hA : d.DegreeEstimates c) {b : ℕ} {ζ} (h : ScaleHypotheses d b C J t Λ ζ)
    (j : Fin n)
    (hz : C * t ≤ z) (hz' : z ≤ 2 * J) (size : PrimeCoordinates.BoxLaw J z L) : ∃ y badLocus err,
      (A.isFiniteBasic y ∧ LocalModels.IsIntegerStep y ⌊t ^ (b + 5)⌋₊) ∧
          ApproxCertificate d c b C J t (ackermannBound2 t Λ) ζ j z L y badLocus err := by
  classical
  obtain ⟨ht, mem, card, 𝒥, hζ, h⟩ := h
  obtain ⟨hη, eta_le_one_div_fifty⟩ := eta_of_scale_bounds ht
  have hΛ : ∀ l ∈ Λ, 0 ≤ PrimeCoordinates.lo (etaOfScale t) l ∧ PrimeCoordinates.lo (etaOfScale t) l ≤ t ^ b := fun l hl =>
    ⟨mul_nonneg (mem l hl).1.le (by linarith),
      le_trans (mul_le_mul_of_nonneg_left (by linarith) (mem l hl).1.le) (mem l hl).2⟩
  have hL := size.compare_of_coordinate_dependence
  choose y₀ badFamily lift using fun l => h l j z L hz hz' size
  choose y₁ fin component2 ht₁ controlled_approx_of_same_point using fun l : Λ =>
    exists_scaled_step_approx d (lift l).1 (lift l).bounded2 (PrimeCoordinates.lo (etaOfScale t) l).toNNReal
  have coe : ∀ l : Λ, ((PrimeCoordinates.lo (etaOfScale t) l).toNNReal : ℝ) = PrimeCoordinates.lo (etaOfScale t) l :=
      fun l => Real.coe_toNNReal _ (hΛ l l.2).1
  simp only [coe] at component2 ht₁
  have t₀ : 0 < t := by linarith
  have hCardLambdaLe : ((Finset.univ : Finset Λ).card : ℝ) ≤ 2 * t ^ 2 := by simpa using card
  have pairing_radical_bound : ∀ {f : Λ → ℝ} {m : ℝ}, 0 ≤ m → (∀ l, f l ≤ m) → ∑ l, f l ≤ 2 * t ^ 2 * m :=
      fun hm hf =>
    (Finset.sum_le_card_nsmul _ _ _ fun l _ => hf l).trans
      ((nsmul_eq_mul _ _).trans_le (mul_le_mul_of_nonneg_right hCardLambdaLe hm))
  have range := mul_ceil_le_floor_pow ht b hCardLambdaLe
  have floor : (⌊t ^ (b + 5)⌋₊ : ℝ) ≤ t ^ (b + 5) := Nat.floor_le (by positivity)
  obtain ⟨y, err, hErrSpec, sum⟩ := exists_sum_certificate d y₁ hA (r := ⌈t ^ b * (t + 2)⌉₊ + 1)
    (Nat.le_floor (by exact_mod_cast one_le_pow₀ (by linarith : 1 ≤ t))) fin
    (fun l => (component2 l).of_le2 (by gcongr; exact (hΛ l l.2).2)) Finset.univ range
  refine ⟨y, Finset.univ.biUnion badFamily, err, ⟨sum.fin, hErrSpec.of_le2 range⟩, ?_, sum.low_digit_sum_nonneg,
      fun T => ?_, ?_,
    fun P h₁ h₂ hP E hE hat => ?_⟩
  ·
    have one : ∀ l, |(y₁ l).mean2| ≤ 2 := fun l => by
      have := (Filtration2.abs_degree_sub_le_dist (FiltrationApproximation.mass_eq_one A) _ _).trans (controlled_approx_of_same_point l)
      rwa [Filtration2.degree_smul, (lift l).2.1, mul_zero, sub_zero] at this
    rw [sum.mean]
    linarith [Finset.abs_sum_le_sum_abs (fun l => (y₁ l).mean2) Finset.univ, pairing_radical_bound zero_le_two one]
  ·
    have one : ∀ l : Λ, d.D (y₁ l) - (1 + 3 / √t) * (j + 1) *
        (PrimeCoordinates.lo (etaOfScale t) l ^ 2 * PrimeCoordinates.dyadicScale (etaOfScale t)) * z ≤
        t ^ b * t ^ C := fun l => by
      linarith [ht₁ l, mul_le_mul_of_nonneg_left (lift l).2.2.2.2.1 (hΛ l l.2).1,
        mul_le_mul_of_nonneg_right (hΛ l l.2).2 (pow_pos t₀ C).le]
    have all := pairing_radical_bound (by positivity) one
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      Finset.sum_coe_sort Λ fun l => PrimeCoordinates.lo (etaOfScale t) l ^ 2 * PrimeCoordinates.dyadicScale (etaOfScale t)] at all
    have hCardMulSqLe : (Finset.univ : Finset Λ).card * (2 * c * (⌊t ^ (b + 5)⌋₊ : ℝ) ^ 2) ≤
        2 * t ^ 2 * (2 * c * (t ^ (b + 5)) ^ 2) := by
      have := hA.nonneg
      gcongr
    linarith [sum.height T]
  ·
    have union : ((Finset.univ.biUnion badFamily).card : ℝ) ≤ ∑ l, ((badFamily l).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    refine union.trans ((pairing_radical_bound (by positivity) fun l => (lift l).2.2.2.2.2.1).trans_eq ?_)
    change 2 * t ^ 2 * (t⁻¹ ^ 5 * _) = 2 * t⁻¹ ^ 3 * _
    field_simp
  ·
    have zero : (𝒥 P h₁ h₂).comb E 0 = 0 := by simpa using (𝒥 P h₁ h₂).weighted_sum_smul E 0 0 hE
    have main := sum.red P ((𝒥 P h₁ h₂).comb E)
      (fun l => (PrimeCoordinates.lo (etaOfScale t) l).toNNReal • fun q => if q.2 =
          (l, j) then (1 : ℝ≥0) else 0) zero
      fun u v => (𝒥 P h₁ h₂).weightedGeneratorSum_add E u v hE
    have one : ∀ l : Λ, dist (A.restrictValue P (y₁ l)) ((𝒥 P h₁ h₂).comb E
        ((PrimeCoordinates.lo (etaOfScale t) l).toNNReal • fun q => if q.2 = (l, j) then (1 : ℝ≥0) else 0)) ≤
        2 + t ^ b * (2 * t⁻¹ ^ 5) := fun l => by
      have round := ((ArithmeticModel.lipschitz_reduce P).dist_le_mul _ _).trans ((one_mul _).trans_le (controlled_approx_of_same_point l))
      have red := (lift l).reduce2 hL h₁ h₂ (fun hb =>
          hP (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ l, hb⟩)) hE hat
      rw [(𝒥 P h₁ h₂).weighted_sum_smul E _ _ hE]
      rw [ArithmeticModel.reduce_smul] at round
      refine (dist_triangle _ _ _).trans (add_le_add round ?_)
      rw [MetricCone.dist_smul_smul, coe]
      exact mul_le_mul (hΛ l l.2).2 red dist_nonneg (by positivity)
    have hCardMulSqrtLe : (Finset.univ : Finset Λ).card * √(8 * (⌊t ^ (b + 5)⌋₊ : ℝ) * err P) ≤
        2 * t ^ 2 * √(8 * t ^ (b + 5) * err P) := by
      have := sum.low_digit_sum_nonneg P
      gcongr
    rw [(hζ P h₁ h₂).2, schemeTensor, single_patch_eq_sum]
    linarith [pairing_radical_bound (by positivity) one]

open AuxiliaryTheory.CoordinateModels AuxiliaryTheory.CoordinateModels.FrameApproximation in
theorem scale_estimates_of_approx_property {b : ℕ} {θ : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hb : 3 ≤ b) (ht : 3 ≤ t)
    (small : 3 * etaOfScale t < 1 - θ) (range : t ^ b ≤ J) (hIndexJ : 2 ≤ J)
    (spanningFamily : ArithmeticCore.Scales.hasPrimeCombinationLifts d (fun p _ _ _ 𝒥 => HasFrameApproximation (p := p) 𝒥) n 10 2 b C J t) :
    ∃ ζ ζ' : ∀ P : Nat.Primes, PrimePowerCombination (p := P) (A.res P) n,
        ScaleHypotheses d b C J t (geometricGrid θ (etaOfScale t) (t ^ b)) ζ ∧
      ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
        FrameApproximationData (etaOfScale t) (geometricGrid θ (etaOfScale t) (t ^ b)) (ceilLogPow b t) (ζ' P) (ζ P) := by
  classical
  obtain ⟨hη, eta_le_one_div_fifty⟩ := eta_of_scale_bounds ht
  have hL : 0 < t ^ b := by positivity
  have mem := mem_scales_bounds h0 h1 hη eta_le_one_div_fifty hL
  have pos : ∀ l ∈ geometricGrid θ (etaOfScale t) (t ^ b), 0 < l :=
      fun l hl => (half_pos hL).trans_le (mem l hl).1
  obtain ⟨𝒥, hKN, lifts⟩ := spanningFamily (geometricGrid θ (etaOfScale t) (t ^ b)) (fun l hl => ⟨(mem l hl).1,
    le_trans (le_mul_of_one_le_right (pos l hl).le (by linarith)) (mem l hl).2⟩)
        (scales_separated h0 hη eta_le_one_div_fifty hL)
  have low : 27 ≤ t ^ b :=
    le_trans (by norm_num) ((pow_le_pow_left₀ (by norm_num) ht 3).trans
        (pow_le_pow_right₀ (by linarith) hb))
  have high : 2 * t ^ b ≤ J ^ 10 := by
    nlinarith [pow_le_pow_right₀ (by linarith : 1 ≤ J) (by norm_num : 2 ≤ 10)]
  choose ζ' frameApproximation using fun (P : Nat.Primes) (h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10) =>
    exists_frame_approx_of_density (hKN P h.1 h.2).2 hη.le (scales_nonempty h0 h1 hη eta_le_one_div_fifty hL small)
      (scale_windows_subset_interior h0 h1 hη eta_le_one_div_fifty low (high.trans h.1)) (scales_card_mul_variance_le_two h0 h1 hη eta_le_one_div_fifty)
          (lam := (ceilLogPow b t))
      fun l hl => (mem l hl).2.trans log_pow_le_ceil
  refine ⟨fun P => if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤
      2 * J ^ 10 then schemeTensor (𝒥 P h.1 h.2) else fun _ _ => 0,
    fun P => if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then ζ' P h else fun _ _ => 0,
    ⟨ht, fun l hl => ⟨pos l hl, (mem l hl).2⟩, (scales_card_le h0 h1 hη eta_le_one_div_fifty).trans_eq ?_, 𝒥,
      fun P h h' => ⟨(hKN P h h').1, ?_⟩, lifts⟩, fun P h h' => ?_⟩
  · rw [etaOfScale, inv_pow, div_inv_eq_mul]
  · funext σ _
    exact dite_eq_left ⟨h, h'⟩
  · refine (frameApproximation P ⟨h, h'⟩).congr ?_ ?_ <;> funext σ _ <;> exact dite_eq_left ⟨h, h'⟩

end ArithmeticCore.E.scaleParams
