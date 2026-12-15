/- Reading edition
Introduces the parameter η as inverse squared log of the scale, families of prime-indexed
schemes, and a good approximation predicate. Packages scale hypotheses and shows they
yield approximation certificates with explicit height and reduction errors.
-/

module

public import P.Auxiliary.P.PrimePowerFiltrationCombinationLaws
public import P.PrimeCoordinates.C.CombinationSystemsAndFiberIdentity
public import P.PrimeCoordinates.M.ModularBoxesAndUniformIntegerApproximations
public import P.Auxiliary.M.ModularEquidistributionAndCouplings
public import P.Auxiliary.S.SummedFiltrationCertificates
import P.Auxiliary.P.ProductMeasuresAndUniformIntegerBoxes

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.ScaleAssembly
open MetricCone

theorem loc_sample (z : ℝ) : Loc (PrimeCoordinates.centeredCoord z 0) := ⟨_, PrimeCoordinates.centeredCoord_dependsOn_singleton z 0⟩

theorem dependence_sample_nonpos {z : ℝ} (hz : 0 ≤ z) : totalVariationDistance (pairConsistencyIndicator.map
    (PrimeCoordinates.centeredCoord z 0)) (box_estimate_of_components z) ≤ 0 := by
  classical
  obtain ⟨I, hI, h⟩ := PrimeCoordinates.centeredCoord_nearly_uniform (J := 0) le_rfl hz 0
  refine ciSup_le fun S => ?_
  have dep : DependsOn (fun ω => PrimeCoordinates.centeredCoord z 0 ω ∈ S) (I : Set CoordSlot) := fun ω ω' e => by
    simp only [PrimeCoordinates.dependsOn_iff_kerOn.2 hI e]
  have card : ((PiMeasureBox.box z).card : ℝ) = 2 * ⌊Real.exp z⌋ + 1 := by
    have := Int.card_Icc_of_le (a := -⌊Real.exp z⌋) (b := ⌊Real.exp z⌋)
      (by linarith [Int.floor_nonneg.2 (Real.exp_pos z).le])
    rw [PiMeasureBox.box, ← Int.cast_natCast, this]
    push_cast
    ring
  have inter : (PiMeasureBox.box z : Set ℤ) ∩ S = ((PiMeasureBox.box z).filter (· ∈ S) : Finset ℤ) := by
    ext x
    simp
  rw [map_measureReal_apply (measurable_of_local (loc_sample z)) MeasurableSet.of_discrete, PiMeasureBox.box_measure_eq_uniform,
    uniformOn_real_eq_ncard_div (Finset.finite_toSet _), inter, Set.ncard_coe_finset, Set.ncard_coe_finset, card]
  have := h S
  rw [← PrimeCoordinates.prob_eq_local dep] at this
  simpa [prob, PiMeasureBox.box, Set.preimage] using this

theorem exists_nondegenerate_approx (z : ℝ) (q : ℕ) [NeZero q] : ∃ E : Unit → SampleDomain → ZMod q, (Uniform2 fun ω α => E α ω) ∧
    (0 ≤ z → (prob fun ω => ∃ α, E α ω ≠ (PrimeCoordinates.centeredCoord z 0 ω : ZMod q)) ≤ 2 * q / Real.exp z) := by
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have := isProbabilityMeasure_uniformMod (u := q) (by exact_mod_cast hq)
  obtain ⟨E, hE, h⟩ := ModularEquidistribution.exists_uniform_coupling (q := q) (Z := fun _ : Unit =>
      PrimeCoordinates.centeredCoord z 0) fun _ => loc_sample z
  refine ⟨E, hE, fun hz => h.trans ?_⟩
  rw [ModularEquidistribution.tv_unit_pi (Z := fun ω => PrimeCoordinates.centeredCoord z 0 ω % (q : ℤ))
      ((loc_sample z).comp (· % (q : ℤ)))]
  refine (total_variation_triangle _ ((box_estimate_of_components z).map (· % (q : ℤ))) _).trans ?_
  linarith [ModularEquidistribution.tv_map_le (loc_sample z) (· % (q : ℤ)) (box_estimate_of_components z),
      dependence_sample_nonpos hz, tvDist_box_mod_le z hq]

abbrev etaOfScale (J : ℝ) : ℝ := (Real.log J)⁻¹ ^ 2
theorem eta_of_scale_bounds {J : ℝ} (h : 3 ≤ Real.log J) : 0 < etaOfScale J ∧ etaOfScale J < 1 / 4 := by
  refine ⟨by positivity, ?_⟩
  rw [etaOfScale, inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]
  nlinarith
abbrev primeDivisors (J : ℝ) : ℕ := ((Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime).card
abbrev PrimeSchemeFamily (A : ArithmeticModel) (n : ℕ) (J : ℝ) (Λ : Finset ℝ) : Type 1 :=
  ∀ p : Nat.Primes, J ^ 10 ≤ (p : ℕ) → (p : ℕ) ≤ 2 * J ^ 10 → PrimeCoordinates.CombinationSystem (p := p) (A.res p) n (etaOfScale J) Λ

variable {A : ArithmeticModel} (d : DegreeTheory A) {n : ℕ} {J : ℝ} {Λ : Finset ℝ} (𝒥 : PrimeSchemeFamily A n J Λ)

open Classical in
def GoodApprox (C : ℕ) (l : Λ) (j : Fin n) (z : ℝ) (L : SampleDomain → ℤ) (y : A.M.F) (badLocus : Finset ℕ) : Prop :=
  A.isFiniteBasic y ∧ y.mean2 = 0 ∧ y.step (Real.log J + 2) = ⊥ ∧ y.step (-(Real.log J + 2)) = ⊤ ∧
    d.D y ≤ (1 + 3 / √(Real.log J)) * (j + 1) * PrimeCoordinates.lo (etaOfScale J) l * PrimeCoordinates.dyadicScale
        (etaOfScale J) * z + Real.log J ^ C ∧
    (badLocus.card : ℝ) ≤ (Real.log J)⁻¹ ^ 5 * primeDivisors J ∧
    ∀ (p : Nat.Primes) h h', p.1 ∉ badLocus → ∀ (E : SampleDomain → ZMod ((p : ℕ) ^ n)) (I : Finset CoordSlot), Uniform2 E →
      CoordIndex.On2 (Setoid.ker E) I → CoordIndex.On2 (Setoid.ker L) I → PrimeCoordinates.finiteProb I (fun ω => E ω ≠ L ω) ≤ J⁻¹ ^ 4 →
      dist (A.restrictValue p y) ((𝒥 p h h').comb (fun _ : Unit => E) fun q => if q.2 = (l, j) then 1 else 0) ≤
        2 * (Real.log J)⁻¹ ^ 5

abbrev ackermannBound2 (J : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, PrimeCoordinates.lo (etaOfScale J) l ^ 2 *
    PrimeCoordinates.dyadicScale (etaOfScale J)
abbrev linearBudget (J : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, PrimeCoordinates.lo (etaOfScale J) l *
    PrimeCoordinates.dyadicScale (etaOfScale J)

structure ScaleHypotheses (b C : ℕ) (J : ℝ) (Λ : Finset ℝ) (ζ : ∀ P : Nat.Primes, PrimePowerCombination (p := P) (A.res P) n) : Prop where
  hLogLarge : 3 ≤ Real.log J
  mem : ∀ l ∈ Λ, 0 < l ∧ PrimeCoordinates.upperWindow (etaOfScale J) l ≤ Real.log J ^ b
  card : (Λ.card : ℝ) ≤ 2 * Real.log J ^ 2
  spanningFamily : ∃ 𝒥 : PrimeSchemeFamily A n J Λ, (∀ P h h', (𝒥 P h h').SatisfiesFiberIdentity ∧ @ζ P =
      @schemeTensor _ _ _ _ _ _ _ (𝒥 P h h')) ∧
    ∀ (l : Λ) (j : Fin n) (z : ℝ) (L : SampleDomain → ℤ), C * Real.log J ≤ z → z ≤ 2 * J → PrimeCoordinates.BoxLaw J z L →
      ∃ y badLocus, GoodApprox d 𝒥 C l j z L y badLocus

structure ApproxCertificate (c : ℝ) (b C : ℕ) (J κ : ℝ) (ζ : ∀ P : Nat.Primes, PrimePowerCombination (p :=
    P) (A.res P) n) (j : Fin n) (z : ℝ)
    (L : SampleDomain → ℤ) (y : A.M.F) (badLocus : Finset ℕ) (err : Nat.Primes → ℝ) : Prop where
  mean : |y.mean2| ≤ 4 * Real.log J ^ 2
  low_digit_sum_nonneg : ∀ P, 0 ≤ err P
  height : ∀ T : Finset Nat.Primes, d.D y + ∑ P ∈ T, err P * Real.log P ≤
    (1 + 3 / √(Real.log J)) * (j + 1) * κ * z +
      2 * Real.log J ^ 2 * (Real.log J ^ b * Real.log J ^ C + 2 * c * (Real.log J ^ (b + 5)) ^ 2)
  hBadLocusCard : (badLocus.card : ℝ) ≤ 2 * (Real.log J)⁻¹ ^ 3 * primeDivisors J
  red : ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 → P.1 ∉ badLocus →
    ∀ E : Unit → SampleDomain → ZMod ((P : ℕ) ^ n), (Uniform2 fun ω α => E α ω) →
    (prob fun ω => ∃ α, E α ω ≠ (L ω : ZMod _)) ≤ J⁻¹ ^ 4 → dist (A.restrictValue P y) (ζ P E (Pi.single ((), j) 1)) ≤
      2 * Real.log J ^ 2 * (2 + Real.log J ^ b * (2 * (Real.log J)⁻¹ ^ 5) + √(8 * Real.log J ^ (b + 5) * err P))

variable {d 𝒥} {C : ℕ} {l : Λ} {j : Fin n} {z : ℝ} {L : SampleDomain → ℤ} {y : A.M.F} {badLocus : Finset ℕ}

theorem GoodApprox.bounded2 (h : GoodApprox d 𝒥 C l j z L y badLocus) : y.SupportedIn (Real.log J + 2) :=
  ⟨fun _ ha => top_le_iff.1 (h.2.2.2.1.ge.trans (y.anti ha)),
    fun _ ha => le_bot_iff.1 ((y.anti ha.le).trans h.2.2.1.le)⟩

open Classical in
theorem GoodApprox.reduce2 (h : GoodApprox d 𝒥 C l j z L y badLocus) (hL : Loc L) {P : Nat.Primes} (h₁ h₂) (hP : P.1 ∉ badLocus)
    {E : Unit → SampleDomain → ZMod ((P : ℕ) ^ n)} (hE : Uniform2 fun ω α => E α ω)
    (hat : (prob fun ω => ∃ α, E α ω ≠ (L ω : ZMod _)) ≤ J⁻¹ ^ 4) :
    dist (A.restrictValue P y) ((𝒥 P h₁ h₂).comb E fun q => if q.2 = (l, j) then 1 else 0) ≤ 2 * (Real.log J)⁻¹ ^ 5 := by
  have hEUnit : Uniform2 (E ()) := (PrimeCoordinates.nondegenerate_family_iff.1 hE).1 ()
  obtain ⟨I, hI⟩ := hEUnit.1.pair2 hL
  have hEDepends : DependsOn (E ()) (I : Set CoordSlot) := fun _ _ e => congrArg Prod.fst (hI e)
  have hLDepends : DependsOn L (I : Set CoordSlot) := fun _ _ e => congrArg Prod.snd (hI e)
  have dep : DependsOn (fun ω => E () ω ≠ L ω) (I : Set CoordSlot) := fun _ _ e => by simp only [hEDepends e, hLDepends e]
  refine h.2.2.2.2.2.2 P h₁ h₂ hP (E ()) I hEUnit (PrimeCoordinates.dependsOn_iff_kerOn.1 hEDepends)
      (PrimeCoordinates.dependsOn_iff_kerOn.1 hLDepends) ?_
  rw [← PrimeCoordinates.prob_eq_local dep]
  exact (ModularEquidistribution.prob_mono fun ω hω => ⟨(), hω⟩).trans hat

open Classical in
theorem single_patch_eq_sum (η : ℝ) (j : Fin n) :
    (fun q : Unit × Λ × Fin n => (Pi.single ((), j) 1 : Unit × Fin n → ℝ≥0) (q.1, q.2.2) * (PrimeCoordinates.lo η q.2.1).toNNReal) =
      ∑ l : Λ, (PrimeCoordinates.lo η l).toNNReal • fun q : Unit × Λ × Fin n => if q.2 = (l, j) then (1 : ℝ≥0) else 0 := by
  funext ⟨u, l, j'⟩
  rw [Finset.sum_apply, Finset.sum_eq_single l (fun l' _ ne => by simp [ne.symm]) (by simp)]
  by_cases e : j' = j <;> simp [e]

theorem mul_ceil_le_floor_pow {t : ℝ} (ht : 3 ≤ t) (b : ℕ) {N : ℕ} (hN : (N : ℝ) ≤ 2 * t ^ 2) :
    N * (⌈t ^ b * (t + 2)⌉₊ + 1) ≤ ⌊t ^ (b + 5)⌋₊ := by
  have u : 1 ≤ t ^ b := one_le_pow₀ (by linarith)
  have ceil := (Nat.ceil_lt_add_one (show 0 ≤ t ^ b * (t + 2) by positivity)).le
  have hCubeLe : 2 * (t + 4) ≤ t ^ 3 := by nlinarith [mul_le_mul ht ht (by norm_num) (by linarith)]
  refine Nat.le_floor ?_
  push_cast
  calc (N : ℝ) * (⌈t ^ b * (t + 2)⌉₊ + 1) ≤ 2 * t ^ 2 * (t ^ b * (t + 4)) := by
        gcongr
        linarith
    _ = t ^ b * t ^ 2 * (2 * (t + 4)) := by ring
    _ ≤ t ^ b * t ^ 2 * t ^ 3 := by gcongr
    _ = t ^ (b + 5) := by ring

theorem ScaleHypotheses.exists_certificate {c : ℝ} (hA : d.DegreeEstimates c) {b : ℕ} {ζ} (h : ScaleHypotheses d b C J Λ ζ) (j : Fin n)
    (hz : C * Real.log J ≤ z) (hz' : z ≤ 2 * J) (size : PrimeCoordinates.BoxLaw J z L) : ∃ y badLocus err,
      (A.isFiniteBasic y ∧ LocalModels.IsIntegerStep y ⌊Real.log J ^ (b + 5)⌋₊) ∧
          ApproxCertificate d c b C J (ackermannBound2 J Λ) ζ j z L y badLocus err := by
  classical
  obtain ⟨ht, mem, card, 𝒥, hζ, h⟩ := h
  obtain ⟨hη, hBound⟩ := eta_of_scale_bounds ht
  have hΛ : ∀ l ∈ Λ, 0 ≤ PrimeCoordinates.lo (etaOfScale J) l ∧ PrimeCoordinates.lo (etaOfScale J) l ≤ Real.log J ^ b := fun l hl =>
    ⟨mul_nonneg (mem l hl).1.le (by linarith),
      le_trans (mul_le_mul_of_nonneg_left (by linarith) (mem l hl).1.le) (mem l hl).2⟩
  have hL := size.compare_of_coordinate_dependence
  choose y₀ badFamily lift using fun l => h l j z L hz hz' size
  choose y₁ fin component2 ht₁ controlled_approx_of_same_point using fun l : Λ =>
    exists_scaled_step_approx d (lift l).1 (lift l).bounded2 (PrimeCoordinates.lo (etaOfScale J) l).toNNReal
  have coe : ∀ l : Λ, ((PrimeCoordinates.lo (etaOfScale J) l).toNNReal : ℝ) = PrimeCoordinates.lo (etaOfScale J) l :=
      fun l => Real.coe_toNNReal _ (hΛ l l.2).1
  simp only [coe] at component2 ht₁
  set t := Real.log J
  have t₀ : 0 < t := by linarith
  have hCardLambdaLe : ((Finset.univ : Finset Λ).card : ℝ) ≤ 2 * t ^ 2 := by simpa using card
  have hSumLeCardBound : ∀ {f : Λ → ℝ} {m : ℝ}, 0 ≤ m → (∀ l, f l ≤ m) → ∑ l, f l ≤ 2 * t ^ 2 * m := fun hm hf =>
    (Finset.sum_le_card_nsmul _ _ _ fun l _ => hf l).trans
      ((nsmul_eq_mul _ _).trans_le (mul_le_mul_of_nonneg_right hCardLambdaLe hm))
  have range := mul_ceil_le_floor_pow ht b hCardLambdaLe
  have floor : (⌊t ^ (b + 5)⌋₊ : ℝ) ≤ t ^ (b + 5) := Nat.floor_le (by positivity)
  obtain ⟨y, err, hErrSpec, sum⟩ := exists_sum_certificate d y₁ hA (r := ⌈t ^ b * (t + 2)⌉₊ + 1)
    (Nat.le_floor (by exact_mod_cast one_le_pow₀ (by linarith : 1 ≤ t))) fin
    (fun l => (component2 l).of_le2 (by gcongr; exact (hΛ l l.2).2)) Finset.univ range
  refine ⟨y, Finset.univ.biUnion badFamily, err, ⟨sum.fin, hErrSpec.of_le2 range⟩, ?_, sum.low_digit_sum_nonneg, fun T => ?_, ?_,
    fun P h₁ h₂ hP E hE hat => ?_⟩
  ·
    have one : ∀ l, |(y₁ l).mean2| ≤ 2 := fun l => by
      have := (Filtration2.abs_degree_sub_le_dist (FiltrationApproximation.mass_eq_one A) _ _).trans (controlled_approx_of_same_point l)
      rwa [Filtration2.degree_smul, (lift l).2.1, mul_zero, sub_zero] at this
    rw [sum.mean]
    linarith [Finset.abs_sum_le_sum_abs (fun l => (y₁ l).mean2) Finset.univ, hSumLeCardBound zero_le_two one]
  ·
    have one : ∀ l : Λ, d.D (y₁ l) - (1 + 3 / √t) * (j + 1) * (PrimeCoordinates.lo (etaOfScale J) l ^ 2 *
        PrimeCoordinates.dyadicScale (etaOfScale J)) * z ≤
        t ^ b * t ^ C := fun l => by
      linarith [ht₁ l, mul_le_mul_of_nonneg_left (lift l).2.2.2.2.1 (hΛ l l.2).1,
        mul_le_mul_of_nonneg_right (hΛ l l.2).2 (pow_pos t₀ C).le]
    have all := hSumLeCardBound (by positivity) one
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      Finset.sum_coe_sort Λ fun l => PrimeCoordinates.lo (etaOfScale J) l ^ 2 * PrimeCoordinates.dyadicScale (etaOfScale J)] at all
    have hCardMulSqLe : (Finset.univ : Finset Λ).card * (2 * c * (⌊t ^ (b + 5)⌋₊ : ℝ) ^ 2) ≤
        2 * t ^ 2 * (2 * c * (t ^ (b + 5)) ^ 2) := by
      have := hA.nonneg
      gcongr
    linarith [sum.height T]
  ·
    have union : ((Finset.univ.biUnion badFamily).card : ℝ) ≤ ∑ l, ((badFamily l).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    refine union.trans ((hSumLeCardBound (by positivity) fun l => (lift l).2.2.2.2.2.1).trans_eq ?_)
    change 2 * t ^ 2 * (t⁻¹ ^ 5 * _) = 2 * t⁻¹ ^ 3 * _
    field_simp
  ·
    have zero : (𝒥 P h₁ h₂).comb E 0 = 0 := by simpa using (𝒥 P h₁ h₂).weighted_sum_smul E 0 0 hE
    have main := sum.red P ((𝒥 P h₁ h₂).comb E)
      (fun l => (PrimeCoordinates.lo (etaOfScale J) l).toNNReal • fun q => if q.2 = (l, j) then (1 : ℝ≥0) else 0) zero
      fun u v => (𝒥 P h₁ h₂).weightedGeneratorSum_add E u v hE
    have one : ∀ l : Λ, dist (A.restrictValue P (y₁ l)) ((𝒥 P h₁ h₂).comb E
        ((PrimeCoordinates.lo (etaOfScale J) l).toNNReal • fun q => if q.2 = (l, j) then (1 : ℝ≥0) else 0)) ≤
        2 + t ^ b * (2 * t⁻¹ ^ 5) := fun l => by
      have round := ((ArithmeticModel.lipschitz_reduce P).dist_le_mul _ _).trans ((one_mul _).trans_le
          (controlled_approx_of_same_point l))
      have red := (lift l).reduce2 hL h₁ h₂ (fun hb => hP (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ l, hb⟩)) hE hat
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
    linarith [hSumLeCardBound (by positivity) one]

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.ScaleAssembly
