/- Reading edition
Uses barycenter convergence for independent copies and controlled digit approximations to
bound the squared norm and asymptotic error of a stabilizer projection.
-/

module

public import P.PrimeCoordinates.W.WeightedDigitVectorProjection

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.WeightedDigitApproximation
open MetricCone CompleteCATZeroSpace

section Seq
variable {Γ : Type} [Fintype Γ]
def NondegenerateSequence (E : ℕ → SampleDomain → Γ) : Prop :=
  ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ), Uniform2 fun ω α => E (i α) ω
variable {E : ℕ → SampleDomain → Γ} (hE : NondegenerateSequence E)
include hE
theorem NondegenerateSequence.pair2 {a b : ℕ} (h : a ≠ b) : Uniform2 (pair2 (E a) (E b)) :=
  nondegenerate_comp_equiv (hE (Fin 2) ⟨![a, b], by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [h, h.symm]⟩) (finTwoArrowEquiv Γ)
theorem NondegenerateSequence.exists_independent_copies : ∃ g, IndependentCopiesOver (E 0) (fun i => E (i + 1)) g := by
  choose g hg using fun i : ℕ =>
    exists_renaming_of_fiberCount_eq (hE.pair2 (a := 0) (b := 1) (by simp)) (hE.pair2 (a := 0) (b := i + 1) (by simp))
  refine ⟨g, fun i => congrArg (Prod.fst ∘ ·) (hg i), fun i => congrArg (Prod.snd ∘ ·) (hg i), fun i => ?_⟩
  refine (indep_pair_of_pair_indep (E := fun α : Fin (i + 2) => E α) (hE _ Fin.valEmbedding) (Fin.last _)).mono (fun _ _ e => e)
    fun _ _ e => Prod.ext ?_ (funext fun l => ?_)
  · exact congrFun e ⟨0, (Fin.last_pos).ne⟩
  · exact congrFun e ⟨⟨l + 1, by omega⟩, by simp [Fin.ext_iff]; omega⟩
end Seq

section Auxiliary22
variable {K : Type} [Field K] {W : EquivariantModel K} {Γ : Type} [Fintype Γ] [AddCommGroup Γ]
omit [AddCommGroup Γ] in
theorem NondegenerateSequence.tendsto_barycenter_stabilizerProj {E : ℕ → SampleDomain → Γ} (hE : NondegenerateSequence E) {z : (SampleDomain → Γ) → (SampleDomain → Γ) → W.M.F}
    (hz : ∀ (g : RenamingGroup) L L', Uniform2 (PrimeCoordinates.pair2 L L') → g • z L L' = z (rename2 g L) (rename2 g L')) :
    Tendsto (prefixBarycenter fun i => z (E 0) (E (i + 1))) atTop (𝓝 (stabilizerProj (E 0) (z (E 0) (E 1)))) := by
  obtain ⟨g, hg⟩ := hE.exists_independent_copies
  have hPairZeroOne := hE.pair2 (a := 0) (b := 1) (by simp)
  have fix : Invariant2 (PrimeCoordinates.pair2 (E 0) (E (0 + 1))) (z (E 0) (E 1)) := fun g e => by
    rw [hz g _ _ hPairZeroOne, show rename2 g (E 0) = E 0 from congrArg (Prod.fst ∘ ·) e,
      show rename2 g (E 1) = E 1 from congrArg (Prod.snd ∘ ·) e]
  have := (independent_copy_average_limits hg fix).2
  simp only [hz _ _ _ hPairZeroOne, hg.keep] at this
  exact this.congr fun N => uniformBarycenter_congr fun i _ => congrArg _ (hg.move i)
def shiftedPair (c : ℝ≥0) (y : (SampleDomain → Γ) → W.M.F) (L L' : SampleDomain → Γ) : W.M.F := y L' ⊞₂ c • partitionValue W fun ω => L ω + L' ω
theorem shiftedPair_equivariant {y : (SampleDomain → Γ) → W.M.F} (hy : Eqv y) (c : ℝ≥0) (g : RenamingGroup) (L L' : SampleDomain → Γ) (h : Uniform2 (pair2 L L')) :
    g • shiftedPair c y L L' = shiftedPair c y (rename2 g L) (rename2 g L') := by
  rw [shiftedPair, smul_box2, smul_comm, hy g _ (nondegenerate_snd_of_pair h), smul_partitionElement g (nondegenerate_snd_of_pair (nondegenerate_pair_add_left h)).1]
  rfl
theorem NondegenerateSequence.tendsto_barycenter_shiftedPair {E : ℕ → SampleDomain → Γ} (hE : NondegenerateSequence E) {y : (SampleDomain → Γ) → W.M.F} (hy : Eqv y) (c : ℝ≥0) :
    Tendsto (prefixBarycenter fun i => shiftedPair c y (E 0) (E (i + 1))) atTop (𝓝 (meet2 W c y (E 0))) := by
  rw [projected_shift_eq_of_pair hy c (hE.pair2 (a := 0) (b := 1) (by simp))]
  exact hE.tendsto_barycenter_stabilizerProj (shiftedPair_equivariant hy c)
end Auxiliary22

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {n : ℕ}
theorem digit_zero_zero : slotCompression p 0 (0 : ZMod (p ^ (n + 1))) = 0 := by simp [slotCompression]
theorem digit_zero_one : slotCompression p 0 (1 : ZMod (p ^ (n + 1))) = 1 := by
  have : Fact (1 < p ^ (n + 1)) := ⟨Nat.one_lt_pow n.succ_ne_zero (Fact.out : p.Prime).one_lt⟩
  simp [slotCompression, ZMod.val_one]
def weightedDigitPair (D : WeightedSupportSystem W) (c : ℝ≥0) (β : ℕ → ℝ → ℝ≥0) (L L' : SampleDomain → ZMod (p ^ n)) : W.M.F :=
  weightedDigitVector D β (digitsEquiv2 p n ∘ L') ⊞₂ weightedDigitVector D (fun _ _ => c) fun ω => digitsEquiv2 p n (L ω) + digitsEquiv2 p n (L' ω)

variable [W.IsDense] (D : WeightedSupportSystem W) (c : ℝ≥0) {β : ℕ → ℝ → ℝ≥0} (hβ : ∀ i, isAdmissibleWeight p (β i))
omit [W.IsDense] in
theorem nondegenerate_digit_family {L L' : SampleDomain → ZMod (p ^ n)} (h : Uniform2 (pair2 L L')) :
    Uniform2 (pair2 (digitsEquiv2 p n ∘ L) (digitsEquiv2 p n ∘ L')) := nondegenerate_comp_equiv h ((digitsEquiv2 p n).prodCongr (digitsEquiv2 p n))
omit [W.IsDense] in
theorem weightedDigitVector_digits (β : ℕ → ℝ → ℝ≥0) (L : SampleDomain → ZMod (p ^ n)) : weightedDigitVector D β (digitsEquiv2 p n ∘ L) = weightedDigitConeSum D n β L := by
  rw [weightedDigitVector, ← Function.comp_assoc, Equiv.symm_comp_self, Function.id_comp]
omit [W.IsDense] in
theorem weightedDigitPair_eq_box_sums (β : ℕ → ℝ → ℝ≥0) (L L' : SampleDomain → ZMod (p ^ n)) : weightedDigitPair D c β L L' =
    coneSum (Finset.range n) (fun i => D.fibre_interp_indicator_eq_box_add (β i) (slotCompression p i ∘ L')) ⊞₂
      coneSum (Finset.range n) fun i => D.fibre_interp_indicator_eq_box_add (fun _ => c) fun ω => slotCompression p i (L ω) + slotCompression p i (L' ω) := by
  rw [weightedDigitPair, weightedDigitVector_digits]
  exact congrArg _ (weightedDigitVector_eq_box_sum D fun _ => rfl)
include hβ
theorem weightedDigitPair_equivariant (g : RenamingGroup) (L L' : SampleDomain → ZMod (p ^ n)) (h : Uniform2 (pair2 L L')) :
    g • weightedDigitPair D c β L L' = weightedDigitPair D c β (rename2 g L) (rename2 g L') := by
  rw [weightedDigitPair, smul_box2]
  exact congrArg₂ _ ((weightedDigitVector_symmetric D hβ).eqv g _ (nondegenerate_snd_of_pair (nondegenerate_digit_family h)))
    ((weightedDigitVector_symmetric D fun _ => isAdmissibleWeight.const c).eqv g _ (nondegenerate_snd_of_pair (nondegenerate_pair_add_left (nondegenerate_digit_family h))))
theorem stabilizerProj_weightedDigitPair {ϱ : ℝ≥0} (h0 : ϱ ≠ 0) (hGammaLe10 : ∀ i μ, β i μ ≤ ϱ) {L L' : SampleDomain → ZMod (p ^ n)} (h : Uniform2 (pair2 L L')) :
    stabilizerProj L (weightedDigitPair D c β L L') = weightedDigitConeSum D n ((fun _ _ => c) ⊓ β) L := by
  rw [← weightedDigitVector_digits, ← stabilizerProj_weightedDigitVector_box D hβ (fun _ => isAdmissibleWeight.const c) h0 hGammaLe10 (nondegenerate_digit_family h)]
  exact stabilizer_proj_eq_of_mutual_dep (fun _ _ e => (digitsEquiv2 p n).injective e) (fun _ _ e => congrArg (digitsEquiv2 p n) e) _

theorem controlledApprox_shiftedPair (hp : 3 ≤ p) {x : LevelFunction W (n + 1)} (hx : Eqv x)
    (controlled_approx_of_same_point : ∀ L, Uniform2 L → ControlledApprox (prefixPartitionSum W (n + 1) L) (x L) (weightedDigitConeSum D (n + 1) β L)) {L L' : SampleDomain → ZMod (p ^ (n + 1))}
    (h : Uniform2 (pair2 L L')) : ControlledApprox (familyPrefixPartitionSum W (n + 1) ![L, L']) (shiftedPair c x L L') (weightedDigitPair D c β L L') := by
  have hE : Uniform2 fun ω α => ![L, L'] α ω := by
    convert nondegenerate_comp_equiv h (finTwoArrowEquiv _).symm using 1
    funext ω α
    fin_cases α <;> rfl
  have hS := nondegenerate_snd_of_pair (nondegenerate_pair_add_left h)
  have e₀ : ratio_scalar_descends (!![0, 1; 1, 1] 0) ![L, L'] = L' := by funext ω; simp [ratio_scalar_descends]
  have e₁ : ratio_scalar_descends (!![0, 1; 1, 1] 1) ![L, L'] = fun ω => L ω + L' ω := by funext ω; simp [ratio_scalar_descends]
  have := chart2 (D := D) hE !![0, 1; 1, 1] (by simp [Matrix.isUnit_iff_isUnit_det]) ![β, fun _ _ => c]
    (Fin.forall_fin_two.2 ⟨hβ, fun _ => isAdmissibleWeight.const c⟩) ![x L', c • partitionValue W fun ω => L ω + L' ω]
    (Fin.forall_fin_two.2 ⟨e₀.symm ▸ hx.perm_apply_eq_of_fixes_torsion (nondegenerate_snd_of_pair h), e₁.symm ▸ (stabilizer_fixed_closed_subcone _).1.smul c _ (partitionElement_fixedByStabilizer hS.1)⟩)
    (Fin.forall_fin_two.2 ⟨e₀.symm ▸ controlled_approx_of_same_point L' (nondegenerate_snd_of_pair h), e₁.symm ▸ controlled_approx_of_translate_eq (t := 0) ?_⟩) hp
  · rw [finsetBoxSum_split_pair, finsetBoxSum_split_pair] at this
    have d₀ : ∀ i, digitLinearCombination i (!![0, 1; 1, 1] 0) ![L, L'] = slotCompression p i ∘ L' := fun i => by
      funext ω
      simp [digitLinearCombination, ratio_scalar_descends, digit_zero_zero, digit_zero_one]
    have d₁ : ∀ i, digitLinearCombination i (!![0, 1; 1, 1] 1) ![L, L'] = fun ω => slotCompression p i (L ω) + slotCompression p i (L' ω) := fun i => by
      funext ω
      simp [digitLinearCombination, ratio_scalar_descends, digit_zero_one]
    simp only [d₀, d₁] at this
    rw [weightedDigitPair_eq_box_sums]
    exact this
  · have const : (fun _ _ => c : ℕ → ℝ → ℝ≥0) = c • fun _ => 1 := by
      funext i μ
      simp
    change (c • partitionValue W _) ⊞₂ _ = weightedDigitConeSum D _ (fun _ _ => c) _ ⊞₂ _
    rw [const, (weighted_digit_sum_linear_and_gram (γ := fun _ => 1) (fun _ => isAdmissibleWeight.const 1) hβ c hS).2.1, weighted_digit_sum_one hS]

omit [W.IsDense] in
theorem cancelsOnSteps_weightedDigitPair {Ξ targetFiltration : W.M.F} (of_equiv2 : Filtration2.IsOpposite Ξ targetFiltration) {L L' : SampleDomain → ZMod (p ^ n)} (h : Uniform2 (pair2 L L'))
    (eval_pairing_cancels : ∀ i < n, ∀ y, Invariant2 (pair2 (slotCompression p i ∘ L) (slotCompression p i ∘ L')) y → Filtration2.CancelsOnSteps Ξ targetFiltration y) :
    Filtration2.CancelsOnSteps Ξ targetFiltration (weightedDigitPair D c β L L') := by
  have cone := (isFibreClosedCone_cancels W.mass of_equiv2).cone
  have exists_uniform_multiplier_of_lifts : ∀ i < n, Uniform2 (pair2 (slotCompression p i ∘ L) (slotCompression p i ∘ L')) := fun i hi => nondegenerate_pair_iff.2
    ⟨(nondegenerate_fst_of_pair h).comp (balanced_digit hi), (nondegenerate_snd_of_pair h).comp (balanced_digit hi),
      (indep_of_nondegenerate_pair h).mono (fun _ _ e => congrArg (slotCompression p i) e) fun _ _ e => congrArg (slotCompression p i) e⟩
  rw [weightedDigitPair_eq_box_sums]
  refine cone.box _ (cone.coneSum fun i hi => ?_) _ (cone.coneSum fun i hi => ?_) <;> rw [Finset.mem_range] at hi
  · exact eval_pairing_cancels i hi _ (((D.eqv _ (hβ i)).perm_apply_eq_of_fixes_torsion (nondegenerate_snd_of_pair (exists_uniform_multiplier_of_lifts i hi))).mono fun _ _ e => congrArg Prod.snd e)
  · exact eval_pairing_cancels i hi _ (((D.eqv _ (isAdmissibleWeight.const c)).perm_apply_eq_of_fixes_torsion (nondegenerate_snd_of_pair (nondegenerate_pair_add_left (exists_uniform_multiplier_of_lifts i hi)))).mono
      fun _ _ e => congrArg (fun z : ZMod p × ZMod p => z.1 + z.2) e)

omit hβ in
include D in
theorem asymptoticDist_family_eq_component {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → SampleDomain → ZMod (p ^ n)} (hE : Uniform2 fun ω α => E α ω)
    (a : σ) {x y : W.M.F} (hx : Invariant2 (E a) x) (hy : Invariant2 (E a) y) :
    asymptoticDist (familyPrefixPartitionSum W n E) x y = asymptoticDist (prefixPartitionSum W n (E a)) x y := by
  obtain ⟨exists_uniform_multiplier_of_lifts, ind⟩ := nondegenerate_family_iff.1 hE
  have basic : ∀ α, InFixedPolar (prefixPartitionSum W n (E α)) ∧ Invariant2 (E α) (prefixPartitionSum W n (E α)) := fun α => by
    obtain ⟨Z, -, hDataZ⟩ := exists_nondegenerate_indep Unit (exists_uniform_multiplier_of_lifts α).1
    obtain ⟨B, hB, -⟩ := (exists_uniform_multiplier_of_lifts α).exists_representative_of_blocks hDataZ.symm
    exact (digit_sums_opposite_and_cancel (D := D) (exists_uniform_multiplier_of_lifts α) hB).2.1
  obtain ⟨𝒦, flat, mem, hKSpec⟩ := exists_flatSubcone_of_indep ind basic
  rw [familyPrefixPartitionSum, ← Finset.insert_erase (Finset.mem_univ a), finset_box_sum_insert_of_flat flat (Finset.notMem_erase a _) fun α _ => mem α]
  refine controlled_dist_add_independent (indep_pair_of_pair_indep hE a).symm (hKSpec _ ((subcone_of_flatSubcone flat).coneSum fun α _ => mem α))
    ((stabilizer_fixed_closed_subcone _).1.coneSum fun α hα => (basic α).2.mono fun _ _ e => ?_) (basic a).2 hx hy
  exact congrFun e ⟨α, (Finset.mem_erase.1 hα).1⟩

theorem model_integral_le_pow (hp : 3 ≤ p) {ϱ : ℝ≥0} (h0 : ϱ ≠ 0) (hGammaLe10 : ∀ i μ, β i μ ≤ ϱ) {x : LevelFunction W (n + 1)} (hx : Eqv x)
    (controlled_approx_of_same_point : ∀ L, Uniform2 L → ControlledApprox (prefixPartitionSum W (n + 1) L) (x L) (weightedDigitConeSum D (n + 1) β L))
    {E : ℕ → SampleDomain → ZMod (p ^ (n + 1))} (hE : NondegenerateSequence E) :
    norm2 (meet2 W c x (E 0)) ^ 2 +
      asymptoticDist (prefixPartitionSum W (n + 1) (E 0)) (meet2 W c x (E 0)) (weightedDigitConeSum D (n + 1) ((fun _ _ => c) ⊓ β) (E 0)) ^ 2 ≤
        norm2 (weightedDigitConeSum D (n + 1) ((fun _ _ => c) ⊓ β) (E 0)) ^ 2 := by
  have hPairZeroOne := hE.pair2 (a := 0) (b := 1) (by simp)
  have lim := hE.tendsto_barycenter_stabilizerProj (weightedDigitPair_equivariant D c hβ)
  rw [stabilizerProj_weightedDigitPair D c hβ h0 hGammaLe10 hPairZeroOne] at lim
  refine norm_sq_add_asymptoticDist_sq_le (hE.tendsto_barycenter_shiftedPair hx c) lim fun N => ?_
  have hN : Uniform2 fun ω (α : Fin (N + 2)) => E α ω := hE _ Fin.valEmbedding
  obtain ⟨Z, -, hDataZ⟩ := exists_nondegenerate_indep Unit hN.1
  obtain ⟨B, hB, -⟩ := hN.exists_representative_of_blocks hDataZ.symm
  obtain ⟨targetFiltration, of_equiv2, -, -, -, eval_pairing_cancels⟩ := exists_digitSum_opposite (W := W) (E := fun α : Fin (N + 2) => E α) hN hB
  refine ⟨_, targetFiltration, of_equiv2, fun i hi => ⟨?_, ?_⟩, (asymptoticDist_family_eq_component D hN 0 ((projected_shift_equivariant hx c).perm_apply_eq_of_fixes_torsion (nondegenerate_fst_of_pair hPairZeroOne))
    ((weighted_digit_sum_symmetric fun i => (isAdmissibleWeight.const c).min (hβ i).1).eqv.perm_apply_eq_of_fixes_torsion (nondegenerate_fst_of_pair hPairZeroOne))).ge⟩
  · exact cancelsOnSteps_weightedDigitPair D c hβ of_equiv2 (hE.pair2 (by simp)) fun m hm y hy => eval_pairing_cancels m hm y
      (hy.mono fun _ _ e => Prod.ext (congrFun e 0) (congrFun e ⟨i + 1, by omega⟩))
  · have h := hE.pair2 (a := 0) (b := i + 1) (by simp)
    let ι : Fin 2 ↪ Fin (N + 2) := ⟨![0, ⟨i + 1, by omega⟩], by
      intro a b
      fin_cases a <;> fin_cases b <;> simp [Fin.ext_iff]⟩
    have fix : ∀ z : (SampleDomain → ZMod (p ^ (n + 1))) → (SampleDomain → ZMod (p ^ (n + 1))) → W.M.F,
        (∀ (g : RenamingGroup) L L', Uniform2 (pair2 L L') → g • z L L' = z (rename2 g L) (rename2 g L')) →
        Invariant2 (fun ω b => E (ι b) ω) (z (E 0) (E (i + 1))) := fun z hz g e => by
      rw [hz g _ _ h, show rename2 g (E 0) = E 0 from congrArg (fun f ω => f ω 0) e,
        show rename2 g (E (i + 1)) = E (i + 1) from congrArg (fun f ω => f ω 1) e]
    refine (controlledApprox_subfamily_iff (E := fun α : Fin (N + 2) => E α) hN ι (fix _ (shiftedPair_equivariant hx c)) (fix _ (weightedDigitPair_equivariant D c hβ))).2 ?_
    convert controlledApprox_shiftedPair D c hβ hp hx controlled_approx_of_same_point h using 2
    funext b
    fin_cases b <;> rfl

end AuxiliaryTheory.PrimeCoordinates.WeightedDigitApproximation
