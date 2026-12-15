/- Reading edition
Bounds sums of 6℘² − g2/2 at nonzero p-torsion points by 180p⁴/‖ω1‖⁴, via lattice series
with fourth power weights and injectivity of torsion numerators.
-/

module
public import P.Consequences.I.IndependentSumStepStatements

@[expose] public section

namespace ArithmeticResults.EllipticTorsionTheory.SecondDerivSumIndependence

open StatementData Real Module Matrix Complex
open scoped Classical

namespace SecondDerivSumUpperBound

noncomputable def latticeVector2 (Λ : PeriodPair) (v : Fin 2 → ℤ) : ℂ := v 0 * Λ.ω₁ + v 1 * Λ.ω₂

theorem latticePoint_ne_zero (Λ : PeriodPair) {v : Fin 2 → ℤ} (hWitness : v ≠ 0) : latticeVector2 Λ v ≠ 0 := by
  intro h
  have h2 := (LinearIndependent.pair_iff.mp Λ.indep) (v 0 : ℝ) (v 1 : ℝ)
    (by simpa [Complex.real_smul, latticeVector2] using h)
  apply hWitness
  funext i
  fin_cases i
  · exact_mod_cast h2.1
  · exact_mod_cast h2.2

noncomputable def intPairEquivLattice (Λ : PeriodPair) : (Fin 2 → ℤ) ≃ Λ.lattice :=
  Λ.latticeBasis.equivFun.symm.toEquiv

theorem scaledLatticeEquiv_coe (Λ : PeriodPair) (v : Fin 2 → ℤ) :
    ((intPairEquivLattice Λ v : Λ.lattice) : ℂ) = latticeVector2 Λ v := by
  simp [intPairEquivLattice, latticeVector2, Basis.equivFun_symm_apply, Fin.sum_univ_two, zsmul_eq_mul]

def torsionNumerator2 (p : ℕ) (a : Fin 2 → ZMod p) (m : Fin 2 → ℤ) : Fin 2 → ℤ :=
  fun i => ((a i).val : ℤ) - p * m i

theorem torsionPoint_sub_latticePoint (p : ℕ) [NeZero p] (Λ : PeriodPair) (a : Fin 2 → ZMod p) (m : Fin 2 → ℤ) :
    torsionLift Λ a - latticeVector2 Λ m = latticeVector2 Λ (torsionNumerator2 p a m) / p := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  simp only [torsionLift, latticeVector2, torsionNumerator2]
  field_simp
  push_cast
  ring

theorem val_sub_mul_inj {p : ℕ} [NeZero p] {x y : ZMod p} {m n : ℤ}
    (h : (x.val : ℤ) - p * m = y.val - p * n) : x = y ∧ m = n := by
  have hx : (x.val : ℤ) < p := by exact_mod_cast ZMod.val_lt x
  have hy : (y.val : ℤ) < p := by exact_mod_cast ZMod.val_lt y
  have hp : (0 : ℤ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hmn : m = n := by
    rcases lt_trichotomy m n with h1 | h1 | h1
    · have : m + 1 ≤ n := h1
      nlinarith
    · exact h1
    · have : n + 1 ≤ m := h1
      nlinarith
  subst hmn
  refine ⟨ZMod.val_injective p ?_, rfl⟩
  have : (x.val : ℤ) = y.val := by linarith
  exact_mod_cast this

theorem torsionNumerator_ne_zero {p : ℕ} [NeZero p] {a : Fin 2 → ZMod p} (ha : a ≠ 0) (m : Fin 2 → ℤ) :
    torsionNumerator2 p a m ≠ 0 := by
  intro h
  apply ha
  funext i
  have hi := congrFun h i
  simp only [torsionNumerator2, Pi.zero_apply] at hi
  exact (val_sub_mul_inj (p := p) (x := a i) (y := 0) (m := m i) (n := 0) (by
    rw [ZMod.val_zero]; push_cast; linarith)).1

theorem torsionNumerator_injective_pair (p : ℕ) [NeZero p] :
    Function.Injective fun x : (Fin 2 → ZMod p) × (Fin 2 → ℤ) => torsionNumerator2 p x.1 x.2 := by
  rintro ⟨a, m⟩ ⟨b, n⟩ h
  have hi : ∀ i, a i = b i ∧ m i = n i := fun i => val_sub_mul_inj (congrFun h i)
  simp only [Prod.mk.injEq]
  exact ⟨funext fun i => (hi i).1, funext fun i => (hi i).2⟩

noncomputable def latticeInvNormFourth (Λ : PeriodPair) (v : Fin 2 → ℤ) : ℝ :=
  if (1 : ℝ) ≤ ‖v‖ then ‖v 0 * Λ.ω₁ + v 1 * Λ.ω₂‖⁻¹ ^ 4 else 0

theorem lattice_inv_norm_fourth_nonneg (Λ : PeriodPair) (v : Fin 2 → ℤ) : 0 ≤ latticeInvNormFourth Λ v := by
  unfold latticeInvNormFourth; split_ifs <;> positivity

theorem lossWeight_of_ne_zero (Λ : PeriodPair) {v : Fin 2 → ℤ} (hWitness : v ≠ 0) :
    latticeInvNormFourth Λ v = ‖latticeVector2 Λ v‖⁻¹ ^ 4 := by
  have h1 : (1 : ℝ) ≤ ‖v‖ := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hWitness
    have hi' : (1 : ℝ) ≤ |(v i : ℝ)| := by
      have : 1 ≤ |v i| := Int.one_le_abs hi
      exact_mod_cast this
    calc (1 : ℝ) ≤ |(v i : ℝ)| := hi'
      _ = ‖v i‖ := (Int.norm_eq_abs _).symm
      _ ≤ ‖v‖ := norm_le_pi_norm v i
  simp [latticeInvNormFourth, h1, latticeVector2]

theorem lossWeight_summable (Λ : PeriodPair) : Summable (latticeInvNormFourth Λ) := by
  have hL : Summable fun z : Λ.lattice => ‖z‖ ^ (-4 : ℤ) :=
    ZLattice.summable_norm_zpow Λ.lattice (-4) (by simp)
  have hc : Summable fun v : Fin 2 → ℤ => ‖latticeVector2 Λ v‖ ^ (-4 : ℤ) := by
    have := (intPairEquivLattice Λ).summable_iff.mpr hL
    refine this.congr fun v => ?_
    simp [Function.comp, scaledLatticeEquiv_coe]
  refine Summable.of_nonneg_of_le (lattice_inv_norm_fourth_nonneg Λ) (fun v => ?_) hc
  unfold latticeInvNormFourth
  split_ifs
  · simp [latticeVector2, _root_.zpow_neg, inv_pow]
  · positivity

theorem torsionNumerator_injective2 (p : ℕ) [NeZero p] (a : Fin 2 → ZMod p) :
    Function.Injective (torsionNumerator2 p a) := fun m n h =>
  congrArg Prod.snd (torsionNumerator_injective_pair p (a₁ := (a, m)) (a₂ := (a, n)) h)

theorem norm_weierstrass_p_second_deriv_torsion_le (hS : WeierstrassPFourthPowerSum) (p : ℕ) [NeZero p] (Λ :
    PeriodPair) {a : Fin 2 → ZMod p}
    (ha : a ≠ 0) : ‖6 * Λ.weierstrassP (torsionLift Λ a) ^ 2 - Λ.g₂ / 2‖ ≤
      6 * p ^ 4 * ∑' m, latticeInvNormFourth Λ (torsionNumerator2 p a m) := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hz : torsionLift Λ a ∉ Λ.lattice := by
    intro hz
    obtain ⟨m, hm⟩ := (intPairEquivLattice Λ).surjective ⟨_, hz⟩
    have h1 : torsionLift Λ a - latticeVector2 Λ m = 0 := by
      rw [← scaledLatticeEquiv_coe, hm, sub_self]
    rw [torsionPoint_sub_latticePoint] at h1
    exact div_ne_zero (latticePoint_ne_zero Λ (torsionNumerator_ne_zero ha m)) hp h1
  have hsum := (intPairEquivLattice Λ).hasSum_iff.mpr (hS Λ _ hz)
  have hPointwise : ∀ m, ‖((fun ω : Λ.lattice => 6 / (torsionLift Λ a - ω) ^ 4) ∘ intPairEquivLattice Λ) m‖ =
      6 * p ^ 4 * latticeInvNormFourth Λ (torsionNumerator2 p a m) := by
    intro m
    have hL := latticePoint_ne_zero Λ (torsionNumerator_ne_zero ha m)
    simp only [Function.comp, scaledLatticeEquiv_coe]
    rw [torsionPoint_sub_latticePoint, lossWeight_of_ne_zero Λ (torsionNumerator_ne_zero ha m)]
    have hn : ‖latticeVector2 Λ (torsionNumerator2 p a m)‖ ≠ 0 := norm_ne_zero_iff.mpr hL
    simp only [div_pow, norm_div, norm_pow, Complex.norm_natCast, inv_pow]
    norm_num
    field_simp
  have hSummable12 : Summable fun m => 6 * (p : ℝ) ^ 4 * latticeInvNormFourth Λ (torsionNumerator2 p a m) :=
    ((lossWeight_summable Λ).comp_injective (torsionNumerator_injective2 p a)).mul_left _
  rw [← hsum.tsum_eq, ← tsum_mul_left]
  calc _ ≤ ∑' m, ‖((fun ω : Λ.lattice => 6 / (torsionLift Λ a - ω) ^ 4) ∘ intPairEquivLattice Λ) m‖ :=
        norm_tsum_le_tsum_norm (hSummable12.congr fun m => (hPointwise m).symm)
    _ = _ := tsum_congr hPointwise

theorem sum_tsum_residue_classes_le_tsum (p : ℕ) [NeZero p] (Λ : PeriodPair) (s : Finset (Fin 2 → ZMod p)) :
    ∑ a ∈ s, ∑' m, latticeInvNormFourth Λ (torsionNumerator2 p a m) ≤ ∑' v, latticeInvNormFourth Λ v := by
  have hinj : Function.Injective fun x : s × (Fin 2 → ℤ) => torsionNumerator2 p x.1.1 x.2 := by
    intro x y h
    have := torsionNumerator_injective_pair p (a₁ := (x.1.1, x.2)) (a₂ := (y.1.1, y.2)) h
    simp only [Prod.mk.injEq] at this
    exact Prod.ext (Subtype.ext this.1) this.2
  have hG : Summable fun x : s × (Fin 2 → ℤ) => latticeInvNormFourth Λ (torsionNumerator2 p x.1.1 x.2) :=
    (lossWeight_summable Λ).comp_injective hinj
  calc ∑ a ∈ s, ∑' m, latticeInvNormFourth Λ (torsionNumerator2 p a m)
      = ∑' x : s × (Fin 2 → ℤ), latticeInvNormFourth Λ (torsionNumerator2 p x.1.1 x.2) := by
        rw [hG.tsum_prod' (fun b => hG.prod_factor b), tsum_fintype]
        exact (Finset.sum_coe_sort s fun a => ∑' m, latticeInvNormFourth Λ (torsionNumerator2 p a m)).symm
    _ ≤ _ := tsum_comp_le_tsum_of_inj (lossWeight_summable Λ) (lattice_inv_norm_fourth_nonneg Λ) hinj

end SecondDerivSumUpperBound

open SecondDerivSumUpperBound in
theorem second_deriv_sum_upper_bound_holds : SecondDerivSumUpperBoundStep := by
  intro hSumSpec3 hPeriod5 p _ Λ s hΛ hs
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hw : ∑' v, latticeInvNormFourth Λ v ≤ 30 / ‖Λ.ω₁‖ ^ 4 :=
    le_of_le_of_eq ((hSumSpec3 Λ hΛ).2 1 le_rfl) (by ring)
  calc ∑ a ∈ s, ‖6 * Λ.weierstrassP (torsionLift Λ a) ^ 2 - Λ.g₂ / 2‖
      ≤ ∑ a ∈ s, 6 * (p : ℝ) ^ 4 * ∑' m, latticeInvNormFourth Λ (torsionNumerator2 p a m) :=
        Finset.sum_le_sum fun a ha => norm_weierstrass_p_second_deriv_torsion_le hPeriod5 p Λ fun h => hs (h ▸ ha)
    _ = 6 * (p : ℝ) ^ 4 * ∑ a ∈ s, ∑' m, latticeInvNormFourth Λ (torsionNumerator2 p a m) := (Finset.mul_sum _ _ _).symm
    _ ≤ 6 * (p : ℝ) ^ 4 * (30 / ‖Λ.ω₁‖ ^ 4) := by
        gcongr
        exact (sum_tsum_residue_classes_le_tsum p Λ s).trans hw
    _ = 180 * p ^ 4 / ‖Λ.ω₁‖ ^ 4 := by ring

end ArithmeticResults.EllipticTorsionTheory.SecondDerivSumIndependence
