/- Reading edition
Studies nonnegative combinations of digit expansions of independent coordinates, proving a
common flat subcone, additivity, a Gram formula, invariance under elementary updates,
Pythagorean splitting and Gaussian moments.
-/

module

public import P.PrimeCoordinates.T.TailDominanceSlotOrder

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone

theorem exists_common_flat_subcone {K : Type} [Field K] {W : EquivariantModel K} [W.IsDense] {σ : Type} [Fintype σ] {Γ : σ → Type}
    {Z : ∀ α, SampleDomain → Γ α} (h : mutuallyIndep Z) {𝒦 : σ → Set W.M.F} (flat : ∀ α, FlatSubcone (𝒦 α))
    (hN : ∀ α, ∀ x ∈ 𝒦 α, InFixedPolar x ∧ Invariant2 (Z α) x) : ∃ ℒ : Set W.M.F, FlatSubcone ℒ ∧ (∀ α, 𝒦 α ⊆ ℒ) ∧
      (∀ x ∈ ℒ, InFixedPolar x ∧ Invariant2 (fun ω α => Z α ω) x) ∧ ∀ x x' : σ → W.M.F, (∀ α, x α ∈ 𝒦 α) → (∀ α, x' α ∈ 𝒦 α) →
        pairing2 (coneSum Finset.univ x) (coneSum Finset.univ x') = ∑ α, pairing2 (x α) (x' α) := by
  classical
  obtain ⟨Z', -, ind⟩ := exists_nondegenerate_indep Unit (Loc.stack h.1)
  have prod := fun {x x' : σ → W.M.F} (hx : ∀ α, x α ∈ 𝒦 α) (hx' : ∀ α, x' α ∈ 𝒦 α) =>
    indep_sum_with_extra_factor h ind.symm (fun α => (flat α).toClosedCone) hN hx hx' (stabilizer_fixed_closed_subcone Z').1.zero (stabilizer_fixed_closed_subcone Z').1.zero
  simp only [box_zero, inner_zero_left2, add_zero] at prod
  refine ⟨{y | ∃ x : σ → W.M.F, (∀ α, x α ∈ 𝒦 α) ∧ y = coneSum Finset.univ x}, ⟨?_, ?_, ?_, ?_⟩, fun α x hx => ?_, ?_,
    fun x x' hx hx' => (prod hx hx').2.2.1⟩
  · exact ⟨fun _ => 0, fun α => (flat α).zero, (finsetBoxSum_zero fun _ _ => rfl).symm⟩
  · rintro c _ ⟨x, hx, rfl⟩
    exact ⟨_, fun α => (flat α).smul c _ (hx α), smul_finset_box_sum2 c _ x⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
    exact ⟨_, fun α => (flat α).box _ (hx α) _ (hx' α), (prod hx hx').2.2.2⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ _ ⟨z, hz, rfl⟩
    rw [(prod hx hx').2.2.2, (prod hz fun α => (flat α).box _ (hx α) _ (hx' α)).2.2.1, (prod hz hx).2.2.1,
      (prod hz hx').2.2.1, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ => (flat α).add _ (hx α) _ (hx' α) _ (hz α)
  · refine ⟨fun β => if β = α then x else 0, fun β => ?_, ?_⟩
    · beta_reduce
      split_ifs with e
      exacts [e ▸ hx, (flat β).zero]
    · rw [(flat α).finsetBoxSum_eq_single (Finset.mem_univ α) (by simpa using hx) fun β _ e => ite_eq_right e, ite_eq_left rfl]
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨(prod hx hx).1, (stabilizer_fixed_closed_subcone _).1.coneSum fun α _ => (hN α _ (hx α)).2.mono fun _ _ e => congrFun e α⟩

namespace DigitCombination
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {D : WeightedSupportSystem W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}
  (T : ∀ l : Λ, IntervalDimensionModel D n η l) {σ : Type} [Fintype σ]

def trivial_of_quartic_vanish (E : σ → SampleDomain → ZMod (p ^ n)) (a : σ × Λ × Fin n → ℝ≥0) : W.M.F :=
  coneSum Finset.univ fun α => weightedGeneratorSum T (fun q => a (α, q)) (E α)

theorem combination_unit (E : SampleDomain → ZMod (p ^ n)) (a : Unit × Λ × Fin n → ℝ≥0) :
    trivial_of_quartic_vanish T (fun _ : Unit => E) a = weightedGeneratorSum T (fun q => a ((), q)) E := by
  rw [trivial_of_quartic_vanish, Finset.univ_unique, finsetBoxSum_singleton]

variable [DecidableEq σ] [W.IsDense] (h : SeparatedWindows p η Λ) {E : σ → SampleDomain → ZMod (p ^ n)} (hE : Uniform2 fun ω α => E α ω)
include h hE

theorem exists_flat_subcone_combination : ∃ ℒ : Set W.M.F, FlatSubcone ℒ ∧ (∀ α a, weightedGeneratorSum T a (E α) ∈ ℒ) ∧
    (∀ x ∈ ℒ, InFixedPolar x ∧ Invariant2 (fun ω α => E α ω) x) ∧
    ∀ a b, pairing2 (trivial_of_quartic_vanish T E a) (trivial_of_quartic_vanish T E b) = ∑ α, pairing2 (weightedGeneratorSum T (fun q => a (α, q)) (E α))
      (weightedGeneratorSum T (fun q => b (α, q)) (E α)) := by
  obtain ⟨exists_uniform_multiplier_of_lifts, ind⟩ := nondegenerate_family_iff.1 hE
  obtain ⟨ℒ, flat, sub, hN, prod⟩ :=
    exists_common_flat_subcone ind (fun α => cone_flat T (exists_uniform_multiplier_of_lifts α) h) fun α x hx => mem_cone_polar_and_fixed (exists_uniform_multiplier_of_lifts α) h hx
  exact ⟨ℒ, flat, fun α a => sub α (convex_combination_mem_Icc T _ a), hN, fun a b =>
    prod _ _ (fun α => convex_combination_mem_Icc T _ _) fun α => convex_combination_mem_Icc T _ _⟩

theorem combination_add2 (a b : σ × Λ × Fin n → ℝ≥0) : trivial_of_quartic_vanish T E (a + b) = trivial_of_quartic_vanish T E a ⊞₂ trivial_of_quartic_vanish T E b := by
  obtain ⟨ℒ, flat, mem, -⟩ := exists_flat_subcone_combination T h hE
  rw [trivial_of_quartic_vanish, trivial_of_quartic_vanish, trivial_of_quartic_vanish, ← flat.finsetBoxSum_box (fun α _ => mem α _) fun α _ => mem α _]
  exact finsetBoxSum_congr fun α _ => weightedGeneratorSum_add T ((nondegenerate_family_iff.1 hE).1 α) h _ _

theorem gram_combination (a b : σ × Λ × Fin n → ℝ≥0) : pairing2 (trivial_of_quartic_vanish T E a) (trivial_of_quartic_vanish T E b) =
    ∑ α, ∑ l, ∑ j, ∑ j', (a (α, l, j) * b (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * dyadicScale η := by
  obtain ⟨ℒ, -, -, -, prod⟩ := exists_flat_subcone_combination T h hE
  rw [prod]
  exact Finset.sum_congr rfl fun α _ => gram_weightedGeneratorSums T ((nondegenerate_family_iff.1 hE).1 α) h _ _

theorem combination_restrict {τ : Type} [Fintype τ] (i : τ ↪ σ) {a : σ × Λ × Fin n → ℝ≥0}
    (ha : ∀ q, q.1 ∉ Set.range i → a q = 0) : trivial_of_quartic_vanish T E a = trivial_of_quartic_vanish T (E ∘ i) fun q => a (i q.1, q.2) := by
  obtain ⟨ℒ, flat, mem, -⟩ := exists_flat_subcone_combination T h hE
  exact flat.finsetBoxSum_embedding i (fun α => mem α _) fun α hα => by
    rw [show (fun q => a (α, q)) = 0 from funext fun q => ha (α, q) hα, digit_combination_zero]

theorem combination_inFixedPolar_fixed (a : σ × Λ × Fin n → ℝ≥0) : InFixedPolar (trivial_of_quartic_vanish T E a) ∧ Invariant2 (fun ω α => E α ω) (trivial_of_quartic_vanish T E a) :=
  let ⟨_, flat, mem, hN, _⟩ := exists_flat_subcone_combination T h hE
  hN _ (flat.finsetBoxSum_mem fun α _ => mem α _)

theorem combination_split_pair {α γ : σ} (e : α ≠ γ) (a : σ × Λ × Fin n → ℝ≥0) : trivial_of_quartic_vanish T E a =
    (weightedGeneratorSum T (fun q => a (α, q)) (E α) ⊞₂ weightedGeneratorSum T (fun q => a (γ, q)) (E γ)) ⊞₂
      coneSum ((Finset.univ.erase α).erase γ) fun δ => weightedGeneratorSum T (fun q => a (δ, q)) (E δ) :=
  let ⟨_, flat, mem, _⟩ := exists_flat_subcone_combination T h hE
  flat.finsetBoxSum_split_pair e fun δ => mem δ _

omit h [W.IsDense] in
theorem nondegenerate_fin_two_iff_pair {α γ : σ} (e : α ≠ γ) : Uniform2 (pair2 (E α) (E γ)) :=
  hE.comp (uniform_fibers_surjective_add_hom ((Pi.evalAddMonoidHom (fun _ => ZMod (p ^ n)) α).prod (Pi.evalAddMonoidHom _ γ))
    fun y => ⟨Pi.single α y.1 + Pi.single γ y.2, by simp [e, e.symm]⟩)

omit h [W.IsDense] in
theorem nondegenerate_update_of_injective {α γ : σ} (e : α ≠ γ) (β : (ZMod (p ^ n))ˣ) (κ : ZMod (p ^ n)) :
    Uniform2 fun ω δ => Function.update E α (fun ω => β * E α ω + κ * E γ ω) δ ω := by
  let f : (σ → ZMod (p ^ n)) →+ σ → ZMod (p ^ n) :=
    { toFun := fun x => Function.update x α (β * x α + κ * x γ)
      map_zero' := by simp
      map_add' := fun x y => funext fun δ => by
        rcases eq_or_ne δ α with rfl | hδ
        · simp only [Function.update_self, Pi.add_apply]; ring
        · simp [hδ] }
  have surj : Function.Surjective f := fun y =>
    ⟨Function.update y α (β⁻¹ * (y α - κ * y γ)), by simp [f, e.symm]⟩
  convert hE.comp (uniform_fibers_surjective_add_hom f surj) using 3 with ω δ
  rcases eq_or_ne δ α with rfl | hδ
  · simp [f]
  · simp [f, hδ]

theorem combination_update_eq (a : σ × Λ × Fin n → ℝ≥0) {α γ : σ} (β : (ZMod (p ^ n))ˣ) (χ : ZMod (p ^ n)) (i : Fin 2)
    (e : α ≠ γ) (ha : ∀ l m, aggregate (fun q => a (α, q)) l (m + i) ≤ aggregate (fun q => a (γ, q)) l m) :
    trivial_of_quartic_vanish T (Function.update E α fun ω => β * E α ω + (p : ZMod (p ^ n)) ^ (i : ℕ) * χ * E γ ω) a = trivial_of_quartic_vanish T E a := by
  have two := nondegenerate_fin_two_iff_pair hE e
  rw [combination_split_pair T h (nondegenerate_update_of_injective hE e β _) e, combination_split_pair T h hE e, Function.update_self, Function.update_of_ne e.symm,
    weightedGeneratorSum_taggedSlot T h i χ ha _ _ (by simpa using nondegenerate_update_unimodular two β 0), weightedGeneratorSum_unit_mul T _ β (nondegenerate_pair_iff.1 two).1]
  refine congrArg _ (finsetBoxSum_congr fun δ hδ => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hδ))]

theorem dist_sq_box_of_indep {Δ : Type} {Z : SampleDomain → Δ} (ind : Indep (fun ω α => E α ω) Z) (a b : σ × Λ × Fin n → ℝ≥0)
    {y y' : W.M.F} (hy : Invariant2 Z y) (hy' : Invariant2 Z y') :
    dist (trivial_of_quartic_vanish T E a ⊞₂ y) (trivial_of_quartic_vanish T E b ⊞₂ y') ^ 2 = dist (trivial_of_quartic_vanish T E a) (trivial_of_quartic_vanish T E b) ^ 2 + dist y y' ^ 2 :=
  (indep_product_formulas ind (combination_inFixedPolar_fixed T h hE a).1 (combination_inFixedPolar_fixed T h hE b).1 (combination_add2 T h hE a b ▸ (combination_inFixedPolar_fixed T h hE _).1)
    (combination_inFixedPolar_fixed T h hE a).2 (combination_inFixedPolar_fixed T h hE b).2 hy hy').1

private theorem exists_controlledApprox_digitSum (hp : 3 ≤ p) (a : σ × Λ × Fin n → ℝ≥0) : ∃ (Ξ : W.M.F) (γ : σ → ℕ → ℝ → ℝ≥0),
    (∀ α i, isAdmissibleWeight p (γ α i)) ∧ ControlledApprox Ξ (trivial_of_quartic_vanish T E a) (coneSum Finset.univ fun α => weightedDigitConeSum D n (γ α) (E α)) := by
  have exists_uniform_multiplier_of_lifts := (nondegenerate_family_iff.1 hE).1
  cases n with
  | zero =>
    refine ⟨0, 0, fun _ _ => zero_weight_admissible, controlled_approx_zero_iff.2 (finsetBoxSum_congr fun α _ => ?_)⟩
    rw [weightedGeneratorSum, weightedDigitConeSum, Finset.univ_eq_empty, finsetBoxSum_empty, Finset.range_zero, finsetBoxSum_empty]
  | succ m =>
    have one : ∀ α, ratio_scalar_descends ((1 : Matrix σ σ (ZMod (p ^ (m + 1)))) α) E = E α := fun α => funext fun ω => by
      simp [ratio_scalar_descends, Matrix.one_apply]
    have hSlotComp : ∀ α i, digitLinearCombination i ((1 : Matrix σ σ (ZMod (p ^ (m + 1)))) α) E = slotCompression p i ∘ E α := fun α i => by
      have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow m.succ_ne_zero (by omega)⟩
      have d₀ : slotCompression p 0 (0 : ZMod (p ^ (m + 1))) = 0 := by simp [slotCompression]
      have d₁ : slotCompression p 0 (1 : ZMod (p ^ (m + 1))) = 1 := by simp [slotCompression, ZMod.val_one]
      funext ω
      simp [digitLinearCombination, ratio_scalar_descends, Matrix.one_apply, apply_ite (slotCompression p 0), d₀, d₁]
    have hTailSum : ∀ α i, isAdmissibleWeight p (∑ q : Λ × Fin (m + 1), if i ≤ (q.2 : ℕ) then a (α, q) • windowIndicator η q.1 else 0) :=
      fun α i => admissible_sum fun q _ => by
        split_ifs
        exacts [(window_indicator_admissible _ _).smul _, zero_weight_admissible]
    have := chart2 hE 1 isUnit_one _ hTailSum (fun α => weightedGeneratorSum T (fun q => a (α, q)) (E α))
      (fun α => by rw [one]; exact (weightedGeneratorSum_symmetric T h _).eqv.perm_apply_eq_of_fixes_torsion (exists_uniform_multiplier_of_lifts α))
      (fun α => by rw [one]; exact weightedGeneratorSum_controlled T (exists_uniform_multiplier_of_lifts α) h _) hp
    simp only [hSlotComp] at this
    exact ⟨_, _, hTailSum, this⟩

theorem combination_hasGaussianMoments (hp : 3 ≤ p) (a : σ × Λ × Fin n → ℝ≥0) : HasGaussianMoments (trivial_of_quartic_vanish T E a) := by
  obtain ⟨Ξ, γ, hγ, hXiSpec⟩ := exists_controlledApprox_digitSum T h hE hp a
  have digits := nondegenerate_digit_family hE
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (E := fun q : σ × Fin n => slotCompression p q.2 ∘ E q.1) digits
  have sub := D.gaussian_moments_and_box hp (E := fun q : σ × Fin n => slotCompression p q.2 ∘ E q.1) digits (fun q => γ q.1 q.2) fun q => hγ _ _
  rw [flat.finsetBoxSum_prod fun q => mem _ q (hγ _ _)] at sub
  rw [finsetBoxSum_congr (u := fun α => weightedDigitConeSum D n (γ α) (E α)) fun α _ =>
    flat.finsetBoxSum_range fun i hi => mem _ (α, ⟨i, hi⟩) (hγ α i)] at hXiSpec
  rwa [HasGaussianMoments, hXiSpec.extendedGroupLaw.1, hXiSpec.extendedGroupLaw.2.1]

end DigitCombination
end AuxiliaryTheory.PrimeCoordinates
