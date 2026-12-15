/- Reading edition
Combines rational absolute value estimates, eventual evaluation identities and logarithmic
Jacobian bounds to compare local volumes with explicit corrections at exceptional places.
-/

module
public import P.Vojta.F.FirstIntegralVolumeExcessAssembly

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AbcCriteria.FirstIntegralHeightBound
open NumberField Filter TensorValuationExtension Assumptions2

namespace Local2

def placeAbsoluteValue (w : Option Nat.Primes) : AbsoluteValue ℚ ℝ where
  toFun := placeNorm w
  map_mul' x y := by
    cases w with
    | none => simp [placeNorm, abs_mul]
    | some q =>
      have := Fact.mk q.2
      simp [placeNorm, padicNorm.mul]
  nonneg' x := by
    cases w with
    | none => exact abs_nonneg _
    | some q =>
      have := Fact.mk q.2
      exact Rat.cast_nonneg.2 (padicNorm.nonneg x)
  eq_zero' x := by
    cases w with
    | none => simp [placeNorm]
    | some q =>
      have := Fact.mk q.2
      constructor
      · intro h
        have h' : ((padicNorm q x : ℚ) : ℝ) = 0 := h
        exact padicNorm.zero_of_padicNorm_eq_zero (p := q) (by exact_mod_cast h')
      · rintro rfl
        simp [placeNorm]
  add_le' x y := by
    cases w with
    | none => simpa [placeNorm] using abs_add_le (x : ℝ) y
    | some q =>
      have := Fact.mk q.2
      show ((padicNorm q (x + y) : ℚ) : ℝ) ≤ ((padicNorm q x : ℚ) : ℝ) + ((padicNorm q y : ℚ) : ℝ)
      exact_mod_cast padicNorm.triangle_ineq x y

@[simp] theorem place_absolute_value_apply (w : Option Nat.Primes) (x : ℚ) : placeAbsoluteValue w x = placeNorm w x := rfl

theorem place_norm_nonneg (w : Option Nat.Primes) (x : ℚ) : 0 ≤ placeNorm w x := (placeAbsoluteValue w).nonneg x

theorem place_abs_add_le_mul_max (w : Option Nat.Primes) (μ : ℝ) (hμ : 1 ≤ μ) (h2 : w = none → 2 ≤ μ) (a b : ℚ) :
    placeAbsoluteValue w (a + b) ≤ μ * max (placeAbsoluteValue w a) (placeAbsoluteValue w b) := by
  have hm : 0 ≤ max (placeAbsoluteValue w a) (placeAbsoluteValue w b) := le_trans ((placeAbsoluteValue w).nonneg a) (le_max_left _ _)
  cases w with
  | none =>
    have h := (placeAbsoluteValue none).add_le a b
    have ha := le_max_left (placeAbsoluteValue none a) (placeAbsoluteValue none b)
    have hb := le_max_right (placeAbsoluteValue none a) (placeAbsoluteValue none b)
    have hMuUpper := h2 rfl
    nlinarith
  | some q =>
    have := Fact.mk q.2
    have h : placeAbsoluteValue (some q) (a + b) ≤ max (placeAbsoluteValue (some q) a) (placeAbsoluteValue (some q) b) := by
      show ((padicNorm q (a + b) : ℚ) : ℝ) ≤ max ((padicNorm q a : ℚ) : ℝ) ((padicNorm q b : ℚ) : ℝ)
      exact_mod_cast padicNorm.nonarchimedean
    nlinarith

theorem place_norm_le_one_of_not_dvd_den {q : Nat.Primes} {x : ℚ} (h : ¬ (q : ℕ) ∣ x.den) : placeNorm (some q) x ≤ 1 := by
  have := Fact.mk q.2
  have h1 : padicNorm q x ≤ 1 := by
    rw [← Rat.num_div_den x, padicNorm.div, (padicNorm.nat_eq_one_iff _).2 h, div_one]
    exact padicNorm.of_int _
  show ((padicNorm q x : ℚ) : ℝ) ≤ 1
  exact_mod_cast h1

theorem prime_le_place_norm_of_one_lt {q : Nat.Primes} {x : ℚ} (h : 1 < placeNorm (some q) x) :
    ((q : ℕ) : ℝ) ≤ placeNorm (some q) x := by
  have := Fact.mk q.2
  have h' : (1 : ℚ) < padicNorm q x := by
    have : (1 : ℝ) < ((padicNorm q x : ℚ) : ℝ) := h
    exact_mod_cast this
  have hx : x ≠ 0 := by
    rintro rfl
    norm_num at h'
  have hq : (1 : ℚ) < (q : ℕ) := by exact_mod_cast q.2.one_lt
  rw [padicNorm.eq_zpow_of_nonzero hx] at h'
  have hWitness : 0 < -padicValRat q x := (one_lt_zpow_iff_right₀ hq).1 h'
  have h2 := zpow_le_zpow_right₀ hq.le (show (1 : ℤ) ≤ -padicValRat q x by omega)
  rw [zpow_one, ← padicNorm.eq_zpow_of_nonzero hx] at h2
  show ((q : ℕ) : ℝ) ≤ ((padicNorm q x : ℚ) : ℝ)
  exact_mod_cast h2

theorem val_zero7 {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) : z.val 0 = 0 := by
  unfold RationalPoint2.val
  rw [dif_pos z.A.zero_mem]
  exact z.φ.map_zero

theorem eventually_val_mul_sq {U : Ultrafilter ℕ} {J : ℕ → ℝ} {F : ℕ → Type} [∀ i, Field (F i)]
    [∀ i, NumberField (F i)] (𝔸 : BoundedUltraproduct U J F) (x y : 𝔸.L) :
    ∀ᶠ i in U, 𝔸.val i ((x * y) ^ 2) = (𝔸.val i x * 𝔸.val i y) ^ 2 := by
  filter_upwards [𝔸.val_mul (x * y) (x * y), 𝔸.val_mul x y] with i h1 h2
  rw [sq, h1, h2, sq]

theorem eventually_val_triple_mul_sq {U : Ultrafilter ℕ} {J : ℕ → ℝ} {F : ℕ → Type} [∀ i, Field (F i)]
    [∀ i, NumberField (F i)] (𝔸 : BoundedUltraproduct U J F) (x y u : 𝔸.L) :
    ∀ᶠ i in U, 𝔸.val i ((x * y * u) ^ 2) = (𝔸.val i x * 𝔸.val i y * 𝔸.val i u) ^ 2 := by
  filter_upwards [𝔸.val_mul (x * y * u) (x * y * u), 𝔸.val_mul (x * y) u, 𝔸.val_mul x y] with i h1 h2 h3
  rw [sq, h1, h2, h3, sq]

theorem independent_vertical_derivations_basis2 {𝒮 : ProductCompatibility} (X : ScaledEmbedding 𝒮) : X.IndependentVerticalDerivations X.D := by
  refine ⟨X.vertical, ?_⟩
  rw [linearIndependent_iff']
  intro s g hg j hj
  have key : ∀ u : Finset (Fin X.s), (∑ i ∈ u, g i • X.D i) (X.T j) = ∑ i ∈ u, g i * X.D i (X.T j) := by
    intro u
    refine Finset.induction_on u (by simp) ?_
    intro a u ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih, Derivation.smul_apply, smul_eq_mul]
  have h := key s
  rw [hg, Finset.sum_eq_single j] at h
  · simpa [X.dual] using h.symm
  · intro i _ hij
    rw [X.dual, if_neg hij, mul_zero]
  · intro hjs
    exact absurd hj hjs

theorem log_comparison_of_product_eq {coef2 slack5 δ d c a e scaledDerivative consistentBlockSum VertexInputIndex : ℝ} (hd : coef2 = d) (hδ : 0 < δ) (hdPos : 0 < d)
    (hc : 0 < c) (ha : 0 ≤ a) (he : 0 ≤ e) (hR : a * e = δ * d * c) (hle : e ≤ slack5)
    (hloc : -Real.log c + scaledDerivative ≤ consistentBlockSum + VertexInputIndex) :
    Real.log coef2 + Real.log δ ≤ Real.log slack5 + (Real.log a - scaledDerivative) + consistentBlockSum + VertexInputIndex := by
  subst hd
  have hpos : 0 < a * e := by rw [hR]; positivity
  have ha' : 0 < a := lt_of_le_of_ne ha fun h => by rw [← h, zero_mul] at hpos; exact lt_irrefl 0 hpos
  have heBound2 : 0 < e := lt_of_le_of_ne he fun h => by rw [← h, mul_zero] at hpos; exact lt_irrefl 0 hpos
  have h1 := congrArg Real.log hR
  rw [Real.log_mul ha'.ne' heBound2.ne', Real.log_mul (by positivity) hc.ne', Real.log_mul hδ.ne' hdPos.ne'] at h1
  have h2 := Real.log_le_log heBound2 hle
  linarith

theorem local_log_correction_bound {w : Option Nat.Primes} {P : Finset (Option Nat.Primes)} {D_one_pos n N : ℕ} {M μ c scaledDerivative consistentBlockSum VertexInputIndex : ℝ}
    (hD0 : 0 < D_one_pos) (hM : 2 ≤ M) (hn : n ≤ N) (hnone : none ∈ P)
    (hP : ∀ q : Nat.Primes, some q ∈ P → (q : ℕ) ∣ D_one_pos) (hc : 0 < c)
    (hZetaAux5 : w ∈ P → μ = M) (hμ1 : w ∉ P → μ = 1) (hc1 : 1 ≤ μ ^ n * c)
    (hInP : w ∈ P → VertexInputIndex = N * Real.log M + Real.log D_one_pos) (hNotInP : w ∉ P → VertexInputIndex = 0)
    (hI0 : w = none → scaledDerivative = 0) (hIq : ∀ q : Nat.Primes, w = some q → scaledDerivative ≤ Real.log (q : ℕ)) (hENonneg : 0 ≤ consistentBlockSum)
    (hExpandEq : ∀ q : Nat.Primes, w = some q → w ∉ P → consistentBlockSum = Real.log (q : ℕ) ∨ ((q : ℕ) : ℝ) ≤ c ∨ scaledDerivative = 0) :
    -Real.log c + scaledDerivative ≤ consistentBlockSum + VertexInputIndex := by
  have hMBound : 0 < M := by linarith
  have hLogMNonneg : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
  have hLogNonneg41 : 0 ≤ Real.log (D_one_pos : ℝ) := Real.log_nonneg (by exact_mod_cast hD0)
  by_cases hw : w ∈ P
  · rw [hInP hw]
    rw [hZetaAux5 hw] at hc1
    have h := Real.log_le_log one_pos hc1
    rw [Real.log_one, Real.log_mul (pow_pos hMBound _).ne' hc.ne', Real.log_pow] at h
    have hnN : (n : ℝ) * Real.log M ≤ N * Real.log M :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hLogMNonneg
    have hI : scaledDerivative ≤ Real.log D_one_pos := by
      rcases w with _ | q
      · rw [hI0 rfl]
        exact hLogNonneg41
      · refine (hIq q rfl).trans (Real.log_le_log (by exact_mod_cast q.2.pos) ?_)
        exact_mod_cast Nat.le_of_dvd hD0 (hP q hw)
    linarith
  · rw [hNotInP hw]
    rw [hμ1 hw, one_pow, one_mul] at hc1
    have hlc : 0 ≤ Real.log c := Real.log_nonneg hc1
    rcases w with _ | q
    · exact absurd hnone hw
    · have hDimLe10 := hIq q rfl
      rcases hExpandEq q rfl hw with h | h | h
      · linarith
      · have := Real.log_le_log (by exact_mod_cast q.2.pos) h
        linarith
      · linarith

end Local2

open Local2

theorem combine_lifted_derivation_conditions : LocalVolumeComparisonStep := by
  classical
  intro values points volume hDualDerivations split exists_relation_nonzero_residue 𝒮 X Φ b r t D v hΦ hSumBound ht hD hWitness hvt
  obtain ⟨Δ, hΔ, hsplit⟩ := split 𝒮 X b r t D v hSumBound hD hWitness hvt
  have hData4 : ∀ compositeMap : Fin X.s → Φ, ∃ (E : Fin X.s → Derivation ℚ X.K X.K) (𝒯 : Finset (Fin b → X.K))
      (S G : Finset X.K) (n : ℕ), (∀ τ ∈ 𝒯, ∀ a, τ a ∈ adjoinParameters X.κ t) ∧
      (logJacobianDet X.D (fun k => (compositeMap k : X.K)) ≠ 0 → relativeDerivationSpace X.κ E (fun k => (compositeMap k : X.K)) ∧
        (∀ c ∈ S, c ∈ (⊥ : IntermediateField ℚ X.K)) ∧ ∀ σ : ScaledPoint X.K, σ.AdmissibleScale G S → ∃ τ ∈ 𝒯,
          ∃ B : Fin b → Fin X.s, 1 ≤ σ.μ ^ n * σ.size (logJacobianDet (E ∘ B) τ) ∧
            (σ.μ = 1 → (∀ j, σ.size (compositeMap j : X.K) = 1) →
              1 < σ.size (logJacobianDet (E ∘ B) τ) ∨ ∀ a, σ.size (τ a) = 1)) := by
    intro compositeMap
    by_cases h : logJacobianDet X.D (fun k => (compositeMap k : X.K)) ≠ 0
    · obtain ⟨hbasis, E, hE⟩ := (hDualDerivations 𝒮 X).1 _ h
      obtain ⟨𝒯, S, G, n, hTSpec11, hS, hσ⟩ := exists_relation_nonzero_residue X.K X.κ X.s b _ E t hbasis hE ht
      exact ⟨E, 𝒯, S, G, n, hTSpec11, fun _ => ⟨hE, hS, hσ⟩⟩
    · exact ⟨X.D, ∅, ∅, ∅, 0, by simp, fun h' => absurd h' h⟩
  choose E 𝒯 S G n hTSpec11 hCurveData using hData4
  have hwAux7 : ∀ c : X.K, ∃ q : ℚ, c ∈ (⊥ : IntermediateField ℚ X.K) → algebraMap ℚ X.K q = c := by
    intro c
    by_cases hc : c ∈ (⊥ : IntermediateField ℚ X.K)
    · obtain ⟨q, hq⟩ := IntermediateField.mem_bot.1 hc
      exact ⟨q, fun _ => hq⟩
    · exact ⟨0, fun h => absurd h hc⟩
  choose ρ hρ using hwAux7
  obtain ⟨hasBoundedSpanningSet, hSumAux4⟩ : ∃ hasBoundedSpanningSet : Finset X.K, ∀ compositeMap, ∀ c ∈ S compositeMap, c ∈ hasBoundedSpanningSet :=
    ⟨Finset.univ.biUnion S, fun compositeMap c hc => Finset.mem_biUnion.2 ⟨compositeMap, Finset.mem_univ _, hc⟩⟩
  obtain ⟨D_one_pos, hD0, hDenDvd5⟩ : ∃ D_one_pos : ℕ, 0 < D_one_pos ∧ ∀ c ∈ hasBoundedSpanningSet, (ρ c).den ∣ D_one_pos :=
    ⟨∏ c ∈ hasBoundedSpanningSet, (ρ c).den, Finset.prod_pos fun c _ => (ρ c).den_pos, fun c hc => Finset.dvd_prod_of_mem _ hc⟩
  obtain ⟨P, hNoneMem, hP1, hP2⟩ : ∃ P : Finset (Option Nat.Primes), none ∈ P ∧
      (∀ q : Nat.Primes, some q ∈ P → (q : ℕ) ∣ D_one_pos) ∧ ∀ q : Nat.Primes, (q : ℕ) ∣ D_one_pos → some q ∈ P := by
    refine ⟨insert none (D_one_pos.primeFactors.attach.image fun p => some ⟨p.1, Nat.prime_of_mem_primeFactors p.2⟩),
      Finset.mem_insert_self _ _, ?_, ?_⟩
    · intro q hq
      rcases Finset.mem_insert.1 hq with h | h
      · exact absurd h (Option.some_ne_none q)
      · obtain ⟨p, -, hp⟩ := Finset.mem_image.1 h
        have hpq := Option.some_injective _ hp
        subst hpq
        exact Nat.dvd_of_mem_primeFactors p.2
    · intro q hq
      apply Finset.mem_insert_of_mem
      exact Finset.mem_image.2 ⟨⟨q, Nat.mem_primeFactors.2 ⟨q.2, hq, hD0.ne'⟩⟩, Finset.mem_attach _ _, rfl⟩
  obtain ⟨M, hM, hPowerBound⟩ : ∃ M : ℝ, 2 ≤ M ∧ ∀ w ∈ P, ∀ c ∈ hasBoundedSpanningSet, placeNorm w (ρ c) ≤ M := by
    refine ⟨2 + ∑ w ∈ P, ∑ c ∈ hasBoundedSpanningSet, placeNorm w (ρ c), ?_, ?_⟩
    · have := Finset.sum_nonneg fun w (_ : w ∈ P) => Finset.sum_nonneg fun c (_ : c ∈ hasBoundedSpanningSet) => place_norm_nonneg w (ρ c)
      linarith
    · intro w hw c hc
      have h1 : placeNorm w (ρ c) ≤ ∑ c' ∈ hasBoundedSpanningSet, placeNorm w (ρ c') :=
        Finset.single_le_sum (f := fun c' => placeNorm w (ρ c')) (fun c' _ => place_norm_nonneg w _) hc
      have h2 : ∑ c' ∈ hasBoundedSpanningSet, placeNorm w (ρ c') ≤ ∑ w' ∈ P, ∑ c' ∈ hasBoundedSpanningSet, placeNorm w' (ρ c') :=
        Finset.single_le_sum (f := fun w' => ∑ c' ∈ hasBoundedSpanningSet, placeNorm w' (ρ c'))
          (fun w' _ => Finset.sum_nonneg fun c' _ => place_norm_nonneg w' _) hw
      linarith
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ compositeMap, n compositeMap ≤ N :=
    ⟨∑ compositeMap, n compositeMap, fun compositeMap => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ compositeMap)⟩
  obtain ⟨tupleSet, hAllMem2, hSetSpec3⟩ : ∃ tupleSet : Finset (Fin b → X.K), (∀ compositeMap, ∀ τ ∈ 𝒯 compositeMap, τ ∈ tupleSet) ∧
      ∀ τ ∈ tupleSet, ∀ a, τ a ∈ adjoinParameters X.κ t := by
    refine ⟨Finset.univ.biUnion 𝒯, fun compositeMap τ h => Finset.mem_biUnion.2 ⟨compositeMap, Finset.mem_univ _, h⟩, ?_⟩
    intro τ h a
    obtain ⟨compositeMap, -, h'⟩ := Finset.mem_biUnion.1 h
    exact hTSpec11 compositeMap τ h' a
  obtain ⟨hasMonomialDominance, hDiffAt3, hGLePow, hGAux3, hPolyFamily, hGAux⟩ : ∃ hasMonomialDominance : Finset X.K, (∀ f ∈ Φ, f ∈ hasMonomialDominance) ∧ (∀ compositeMap, ∀ g ∈ G compositeMap, g ∈ hasMonomialDominance) ∧
      (∀ compositeMap, ∀ c ∈ S compositeMap, c ∈ hasMonomialDominance) ∧ (∀ compositeMap, ∀ τ ∈ 𝒯 compositeMap, ∀ a, τ a ∈ hasMonomialDominance) ∧
      ∀ compositeMap, ∀ τ ∈ 𝒯 compositeMap, ∀ B : Fin b → Fin X.s, logJacobianDet (E compositeMap ∘ B) τ ∈ hasMonomialDominance :=
    ⟨Φ ∪ Finset.univ.biUnion G ∪ Finset.univ.biUnion S ∪
        Finset.univ.biUnion (fun compositeMap => (𝒯 compositeMap).biUnion fun τ => Finset.univ.image τ) ∪
        Finset.univ.biUnion (fun compositeMap => (𝒯 compositeMap).biUnion fun τ =>
          Finset.univ.image fun B : Fin b → Fin X.s => logJacobianDet (E compositeMap ∘ B) τ),
      fun f hf => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ hf))),
      fun compositeMap g hg => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨compositeMap, Finset.mem_univ _, hg⟩)))),
      fun compositeMap c hc => Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨compositeMap, Finset.mem_univ _, hc⟩))),
      fun compositeMap τ hτ a => Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2
        ⟨compositeMap, Finset.mem_univ _, Finset.mem_biUnion.2 ⟨τ, hτ, Finset.mem_image.2 ⟨a, Finset.mem_univ _, rfl⟩⟩⟩)),
      fun compositeMap τ hτ B => Finset.mem_union_right _ (Finset.mem_biUnion.2
        ⟨compositeMap, Finset.mem_univ _, Finset.mem_biUnion.2 ⟨τ, hτ, Finset.mem_image.2 ⟨B, Finset.mem_univ _, rfl⟩⟩⟩)⟩
  have hV := values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸
  obtain ⟨_, hVolume2⟩ := volume 𝒮 X Φ X.s X.D hΦ (independent_vertical_derivations_basis2 X)
  obtain ⟨_, hVolume⟩ := volume 𝒮 X Φ r v hΦ hWitness
  have hPeriod := points 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸 X.K X.ι hasMonomialDominance
  have hValInv : ∀ᶠ i in 𝒮.U, ∀ compositeMap : Fin X.s → Φ, logJacobianDet X.D (fun k => (compositeMap k : X.K)) ≠ 0 → ∀ c ∈ S compositeMap,
      𝒮.𝔸.val i (X.ι c) = ρ c := by
    refine Filter.eventually_all.2 fun compositeMap => ?_
    by_cases hg : logJacobianDet X.D (fun k => (compositeMap k : X.K)) ≠ 0
    · have hc : ∀ᶠ i in 𝒮.U, ∀ c ∈ S compositeMap, 𝒮.𝔸.val i (X.ι c) = ρ c := by
        refine (Filter.eventually_all_finset _).2 fun c hc => ?_
        have h1 : X.ι (algebraMap ℚ X.K (ρ c)) = X.ι c := congrArg X.ι (hρ c ((hCurveData compositeMap hg).2.1 c hc))
        have h2 : X.ι (algebraMap ℚ X.K (ρ c)) = ((ρ c : ℚ) : 𝒮.𝔸.L) :=
          eq_ratCast (X.ι.comp (algebraMap ℚ X.K)) (ρ c)
        filter_upwards [hV.1 (ρ c)] with i hi
        rw [← h1, h2]
        exact hi.trans (Rat.cast_id (ρ c))
      filter_upwards [hc] with i hi _ using hi
    · exact Filter.Eventually.of_forall fun i h => absurd h hg
  have hValDiscNe : ∀ᶠ i in 𝒮.U, 𝒮.𝔸.val i (X.ι Δ) ≠ 0 := hV.2.2.2.1 _ ((map_ne_zero X.ι).2 hΔ)
  have hmul : ∀ᶠ i in 𝒮.U, ∀ (compositeMap : Fin X.s → Φ) (B : Fin b → Fin X.s) (B' : Fin r → Fin X.s), ∀ τ ∈ 𝒯 compositeMap,
      𝒮.𝔸.val i ((X.ι (logJacobianDet D τ) * X.ι (logJacobianDet v ((fun k => (compositeMap k : X.K)) ∘ B'))) ^ 2) =
        (𝒮.𝔸.val i (X.ι (logJacobianDet D τ)) * 𝒮.𝔸.val i (X.ι (logJacobianDet v ((fun k => (compositeMap k : X.K)) ∘ B')))) ^ 2 ∧
      𝒮.𝔸.val i ((X.ι Δ * X.ι (logJacobianDet X.D fun k => (compositeMap k : X.K)) * X.ι (logJacobianDet (E compositeMap ∘ B) τ)) ^ 2) =
        (𝒮.𝔸.val i (X.ι Δ) * 𝒮.𝔸.val i (X.ι (logJacobianDet X.D fun k => (compositeMap k : X.K))) *
          𝒮.𝔸.val i (X.ι (logJacobianDet (E compositeMap ∘ B) τ))) ^ 2 :=
    Filter.eventually_all.2 fun compositeMap => Filter.eventually_all.2 fun B => Filter.eventually_all.2 fun B' =>
      (Filter.eventually_all_finset _).2 fun τ _ =>
        (eventually_val_mul_sq _ _ _).and (eventually_val_triple_mul_sq _ _ _ _)
  refine ⟨Δ, tupleSet, P, N * Real.log M + Real.log D_one_pos, hΔ, hSetSpec3, ?_⟩
  filter_upwards [hVolume2, hVolume, hPeriod, hValInv, hValDiscNe, hmul] with i hi1 hDivUpper hCases3 hDegAux3 hMulLe42 hSixBound2
  obtain ⟨z, hz⟩ := hCases3
  intro w
  obtain ⟨hWitness26, ⟨f, hf, hfne, hDeg4⟩, -⟩ := hi1.1 w
  obtain ⟨-, -, hComp2⟩ := hDivUpper.1 w
  obtain ⟨compositeMap, rfl⟩ : ∃ compositeMap : Fin X.s → Φ, (fun k => (compositeMap k : X.K)) = f := ⟨fun k => ⟨f k, (hf k).1⟩, rfl⟩
  obtain ⟨hE, -, hσ⟩ := hCurveData compositeMap hfne
  have hμ1 : (1 : ℝ) ≤ if w ∈ P then M else 1 := by
    split_ifs
    · linarith
    · exact le_rfl
  have hMuUpper : w = none → (2 : ℝ) ≤ if w ∈ P then M else 1 := by
    rintro rfl
    rw [if_pos hNoneMem]
    exact hM
  have hAdmissible3 : ScaledPoint.AdmissibleScale (ScaledPoint.mk ℚ z (placeAbsoluteValue w) (if w ∈ P then M else 1) hμ1 (place_abs_add_le_mul_max w _ hμ1 hMuUpper))
      (G compositeMap) (S compositeMap) := by
    refine ⟨fun g hg => (hz g (hGLePow compositeMap g hg)).1, fun c hc => ?_⟩
    show placeNorm w (z.val c) ≤ if w ∈ P then M else 1
    rw [(hz c (hGAux3 compositeMap c hc)).2, hDegAux3 compositeMap hfne c hc]
    split_ifs with hw
    · exact hPowerBound w hw c (hSumAux4 compositeMap c hc)
    · rcases w with _ | q
      · exact absurd hNoneMem hw
      · exact place_norm_le_one_of_not_dvd_den fun hq => hw (hP2 q (Nat.dvd_trans hq (hDenDvd5 c (hSumAux4 compositeMap c hc))))
  obtain ⟨τ, hτ, B, hc1, hcBound3⟩ := hσ _ hAdmissible3
  simp only [ScaledPoint.size] at hc1 hcBound3
  have hCastC : logJacobianDet (E compositeMap ∘ B) τ ≠ 0 := by
    intro h0
    rw [h0, val_zero7, map_zero, mul_zero] at hc1
    exact absurd hc1 (by norm_num)
  rw [(hz _ (hGAux compositeMap τ hτ B)).2] at hc1 hcBound3
  simp only [place_absolute_value_apply] at hc1 hcBound3
  have hc0 : 0 < placeNorm w (𝒮.𝔸.val i (X.ι (logJacobianDet (E compositeMap ∘ B) τ))) :=
    pos_of_mul_pos_right (lt_of_lt_of_le one_pos hc1) (pow_nonneg (zero_le_one.trans hμ1) _)
  have hInjSub : Function.Injective B := by
    intro a a' haLe
    by_contra hNonzero
    apply hCastC
    unfold logJacobianDet
    exact Matrix.det_zero_of_row_eq hNonzero (funext fun k => by simp only [Matrix.of_apply, Function.comp_apply, haLe])
  obtain ⟨B', hB'⟩ := hsplit _ (E compositeMap) hE B hInjSub
  have auxiliaryBlockCompatibility := hB' τ (hTSpec11 compositeMap τ hτ)
  have hDTau2 : logJacobianDet D τ ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_pow two_ne_zero] at auxiliaryBlockCompatibility
    exact pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hΔ hfne) hCastC) auxiliaryBlockCompatibility.symm
  have hEqMap := congrArg X.ι auxiliaryBlockCompatibility
  simp only [map_pow, map_mul] at hEqMap
  have hR := congrArg (fun x => placeAbsoluteValue w (𝒮.𝔸.val i x)) hEqMap
  rw [(hSixBound2 compositeMap B B' τ hτ).1, (hSixBound2 compositeMap B B' τ hτ).2, AbsoluteValue.map_pow, AbsoluteValue.map_pow,
    AbsoluteValue.map_mul, AbsoluteValue.map_mul, AbsoluteValue.map_mul] at hR
  have hR' := (sq_eq_sq₀ (mul_nonneg ((placeAbsoluteValue w).nonneg _) ((placeAbsoluteValue w).nonneg _))
    (mul_nonneg (mul_nonneg ((placeAbsoluteValue w).nonneg _) ((placeAbsoluteValue w).nonneg _)) ((placeAbsoluteValue w).nonneg _))).1 hR
  simp only [place_absolute_value_apply] at hR'
  refine ⟨τ, hAllMem2 compositeMap τ hτ, hDTau2, ?_⟩
  refine log_comparison_of_product_eq hDeg4 (by simpa using (placeAbsoluteValue w).pos hMulLe42) (hDeg4 ▸ hWitness26) hc0 (place_norm_nonneg _ _)
    (place_norm_nonneg _ _) hR' (hComp2 _ fun k => hf (B' k)) ?_
  refine local_log_correction_bound (μ := if w ∈ P then M else 1) hD0 hM (hN compositeMap) hNoneMem hP1 hc0 (fun hw => if_pos hw)
    (fun hw => if_neg hw) hc1 (fun hw => if_pos hw) (fun hw => if_neg hw) ?_ ?_ ?_ ?_
  · rintro rfl
    rfl
  · rintro q rfl
    simp only [Option.elim_some]
    split_ifs
    · exact le_rfl
    · exact Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  · rcases w with _ | q
    · exact le_rfl
    · simp only [Option.elim_some]
      split_ifs
      · exact Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
      · exact le_rfl
  · rintro q rfl hw
    by_cases hqAux6 : q ∈ 𝒮.E i
    · left
      simp only [Option.elim_some]
      rw [if_pos hqAux6]
    · right
      have hunit : ∀ j, placeNorm (some q) (z.val (compositeMap j : X.K)) = 1 := fun j => by
        rw [(hz _ (hDiffAt3 _ (hf j).1)).2]
        exact (hf j).2 q rfl hqAux6
      rcases hcBound3 (if_neg hw) hunit with h | h
      · left
        exact prime_le_place_norm_of_one_lt h
      · right
        simp only [Option.elim_some]
        refine if_neg ?_
        push_neg
        intro k
        rw [← (hz _ (hPolyFamily compositeMap τ hτ k)).2]
        exact h k

end ArithmeticCore.V.AbcCriteria.FirstIntegralHeightBound
