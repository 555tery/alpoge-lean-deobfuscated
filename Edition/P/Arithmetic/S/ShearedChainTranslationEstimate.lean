/- Reading edition
Combines equivariance, nondegeneracy under shearing, and coordinate distance estimates to
bound the translation error for sheared chains by δ + 1/2.
-/

import P.Arithmetic.P.PreliminaryComparisonPrinciples

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.PreliminaryApproximation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions MetricCone

namespace ShearedChainTransferBound

theorem dist_finsetBoxSum_le_sum_dist {X σ : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] (s : Finset σ) (x y : σ → X) :
    dist (coneSum s x) (coneSum s y) ≤ ∑ a ∈ s, dist (x a) (y a) := by
  rw [coneSum, coneSum, ← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (dist_box_eq_of_compatible _ _ _ _).trans (add_le_add le_rfl ih)

theorem nondegenerate_coord3 {k N : ℕ} [NeZero N] {E : SampleDomain → Fin k → ZMod N} (hE : Uniform2 E) (a : Fin k) :
    Uniform2 fun ω => E ω a :=
  hE.comp (uniform_fibers_surjective_add_hom (Pi.evalAddMonoidHom (fun _ => ZMod N) a)
    fun y => ⟨Pi.single a y, by simp⟩)

theorem nondegenerate_of_coordinate_shift {n N : ℕ} [NeZero N] {E : SampleDomain → Fin (n + 1) → ZMod N} (hE : Uniform2 E) (i : Fin n) (v : ℤ) :
    Uniform2 (shearAndTruncate E i v) := by
  let φ : (Fin (n + 1) → ZMod N) →+ (Fin n → ZMod N) :=
    AddMonoidHom.mk' (fun e a => if a = i then e a.castSucc + v * e i.succ else e a.castSucc) fun e e' => by
      funext a
      by_cases h : a = i
      · simp [h]
        ring
      · simp [h]
  have ne : i.succ ≠ i.castSucc := (Fin.castSucc_lt_succ (i := i)).ne'
  have surj : Function.Surjective φ := fun y => by
    let y' : Fin (n + 1) → ZMod N := Fin.snoc (α := fun _ => ZMod N) y 0
    refine ⟨fun b => y' b - if b = i.castSucc then v * y' i.succ else 0, funext fun a => ?_⟩
    by_cases ha : a = i
    · subst ha
      simp [φ, y', ne, Fin.snoc_castSucc]
    · simp [φ, y', ha, Fin.snoc_castSucc]
  exact hE.comp (uniform_fibers_surjective_add_hom φ surj)

theorem modulus_strictAnti_on_chain {n : ℕ} {q : ℕ → ℕ} {J : ℝ} (hIndexJ : 1 < J) (hq : ∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i)
    (hTwoLeQ2 : ∀ i, 2 ≤ q i) {a b : ℕ} (hab : a < b) (hb : b ≤ n) : q b < q a := by
  induction b with
  | zero => omega
  | succ b ih =>
    have step : q (b + 1) < q b := by
      have h1 := hq b (by omega)
      have h2 : (1 : ℝ) < J ^ 45 := one_lt_pow₀ hIndexJ (by norm_num)
      have h3 : (2 : ℝ) ≤ q (b + 1) := by exact_mod_cast hTwoLeQ2 (b + 1)
      exact_mod_cast (by nlinarith : (q (b + 1) : ℝ) < q b)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hab with h | rfl
    · exact step.trans (ih h (by omega))
    · exact step

theorem chain_name_ne_of_index_ne {n : ℕ} {q : ℕ → ℕ} [∀ i, NeZero (q i)] (c : ImportedChain n q) {J : ℝ} (hIndexJ : 1 < J)
    (hq : ∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i) (hTwoLeQ2 : ∀ i, 2 ≤ q i) {a b : ℕ} (hab : a ≠ b) (ha : a ≤ n)
    (hb : b ≤ n) : c.name a ≠ c.name b := by
  intro h
  have e : q a - 2 = q b - 2 := congrArg Prod.fst h
  have := hTwoLeQ2 a
  have := hTwoLeQ2 b
  rcases Nat.lt_or_gt_of_ne hab with h' | h'
  · have := modulus_strictAnti_on_chain hIndexJ hq hTwoLeQ2 h' hb
    omega
  · have := modulus_strictAnti_on_chain hIndexJ hq hTwoLeQ2 h' ha
    omega

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense]

theorem smul_transfer {n : ℕ} {l : ℝ≥0} {η : ℝ} {D : WeightedSupportSystem W} (L : OrderedLevels D η l) (h : PrimeCoordinates.Orthogonal2 p η l)
    {F : SampleDomain → Fin n → ZMod (p ^ n)} (hF : Uniform2 F) (g : RenamingGroup) : g • scaledLevelSum L n F = scaledLevelSum L n (rename2 g F) := by
  rw [scaledLevelSum, scaledLevelSum, smul_finset_box_sum]
  refine congrArg _ (funext fun a => ?_)
  rw [smul_comm, ((L.good (n - a)).up_properties h (Nat.sub_le n a)).1.eqv g _ (nondegenerate_coord3 hF a)]
  rfl

theorem scaled_level_dist_le_half {n : ℕ} {l θ R : ℝ≥0} {t J η : ℝ} {D : WeightedSupportSystem W} (L : OrderedLevels D η l)
    (h : PrimeCoordinates.Orthogonal2 p η l) (hN : CutParameters p n l θ R t J) {j : ℕ} (hj : j ≤ n) {A C : SampleDomain → ZMod (p ^ n)}
    (hA : Uniform2 A) (hC : Uniform2 C) (hτ : prob (fun ω => A ω ≠ C ω) ≤ 2 * J⁻¹ ^ 3) :
    dist (lowerScaleNN η l • (L.G j).up n A) (lowerScaleNN η l • (L.G j).up n C) ≤ 1 / 2 := by
  have r := (L.good j).up_properties h hj
  have hIndexJ : 16 ≤ J := by nlinarith [hN.partitionEntropy.2.1, hN.partitionEntropy.2.2]
  have hi : J⁻¹ ≤ 1 / 16 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hIndexJ
  have hInvNonneg4 : 0 ≤ J⁻¹ := inv_nonneg.2 (by linarith)
  have hTwoJInvNonneg : 0 ≤ 2 * J⁻¹ ^ 3 := by positivity
  have hτ2 : 2 * J⁻¹ ^ 3 ≤ 1 / 2 := by
    have := pow_le_pow_left₀ hInvNonneg4 hi 3
    norm_num at this ⊢
    linarith
  have m := dist_le_entropy_of_approx_le (eqv_smul r.1.eqv (lowerScaleNN η l)) (app_le_app_iff.1 (r.2.2.1.smul (lowerScaleNN η l))) hA hC hτ hτ2
  have hcard : Real.log (Fintype.card (ZMod (p ^ n))) ≤ J := by
    rw [ZMod.card, Nat.cast_pow, Real.log_pow]
    exact hN.partitionEntropy.1.trans hN.partitionEntropy.2.2
  have hlo : (lowerScaleNN η l : ℝ) ≤ l := by
    rw [lowerScaleNN, Real.coe_toNNReal']
    refine max_le ?_ l.2
    unfold lo
    nlinarith [h.hEtaNonneg3, l.2]
  have hsq : √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * Real.log (Fintype.card (ZMod (p ^ n)))) ≤
      √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) :=
    Real.sqrt_le_sqrt (by gcongr)
  have f := hN.conditionalEntropy_le_error_bound
  have s0 := Real.sqrt_nonneg (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)
  have s1 := Real.sqrt_nonneg
    (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * Real.log (Fintype.card (ZMod (p ^ n))))
  have hCoeNonneg : (0 : ℝ) ≤ lowerScaleNN η l := NNReal.coe_nonneg _
  nlinarith [mul_le_mul hlo hsq s1 l.2]

end ShearedChainTransferBound

theorem shifted_box_estimate : ShearedChainTransferBound := by
  intro p _ _ W _ n l θ R t J η δ D L q _ c I u i v E hN hP hq hTwoLeQ2 hI hu hA hv hE hF2
  have hIndexJ : 16 ≤ J := by nlinarith [hN.partitionEntropy.2.1, hN.partitionEntropy.2.2]
  have hJ1 : (1 : ℝ) < J := by linarith
  have hi1 : (i : ℕ) + 1 ≤ n := i.2
  have hVertexLeft := (c.top_and_neg_decomposition i).1
  have hVertexRight := (c.top_and_neg_decomposition i).2
  set g := (c.box i).g v with hg
  have hRenaming : Renaming g.1 I := by
    refine ((c.box i).reindex2 v).mono ?_
    rw [hVertexLeft, hVertexRight]
    exact Finset.insert_subset_iff.2 ⟨hI i i.2.le, Finset.singleton_subset_iff.2 (hI (i + 1) hi1)⟩
  have hfix : ∀ a : Fin n, a ≠ i → rename2 g (c.X a) = c.X a := by
    intro a ha
    by_cases ha' : (a : ℕ) = i + 1
    · have := (c.box i).rename_invariant v
      rw [hVertexRight] at this
      rcases a with ⟨a, ha2⟩
      simp only at ha'
      subst ha'
      exact this
    · refine Renaming.rename_eq_of_disjoint ((c.box i).reindex2 v) ?_ (coord_dependsOn_singleton _ _)
      rw [hVertexLeft, hVertexRight, Finset.disjoint_singleton_right]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨ShearedChainTransferBound.chain_name_ne_of_index_ne c hJ1 hq hTwoLeQ2 (fun e => ha (Fin.ext e)) a.2.le i.2.le,
        ShearedChainTransferBound.chain_name_ne_of_index_ne c hJ1 hq hTwoLeQ2 ha' a.2.le hi1⟩
  have hRenameEq : rename2 g (c.X i) = shift2 (c.X i) fun ω => (v : ℤ) * lift2 (c.X (i + 1)) ω := by
    have := (c.box i).hRenameShift v
    rw [hVertexLeft, hVertexRight] at this
    exact this
  have hDetermined : ∀ a : ℕ, a ≤ n → determinedBy (c.X a) (restrictTo I) := fun a ha =>
    RenamingInvariance.pair_index_mutual_dependence ((coord_dependsOn_singleton _ _).mono
      (Finset.coe_subset.2 (Finset.singleton_subset_iff.2 (hI a ha))))
  have hXs : ∀ {k : ℕ} (f : Fin k → ℕ), (∀ a, f a ≤ n) →
      determinedBy (fun ω a => project2 (p ^ n) (lift2 (c.X (f a))) ω) (restrictTo I) := fun f hf ω ω' e =>
    funext fun a => by
      show ((lift2 (c.X (f a)) ω : ℤ) : ZMod (p ^ n)) = ((lift2 (c.X (f a)) ω' : ℤ) : ZMod (p ^ n))
      rw [lift2, lift2, hDetermined _ (hf a) ω ω' e]
  have hB : Uniform2 (shearAndTruncate E i v) := ShearedChainTransferBound.nondegenerate_of_coordinate_shift hE i v
  have hBI : Indep (shearAndTruncate E i v) (restrictTo I) :=
    TowerApproximation.indep_of_determined_left hF2 fun ω ω' e => by unfold shearAndTruncate; rw [e]
  have hDetInverse : determinedBy (restrictTo I) (rename2 g⁻¹ (restrictTo I)) := by
    have d : determinedBy (rename2 g (restrictTo I)) (restrictTo I) :=
      RenamingInvariance.pair_index_mutual_dependence (Locality.dependsOn_rename hRenaming fun ω ω' e =>
        funext fun m => e m (Finset.mem_coe.2 m.2))
    simpa only [inv_rename_cancel] using EquivariantIndependence.determinedBy_rename d g⁻¹
  have hF : Uniform2 (rename2 g⁻¹ (shearAndTruncate E i v)) := hB.rename2 g⁻¹
  have hFI : Indep (rename2 g⁻¹ (shearAndTruncate E i v)) (restrictTo I) := TowerApproximation.indep_of_determined_right (hBI.rename2 g⁻¹) hDetInverse
  set F' : SampleDomain → Fin n → ZMod (p ^ n) := fun ω a => rename2 g⁻¹ (shearAndTruncate E i v) ω a + project2 _ (lift2 (c.X a)) ω with hFPrimeDef
  have hF' : Uniform2 F' := (TowerApproximation.shift hF hFI (hXs Fin.val fun a => a.2.le)).1
  have key := hA _ hF hFI
  rw [← _root_.dist_smul g, smul_box2, smul_box2, ShearedChainTransferBound.smul_transfer L hP hF' g, ShearedChainTransferBound.smul_transfer L hP hF g,
    rename_inv_cancel] at key
  have hC : ∀ ω a, rename2 g F' ω a = shearAndTruncate E i v ω a + project2 _ (lift2 (rename2 g (c.X a))) ω := fun ω a => by
    rw [← congrFun (congrFun (rename_inv_cancel g (shearAndTruncate E i v)) ω) a]
    rfl
  have hAU : Uniform2 (shearAndTruncate (fun ω a => E ω a + project2 _ (lift2 (c.X a)) ω) i v) :=
    ShearedChainTransferBound.nondegenerate_of_coordinate_shift (TowerApproximation.shift hE hF2 (hXs Fin.val fun a => Nat.lt_succ_iff.1 a.2)).1 i v
  have hAC : ∀ a, a ≠ i → (fun ω => shearAndTruncate (fun ω a => E ω a + project2 _ (lift2 (c.X a)) ω) i v ω a) =
      fun ω => rename2 g F' ω a := fun a ha => funext fun ω => by
    rw [hC, hfix a ha]
    simp [shearAndTruncate, ha]
  have hNonzero : c.name i ≠ c.name (i + 1) := ShearedChainTransferBound.chain_name_ne_of_index_ne c hJ1 hq hTwoLeQ2 (by omega) i.2.le hi1
  have hind : Indep (c.X i) fun ω => (v : ℤ) * lift2 (c.X (i + 1)) ω :=
    TowerApproximation.indep_of_determined_right (FiniteProbability.indep_coord_of_digit_index_ne hNonzero) fun ω ω' e => by simp only [lift2, e]
  have hIndep := shift_wraparound_prob_le (FiniteProbability.nondegenerate_coord (hTwoLeQ2 i) _) hind (m := v * q (i + 1)) fun ω => by
    have hlt := ZMod.val_lt (c.X (i + 1) ω)
    simp only [lift2]
    push_cast
    rw [abs_of_nonneg (by positivity)]
    gcongr
  have hDiffImp : ∀ ω, shearAndTruncate (fun ω a => E ω a + project2 _ (lift2 (c.X a)) ω) i v ω i ≠ rename2 g F' ω i →
      lift2 (shift2 (c.X i) fun ω => (v : ℤ) * lift2 (c.X (i + 1)) ω) ω ≠ lift2 (c.X i) ω + (v : ℤ) * lift2 (c.X (i + 1)) ω := by
    intro ω hNonzero heq
    apply hNonzero
    rw [hC, hRenameEq]
    have e1 : lift2 (c.X (i.castSucc : ℕ)) ω = lift2 (c.X i) ω := rfl
    have e2 : lift2 (c.X (i.succ : ℕ)) ω = lift2 (c.X (i + 1)) ω := rfl
    simp only [shearAndTruncate, project2, heq]
    push_cast
    rw [e1, e2]
    ring
  have bound : ((v : ℝ) * q (i + 1)) / q i ≤ 2 * J⁻¹ ^ 3 := by
    have hqPos : (0 : ℝ) < q i := by
      have := hTwoLeQ2 i
      exact_mod_cast (by omega : 0 < q i)
    have hqBound := hq i i.2
    have hJPos : 0 < J := by linarith
    have hInvNonneg4 : 0 ≤ J⁻¹ := inv_nonneg.2 hJPos.le
    have hJInvLeOne : J⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hJ1.le
    have h5 : J⁻¹ ^ 5 ≤ 2 * J⁻¹ ^ 3 := by
      have := pow_le_pow_of_le_one hInvNonneg4 hJInvLeOne (by norm_num : 3 ≤ 5)
      have := pow_nonneg hInvNonneg4 3
      linarith
    have e : J⁻¹ ^ 5 * ((q (i + 1) : ℝ) * J ^ 45) = q (i + 1) * J ^ 40 := by
      field_simp
    rw [div_le_iff₀ hqPos]
    calc (v : ℝ) * q (i + 1) ≤ q (i + 1) * J ^ 40 := by
          rw [mul_comm]
          gcongr
      _ = J⁻¹ ^ 5 * ((q (i + 1) : ℝ) * J ^ 45) := e.symm
      _ ≤ J⁻¹ ^ 5 * q i := by gcongr
      _ ≤ 2 * J⁻¹ ^ 3 * q i := by gcongr
  have hτ := (TowerApproximation.prob_mono hDiffImp).trans (hIndep.trans bound)
  refine (dist_triangle _ (scaledLevelSum L n (rename2 g F') ⊞₂ g • u) _).trans ?_
  rw [add_comm δ]
  refine add_le_add ((dist_box_le_left _ _ _).trans ((ShearedChainTransferBound.dist_finsetBoxSum_le_sum_dist _ _ _).trans ?_)) key
  rw [Finset.sum_eq_single i (fun a _ ha => by rw [hAC a ha, dist_self]) (by simp)]
  exact ShearedChainTransferBound.scaled_level_dist_le_half L hP hN (Nat.sub_le _ _) (ShearedChainTransferBound.nondegenerate_coord3 hAU i)
    (ShearedChainTransferBound.nondegenerate_coord3 (hF'.rename2 g) i) hτ

end ArithmeticCore.E.PreliminaryApproximation
