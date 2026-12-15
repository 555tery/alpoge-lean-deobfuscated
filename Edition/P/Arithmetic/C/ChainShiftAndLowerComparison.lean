/- Reading edition
Constructs renamings that propagate shifts along a chain and combines their error
estimates with independent sum splitting to establish the lower comparison.
-/

import P.Arithmetic.P.PreliminaryComparisonPrinciples
import P.PrimeCoordinates.P.PrimePowerReductionAndLevelLifts

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.PreliminaryApproximation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions MetricCone

namespace ChainShiftAndLowerBounds

theorem coord_determinedBy_restriction {q l : ℕ} {J : Finset CoordSlot} (h : digitIndex q l ∈ J) : determinedBy (coord2 q l) (restrictTo J) :=
  RenamingInvariance.pair_index_mutual_dependence ((coord_dependsOn_singleton q l).mono (by simpa using h))

theorem rename_restriction_determinedBy_self {g : RenamingGroup} {J : Finset CoordSlot} (h : Renaming g.1 J) : determinedBy (rename2 g (restrictTo J)) (restrictTo J) :=
  fun ω ω' e => by
    have key := (RenamingInvariance.renaming_iff_coord_agreement.1 h.inv2).2 ω ω' fun n hn => congrFun e ⟨n, hn⟩
    exact funext fun n => key n.1 n.2

theorem modulus_strictAnti_on_chain2 {n : ℕ} {q : ℕ → ℕ} {J : ℝ} (hIndexJ : 1 < J) (hq : ∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i)
    (hTwoLeQ2 : ∀ i, 2 ≤ q i) {a b : ℕ} (hab : a < b) (hb : b ≤ n) : q b < q a := by
  induction b with
  | zero => omega
  | succ b ih =>
    have step : q (b + 1) < q b := by
      have h1 := hq b (by omega)
      have pos : (0 : ℝ) < q (b + 1) := by exact_mod_cast (by linarith [hTwoLeQ2 (b + 1)] : 0 < q (b + 1))
      have hOneLtJPow : (1 : ℝ) < J ^ 45 := one_lt_pow₀ hIndexJ (by norm_num)
      exact_mod_cast (show (q (b + 1) : ℝ) < q b by nlinarith)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hab with h | h
    · exact step.trans (ih h (by omega))
    · exact h ▸ step


theorem exists_generated_preimage {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} {n : ℕ} {q : ℕ → ℕ}
    [∀ i, NeZero (q i)] (c : ImportedChain n q) {I : Finset CoordSlot} {u : W.M.F} {e m J : ℝ} (hIndexJ : 1 < J)
    (hq : ∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i) (hTwoLeQ2 : ∀ i, 2 ≤ q i) (hI : ∀ i < n, c.name i ∈ I)
    (he : ∀ k : Fin n, dist ((c.box k).g p • u) u ≤ e) (hm : m * J ^ 5 ≤ q n) :
    ∀ r ≤ n, ∃ γ : RenamingGroup, Renaming γ.1 (insert (c.name n) I) ∧ dist (γ • u) u ≤ r * e ∧
      (∀ k < n - r, rename2 γ (c.X k) = c.X k) ∧
      ∀ {Γ : Type} (T : SampleDomain → Γ) (S : Γ → ℤ) (τ : RenamingGroup), Indep T (restrictTo (insert (c.name n) I)) →
        (∀ ω, |(((p : ℤ) ^ r * S (T ω) : ℤ) : ℝ)| ≤ m) → rename2 τ (restrictTo I) = restrictTo I →
        rename2 τ (c.X n) = shift2 (c.X n) (S ∘ T) →
        prob (fun ω => rename2 τ (rename2 γ (c.X (n - r))) ω ≠ shift2 (rename2 γ (c.X (n - r))) (fun ω => (p : ℤ) ^ r * S (T ω)) ω)
          ≤ r * J⁻¹ ^ 5 := by
  intro r
  induction r with
  | zero =>
    intro _
    refine ⟨1, Renaming.one2 _, by simp, fun k _ => rfl, fun T S τ _ _ _ hRenaming => ?_⟩
    refine (TowerApproximation.prob_mono fun ω h => ?_).trans (le_of_eq (by simp [prob]) : prob (fun _ => False) ≤ _)
    apply h
    rw [Nat.sub_zero, RenamingInvariance.rename_one, hRenaming]
    simp [shift2]
  | succ r ih =>
    intro hr
    obtain ⟨γ, hGamma9, hGenerated8, hGammaFixesX, hPreimage3⟩ := ih (by omega)
    set k := n - (r + 1) with hk
    have hKLtN : k < n := by omega
    have hSubEqKSucc : n - r = k + 1 := by omega
    let i : Fin n := ⟨k, hKLtN⟩
    let B := c.box i
    have firstIndex : B.firstIndex = c.idx k := (c.top_and_neg_decomposition i).1
    have secondIndex : B.secondIndex = c.idx (k + 1) := (c.top_and_neg_decomposition i).2
    have hRenameShift : rename2 (B.g p) (c.X k) = shift2 (c.X k) fun ω => (p : ℤ) * lift2 (c.X (k + 1)) ω := by
      have := B.hRenameShift p
      rw [firstIndex, secondIndex] at this
      simpa using this
    have sub : ({digitIndex (q k) B.firstIndex, digitIndex (q (k + 1)) B.secondIndex} : Finset CoordSlot) ⊆ insert (c.name n) I := by
      rw [firstIndex, secondIndex]
      intro a ha
      rcases Finset.mem_insert.1 ha with rfl | ha
      · exact Finset.mem_insert_of_mem (hI k hKLtN)
      · rw [Finset.mem_singleton.1 ha]
        rcases Nat.lt_or_ge (k + 1) n with h | h
        · exact Finset.mem_insert_of_mem (hI (k + 1) h)
        · have : k + 1 = n := by omega
          rw [this]
          exact Finset.mem_insert_self _ _
    refine ⟨γ * B.g p, hGamma9.mul ((B.reindex2 p).mono sub), ?_, fun k' hk' => ?_, ?_⟩
    · rw [mul_smul]
      have h1 : dist (γ • B.g p • u) (γ • u) = dist (B.g p • u) u := _root_.dist_smul γ _ _
      have h2 := he i
      calc dist (γ • B.g p • u) u ≤ dist (γ • B.g p • u) (γ • u) + dist (γ • u) u := dist_triangle _ _ _
        _ ≤ e + r * e := by linarith
        _ = ((r + 1 : ℕ) : ℝ) * e := by push_cast; ring
    · rw [RenamingInvariance.rename_mul]
      have hNameNotMemDigitPair : c.name k' ∉ ({digitIndex (q k) B.firstIndex, digitIndex (q (k + 1)) B.secondIndex} : Finset CoordSlot) := by
        rw [firstIndex, secondIndex]
        have a1 := ChainShiftAndLowerBounds.modulus_strictAnti_on_chain2 hIndexJ hq hTwoLeQ2 (show k' < k by omega) (by omega)
        have a2 := ChainShiftAndLowerBounds.modulus_strictAnti_on_chain2 hIndexJ hq hTwoLeQ2 (show k' < k + 1 by omega) (by omega)
        have hQAtK := hTwoLeQ2 k
        have hQAtSucc := hTwoLeQ2 (k + 1)
        intro hmem
        rcases Finset.mem_insert.1 hmem with h | h
        · have := congrArg Prod.fst h
          simp only [ImportedChain.name, digitIndex] at this
          omega
        · have := congrArg Prod.fst (Finset.mem_singleton.1 h)
          simp only [ImportedChain.name, digitIndex] at this
          omega
      rw [Renaming.rename_eq_of_disjoint (B.reindex2 p) (Finset.disjoint_singleton_right.2 hNameNotMemDigitPair) (coord_dependsOn_singleton _ _)]
      exact hGammaFixesX k' (by omega)
    · intro Γ T S τ hT hS hRenameRestrict hRenaming
      set Y := rename2 γ (c.X (k + 1)) with hY
      have hGammaFixesXK : rename2 γ (c.X k) = c.X k := hGammaFixesX k (by omega)
      have hTauFixesXK : rename2 τ (c.X k) = c.X k := rename_eq_of_factors_through hRenameRestrict (ChainShiftAndLowerBounds.coord_determinedBy_restriction (hI k hKLtN))
      have form : rename2 (γ * B.g p) (c.X k) = fun ω => c.X k ω + (((p : ℤ) * lift2 Y ω : ℤ) : ZMod (q k)) := by
        rw [RenamingInvariance.rename_mul, hRenameShift]
        funext ω
        have := congrFun hGammaFixesXK ω
        simp only [rename2, Function.comp_apply, shift2] at this ⊢
        rw [this]
        rfl
      have hS' : ∀ ω, |(((p : ℤ) ^ r * S (T ω) : ℤ) : ℝ)| ≤ m := fun ω => by
        refine le_trans ?_ (hS ω)
        have p1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
        push_cast
        rw [pow_succ, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ r),
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (p : ℝ))]
        have := mul_le_mul_of_nonneg_left p1
          (mul_nonneg (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ r) (abs_nonneg ((S (T ω) : ℝ))))
        linarith
      have hIndicatorAtTau := hPreimage3 T S τ hT hS' hRenameRestrict hRenaming
      rw [hSubEqKSucc] at hIndicatorAtTau
      have hYNondegenerate : Uniform2 Y := (FiniteProbability.nondegenerate_coord (hTwoLeQ2 (k + 1)) _).rename2 γ
      have hYRestrictionCondition : determinedBy Y (restrictTo (insert (c.name n) I)) := by
        have hBounds2 : c.name (k + 1) ∈ insert (c.name n) I := by
          rcases Nat.lt_or_ge (k + 1) n with h | h
          · exact Finset.mem_insert_of_mem (hI (k + 1) h)
          · have : k + 1 = n := by omega
            rw [this]
            exact Finset.mem_insert_self _ _
        exact TowerApproximation.determined_by_trans (EquivariantIndependence.determinedBy_rename (ChainShiftAndLowerBounds.coord_determinedBy_restriction hBounds2) γ)
          (ChainShiftAndLowerBounds.rename_restriction_determinedBy_self hGamma9)
      have hIndepYScaledS : Indep Y fun ω => (p : ℤ) ^ r * S (T ω) :=
        Indep.mono hT.symm hYRestrictionCondition (Locality.determined_comp T fun g => (p : ℤ) ^ r * S g)
      have hSAux := shift_wraparound_prob_le hYNondegenerate hIndepYScaledS hS'
      have hQNLeQSucc : (q n : ℝ) ≤ q (k + 1) := by
        rcases Nat.lt_or_ge (k + 1) n with h | h
        · exact_mod_cast (ChainShiftAndLowerBounds.modulus_strictAnti_on_chain2 hIndexJ hq hTwoLeQ2 h le_rfl).le
        · have : k + 1 = n := by omega
          rw [this]
      have hQSuccPos : (0 : ℝ) < q (k + 1) := by exact_mod_cast (by linarith [hTwoLeQ2 (k + 1)] : 0 < q (k + 1))
      have hJPos : (0 : ℝ) < J := by linarith
      have wrap : m / q (k + 1) ≤ J⁻¹ ^ 5 := by
        rw [div_le_iff₀ hQSuccPos, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
        linarith
      refine (TowerApproximation.prob_mono fun ω h => ?_).trans ((TowerApproximation.prob_or_le_add hIndicatorAtTau (hSAux.trans wrap)).trans
        (le_of_eq (by push_cast; ring)))
      by_contra hc
      simp only [not_or, ne_eq, not_not] at hc
      apply h
      rw [form]
      have e1 := hc.1
      have e2 := hc.2
      have lhs : rename2 τ (fun ω => c.X k ω + (((p : ℤ) * lift2 Y ω : ℤ) : ZMod (q k))) ω =
          c.X k ω + (((p : ℤ) * lift2 (rename2 τ Y) ω : ℤ) : ZMod (q k)) := by
        have := congrFun hTauFixesXK ω
        simp only [rename2, Function.comp_apply] at this ⊢
        rw [this]
        rfl
      rw [lhs]
      have hLiftEq16 : lift2 (rename2 τ Y) ω = lift2 Y ω + (p : ℤ) ^ r * S (T ω) := by
        rw [← e2]
        simp only [lift2]
        rw [show rename2 τ Y ω = shift2 Y (fun ω => (p : ℤ) ^ r * S (T ω)) ω from e1]
      simp only [shift2, hLiftEq16]
      push_cast
      ring

theorem approx_prime_shift_of_chain {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} {n : ℕ} {q : ℕ → ℕ}
    [∀ i, NeZero (q i)] (c : ImportedChain n q) {I : Finset CoordSlot} {u : W.M.F} {e m J : ℝ} (hIndexJ : 1 < J)
    (hq : ∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i) (hTwoLeQ2 : ∀ i, 2 ≤ q i) (hI : ∀ i < n, c.name i ∈ I)
    (hnI : c.name n ∉ I) (hu : Invariant2 (restrictTo I) u) (he : ∀ k : Fin n, dist ((c.box k).g p • u) u ≤ e)
    (hm : m * J ^ 5 ≤ q n) (hnLeJ : (n : ℝ) ≤ J) (i : Fin n) (x : _ → ZMod (q i))
    (hx : x ∘ restrictTo (insert (c.name n) I) = c.X i) {a : ℝ≥0} (ha : (a : ℝ) ≤ 2) :
    ApproxPrimeShift (restrictTo (insert (c.name n) I)) x (a • u) (n - i) m J (4 * n * e) := by
  intro Γ T S hT hS
  set Z := restrictTo (insert (c.name n) I) with hDataZ
  have hBounds2 : n - (n - (i : ℕ)) = (i : ℕ) := by omega
  obtain ⟨γ, hGamma9, hGenerated8, -, hPreimage3⟩ := exists_generated_preimage c hIndexJ hq hTwoLeQ2 hI he hm (n - i) (by omega)
  rw [hBounds2] at hPreimage3
  set S' : Γ → ℤ := fun g => S g / (p : ℤ) ^ (n - (i : ℕ))
  have hPowMulQuotientEqS : ∀ ω, (p : ℤ) ^ (n - (i : ℕ)) * S' (T ω) = S (T ω) := fun ω => Int.mul_ediv_cancel' (hS ω).2
  have hZNondegenerate : Uniform2 Z := coordinate_restriction_nondegenerate _
  have hIndepRenameZT : Indep (rename2 γ Z) T := Indep.mono hT.symm (rename_restriction_determinedBy_self hGamma9) (Locality.factors_through_self T)
  obtain ⟨γ₁, hGammaOneZ, hGammaOneT⟩ := Locality.conj_pair (hZNondegenerate.1.pair2 hT.1) ((hZNondegenerate.rename2 γ).1.pair2 hT.1)
    (Locality.same_law_pair_of_indep hT.symm hIndepRenameZT (Locality.same_law_of_nondegenerate hZNondegenerate (hZNondegenerate.rename2 γ)) fun _ => rfl)
  have hIndepXNRestrict : Indep (c.X n) (restrictTo I) :=
    indep_of_disjoint_supports (coord_dependsOn_singleton _ _) (Locality.restrict_dependsOn I) (Finset.disjoint_singleton_left.2 hnI)
  have hIndepPairXNRestrictT : Indep (pair2 (c.X n) (restrictTo I)) T :=
    Indep.mono hT.symm (TowerApproximation.pair_determinedBy_restrict_union (coord_determinedBy_restriction (Finset.mem_insert_self _ _))
      (SupportedStabilizerProjections.pair_index_mutual_dependence (Finset.subset_insert _ _))) (Locality.factors_through_self T)
  have hIndepXNPairTRestrict : Indep (c.X n) (pair2 T (restrictTo I)) :=
    Indep.mono (indep_pair_of_pair_indep hIndepXNRestrict hIndepPairXNRestrictT) (Locality.factors_through_self _)
      fun ω ω' e => Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e)
  obtain ⟨τ, hRenaming, hTauPairEq⟩ := exists_rename_add_independent (f := fun ω => ((S' (T ω) : ℤ) : ZMod (q n)))
    (FiniteProbability.nondegenerate_coord (hTwoLeQ2 n) _) hIndepXNPairTRestrict
    (TowerApproximation.determined_by_trans (Locality.determined_comp T fun g => ((S' g : ℤ) : ZMod (q n)))
      (Locality.fst_factors_through_pair T (restrictTo I)))
  have hTauFixesT : rename2 τ T = T := funext fun ω => congrArg Prod.fst (congrFun hTauPairEq ω)
  have hRenameRestrict : rename2 τ (restrictTo I) = restrictTo I := funext fun ω => congrArg Prod.snd (congrFun hTauPairEq ω)
  have hGammaOneInvFixesT : rename2 γ₁⁻¹ T = T := by
    calc rename2 γ₁⁻¹ T = rename2 γ₁⁻¹ (rename2 γ₁ T) := by rw [hGammaOneT]
      _ = T := inv_rename_cancel γ₁ T
  have h1 : rename2 γ₁ (c.X i) = rename2 γ (c.X i) := by
    rw [← hx]
    show x ∘ rename2 γ₁ Z = x ∘ rename2 γ Z
    rw [hGammaOneZ]
  have hXiNondegenerate : Uniform2 (c.X i) := FiniteProbability.nondegenerate_coord (hTwoLeQ2 i) _
  have hJPos3 : (0 : ℝ) < J := by linarith
  refine ⟨γ₁⁻¹ * τ * γ₁, ⟨?_, ?_⟩, ?_⟩
  · rw [RenamingInvariance.rename_mul, RenamingInvariance.rename_mul, hGammaOneT, hTauFixesT, hGammaOneInvFixesT]
  · have hShiftEqRenameInv : shift2 (c.X i) (S ∘ T) = rename2 γ₁⁻¹ (shift2 (rename2 γ₁ (c.X i)) (S ∘ T)) := by
      calc shift2 (c.X i) (S ∘ T) = shift2 (rename2 γ₁⁻¹ (rename2 γ₁ (c.X i))) (S ∘ rename2 γ₁⁻¹ T) := by rw [inv_rename_cancel, hGammaOneInvFixesT]
        _ = rename2 γ₁⁻¹ (shift2 (rename2 γ₁ (c.X i)) (S ∘ T)) := rfl
    have hMismatchLoc : Loc fun ω => rename2 τ (rename2 γ₁ (c.X i)) ω ≠ shift2 (rename2 γ₁ (c.X i)) (S ∘ T) ω :=
      FiniteProbability.loc_comp_binary ((hXiNondegenerate.rename2 γ₁).rename2 τ).1 ((hXiNondegenerate.rename2 γ₁).1.pair2 hT.1)
        fun a b => a ≠ b.1 + ((S b.2 : ℤ) : ZMod (q i))
    rw [hx, RenamingInvariance.rename_mul, RenamingInvariance.rename_mul, hShiftEqRenameInv]
    rw [show (fun ω => rename2 γ₁⁻¹ (rename2 τ (rename2 γ₁ (c.X i))) ω ≠ rename2 γ₁⁻¹ (shift2 (rename2 γ₁ (c.X i)) (S ∘ T)) ω) =
      rename2 γ₁⁻¹ (fun ω => rename2 τ (rename2 γ₁ (c.X i)) ω ≠ shift2 (rename2 γ₁ (c.X i)) (S ∘ T) ω) from rfl,
      prob_rename γ₁⁻¹ hMismatchLoc, h1]
    have hS' : ∀ ω, |(((p : ℤ) ^ (n - (i : ℕ)) * S' (T ω) : ℤ) : ℝ)| ≤ m := fun ω => by
      rw [hPowMulQuotientEqS]; exact (hS ω).1
    have key := hPreimage3 T S' τ hT hS' hRenameRestrict hRenaming
    rw [show (fun ω => (p : ℤ) ^ (n - (i : ℕ)) * S' (T ω)) = S ∘ T from funext hPowMulQuotientEqS] at key
    refine key.trans ?_
    have hc : ((n - (i : ℕ) : ℕ) : ℝ) ≤ J := (Nat.cast_le.2 (Nat.sub_le _ _)).trans hnLeJ
    calc ((n - (i : ℕ) : ℕ) : ℝ) * J⁻¹ ^ 5 ≤ J * J⁻¹ ^ 5 := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = J⁻¹ ^ 4 := by field_simp
      _ ≤ J⁻¹ ^ 3 := pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hIndexJ.le) (by norm_num)
  · have hFixedByZ2 : Invariant2 Z u := hu.mono (SupportedStabilizerProjections.pair_index_mutual_dependence (Finset.subset_insert _ _))
    have hGammaOneSmulEqGamma : γ₁ • u = γ • u := by
      have := hFixedByZ2 (γ⁻¹ * γ₁) (by rw [RenamingInvariance.rename_mul, hGammaOneZ, inv_rename_cancel])
      rwa [mul_smul, inv_smul_eq_iff] at this
    have hTauFixesU : τ • u = u := hu τ hRenameRestrict
    have e0 : 0 ≤ e := dist_nonneg.trans (he ⟨0, by omega⟩)
    have hd : dist ((γ₁⁻¹ * τ * γ₁) • u) u ≤ 2 * (n * e) := by
      have conj : dist ((γ₁⁻¹ * τ * γ₁) • u) u = dist (τ • γ₁ • u) (γ₁ • u) := by
        rw [mul_smul, mul_smul, ← _root_.dist_smul γ₁, smul_inv_smul]
      rw [conj, hGammaOneSmulEqGamma]
      have t1 : dist (τ • γ • u) (τ • u) = dist (γ • u) u := _root_.dist_smul τ _ _
      have t2 := dist_triangle (τ • γ • u) (τ • u) (γ • u)
      rw [t1, hTauFixesU, dist_comm u] at t2
      have hr : ((n - (i : ℕ) : ℕ) : ℝ) * e ≤ n * e :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.sub_le _ _)) e0
      linarith
    rw [smul_comm _ a u, MetricCone.dist_smul_smul]
    have a0 : (0 : ℝ) ≤ a := a.2
    have hMulENonneg : 0 ≤ (n : ℝ) * e := by positivity
    calc (a : ℝ) * dist ((γ₁⁻¹ * τ * γ₁) • u) u ≤ a * (2 * (n * e)) := mul_le_mul_of_nonneg_left hd a0
      _ ≤ 2 * (2 * (n * e)) := mul_le_mul_of_nonneg_right ha (by positivity)
      _ = 4 * n * e := by ring

theorem lower_scale_pos_and_ratio_le_two {p : ℕ} {η : ℝ} {l : ℝ≥0} (h : PrimeCoordinates.Orthogonal2 p η l) :
    0 < lowerScaleNN η l ∧ ((l / lowerScaleNN η l : ℝ≥0) : ℝ) ≤ 2 := by
  have routing_lower_bound : (2 : ℝ) ≤ l := h.routing_lower_bound
  have hHalfLeLo : (l : ℝ) / 2 ≤ lo η l := by
    rw [lo]
    nlinarith [h.eta_lt_quarter, h.hEtaNonneg3]
  have hLoPos : 0 < lo η l := by linarith
  have coe : ((lowerScaleNN η l : ℝ≥0) : ℝ) = lo η l := Real.coe_toNNReal _ hLoPos.le
  refine ⟨by rw [← NNReal.coe_pos, coe]; exact hLoPos, ?_⟩
  rw [NNReal.coe_div, coe, div_le_iff₀ hLoPos]
  linarith

theorem lower_of_chain_transfer {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {n : ℕ} {l : ℝ≥0} {η δ : ℝ}
    {D : WeightedSupportSystem W} (L : OrderedLevels D η l) {q : ℕ → ℕ} [∀ i, NeZero (q i)] (c : ImportedChain n q) {I : Finset CoordSlot}
    {u : W.M.F} (growthLabelVertex : PrimeCoordinates.Orthogonal2 p η l) (hI : ∀ i < n, c.name i ∈ I) (hu : Invariant2 (restrictTo I) u)
    (hA : RationalPairAbove L c I δ u) (hIndependentSumSplit : IndependentSumSplit) (i : Fin n) (x : _ → ZMod (q i))
    (hx : x ∘ restrictTo (insert (c.name n) I) = c.X i) :
    Lower (restrictTo (insert (c.name n) I)) x ((l / lowerScaleNN η l) • u) (fun E => l • L.G (n - i) E) (2 * δ) := by
  set Z := restrictTo (insert (c.name n) I) with hDataZ
  have hFixedByZ2 : Invariant2 Z u := hu.mono (SupportedStabilizerProjections.pair_index_mutual_dependence (Finset.subset_insert _ _))
  obtain ⟨E', hENondegenerate2, hEIndep⟩ := exists_nondegenerate_indep (Fin n → ZMod (p ^ n)) (coordinate_restriction_nondegenerate (insert (c.name n) I)).1
  let xs : (SampleDomain → Fin n → ZMod (p ^ n)) → Fin n → W.M.F :=
    fun E k => lowerScaleNN η l • (L.G (n - k)).up n fun ω => E ω k
  have comp : ∀ {E : SampleDomain → Fin n → ZMod (p ^ n)}, Uniform2 E → ∀ k, Uniform2 fun ω => E ω k :=
    fun {E} hE k => ((nondegenerate_family_iff (E := fun k ω => E ω k)).1 hE).1 k
  have hxs : ∀ {E : SampleDomain → Fin n → ZMod (p ^ n)}, Uniform2 E → ∀ k, InFixedPolar (xs E k) ∧ Invariant2 (fun ω => E ω k) (xs E k) :=
    fun {E} hE k => ⟨((L.good _).symmetric2.outputNode _ (RowInterpolation.nondegenerate_reduce (Nat.sub_le _ _) (comp hE k))).smul _,
      fixed_smul (((L.good (n - k)).symmetric2.eqv.perm_apply_eq_of_fixes_torsion (RowInterpolation.nondegenerate_reduce (Nat.sub_le _ _) (comp hE k))).mono
        (Locality.determined_comp (fun ω => E ω k) (reduce2 p (n - k)))) _⟩
  have hFixedProjectionEqU : stabilizerProj Z u = u := CompleteCATZeroSpace.proj_eq_self ((stabilizer_fixed_closed_subcone Z).1.closed_convex_nonempty (stabilizer_fixed_closed_subcone Z).2) hFixedByZ2
  have proj : ∀ {E : SampleDomain → Fin n → ZMod (p ^ n)}, Uniform2 E → Indep E Z →
      stabilizerProj (pair2 (fun ω => E ω i) Z) (scaledLevelSum L n E ⊞₂ u) = xs E i ⊞₂ u := by
    intro E hE pivotIndex
    have hNondegFamily := ((nondegenerate_family_iff (E := fun k ω => E ω k)).1 hE).2
    have peel : scaledLevelSum L n E = xs E i ⊞₂ coneSum (Finset.univ.erase i) (xs E) :=
      hIndependentSumSplit hNondegFamily (hxs hE) (Finset.mem_univ i)
    obtain ⟨𝒦, hKSpec, hmem, hN⟩ := exists_flatSubcone_of_indep hNondegFamily (hxs hE)
    have outputNode : InFixedPolar (coneSum (Finset.univ.erase i) (xs E)) :=
      hN _ (IsBoxCone.coneSum ⟨hKSpec.zero, hKSpec.smul, hKSpec.box⟩ fun k _ => hmem k)
    have hNondegRest : Invariant2 (fun ω (β : {β // β ≠ i}) => E ω β) (coneSum (Finset.univ.erase i) (xs E)) :=
      IsBoxCone.coneSum (stabilizer_fixed_closed_subcone _).1 fun k hk =>
        (hxs hE k).2.mono fun ω ω' e => congrFun e ⟨k, (Finset.mem_erase.1 hk).1⟩
    have hNondegAt := WeightedDigitApproximation.indep_pair_of_pair_indep (E := fun k ω => E ω k) hE i
    have hIndepPair : Indep (pair2 (fun ω => E ω i) fun ω (β : {β // β ≠ i}) => E ω β) Z :=
      Indep.mono pivotIndex (fun ω ω' e => by
        show (E ω i, fun β : {β // β ≠ i} => E ω β) = (E ω' i, fun β : {β // β ≠ i} => E ω' β)
        rw [e]) (Locality.factors_through_self Z)
    rw [peel, proj_pair_box_of_indep hNondegAt hIndepPair (Locality.factors_through_self Z) (hxs hE i).1 (hxs hE i).2 outputNode hNondegRest hFixedByZ2,
      hFixedProjectionEqU]
  have hDetLifts : determinedBy (fun ω (k : Fin n) => project2 (p ^ n) (lift2 (c.X k)) ω) Z := fun ω ω' e => funext fun k => by
    have hk : c.X k ω = c.X k ω' := coord_determinedBy_restriction (Finset.mem_insert_of_mem (hI k k.2)) ω ω' e
    simp only [project2, lift2]
    rw [hk]
  obtain ⟨hF₀, hFShift⟩ := TowerApproximation.shift hENondegenerate2 hEIndep hDetLifts
  have hF : Uniform2 fun ω (k : Fin n) => E' ω k + project2 (p ^ n) (lift2 (c.X k)) ω := hF₀
  have hIndepShifted : Indep (fun ω (k : Fin n) => E' ω k + project2 (p ^ n) (lift2 (c.X k)) ω) Z := hFShift
  have hDetLiftI : determinedBy (fun ω => project2 (p ^ n) (lift2 (c.X i)) ω) Z := fun ω ω' e => congrFun (hDetLifts ω ω' e) i
  have congr : ∀ w : W.M.F, stabilizerProj (pair2 (fun ω => E' ω i + project2 (p ^ n) (lift2 (c.X i)) ω) Z) w =
      stabilizerProj (pair2 (fun ω => E' ω i) Z) w := fun w => stabilizer_proj_eq_of_mutual_dep
    (fun ω ω' e => by
      have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      simp only at e1 e2
      have hLiftEq16 := hDetLiftI ω ω' e2
      simp only at hLiftEq16
      exact Prod.ext (show E' ω i + project2 (p ^ n) (lift2 (c.X i)) ω = E' ω' i + project2 (p ^ n) (lift2 (c.X i)) ω' by
        rw [e1, hLiftEq16]) e2)
    (fun ω ω' e => by
      have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      simp only at e1 e2
      have hLiftEq16 := hDetLiftI ω ω' e2
      simp only at hLiftEq16
      rw [hLiftEq16] at e1
      exact Prod.ext (add_right_cancel e1) e2) w
  have above := hA E' hENondegenerate2 (Indep.mono hEIndep (Locality.factors_through_self _) (SupportedStabilizerProjections.pair_index_mutual_dependence (Finset.subset_insert _ _)))
  have key : dist (xs (fun ω k => E' ω k + project2 (p ^ n) (lift2 (c.X k)) ω) i ⊞₂ u) (xs E' i ⊞₂ u) ≤ δ := by
    rw [← proj hF hIndepShifted, ← proj hENondegenerate2 hEIndep, congr]
    exact (dist_proj_le2 _ _ _).trans above
  set E₀ : SampleDomain → ZMod (p ^ (n - i)) := reduce2 p (n - i) ∘ fun ω => E' ω i with hCompEq8
  have hCompEq : (reduce2 p (n - i) ∘ fun ω => E' ω i + project2 (p ^ n) (lift2 (c.X i)) ω) =
      fun ω => E₀ ω + (((x (Z ω)).val : ℕ) : ZMod (p ^ (n - i))) := by
    funext ω
    have hXZ : x (Z ω) = c.X i ω := congrFun hx ω
    simp only [Function.comp_apply, hCompEq8, hXZ, project2, lift2, Int.cast_natCast]
    rw [reduce_add (Nat.sub_le _ _), RowInterpolation.reduce_nat_cast (Nat.sub_le _ _)]
  obtain ⟨errZero, hEZero2⟩ := lower_scale_pos_and_ratio_le_two growthLabelVertex
  have hENondegenerate : Uniform2 E₀ := RowInterpolation.nondegenerate_reduce (Nat.sub_le _ _) (comp hENondegenerate2 i)
  have hIndepEZero : Indep E₀ Z :=
    Indep.mono hEIndep (fun ω ω' e => by simp only [hCompEq8, Function.comp_apply, e]) (Locality.factors_through_self Z)
  refine approx_shift_of_one_input (eqv_smul (L.good _).symmetric2.eqv l) (fixed_smul hFixedByZ2 _) hENondegenerate hIndepEZero ?_
  have scale : ∀ y : W.M.F, l • y ⊞₂ (l / lowerScaleNN η l) • u = (l / lowerScaleNN η l) • (lowerScaleNN η l • y ⊞₂ u) := fun y => by
    rw [smul_box, smul_smul, div_mul_cancel₀ _ errZero.ne']
  have d0 : 0 ≤ δ := dist_nonneg.trans key
  rw [scale, scale, MetricCone.dist_smul_smul]
  have hDistBound : dist (lowerScaleNN η l • L.G (n - i) (fun ω => E₀ ω + (((x (Z ω)).val : ℕ) : ZMod (p ^ (n - i)))) ⊞₂ u)
      (lowerScaleNN η l • L.G (n - i) E₀ ⊞₂ u) ≤ δ := by
    rw [← hCompEq]
    exact key
  calc ((l / lowerScaleNN η l : ℝ≥0) : ℝ) * _ ≤ ((l / lowerScaleNN η l : ℝ≥0) : ℝ) * δ := mul_le_mul_of_nonneg_left hDistBound (by positivity)
    _ ≤ 2 * δ := mul_le_mul_of_nonneg_right hEZero2 d0

end ChainShiftAndLowerBounds

theorem initial_box_comparison (hIndependentSumSplit : IndependentSumSplit) : ChainShiftAndLowerBounds := by
  intro p _ _ W _ n l θ R t J m η δ e D L q _ c I u hnum growthLabelVertex hq hTwoLeQ2 hI hnI hu hA he hm hnLeJ i x hx
  have hIndexJ : 1 < J := by nlinarith [hnum.partitionEntropy.2.1, hnum.partitionEntropy.2.2]
  exact ⟨ChainShiftAndLowerBounds.approx_prime_shift_of_chain c hIndexJ hq hTwoLeQ2 hI hnI hu he hm hnLeJ i x hx (ChainShiftAndLowerBounds.lower_scale_pos_and_ratio_le_two growthLabelVertex).2,
    ChainShiftAndLowerBounds.lower_of_chain_transfer L c growthLabelVertex hI hu hA hIndependentSumSplit i x hx⟩

end ArithmeticCore.E.PreliminaryApproximation
