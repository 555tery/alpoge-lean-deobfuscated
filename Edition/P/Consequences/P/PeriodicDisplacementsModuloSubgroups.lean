/- Reading edition
Combines periodicity modulo invariant subgroups with a polynomial Bézout identity to
control integer multiples and develops corresponding arithmetic action properties.
-/

module
public import P.Consequences.S.SpecialisationLocusInterface
public import P.Consequences.L.LogCotangentIntermediateStatements

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.torsionCosetAssembly
open MvPolynomial

section Endomorphism
variable {W : Type} [AddCommGroup W] (H : AddSubgroup W) {g : Module.End ℤ W}

theorem pow_apply_mem_of_stable (hg : ∀ h ∈ H, g h ∈ H) (n : ℕ) {h : W} (hh : h ∈ H) : (g ^ n) h ∈ H := by
  induction n with
  | zero => simpa using hh
  | succ n ih => rw [pow_succ', Module.End.mul_apply]; exact hg _ ih

theorem aeval_apply_mem_of_stable (hg : ∀ h ∈ H, g h ∈ H) (p : Polynomial ℤ) {h : W} (hh : h ∈ H) :
    Polynomial.aeval g p h ∈ H := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, LinearMap.add_apply]; exact H.add_mem hp hq
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply]
    exact H.zsmul_mem (pow_apply_mem_of_stable H hg n hh) a

theorem pow_apply_of_fixed {x : W} (h : g x = x) (n : ℕ) : (g ^ n) x = x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, Module.End.mul_apply, h, ih]

theorem pow_displacement_sub_sum_mem (hg : ∀ h ∈ H, g h ∈ H) {x c : W} (hx : g x - x - c ∈ H) (N : ℕ) :
    (g ^ N) x - x - ∑ i ∈ Finset.range N, (g ^ i) c ∈ H := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : (g ^ (N + 1)) x - x - ∑ i ∈ Finset.range (N + 1), (g ^ i) c =
        (g ^ N) (g x - x - c) + ((g ^ N) x - x - ∑ i ∈ Finset.range N, (g ^ i) c) := by
      rw [Finset.sum_range_succ, pow_succ, Module.End.mul_apply, map_sub, map_sub]
      abel
    rw [e]
    exact H.add_mem (pow_apply_mem_of_stable H hg N hx) ih

theorem pow_sub_mem_of_periodic_witness (hg : ∀ h ∈ H, g h ∈ H) {x x₀ c : W} (hx : g x - x - c ∈ H) (hx₀ : g x₀ - x₀ - c ∈ H)
    {N : ℕ} (hN : (g ^ N) x₀ = x₀) : (g ^ N) x - x ∈ H := by
  convert H.sub_mem (pow_displacement_sub_sum_mem H hg hx N) (pow_displacement_sub_sum_mem H hg hx₀ N) using 1
  rw [hN]
  abel

theorem pow_mul_sub_mem (hg : ∀ h ∈ H, g h ∈ H) {x : W} {M : ℕ} (hx : (g ^ M) x - x ∈ H) (k : ℕ) :
    (g ^ (M * k)) x - x ∈ H := by
  have h := pow_displacement_sub_sum_mem H (fun h hh => pow_apply_mem_of_stable H hg M hh) (x := x) (c := 0) (by simpa using hx) k
  simpa [← pow_mul] using h

theorem zsmul_mem_of_polynomial_bezout (hg : ∀ h ∈ H, g h ∈ H) {Φ a b : Polynomial ℤ} {M : ℕ} {R : ℤ}
    (hab : a * Φ + b * (Polynomial.X ^ M - 1) = Polynomial.C R) {u : W} (h₁ : Polynomial.aeval g Φ u ∈ H)
    (h₂ : (g ^ M) u - u ∈ H) : R • u ∈ H := by
  have e := congrArg (fun p => Polynomial.aeval g p u) hab
  simp only [map_add, map_mul, map_sub, map_pow, map_one, Polynomial.aeval_X, Polynomial.aeval_C,
    LinearMap.add_apply, Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply,
    Module.algebraMap_end_apply] at e
  rw [← e]
  exact H.add_mem (aeval_apply_mem_of_stable H hg a h₁) (by rw [← map_sub]; exact aeval_apply_mem_of_stable H hg b h₂)

end Endomorphism

variable (S : ProductCompatibility)

theorem nonempty_of_density {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
    {P : S.G.RationalPoint2 K} {A : Set (S.G.RationalPoint2 S.E)} (h : S.isDenseSpecialisationSet P A) : A.Nonempty := by
  by_contra hA
  rw [Set.not_nonempty_iff_eq_empty] at hA
  obtain ⟨o, -, ho⟩ := (importedLogForms.RationalPoint2.has_rep P).has_open_chart
  apply ho
  have := h.2 (X o) 1 (isHomogeneous_X _ _) (by simp [hA])
  simpa using this

theorem arithmetic_action_inv_apply (τ : S.E ≃ₐ[S.k] S.E) (p : S.G.RationalPoint2 S.E) : S.act2 τ⁻¹ (S.act2 τ p) = p := by
  rw [← Module.End.mul_apply, ← S.arithmeticAction_mul_apply, inv_mul_cancel, S.arithmeticAction_one_apply, Module.End.one_apply]

theorem integral_iff_exists_normalized_coords (O : ValuationSubring S.E) (a : S.G.RationalPoint2 S.E) :
    S.Integral O a ↔ ∃ x, a.Has2 x ∧ ∃ o, S.ω.Λ o = ∅ ∧ x o ≠ 0 ∧ ∀ l, x l / x o ∈ O := by
  constructor
  · rintro ⟨x, hx, hXIntegral, o, ho, hWitness⟩
    have hxo : x o ≠ 0 := fun h => by simp [h] at hWitness
    refine ⟨x, hx, o, ho, hxo, fun l => (O.valuation_le_one_iff _).1 ?_⟩
    rw [map_div₀, hWitness, div_one]
    exact (O.valuation_le_one_iff _).2 (hXIntegral l)
  · rintro ⟨x, hx, o, ho, hxo, hr⟩
    refine ⟨(x o)⁻¹ • x, hx.smul (inv_ne_zero hxo), fun l => ?_, o, ho, ?_⟩
    · rw [Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul]; exact hr l
    · rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hxo, map_one]

theorem arithmeticAction_mem_stabilizer {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
    (P : S.G.RationalPoint2 K) (Γ : Subgroup (S.E ≃ₐ[S.k] S.E)) (hΓ : ∀ τ ∈ Γ, ∀ p, p ∈ S.specialisations P ↔
        S.act2 τ p ∈ S.specialisations P)
    {τ : S.E ≃ₐ[S.k] S.E} (hτ : τ ∈ Γ) {b : S.G.RationalPoint2 S.E} (hb : b ∈ S.specialisationStabilizer P) :
    S.act2 τ b ∈ S.specialisationStabilizer P := by
  rw [S.mem_stabilizer_iff2] at hb ⊢
  intro p hp
  have h1 : S.act2 τ (S.act2 τ⁻¹ p) = p := by
    rw [← Module.End.mul_apply, ← S.arithmeticAction_mul_apply, mul_inv_cancel, S.arithmeticAction_one_apply, Module.End.one_apply]
  have h2 := hb _ ((hΓ τ⁻¹ (inv_mem hτ) p).1 hp)
  rw [← h1, ← map_add]
  exact (hΓ τ hτ _).1 h2

end torsionCosetAssembly

open torsionCosetAssembly in
theorem assemble_periodic_displacement_bounds : torsionCosetAssembly := by
  intro hCE hSC hStandard hStandardAux2 hGE hRG hEval6 hDAux8 hcSpec2 S K _ _ _ _ P hSetup13 hgen Γ₀ hGammaZero3 hDense2 c hc c' hc'
  classical
  obtain ⟨hclosed, -⟩ := hSC S K P hgen
  obtain ⟨S₀, hSZero⟩ := hCE S (S.specialisationStabilizer P) hclosed
  obtain ⟨n₀, hn₀, hSmulMem9⟩ := hSZero.exists_smul_mem_of_finiteIndex
  obtain ⟨hSubgroupClosed, -, hSubgroupProp2, -⟩ := hSZero
  obtain ⟨F₁, hF₁, hFieldSpec9, hStandardTransfer2⟩ := hStandard S K P
  obtain ⟨F₂, hF₂, hFieldAux17⟩ := hDAux8 S K P hgen
  haveI := hF₁; haveI := hF₂
  obtain ⟨F, A, Φ, hF0SubF, hF, hA, hFactor13, hΦ, σ, hσ, hτ⟩ :=
    hEval6 S K P hSetup13 hgen Γ₀ hGammaZero3 hDense2 (F₁ ⊔ F₂) inferInstance
  have hFixOne : F.fixingSubgroup ≤ F₁.fixingSubgroup :=
    IntermediateField.fixingSubgroup_le (le_sup_left.trans hF0SubF)
  have hFixTwo : F.fixingSubgroup ≤ F₂.fixingSubgroup :=
    IntermediateField.fixingSubgroup_le (le_sup_right.trans hF0SubF)
  have hMapLe2 : ∀ h ∈ S.specialisationStabilizer P, S.act2 σ h ∈ S.specialisationStabilizer P := fun h hh =>
    arithmeticAction_mem_stabilizer S P F₁.fixingSubgroup hFieldSpec9 (hFixOne hσ) hh
  have hPhiNeZero : Φ ≠ 0 := by
    rintro rfl
    obtain ⟨a, b, R, hR, h⟩ := hΦ 1 one_ne_zero
    have h1 := congrArg (Polynomial.eval 1) h
    have h2 : (0 : ℤ) = R := by simpa using h1
    exact hR h2.symm
  have hper : ∀ B ⊆ A, S.isDenseSpecialisationSet P B → ∃ M : ℕ, M ≠ 0 ∧ ∃ B' ⊆ B, S.isDenseSpecialisationSet P B' ∧
      ∀ t ∈ B', (S.act2 σ ^ M) t - t ∈ S.specialisationStabilizer P := by
    intro B hBA hB
    have hrel : ∀ t ∈ B, Polynomial.aeval (S.act2 σ) (Φ * (Polynomial.X - Polynomial.C 1)) t ∈ S.specialisationStabilizer P := by
      intro t ht
      have e : Polynomial.aeval (S.act2 σ) (Polynomial.X - Polynomial.C 1 : Polynomial ℤ) t = S.act2 σ t - t := by simp
      rw [map_mul, Module.End.mul_apply, e]
      exact ((hτ σ hσ).2 t (hBA ht)).2
    obtain ⟨j, c₀, hj, hB'⟩ := hFieldAux17 σ (hFixTwo hσ) _ (mul_ne_zero hPhiNeZero (Polynomial.X_sub_C_ne_zero 1)) B hB hrel
    obtain ⟨t₀, ht₀⟩ := nonempty_of_density S hB'
    obtain ⟨N, hN, hPeriodicPower⟩ := S.exists_periodic_power σ t₀
    refine ⟨j * N, mul_ne_zero hj hN, _, fun t ht => ht.1, hB', fun t ht => ?_⟩
    have hGMul : ∀ h ∈ S.specialisationStabilizer P, (S.act2 σ ^ j) h ∈ S.specialisationStabilizer P :=
        fun h hh => pow_apply_mem_of_stable _ hMapLe2 j hh
    have hfix : ((S.act2 σ ^ j) ^ N) t₀ = t₀ := by
      rw [← pow_mul, mul_comm, pow_mul]
      exact pow_apply_of_fixed hPeriodicPower j
    rw [pow_mul]
    exact pow_sub_mem_of_periodic_witness _ hGMul ht.2 ht₀.2 hfix
  have hTorsion2 : ∀ t ∈ A, ∃ n : ℕ, n ≠ 0 ∧ ∀ τ ∈ F.fixingSubgroup, n • (S.act2 τ t - t) = 0 := by
    intro t ht
    obtain ⟨n, hn, hnt⟩ := hFactor13 t ht
    refine ⟨n, hn, fun τ hτ' => ?_⟩
    rw [smul_sub, ← map_nsmul, (hτ τ hτ').1 _ hnt, sub_self]
  let ord : (S.E ≃ₐ[S.k] S.E) → S.G.RationalPoint2 S.E → ℕ := fun τ t =>
    addOrderOf (QuotientAddGroup.mk (s := S.specialisationStabilizer P) (S.act2 τ t - t))
  have hOrdBounded : ∀ t ∈ A, ∃ n : ℕ, ∀ τ ∈ F.fixingSubgroup, 0 < ord τ t ∧ ord τ t ≤ n := by
    intro t ht
    obtain ⟨n, hn, h⟩ := hTorsion2 t ht
    refine ⟨n, fun τ hτ' => ?_⟩
    have hz : n • (QuotientAddGroup.mk (s := S.specialisationStabilizer P) (S.act2 τ t - t)) = 0 := by
      rw [← QuotientAddGroup.mk_nsmul, h τ hτ', QuotientAddGroup.mk_zero]
    exact ⟨IsOfFinAddOrder.addOrderOf_pos (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, Nat.pos_of_ne_zero hn, hz⟩),
      addOrderOf_le_of_nsmul_eq_zero (Nat.pos_of_ne_zero hn) hz⟩
  have hmax : ∀ t ∈ A, ∃ τ ∈ F.fixingSubgroup, ∀ τ' ∈ F.fixingSubgroup, ord τ' t ≤ ord τ t := by
    intro t ht
    obtain ⟨n, hn⟩ := hOrdBounded t ht
    let V : Set ℕ := {m | ∃ τ ∈ F.fixingSubgroup, ord τ t = m}
    have hNonzero : V.Nonempty := ⟨_, 1, one_mem _, rfl⟩
    have hbdd : BddAbove V := ⟨n, by rintro _ ⟨τ, hτ', rfl⟩; exact (hn τ hτ').2⟩
    obtain ⟨τ, hτ', heq⟩ := Nat.sSup_mem hNonzero hbdd
    exact ⟨τ, hτ', fun τ' hTauAux17 => heq ▸ le_csSup hbdd ⟨τ', hTauAux17, rfl⟩⟩
  choose! evalMap4 hEvalFix2 hOrdLe3 using hmax
  obtain ⟨M₁, hM₁, A₁, hAOneBound, hA₁, hPeriodicOne⟩ := hper A subset_rfl hA
  let A' : Set (S.G.RationalPoint2 S.E) := (fun t => S.act2 (evalMap4 t) t) '' A₁
  have hSubset21 : A' ⊆ A := by
    rintro _ ⟨t, ht, rfl⟩
    exact ((hτ _ (hEvalFix2 t (hAOneBound ht))).2 t (hAOneBound ht)).1
  have hA' : S.isDenseSpecialisationSet P A' :=
    ⟨hSubset21.trans hA.1, hStandardTransfer2 A₁ A' hA₁.2 fun p hp => ⟨evalMap4 p, hFixOne (hEvalFix2 p (hAOneBound hp)), p, hp, rfl⟩⟩
  obtain ⟨M₂, hM₂, A₂, hATwoSubset, hA₂, hPeriodicTwo⟩ := hper A' hSubset21 hA'
  let A₃ : Set (S.G.RationalPoint2 S.E) := {t ∈ A₁ | S.act2 (evalMap4 t) t ∈ A₂}
  have hAThree2 : S.isDenseSpecialisationSet P A₃ := by
    refine ⟨fun t ht => hA.1 (hAOneBound ht.1), hStandardTransfer2 A₂ A₃ hA₂.2 fun p hp => ?_⟩
    obtain ⟨s, hs, rfl⟩ := hATwoSubset hp
    refine ⟨(evalMap4 s)⁻¹, hFixOne (inv_mem (hEvalFix2 s (hAOneBound hs))), ?_⟩
    rw [arithmetic_action_inv_apply]
    exact ⟨hs, hp⟩
  obtain ⟨a, b, R, hR, hab⟩ := hΦ (M₁ * M₂) (mul_ne_zero hM₁ hM₂)
  have hEachNondegenerate : ∀ t ∈ A₃, R • (S.act2 (evalMap4 t) t - t) ∈ S.specialisationStabilizer P := by
    intro t ht
    have htA := hAOneBound ht.1
    refine zsmul_mem_of_polynomial_bezout _ hMapLe2 hab ((hτ _ (hEvalFix2 t htA)).2 t htA).2 ?_
    have h1 := pow_mul_sub_mem _ hMapLe2 (hPeriodicOne t ht.1) M₂
    have h2 := pow_mul_sub_mem _ hMapLe2 (hPeriodicTwo _ ht.2) M₁
    rw [mul_comm M₂] at h2
    rw [map_sub]
    convert (S.specialisationStabilizer P).sub_mem h2 h1 using 1
    abel
  have hFactor2 : ∀ t ∈ A₃, ∀ τ ∈ F.fixingSubgroup, R.natAbs.factorial • (S.act2 τ t - t) ∈ S.specialisationStabilizer P := by
    intro t ht τ hτ'
    have htA := hAOneBound ht.1
    have hdvd : ord (evalMap4 t) t ∣ R.natAbs := by
      refine Int.natCast_dvd.1 (addOrderOf_dvd_iff_zsmul_eq_zero.2 ?_)
      rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq_zero_iff]
      exact hEachNondegenerate t ht
    have hle := (hOrdLe3 t htA τ hτ').trans (Nat.le_of_dvd (Int.natAbs_pos.2 hR) hdvd)
    obtain ⟨n, hn⟩ := hOrdBounded t htA
    have h := addOrderOf_dvd_iff_nsmul_eq_zero.1 (Nat.dvd_factorial (hn τ hτ').1 hle)
    rwa [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at h
  obtain ⟨T₃, hT₃⟩ := hGE S
  obtain ⟨tFiltered, hPreserved⟩ := hSetup13
  obtain ⟨g, hg⟩ := hGammaZero3
  choose mem_family hBlockInv using fun γ : S.G.RationalPoint2 S.E => (importedLogForms.RationalPoint2.has_rep γ).has_open_chart
  let T : Finset S.E := T₃ ∪ tFiltered.image (algebraMap S.k S.E) ∪
    g.biUnion fun γ => Finset.univ.image fun l => γ.1.rep l / γ.1.rep (mem_family γ)
  have hint : ∀ O : ValuationSubring S.E, (∀ t ∈ T, t ∈ O) → ∀ x : S.G.RationalPoint2 S.E,
      (∃ n : ℕ, n ≠ 0 ∧ n • x ∈ Γ₀) → ∀ m : ℕ, S.Integral O (m • x) := by
    intro O hTMem9 x hx m
    have hTThreeMem : ∀ t ∈ T₃, t ∈ O := fun t ht => hTMem9 t (Finset.mem_union_left _ (Finset.mem_union_left _ ht))
    have hT₄ : ∀ t ∈ tFiltered, algebraMap S.k S.E t ∈ O := fun t ht =>
      hTMem9 _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht)))
    have hRatioMem4 : ∀ γ ∈ g, ∀ l, γ.1.rep l / γ.1.rep (mem_family γ) ∈ O := fun γ hγ l =>
      hTMem9 _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨γ, hγ, Finset.mem_image.2 ⟨l, Finset.mem_univ _, rfl⟩⟩))
    obtain ⟨H, -, hH, -, -⟩ := hRG S O (hT₃ O hTThreeMem)
    have hGenMem10 : ∀ γ ∈ (g : Set (S.G.RationalPoint2 S.E)), γ ∈ H := fun γ hγ =>
      (hH γ).2 ((integral_iff_exists_normalized_coords S O γ).2 ⟨_, importedLogForms.RationalPoint2.has_rep γ,
          mem_family γ, (hBlockInv γ).1, (hBlockInv γ).2, hRatioMem4 γ hγ⟩)
    have hSubEq4 : Γ₀ ≤ H := by rw [← hg]; exact (AddSubgroup.closure_le H).2 hGenMem10
    obtain ⟨n, hn, hnx⟩ := hx
    obtain ⟨y, hy, o, ho, hyo, hyr⟩ := (integral_iff_exists_normalized_coords S O _).1 ((hH _).1 (hSubEq4 hnx))
    have hIntegral : S.Integral O x := (integral_iff_exists_normalized_coords S O x).2 ⟨_, importedLogForms.RationalPoint2.has_rep x,
      hPreserved S.E O hT₄ n x _ y hn (importedLogForms.RationalPoint2.has_rep x) hy ⟨o, ho, hyo, hyr⟩⟩
    exact (hH _).1 (H.nsmul_mem ((hH x).2 hIntegral) m)
  have hR' : n₀ * R.natAbs.factorial ≠ 0 := mul_ne_zero hn₀ (Nat.factorial_ne_zero _)
  have hTarget5 : S.UsesStepsOf P P := by
    refine hcSpec2 _ hR' S K P hgen S₀ hSubgroupClosed hSubgroupProp2 F hF T A₃ hAThree2 fun x hx => ⟨fun τ hτ' => ?_, fun O hO =>
      hint O hO x (hFactor13 x (hAOneBound hx.1)) _⟩
    rw [map_nsmul, ← smul_sub, mul_smul]
    exact hSmulMem9 _ (hFactor2 x hx τ hτ')
  exact hStandardAux2 S K K P P hgen hTarget5 c hc c' hc'

end ArithmeticResults.LogCotangent2
