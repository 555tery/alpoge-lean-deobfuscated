/- Reading edition
Combines quotient torsion arguments, finite coset bounds and the behavior of integral
points and translation stabilizers under arithmetic automorphisms.
-/

module
public import P.Consequences.S.SpecialisationLocusInterface
public import P.Consequences.L.LogCotangentIntermediateStatements

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.kernelFrobeniusAssembly
open MvPolynomial

theorem finite_coset_cover_of_nsmul_mem {A : Type} [AddCommGroup A] {H H₀ : AddSubgroup A} (h₀ : H₀ ≤ H)
    (hfi : (H₀.addSubgroupOf H).FiniteIndex) (hDivisible5 : isDivisibleSubgroup H₀) {N : ℕ} (hN : N ≠ 0)
    (hfin : {x : A | N • x = 0}.Finite) : ∃ U : Set A, U.Finite ∧ ∀ x, N • x ∈ H → ∃ u ∈ U, x - u ∈ H := by
  classical
  haveI : Finite (H ⧸ H₀.addSubgroupOf H) := AddSubgroup.finite_quotient_of_finiteIndex
  refine ⟨⋃ r ∈ Set.range fun q : H ⧸ H₀.addSubgroupOf H => ((q.out : H) : A), {x | N • x = r}, ?_, ?_⟩
  · refine (Set.finite_range _).biUnion fun r _ => ?_
    by_cases hr : ∃ x₀, N • x₀ = r
    · obtain ⟨x₀, rfl⟩ := hr
      refine (hfin.image (x₀ + ·)).subset fun x hx => ⟨x - x₀, ?_, by abel⟩
      simp only [Set.mem_setOf_eq] at hx ⊢
      rw [smul_sub, hx, sub_self]
    · exact Set.finite_empty.subset fun x hx => hr ⟨x, hx⟩
  · intro x hx
    have hq : -((QuotientAddGroup.mk (⟨N • x, hx⟩ : H) : H ⧸ H₀.addSubgroupOf H).out) + ⟨N • x, hx⟩ ∈
        H₀.addSubgroupOf H := (QuotientAddGroup.eq).1 (QuotientAddGroup.out_eq' _)
    rw [AddSubgroup.mem_addSubgroupOf] at hq
    obtain ⟨h', hh', hN'⟩ := hDivisible5 N hN _ hq
    refine ⟨x - h', Set.mem_biUnion
      (Set.mem_range_self (QuotientAddGroup.mk (⟨N • x, hx⟩ : H) : H ⧸ H₀.addSubgroupOf H)) ?_, by simpa using h₀ hh'⟩
    simp only [Set.mem_setOf_eq]
    rw [smul_sub, hN']
    push_cast
    abel

theorem valuation_natCast_eq_one_of_not_dvd {E : Type} [Field E] (O : ValuationSubring E) {p m : ℕ} (hp : p.Prime)
    (hpLt2 : O.valuation (p : E) < 1) (hm : ¬ p ∣ m) : O.valuation (m : E) = 1 := by
  have hle : ∀ n : ℤ, O.valuation (n : E) ≤ 1 := fun n => (O.valuation_le_one_iff _).2 (intCast_mem O n)
  refine le_antisymm ((O.valuation_le_one_iff _).2 (natCast_mem O m)) (not_lt.1 fun hlt => ?_)
  have h1 : ((p : ℤ) * Nat.gcdA p m + m * Nat.gcdB p m : ℤ) = 1 := by
    rw [← Nat.gcd_eq_gcd_ab, (hp.coprime_iff_not_dvd.2 hm).gcd_eq_one, Nat.cast_one]
  have h2 : ((p : E) * (Nat.gcdA p m : E) + (m : E) * (Nat.gcdB p m : E)) = 1 := by
    have := congrArg (Int.cast : ℤ → E) h1
    push_cast at this
    exact this
  have : O.valuation (1 : E) < 1 := by
    rw [← h2]
    apply Valuation.map_add_lt
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' (hle _)) hpLt2
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' (hle _)) hlt
  simp at this

theorem exists_prime_displacement_mod {A : Type} [AddCommGroup A] (hB : primePowerOrderDescent) (H : AddSubgroup A)
    (τ : Module.End ℤ A) (hτ : ∀ b ∈ H, τ b ∈ H) {p : ℕ} (hp : p.Prime) (h2 : ∀ x, p ^ 2 • x ∈ H → τ x - x ∈ H)
    {t : A} {e : ℕ} (he : p ^ e • (τ t - t) ∈ H) (ht : τ t - t ∉ H) :
    ∃ j : ℕ, (τ ^ j) t - t ∉ H ∧ p • ((τ ^ j) t - t) ∈ H := by
  let τ' : Module.End ℤ (A ⧸ H) := (QuotientAddGroup.map H H τ.toAddMonoidHom fun b hb => hτ b hb).toIntLinearMap
  have hAuxBound6 : ∀ x, τ' (QuotientAddGroup.mk x) = QuotientAddGroup.mk (τ x) := fun x => rfl
  have hPowBound8 : ∀ j x, (τ' ^ j) (QuotientAddGroup.mk x) = QuotientAddGroup.mk ((τ ^ j) x) := by
    intro j
    induction j with
    | zero => intro x; rfl
    | succ j ih => intro x; rw [pow_succ, Module.End.mul_apply, hAuxBound6, ih, pow_succ, Module.End.mul_apply]
  have hmem : ∀ x y : A, (QuotientAddGroup.mk x : A ⧸ H) = QuotientAddGroup.mk y ↔ x - y ∈ H :=
    fun x y => QuotientAddGroup.eq_iff_sub_mem
  have hZeroTerm : ∀ (n : ℕ) (x : A), n • ((QuotientAddGroup.mk x : A ⧸ H)) = 0 ↔ n • x ∈ H := fun n x => by
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
  have hfix : ∀ w : A ⧸ H, p ^ 2 • w = 0 → τ' w = w := by
    intro w hw
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective w
    rw [hAuxBound6, hmem]
    exact h2 x ((hZeroTerm _ x).1 hw)
  have hNonzero : τ' (QuotientAddGroup.mk t) ≠ QuotientAddGroup.mk t := by
    rw [hAuxBound6]; exact fun h => ht ((hmem _ _).1 h)
  have hValEq : p ^ e • (τ' (QuotientAddGroup.mk t) - QuotientAddGroup.mk t) = 0 := by
    rw [hAuxBound6, ← QuotientAddGroup.mk_sub, hZeroTerm]; exact he
  obtain ⟨j, hj1, hj2⟩ := hB (A ⧸ H) τ' p hp hfix _ e hNonzero hValEq
  rw [hPowBound8, ← QuotientAddGroup.mk_sub, hZeroTerm] at hj2
  exact ⟨j, fun h => hj1 (by rw [hPowBound8]; exact (hmem _ _).2 h), hj2⟩

variable (S : ProductCompatibility)

theorem integral_iff_coordinate_ratios_mem (O : ValuationSubring S.E) (a : S.G.RationalPoint2 S.E) :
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

theorem valuation_map_eq_one {O : ValuationSubring S.E} {q : ℕ} {τ : S.E ≃ₐ[S.k] S.E} (hτ : isFrobeniusLift O q τ)
    {a : S.E} (ha : a ∈ O) (hWitness : O.valuation a = 1) : O.valuation (τ a) = 1 := by
  have ha0 : a ≠ 0 := fun h => by simp [h] at hWitness
  have hinv : a⁻¹ ∈ O := (O.valuation_le_one_iff _).1 (by rw [map_inv₀, hWitness, inv_one])
  have h1 : τ a ∈ O := (hτ.1 a).1 ha
  have h2 : (τ a)⁻¹ ∈ O := by rw [← map_inv₀]; exact (hτ.1 _).1 hinv
  have hNonzero : τ a ≠ 0 := (map_ne_zero τ).2 ha0
  exact (O.valuation_eq_one_iff ⟨τ a, h1⟩).1
    (isUnit_iff_exists_inv.2 ⟨⟨(τ a)⁻¹, h2⟩, Subtype.ext (mul_inv_cancel₀ hNonzero)⟩)

theorem integral_arithmetic_action {O : ValuationSubring S.E} {q : ℕ} {τ : S.E ≃ₐ[S.k] S.E} (hτ : isFrobeniusLift O q τ)
    {a : S.G.RationalPoint2 S.E} (h : S.Integral O a) : S.Integral O (S.act2 τ a) := by
  obtain ⟨x, hx, hXIntegral, o, ho, hWitness⟩ := h
  exact ⟨fun l => τ (x l), S.G.map_has_coords S.homogeneous (τ : S.E →ₐ[S.k] S.E) hx, fun l => (hτ.1 _).1 (hXIntegral l), o, ho,
    valuation_map_eq_one S hτ (hXIntegral o) hWitness⟩

theorem arithmetic_action_congruent_of_q_one {O : ValuationSubring S.E} {τ : S.E ≃ₐ[S.k] S.E} (hτ : isFrobeniusLift O 1 τ)
    {a : S.G.RationalPoint2 S.E} (h : S.Integral O a) : S.reducesTo2 O (S.act2 τ a) a := by
  obtain ⟨x, hx, hXIntegral, o, ho, hWitness⟩ := h
  exact ⟨fun l => τ (x l), x, S.G.map_has_coords S.homogeneous (τ : S.E →ₐ[S.k] S.E) hx, hx,
    ⟨fun l => (hτ.1 _).1 (hXIntegral l), o, ho, valuation_map_eq_one S hτ (hXIntegral o) hWitness⟩,
    fun l => by simpa using hτ.2 _ (hXIntegral l)⟩

theorem exists_p_pow_smul_eq_zero {O : ValuationSubring S.E} {p : ℕ} (hp : p.Prime) (hpLt2 : O.valuation (p : S.E) < 1)
    (hL : ∀ (u : S.G.RationalPoint2 S.E) (m : ℕ), S.reducesTo2 O u 0 → O.valuation (m : S.E) = 1 → m • u = 0 → u = 0)
    {H₁ : AddSubgroup (S.G.RationalPoint2 S.E)} (hH₁ : ∀ u, u ∈ H₁ ↔ S.reducesTo2 O u 0) {u : S.G.RationalPoint2 S.E} (hu : u ∈ H₁)
    {n : ℕ} (hn : n ≠ 0) (hUnit : n • u = 0) : ∃ e : ℕ, p ^ e • u = 0 := by
  obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  refine ⟨e, hL _ m ((hH₁ _).1 (H₁.nsmul_mem hu _)) (valuation_natCast_eq_one_of_not_dvd O hp hpLt2 hm) ?_⟩
  rw [← mul_nsmul', mul_comm m]
  exact hUnit

theorem arithmetic_action_eq_of_fixing (F : IntermediateField S.k S.E) {γ : S.G.RationalPoint2 S.E}
    (hF : ∀ x b, γ.Has2 x → x b = 1 → ∀ l, x l ∈ F) {τ : S.E ≃ₐ[S.k] S.E} (hτ : τ ∈ F.fixingSubgroup) :
    S.act2 τ γ = γ := by
  obtain ⟨o, -, ho⟩ := (importedLogForms.RationalPoint2.has_rep γ).has_open_chart
  have hx := (importedLogForms.RationalPoint2.has_rep γ).smul (inv_ne_zero ho)
  have hxo : ((γ.1.rep o)⁻¹ • γ.1.rep) o = 1 := by
    rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ ho]
  have h1 := S.G.map_has_coords S.homogeneous (τ : S.E →ₐ[S.k] S.E) hx
  have heq : (fun l => (τ : S.E →ₐ[S.k] S.E) (((γ.1.rep o)⁻¹ • γ.1.rep) l)) = (γ.1.rep o)⁻¹ • γ.1.rep := by
    ext l
    have := (mem_fixingSubgroup_iff _).1 hτ _ (hF _ o hx hxo l)
    rw [AlgEquiv.smul_def] at this
    simpa using this
  rw [heq] at h1
  exact importedLogForms.RationalPoint2.Has2.ext h1 hx

theorem arithmetic_action_mem_stabilizer {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
    (P : S.G.RationalPoint2 K) (Γ : Subgroup (S.E ≃ₐ[S.k] S.E)) (hΓ : ∀ τ ∈ Γ, ∀ p, p ∈ S.specialisations P ↔ S.act2 τ p ∈ S.specialisations P)
    {τ : S.E ≃ₐ[S.k] S.E} (hτ : τ ∈ Γ) {b : S.G.RationalPoint2 S.E} (hb : b ∈ S.specialisationStabilizer P) :
    S.act2 τ b ∈ S.specialisationStabilizer P := by
  rw [S.mem_stabilizer_iff2] at hb ⊢
  intro p hp
  have h1 : S.act2 τ (S.act2 τ⁻¹ p) = p := by
    rw [← Module.End.mul_apply, ← S.arithmeticAction_mul_apply, mul_inv_cancel, S.arithmeticAction_one_apply, Module.End.one_apply]
  have h2 := hb _ ((hΓ τ⁻¹ (inv_mem hτ) p).1 hp)
  rw [← h1, ← map_add]
  exact (hΓ τ hτ _).1 h2

end kernelFrobeniusAssembly

theorem assemble_reduction_torsion : kernelFrobeniusAssembly := by
  intro hTransform hCE hSC hStandard hFG hGE hRG hPairNondeg hDetermined2 hFBound hPreliminary hMainApp
  intro S K _ _ _ _ P hSetup13 hgen Γ₀ hGammaZero3 hDense2 F₀ hF₀
  classical
  obtain ⟨hclosed, hSCProp⟩ := hSC S K P hgen
  obtain ⟨S₀, hSubgroupClosed, hSubLe3, hSubgroupProp2, -⟩ := hCE S (S.specialisationStabilizer P) hclosed
  obtain ⟨F₁, hF₁, hFieldSpec9, -⟩ := hStandard S K P
  obtain ⟨F₂, T₂, hF₂, hCancels5⟩ := hPreliminary S K P hgen
  obtain ⟨T₃, hT₃⟩ := hGE S
  obtain ⟨tFiltered, hPreserved⟩ := hSetup13
  obtain ⟨g, hg⟩ := hGammaZero3
  have hex : ∀ γ : S.G.RationalPoint2 S.E, ∃ o, S.ω.Λ o = ∅ ∧ γ.1.rep o ≠ 0 :=
    fun γ => (importedLogForms.RationalPoint2.has_rep γ).has_open_chart
  choose mem_family hBlockInv using hex
  obtain ⟨p, O, hp, hpLt2, hTMem9, hPosAux4⟩ := hDetermined2 S.k S.E (T₂ ∪ T₃ ∪ tFiltered.image (algebraMap S.k S.E) ∪
    g.biUnion fun γ => Finset.univ.image fun l => γ.1.rep l / γ.1.rep (mem_family γ))
  have hT₂ : ∀ t ∈ T₂, t ∈ O := fun t ht =>
    hTMem9 t (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ht)))
  have hTThreeMem : ∀ t ∈ T₃, t ∈ O := fun t ht =>
    hTMem9 t (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ht)))
  have hT₄ : ∀ t ∈ tFiltered, algebraMap S.k S.E t ∈ O := fun t ht =>
    hTMem9 _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht)))
  have hRatioMem4 : ∀ γ ∈ g, ∀ l, γ.1.rep l / γ.1.rep (mem_family γ) ∈ O := fun γ hγ l =>
    hTMem9 _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨γ, hγ, Finset.mem_image.2 ⟨l, Finset.mem_univ _, rfl⟩⟩))
  have hGood : S.IntegralGroupLaw O := hT₃ O hTThreeMem
  obtain ⟨H, H₁, hH, hH₁, hHSpec11⟩ := hRG S O hGood
  have hIntegralOfNsmul : ∀ a : S.G.RationalPoint2 S.E, (∃ n : ℕ, n ≠ 0 ∧ n • a ∈ Γ₀) → S.Integral O a := by
    have hGenMem10 : ∀ γ ∈ (g : Set (S.G.RationalPoint2 S.E)), γ ∈ H := fun γ hγ =>
      (hH γ).2 ((kernelFrobeniusAssembly.integral_iff_coordinate_ratios_mem S O γ).2
        ⟨_, importedLogForms.RationalPoint2.has_rep γ, mem_family γ, (hBlockInv γ).1, (hBlockInv γ).2, hRatioMem4 γ hγ⟩)
    have hSubEq4 : Γ₀ ≤ H := by rw [← hg]; exact (AddSubgroup.closure_le H).2 hGenMem10
    rintro a ⟨n, hn, hna⟩
    obtain ⟨y, hy, o, ho, hyo, hyr⟩ := (kernelFrobeniusAssembly.integral_iff_coordinate_ratios_mem S O _).1 ((hH _).1 (hSubEq4 hna))
    exact (kernelFrobeniusAssembly.integral_iff_coordinate_ratios_mem S O a).2 ⟨_, importedLogForms.RationalPoint2.has_rep a,
      hPreserved S.E O hT₄ n a _ y hn (importedLogForms.RationalPoint2.has_rep a) hy ⟨o, ho, hyo, hyr⟩⟩
  have hTorsion2 : ∀ u : S.G.RationalPoint2 S.E, IsOfFinAddOrder u → S.Integral O u := fun u hu =>
    hIntegralOfNsmul u ⟨addOrderOf u, hu.addOrderOf_pos.ne', by rw [addOrderOf_nsmul_eq_zero]; exact Γ₀.zero_mem⟩
  have hp2 : p ^ 2 ≠ 0 := pow_ne_zero 2 hp.ne_zero
  obtain ⟨U₀, hU0Fin, hU₀⟩ := kernelFrobeniusAssembly.finite_coset_cover_of_nsmul_mem hSubgroupClosed hSubLe3 hSubgroupProp2 hp2 (hTransform S _ hp2)
  haveI : Algebra.IsAlgebraic S.k S.E := IsAlgClosure.isAlgebraic
  obtain ⟨F₃, hGraded2, hF3Spec⟩ := hFG S.k S.r S.ι S.ρ S.homogeneous S.ω S.G S.E
    (AddSubgroup.closure ((g : Set (S.G.RationalPoint2 S.E)) ∪ U₀))
    ⟨g ∪ hU0Fin.toFinset, by rw [Finset.coe_union, Set.Finite.coe_toFinset]⟩
  haveI := hF₀; haveI := hF₁; haveI := hF₂; haveI := hGraded2
  let F : IntermediateField S.k S.E := F₀ ⊔ F₁ ⊔ F₂ ⊔ F₃
  have hFinDim3 : FiniteDimensional S.k F := inferInstance
  have hFSub : F₀ ≤ F := le_sup_left.trans (le_sup_left.trans le_sup_left)
  have hFixOne : F.fixingSubgroup ≤ F₁.fixingSubgroup :=
    IntermediateField.fixingSubgroup_le (le_sup_right.trans (le_sup_left.trans le_sup_left))
  have hFixTwo : F.fixingSubgroup ≤ F₂.fixingSubgroup :=
    IntermediateField.fixingSubgroup_le (le_sup_right.trans le_sup_left)
  have hFixThree : F.fixingSubgroup ≤ F₃.fixingSubgroup := IntermediateField.fixingSubgroup_le le_sup_right
  have hFixClosure : ∀ τ ∈ F.fixingSubgroup, ∀ γ ∈ AddSubgroup.closure ((g : Set (S.G.RationalPoint2 S.E)) ∪ U₀),
      S.act2 τ γ = γ := fun τ hτ γ hγ => kernelFrobeniusAssembly.arithmetic_action_eq_of_fixing S F₃ (hF3Spec γ hγ) (hFixThree hτ)
  have hFixGamma : ∀ τ ∈ F.fixingSubgroup, ∀ γ ∈ Γ₀, S.act2 τ γ = γ := fun τ hτ γ hγ =>
    hFixClosure τ hτ γ (by rw [← hg] at hγ; exact AddSubgroup.closure_mono Set.subset_union_left hγ)
  have hFixed41 : ∀ τ ∈ F.fixingSubgroup, ∀ u ∈ U₀, S.act2 τ u = u := fun τ hτ u hu =>
    hFixClosure τ hτ u (AddSubgroup.subset_closure (Set.subset_union_right hu))
  have hloc : ∀ τ ∈ F.fixingSubgroup, ∀ q, q ∈ S.specialisations P ↔ S.act2 τ q ∈ S.specialisations P :=
    fun τ hτ => hFieldSpec9 τ (hFixOne hτ)
  have hstab : ∀ τ ∈ F.fixingSubgroup, ∀ b ∈ S.specialisationStabilizer P, S.act2 τ b ∈ S.specialisationStabilizer P :=
    fun τ hτ b hb => kernelFrobeniusAssembly.arithmetic_action_mem_stabilizer S P F.fixingSubgroup hloc hτ hb
  have h2 : ∀ τ ∈ F.fixingSubgroup, ∀ x, p ^ 2 • x ∈ S.specialisationStabilizer P → S.act2 τ x - x ∈ S.specialisationStabilizer P := by
    intro τ hτ x hx
    obtain ⟨u, hu, hxu⟩ := hU₀ x hx
    have e : S.act2 τ x - x = S.act2 τ (x - u) - (x - u) := by rw [map_sub, hFixed41 τ hτ u hu]; abel
    rw [e]
    exact sub_mem (hstab τ hτ _ hxu) hxu
  let U : Finset (S.G.RationalPoint2 S.E) := hU0Fin.toFinset.filter (· ∉ S.specialisationStabilizer P)
  let A : Set (S.G.RationalPoint2 S.E) :=
    {t ∈ {q ∈ S.specialisations P | ∃ n : ℕ, n ≠ 0 ∧ n • q ∈ Γ₀} | ∀ u ∈ U, t + u ∉ S.specialisations P}
  have hA : S.isDenseSpecialisationSet P A := hSCProp _ U ⟨fun q hq => hq.1, hDense2⟩ fun u hu => (Finset.mem_filter.1 hu).2
  have hAst : ∀ τ ∈ F.fixingSubgroup, ∀ t ∈ A, S.act2 τ t ∈ A := by
    rintro τ hτ t ⟨⟨hLe3, n, hn, hnt⟩, htu⟩
    refine ⟨⟨(hloc τ hτ t).1 hLe3, n, hn, ?_⟩, fun u hu h => htu u hu ?_⟩
    · rw [← map_nsmul, hFixGamma τ hτ _ hnt]; exact hnt
    · rw [hloc τ hτ, map_add, hFixed41 τ hτ u (hU0Fin.mem_toFinset.1 (Finset.mem_filter.1 hu).1)]; exact h
  have hPowActMem : ∀ τ ∈ F.fixingSubgroup, ∀ j : ℕ, ∀ t ∈ A, (S.act2 τ ^ j) t ∈ A := by
    intro τ hτ j
    induction j with
    | zero => intro t ht; simpa using ht
    | succ j ih => intro t ht; rw [pow_succ, Module.End.mul_apply]; exact ih _ (hAst τ hτ t ht)
  obtain ⟨-, hL⟩ := hPairNondeg S O hGood
  have hBounds2 : ∀ τ ∈ F.fixingSubgroup, isFrobeniusLift O 1 τ → ∀ t ∈ A, S.act2 τ t - t ∈ S.specialisationStabilizer P := by
    intro τ hτ hMemO13 t ht
    have hti := hIntegralOfNsmul t ht.1.2
    have hd : S.act2 τ t - t ∈ H₁ :=
      (hHSpec11 _ ((hH _).2 (kernelFrobeniusAssembly.integral_arithmetic_action S hMemO13 hti)) t ((hH _).2 hti)).2
        (kernelFrobeniusAssembly.arithmetic_action_congruent_of_q_one S hMemO13 hti)
    obtain ⟨n, hn, hnt⟩ := ht.1.2
    have hnd : n • (S.act2 τ t - t) = 0 := by rw [smul_sub, ← map_nsmul, hFixGamma τ hτ _ hnt, sub_self]
    obtain ⟨e, he⟩ := kernelFrobeniusAssembly.exists_p_pow_smul_eq_zero S hp hpLt2 hL hH₁ hd hn hnd
    by_contra hns
    obtain ⟨j, hj1, hj2⟩ := kernelFrobeniusAssembly.exists_prime_displacement_mod hMainApp (S.specialisationStabilizer P) (S.act2 τ)
      (hstab τ hτ) hp (h2 τ hτ) (by rw [he]; exact zero_mem _) hns
    obtain ⟨u, hu, hdu⟩ := hU₀ _ (by rw [pow_two, mul_nsmul']; exact (S.specialisationStabilizer P).nsmul_mem hj2 p)
    have hus : u ∉ S.specialisationStabilizer P := fun h => hj1 (by simpa using add_mem hdu h)
    have hmem := (S.mem_stabilizer_iff2 P _).1 (neg_mem hdu) _ (hPowActMem τ hτ j t ht).1.1
    apply ht.2 u (Finset.mem_filter.2 ⟨hU0Fin.mem_toFinset.2 hu, hus⟩)
    convert hmem using 1
    abel
  obtain ⟨⟨σ, hSigmaF, q, hq, hσ⟩, hFew⟩ := hPosAux4 F hFinDim3
  obtain ⟨Φ₀, hPhiProp2, hPhiCompat2⟩ := hFBound S O hGood hTorsion2 q σ hq hσ
  obtain ⟨c, hc, hc'⟩ := hCancels5 O hGood hT₂ p hp hpLt2 {τ | τ ∈ F.fixingSubgroup ∧ isFrobeniusLift O 1 τ}
    (fun τ hτ => ⟨hFixTwo hτ.1, hτ.2⟩) hFew
  refine ⟨F, A, c • Φ₀, hFSub, hFinDim3, hA, fun t ht => ht.1.2, ?_, σ, hSigmaF, fun τ hτ =>
    ⟨hFixGamma τ hτ, fun t ht => ⟨hAst τ hτ t ht, ?_⟩⟩⟩
  · intro j hj
    obtain ⟨a, b, R, hR, hab⟩ := hPhiProp2 j hj
    refine ⟨a, (c : Polynomial ℤ) * b, c * R, mul_ne_zero (by exact_mod_cast hc) hR, ?_⟩
    rw [nsmul_eq_mul, map_mul, ← hab, map_natCast]
    ring
  · obtain ⟨n, hn, hnt⟩ := ht.1.2
    have hy : n • (S.act2 τ t - t) = 0 := by rw [smul_sub, ← map_nsmul, hFixGamma τ hτ _ hnt, sub_self]
    have hDenom2 : IsOfFinAddOrder (S.act2 τ t - t) :=
      isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, Nat.pos_of_ne_zero hn, hy⟩
    rw [map_nsmul, LinearMap.smul_apply]
    refine hc' _ (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, Nat.pos_of_ne_zero hn, by rw [← map_nsmul, hy, map_zero]⟩)
      (hPhiCompat2 _ hDenom2) ?_
    rintro τ' ⟨hTauMem11, hTauFix5⟩
    let M : AddSubgroup (S.G.RationalPoint2 S.E) :=
      (S.specialisationStabilizer P).comap (S.act2 τ' - 1 : Module.End ℤ (S.G.RationalPoint2 S.E)).toAddMonoidHom
    have hMemIff11 : ∀ z, z ∈ M ↔ S.act2 τ' z - z ∈ S.specialisationStabilizer P := fun z => Iff.rfl
    have hMulVecY : ∀ i : ℕ, ((S.act2 σ) ^ i) (S.act2 τ t - t) ∈ M := by
      intro i
      rw [hMemIff11, map_sub]
      have ha := hPowActMem σ hSigmaF i _ (hAst τ hτ t ht)
      have hb := hPowActMem σ hSigmaF i t ht
      rw [map_sub, show ∀ a b : S.G.RationalPoint2 S.E, S.act2 τ' a - S.act2 τ' b - (a - b) = (S.act2 τ' a - a) - (S.act2 τ' b - b)
        from fun a b => by abel]
      exact sub_mem (hBounds2 τ' hTauMem11 hTauFix5 _ ha) (hBounds2 τ' hTauMem11 hTauFix5 _ hb)
    have hWitness : Polynomial.aeval (S.act2 σ) Φ₀ (S.act2 τ t - t) ∈ M := by
      rw [Polynomial.aeval_eq_sum_range, LinearMap.sum_apply]
      exact M.sum_mem fun i _ => by rw [LinearMap.smul_apply]; exact M.zsmul_mem (hMulVecY i) _
    exact (hMemIff11 _).1 hWitness

end ArithmeticResults.LogCotangent2
