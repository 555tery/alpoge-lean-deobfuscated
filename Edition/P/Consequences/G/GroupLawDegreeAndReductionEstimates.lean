/- Reading edition
Bounds degrees after polynomial substitution and combines group law size estimates with
good reduction subgroups to obtain a bound for the lifted growth function.
-/

module
public import P.Consequences.U.UniformBoundsForArithmeticPointActions
public import P.Consequences.P.PolynomialActionsAndReductionSubgroups
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import P.Consequences.R.ReductionOfGroupLaw
public import P.Consequences.P.PolynomialBoundsForDivisibleTorsion
public import P.Consequences.F.FiniteCosetCoversAndDivisibility

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
namespace TorsionReductionAnnihilatorStatement
open Polynomial ArithmeticCore.V.Vojta nonzeroAnnihilatorOfDegreeBound ReductionPolynomialActionStatement

theorem totalDegree_aeval_le_mul {R S σ τ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    {D : ℕ} (f : σ → MvPolynomial τ S) (hf : ∀ i, (f i).totalDegree ≤ D) (p : MvPolynomial σ R) :
    (MvPolynomial.aeval f p).totalDegree ≤ p.totalDegree * D := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [MvPolynomial.aeval_monomial]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have hProdBound : (d.prod fun i k => f i ^ k).totalDegree ≤ (∑ i ∈ d.support, d i) * D :=
    (MvPolynomial.totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ =>
      (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left (d i) (hf i))).trans
        (Finset.sum_mul _ _ _).symm.le)
  have := MvPolynomial.le_totalDegree hd
  simp only [MvPolynomial.algebraMap_apply, MvPolynomial.totalDegree_C, zero_add]
  exact hProdBound.trans (Nat.mul_le_mul_right D this)

theorem law_totalDegree_le_of_size {S : ProductCompatibility} {g : ℕ} {θ : S.k} (h : S.DataAndLawsOfSize g θ) (j : Fin S.G.n)
    (l : Fin (S.r + 1)) : (S.G.law j l).totalDegree ≤ g := by
  obtain ⟨_, -, hDistEq⟩ := h
  obtain ⟨q, hq, hQ4⟩ := hDistEq j l
  rw [← hQ4]
  refine (totalDegree_aeval_le_mul (D := 1) _ (fun o => ?_) q).trans (by simpa using hq.1)
  cases o with
  | none => simp
  | some i => simp

theorem coordinate_count_le_of_size {S : ProductCompatibility} {g : ℕ} {θ : S.k} (h : S.DataAndLawsOfSize g θ) : S.r + 1 ≤ g := by
  obtain ⟨_, ⟨-, -, -, hr, -⟩, -⟩ := h
  exact hr

theorem growth_five_sq_le_lift {G G' : ℕ → ℕ} (hIndexJ : IteratedLift 1 G G') {g : ℕ} (hg : 2 ≤ g) : G (5 * (g + 2) ^ 2) ≤ G' g := by
  have h1 : 5 * (g + 2) ^ 2 ≤ G g := by
    have h4 : (g + 2) ^ 4 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have hx : 5 ≤ (g + 2) ^ 2 := by nlinarith
    have h5 : 5 * (g + 2) ^ 2 ≤ (g + 2) ^ 4 :=
      calc 5 * (g + 2) ^ 2 ≤ (g + 2) ^ 2 * (g + 2) ^ 2 := Nat.mul_le_mul_right _ hx
        _ = (g + 2) ^ 4 := by ring
    exact h5.trans (h4.trans (hIndexJ.1.2 g))
  have h2 : G (5 * (g + 2) ^ 2) ≤ G^[2] g := hIndexJ.1.1 h1
  have h3 : G^[2] g ≤ G^[G^[99] g] g := hIndexJ.1.iterate_growth_le_tower (by have := hIndexJ.1.add_le_iterate 99 g; omega) le_rfl
  exact h2.trans (h3.trans (hIndexJ.2 g))

end TorsionReductionAnnihilatorStatement

open Polynomial ArithmeticCore.V.Vojta nonzeroAnnihilatorOfDegreeBound ReductionPolynomialActionStatement TorsionReductionAnnihilatorStatement in
theorem lift_bound_using_good_reduction : TorsionReductionAnnihilatorStatement := by
  intro hdeg _ hCE hRG G G' hIndexJ hA3 S g θ hab O hO q σ hq hqAux14 hσ
  obtain ⟨hsize, hΛ, K₀, _, _, _, _, Z, -, -, -, -, hDataZ⟩ := hab
  obtain ⟨H, H₁, hH, hH₁, hIterAux3⟩ := hRG S O hO
  obtain ⟨law, c, hLawDeg, hc⟩ := exists_reduced_group_coords S O hO H H₁ hH hIterAux3
  have := isAlgClosed_residueField O
  have hSigmaMem6 : ∀ a, a ∈ O → σ a ∈ O := fun a => (hσ.1 a).1
  have hSigmaPreservesUnits : ∀ a, O.valuation a = 1 → O.valuation (σ a) = 1 := fun a ha => by
    have haMemO : a ∈ O := (O.valuation_le_one_iff a).1 ha.le
    have h2 : O.valuation (a ^ q) = 1 := by rw [map_pow, ha, one_pow]
    refine le_antisymm ((O.valuation_le_one_iff _).2 (hSigmaMem6 a haMemO)) (not_lt.1 fun hlt => ?_)
    have h3 : O.valuation (-(σ a - a ^ q)) < 1 := by rw [Valuation.map_neg]; exact hσ.2 a haMemO
    have := Valuation.map_add_lt O.valuation hlt h3
    rw [show σ a + -(σ a - a ^ q) = a ^ q by ring, h2] at this
    exact lt_irrefl _ this
  have hUpper : ∀ d, O.valuation d < 1 → O.valuation (σ d) < 1 := fun d hd => by
    have hMemO10 : d ∈ O := (O.valuation_le_one_iff d).1 hd.le
    have h2 : O.valuation (d ^ q) < 1 := by rw [map_pow]; exact pow_lt_one₀ zero_le hd (by omega)
    have := Valuation.map_add_lt O.valuation (hσ.2 d hMemO10) h2
    rwa [sub_add_cancel] at this
  have hReductionBound : ∀ a, a ∈ O → reduce O (σ a) = reduce O a ^ q := fun a ha => by
    rw [← reduce_pow O ha, reduce_eq_iff_sub_valuation_lt_one O (hSigmaMem6 a ha) (pow_mem ha q)]
    exact hσ.2 a ha
  have hSigmaIntegral : ∀ y, S.isNormalizedIntegral O y → S.isNormalizedIntegral O fun l => σ (y l) := fun y hy =>
    ⟨fun l => hSigmaMem6 _ (hy.1 l), hy.2.choose, hy.2.choose_spec.1, hSigmaPreservesUnits _ hy.2.choose_spec.2⟩
  have hSigmaH : ∀ p ∈ H, S.act2 σ p ∈ H := fun p hp => by
    obtain ⟨y, hy, hyp⟩ := (hH p).1 hp
    exact (hH _).2 ⟨_, S.G.map_has_coords S.homogeneous (σ : S.E →ₐ[S.k] S.E) hy, hSigmaIntegral y hyp⟩
  have hSigmaHOne : ∀ p ∈ H₁, S.act2 σ p ∈ H₁ := fun p hp => by
    obtain ⟨x, y, hx, hy, hxp, hxy⟩ := (hH₁ p).1 hp
    refine (hH₁ _).2 ⟨_, fun l => σ (y l), S.G.map_has_coords S.homogeneous (σ : S.E →ₐ[S.k] S.E) hx, ?_, hSigmaIntegral x hxp,
      fun l => ?_⟩
    · have := S.G.map_has_coords S.homogeneous (σ : S.E →ₐ[S.k] S.E) hy
      rwa [map_zero] at this
    · change O.valuation (σ (x l) - σ (y l)) < 1
      rw [← map_sub]
      exact hUpper _ (hxy l)
  let sigmaRestrict : H →+ H := ((S.act2 σ).toAddMonoidHom.comp H.subtype).codRestrict H fun p => hSigmaH p p.2
  have hle : H₁.addSubgroupOf H ≤ (H₁.addSubgroupOf H).comap sigmaRestrict := fun p hp => by
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf] at *
    exact hSigmaHOne _ hp
  let π : Module.End ℤ (H ⧸ H₁.addSubgroupOf H) := (QuotientAddGroup.map _ _ sigmaRestrict hle).toIntLinearMap
  have hπ : ∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q := by
    intro v x hWitness
    obtain ⟨p, rfl, y, hy, hyp, rfl⟩ := (hc v x).1 hWitness
    refine (hc _ _).2 ⟨sigmaRestrict p, rfl, fun l => σ (y l), S.G.map_has_coords S.homogeneous (σ : S.E →ₐ[S.k] S.E) hy,
      hSigmaIntegral y hyp, ?_⟩
    funext l
    exact (hReductionBound (y l) (hyp.1 l)).symm
  have hint : ∀ p, p ∈ H := fun p => (hH p).2 (integral_of_all_boundary_sets_empty S hΛ O p)
  have hRes3 := divisible_top_of_universal_point S hCE hDataZ
  let φ : S.G.RationalPoint2 S.E →+ H ⧸ H₁.addSubgroupOf H :=
    (QuotientAddGroup.mk' _).comp ((AddMonoidHom.id _).codRestrict H hint)
  have hφ : ∀ p, φ (S.act2 σ p) = π (φ p) := fun _ => rfl
  let W : AddSubgroup (H ⧸ H₁.addSubgroupOf H) := (AddCommGroup.torsion (S.G.RationalPoint2 S.E)).map φ
  have hWMem2 : ∀ v, v ∈ W ↔ ∃ u, IsOfFinAddOrder u ∧ φ u = v := fun v => by
    simp [W, AddSubgroup.mem_map, AddCommGroup.mem_torsion]
  have hDivisible : ∀ m : ℕ, m ≠ 0 → ∀ w ∈ W, ∃ w' ∈ W, m • w' = w := by
    intro m hm w hw
    obtain ⟨u, hu, rfl⟩ := (hWMem2 w).1 hw
    obtain ⟨t, -, hmt⟩ := hRes3 m hm u (AddSubgroup.mem_top u)
    have hTMul : IsOfFinAddOrder t := by
      obtain ⟨N, hN, hNsmulZero3⟩ := (isOfFinAddOrder_iff_nsmul_eq_zero).1 hu
      refine (isOfFinAddOrder_iff_nsmul_eq_zero).2 ⟨N * m, Nat.mul_pos hN (Nat.pos_of_ne_zero hm), ?_⟩
      rw [mul_nsmul', hmt, hNsmulZero3]
    exact ⟨φ t, (hWMem2 _).2 ⟨t, hTMul, rfl⟩, by rw [← map_nsmul, hmt]⟩
  have hPiMem8 : ∀ w ∈ W, π w ∈ W := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := (hWMem2 w).1 hw
    obtain ⟨N, hN, hNsmulZero3⟩ := (isOfFinAddOrder_iff_nsmul_eq_zero).1 hu
    refine (hWMem2 _).2 ⟨S.act2 σ u, (isOfFinAddOrder_iff_nsmul_eq_zero).2 ⟨N, hN, ?_⟩, hφ u⟩
    rw [← map_nsmul, hNsmulZero3, map_zero]
  let s : Module.End ℤ W :=
    ((π.toAddMonoidHom.comp W.subtype).codRestrict W fun w => hPiMem8 w w.2).toIntLinearMap
  have hTopDivisible : isDivisibleSubgroup (⊤ : AddSubgroup W) := fun m hm w _ => by
    obtain ⟨w', hw', h⟩ := hDivisible m hm w w.2
    exact ⟨⟨w', hw'⟩, AddSubgroup.mem_top _, Subtype.ext h⟩
  have hFiniteOrder2 : ∀ w : W, IsOfFinAddOrder w := fun w => by
    obtain ⟨u, hu, hw⟩ := (hWMem2 w).1 w.2
    obtain ⟨N, hN, hNsmulZero3⟩ := (isOfFinAddOrder_iff_nsmul_eq_zero).1 hu
    refine (isOfFinAddOrder_iff_nsmul_eq_zero).2 ⟨N, hN, Subtype.ext ?_⟩
    rw [AddSubgroup.coe_nsmul, ← hw, ← map_nsmul, hNsmulZero3, map_zero, AddSubgroup.coe_zero]
  obtain ⟨C, hC⟩ := divisible_subgroup_torsion_card_bound c hdeg W hDivisible
  have hg : 2 ≤ g := hq.trans hqAux14
  have hL : lawDegree law ≤ g :=
    Finset.sup_le fun p _ => (hLawDeg p.1 p.2).trans (law_totalDegree_le_of_size hsize _ _)
  have hr := coordinate_count_le_of_size hsize
  have hgg : g ≤ 5 * (g + 2) ^ 2 := by nlinarith
  have hExp : 4 * (lawDegree law + 2) * (S.r + 1) ≤ 5 * (g + 2) ^ 2 := by
    have h1 : 4 * (lawDegree law + 2) * (S.r + 1) ≤ 4 * (g + 2) * g :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 4 (by omega)) (by omega)
    exact h1.trans (by nlinarith)
  obtain ⟨Φ, hΦ, hΦs, hConj6⟩ := hA3 (5 * (g + 2) ^ 2) (IsLocalRing.ResidueField O) S.r S.G.n law _ c q π hq
    (by nlinarith) (fun j l => (hLawDeg j l).trans ((law_totalDegree_le_of_size hsize j l).trans hgg)) hπ W s W.subtype
    (fun _ => rfl) hTopDivisible hFiniteOrder2 (fun m hm => (hC m hm).1)
    ⟨C, fun m hm => (hC m hm).2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hm) hExp))⟩
  have hb := growth_five_sq_le_lift hIndexJ hg
  refine ⟨Φ, hΦ, ⟨hΦs.1.trans hb, fun i => (hΦs.2 i).trans hb⟩, fun u hu => ?_⟩
  have h0 := hConj6 ⟨φ u, (hWMem2 _).2 ⟨u, hu, rfl⟩⟩
  have hMapEq12 := map_aeval_of_intertwining φ (S.act2 σ) π hφ Φ u
  change aeval π Φ (φ u) = 0 at h0
  rw [← hMapEq12] at h0
  change ((⟨_, hint _⟩ : H) : H ⧸ H₁.addSubgroupOf H) = 0 at h0
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h0
  exact (hH₁ _).1 h0

end ArithmeticResults.LogCotangent2
