/- Reading edition
Proves that intertwining additive maps commute with integer polynomial actions and applies
the reduction subgroup hypotheses to torsion and arithmetic actions.
-/

module
public import P.Consequences.S.SpecialisationLocusInterface
public import P.Consequences.L.LogCotangentIntermediateStatements
public import P.Consequences.A.AlgebraicallyClosedValuationResidueField
public import P.Consequences.R.ReducedProjectiveGroupCoordinates

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
namespace ReductionPolynomialActionStatement
open Polynomial

theorem map_aeval_of_intertwining {M N : Type} [AddCommGroup M] [AddCommGroup N] (g : M →+ N) (A : Module.End ℤ M)
    (B : Module.End ℤ N) (h : ∀ m, g (A m) = B (g m)) (P : ℤ[X]) (m : M) :
    g (aeval A P m) = aeval B P (g m) := by
  have hPowBound8 : ∀ (k : ℕ) (m : M), g ((A ^ k) m) = (B ^ k) (g m) := by
    intro k
    induction k with
    | zero => intro m; rfl
    | succ k ih =>
      intro m
      rw [pow_succ, Module.End.mul_apply, ih, h, ← Module.End.mul_apply, ← pow_succ]
  induction P using Polynomial.induction_on' generalizing m with
  | add P Q hP hQ => simp only [map_add, LinearMap.add_apply, hP, hQ]
  | monomial k a =>
    simp only [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply, map_zsmul, hPowBound8]

theorem polynomial_action_of_reduction_data : ReductionPolynomialActionStatement := by
  intro hTransform hCE hRG hA3 S O hO hTorsion2 q σ hq hσ
  obtain ⟨H, H₁, hH, hH₁, hIterAux3⟩ := hRG S O hO
  obtain ⟨law, c, hc⟩ := exists_reduced_projective_coords S O hO H H₁ hH hIterAux3
  haveI := isAlgClosed_residueField O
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
    have h2 : O.valuation (d ^ q) < 1 := by rw [map_pow]; exact pow_lt_one₀ zero_le' hd (by omega)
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
    · show O.valuation (σ (x l) - σ (y l)) < 1
      rw [← map_sub]
      exact hUpper _ (hxy l)
  let sigmaRestrict : H →+ H := ((S.act2 σ).toAddMonoidHom.comp H.subtype).codRestrict H fun p => hSigmaH p p.2
  let Hσ : Module.End ℤ H := sigmaRestrict.toIntLinearMap
  have hle : H₁.addSubgroupOf H ≤ (H₁.addSubgroupOf H).comap sigmaRestrict := fun p hp => by
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf] at *
    exact hSigmaHOne _ hp
  let π : Module.End ℤ (H ⧸ H₁.addSubgroupOf H) := (QuotientAddGroup.map _ _ sigmaRestrict hle).toIntLinearMap
  have hπ : ∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q := by
    intro v x hWitness
    obtain ⟨p, rfl, y, hy, hyp, rfl⟩ := (hc v x).1 hWitness
    refine (hc _ _).2 ⟨Hσ p, rfl, fun l => σ (y l), S.G.map_has_coords S.homogeneous (σ : S.E →ₐ[S.k] S.E) hy,
      hSigmaIntegral y hyp, ?_⟩
    funext l
    exact (hReductionBound (y l) (hyp.1 l)).symm
  obtain ⟨H₀, hcomp⟩ := hCE S ⊤ fun _ _ => AddSubgroup.mem_top _
  obtain ⟨n, hnNonneg, hn⟩ := ProductCompatibility.isGenericDivisibleSubgroup.exists_smul_mem_of_finiteIndex S hcomp
  have hDivEq2 : isDivisibleSubgroup H₀ := hcomp.2.2.1
  let W : AddSubgroup (S.G.RationalPoint2 S.E) := (AddCommGroup.torsion (S.G.RationalPoint2 S.E)).map (nsmulAddMonoidHom n)
  have hWMem2 : ∀ w, w ∈ W ↔ ∃ u, IsOfFinAddOrder u ∧ n • u = w := fun w => by
    simp [W, AddSubgroup.mem_map, AddCommGroup.mem_torsion]
  have hTorsion8 : ∀ w ∈ W, IsOfFinAddOrder w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := (hWMem2 w).1 hw
    exact hu.nsmul
  have hWLe2 : W ≤ H := fun w hw => (hH w).2 (hTorsion2 w (hTorsion8 w hw))
  have hWStable : ∀ w ∈ W, S.act2 σ w ∈ W := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := (hWMem2 w).1 hw
    obtain ⟨N, hN, hNsmulZero3⟩ := (isOfFinAddOrder_iff_nsmul_eq_zero).1 hu
    refine (hWMem2 _).2 ⟨S.act2 σ u, (isOfFinAddOrder_iff_nsmul_eq_zero).2 ⟨N, hN, ?_⟩, (map_nsmul _ _ _).symm⟩
    rw [← map_nsmul, hNsmulZero3, map_zero]
  let s : Module.End ℤ W :=
    (((S.act2 σ).toAddMonoidHom.comp W.subtype).codRestrict W fun w => hWStable w w.2).toIntLinearMap
  let f : W →+ (H ⧸ H₁.addSubgroupOf H) := (QuotientAddGroup.mk' _).comp (AddSubgroup.inclusion hWLe2)
  have hFrameEstimate : ∀ w, f (s w) = π (f w) := fun w => rfl
  have hDivisible : isDivisibleSubgroup (⊤ : AddSubgroup W) := by
    intro m hm w _
    obtain ⟨u, hu, hw⟩ := (hWMem2 w).1 w.2
    obtain ⟨t, -, hmt⟩ := hDivEq2 (m * n) (mul_ne_zero hm hnNonneg) (n • u) (hn u (AddSubgroup.mem_top u))
    have hTMul : IsOfFinAddOrder t := by
      obtain ⟨N, hN, hNsmulZero3⟩ := (isOfFinAddOrder_iff_nsmul_eq_zero).1 hu
      refine (isOfFinAddOrder_iff_nsmul_eq_zero).2 ⟨N * (m * n), Nat.mul_pos hN
        (Nat.mul_pos (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hnNonneg)), ?_⟩
      calc (N * (m * n)) • t = N • ((m * n) • t) := (smul_smul _ _ _).symm
        _ = N • (n • u) := by rw [hmt]
        _ = n • (N • u) := smul_comm _ _ _
        _ = 0 := by rw [hNsmulZero3, smul_zero]
    refine ⟨⟨n • t, (hWMem2 _).2 ⟨t, hTMul, rfl⟩⟩, AddSubgroup.mem_top _, Subtype.ext ?_⟩
    change m • n • t = (w : S.G.RationalPoint2 S.E)
    rw [smul_smul, hmt, hw]
  have hFiniteOrder2 : ∀ w : W, IsOfFinAddOrder w := fun w => by
    obtain ⟨N, hN, hwAux⟩ := (isOfFinAddOrder_iff_nsmul_eq_zero).1 (hTorsion8 w w.2)
    exact (isOfFinAddOrder_iff_nsmul_eq_zero).2 ⟨N, hN, Subtype.ext hwAux⟩
  have hFinite25 : ∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.Finite := fun m hm =>
    ((hTransform S m hm).preimage Subtype.val_injective.injOn).subset fun w hw => congrArg Subtype.val hw
  obtain ⟨F₀, hF₀, hFZeroSpec2⟩ := hA3 (IsLocalRing.ResidueField O) S.r S.G.n law (H ⧸ H₁.addSubgroupOf H) c q π hq hπ
    W s f hFrameEstimate hDivisible hFiniteOrder2 hFinite25
  refine ⟨C (n : ℤ) * F₀, fun j hj => ?_, fun u hu => ?_⟩
  · obtain ⟨a, b, R, hR, hab⟩ := hF₀ j hj
    refine ⟨a, C (n : ℤ) * b, n * R, mul_ne_zero (by exact_mod_cast hnNonneg) hR, ?_⟩
    rw [C_mul, ← hab]
    ring
  · have hw : n • u ∈ W := (hWMem2 _).2 ⟨u, hu, rfl⟩
    let P : H := ⟨n • u, hWLe2 hw⟩
    have hsub := map_aeval_of_intertwining H.subtype Hσ (S.act2 σ) (fun _ => rfl) F₀ P
    have hAuxBound6 := map_aeval_of_intertwining (QuotientAddGroup.mk' (H₁.addSubgroupOf H)) Hσ π (fun _ => rfl) F₀ P
    have h0 : QuotientAddGroup.mk' (H₁.addSubgroupOf H) (aeval Hσ F₀ P) = 0 := by
      rw [hAuxBound6]
      exact hFZeroSpec2 ⟨n • u, hw⟩
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h0
    have key : aeval (S.act2 σ) (C (n : ℤ) * F₀) u = aeval (S.act2 σ) F₀ (n • u) := by
      rw [map_mul, aeval_C, Module.End.mul_apply, Module.algebraMap_end_apply, map_nsmul, natCast_zsmul]
    rw [key]
    have := (hH₁ _).1 h0
    rw [AddSubgroup.coe_subtype] at hsub
    rw [hsub] at this
    exact this

end ReductionPolynomialActionStatement
end ArithmeticResults.LogCotangent2
