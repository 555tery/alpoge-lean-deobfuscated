/- Reading edition
Combines specialization, truncated counting, height and discriminant estimates to transfer
two families of bounds from pairs to varieties with enlarged error terms.
-/

module
public import P.Arithmetic.E.ExplicitLogFormHeightBoundInputs
import P.Vojta.F.FunctionFieldDifferentialRank
import P.Vojta.I.IntegerPolynomialBoundProperties
import P.Arithmetic.G.GenusTowerBudgetEstimates

@[expose] public section

namespace ArithmeticCore.VarietyHeights

open ArithmeticCore.V.SchemeSetting2 ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.PolynomialBoundProperties ArithmeticCore.ProofSteps ArithmeticCore.EffectiveTranscendence ArithmeticCore.VarietyHeights.LogFormHeightBoundsFromInputs
open AlgebraicGeometry CategoryTheory NumberField Module MvPolynomial ArithmeticCore.V.SchemeSetting2.SmoothProjModel StatementData

private theorem aeval_smul_of_isHomogeneous10 {σ F : Type} [Finite σ] [Field F]
    {g : MvPolynomial σ ℤ} {n : ℕ} (hg : g.IsHomogeneous n) (c : F) (y : σ → F) :
    aeval (c • y) g = c ^ n * aeval y g := by
  have := Fintype.ofFinite σ
  rw [aeval_def, aeval_def, eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hIndexWeightEq : ∑ i, e i = n := by
    rw [← hg (mem_support_iff.mp he), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hIndexWeightEq]
  ring

private theorem truncCount_smul (P : StatementData.Pair) {F : Type} [Field F] [NumberField F]
    (y : Fin (P.M + 1) → F) {c : F} (hc : c ≠ 0) :
    P.truncCount2 (c • y) = P.truncCount2 y := by
  unfold StatementData.Pair.truncCount2
  congr 1
  refine finsum_congr fun v => ?_
  have hWitness : (0 : WithZero (Multiplicative ℤ)) < v.valuation F c :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hc)
  have key : (∀ j, ∃ b, v.valuation F (aeval (c • y) (P.g j)) <
      v.valuation F ((c • y) b) ^ P.deg j) ↔
      (∀ j, ∃ b, v.valuation F (aeval y (P.g j)) < v.valuation F (y b) ^ P.deg j) := by
    refine forall_congr' fun j => exists_congr fun b => ?_
    rw [aeval_smul_of_isHomogeneous10 (P.homogeneous j), Pi.smul_apply, smul_eq_mul, map_mul,
      map_mul, map_pow, mul_pow]
    exact mul_lt_mul_iff_right₀ (pow_pos hWitness _)
  rw [key]

private theorem algebraMap_germ_const {k : Type} [Field k] (V : SmoothProjModel k)
    (x : V.X) (c : k) :
    algebraMap (V.X.presheaf.stalk x) V.K (V.X.presheaf.germ ⊤ x trivial (V.const c)) =
      algebraMap k V.K c := by
  rw [V.algebraMap_eq, RingHom.algebraMap_toAlgebra]
  simp only [const]
  have h := V.X.presheaf.germ_stalkSpecializes_apply (U := ⊤) (y := x) trivial
    ((genericPoint_spec V.X).specializes trivial)
    (((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ V.toBase.appTop).hom c)
  exact h.trans rfl

private theorem aeval_map_ringHom2 {σ A B : Type} [CommRing A] [CommRing B] (ρ : A →+* B) (c : σ → A)
    (f : MvPolynomial σ ℤ) : aeval (fun j => ρ (c j)) f = ρ (aeval c f) := by
  induction f using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem exceptional_mono {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e')
    (ht : Exceptional2 e t) : Exceptional2 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, polynomial_bound_mono h hb, hz⟩

private theorem algOfSize_mono39 {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K}
    (h : g ≤ g') (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x :=
  exceptional_mono h hx

private theorem pairBounded_mono4 {g g' : ℕ} {P : StatementData.Pair} {T : Fin P.n → Fin (P.M + 1)}
    (h : g ≤ g') (hP : PairBounded2 g P T) : PairBounded2 g' P T :=
  ⟨hP.1.trans h, hP.2.1, fun b => algOfSize_mono39 h (hP.2.2.1 b),
    fun j => polynomial_bound_mono h (hP.2.2.2 j)⟩

private theorem tensor_coord_eq_div {k : Type} [Field k] [NumberField k]
    (V : SmoothProjModel k) (θ : 𝓞 k) (i : Fin (V.M + 1)) :
    V.thetaInterleavedCoords θ (evenCoordIndex i) = V.coord i / V.coord 0 := by
  have e1 : (2 * i.val) / 2 = i.val := by omega
  have e2 : (2 * i.val) % 2 = 0 := by omega
  simp [thetaInterleavedCoords, interleaveWithTheta, evenCoordIndex, e1, e2]

private theorem cone_of_tensor_pair_one {k : Type} [Field k] [NumberField k]
    (V : SmoothProjModel k) (θ : 𝓞 k) :
    V.thetaInterleavedCoords θ ⟨1, by omega⟩ = algebraMap k V.K (θ : k) := by
  simp [thetaInterleavedCoords, interleaveWithTheta, div_self (V.coordNeZero 0)]


private theorem exists_stalk_lifts_tensor_coords {k : Type} [Field k] [NumberField k] {V : SmoothProjModel k}
    {F : Type} [Field F] [Algebra k F] (θ : 𝓞 k) (P : V.RationalPoint2 F) {y : Fin (V.M + 1) → F}
    (hy : IsProjectiveReduction P V.coord y) (hy0 : y 0 ≠ 0) :
    ∃ c : Fin (2 * V.M + 1 + 1) → V.X.presheaf.stalk P.pt,
      (∀ j, algebraMap _ V.K (c j) = V.thetaInterleavedCoords θ j) ∧
      ∀ j, P.iso ((V.X.residue P.pt).hom (c j)) = (y 0)⁻¹ * interleaveWithTheta V.M θ y j := by
  obtain ⟨w, b, hw, hb, -, hyb⟩ := hy
  have hunit : IsUnit (b 0) := by
    by_contra h
    apply hy0
    rw [hyb 0]
    have : (V.X.residue P.pt).hom (b 0) = 0 :=
      (IsLocalRing.residue_eq_zero_iff (b 0)).mpr ((IsLocalRing.mem_maximalIdeal _).mpr h)
    rw [this, map_zero]
  have hNonneg6 : algebraMap _ V.K (b 0) ≠ 0 := (hunit.map _).ne_zero
  have hDivBound : ∀ i, V.coord i / V.coord 0 =
      algebraMap _ V.K (b i) / algebraMap _ V.K (b 0) := by
    intro i; rw [hb i, hb 0, smul_eq_mul, smul_eq_mul, mul_div_mul_right _ _ hw]
  refine ⟨fun j => b ⟨j / 2, by have := j.isLt; omega⟩ * ↑hunit.unit⁻¹ *
      V.X.presheaf.germ ⊤ P.pt trivial (V.const (θ : k)) ^ (j.val % 2), fun j => ?_, fun j => ?_⟩
  · simp only [map_mul, map_pow, algebraMap_germ_const, thetaInterleavedCoords, interleaveWithTheta, hDivBound, map_units_inv,
      IsUnit.unit_spec]
    rw [div_eq_mul_inv]
  · have hρ : ∀ s, P.iso ((V.X.residue P.pt).hom s) =
        (P.iso.toRingHom.comp (V.X.residue P.pt).hom) s := fun s => rfl
    rw [hρ, map_mul, map_mul, map_pow, map_units_inv, IsUnit.unit_spec, ← hρ, ← hρ, ← hρ,
      P.constResidue, ← hyb, ← hyb, interleaveWithTheta]
    ring


private theorem pair_specialization_estimates (hScaledEq2 : DetPairingExists) (hoff : NonvanishingFormAtPoint)
    (hLogBound28 : TopFormLogEstimate) (hconst : SubalgebraRelationTransfer) (hZeroTerm : BoundedSpecialization) (hgen : ExplicitIntegralGeneratorBounds)
    (hcomp : PairHeightCountComparison fun g => g * cubicExpBound g) (g : ℕ) {k : Type} [Field k]
    [NumberField k] {V : SmoothProjModel k} {D : V.X.IdealSheafData} (d : V.ArithmeticData D)
    (T : Fin V.dim → Fin (V.M + 1)) {a N : ℕ} {ω : Fin (N + 1) → ⋀[V.K]^V.dim Ω[V.K⁄k]}
    (hD : IsStrictNormalCrossingsDivisor D) (hω : ∀ i, V.IsSaturatedForm D a (ω i)) (ha : a ≤ g)
    (hAtomCount2 : LogFormDataBounded g d T ω)
    {F : Type} [Field F] [NumberField F] [Algebra k F] (P : V.RationalPoint2 F) (hP : P.pt ∉ D.support)
    {y : Fin (V.M + 1) → F} {z : Fin (N + 1) → F} (hy : IsProjectiveReduction P V.coord y)
    (hz : IsProjectiveReduction P ω z) (hy0 : y 0 ≠ 0) :
    ∃ (f : Fin (N + 1) → V.K) (p : Fin (N + 1) → MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ)
      (q : V.K) (y' : Fin (2 * V.M + 1 + 1) → F),
      EffectiveHeights.FormsBounded2 (4 * (g + 1) ^ 2) d.toPair2 (fun l => evenCoordIndex (T l)) 1 a f ∧
      (∀ i, d.toPair2.IsLogForm2 1 a (f i)) ∧ (∀ i, Bounded2 (4 * (g + 1) ^ 2) (p i)) ∧
      (∀ i, q * f i = aeval d.toPair2.x (p i)) ∧ Specialises2 d.toPair2.x y' ∧
      (y' ∘ fun l => evenCoordIndex (T l)) = (fun l => y (T l) / y 0) ∧
      (Exceptional2 (expTower 2 (10 ^ 6 * (4 * (g + 1) ^ 2 + 1))) (fun l => y (T l) / y 0) ∨
        Height.logHeight (fun i => aeval y' (p i)) = Height.logHeight z) ∧
      d.toPair2.truncCount2 y' = d.toPair2.truncCount2 (interleaveWithTheta V.M d.θ y) ∧
      Height.logHeight y' = Height.logHeight (interleaveWithTheta V.M d.θ y) ∧
      (finrank ℚ k : ℝ) * d.toPair2.truncCount2 (interleaveWithTheta V.M d.θ y) ≤
        V.truncatedCount2 D y + ((g * cubicExpBound g : ℕ) : ℝ) ∧
      Height.logHeight (interleaveWithTheta V.M d.θ y) ≤
        Height.logHeight y + ((g * cubicExpBound g : ℕ) : ℝ) * finrank k F ∧
      finrank ℚ k ≤ g ∧ |discr k| ≤ cubicExpBound g := by
  classical
  have hNLe3 : N + 1 ≤ g := hAtomCount2.2.1
  have hM : 2 * V.M + 1 + d.r ≤ g := hAtomCount2.1.1
  have hn : V.dim ≤ g + 1 := by
    have hinj := (hAtomCount2.1.2.1.injective).of_comp
    have := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin] at this
    change V.dim ≤ 2 * V.M + 1 + 1 at this
    omega
  set x := V.thetaInterleavedCoords d.θ with hx
  obtain ⟨E, hE, hEInj⟩ := hScaledEq2 k V.K V.dim (differential_rank_eq_dim k V) d.shiftDerivation
  choose scalar3 hPhiComp hOmegaSmul using hAtomCount2.2.2
  choose hInPolar nb hna hnb hONe hnab using hPhiComp
  set W := exteriorPower.ιMulti V.K V.dim
    (fun l => KaehlerDifferential.D k V.K (V.coord (T l) / V.coord 0)) with hW
  have hEOmega : ∀ i, E (ω i) = scalar3 i * E W := fun i => by rw [hOmegaSmul i, map_smul, smul_eq_mul]
  obtain ⟨w, α, hw, hα, ⟨i₁, hi₁⟩, hZPow4⟩ := hz
  have hOmega3 : ω i₁ ≠ 0 := by rw [hα i₁]; exact smul_ne_zero (hi₁.map _).ne_zero hw
  have hENe : E (ω i₁) ≠ 0 := fun h => hOmega3 (hEInj (h.trans (map_zero E).symm))
  have hIndexJ : E W ≠ 0 := fun h => hENe (by rw [hEOmega, h, mul_zero])
  have hu : ∀ l, x (evenCoordIndex (T l)) ≠ 0 := fun l => V.thetaCoords_ne_zero d.θ d.hThetaNe3 _
  have hJRel : d.toPair2.logJacobian2 (d.toPair2.x ∘ fun l => evenCoordIndex (T l)) =
      (∏ l, x (evenCoordIndex (T l)))⁻¹ * E W := by
    rw [hW, hE, ← Finset.prod_inv_distrib, ← Matrix.det_mul_column]
    change (Matrix.of fun i j => d.shiftDerivation j (x (evenCoordIndex (T i))) / x (evenCoordIndex (T i))).det = _
    congr 1
    ext i j
    simp only [Matrix.of_apply, hx, tensor_coord_eq_div]
    rw [div_eq_inv_mul]
  set q := (∏ i, aeval x (nb i)) / E W with hqDef2
  have hqPos2 : q ≠ 0 := div_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hONe i) hIndexJ
  set p : Fin (N + 1) → MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ :=
    fun i => hInPolar i * ∏ j ∈ Finset.univ.erase i, nb j with hpDef
  have hq : ∀ i, q * E (ω i) = aeval x (p i) := by
    intro i
    have h1 : q * (scalar3 i * E W) = (∏ j, aeval x (nb j)) * scalar3 i := by
      rw [hqDef2]; field_simp
    rw [hEOmega, h1, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), hpDef]
    simp only [map_mul, map_prod]
    rw [← hnab i]
    ring
  have hp : ∀ i, Bounded2 (4 * (g + 1) ^ 2) (p i) := by
    intro i
    refine polynomial_bound_mono ?_ (bounded_mul44 (hna i) (bounded_prod17 _ nb fun j _ => hnb j))
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.add_sub_cancel]
    have : N * g ≤ g * g := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have hPartitionAux : EffectiveHeights.FormsBounded2 (4 * (g + 1) ^ 2) d.toPair2 (fun l => evenCoordIndex (T l)) 1 a
      fun i => E (ω i) := by
    refine ⟨pairBounded_mono4 (by nlinarith) hAtomCount2.1, by nlinarith, fun i => ?_⟩
    refine ⟨hInPolar i * ∏ l, X (evenCoordIndex (T l)), nb i,
      polynomial_bound_mono ?_ (bounded_mul44 (hna i) (bounded_prod17 _ _ fun l _ => bounded_X _)),
      polynomial_bound_mono (by nlinarith) (hnb i), hONe i, ?_⟩
    · rw [Finset.card_univ, Fintype.card_fin]
      nlinarith
    · have key : aeval x (nb i) * (E (ω i) / ((∏ l, x (evenCoordIndex (T l)))⁻¹ * E W)) =
          aeval x (hInPolar i * ∏ l, X (evenCoordIndex (T l))) := by
        rw [hEOmega, map_mul, map_prod]
        simp only [aeval_X]
        rw [← hnab i]
        have hProdBound : ∏ l, x (evenCoordIndex (T l)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun l _ => hu l
        field_simp
        exact mul_comm _ _
      rw [pow_one, hJRel]
      exact key
  have hFApplied : ∀ i, d.toPair2.IsLogForm2 1 a (E (ω i)) := fun i =>
    hLogBound28 k V D hD d E hE a (ω i) (hω i)
  obtain ⟨c, hc, hCoe⟩ := exists_stalk_lifts_tensor_coords d.θ P hy hy0
  set ρ : V.X.presheaf.stalk P.pt →+* F := P.iso.toRingHom.comp (V.X.residue P.pt).hom with hρ
  set y' : Fin (2 * V.M + 1 + 1) → F := fun j => ρ (c j) with hDecomp4
  have hy' : y' = (y 0)⁻¹ • interleaveWithTheta V.M d.θ y := funext fun j => hCoe j
  have hcx : (fun j => algebraMap _ V.K (c j)) = x := funext hc
  have hRealization : ∀ f : MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ,
      algebraMap _ V.K (aeval c f) = aeval x f := fun f => by rw [← aeval_map_ringHom2, hcx]
  have hSpecializes3 : ∀ f : MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ, aeval x f = 0 →
      aeval y' f = 0 := by
    intro f hf
    have h0 : aeval c f = 0 :=
      IsFractionRing.injective _ V.K (by rw [hRealization, map_zero]; exact hf)
    rw [hDecomp4, aeval_map_ringHom2, h0, map_zero]
  have hspec : Specialises2 d.toPair2.x y' := hSpecializes3
  have hyT : (y' ∘ fun l => evenCoordIndex (T l)) = fun l => y (T l) / y 0 := by
    funext l
    have e1 : (2 * (T l).val) / 2 = (T l).val := by omega
    have e2 : (2 * (T l).val) % 2 = 0 := by omega
    simp only [Function.comp_apply, hy', Pi.smul_apply, smul_eq_mul, interleaveWithTheta, evenCoordIndex, e1,
      e2, pow_zero, mul_one]
    rw [div_eq_inv_mul]
  set s := aeval c (p i₁) * ↑hi₁.unit⁻¹ with hsDef
  have hα0 : algebraMap _ V.K (α i₁) ≠ 0 := (hi₁.map _).ne_zero
  have hs : algebraMap _ V.K s = q * E w := by
    rw [hsDef, map_mul, map_units_inv, IsUnit.unit_spec, hRealization, ← hq, hα i₁, map_smul, smul_eq_mul]
    field_simp
  have hps : ∀ i, aeval c (p i) = α i * s := fun i =>
    IsFractionRing.injective _ V.K (by
      rw [hRealization, ← hq, map_mul, hs, hα i, map_smul, smul_eq_mul]
      ring)
  have hpz : (fun i => aeval y' (p i)) = ρ s • z := by
    funext i
    rw [hDecomp4, aeval_map_ringHom2, hps, map_mul, Pi.smul_apply, smul_eq_mul, hZPow4 i, mul_comm]
    rfl
  have hCases : Exceptional2 (expTower 2 (10 ^ 6 * (4 * (g + 1) ^ 2 + 1))) (fun l => y (T l) / y 0) ∨
      Height.logHeight (fun i => aeval y' (p i)) = Height.logHeight z := by
    by_cases hLowerBound : ρ s = 0
    · left
      have hp1 : aeval x (p i₁) ≠ 0 := by rw [← hq]; exact mul_ne_zero hqPos2 hENe
      have h0 : aeval y' (p i₁) = 0 := by
        have := congrFun hpz i₁
        rw [Pi.smul_apply, hLowerBound, zero_smul] at this
        exact this
      rw [← hyT]
      exact hZeroTerm (4 * (g + 1) ^ 2) V.K F V.dim (2 * V.M + 1 + 1) x (fun l => evenCoordIndex (T l)) (p i₁) y'
        (by nlinarith) d.toPair2.auxProof hAtomCount2.1.2.1 (fun l => algOfSize_mono39 (by nlinarith) (hAtomCount2.1.2.2.1 l))
        (hp i₁) hp1 hspec h0
    · right
      rw [hpz, Height.logHeight_smul_eq_logHeight _ hLowerBound]
  have hThetaMap2 : Exceptional2 g (fun _ : Unit => algebraMap k V.K (d.θ : k)) := by
    refine hconst g V.K (Fin V.dim) (fun l => x (evenCoordIndex (T l))) (algebraMap k V.K (d.θ : k)) hAtomCount2.1.2.1
      (Algebra.IsAlgebraic.isAlgebraic (d.θ : k)).algebraMap ?_
    rw [← cone_of_tensor_pair_one V d.θ]
    exact hAtomCount2.1.2.2.1 ⟨1, by change 1 < 2 * V.M + 1 + 1; omega⟩
  have hThetaNe2 : Exceptional2 g (fun _ : Unit => (d.θ : k)) := by
    obtain ⟨H, h0, hb, hZero⟩ := hThetaMap2
    refine ⟨H, h0, hb, (algebraMap k V.K).injective ?_⟩
    rw [map_zero, ← aeval_map_ringHom2]
    exact hZero
  obtain ⟨hκ, hdisc, -⟩ := hgen g k d.θ d.hThetaNe3 d.hThetaGenerates hThetaNe2
  obtain ⟨hc1, hcBound3⟩ := hcomp g k V D d hThetaNe2 F y (hoff k V D F P y hP hy)
    (fun h => hy0 (by rw [h]; rfl))
  refine ⟨fun i => E (ω i), p, q, y', hPartitionAux, hFApplied, hp, hq, hspec, hyT, hCases, ?_, ?_, hc1, hcBound3,
    hκ, hdisc⟩
  · rw [hy']
    exact truncCount_smul d.toPair2 (interleaveWithTheta V.M d.θ y) (inv_ne_zero hy0)
  · rw [hy', Height.logHeight_smul_eq_logHeight _ (inv_ne_zero hy0)]


private theorem rescale_height_inequality {IsBoundedAlgebraic diagonalEqualizer PointCountHypotheses hScaledBound initialExponent c X ε ε' a κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r)
    (hEpsLe6 : ε' ≤ ε) (hLeOne : ε' ≤ 1) (ha : 0 ≤ a) (hε0 : 0 ≤ ε') (hHeightEq3 : 0 ≤ PointCountHypotheses) (hc : 0 ≤ c)
    (htop : IsBoundedAlgebraic / (κ * r) ≤ ((1 : ℕ) : ℝ) * hScaledBound + (a + ε') * (diagonalEqualizer / (κ * r)) + X)
    (htc : κ * hScaledBound ≤ initialExponent + c) (hHs : diagonalEqualizer ≤ PointCountHypotheses + c * r) :
    IsBoundedAlgebraic / r ≤ initialExponent + (a + ε) * (PointCountHypotheses / r) + (κ * X + c + (a + 1) * c) := by
  have e1 : IsBoundedAlgebraic / r = κ * (IsBoundedAlgebraic / (κ * r)) := by field_simp
  have e2 : κ * (((1 : ℕ) : ℝ) * hScaledBound + (a + ε') * (diagonalEqualizer / (κ * r)) + X) =
      κ * hScaledBound + (a + ε') * (diagonalEqualizer / r) + κ * X := by
    field_simp
    ring
  have h1 := mul_le_mul_of_nonneg_left htop hκ.le
  rw [e2, ← e1] at h1
  have h3 : diagonalEqualizer / r ≤ PointCountHypotheses / r + c := by
    rw [div_add' _ _ _ hr.ne', div_le_div_iff_of_pos_right hr]
    linarith
  have hTLe : (a + ε') * (diagonalEqualizer / r) ≤ (a + ε') * (PointCountHypotheses / r) + (a + ε') * c := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left h3 (by linarith)
  have h4 : (a + ε') * (PointCountHypotheses / r) ≤ (a + ε) * (PointCountHypotheses / r) :=
    mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hHeightEq3 hr.le)
  have h5 : (a + ε') * c ≤ (a + 1) * c := mul_le_mul_of_nonneg_right (by linarith) hc
  linarith


private theorem log_abs_discr_le {k : Type} [Field k] [NumberField k] {c : ℕ}
    (h : |discr k| ≤ c) : Real.log |(discr k : ℝ)| ≤ c := by
  have hpos : (0 : ℝ) < |(discr k : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero k)
  have hc : |(discr k : ℝ)| ≤ c := by exact_mod_cast h
  linarith [Real.log_le_sub_one_of_pos hpos]

private theorem log_abs_discr_nonneg38 (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(discr F : ℝ)| := by
  refine Real.log_nonneg ?_
  have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  exact_mod_cast h

private theorem inv_succ_bound_le (g : ℕ) : 1 / (((4 * (g + 1) ^ 2 : ℕ) : ℝ) + 1) ≤ 1 / ((g : ℝ) + 1) := by
  have h : g ≤ 4 * (g + 1) ^ 2 := by nlinarith
  have h' : (g : ℝ) ≤ ((4 * (g + 1) ^ 2 : ℕ) : ℝ) := by exact_mod_cast h
  gcongr

private theorem auxiliary_epsilon_le_one (g : ℕ) : 1 / (((4 * (g + 1) ^ 2 : ℕ) : ℝ) + 1) ≤ 1 := by
  rw [div_le_one (by positivity)]
  linarith [(Nat.cast_nonneg (4 * (g + 1) ^ 2) : (0 : ℝ) ≤ _)]

private theorem one_add_log_mul_pow_mono {κ g r B B' : ℕ} (hκ : 0 < κ) (hMapEq4 : κ ≤ g) (hr : 1 ≤ r) (hB : B ≤ B') :
    (1 + Real.log ((κ : ℝ) * r)) ^ B ≤ (1 + Real.log ((g : ℝ) * r)) ^ B' := by
  have hOneLeKappaReal : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hKappaRealLe : (κ : ℝ) ≤ g := by exact_mod_cast hMapEq4
  have h1 : (1 : ℝ) ≤ κ * r := by nlinarith
  have h2 : (κ : ℝ) * r ≤ g * r := by nlinarith
  have h0 : 0 ≤ Real.log ((κ : ℝ) * r) := Real.log_nonneg h1
  have h3 : Real.log ((κ : ℝ) * r) ≤ Real.log ((g : ℝ) * r) := Real.log_le_log (by linarith) h2
  calc (1 + Real.log ((κ : ℝ) * r)) ^ B ≤ (1 + Real.log ((g : ℝ) * r)) ^ B :=
        pow_le_pow_left₀ (by linarith) (by linarith) B
    _ ≤ (1 + Real.log ((g : ℝ) * r)) ^ B' := pow_le_pow_right₀ (by linarith) hB

private theorem transfer_pair_bounds_with_majorant (hScaledEq2 : DetPairingExists) (hoff : NonvanishingFormAtPoint) (hLogBound28 : TopFormLogEstimate)
    (hDivEq2 : ∀ (P : Pair) (k : ℕ) (f : P.K), P.IsLogForm2 1 k f → IsDivisorialForm2 P 1 k f) (hconst : SubalgebraRelationTransfer)
    (hZeroTerm : BoundedSpecialization) (hgen : ExplicitIntegralGeneratorBounds) (hcomp : PairHeightCountComparison fun g => g * cubicExpBound g)
    {S E : ℕ → ℕ} (hSE : ∀ {g κ r : ℕ}, κ ≤ g → S (4 * (g + 1) ^ 2 + κ * r) ≤ E (g + r))
    (growth_bound3 : ∀ g, S (4 * (g + 1) ^ 2) ≤ E g)
    (hC : ∀ {g a κ r : ℕ}, a ≤ g → κ ≤ g → κ * S (4 * (g + 1) ^ 2 + κ * r) +
      (g * cubicExpBound g + (a + 1) * (g * cubicExpBound g)) + cubicExpBound g ≤ E (g + r))
    (hCNonneg : ∀ {g a κ : ℕ}, a ≤ g → κ ≤ g →
      κ * S (4 * (g + 1) ^ 2) + (g * cubicExpBound g + (a + 1) * (g * cubicExpBound g)) ≤ E g)
    (hDataZ : ∀ g r, expTower 2 (10 ^ 6 * (4 * (g + 1) ^ 2 + 1)) ≤ E (g + r))
    (hLogSumAddOneNonneg : ∀ g, expTower 2 (10 ^ 6 * (4 * (g + 1) ^ 2 + 1)) ≤ E g) :
    (ProofSteps.chartBoundsStatement S → SharpLogFormHeightBound E) ∧
      (ProofSteps.DivisorialFormHeightBound (fun g _ => S g) (fun g _ d L => logPowerErrorBound (S g) d L) →
        LogFormHeightBoundWith (fun g _ => E g) fun g r L _ => E g * (L / r + (1 + Real.log (g * r)) ^ E g)) := by
  refine ⟨fun hAdditionEstimate => ?_, fun hInjectiveFamily => ?_⟩
  · intro g k _ _ V D d T a N ω hD hω ha hAtomCount2 F _ _ _ P hP y z hy hz hy0
    obtain ⟨f, p, q, y', hPartitionAux, hFApplied, hp, hq, hspec, hyT, hCases, htc, hHs, hc1, hcBound3, hκ, hdisc⟩ :=
      pair_specialization_estimates hScaledEq2 hoff hLogBound28 hconst hZeroTerm hgen hcomp g d T hD hω ha hAtomCount2 P hP hy hz hy0
    have hIndexWeightEq : finrank ℚ k * finrank k F = finrank ℚ F := Module.finrank_mul_finrank ℚ k F
    have hr : 1 ≤ finrank k F := Module.finrank_pos
    have hKappaPos2 : 0 < finrank ℚ k := Module.finrank_pos
    rcases hAdditionEstimate (4 * (g + 1) ^ 2) d.toPair2 _ 1 a (N + 1) f p q hPartitionAux (fun i => hDivEq2 _ _ _ (hFApplied i)) hp hq F y'
      hspec with hex | hineq
    · left
      have hex' : Exceptional2 (S (4 * (g + 1) ^ 2 + finrank ℚ F))
          (fun l => y' (evenCoordIndex (T l))) := hex
      rw [show (fun l => y' (evenCoordIndex (T l))) = fun l => y (T l) / y 0 from hyT] at hex'
      refine exceptional_mono ?_ hex'
      change S _ ≤ E (g + finrank k F)
      rw [← hIndexWeightEq]
      exact hSE hκ
    rcases hCases with hex | hH
    · exact Or.inl (exceptional_mono (hDataZ g _) hex)
    right
    have hIneqAux : Height.logHeight (fun i => aeval y' (p i)) / (finrank ℚ F : ℝ) ≤
        ((1 : ℕ) : ℝ) * d.toPair2.truncCount2 y' +
          ((a : ℝ) + 1 / ((4 * (g + 1) ^ 2 : ℕ) + 1)) * (Height.logHeight y' / finrank ℚ F) +
          (((1 : ℕ) : ℝ) * (Real.log |(discr F : ℝ)| / finrank ℚ F) +
            ((S (4 * (g + 1) ^ 2 + finrank ℚ F) : ℕ) : ℝ)) := hineq
    rw [hH, htc, hHs] at hIneqAux
    have hFinrank4 : (finrank ℚ F : ℝ) = finrank ℚ k * finrank k F := by exact_mod_cast hIndexWeightEq.symm
    rw [hFinrank4] at hIneqAux
    have hMainBound := rescale_height_inequality (ε := 1 / ((g : ℝ) + 1)) (by exact_mod_cast hKappaPos2)
      (by exact_mod_cast hr) (inv_succ_bound_le g) (auxiliary_epsilon_le_one g)
      (Nat.cast_nonneg a) (by positivity) (Height.logHeight_nonneg y) (Nat.cast_nonneg _)
      hIneqAux hc1 hcBound3
    refine hMainBound.trans ?_
    have hLBound := log_abs_discr_le hdisc
    have hTotalBound10 : (finrank ℚ k : ℝ) * ((S (4 * (g + 1) ^ 2 + finrank ℚ k * finrank k F) : ℕ) : ℝ) +
        (((g * cubicExpBound g : ℕ) : ℝ) + ((a : ℝ) + 1) * ((g * cubicExpBound g : ℕ) : ℝ)) +
        ((cubicExpBound g : ℕ) : ℝ) ≤ ((E (g + finrank k F) : ℕ) : ℝ) := by
      exact_mod_cast hC ha hκ
    have hFinrankPos5 : (finrank ℚ k : ℝ) ≠ 0 := by exact_mod_cast hKappaPos2.ne'
    have hrR : (finrank k F : ℝ) ≠ 0 := by exact_mod_cast (by omega : finrank k F ≠ 0)
    have e : (finrank ℚ k : ℝ) * (((1 : ℕ) : ℝ) * (Real.log |(discr F : ℝ)| /
        ((finrank ℚ k : ℝ) * finrank k F))) = Real.log |(discr F : ℝ)| / finrank k F := by
      rw [Nat.cast_one, one_mul]
      field_simp
    have e' : ((S (4 * (g + 1) ^ 2 + finrank ℚ k * finrank k F) : ℕ) : ℝ) =
        ((S (4 * (g + 1) ^ 2 + finrank ℚ F) : ℕ) : ℝ) := by rw [hIndexWeightEq]
    rw [mul_add, e, ← e']
    linarith
  · intro g k _ _ V D d T a N ω hD hω ha hAtomCount2 F _ _ _ P hP y z hy hz hy0
    obtain ⟨f, p, q, y', hPartitionAux, hFApplied, hp, hq, hspec, hyT, hCases, htc, hHs, hc1, hcBound3, hκ, -⟩ :=
      pair_specialization_estimates hScaledEq2 hoff hLogBound28 hconst hZeroTerm hgen hcomp g d T hD hω ha hAtomCount2 P hP hy hz hy0
    have hIndexWeightEq : finrank ℚ k * finrank k F = finrank ℚ F := Module.finrank_mul_finrank ℚ k F
    have hr : 1 ≤ finrank k F := Module.finrank_pos
    have hKappaPos2 : 0 < finrank ℚ k := Module.finrank_pos
    rcases hInjectiveFamily (4 * (g + 1) ^ 2) d.toPair2 _ 1 a (N + 1) f p q hPartitionAux (fun i => hDivEq2 _ _ _ (hFApplied i)) hp hq F y'
      hspec with hex | hineq
    · left
      have hex' : Exceptional2 (S (4 * (g + 1) ^ 2)) (fun l => y' (evenCoordIndex (T l))) := hex
      rw [show (fun l => y' (evenCoordIndex (T l))) = fun l => y (T l) / y 0 from hyT] at hex'
      exact exceptional_mono (growth_bound3 g) hex'
    rcases hCases with hex | hH
    · exact Or.inl (exceptional_mono (hLogSumAddOneNonneg g) hex)
    right
    have hIneqAux : Height.logHeight (fun i => aeval y' (p i)) / (finrank ℚ F : ℝ) ≤
        ((1 : ℕ) : ℝ) * d.toPair2.truncCount2 y' +
          ((a : ℝ) + 1 / ((4 * (g + 1) ^ 2 : ℕ) + 1)) * (Height.logHeight y' / finrank ℚ F) +
          ((S (4 * (g + 1) ^ 2) : ℕ) : ℝ) * (Real.log |(discr F : ℝ)| / finrank ℚ F +
            (1 + Real.log (finrank ℚ F)) ^ S (4 * (g + 1) ^ 2)) := hineq
    rw [hH, htc, hHs] at hIneqAux
    have hFinrank4 : (finrank ℚ F : ℝ) = finrank ℚ k * finrank k F := by exact_mod_cast hIndexWeightEq.symm
    rw [hFinrank4] at hIneqAux
    have hMainBound := rescale_height_inequality (ε := 1 / ((g : ℝ) + 1)) (by exact_mod_cast hKappaPos2)
      (by exact_mod_cast hr) (inv_succ_bound_le g) (auxiliary_epsilon_le_one g)
      (Nat.cast_nonneg a) (by positivity) (Height.logHeight_nonneg y) (Nat.cast_nonneg _)
      hIneqAux hc1 hcBound3
    refine hMainBound.trans ?_
    beta_reduce
    have hL := log_abs_discr_nonneg38 F
    have hBE : ((S (4 * (g + 1) ^ 2) : ℕ) : ℝ) ≤ ((E g : ℕ) : ℝ) := by
      exact_mod_cast growth_bound3 g
    have hcBound : (finrank ℚ k : ℝ) * ((S (4 * (g + 1) ^ 2) : ℕ) : ℝ) +
        (((g * cubicExpBound g : ℕ) : ℝ) + ((a : ℝ) + 1) * ((g * cubicExpBound g : ℕ) : ℝ)) ≤
        ((E g : ℕ) : ℝ) := by
      exact_mod_cast hCNonneg ha hκ
    have hP := one_add_log_mul_pow_mono hKappaPos2 hκ hr (growth_bound3 g)
    have hLogBound2 : (1 : ℝ) ≤ 1 + Real.log ((g : ℝ) * finrank k F) := by
      have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hKappaPos2.trans_le hκ
      have hr1 : (1 : ℝ) ≤ finrank k F := by exact_mod_cast hr
      linarith [Real.log_nonneg (by nlinarith : (1 : ℝ) ≤ (g : ℝ) * finrank k F)]
    have hP2 : (1 : ℝ) ≤ (1 + Real.log ((g : ℝ) * finrank k F)) ^ E g := one_le_pow₀ hLogBound2
    have hFinrankPos5 : (0 : ℝ) < finrank ℚ k := by exact_mod_cast hKappaPos2
    have hrR : (0 : ℝ) < finrank k F := by exact_mod_cast hr
    have hc0 : (0 : ℝ) ≤ ((g * cubicExpBound g : ℕ) : ℝ) := Nat.cast_nonneg _
    have hB0 : (0 : ℝ) ≤ ((S (4 * (g + 1) ^ 2) : ℕ) : ℝ) := Nat.cast_nonneg _
    have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
    have hCastNeZero5 : (finrank ℚ k : ℝ) ≠ 0 := hFinrankPos5.ne'
    have hrNeZero : (finrank k F : ℝ) ≠ 0 := hrR.ne'
    have e0 : (finrank ℚ k : ℝ) * (Real.log |(discr F : ℝ)| / ((finrank ℚ k : ℝ) * finrank k F)) =
        Real.log |(discr F : ℝ)| / finrank k F := by field_simp
    have e : (finrank ℚ k : ℝ) * (((S (4 * (g + 1) ^ 2) : ℕ) : ℝ) * (Real.log |(discr F : ℝ)| /
        ((finrank ℚ k : ℝ) * finrank k F) + (1 + Real.log ((finrank ℚ k : ℝ) * finrank k F)) ^
          S (4 * (g + 1) ^ 2))) =
        ((S (4 * (g + 1) ^ 2) : ℕ) : ℝ) * (Real.log |(discr F : ℝ)| / finrank k F) +
        (finrank ℚ k : ℝ) * ((S (4 * (g + 1) ^ 2) : ℕ) : ℝ) *
          (1 + Real.log ((finrank ℚ k : ℝ) * finrank k F)) ^ S (4 * (g + 1) ^ 2) := by
      rw [← e0]; ring
    rw [e]
    have hLr : 0 ≤ Real.log |(discr F : ℝ)| / finrank k F := div_nonneg hL hrR.le
    have h1 := mul_le_mul_of_nonneg_left hP (mul_nonneg hFinrankPos5.le hB0)
    have h2 := mul_le_mul_of_nonneg_right hBE hLr
    have h3 := mul_le_mul_of_nonneg_right hcBound (zero_le_one.trans hP2)
    have h4 : ((g * cubicExpBound g : ℕ) : ℝ) + ((a : ℝ) + 1) * ((g * cubicExpBound g : ℕ) : ℝ) ≤
        (((g * cubicExpBound g : ℕ) : ℝ) + ((a : ℝ) + 1) * ((g * cubicExpBound g : ℕ) : ℝ)) *
          (1 + Real.log ((g : ℝ) * finrank k F)) ^ E g :=
      le_mul_of_one_le_right (add_nonneg hc0 (mul_nonneg (by linarith) hc0)) hP2
    nlinarith

theorem transfer_pair_bounds_to_varieties : LogFormHeightBoundsFromInputs := fun hScaledEq2 hoff hLogBound28 hDivEq2 hconst hZeroTerm hgen hcomp =>
  transfer_pair_bounds_with_majorant hScaledEq2 hoff hLogBound28 hDivEq2 hconst hZeroTerm hgen hcomp (fun hκ => bound_le_tower hκ) inner_tower_le_tower_bound
    (fun ha hκ => tower_bound_sum_le ha hκ) (fun ha hκ => budget_le_tower_bound_rank_zero ha hκ)
    (fun g r => (small_tower_le_tower_bound g).trans (tower_bound_mono (Nat.le_add_right g r))) small_tower_le_tower_bound

end ArithmeticCore.VarietyHeights
