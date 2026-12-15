/- Reading edition
Descends separating homogeneous relations to a number field with explicit height bounds
and combines bounded torsion data to construct small standard certificates.
-/

import P.Periods.T.ThetaCertificatesForPeriodRepresentations
import P.Periods.B.BoundedHeightTorsionPresentation

section

open ArithBounds ArithBounds.IsArithmeticSubgroup ArithBounds.Embedding6 ArithBounds.CoordinateBoundParameters
namespace Reduction24

open MvPolynomial Height Module

variable {g k M B B' : ℕ} {C ι : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)}
    {X : GaloisThetaSystem2 g k C Γ} {ω : ℂ}
  {ψ : ι → RealCoordinatePair (Fin g) → ℂ}

theorem GaloisThetaSystem2.IsAdapted6.exists_bounded_separating_relation [Fintype ι] [DecidableEq ι] (s : X.IsAdapted6 ψ) {r : ℕ}
    (M₀ : M ≠ 0) (hM : 16 * k * r * k ∣ M) (h : X.IsAdmissible16 M B ω) (low : ∀ i,
      X.HasBoundedTorsionValues M B' (ψ i)) {K : Type} [Field K]
    [NumberField K] (e : K →+* ℂ) (fixed : ∀ z, IsAlgebraic ℚ z → (∀ σ : Γ, σ.1 z = z) →
      z ∈ e.range)
    {w y : (Fin r → ι) → ℂ} (zero : ∀ x, ∑ μ, w μ * ∏ j, ψ (μ j) x = 0) (ne : ∑ μ, w μ * y μ ≠ 0) :
    ∃ v : (Fin r → ι) → K, (∀ x, ∑ μ, e (v μ) * ∏ j, ψ (μ j) x = 0) ∧ ∑ μ, e (v μ) * y μ ≠ 0 ∧ ∀ μ,
        logHeight₁ (v μ) ≤ ((Fintype.card ι ^ r) ^ 2 * (nestedBound3 B (r * B') + 1) * finrank ℚ K :
          ℕ) := by
  obtain ⟨n, hn, a, ha⟩ := exists_invariant_orbit_sums_spanning h.orbit
  let T := {x // X.map (M • x) = 0}
  let row : T → (Fin r → ι) → ℂ := fun x μ => ∏ j, ψ (μ j) x
  have conj : ∀ (σ : Γ) (x : T), ∃ x' : T, ∀ μ, σ.1 (row x μ) = row x' μ := fun σ x => by
    obtain ⟨x', h₁, h₂⟩ := GaloisThetaSystem2.exists_preimage_galois_value2 σ⁻¹ M₀ x.2
    refine ⟨⟨x', h₁⟩, fun μ => (map_prod _ _ _).trans (Finset.prod_congr rfl fun j _ => ?_)⟩
    rw [h₂ _ _ (s.isLatticeTheta_conjugate_self _ _)]
    exact σ.1.apply_symm_apply _
  have traces :=
    fun x : T => ha ((Fin r → ι) → ℂ) (fun σ => σ.1.toAddMonoidHom.compLeft _) (fun _ _ _ => rfl)
    (fun σ c v => funext fun μ => map_mul σ.1 c (v μ)) (row x) fun σ hσ => funext fun μ =>
      (map_prod σ.1 _ _).trans (Finset.prod_congr rfl fun j _ =>
        ((s.isLatticeTheta_conjugate_self σ _).eval_eq_of_fixed_torsion M₀ (h.fixed σ hσ) x.2).symm)
  let t : T × Fin n → (Fin r → ι) → ℂ := fun l μ => ∑ j, (a j).1 ω ^ (l.2 : ℕ) * (a j).1 (row l.1 μ)
  have ht : ∀ l, t l = ∑ j, (a j).1 ω ^ (l.2 : ℕ) • (a j).1.toAddMonoidHom.compLeft _ (row l.1) :=
    fun l =>
    funext fun μ => by rw [Finset.sum_apply]; rfl
  have hProp : ∀ l μ, HasBoundedHeight2 (nestedBound3 B (r * B')) (t l μ) := fun l μ =>
    HasBoundedHeight2.trace hn (l.2.2.le.trans hn) (fun j => h.low.map _) fun j =>
      (Nat.cast_mul (α := ℝ) r B' ▸ HasBoundedHeight2.abelianProd fun i => (low (μ i)).low _ l.1.2).map _
  choose ρ hρ using fun l μ => fixed (t l μ) (hProp l μ).isAlgebraic2 fun σ => by
    have := congrFun ((traces l.1).1 l.2 σ) μ
    rwa [← ht l] at this
  obtain ⟨v, h₁, h₂, ⟨μ₀, h₃⟩, h₄⟩ := BoxCounting.exists_bounded_kernel_separator e ρ (by positivity)
    (fun l => log_height_le_of_coord_bounds (i := e) fun μ => hρ l μ ▸ hProp l μ) y w (fun l => by
      choose x hx using fun j => conj (a j) l.1
      simp only [hρ, t, hx, Finset.mul_sum, mul_left_comm (w _)]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun j _ => by rw [← Finset.mul_sum, zero, mul_zero]) ne
  refine ⟨v, fun x => ?_, h₂, fun μ => ?_⟩
  · have hom : (∑ μ, MvPolynomial.C (e (v μ)) * ∏ j,
      MvPolynomial.X (μ j) : MvPolynomial ι ℂ).IsHomogeneous r :=
      IsHomogeneous.sum _ _ _ fun μ _ => IsHomogeneous.C_mul (by
        simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ =>
          isHomogeneous_X ℂ (μ j)) _
    have sec := PeriodicThetaForm.eval (w := 1) (x := fun x i => ψ i x) (fun i =>
      (s.isTheta i).toSection2) hom
    simp only [map_sum, map_mul, eval_C, map_prod, eval_X] at sec
    refine congrFun (GaloisThetaSystem2.eq_zero_of_vanishes_on_torsion sec M₀ hM fun x hx => ?_) x
    let L : ((Fin r → ι) → ℂ) →ₗ[ℂ] ℂ := Fintype.linearCombination ℂ fun μ => e (v μ)
    have : row ⟨x, hx⟩ ∈ LinearMap.ker L := Submodule.span_le.2 (by
      rintro _ ⟨i, rfl⟩
      have := congrArg e (h₁ (⟨x, hx⟩, i))
      simp only [map_sum, map_mul, hρ, map_zero] at this
      refine (congrArg L (ht (⟨x, hx⟩, i))).symm.trans ?_
      rw [← this, Fintype.linearCombination_apply]
      exact Finset.sum_congr rfl fun μ _ => mul_comm _ _) (traces ⟨x, hx⟩).2
    rw [LinearMap.mem_ker, Fintype.linearCombination_apply] at this
    exact (Finset.sum_congr rfl fun μ _ => mul_comm _ _).trans this
  · have e₁ : ![v μ, 1] = v ∘ ![μ, μ₀] := by
      ext i
      fin_cases i <;> simp [h₃]
    rw [logHeight₁_eq_logHeight, e₁]
    refine ((logHeight_comp_le _ _).trans h₄).trans_eq ?_
    rw [Fintype.card_fun, Fintype.card_fin]
    push_cast
    ring

open IntermediateField in
theorem exists_bounded_stabilizer_field {K : AlgebraicIntermediateField2} [NumberField K] (e : AlgebraicClosureRat →+* ℂ)
    (alg : IsAlgebraic ℚ ω)
    (orbit : (Set.range fun σ : pointwiseFixingSubgroup2 (e '' K) => σ.1 ω).encard ≤ B) :
      ∃ (L : AlgebraicIntermediateField2) (_ : NumberField L), K ≤ L ∧
      finrank ℚ L ≤ finrank ℚ K * B ∧ ∀ z, IsAlgebraic ℚ z → (∀ σ : pointwiseFixingSubgroup2 (e '' K),
        σ.1 ω = ω → σ.1 z = z) →
        ∃ y ∈ L, e y = z := by
  classical
  obtain ⟨a, rfl⟩ := Embedding6.exists_preimage_of_is_algebraic e alg
  have := AlgebraicClosure.isAlgebraic ℚ
  have : Algebra.IsAlgebraic K AlgebraicClosureRat := .tower_top (K := ℚ) K
  have int : IsIntegral K a := Algebra.IsIntegral.isIntegral a
  have := adjoin.finiteDimensional int
  have num : NumberField K⟮a⟯ := .of_module_finite K _
  have le : K ≤ K⟮a⟯.restrictScalars ℚ := fun z m => K⟮a⟯.algebraMap_mem ⟨z, m⟩
  refine ⟨K⟮a⟯.restrictScalars ℚ, num, le, (finrank_mul_finrank ℚ K K⟮a⟯).symm.trans_le
    (Nat.mul_le_mul_left _ ?_), fun z hz h => ?_⟩
  · rw [adjoin.finrank int, ← Polynomial.card_rootSet_eq_natDegree (K := AlgebraicClosureRat)
      (minpoly.irreducible int).separable
      (IsAlgClosed.splits _), ← Nat.cast_le (α := ℕ∞), Set.coe_fintypeCard,
        ← e.injective.encard_image]
    refine (Set.encard_le_encard ?_).trans orbit
    rintro _ ⟨z, m, rfl⟩
    have : Normal K AlgebraicClosureRat := (IsAlgClosure.mk inferInstance inferInstance).normal
    obtain ⟨γ, rfl⟩ :=
      minpoly.exists_algEquiv_of_root' int.isAlgebraic (Polynomial.aeval_eq_zero_of_mem_rootSet m)
    obtain ⟨σ, hσ⟩ := exists_complex_aut_lifting_aut e γ.toRingEquiv
    exact ⟨⟨σ, by rintro _ ⟨x, hx, rfl⟩; exact (hσ x).trans (congrArg e (γ.commutes ⟨x, hx⟩))⟩,
      hσ a⟩
  · obtain ⟨y, hy⟩ := @mem_range_of_fixed_by_fixingSubgroup (K⟮a⟯.restrictScalars ℚ) num e z hz fun σ =>
      h ⟨σ.1, fun x ⟨u, m, q⟩ => σ.2 x ⟨u, le m, q⟩⟩ (σ.2 _ ⟨a, mem_adjoin_simple_self K a, rfl⟩)
    exact ⟨y, y.2, hy⟩

end Reduction24

end

section

open ArithBounds ArithBounds.IsArithmeticSubgroup ArithBounds.EffectiveBounds ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix Module NumberField Height MvPolynomial

variable {K : AlgebraicIntermediateField2} [NumberField K] {A : AbelianVariety5 K} {e : AlgebraicClosureRat →+* ℂ} {g k m n B : ℕ}
    {F : AnalyticUniformization2 A e g}
  {X : GaloisThetaSystem2 g k (Points4 A (e.comp (algebraMap K AlgebraicClosureRat))) (pointwiseFixingSubgroup2 (e '' K))} {ω c : ℂ}
    {ψ : Fin m → RealCoordinatePair (Fin g) → ℂ}

theorem GaloisThetaSystem2.IsAdapted6.exists_bounded_height_relation_basis (s : X.IsAdapted6 ψ) {r M B' : ℕ} (M₀ : M ≠ 0)
    (hM : 16 * k * r * k ∣ M)
    (h : X.IsAdmissible16 M B ω) (low : ∀ i, X.HasBoundedTorsionValues M B' (ψ i)) :
      ∃ S : List ((Fin r → Fin m) → AlgebraicClosureRat), S.length ≤ m ^ r ∧
      (∀ Q ∈ S, ∀ μ, ∃ x : K, x = Q μ ∧
        logHeight₁ x ≤ ((m ^ r) ^ 2 * (nestedBound3 B (r * B') + 1) * finrank ℚ K : ℕ)) ∧
      ∀ v, (∀ x, ∑ μ, e (v μ) * ∏ j, ψ (μ j) x = 0) ↔ v ∈ Submodule.span AlgebraicClosureRat {Q | Q ∈ S} := by
  obtain ⟨T, le, span, ind⟩ := exists_linearIndependent AlgebraicClosureRat {Q : (Fin r → Fin m) → AlgebraicClosureRat |
    (∀ x, ∑ μ, e (Q μ) * ∏ j, ψ (μ j) x = 0) ∧ ∀ μ, ∃ x : K, x = Q μ ∧
      logHeight₁ x ≤ ((m ^ r) ^ 2 * (nestedBound3 B (r * B') + 1) * finrank ℚ K : ℕ)}
  obtain ⟨T, rfl⟩ := ind.setFinite.exists_finset_coe
  refine ⟨T.toList, T.length_toList.trans_le (ind.finset_card_le_finrank.trans_eq (by simp)),
    fun Q q => (le (Finset.mem_toList.1 q)).2, fun v => ?_⟩
  simp only [Finset.mem_toList]
  rw [show Submodule.span AlgebraicClosureRat {Q | Q ∈ T} = _ from span]
  refine ⟨fun z => by_contra fun o => ?_, fun q x => ?_⟩
  · obtain ⟨φ, φ₀, φ₁⟩ := Submodule.exists_dual_map_eq_bot_of_notMem o inferInstance
    have val (u) : e (φ u) = ∑ μ, e (u μ) * e (φ fun j => if μ = j then 1 else 0) := by
      rw [φ.pi_apply_eq_sum_univ, map_sum]
      simp only [smul_eq_mul, map_mul]
    obtain ⟨u, u₀, u₁, secondVolume⟩ := s.exists_bounded_separating_relation M₀ hM h low (e.comp (algebraMap K AlgebraicClosureRat))
      (fun _ => mem_range_of_fixed_by_fixingSubgroup e) z (val v ▸ (map_ne_zero e).2 φ₀)
    rw [Fintype.card_fin] at secondVolume
    exact u₁ ((val fun μ => u μ).symm.trans ((map_eq_zero e).2 (φ₁.le ⟨_, Submodule.subset_span
      ⟨u₀, fun μ => ⟨_, rfl, secondVolume μ⟩⟩, rfl⟩)))
  · induction q using Submodule.span_induction with
    | mem _ h => exact h.1 x
    | zero => simp
    | add _ _ _ _ a b => simp [add_mul, Finset.sum_add_distrib, a, b]
    | smul _ _ _ a => simp [mul_assoc, ← Finset.mul_sum, a]

theorem GaloisThetaSystem2.exists_field_extension_containing_theta {M : ℕ} (M₀ : M ≠ 0) (d : 16 * k ∣ M) (L : AlgebraicIntermediateField2) [NumberField L]
    (low : ∀ b x, X.map ((M * k) • x) = 0 → ∃ y ∈ L, e y = c * X.translatedTheta b x ∧ HasBoundedHeight2 B (e y)) :
    ∃ (L' : AlgebraicIntermediateField2) (_ : NumberField L'), L ≤ L' ∧ finrank ℚ L' ≤ finrank ℚ L * (2 * M ^ 2) ∧
      ∀ l b, ∃ y ∈ L', e y = c * thetaCoordinate2 (16 * k) X.Ω (scaledLatticePoint M l) b ∧ HasBoundedHeight2 B (e y) := by
  have := NeZero.mk (ne_zero_of_dvd_ne_zero M₀ d)
  obtain ⟨ε, hε⟩ := oddChar.exists_algebraic_exp_pi_i_lift e
  obtain ⟨ζ, hζ⟩ : ∃ ζ, e ζ = expPiI (1 / M ^ 2) := ⟨ε (1 / M ^ 2), (hε _).trans (by simp)⟩
  have one : ζ ^ (2 * M ^ 2) = 1 := e.injective (by
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    rw [map_pow, hζ, map_one, ← zpow_natCast, ← expPiI_intCast_mul,
      exp_pi_i_eq_of_add_two_int (t := 0) 1 (by push_cast; field_simp; ring), exp_pi_i_zero])
  obtain ⟨L', _, le, mem, deg, -⟩ := TorsionTower.exists_bounded_extension_root_of_unity (K := L) (by positivity) one
  refine ⟨L', ‹_›, le, deg, fun l b => ?_⟩
  obtain ⟨j, r, v⟩ := exists_theta_torsion_eq_thetaNull X.isPeriodMatrix M₀ d l b
  obtain ⟨y, hy, q, a⟩ := low 0 (boundedToRealPair r) (by
    rw [torsion_point_eq_inv_smul_lattice, mul_comm, mul_smul, ← Nat.cast_smul_eq_nsmul ℝ M,
      smul_inv_smul₀ (Nat.cast_ne_zero.2 M₀), X.exponent])
  have p0 : boundedToRealPair (0 : BoundedCoordinatePair (Fin g) (16 * k)) = 0 := by
    ext <;> simp [boundedToRealPair]
  have root : HasBoundedHeight2 0 (e (ζ ^ j)) := ⟨L', _, _, e.comp (algebraMap L' AlgebraicClosureRat), ⟨ζ, mem⟩ ^ j, by
    simp, by
    rw [logHeight₁_zpow, (mul_eq_zero.1 ((logHeight₁_pow _ (2 * M ^ 2)).symm.trans (by
      rw [show (⟨ζ, mem⟩ : L') ^ _ = 1 from Subtype.ext one, logHeight₁_one]))).resolve_left (by
        positivity)]
    simp⟩
  refine ⟨ζ ^ j * y, mul_mem (zpow_mem mem j) (le hy), ?_, by
    simpa only [map_mul, zero_add] using root.mul a⟩
  rw [map_mul, map_zpow₀, hζ, q, v, mul_left_comm, GaloisThetaSystem2.translatedTheta, p0,
    ite_eq_left (show IsInDualLattice _ _ from fun _ _ => ⟨0, by simp [symplecticPairing3]⟩)]
  simp [twisted_translate, symplecticPairing3, exp_pi_i_zero, thetaNullValue]

theorem GaloisThetaSystem2.mem_kernel_iff_pairing_dvd (b : BoundedCoordinatePair (Fin g) (16 * k)) :
    IsInDualLattice X.map.ker ((16 : ℝ) • boundedToRealPair b) ↔ ∀ a : BoundedCoordinatePair (Fin g) k,
    X.map (integerToRealPair (integerRepresentatives a)) = 0 →
      (k : ℤ) ∣ (integerRepresentatives b).1 ⬝ᵥ (integerRepresentatives a).2 - (integerRepresentatives b).2 ⬝ᵥ
      (integerRepresentatives a).1 := by
  have := NeZero.mk X.ne_zero
  have k₀ : (k : ℝ) ≠ 0 := NeZero.ne _
  have key (l) : (∃ n : ℤ, symplecticPairing3 ((16 : ℝ) • boundedToRealPair b) (integerToRealPair l) = n) ↔
    (k : ℤ) ∣ (integerRepresentatives b).1 ⬝ᵥ l.2 - (integerRepresentatives b).2 ⬝ᵥ l.1 := by
    rw [torsion_point_eq_inv_smul_lattice, smul_smul, symplectic_smul_left,
      symplectic_lattice_pair, show (16 : ℝ) * _ = (k : ℝ)⁻¹ by
        push_cast; field_simp]
    exact exists_congr fun n => (inv_mul_eq_iff_eq_mul₀ k₀).trans (by norm_cast)
  refine ⟨fun h a o => (key _).1 (h _ o), fun h y o => ?_⟩
  obtain ⟨l, rfl⟩ := X.integral y o
  obtain ⟨a, ha⟩ := exists_residue_translation (m := k) l
  obtain ⟨q, hq⟩ := ha 0
  rw [show integerRepresentatives (0 : BoundedCoordinatePair (Fin g) k) = 0 from rfl, zero_add, zero_add] at hq
  rw [hq, AddMonoidHom.mem_ker, lattice_cast_add, lattice_cast_zsmul, Int.cast_natCast,
    Nat.cast_smul_eq_nsmul, map_add, X.exponent,
    add_zero] at o
  rw [key, hq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, dotProduct_add,
    dotProduct_add,
    dotProduct_smul, dotProduct_smul, add_sub_add_comm, ← smul_sub]
  exact (h a o).add (dvd_mul_right _ _)

def ThetaCertificate2.Certifies (C : ThetaCertificate2 g k m) (A : AbelianVariety5 K) : Prop :=
  (∃ (e : _) (F : AnalyticUniformization2 A e g) (Ω : _),
  IsCommensuratePeriodLattice F.exp.ker Ω k ∧ RepresentsPoint3 e C.thetaNullValue (Reduction24.thetaNullValue 8 Ω)) ∧ ∀ l, ∀ a ∈ C.classes,
    ∀ t,
    integerRepresentatives l = (4 * certificateDenominator g k) • (integerRepresentatives a + k • t) → ∀ i j (s : absoluteFixingGroup2 K),
      (∀ P : GeometricPoints2 A, 4 ^ 2 • P = 0 → s • P = P) →
        s.1 (C.value i l / C.value j l) = C.value i l / C.value j l

theorem exists_small_standard_certificate (frames : HasGaloisTorsionLaws) (linear : GaloisIntertwinerLifts) (thetaReduction2 : GoodReductionThetaCriterion)
    (latticeSpanning : LatticeThetaSpanning) (cover : F.CoversSystem X) {b D H : ℕ} (hg : g ≤ b) (hn : 2 ≤ n)
      (hK : finrank ℚ K ≤ n)
    (hPointwise27 : ∀ z ∈ K, InertiaFixesTorsionAbove n z) (good : HasBoundedReduction g n A) (c₀ : c ≠ 0)
      (h : X.IsAdmissible16 (presentationTorsionLevel g k) B ω)
    (low : ∀ b, X.HasBoundedTorsionValues (presentationTorsionLevel g k) B (c • X.translatedTheta b) ∧ ∀ σ : RingAut ℂ, σ ω = ω →
      ∀ x, X.map (presentationTorsionLevel g k • x) = 0 → σ (c * X.translatedTheta b x) = c * X.translatedTheta b x)
    (hD : degreeHeightBound2 b n k B + n * B * (2 * presentationTorsionLevel b k ^ 2) + B = D) (hH : 3 ^ (D * D) = H) :
    ∃ m, ∃ C : ThetaCertificate2 g k m, C.IsValidCertificate3 K n ∧
      C.Small2 ((H * H) ^ H * 2 ^ H * H ^ H + H + (k + D + D)) ∧
      C.PresentsVariety2 A ∧ C.Certifies A := by
  have k₀ := X.ne_zero
  have M₀ : presentationTorsionLevel g k ≠ 0 := by
    unfold presentationTorsionLevel relationDegree2
    positivity
  obtain ⟨m, hm, ψ, s, hψ⟩ :=
    GaloisThetaSystem2.exists_bounded_invariant_system M₀ (Nat.mul_dvd_mul_right (dvd_mul_right _ _) k) h c₀
    (fun b => (low b).1) fun b σ => (low b).2 σ.1
  obtain ⟨f, Λ, model⟩ := s.exists_importedModel
  obtain ⟨A', ch, iso, origin, points⟩ :=
    chart_points_iff_theta frames linear cover s model fun i => (hψ i).hTorsionAlgebraic
  have zero : X.map (presentationTorsionLevel g k • 0) = 0 := by simp
  choose o ho using fun i =>
    mem_range_of_fixed_by_fixingSubgroup (K := K) e ((hψ i).low 0 zero).isAlgebraic2 fun σ => by
    simpa using s.isLatticeTheta_conjugate_self σ i 1 0 0 one_ne_zero (by simp) (by simp)
  replace hm : m ≤ (16 * k) ^ (2 * b) * B :=
    hm.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))
  have hr := theta_dimension_bound_mono (N := 16 * k) (by omega) hg
  have T₀ : certificateDenominator g k ≠ 0 := left_ne_zero_of_mul M₀
  have tor (l) : X.map (presentationTorsionLevel g k • scaledLatticePoint (certificateDenominator g k) l) = 0 := by
    rw [scaledLatticePoint, show presentationTorsionLevel g k = k * certificateDenominator g k from mul_comm _ _, mul_smul,
      ← Nat.cast_smul_eq_nsmul ℝ (certificateDenominator g k), smul_inv_smul₀ (Nat.cast_ne_zero.2 T₀),
        X.exponent]
  obtain ⟨L₀, _, -, hLowBound, mem⟩ := exists_bounded_stabilizer_field e h.low.isAlgebraic2 h.orbit
  obtain ⟨L, _, le, deg, table⟩ :=
    X.exists_field_extension_containing_theta (B := B) (c := c) T₀ (dvd_mul_right _ _) L₀ fun a x hx =>
    (mem _ ((low a).1.low x hx).isAlgebraic2 fun σ q => (low a).2 σ.1 q x hx).imp fun y q =>
      ⟨q.1, q.2, by rw [q.2]; exact (low a).1.low x hx⟩
  choose w w₁ w₂ w₃ using table
  choose v v₁ v₂ using fun i l => mem _ ((hψ i).low _ (tor l)).isAlgebraic2 fun σ q =>
    ((s.isLatticeTheta_conjugate_self σ i).eval_eq_of_fixed_torsion M₀ (h.fixed σ q) (tor l)).symm
  obtain ⟨S, len, rat, ker⟩ := s.exists_bounded_height_relation_basis M₀ dvd_rfl h hψ
  have t0 : scaledLatticePoint (ν := Fin g) (certificateDenominator g k) 0 = 0 := by ext <;> simp [scaledLatticePoint, integerToRealPair]
  have bound_of_combined_polynomial_families (a : BoundedCoordinatePair (Fin g) 8) (a') (q : integerRepresentatives a' = (2 * k) • integerRepresentatives a) :
    e (w 0 a') = c * thetaNullValue 8 X.Ω a := by
    have : boundedToRealPair a' = boundedToRealPair a := by
      rw [torsion_point_eq_inv_smul_lattice, torsion_point_eq_inv_smul_lattice, q,
        ← natCast_zsmul, lattice_cast_zsmul, smul_smul]
      congr 1
      push_cast
      field_simp
      norm_num
    simp [w₂, t0, theta_coord_eq_translate X.isPeriodMatrix, twisted_translate, symplecticPairing3, exp_pi_i_zero,
      thetaNullValue, this]
  have lt (a : Fin 8) : 2 * k * a < 16 * k := by nlinarith [a.2, k₀.bot_lt]
  choose y hy using fun a : BoundedCoordinatePair (Fin g) 8 =>
    (⟨_, bound_of_combined_polynomial_families a (fun i => ⟨_, lt (a.1 i)⟩, fun i => ⟨_, lt (a.2 i)⟩)
    (by ext <;> simp [integerRepresentatives])⟩ : ∃ y, e y = c * thetaNullValue 8 X.Ω a)
  let R := LinearMap.funLeft ℂ ℂ fun l : BoundedCoordinatePair (Fin g) (16 * k * certificateDenominator g k) =>
    scaledLatticePoint (certificateDenominator g k) (integerRepresentatives l)
  have col (a) (d : IsInDualLattice X.map.ker ((16 : ℝ) • boundedToRealPair a)) :
    (e ∘ fun l => w (integerRepresentatives l) a) = c • R (X.translatedTheta a) :=
    funext fun l => (w₂ _ _).trans (by
      rw [theta_coord_eq_translate X.isPeriodMatrix, GaloisThetaSystem2.translatedTheta, ite_eq_left d]; rfl)
  have val (i) : (e ∘ fun l => v i (integerRepresentatives l)) = R (ψ i) := funext fun l => v₂ _ _
  have form (u : (Fin (relationDegree2 g (16 * k)) → Fin m) → AlgebraicClosureRat) (z : Fin m → AlgebraicClosureRat) :
      e (∑ μ, u μ * ∏ j, z (μ j)) = ∑ μ, e (u μ) * ∏ j, (e ∘ z) (μ j) := by simp
  have := NeZero.mk k₀
  have rep : RepresentsPoint3 e y (thetaNullValue 8 X.Ω) := ⟨c⁻¹, inv_ne_zero c₀, funext fun a => by simp [hy, c₀]⟩
  have fix (l : BoundedCoordinatePair (Fin g) (16 * k * certificateDenominator g k)) (a : BoundedCoordinatePair (Fin g) k)
    (ha : X.map (integerToRealPair (integerRepresentatives a)) = 0) (t)
      (q : integerRepresentatives l = (4 * certificateDenominator g k) • (integerRepresentatives a + k • t)) (i j)
        (γ : absoluteFixingGroup2 K)
      (p : ∀ P : GeometricPoints2 A, 4 ^ 2 • P = 0 → γ • P = P) :
      γ.1 (v i (integerRepresentatives l) / v j (integerRepresentatives l)) = v i (integerRepresentatives l) / v j
        (integerRepresentatives l) := by
    have z (i) := cover.fixedPoints2 (s.isLatticeTheta_conjugate_self · i) (x := integerToRealPair (integerRepresentatives a + k • t)) (by
      rw [lattice_cast_add, ← natCast_zsmul, lattice_cast_zsmul, Int.cast_natCast,
        Nat.cast_smul_eq_nsmul, map_add, X.exponent,
        add_zero]
      exact ha) ((v₂ i (integerRepresentatives l)).trans (congrArg _ (by
        rw [q, scaledLatticePoint, ← natCast_zsmul, lattice_cast_zsmul, smul_smul,
          ← Nat.cast_smul_eq_nsmul ℝ 4]
        congr 1
        push_cast
        field_simp))) γ p
    rw [map_div₀, z, z]
  refine ⟨m, ⟨{a | X.map (integerToRealPair (integerRepresentatives a)) = 0}, fun l => w (integerRepresentatives l), y,
    fun i l => v i (integerRepresentatives l), fun i => o i, S⟩,
    ⟨k₀, ⟨0, (congrArg _ (by ext <;> simp [integerToRealPair, integerRepresentatives])).trans (map_zero _), rfl⟩,
      ⟨e, _, c⁻¹, X.isPeriodMatrix, inv_ne_zero c₀, fun l a => by rw [w₂, inv_mul_cancel_left₀ c₀]⟩,
      le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_), fun u => .trans ⟨fun z x => ?_,
        fun z l => ?_⟩ (ker u),
      ⟨fun i => (o i).2, fun Q q μ => (rat Q q μ).elim fun x p => p.1 ▸ x.2⟩, fun l q => ?_,
      ((thetaReduction2 K A e g F _ k n y hn k₀ cover.exp_ker_compatible rep).1 good).1, fun l a ha t q i j =>
        bounded_of_fixed_by_torsion_stabilizer hn hPointwise27 good.2 (fix l a ha t q i j)⟩, ?_, ?_,
          ⟨e, F, _, cover.exp_ker_compatible, rep⟩, fix⟩
  · rintro _ ⟨i, rfl⟩
    refine mem_span_of_embedding_mem_span e (val i ▸ Submodule.mem_comap.1 (Submodule.span_le.2 ?_
      (latticeSpanning _ _ _ _ X _ (s.isTheta i))))
    rintro _ ⟨a, rfl⟩
    by_cases d : IsInDualLattice X.map.ker ((16 : ℝ) • boundedToRealPair a)
    · exact Submodule.mem_comap.2 ((Submodule.smul_mem_iff _ c₀).1
        (Submodule.subset_span ⟨_, ⟨a, (X.mem_kernel_iff_pairing_dvd a).1 d, rfl⟩, col a d⟩))
    · rw [GaloisThetaSystem2.translatedTheta, ite_eq_right d]
      exact zero_mem _
  · rintro _ ⟨a, d, rfl⟩
    refine mem_span_of_embedding_mem_span e (col a ((X.mem_kernel_iff_pairing_dvd a).2 d) ▸ Submodule.smul_mem _ _
      (Submodule.mem_comap.1 (Submodule.span_le.2 ?_ (s.hSpanning4 a))))
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨_, ⟨i, rfl⟩, val i⟩
  · have hom : (∑ μ, C (e (u μ)) * ∏ j, MvPolynomial.X (μ j) : MvPolynomial _ ℂ).IsHomogeneous _ :=
      IsHomogeneous.sum _ _ _ fun μ _ => IsHomogeneous.C_mul
        (IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ => isHomogeneous_X ℂ (μ j)) _
    have sec := PeriodicThetaForm.eval (w := 1) (x := fun x i => ψ i x) (fun i =>
      (s.isTheta i).toSection2) hom
    simp only [map_sum, map_mul, eval_C, map_prod, eval_X] at sec
    refine congrFun (sec.eq_zero_of_vanishing_on_torsion X.isPeriodMatrix (.mul_right (by decide) _) T₀ (by
      simp [certificateDenominator]) fun l => ?_) x
    simpa [v₂] using congrArg e (z l)
  · exact e.injective (by simpa [v₂] using z _)
  · exact ⟨fun i => e.injective (by simpa [v₂, q, t0] using (ho i).symm),
      fun a a' p => e.injective (((congrArg (e <| w · a') q).trans (bound_of_combined_polynomial_families a a' p)).trans (hy a).symm)⟩
  · have n₁ : 1 ≤ finrank ℚ K := finrank_pos
    have hDegreeBound : (m ^ relationDegree2 g (16 * k)) ^ 2 *
      (nestedBound3 B (relationDegree2 g (16 * k) * nestedBound3 B B) + 1) *
        finrank ℚ K ≤ degreeHeightBound2 b n k B := by
      rw [degreeHeightBound2, add_assoc, add_assoc, add_assoc]
      refine le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left ?_ 2) ?_) hK) le_self_add
      · exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hr)
      · unfold nestedBound3
        gcongr
    have small : m ≤ degreeHeightBound2 b n k B ∧ n ≤ degreeHeightBound2 b n k B ∧
      nestedBound3 B B ≤ degreeHeightBound2 b n k B := by
      have := Nat.le_mul_of_pos_right (nestedBound3 B B) (two_pos.trans_le hn)
      unfold degreeHeightBound2
      omega
    have hDegreeLe : certificateDenominator g k ≤ presentationTorsionLevel b k :=
      (Nat.mul_le_mul_left _ hr).trans (Nat.le_mul_of_pos_right _ k₀.bot_lt)
    replace deg : finrank ℚ L ≤ D :=
      (deg.trans (Nat.mul_le_mul (hLowBound.trans (Nat.mul_le_mul_right _ hK))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hDegreeLe _)))).trans (hD ▸ le_add_right le_add_self)
    replace len :=
      len.trans ((Nat.le_self_pow two_ne_zero _).trans
      ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
      ((Nat.le_mul_of_pos_right _ n₁).trans hDegreeBound)))
    have hB : degreeHeightBound2 b n k B ≤ D ∧ B ≤ D := hD ▸ ⟨le_add_right le_self_add, le_add_self⟩
    have short {z} (p : z ∈ L) (q : HasBoundedHeight2 D (e z)) := exists_int_poly_of_bounded_height (algebraMap L AlgebraicClosureRat) ⟨z, p⟩ deg
      ((HasBoundedHeight2.logHeight_le2 (i := e.comp (algebraMap L AlgebraicClosureRat)) q).trans (by push_cast; gcongr)) hH
    refine ⟨le_add_left (add_le_add (add_le_add le_rfl (small.1.trans hB.1)) (len.trans hB.1)),
      fun z hz =>
      Exists.imp (fun P q => ⟨q.1, le_add_right (le_add_left q.2.1), fun i =>
        le_add_right (le_add_right (q.2.2.1 i)),
        q.2.2.2⟩) (?_ : ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ H ∧
          (∀ i, (P.coeff i).natAbs ≤ (H * H) ^ H * 2 ^ H * H ^ H) ∧ Polynomial.aeval z P = 0)⟩
    rcases hz with ⟨l, a, rfl⟩ | ⟨i, l, rfl⟩ | ⟨Q, q, μ, rfl⟩
    · exact short (w₁ _ _) ((w₃ _ _).mono (Nat.cast_le.2 hB.2))
    · exact short (le (v₁ _ _)) (v₂ _ _ ▸ ((hψ i).low _ (tor _)).mono
        (Nat.cast_le.2 (small.2.2.trans hB.1)))
    · obtain ⟨x, p, r⟩ := rat Q q μ
      exact p ▸ exists_int_poly_of_bounded_height (algebraMap K AlgebraicClosureRat) x (hK.trans (small.2.1.trans hB.1))
        (r.trans (Nat.cast_le.2 ((hDegreeBound.trans hB.1).trans (Nat.le_mul_self D)))) hH
  refine ThetaCertificate2.PresentsVariety2.of_isomorphic ⟨ch, origin _ (funext ho), fun z => (points z).trans
    (and_congr_right fun z₀ => ⟨?_, fun hz => by_contra fun off => ?_⟩)⟩ iso
  · rintro ⟨x, a, hz⟩ u hu
    obtain ⟨P, hP⟩ := X.isPeriodMatrix.exists_period_map_equiv
    obtain ⟨x, rfl⟩ := P.surjective x
    obtain ⟨d, -, hd⟩ := model.value x
    rw [hP, hd, smul_smul] at hz
    generalize a * d = t at hz
    refine e.injective ((form u z).trans ?_)
    simp only [hz, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, mul_left_comm _ (∏ _j, t),
      map_zero,
      ← Finset.mul_sum, (ker u).2 (Submodule.subset_span hu), mul_zero]
  · obtain ⟨Q, hQ, Q₀, Q₁⟩ := model.exists_homogeneous_chart_numerator s (y := e ∘ z)
      (fun h0 => z₀ (funext fun i => e.injective ((congrFun h0 i).trans (map_zero e).symm))) fun x a
        q => off ⟨x, a, q⟩
    obtain ⟨u, u₀, u₁, -⟩ := s.exists_bounded_height_relation M₀ dvd_rfl h hψ (e.comp (algebraMap K AlgebraicClosureRat))
      (fun _ => mem_range_of_fixed_by_fixingSubgroup e) hQ Q₀ Q₁
    exact u₁ ((form (fun μ => u μ) z).symm.trans
      ((map_eq_zero e).2 ((Submodule.span_le (p := LinearMap.ker
      (Fintype.linearCombination AlgebraicClosureRat fun μ : Fin _ → Fin m => ∏ j, z (μ j)))).2 (fun Q q =>
        hz Q q) ((ker _).1 u₀))))

end Reduction24

end
