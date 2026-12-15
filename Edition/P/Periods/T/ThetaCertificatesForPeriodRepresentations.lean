/- Reading edition
Relates complex uniformisations to period representations, building quotient
representations, Galois-equivariance of the exponential, algebraic theta bases, and spans
detecting projective image points via polynomial kernels.
-/

import P.Periods.T.ThetaQuarticsAndNormalizedHeights
import P.Periods.A.AnalyticThetaConjugationAndDescent
import P.Periods.P.PeriodActionsAndTorsionThetaHeights
import P.Periods.I.ImportedModelExistence

section

open ArithBounds.AbelianVariety2 ArithBounds.IsArithmeticSubgroup ArithBounds.Embedding6 ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix Module NumberField Height

theorem mem_span_of_embedding_mem_span (e : RationalAlgebraicClosure →+* ℂ) {ι : Type} {v : ι → RationalAlgebraicClosure} {S : Set (ι →
    RationalAlgebraicClosure)}
    (h : e ∘ v ∈ Submodule.span ℂ ((e ∘ ·) '' S)) : v ∈ Submodule.span RationalAlgebraicClosure S := by
  let _ := e.toAlgebra
  obtain ⟨π, hπ⟩ :=
    (Algebra.linearMap RationalAlgebraicClosure ℂ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 e.injective)
  have key (c : ℂ) (y : ι → RationalAlgebraicClosure) : π ∘ (c • e ∘ y) = π c • y := funext fun i =>
    (congrArg π (mul_comm _ _)).trans ((π.map_smul (y i) c).trans (mul_comm _ _))
  have all : ∀ c : ℂ, π ∘ (c • e ∘ v) ∈ Submodule.span RationalAlgebraicClosure S := by
    generalize e ∘ v = u at h
    induction h using Submodule.span_induction with
    | mem _ h =>
      exact fun c => h.elim fun y q =>
        q.2 ▸ key c y ▸ Submodule.smul_mem _ _ (Submodule.subset_span q.1)
    | zero => exact fun c => by convert Submodule.zero_mem _; ext; simp
    | add _ _ _ _ a b => exact fun c => by convert add_mem (a c) (b c); ext; simp [mul_add]
    | smul d u _ a => exact fun c => smul_smul c d u ▸ a _
  have := all (e 1)
  rwa [key, show π (e 1) = 1 from LinearMap.congr_fun hπ 1, one_smul] at this

open Polynomial in
theorem exists_int_poly_of_bounded_height {K : Type} [Field K] [NumberField K] (i : K →+* RationalAlgebraicClosure) {B H : ℕ} (x : K)
    (hK : finrank ℚ K ≤ B)
    (low : logHeight₁ x ≤ (B * B : ℕ)) (hH : 3 ^ (B * B) = H) :
      ∃ P : ℤ[X], P ≠ 0 ∧ P.natDegree ≤ H ∧
      (∀ i, (P.coeff i).natAbs ≤ (H * H) ^ H * 2 ^ H * H ^ H) ∧ aeval (i x) P = 0 := by
  have hd : finrank ℚ K ≤ H :=
    hH ▸ hK.trans ((Nat.le_mul_self B).trans (Nat.lt_pow_self (by decide)).le)
  have hx : mulHeight₁ x ≤ H := by
    rw [mulHeight₁_eq_mulHeight, ← hH]
    exact mul_height_le_three_pow_of_log_height (logHeight₁_eq_logHeight x ▸ low)
  obtain ⟨d, d₀, hHAux7, int⟩ := exists_nat_le_mulHeight₁ x
  have H₁ : (1 : ℝ) ≤ H := (one_le_mulHeight₁ x).trans hx
  have eq := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ int
  have deg : (minpoly ℤ (d * x)).natDegree ≤ H := by
    rw [← (minpoly.monic int).natDegree_map (algebraMap ℤ ℚ), ← eq]
    exact (minpoly.natDegree_le _).trans hd
  refine ⟨(minpoly ℤ (d * x)).comp (C (d : ℤ) * X), fun z => ?_,
    natDegree_comp_le.trans ((Nat.mul_le_mul deg
    ((natDegree_C_mul_le _ _).trans natDegree_X_le)).trans_eq (mul_one _)), fun j => ?_, ?_⟩
  · have := congrArg (coeff · (minpoly ℤ (d * x)).natDegree) z
    simp only [comp_C_mul_X_coeff, (minpoly.monic int).coeff_natDegree] at this
    simp [d₀] at this
  · rw [comp_C_mul_X_coeff]
    rcases lt_or_ge H j with hj | hj
    · simp [coeff_eq_zero_of_natDegree_lt (deg.trans_lt hj)]
    have b := Embeddings.coeff_bdd_of_norm_le (A := ℂ) (B := H * H) (x := d * x) (fun φ => by
      rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
      exact mul_le_mul (hHAux7.trans hx) ((norm_embedding_le_mul_height4 φ x).trans hx) (norm_nonneg _) H.cast_nonneg) j
    rw [eq, coeff_map, eq_intCast, Int.norm_cast_rat, Int.norm_eq_abs, max_eq_left (by
      nlinarith)] at b
    rw [← Nat.cast_le (α := ℝ), Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    push_cast
    rw [Nat.cast_natAbs, Int.cast_abs]
    refine mul_le_mul (b.trans (mul_le_mul (pow_le_pow_right₀ (by nlinarith) hd) ?_ (by
      positivity) (by positivity)))
      ((pow_le_pow_left₀ d.cast_nonneg (hHAux7.trans hx) _).trans (pow_le_pow_right₀ H₁ hj)) (by
        positivity)
      (by positivity)
    exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos hd)
  · have := aeval_algHom_apply i.toIntAlgHom (d * x) (minpoly ℤ (d * x))
    rw [minpoly.aeval, map_zero, map_mul, map_natCast, aeval_def] at this
    rw [aeval_comp, map_mul, aeval_C, aeval_X, map_natCast, aeval_def]
    exact (congrArg (eval₂ · _ _) (RingHom.ext_int _ _)).trans this

theorem PeriodicThetaForm.eq_zero_of_vanishing_on_torsion {g N M r : ℕ} {Ω} {F : RealCoordinatePair (Fin g) →
    ℂ} (hF : PeriodicThetaForm N Ω r F) (h : IsPeriodMatrix Ω)
    (hN : Even N) (M₀ : M ≠ 0) (hM : N * r ∣ M) (z : ∀ l : BoundedCoordinatePair (Fin g) (N * M),
      F (scaledLatticePoint M (integerRepresentatives l)) = 0) : F = 0 := by
  by_contra F₀
  obtain ⟨l, hl⟩ := hF.exists_nonzero_torsion_eval h hN M₀ hM F₀
  have := NeZero.mk (mul_ne_zero (left_ne_zero_of_mul (ne_zero_of_dvd_ne_zero M₀ hM)) M₀)
  obtain ⟨a, ha⟩ := exists_residue_translation (m := N * M) l
  obtain ⟨q, hq⟩ := ha 0
  rw [show integerRepresentatives (0 : BoundedCoordinatePair (Fin g) (N * M)) = 0 from rfl, zero_add, zero_add] at hq
  have p := congrFun (hF.period q) (scaledLatticePoint M (integerRepresentatives a))
  rw [z, twisted_translate, show scaledLatticePoint M (integerRepresentatives a) + _ = scaledLatticePoint M l by
    rw [hq, scaledLatticePoint, scaledLatticePoint, lattice_cast_add, lattice_cast_zsmul, smul_add, smul_smul]
    congr 2
    push_cast
    field_simp] at p
  exact mul_ne_zero (Complex.exp_ne_zero _) hl p

variable {K : AlgebraicIntermediateField} {A : AbelianVariety5 K} {e : RationalAlgebraicClosure →+* ℂ} {g k : ℕ}
    {F : AnalyticUniformization2 A e g}
  {X : GaloisThetaSystem2 g k (Points4 A (e.comp (algebraMap K RationalAlgebraicClosure))) (pointwiseFixingSubgroup2 (e '' K))}

theorem AnalyticUniformization2.CoversSystem.exp_ker_compatible (c : F.CoversSystem X) : IsCommensuratePeriodLattice F.exp.ker X.Ω k := by
  obtain ⟨N, hN, map⟩ := c.1
  have exists_pow_fixed (m : symplecticIndex g → ℤ) :
      periodMap X.Ω (integerToRealPair (m ∘ .inl, m ∘ .inr)) = fromCols X.Ω 1 *ᵥ fun j =>
        (m j : ℂ) := by
    simp [fromCols_mulVec, periodMap]
    rfl
  refine ⟨X.isPeriodMatrix, N, hN, fun z o => ?_, ?_⟩
  · obtain ⟨P, hP⟩ := X.isPeriodMatrix.exists_period_map_equiv
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, AddMonoidHom.mem_ker, ← map] at o
    obtain ⟨l, rfl⟩ := X.integral a o
    exact ⟨Sum.elim l.1 l.2, ((congrFun hP _).trans (exists_pow_fixed (Sum.elim l.1 l.2))).symm⟩
  · rintro _ ⟨m, rfl⟩
    refine (F.exp.map_nsmul _ _).trans ((congrArg (fun v => k • F.exp (N *ᵥ v)) (exists_pow_fixed m)).symm.trans
      ?_)
    beta_reduce
    rw [← map, ← map_nsmul, X.exponent]

theorem AnalyticUniformization2.CoversSystem.action_exp_eq_galois_smul (c : F.CoversSystem X) {σ : pointwiseFixingSubgroup2 (e '' K)}
    {γ : absoluteFixingGroup2 K}
    (h : ∀ z, σ.1 (e z) = e (γ.1 z)) (P : GeometricPoints2 A) :
    X.action σ (Points4.mapPoints A e rfl P) = Points4.mapPoints A e rfl (γ • P) := by
  refine Points4.ext ((c.2 _ _).trans ?_)
  change CategoryTheory.CategoryStruct.comp _ (CategoryTheory.CategoryStruct.comp
    (specMap4 e) P.toSchemeHom) =
    CategoryTheory.CategoryStruct.comp (specMap4 e)
      (CategoryTheory.CategoryStruct.comp (specMap4 (γ.1 : RationalAlgebraicClosure →+* RationalAlgebraicClosure))
        P.toSchemeHom)
  simp only [← AlgebraicGeometry.Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
  rw [show e.comp (γ.1 : RationalAlgebraicClosure →+* RationalAlgebraicClosure) = (σ.1 : ℂ →+* ℂ).comp e from RingHom.ext
    fun z => (h z).symm]

theorem AnalyticUniformization2.CoversSystem.fixedPoints2 (c : F.CoversSystem X) {ψ} (h : ∀ σ,
    X.Intertwines2 σ ψ ψ) {x} (hx : X.map x = 0) {z : RationalAlgebraicClosure}
    (hz : e z = ψ (4 • x)) (s : absoluteFixingGroup2 K) (fix : ∀ P : GeometricPoints2 A, 4 ^ 2 • P = 0 →
      s • P = P) : s.1 z = z := by
  obtain ⟨σ, hγ⟩ := exists_complex_aut_lifting_aut e s.1
  have o : 4 ^ 2 • (16 : ℝ)⁻¹ • x = x := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    norm_num
  obtain ⟨P, hP, q⟩ := F.exists_torsion_point_preimage (N := 4 ^ 2) (by decide) (y := X.map ((16 : ℝ)⁻¹ • x)) (by
    rw [← map_nsmul, o, hx])
  let τ : pointwiseFixingSubgroup2 (e '' K) := ⟨σ, by rintro _ ⟨x, m, rfl⟩; rw [hγ, s.2 x m]⟩
  have := h τ 4 ((16 : ℝ)⁻¹ • x) ((16 : ℝ)⁻¹ • x) (by decide) (by rw [o, hx]) (by
    rw [← q]
    exact (c.action_exp_eq_galois_smul (σ := τ) (γ := s) hγ P).trans (congrArg _ (fix P hP)))
  rw [show 16 * 4 = 4 * 4 ^ 2 by norm_num, mul_smul 4 (4 ^ 2), o, ← hz] at this
  exact e.injective ((hγ z).symm.trans this)

theorem bounded_of_fixed_by_torsion_stabilizer [NumberField K] {n : ℕ} (hn : 2 ≤ n) (hK : ∀ z ∈ K,
    InertiaFixesTorsionAbove n z)
    (good : ∀ (w : Place4 K) (E : PadicEmbeddingAtPlace w), n < E.p →
      InertiaFixesTorsion2 A w) {z : RationalAlgebraicClosure}
    (h : ∀ s : absoluteFixingGroup2 K, (∀ P : GeometricPoints2 A, 4 ^ 2 • P = 0 → s • P = P) → s.1 z = z) :
      InertiaFixesTorsionAbove n z := by
  intro p _ ι γ lt fr
  let E : PadicEmbeddingAbove (IndexSet.primeOfPadicEmbedding (ι.comp (algebraMap K RationalAlgebraicClosure))) :=
    ⟨p, ι, fun _ => Iff.rfl⟩
  let s : absoluteFixingGroup2 K := ⟨γ, fun z m => hK z m p ι γ lt fr⟩
  have nd : ¬ PlaceDividesInt (IndexSet.primeOfPadicEmbedding (ι.comp (algebraMap K RationalAlgebraicClosure)))
    (4 ^ 2 : ℕ) := fun d => by
    have : p ∣ 4 ^ 2 := Int.natCast_dvd_natCast.1 ((E.factor_membership_iff_prime_dvd _).1 d)
    exact (hn.trans_lt lt).not_ge (Nat.le_of_dvd two_pos ((Fact.out : p.Prime).dvd_of_dvd_pow
      (n := 4) this))
  exact h s fun P => good _ ⟨p, ι, E.above⟩ lt s ⟨⟨p, ι, E.above⟩, fr⟩ _ P nd

open CategoryTheory in
theorem ThetaCertificate2.PresentsVariety2.of_isomorphic {m : ℕ} {C : ThetaCertificate2 g k m} {A' : AbelianVariety5 K}
    (h : C.PresentsVariety2 A')
    (i : AreIsomorphic A A') : C.PresentsVariety2 A := by
  obtain ⟨f, φ, hφ⟩ := i
  obtain ⟨c, origin, points⟩ := h
  have mor : ∀ P : GeometricPoints2 A, (φ P).toSchemeHom = P.toSchemeHom ≫ f.hom.left :=
    fun P => congrArg CommaMorphism.left (hφ P)
  refine ⟨importedCharts.comap2 c f, ?_, fun y => Iff.trans ⟨?_, ?_⟩ (points y)⟩
  · rw [importedCharts.hasChartCoordinates_map_iff c, ← mor, map_zero]
    exact origin
  · rintro ⟨P, hP⟩
    exact ⟨φ P, mor P ▸ (importedCharts.hasChartCoordinates_map_iff c f _ y).1 hP⟩
  · rintro ⟨P, hP⟩
    refine ⟨Additive.ofMul (P.toOverHom ≫ f.inv), (importedCharts.hasChartCoordinates_map_iff c f _ y).2 ?_⟩
    have : P.toSchemeHom = ((P.toOverHom ≫ f.inv) ≫ f.hom).left := by
      rw [Category.assoc, f.inv_hom_id, Category.comp_id]
      rfl
    rw [this] at hP
    exact hP

end Reduction24

end

section

open ArithBounds.IsArithmeticSubgroup ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix MvPolynomial

variable {g k m N M r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {κ : ℂ} {e : AlgebraicClosureRat →+* ℂ}

def integralPairHom (g : ℕ) : ((Fin g → ℤ) × (Fin g → ℤ)) →+ RealCoordinatePair (Fin g) :=
  .mk' integerToRealPair lattice_cast_add

noncomputable def quotientPeriodRepresentation (h : IsPeriodMatrix Ω) (k₀ : k ≠ 0) {L : AddSubgroup ((Fin g →
    ℤ) × (Fin g → ℤ))}
    (hL : ∀ l, k • l ∈ L) : GaloisThetaSystem2 g k (RealCoordinatePair (Fin g) ⧸ L.map (integralPairHom g)) ⊥ where
  Ω := Ω
  map := QuotientAddGroup.mk' _
  action := 1
  isPeriodMatrix := h
  ne_zero := k₀
  surjective := QuotientAddGroup.mk'_surjective _
  integral a ha := ((QuotientAddGroup.eq_zero_iff a).1 ha).imp fun _ e => e.2.symm
  exponent l := (QuotientAddGroup.eq_zero_iff _).2 ⟨_, hL l, map_nsmul (integralPairHom g) k l⟩
  conjugate σ := by
    obtain rfl : σ = 1 := Subsingleton.elim ..
    refine ⟨theta7 Ω, h.theta_is_theta_form, fun l hl => ?_, fun n _ =>
      ⟨.id, 1, fun a _ => ⟨rfl, (one_mul _).symm, fun _ _ => rfl⟩⟩⟩
    obtain ⟨l, -, rfl⟩ := (QuotientAddGroup.eq_zero_iff l).1 hl
    rw [← map_nsmul]
    refine (h.theta_lattice_translation _).trans ?_
    rw [Even.neg_one_zpow, one_smul]
    rw [Prod.smul_fst, smul_dotProduct, nsmul_eq_mul]
    exact Even.mul_right (by decide) _

theorem isAlgebraic_theta_torsion_div (h : IsPeriodMatrix Ω) (hNonzero55 : κ ≠ 0) (alg : ∀ b,
    IsAlgebraic ℚ (thetaNullValue 8 Ω b / κ)) (M₀ : M ≠ 0)
    (two : 2 ∣ M) (hM : N ∣ M) (l) (b : BoundedCoordinatePair (Fin g) N) :
      IsAlgebraic ℚ (thetaCoordinate2 N Ω (scaledLatticePoint M l) b / κ) := by
  have root {ζ : ℂ} (k : IsOfFinOrder ζ) : IsAlgebraic ℚ ζ := by
    obtain ⟨n, n₀, e⟩ := isOfFinOrder_iff_pow_eq_one.1 k
    exact .of_pow n₀ (e ▸ isAlgebraic_one)
  obtain ⟨n, s, q⟩ := exists_theta_torsion_eq_thetaNull h M₀ hM l b
  rw [q, mul_div_assoc, ← expPiI_intCast_mul]
  refine IsAlgebraic.mul (by simpa using isAlgebraic_exp_pi_i_rat (n * (1 / M ^ (2 : ℕ))))
    (algebraic_of_fourth_power_relations (α := BoundedCoordinatePair (Fin g) 2) (y := fun s => thetaNullValue M Ω s / κ) (fun s =>
      ?_) s)
  obtain ⟨u, s', t, hu, q⟩ := thetaNull_pow_four_eq_sum h M₀ two s
  have two : ((2 ^ g : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by positivity)
  refine ⟨fun d => ((2 ^ g : ℕ) : ℂ)⁻¹ * (u d * (thetaConstantsLevelEight Ω (t d) / κ) ^ 3), s', fun d =>
    (isAlgebraic_natCast _).inv.mul ((root (hu d)).mul (.pow ?_ 3)), ?_⟩
  · rw [← (inv_mul_eq_iff_eq_mul₀ (exp_pi_i_ne_zero _)).2 (thetaNull_eight_eq_phase_mul h (t d)), mul_div_assoc]
    exact (isAlgebraic_exp_pi_i_rat _).inv.mul (alg _)
  · rw [div_pow, ← inv_mul_cancel_left₀ two (thetaNullValue M Ω s ^ 4), q, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun d _ => by field_simp

namespace GaloisThetaSystem2

variable {C : Type} [AddCommGroup C] {X : GaloisThetaSystem2 g k C ⊥}

theorem IsThetaForm3.isLatticeTheta_conjugate_self {F : RealCoordinatePair (Fin g) → ℂ} (h : X.IsThetaForm3 F) (σ) :
    X.Intertwines2 σ F F := by
  obtain rfl : σ = 1 := Subsingleton.elim ..
  intro n a a' _ ha e
  rw [map_one, Module.End.one_apply, eq_comm, ← sub_eq_zero, ← map_sub] at e
  obtain ⟨z, hz⟩ := GaloisThetaSystem2.pairing_integral_of_mem_kernel e ha
  rw [show (16 * n) • a' = (16 * n) • a + 16 • n • (a' - a) by module]
  refine (h.periodic2 (by rw [map_nsmul, e, smul_zero]) (z := 128 * z) ?_).symm
  rw [symplectic_pairing_nsmul_right] at hz
  rw [symplectic_pairing_nsmul_left, symplectic_pairing_nsmul_right]
  push_cast at hz ⊢
  linear_combination 128 * hz

theorem exists_algebraic_theta_basis (hNonzero55 : κ ≠ 0) (M₀ : M ≠ 0) (hM : 16 * k ∣ M)
    (alg : ∀ b, IsAlgebraic ℚ (thetaNullValue 8 X.Ω b / κ)) {w : BoundedCoordinatePair (Fin g) (16 * k * M) →
      BoundedCoordinatePair (Fin g) (16 * k) → AlgebraicClosureRat}
    (hw : ∀ l b, thetaCoordinate2 (16 * k) X.Ω (scaledLatticePoint M (integerRepresentatives l)) b = κ * e (w l b)) {v : Fin m → _ →
      AlgebraicClosureRat}
    (span : Submodule.span AlgebraicClosureRat (Set.range v) =
      Submodule.span AlgebraicClosureRat ((fun b l =>
        w l b) '' {b | IsInDualLattice X.map.ker ((16 : ℝ) • boundedToRealPair b)})) :
    ∃ ψ : Fin m → RealCoordinatePair (Fin g) → ℂ, X.IsAdapted6 ψ ∧
      (∀ i l, ψ i (scaledLatticePoint M (integerRepresentatives l)) = e (v i l)) ∧
      ∀ i (n : ℕ) x, n ≠ 0 → X.map (n • x) = 0 → IsAlgebraic ℚ (ψ i x) := by
  have add {F G} (h : X.IsThetaForm3 F) (h' : X.IsThetaForm3 G) : X.IsThetaForm3 (F + G) :=
    ⟨h.1.add h'.1, fun l hl =>
    (_root_.funext fun a => mul_add ..).trans (congrArg₂ (· + ·) (h.2 l hl) (h'.2 l hl))⟩
  have zero : X.IsThetaForm3 0 := by simpa using (GaloisThetaSystem2.thetaChar_is_lattice_theta (X := X)).smul 0
  have value {b} (hb : IsInDualLattice X.map.ker ((16 : ℝ) • boundedToRealPair b)) (x) :
    X.translatedTheta b x = thetaCoordinate2 (16 * k) X.Ω x b := by
    rw [translatedTheta, ite_eq_left hb, theta_coord_eq_translate X.isPeriodMatrix]
  have lift : ∀ u ∈ Submodule.span AlgebraicClosureRat (Set.range v), ∃ F, X.IsThetaForm3 F ∧
    (∀ l, F (scaledLatticePoint M (integerRepresentatives l)) = e (u l)) ∧
      ∀ (n : ℕ) x, n ≠ 0 → X.map (n • x) = 0 → IsAlgebraic ℚ (F x) := fun u hu => by
    rw [span] at hu
    induction hu using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨b, hb, rfl⟩ := h
      refine ⟨_, (is_lattice_theta_translate_value b).smul κ⁻¹, fun l => ?_, fun n x n₀ hx => ?_⟩
      · rw [Pi.smul_apply, value hb, hw, smul_eq_mul, inv_mul_cancel_left₀ hNonzero55]
      · obtain ⟨l, hl⟩ := X.integral _ (map_nsmul_eq_zero_of_dvd hx (dvd_mul_left n M))
        obtain rfl : x = scaledLatticePoint (M * n) l := by
          rw [scaledLatticePoint, ← hl, ← Nat.cast_smul_eq_nsmul ℝ,
            inv_smul_smul₀ (Nat.cast_ne_zero.2 (mul_ne_zero M₀ n₀))]
        rw [Pi.smul_apply, value hb, smul_eq_mul, inv_mul_eq_div]
        exact isAlgebraic_theta_torsion_div X.isPeriodMatrix hNonzero55 alg (mul_ne_zero M₀ n₀)
          ((Dvd.dvd.trans ⟨8 * k, by ring⟩ hM).mul_right n) (hM.mul_right n) l b
    | zero => exact ⟨0, zero, fun _ => (map_zero e).symm, fun _ _ _ _ => isAlgebraic_zero⟩
    | add _ _ _ _ h h' =>
      obtain ⟨F, a, b, c⟩ := h
      obtain ⟨G, a', b', c'⟩ := h'
      exact ⟨_, add a a', fun l => by
        simp [b, b'], fun n x n₀ hx => (c n x n₀ hx).add (c' n x n₀ hx)⟩
    | smul t _ _ h =>
      obtain ⟨F, a, b, c⟩ := h
      exact ⟨_, a.smul (e t), fun l => by simp [b], fun n x n₀ hx =>
        (((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic t).algHom e.toRatAlgHom).mul (c n x n₀ hx)⟩
  choose ψ theta val alg using fun i => lift _ (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨ψ, ⟨theta, fun σ i => (theta i).isLatticeTheta_conjugate_self σ, fun b => ?_⟩, val, alg⟩
  by_cases hb : IsInDualLattice X.map.ker ((16 : ℝ) • boundedToRealPair b)
  swap
  · rw [translatedTheta, ite_eq_right hb]
    exact zero_mem _
  obtain ⟨t, ht⟩ :=
    (Submodule.mem_span_range_iff_exists_fun AlgebraicClosureRat).1 (span.ge (Submodule.subset_span ⟨b, hb, rfl⟩))
  have := (add (is_lattice_theta_translate_value b) (Finset.sum_induction (s := Finset.univ) _ _ (fun _ _ =>
    add) zero
    fun i _ => (theta i).smul (-(κ * e (t i))))).toSection2.eq_zero_of_vanishing_on_torsion X.isPeriodMatrix
      (Even.mul_right (by decide) k) M₀
      (by rwa [mul_one]) fun l => by
        simp [value hb, hw, val, show w l b = _ from (congrFun ht l).symm, Finset.mul_sum,
          mul_assoc]
  rw [eq_neg_of_add_eq_zero_left this]
  exact neg_mem (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

theorem ProjectiveEmbedding2.span_relations_iff2 {ψ : Fin m → RealCoordinatePair (Fin g) → ℂ} {f Λ} (h : X.ProjectiveEmbedding2 ψ f Λ)
    (s : X.IsAdapted6 ψ) (M₀ : M ≠ 0)
    (hM : 16 * k * relationDegree2 g (16 * k) ∣ M) {v : Fin m → BoundedCoordinatePair (Fin g) (16 * k * M) →
      AlgebraicClosureRat}
    (val : ∀ i l, ψ i (scaledLatticePoint M (integerRepresentatives l)) = e (v i l))
      {S : Set ((Fin (relationDegree2 g (16 * k)) → Fin m) → AlgebraicClosureRat)}
    (kernel : ∀ u, (∀ l, ∑ μ, u μ * ∏ j, v (μ j) l = 0) ↔ u ∈ Submodule.span AlgebraicClosureRat S) {y : Fin m →
      ℂ} (y₀ : y ≠ 0) :
    (∃ z, ∃ a : ℂ, y = a • f z) ↔ ∀ Q ∈ S, ∑ μ, e (Q μ) * ∏ j, y (μ j) = 0 := by
  refine ⟨fun ⟨z, a, q⟩ Q hQ => ?_, fun all => by_contra fun off => ?_⟩
  · obtain ⟨P, hP⟩ := X.isPeriodMatrix.exists_period_map_equiv
    obtain ⟨x, rfl⟩ := hP ▸ P.surjective z
    obtain ⟨c, -, hc⟩ := h.value x
    have hom : (∑ μ, MvPolynomial.C (e (Q μ)) * ∏ j,
      MvPolynomial.X (μ j) : MvPolynomial (Fin m) ℂ).IsHomogeneous
        (relationDegree2 g (16 * k)) := IsHomogeneous.sum _ _ _ fun μ _ => IsHomogeneous.C_mul (by
      simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ =>
        isHomogeneous_X ℂ (μ j)) _
    have sec := PeriodicThetaForm.eval (w := 1) (x := fun x i => ψ i x) (fun i =>
      (s.isTheta i).toSection2) hom
    simp only [map_sum, map_mul, eval_C, map_prod, eval_X] at sec
    have zero := congrFun (sec.eq_zero_of_vanishing_on_torsion X.isPeriodMatrix (Even.mul_right (by
      decide) k) M₀ hM fun l => by
      simpa [val] using congrArg e ((kernel Q).2 (Submodule.subset_span hQ) l)) (16 • x)
    simp only [q, hc, smul_smul, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
      mul_left_comm (e _),
      ← Finset.mul_sum]
    rw [show ∑ μ, e (Q μ) * ∏ j, ψ (μ j) (16 • x) = 0 from zero]
    simp
  · obtain ⟨Q, hQ, zero, ne⟩ := h.exists_homogeneous_chart_numerator s y₀ fun z c q => off ⟨z, c, q⟩
    obtain ⟨w, rfl⟩ := BoxCounting.exists_monomial_expansion5 _ Q hQ
    simp only [map_sum, map_mul, eval_C, map_prod, eval_X] at zero ne
    clear hQ hM
    generalize relationDegree2 g (16 * k) = d at *
    refine ne ((oddChar.linear_implication_base_change_iff e (· ∈ Set.univ) (fun (μ : Fin d → Fin m) l => ∏ j,
      v (μ j) l)
      fun μ => ∏ j, y (μ j)).2 (fun u hu => ?_) w fun l _ => by
        simpa only [map_prod, ← val] using zero _)
    replace hu := (kernel u).1 fun l => hu l trivial
    induction hu using Submodule.span_induction with
    | mem Q hQ => exact all Q hQ
    | zero => simp
    | add _ _ _ _ a b =>
      simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, a, b, add_zero]
    | smul t _ _ a =>
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum, a, mul_zero]

end GaloisThetaSystem2

end Reduction24

end

section

open ArithBounds.AbelianVariety2 ArithBounds.IsArithmeticSubgroup ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix

variable {g k m n : ℕ} {K : AlgebraicIntermediateField2}

theorem mem_periodLattice_iff2 {Ω : Matrix (Fin g) (Fin g) ℂ} {z : Fin g → ℂ} :
    z ∈ periodLattice3 Ω ↔ ∃ l, periodMap Ω (integerToRealPair l) = z := by
  have e : ∀ v : Fin g ⊕ Fin g → ℤ, fromCols Ω (1 : Matrix (Fin g) (Fin g) ℂ) *ᵥ (fun i =>
    (v i : ℂ)) =
      periodMap Ω (integerToRealPair (v ∘ Sum.inl, v ∘ Sum.inr)) := fun v => by
    funext i
    simp [periodMap, integerToRealPair, complexifyVector, mulVec, dotProduct, one_apply]
  exact ⟨fun ⟨v, hWitness⟩ => ⟨_, (e v).symm.trans hWitness⟩, fun ⟨l, hl⟩ => ⟨Sum.elim l.1 l.2, (e _).trans hl⟩⟩

theorem exists_scaled_division_index {r s t : ℕ} (s₀ : s ≠ 0) (h : s * r = t)
    (b : BoundedCoordinatePair (Fin g) r) :
    ∃ b' : BoundedCoordinatePair (Fin g) t, integerRepresentatives b' = s • integerRepresentatives b := by
  let f (x : Fin r) : Fin t := ⟨s * x, h ▸ Nat.mul_lt_mul_of_pos_left x.2 s₀.bot_lt⟩
  exact ⟨(f ∘ b.1, f ∘ b.2), by ext <;> simp [integerRepresentatives, f]⟩

namespace ThetaCertificate2

variable (c : ThetaCertificate2 g k m)

def classLattice2 : AddSubgroup ((Fin g → ℤ) × (Fin g → ℤ)) :=
  .closure {x | ∃ a ∈ c.classes, ∃ t, x = integerRepresentatives a + k • t}

theorem isSymplecticOrthogonal_iff (k₀ : k ≠ 0) (b : BoundedCoordinatePair (Fin g) (16 * k)) :
    c.IsSymplecticOrthogonal2 b ↔ IsInDualLattice (c.classLattice2.map (integralPairHom g)) ((16 : ℝ) • boundedToRealPair b) := by
  have k₁ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
  have e (l) : (∃ z : ℤ, symplecticPairing3 ((16 : ℝ) • boundedToRealPair b) (integralPairHom g l) = z) ↔
    (k : ℤ) ∣ (integerRepresentatives b).1 ⬝ᵥ l.2 - (integerRepresentatives b).2 ⬝ᵥ l.1 := by
    rw [torsion_point_eq_inv_smul_lattice, smul_smul, symplectic_smul_left,
      show integralPairHom g l = integerToRealPair l from rfl, symplectic_lattice_pair,
      show (16 : ℝ) * ((16 * k : ℕ) : ℝ)⁻¹ = (k : ℝ)⁻¹ by push_cast; field_simp]
    exact exists_congr fun z => by rw [inv_mul_eq_iff_eq_mul₀ k₁]; norm_cast
  refine ⟨?_, fun h a ha => (e _).1 (h _ ⟨_, AddSubgroup.subset_closure ⟨a, ha, 0, by simp⟩, rfl⟩)⟩
  rintro h _ ⟨l, hl, rfl⟩
  rw [e]
  induction hl using AddSubgroup.closure_induction with
  | mem _ q =>
    obtain ⟨a, ha, t, rfl⟩ := q
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, dotProduct_add,
      dotProduct_smul]
    rw [add_sub_add_comm, ← smul_sub, nsmul_eq_mul]
    exact (h a ha).add (dvd_mul_right _ _)
  | zero => simp
  | add _ _ _ _ p q =>
    simpa only [Prod.fst_add, Prod.snd_add, dotProduct_add, add_sub_add_comm] using p.add q
  | neg _ _ p =>
    simpa only [Prod.fst_neg, Prod.snd_neg, dotProduct_neg, neg_sub_neg, dvd_sub_comm] using p

end ThetaCertificate2

end Reduction24

end
