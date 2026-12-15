/- Reading edition
Builds equivariant torsion models from algebraic theta coordinates and period
uniformizations, then shows that inertia above a suitable bound fixes all two-power
torsion.
-/

import Mathlib.Data.Matrix.ColumnRowPartitioned
import P.ExplicitBounds.P.PadicAffineTorsionInvariance
import P.ExplicitBounds.F.FinitePlacesAndInertiaOnRootsOfUnity
import P.ExplicitBounds.T.ThetaUniformizationAndGaloisAction
import P.ExplicitBounds.I.InvariantThetaSystemAlgebraization
import P.ExplicitBounds.E.EffectiveThetaConeRecognition

section

section
open ArithBounds.Embedding6 ArithBounds.ThetaAlgebraization
namespace ArithBounds.AbelianVariety2.Abelian2

open MvPolynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {e : RationalAlgebraicClosure →+* ℂ}
  {ι : Type} [Fintype ι] {Λ : AddSubgroup E} {f : E → ι → ℂ} {K : AlgebraicIntermediateField}

theorem exists_theta_conjugation2 (h : ProjectiveLatticeUniformization e Λ f) {g : RingAut RationalAlgebraicClosure}
    {σ : RingAut ℂ} (hσ : ∀ x, σ (e x) = e (g x))
    (h₁ : ∀ z (n : ℕ), n ≠ 0 → n • z ∈ Λ → ∃ w, thetaConjugate f σ z w)
    (h₂ : ∀ w w' (n : ℕ), n ≠ 0 → n • w ∈ Λ → n • w' ∈ Λ →
      ∃ z z', thetaConjugate f σ z w ∧ thetaConjugate f σ z' w' ∧
        thetaConjugate f σ (z + z') (w + w')) :
    ∃ φ : E ⧸ Λ →+ E ⧸ Λ, isThetaConjugation f σ φ := by
  have ex : ∀ z, ∃ w, thetaConjugate f σ z w :=
    fun z => h.exists_smul_of_theta_equations (fun n =>
    conjugate_scalar_ne_zero h (σ := σ) (z := z) (c := 0)
    (y := 0) (n.trans (zero_smul _ _).symm) rfl) fun p d hp k => by
      have hEvalConj : ∀ y : ι → ℂ, eval₂ e (fun s => σ (y s)) p =
          σ (eval₂ (e.comp g.symm.toRingHom) y p) := fun y => by
        refine Eq.trans ?_ (eval₂_comp_left σ.toRingHom _ y p).symm
        congr 1
        exact RingHom.ext fun x => ((hσ _).trans (congrArg e (g.apply_symm_apply x))).symm
      have := Continuous.ext_on h.torsion_preimage_dense (continuous_eval2_2
        (e.comp g.symm.toRingHom) (g := f)
        (fun s => (continuous_apply s).comp h.diff.continuous) p) (continuous_const (y := 0)) (by
          rintro z ⟨n, n0, hn⟩
          obtain ⟨w, c, hc⟩ := h₁ z n n0 hn
          refine σ.injective ?_
          rw [← hEvalConj, hc, eval_smul_of_homogeneous12 e hp, k, mul_zero, map_zero])
      rw [hEvalConj, congrFun this z, map_zero]
  have two : ∀ {z w : Fin 2 → E}, thetaConjugate f σ (z 0) (w 0) →
    thetaConjugate f σ (z 1) (w 1) →
      thetaConjugate (fun (z : Fin 2 → E) (x : Fin 2 → ι) => ∏ j, f (z j) (x j)) σ z w := by
    rintro z w ⟨c, a⟩ ⟨c', b⟩
    refine ⟨c * c', funext fun x => ?_⟩
    simp only [Fin.prod_univ_two, map_mul, congrFun a, congrFun b, Pi.smul_apply, smul_eq_mul]
    ring
  refine exists_quotient_conjugation h ex (fun z w z' w' a b => ?_) fun _ _ => id
  obtain ⟨v, hVSum⟩ := ex (z + z')
  let T : (Fin 2 → E) →L[ℂ] Fin 2 → E := .pi ![.proj 0 + .proj 1, .proj 1]
  have k := thetaConjugate_map_of_torsion (h.pow 2) (T := T) (fun z m => Fin.forall_fin_two.2
    ⟨fun _ => Λ.add_mem (m 0 trivial) (m 1 trivial), fun _ => m 1 trivial⟩) hσ (fun w n n0 m => by
      obtain ⟨z, z', a, b, c⟩ := h₂ (w 0) (w 1) n n0 (m 0 trivial) (m 1 trivial)
      exact ⟨![z, z'], two a b, two c b⟩) (two (z := ![z, z']) (w := ![w, w']) a b)
  exact (thetaConjugate_iff_sub_mem_lattice h hVSum).2
    ((thetaConjugate_iff_sub_mem_lattice (h.pow 2) (two (z := T ![z, z']) (w := ![v, w']) hVSum b)).1 k 0
      trivial)

theorem exists_equivariant_theta_model (h : ProjectiveLatticeUniformization e Λ f) {Q : Type} [AddCommGroup Q]
    {L : AddSubgroup Q} (r : Q →+ E)
    (ker : ∀ a, r a ∈ Λ ↔ a ∈ L) (hSurj28 : ∀ z (n : ℕ), n ≠ 0 → n • z ∈ Λ → ∃ a, r a = z)
    (den : ∀ a, ∃ n : ℕ, n ≠ 0 ∧ n • a ∈ L) (Φ : absoluteFixingGroup K →* AddMonoid.End (Q ⧸ L))
    (co : ∀ (g : absoluteFixingGroup K) (σ : RingAut ℂ), (∀ x, σ (e x) = e (g.1 x)) → ∀ a a' : Q, Φ g a = a' →
      thetaConjugate f σ (r a) (r a')) :
    ∃ (A : AbelianVariety4 K) (c u : _) (π : Q ⧸ L →+ AlgebraicPoints2 A), ThetaUniformization2 e A c Λ f u ∧
      (∀ a : Q, Points2.mapPoints A e rfl (π a) = u (r a)) ∧ Function.Injective π ∧
      (∀ P, IsOfFinAddOrder P → P ∈ π.range) ∧ ∀ g y, π (Φ g y) = g • π y := by
  obtain ⟨A, c, u, k⟩ := h.exists_abelianVariety_realization K fun σ s => by
    obtain ⟨g₀, h₀⟩ := exists_aut_relating_embeddings e (σ.toRingHom.comp e)
    obtain ⟨g, hg⟩ : ∃ g : absoluteFixingGroup K, ∀ x, σ (e x) = e (g.1 x) :=
      ⟨⟨g₀, fun x hx => e.injective ((h₀ x).trans (s x hx))⟩, fun x => (h₀ x).symm⟩
    refine exists_theta_conjugation2 h hg (fun z n n0 m => ?_) fun w w' n n0 m m' => ?_
    · obtain ⟨a, rfl⟩ := hSurj28 z n n0 m
      obtain ⟨a', q⟩ := QuotientAddGroup.mk_surjective (Φ g a)
      exact ⟨_, co g σ hg a a' q.symm⟩
    · have : ∀ a' : Q, ∃ a : Q, Φ g a = a' := fun a' => by
        obtain ⟨a, q⟩ := QuotientAddGroup.mk_surjective (Φ g⁻¹ a')
        refine ⟨a, ?_⟩
        rw [q]
        change (Φ g * Φ g⁻¹) _ = _
        rw [← map_mul, mul_inv_cancel, map_one]
        rfl
      obtain ⟨a', rfl⟩ := hSurj28 w n n0 m
      obtain ⟨b', rfl⟩ := hSurj28 w' n n0 m'
      obtain ⟨a, p⟩ := this a'
      obtain ⟨b, q⟩ := this b'
      refine ⟨_, _, co g σ hg a a' p, co g σ hg b b' q, ?_⟩
      rw [← map_add, ← map_add]
      exact co g σ hg _ _ ((map_add (Φ g) _ _).trans (congrArg₂ (· + ·) p q))
  have u0 : ∀ a, u (r a) = 0 ↔ a ∈ L := fun a => by rw [← ker, ← k.ker, AddMonoidHom.mem_ker]
  choose j hj using fun a : Q => (k.geometric_point_iff_algebraic_coords (r a)).2 (by
    obtain ⟨n, n0, m⟩ := den a
    exact h.alg _ n n0 (map_nsmul r n a ▸ (ker _).2 m))
  let j' : Q →+ AlgebraicPoints2 A := .mk' j fun a b => geometric_point_embedding_injective A e (by
    beta_reduce
    rw [map_add, hj, hj, hj, map_add, map_add])
  have hInvJNonneg : ∀ a, j' a = 0 ↔ a ∈ L := fun a => by
    rw [← u0, ← hj, ← (geometric_point_embedding_injective A e).eq_iff, map_zero]
    rfl
  refine ⟨A, c, u, QuotientAddGroup.lift L j' fun a m => (hInvJNonneg a).2 m, k, hj,
    (injective_iff_map_eq_zero _).2 fun y q => ?_, fun P t => ?_, fun g y =>
      geometric_point_embedding_injective A e ?_⟩
  · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact (QuotientAddGroup.eq_zero_iff a).2 ((hInvJNonneg a).1 q)
  · obtain ⟨n, n0, hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 t
    obtain ⟨z, q⟩ := k.surj (Points2.mapPoints A e rfl P)
    obtain ⟨a, rfl⟩ := hSurj28 z n n0.ne' (by
      rw [← k.ker, AddMonoidHom.mem_ker, map_nsmul, q, ← map_nsmul, hn, map_zero])
    exact ⟨a, geometric_point_embedding_injective A e ((hj a).trans q)⟩
  · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨a', q⟩ := QuotientAddGroup.mk_surjective (Φ g a)
    obtain ⟨σ, s⟩ := exists_aut_extending_closure_aut e g.1
    rw [← q]
    exact (hj a').trans ((k.galois_point_iff_theta_conjugate s (hj a) _).2 (co g σ s a a' q.symm)).symm

end ArithBounds.AbelianVariety2.Abelian2

end

section
open ArithBounds.ThetaUniformization ArithBounds.Embedding6 ArithBounds.ThetaAlgebraization ArithBounds.CoordinateBoundParameters
namespace ArithBounds.AbelianVariety2.Abelian2

open Matrix
variable {g : ℕ} {e : RationalAlgebraicClosure →+* ℂ} {ε : ℚ → RationalAlgebraicClosure} {L : AlgebraicIntermediateField}
    {Ω : Matrix (Fin g) (Fin g) ℂ} {c : ℂ}
  {θ : RationalCoordinatePair (Fin g) → RationalAlgebraicClosure} {Φ : oddChar.TorsionGaloisAction L (Fin g)}

noncomputable def periodLattice2 (Ω : Matrix (Fin g) (Fin g) ℂ) : AddSubgroup (Fin g → ℂ) :=
  (AddMonoidHom.mk' (fun l => periodMap Ω (integerToRealPair l)) fun l l' => by
    rw [lattice_cast_add, period_map_add]).range

theorem theta_coordinates_four_eq_scaled (h : ComplexThetaRealization e Ω c ε θ) (a : RationalCoordinatePair (Fin g))
    (b : BoundedCoordinatePair (Fin g) 4) :
    thetaCoordinates 4 Ω (rationalToRealPair a) b = c * e (rationalThetaCoordinates 4 ε θ a b) := by
  rw [← rational_theta_coordinates_eq, rationalThetaCoordinates, rationalThetaCoordinates, map_mul, h.ex, h.hFourier, mul_left_comm]

theorem holomorphic_theta_four_proportional (h : ComplexThetaRealization e Ω c ε θ)
    (a : RationalCoordinatePair (Fin g)) : ∃ t : ℂ, t ≠ 0 ∧
    holomorphicThetaCoordinates 4 Ω (periodMap Ω (rationalToRealPair a)) = t • fun b =>
      e (rationalThetaCoordinates 4 ε θ a b) := by
  have k := h.sg.theta_coords_eq_phase_smul 4 (rationalToRealPair a)
  refine ⟨_, mul_ne_zero (inv_ne_zero (exp_pi_i_ne_zero _)) fun z : c = 0 =>
    h.sg.theta_coordinates_ne_zero (m := 4) (by decide)
    four_ne_zero (rationalToRealPair a) (funext fun b => by
      rw [theta_coordinates_four_eq_scaled h, z, zero_mul, Pi.zero_apply]),
    ((eq_inv_smul_iff₀ (exp_pi_i_ne_zero _)).2 k.symm).trans (Eq.trans (congrArg _ ?_)
      (mul_smul _ _ _).symm)⟩
  exact funext (theta_coordinates_four_eq_scaled h a)

theorem exists_rational_period_preimage (h : IsPeriodMatrix Ω) (z : Fin g →
    ℂ) (n : ℕ) (n0 : n ≠ 0) (m : n • z ∈ periodLattice2 Ω) :
    ∃ a, periodMap Ω (rationalToRealPair a) = z := by
  obtain ⟨P, hP⟩ := h.exists_period_map_equiv
  obtain ⟨a, rfl⟩ := P.surjective z
  obtain ⟨l, hl⟩ := m
  obtain ⟨a, rfl⟩ := exists_rational_pair_of_torsion (x := a) ⟨n, l, n0, P.injective (by
    rw [Nat.cast_smul_eq_nsmul, map_nsmul, ← hl, hP]
    rfl)⟩
  exact ⟨a, by rw [hP]⟩

theorem theta_parametrization_of_theta_data (h : ComplexThetaRealization e Ω c ε θ) :
    ProjectiveLatticeUniformization e (periodLattice2 Ω) (holomorphicThetaCoordinates 4 Ω) := by
  obtain ⟨P, hP⟩ := h.sg.exists_period_map_equiv
  obtain ⟨Λ, m, k⟩ := exists_theta_parametrization h.sg
  obtain rfl : Λ = periodLattice2 Ω := AddSubgroup.ext fun z => by
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, m]
    constructor
    · intro t
      rw [← hP]
      refine (AddSubgroup.closure_le ((periodLattice2 Ω).comap (P : RealCoordinatePair (Fin g) →+ _))).2 ?_ t
      rintro _ ⟨l, rfl⟩
      exact ⟨l, (congrFun hP _).symm⟩
    · rintro ⟨l, t⟩
      exact AddSubgroup.subset_closure ⟨l, P.injective (hP ▸ t)⟩
  refine ⟨k.diff, k.ne, k.inj, k.vanishing4, k.exists_compact, fun z n n0 m => ?_⟩
  obtain ⟨a, rfl⟩ := exists_rational_period_preimage h.sg z n n0 m
  obtain ⟨t, -, ht⟩ := holomorphic_theta_four_proportional h a
  exact ⟨t, _, ht⟩

theorem exists_level_four_theta_model (h : ComplexThetaRealization e Ω c ε θ)
    (co : oddChar.ProjectiveThetaFourEquivariance ε θ Φ) :
    ∃ (A : AbelianVariety4 L) (d u : _) (π : RationalCoordinatePair (Fin g) ⧸ integerLattice2
      (Fin g) →+ AlgebraicPoints2 A),
      ThetaUniformization2 e A d (periodLattice2 Ω) (holomorphicThetaCoordinates 4 Ω) u ∧
        (∀ a : RationalCoordinatePair (Fin g),
        Points2.mapPoints A e rfl (π a) = u (periodMap Ω (rationalToRealPair a))) ∧
      Function.Injective π ∧ (∀ P, IsOfFinAddOrder P → P ∈ π.range) ∧
      ∀ τ y, π (Φ τ y) = τ • π y := by
  obtain ⟨P, hP⟩ := h.sg.exists_period_map_equiv
  refine exists_equivariant_theta_model (theta_parametrization_of_theta_data h) (.mk' (fun a =>
    periodMap Ω (rationalToRealPair a)) fun a b => by
    rw [← period_map_add]
    refine congrArg (periodMap Ω) ?_
    ext <;> simp [rationalToRealPair]) (fun a =>
      ?_) (exists_rational_period_preimage h.sg) exists_nsmul_mem_lattice Φ fun τ σ s
        a a' q => ?_
  · refine (exists_congr fun l => ?_).trans mem_lattice_iff_real_int_pair.symm
    change periodMap Ω _ = periodMap Ω _ ↔ _
    rw [← hP, P.injective.eq_iff, eq_comm]
  · obtain ⟨x, -, hx⟩ := co τ a a' q
    obtain ⟨t, -, ht⟩ := holomorphic_theta_four_proportional h a
    obtain ⟨t', t0, ht'⟩ := holomorphic_theta_four_proportional h a'
    refine ⟨σ t * e x / t', funext fun b => ?_⟩
    change σ (holomorphicThetaCoordinates 4 Ω (periodMap Ω (rationalToRealPair a)) b) = _ *
      holomorphicThetaCoordinates 4 Ω (periodMap Ω (rationalToRealPair a')) b
    simp only [ht, ht', Pi.smul_apply, smul_eq_mul, map_mul, s, congrFun hx b]
    field_simp

end ArithBounds.AbelianVariety2.Abelian2

end

end

section

section
open ArithBounds.ThetaUniformization ArithBounds.Embedding6 ArithBounds.CoordinateBoundParameters
open Matrix Module
noncomputable section
namespace ArithBounds.AbelianVariety2.Abelian2

variable {K M L : AlgebraicIntermediateField} [NumberField K] [NumberField M] [NumberField L] {A : AbelianVariety4 K}
    {e : RationalAlgebraicClosure →+* ℂ}
  {ε : ℚ → RationalAlgebraicClosure} {g l : ℕ} {X : AlgebraicThetaModel M e ε (Fin g)}
    {π : RationalCoordinatePair (Fin g) →+ AlgebraicPoints2 A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → RationalCoordinatePair n →ₗ[ℚ] RationalCoordinatePair (Fin g)}

open CategoryTheory AlgebraicGeometry in
theorem exists_model_of_period_uniformization {Ω : Matrix (Fin g) (Fin g) ℂ}
    {j : RealCoordinatePair (Fin g) →+ ComplexPoints2 A e} (t : IsPeriodUniformization A Ω j)
    (hε : ∀ t, e (ε t) = expPiI t) :
      ∃ (M : AlgebraicIntermediateField) (_ : NumberField M) (X : AlgebraicThetaModel M e ε (Fin g)) (π : _),
      IsCompatibleTorsionModel A X π ∧ X.Ω = Ω ∧ ∀ a,
        Points2.mapPoints A e rfl (π a) = j (rationalToRealPair a) := by
  obtain ⟨k₁, m, m0, k₂⟩ := t.ker
  let io := Points2.mapPoints A (i := algebraMap K RationalAlgebraicClosure) e rfl
  have inj : Function.Injective io := map_points_injective_of_fields A e rfl
  have alg {n : ℕ} (z : n ≠ 0) {y : ComplexPoints2 A e} (q : n • y = 0) : ∃ P, io P = y :=
    complex_torsion_lifts_to_geometric
      (algebraically_closed_torsion_of_geom geometric_division_and_torsion) rfl z q
  have tor : ∀ {n} {a : RationalCoordinatePair (Fin g)}, n • a ∈ integerLattice2 _ →
    (m * n) • j (rationalToRealPair a) = 0 := fun ha => by
    rw [← map_nsmul, mul_smul]
    exact k₂ _ (nsmul_rat_pair_mem_lattice_iff.2 ha)
  choose π₀ hπ using fun a : RationalCoordinatePair (Fin g) => show ∃ y, io y = j (ratPairToRealHom g a) by
    obtain ⟨n, n0, hn⟩ := exists_nsmul_mem_lattice a
    exact alg (mul_ne_zero m0 n0) (tor hn)
  let π : RationalCoordinatePair (Fin g) →+ AlgebraicPoints2 A :=
    AddMonoidHom.mk' π₀ fun a b => inj (by simp only [map_add, hπ])
  replace hπ : ∀ a, io (π a) = j (rationalToRealPair a) := hπ
  have fx (σ : pointwiseFixingSubgroup (e '' K)) : ∀ z ∈ K, σ.1 (e z) = e z := fun z k => σ.2 _ ⟨z, k, rfl⟩
  let φ : pointwiseFixingSubgroup (e '' K) →* Module.End ℤ (ComplexPoints2 A e) :=
    { toFun σ := (complexPointAutAction A (fx σ)).toIntLinearMap
      map_one' := LinearMap.ext fun P => Points2.ext (by
        change specMap3 (RingHom.id ℂ) ≫ P.toSchemeHom = _
        simp [specMap3])
      map_mul' σ τ := LinearMap.ext fun P => Points2.ext (by
        change specMap3 ((σ.1 : ℂ →+* ℂ).comp (τ.1 : ℂ →+* ℂ)) ≫ P.toSchemeHom =
          specMap3 (σ.1 : ℂ →+* ℂ) ≫ specMap3 (τ.1 : ℂ →+* ℂ) ≫ P.toSchemeHom
        simp [specMap3]) }
  have exists_gl_conj_of_reindex (σ : pointwiseFixingSubgroup (e '' K)) (ν : absoluteFixingGroup K) (q : ∀ z, σ.1 (e z) = e (ν.1 z)) (P) :
      φ σ (io P) = io (ν • P) := Points2.ext (by
    change specMap3 (σ.1 : ℂ →+* ℂ) ≫ specMap3 e ≫ _ =
      specMap3 e ≫ specMap3 (ν.1 : RationalAlgebraicClosure →+* RationalAlgebraicClosure) ≫ _
    rw [← Category.assoc, ← Category.assoc, specMap_comp4, specMap_comp4]
    congr 2
    exact RingHom.ext q)
  obtain ⟨c, E, θ, M, _, Φ, le, c0, thetaRelation, lc, hΦ⟩ :=
    Torsion7.ThetaAction.exists_algebraic_theta_action (φ := φ) ⟨t.sg, ⟨k₁, m, m0, k₂⟩,
    fun σ a => t.surjective _, fun n y z q => by
      obtain ⟨P, rfl⟩ := alg z q
      obtain ⟨S, hS⟩ := exists_finite_fixer_of_point P
      refine ⟨S, fun σ k => ?_⟩
      obtain ⟨ν, hν⟩ := exists_fixing_group_elem_of_complex_aut e (fx σ)
      rw [exists_gl_conj_of_reindex σ ν hν, hS ν fun z w => e.injective ((hν z).symm.trans (k z w))],
    fun σ => t.local_theta_compatibility (fx σ)⟩
  obtain rfl : E = ε := funext fun r => e.injective ((thetaRelation.ex r).trans (hε r).symm)
  have is_galois_of_algebraic_alg_closed (γ : absoluteFixingGroup M) (σ : absoluteFixingGroup K) (q : σ.1 = γ.1) (a a' : RationalCoordinatePair (Fin g))
    (k : σ • π a = π a') :
      Φ γ a = a' := by
    obtain ⟨τ, hτ⟩ := exists_complex_aut_extending_field_aut e γ.1
    refine hΦ γ ⟨τ, ?_⟩ hτ a a' ?_
    · rintro _ ⟨z, w, rfl⟩
      rw [hτ, γ.2 z (le w)]
    · rw [← hπ, ← hπ, exists_gl_conj_of_reindex _ σ (fun z => by rw [q]; exact hτ z), k]
  obtain ⟨m', hm⟩ := Affine.eventual_prime_to_p_torsion_invariance K A
  refine ⟨M, inferInstance, ⟨θ, Φ, Ω, c, Torsion7.theta_action_of_inertia_fixed thetaRelation c0 lc
    ⟨max m' (max m 2), ?_⟩, thetaRelation⟩, π, ⟨le,
    ⟨fun a ha => ?_, m, m0, fun l hl => inj ?_⟩, fun y hy => ?_, is_galois_of_algebraic_alg_closed, j, t, hπ⟩, rfl, hπ⟩
  · rintro γ ⟨l, _, ι, l1, routing_lower_bound⟩ i y hy
    simp only [max_lt_iff] at l1
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine is_galois_of_algebraic_alg_closed γ (transfer15 le γ) rfl a a (Points2.ext (hm l ι l1.1 (m * 2 ^ i) (Nat.Coprime.symm
      ((Fact.out : l.Prime).coprime_iff_not_dvd.2 fun q => ?_)) γ.1 ?_ routing_lower_bound (π a).toOverHom ?_))
    · rcases (Fact.out : l.Prime).dvd_mul.1 q with q | q
      exacts [l1.2.1.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero m0) q),
        l1.2.2.not_ge (Nat.le_of_dvd two_pos ((Fact.out : l.Prime).dvd_of_dvd_pow q))]
    · rintro _ ⟨z, rfl⟩
      exact γ.2 _ (le z.2)
    · refine congrArg Points2.toOverHom (inj (a₁ := (m * 2 ^ i) • π a) (a₂ := 0) ?_)
      rw [map_nsmul, hπ, tor ((QuotientAddGroup.eq_zero_iff (2 ^ i • a)).1 hy), map_zero]
  · exact rat_pair_mem_lattice_iff.1
      (k₁ ((hπ a).symm.trans ((congrArg io ha).trans (map_zero io))))
  · rw [map_nsmul, map_nsmul, hπ, ← mul_one m, tor ((one_smul ℕ l).symm ▸ hl), map_zero]
  · obtain ⟨N, hNNe6, hy⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 hy
    obtain ⟨x, e₁⟩ := t.surjective (io y)
    obtain ⟨a, rfl⟩ := exists_rat_pair_of_nsmul_mem hNNe6.ne' (x := x) (k₁ (by
      rw [AddMonoidHom.mem_ker, map_nsmul, e₁, ← map_nsmul, hy, map_zero]))
    exact ⟨a, inj ((hπ a).trans e₁)⟩

theorem period_map_integer_eq_from_cols (Ω : Matrix (Fin g) (Fin g) ℂ) (a : Fin g ⊕ Fin g → ℤ) :
    periodMap Ω (integerToRealPair (a ∘ Sum.inl, a ∘ Sum.inr)) = fromCols Ω 1 *ᵥ fun j =>
      (a j : ℂ) := by
  rw [fromCols_mulVec, one_mulVec, periodMap]
  congr 2 <;> exact funext fun i => Complex.ofReal_intCast _

theorem period_uniformization_of_kernel_data {σ : K →+* ℂ} {U} {t : Fin g →
    _} {u : _ →+ Points2 A σ} {Ω N : Matrix (Fin g) (Fin g) ℂ}
    {m : ℕ} (d : dimension2 A = g) (x : IsNormalizedComplexUniformization (U := U) t u) (s : IsPeriodMatrix Ω)
      (hNNe6 : N.det ≠ 0) (m0 : m ≠ 0)
    (k : ∀ z, u (N *ᵥ z) = 0 → ∃ a : _ ⊕ Fin g → ℤ, z = fromCols Ω 1 *ᵥ fun j => (a j : ℂ))
    (k' : ∀ a : _ ⊕ Fin g → ℤ, m • u (N *ᵥ fromCols Ω 1 *ᵥ fun j => (a j : ℂ)) = 0) :
    ∃ (e ε : _) (M : AlgebraicIntermediateField) (_ : NumberField M) (X : AlgebraicThetaModel M e ε (Fin g)) (π : _),
      IsCompatibleTorsionModel A X π ∧ X.Ω = Ω ∧
      e.comp (algebraMap K RationalAlgebraicClosure) = σ ∧ ∀ a ∈ integerLattice2 _, π (m • a) = 0 := by
  obtain ⟨e, rfl⟩ : ∃ e : RationalAlgebraicClosure →+* ℂ, e.comp (algebraMap K RationalAlgebraicClosure) = σ := by
    have : Algebra.IsAlgebraic ℚ RationalAlgebraicClosure := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K RationalAlgebraicClosure := Algebra.IsAlgebraic.tower_top (K := ℚ) _
    let _ := σ.toAlgebra
    exact ⟨(IsAlgClosed.lift : RationalAlgebraicClosure →ₐ[K] ℂ).toRingHom,
      RingHom.ext (IsAlgClosed.lift : RationalAlgebraicClosure →ₐ[K] ℂ).commutes⟩
  choose ε hε using fun t : ℚ => mem_range_of_is_algebraic2 e (x := expPiI t)
    (let _ := e.toAlgebra; (isAlgebraic_exp_pi_i_rat t).tower_top RationalAlgebraicClosure)
  obtain ⟨P, hP⟩ := s.exists_period_map_equiv
  let j : RealCoordinatePair (Fin g) →+ ComplexPoints2 A e :=
    (u.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj : ∀ a, j a = u (N *ᵥ periodMap Ω a) := fun a => by rw [← hP]; rfl
  have k₂ : ∀ l ∈ standardLattice g, j (m • l) = 0 := fun l hl => by
    obtain ⟨a, rfl⟩ := mem_lattice_iff_eq_int_pair.1 hl
    rw [map_nsmul, hj, ← k' (Sum.elim a.1 a.2), ← period_map_integer_eq_from_cols]
    rfl
  obtain ⟨M, i, X, π, b, c, h⟩ := exists_model_of_period_uniformization (j := j) ⟨d, s, ⟨fun a z => by
    obtain ⟨l, q⟩ := k _ ((hj a).symm.trans z)
    rw [← period_map_integer_eq_from_cols, ← hP] at q
    exact P.injective q ▸ AddSubgroup.subset_closure ⟨_, rfl⟩, m, m0, k₂⟩, U, t, u, N, x, hNNe6, hj⟩ hε
  refine ⟨e, ε, M, i, X, π, b, c, rfl, fun a z => map_points_injective_of_fields A e rfl ?_⟩
  rw [map_zero, map_nsmul, map_nsmul, h, ← map_nsmul, k₂ _ (rat_pair_mem_lattice_iff.2 z)]

end ArithBounds.AbelianVariety2.Abelian2

end

end

section
open ArithBounds.Embedding6 ArithBounds.CoordinateBoundParameters
open Matrix Module
noncomputable section
namespace ArithBounds.AbelianVariety2.Abelian2

variable {K M : AlgebraicIntermediateField} {A B C : AbelianVariety4 K} {e : RationalAlgebraicClosure →+* ℂ} {ε : ℚ →
    RationalAlgebraicClosure} {g : ℕ} {X : AlgebraicThetaModel M e ε (Fin g)}
  {π : RationalCoordinatePair (Fin g) →+ AlgebraicPoints2 A}

theorem eventually_inertia_fixes_finset [NumberField K] (Y : Finset RationalAlgebraicClosure) :
    ∃ m, ∀ g : absoluteFixingGroup K, IsInertiaAboveBound m g.1 → ∀ z ∈ Y, g.1 z = z := by
  have f := finite_places_inertia_not_in_subgroup (N := (pointwiseFixingSubgroup (Y : Set RationalAlgebraicClosure)).comap
    (absoluteFixingGroup K).subtype) ⟨Y, fun _ a => a⟩
  let E₀ := fun w : IndexSet K => (nonempty_padic_embedding_above w).some
  refine ⟨f.toFinset.sup fun w => (E₀ w).p, fun g ⟨p, hp, e, lt, i⟩ => by_contra fun c => ?_⟩
  let E : PadicEmbeddingAbove (IndexSet.primeOfPadicEmbedding (e.comp (algebraMap K RationalAlgebraicClosure))) :=
    ⟨p, e, fun _ => Iff.rfl⟩
  have a := Finset.le_sup (f := fun w => (E₀ w).p) (f.mem_toFinset.2 ⟨g, ⟨E, i⟩, c⟩)
  have b := ((E₀ _).factor_membership_iff_prime_dvd _).1 ((E.factor_membership_iff_prime_dvd p).2 dvd_rfl)
  rw [Int.natCast_dvd_natCast, Nat.prime_dvd_prime_iff_eq (E₀ _).prime.out hp.out] at b
  exact (b ▸ a).not_gt lt

theorem IsCompatibleTorsionModel.exists_preimage_of_galois_smul (h : IsCompatibleTorsionModel A X π) (σ : absoluteFixingGroup K) (a) :
    ∃ a', σ • π a = π a' := by
  obtain ⟨n, n0, k⟩ := exists_nsmul_image_eq_zero h a
  obtain ⟨a', e⟩ := h.hSurj28 (σ • π a) (isOfFinAddOrder_iff_nsmul_eq_zero.2
    ⟨n, Nat.pos_of_ne_zero n0, by rw [← smul_comm, k, smul_zero]⟩)
  exact ⟨a', e.symm⟩

theorem IsCompatibleTorsionModel.exists_preimage_of_two_power_torsion (h : IsCompatibleTorsionModel A X π) {j : ℕ}
    {P : AlgebraicPoints2 A} (p : 2 ^ j • P = 0) : ∃ a, π a = P :=
  h.hSurj28 P (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨_, by positivity, p⟩)

theorem IsCompatibleTorsionModel.eventually_inertia_fixes_two_primary [NumberField K] [NumberField M]
    (h : IsCompatibleTorsionModel A X π) : ∃ m, ∀ σ : absoluteFixingGroup K, IsInertiaAboveBound m σ.1 →
    ∀ (j : ℕ) (P : AlgebraicPoints2 A), 2 ^ j • P = 0 → σ • P = P := by
  obtain ⟨S, hS⟩ := exists_finset_fixed_implies_mem_fixing_group M
  obtain ⟨m₁, h₁⟩ := eventually_inertia_fixes_finset (K := K) S
  obtain ⟨m₂, h₂⟩ := X.thetaData2.hPointwise27
  obtain ⟨n, n0, hn⟩ := h.ker.2
  obtain ⟨k, c, hc, d⟩ := exists_coprime_mul_pow_dvd (r := 2) n n0
  refine ⟨max m₁ m₂, fun σ i j P p => ?_⟩
  obtain ⟨a, rfl⟩ := h.exists_preimage_of_two_power_torsion p
  let D : AlgebraicPoints2 A →+ AlgebraicPoints2 A := DistribSMul.toAddMonoidHom _ σ - AddMonoidHom.id _
  have hD : ∀ P, D P = σ • P - P := fun _ => rfl
  rw [← sub_eq_zero, ← hD]
  refine vanish_on_two_primary_image π D hc d (exists_nsmul_eq_rational_pair (by
    positivity)) (fun j a p => ?_) j a p
  obtain ⟨a', e⟩ := h.exists_preimage_of_galois_smul σ a
  obtain ⟨γ, hγ⟩ : ∃ γ : absoluteFixingGroup M, σ.1 = γ.1 :=
    ⟨⟨σ.1, hS _ (h₁ σ (Embedding6.antitone_of_le i (le_max_left ..)))⟩, rfl⟩
  have u := h.is_galois_of_algebraic_alg_closed γ σ hγ a a' e
  rw [h₂ γ (hγ ▸ Embedding6.antitone_of_le i (le_max_right ..)) j _ (by
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    exact h.ker.1 ((map_nsmul π _ _).trans p))] at u
  rw [hD, e, ← map_sub, ← map_nsmul]
  exact hn _ (QuotientAddGroup.eq_iff_sub_mem.1 u.symm)

end ArithBounds.AbelianVariety2.Abelian2

end

end

section
open ArithBounds.ThetaUniformization ArithBounds.Embedding6 ArithBounds.CoordinateBoundParameters
open Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace ArithBounds.AbelianVariety2.Abelian2

variable {K F M M' : AlgebraicIntermediateField} {A : AbelianVariety4 K} {B : AbelianVariety4 F} {e : RationalAlgebraicClosure →+* ℂ} {ε : ℚ →
    RationalAlgebraicClosure} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ}
    {j : RealCoordinatePair (Fin g) →+ ComplexPoints2 A e}
  {j' : RealCoordinatePair (Fin g') →+ ComplexPoints2 B e} {X : AlgebraicThetaModel M e ε (Fin g)}
    {Y : AlgebraicThetaModel M' e ε (Fin g')}
  {π : RationalCoordinatePair (Fin g) →+ AlgebraicPoints2 A} {π' : RationalCoordinatePair (Fin g') →+ AlgebraicPoints2 B}

theorem exists_compatible_torsion_model [NumberField K] (A : AbelianVariety4 K) (hε : ∀ t,
    e (ε t) = expPiI t) (h : dimension2 A = g) :
    ∃ (M : AlgebraicIntermediateField) (_ : NumberField M) (X : AlgebraicThetaModel M e ε (Fin g)) (π : _),
      IsCompatibleTorsionModel A X π := by
  obtain ⟨Ω, j, t⟩ := exists_theta_uniformization A e h
  obtain ⟨k₁, m, m0, k₂⟩ := t.ker
  let io := Points2.mapPoints A (i := algebraMap K RationalAlgebraicClosure) e rfl
  have inj : Function.Injective io := map_points_injective_of_fields A e rfl
  have alg {n : ℕ} (z : n ≠ 0) {y : ComplexPoints2 A e} (q : n • y = 0) : ∃ P, io P = y :=
    complex_torsion_lifts_to_geometric
      (algebraically_closed_torsion_of_geom geometric_division_and_torsion) rfl z q
  have tor : ∀ {n} {a : RationalCoordinatePair (Fin g)}, n • a ∈ integerLattice2 _ →
    (m * n) • j (rationalToRealPair a) = 0 := fun ha => by
    rw [← map_nsmul, mul_smul]
    exact k₂ _ (nsmul_rat_pair_mem_lattice_iff.2 ha)
  choose π₀ hπ using fun a : RationalCoordinatePair (Fin g) => show ∃ y, io y = j (ratPairToRealHom g a) by
    obtain ⟨n, n0, hn⟩ := exists_nsmul_mem_lattice a
    exact alg (mul_ne_zero m0 n0) (tor hn)
  let π : RationalCoordinatePair (Fin g) →+ AlgebraicPoints2 A :=
    AddMonoidHom.mk' π₀ fun a b => inj (by simp only [map_add, hπ])
  replace hπ : ∀ a, io (π a) = j (rationalToRealPair a) := hπ
  have fx (σ : pointwiseFixingSubgroup (e '' K)) : ∀ z ∈ K, σ.1 (e z) = e z := fun z k => σ.2 _ ⟨z, k, rfl⟩
  let φ : pointwiseFixingSubgroup (e '' K) →* Module.End ℤ (ComplexPoints2 A e) :=
    { toFun σ := (complexPointAutAction A (fx σ)).toIntLinearMap
      map_one' := LinearMap.ext fun P => Points2.ext (by
        change specMap3 (RingHom.id ℂ) ≫ P.toSchemeHom = _
        simp [specMap3])
      map_mul' σ τ := LinearMap.ext fun P => Points2.ext (by
        change specMap3 ((σ.1 : ℂ →+* ℂ).comp (τ.1 : ℂ →+* ℂ)) ≫ P.toSchemeHom =
          specMap3 (σ.1 : ℂ →+* ℂ) ≫ specMap3 (τ.1 : ℂ →+* ℂ) ≫ P.toSchemeHom
        simp [specMap3]) }
  have exists_gl_conj_of_reindex (σ : pointwiseFixingSubgroup (e '' K)) (ν : absoluteFixingGroup K) (q : ∀ z, σ.1 (e z) = e (ν.1 z)) (P) :
      φ σ (io P) = io (ν • P) := Points2.ext (by
    change specMap3 (σ.1 : ℂ →+* ℂ) ≫ specMap3 e ≫ _ =
      specMap3 e ≫ specMap3 (ν.1 : RationalAlgebraicClosure →+* RationalAlgebraicClosure) ≫ _
    rw [← Category.assoc, ← Category.assoc, specMap_comp4, specMap_comp4]
    congr 2
    exact RingHom.ext q)
  obtain ⟨c, E, θ, M, _, Φ, le, c0, thetaRelation, lc, hΦ⟩ :=
    Torsion7.ThetaAction.exists_algebraic_theta_action (φ := φ) ⟨t.sg, ⟨k₁, m, m0, k₂⟩,
    fun σ a => t.surjective _, fun n y z q => by
      obtain ⟨P, rfl⟩ := alg z q
      obtain ⟨S, hS⟩ := exists_finite_fixer_of_point P
      refine ⟨S, fun σ k => ?_⟩
      obtain ⟨ν, hν⟩ := exists_fixing_group_elem_of_complex_aut e (fx σ)
      rw [exists_gl_conj_of_reindex σ ν hν, hS ν fun z w => e.injective ((hν z).symm.trans (k z w))],
    fun σ => t.local_theta_compatibility (fx σ)⟩
  obtain rfl : E = ε := funext fun r => e.injective ((thetaRelation.ex r).trans (hε r).symm)
  have is_galois_of_algebraic_alg_closed (γ : absoluteFixingGroup M) (σ : absoluteFixingGroup K) (q : σ.1 = γ.1) (a a' : RationalCoordinatePair (Fin g))
    (k : σ • π a = π a') :
      Φ γ a = a' := by
    obtain ⟨τ, hτ⟩ := exists_complex_aut_extending_field_aut e γ.1
    refine hΦ γ ⟨τ, ?_⟩ hτ a a' ?_
    · rintro _ ⟨z, w, rfl⟩
      rw [hτ, γ.2 z (le w)]
    · rw [← hπ, ← hπ, exists_gl_conj_of_reindex _ σ (fun z => by rw [q]; exact hτ z), k]
  obtain ⟨m', hm⟩ := Affine.eventual_prime_to_p_torsion_invariance K A
  refine ⟨M, inferInstance, ⟨θ, Φ, Ω, c, Torsion7.theta_action_of_inertia_fixed thetaRelation c0 lc
    ⟨max m' (max m 2), ?_⟩, thetaRelation⟩, π, le,
    ⟨fun a ha => ?_, m, m0, fun l hl => inj ?_⟩, fun y hy => ?_, is_galois_of_algebraic_alg_closed, j, t, hπ⟩
  · rintro γ ⟨l, _, ι, l1, routing_lower_bound⟩ i y hy
    simp only [max_lt_iff] at l1
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine is_galois_of_algebraic_alg_closed γ (transfer15 le γ) rfl a a (Points2.ext (hm l ι l1.1 (m * 2 ^ i) (Nat.Coprime.symm
      ((Fact.out : l.Prime).coprime_iff_not_dvd.2 fun q => ?_)) γ.1 ?_ routing_lower_bound (π a).toOverHom ?_))
    · rcases (Fact.out : l.Prime).dvd_mul.1 q with q | q
      exacts [l1.2.1.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero m0) q),
        l1.2.2.not_ge (Nat.le_of_dvd two_pos ((Fact.out : l.Prime).dvd_of_dvd_pow q))]
    · rintro _ ⟨z, rfl⟩
      exact γ.2 _ (le z.2)
    · refine congrArg Points2.toOverHom (inj (a₁ := (m * 2 ^ i) • π a) (a₂ := 0) ?_)
      rw [map_nsmul, hπ, tor ((QuotientAddGroup.eq_zero_iff (2 ^ i • a)).1 hy), map_zero]
  · exact rat_pair_mem_lattice_iff.1
      (k₁ ((hπ a).symm.trans ((congrArg io ha).trans (map_zero io))))
  · rw [map_nsmul, map_nsmul, hπ, ← mul_one m, tor ((one_smul ℕ l).symm ▸ hl), map_zero]
  · obtain ⟨N, hNNe6, hy⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 hy
    obtain ⟨x, e₁⟩ := t.surjective (io y)
    obtain ⟨a, rfl⟩ := exists_rat_pair_of_nsmul_mem hNNe6.ne' (x := x) (k₁ (by
      rw [AddMonoidHom.mem_ker, map_nsmul, e₁, ← map_nsmul, hy, map_zero]))
    exact ⟨a, inj ((hπ a).trans e₁)⟩

end ArithBounds.AbelianVariety2.Abelian2

end

end

end
