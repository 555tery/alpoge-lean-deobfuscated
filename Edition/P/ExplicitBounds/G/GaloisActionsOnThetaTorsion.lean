/- Reading edition
Uses uniqueness and countability of integral pairing forms to obtain linear
representatives of Galois actions preserving theta values up to scale and transforming
symplectic phases.
-/

import P.ExplicitBounds.T.ThetaCorrespondenceRealization

open ArithBounds.ThetaUniformization ArithBounds.Embedding6
namespace ArithBounds.CoordinateBoundParameters.Torsion7

open Matrix Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω H : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ}
    {M : AlgebraicIntermediateField}
  {e : RationalAlgebraicClosure →+* ℂ} {A : Type} [AddCommGroup A] {K : AddSubgroup (RealCoordinatePair (Fin g))}
  {G : AddSubgroup ((Fin g → ℂ) × RealCoordinatePair (Fin g))}
section
variable {j : RealCoordinatePair (Fin g) →+ A} {φ : pointwiseFixingSubgroup (e '' M) →* Module.End ℤ A}
    {τ : RingAut ℂ}
  {a a' a'' b b' : RealCoordinatePair (Fin g)} {n : ℕ}

variable (j φ) in
def IsActionLift (σ : RingAut ℂ) (a a' : RealCoordinatePair (Fin g)) : Prop :=
  ∃ h : σ ∈ pointwiseFixingSubgroup (e '' M), φ ⟨σ, h⟩ (j a) = j a'

theorem mem_fixing_group_of_fixes_image (hσ : ∀ z ∈ M, σ (e z) = e z) :
    σ ∈ pointwiseFixingSubgroup (e '' M) := by
  rintro _ ⟨z, hz, rfl⟩
  exact hσ z hz

theorem action_apply_inv (s : pointwiseFixingSubgroup (e '' M)) (y : A) :
    φ s (φ s⁻¹ y) = y := by
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

theorem action_injective2 (s : pointwiseFixingSubgroup (e '' M)) : Function.Injective (φ s) :=
  Function.LeftInverse.injective (g := φ s⁻¹) fun y => by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

theorem exists_action_lift_and_preimage (h : ThetaAction Ω j φ) (hσ : ∀ z ∈ M,
    σ (e z) = e z) (a : RealCoordinatePair (Fin g)) :
    (∃ a', IsActionLift j φ σ a a') ∧ ∃ a', IsActionLift j φ σ a' a :=
  ⟨(h.mem ⟨σ, mem_fixing_group_of_fixes_image hσ⟩ a).imp fun _ k => ⟨_, k.symm⟩,
    (h.mem (⟨σ, mem_fixing_group_of_fixes_image hσ⟩ : pointwiseFixingSubgroup _)⁻¹ a).imp fun _ k =>
      ⟨mem_fixing_group_of_fixes_image hσ, (congrArg _ k).trans (action_apply_inv _ _)⟩⟩

theorem action_lift_nsmul_zero_iff (_ : ∀ z ∈ M, σ (e z) = e z) (k : IsActionLift j φ σ a a')
    (n : ℕ) :
    j (n • a) = 0 ↔ j (n • a') = 0 := by
  rw [map_nsmul, map_nsmul, ← k.2, ← map_nsmul (φ _), map_eq_zero_iff _ (action_injective2 _)]

theorem action_lift_mul (h : IsActionLift j φ σ a a') (k : IsActionLift j φ τ a' a'') :
    IsActionLift j φ (τ * σ) a a'' :=
  ⟨mul_mem k.1 h.1, by
    rw [← k.2, ← h.2, ← Module.End.mul_apply, ← map_mul]
    rfl⟩

theorem action_lift_one (a : RealCoordinatePair (Fin g)) : IsActionLift j φ 1 a a :=
  ⟨one_mem _, LinearMap.congr_fun φ.map_one _⟩

theorem action_lift_sub_mem_kernel (h : IsActionLift j φ σ a a') (k : IsActionLift j φ σ a a'') :
    a' - a'' ∈ j.ker := by
  rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero]
  exact h.2.symm.trans k.2

theorem torsion_action_determined_by_finset (h : ThetaAction Ω j φ) (hn : n ≠ 0) (ha : j (n • a) = 0) :
    ∃ S : Finset RationalAlgebraicClosure,
    ∀ σ τ : RingAut ℂ, (∀ z ∈ M, σ (e z) = e z) → (∀ z ∈ M, τ (e z) = e z) →
      (∀ z ∈ S, σ (e z) = τ (e z)) → ∀ a', IsActionLift j φ σ a a' → IsActionLift j φ τ a a' := by
  obtain ⟨S, hS⟩ := h.tor n (j a) hn (map_nsmul j n a ▸ ha)
  refine ⟨S, fun σ τ hσ hτ q a' m => ⟨mem_fixing_group_of_fixes_image hτ, ?_⟩⟩
  have := hS ((⟨σ, mem_fixing_group_of_fixes_image hσ⟩ : pointwiseFixingSubgroup _)⁻¹ * ⟨τ,
    mem_fixing_group_of_fixes_image hτ⟩) fun z hz => σ.symm_apply_eq.2 (q z hz).symm
  rw [← m.2, ← action_apply_inv ⟨σ, mem_fixing_group_of_fixes_image hσ⟩ (φ _ (j a)),
    ← Module.End.mul_apply (φ _⁻¹), ← map_mul, this]

theorem exists_integral_form_and_theta_lifts (h : ThetaAction Ω j φ) (hσ : ∀ z ∈ M, σ (e z) = e z) :
    ∃ (A : LinearMap.BilinForm ℝ (RealCoordinatePair (Fin g))) (F : RealCoordinatePair (Fin g) → ℂ),
      (∀ a ∈ j.ker, ∀ b ∈ j.ker, ∃ n : ℤ, A a b = n) ∧
      ((∀ a b, A a b = 16 * symplecticPairing3 a b) → IsThetaForm Ω 1 F ∧ ∀ l ∈ j.ker,
        twisted_translate 1 (16 • l) F = F) ∧
      ∀ n : ℕ, n ≠ 0 → ∃ (U : RealCoordinatePair (Fin g) →ₗ[ℝ] RealCoordinatePair (Fin g)) (d : ℂ), ∀ a,
        j (n • a) = 0 →
        IsActionLift j φ σ a (U a) ∧ σ (theta7 Ω (4 • a)) = d * F (4 • U a) ∧
          ∀ b, j (n • b) = 0 → σ (expPiI (16 * symplecticPairing3 a b)) = expPiI (A (U a) (U b)) := by
  classical
  obtain ⟨P, hP⟩ := h.sg.exists_period_map_equiv
  obtain ⟨m, m0, hm⟩ := h.ker.2
  let Λ : AddSubgroup (Fin g → ℂ) := j.ker.map P.toLinearEquiv.toLinearMap.toAddMonoidHom
  have lt : IsFullLattice Λ := by
    refine ⟨discreteTopology_iff_isOpen_singleton_zero.2 ?_, eq_top_iff.2 fun z _ => ?_⟩
    · convert (Metric.isOpen_ball (x := 0) (ε := 1)).preimage
        (P.symm.continuous.comp (continuous_subtype_val (p := (· ∈ Λ)))) using 1
      ext ⟨_, a, ha, rfl⟩
      obtain ⟨l, rfl⟩ := exists_int_pair_of_mem_lattice (h.ker.1 ha)
      simp only [Set.mem_singleton_iff, Set.mem_preimage, Function.comp_apply, mem_ball_zero_iff,
        Subtype.ext_iff]
      change P (integerToRealPair l) = 0 ↔ ‖P.symm (P (integerToRealPair l))‖ < 1
      rw [P.symm_apply_apply, map_eq_zero_iff P P.injective]
      refine ⟨fun e => by simp [e], fun e => ?_⟩
      have k : ∀ x : ℤ, ‖(x : ℝ)‖ < 1 → (x : ℝ) = 0 := fun x hx => by
        rw [Real.norm_eq_abs] at hx
        exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast hx)
      exact Prod.ext (funext fun i =>
        k _ (((norm_le_pi_norm _ i).trans (norm_fst_le _)).trans_lt e))
        (funext fun i => k _ (((norm_le_pi_norm _ i).trans (norm_snd_le _)).trans_lt e))
    · obtain ⟨a, rfl⟩ := P.surjective z
      rw [← (standardPairBasis g).sum_repr a, map_sum]
      refine sum_mem fun i _ => ?_
      rw [← inv_smul_smul₀ (Nat.cast_ne_zero.2 m0 : (m : ℝ) ≠ 0) (standardPairBasis g i), map_smul,
        map_smul,
        Nat.cast_smul_eq_nsmul]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
        (Submodule.subset_span ⟨_, hm _ (standard_pair_basis_mem_lattice i), rfl⟩))
  let G : AddSubgroup ((Fin g → ℂ) × RealCoordinatePair (Fin g)) :=
    ((φ ⟨σ, mem_fixing_group_of_fixes_image hσ⟩).toAddMonoidHom.comp
      (j.comp (AddMonoidHom.snd _ _))).eqLocus
      (j.comp (P.symm.toLinearEquiv.toLinearMap.toAddMonoidHom.comp (AddMonoidHom.fst _ _)))
  have combinedGeneratorSystem {z a} : (z, a) ∈ G ↔ φ ⟨σ, mem_fixing_group_of_fixes_image hσ⟩ (j a) = j (P.symm z) :=
    Iff.rfl
  have cg : ThetaCorrespondence Ω σ Λ j.ker G := ⟨h.sg, lt, h.ker,
    fun z => (exists_action_lift_and_preimage h hσ (P.symm z)).2.imp fun _ k => k.2,
    fun a => (exists_action_lift_and_preimage h hσ a).1.elim fun a' k => ⟨P a', combinedGeneratorSystem.2 (by
      rw [P.symm_apply_apply, k.2])⟩,
    fun z => by
      rw [combinedGeneratorSystem, map_zero, map_zero]
      exact ⟨fun k => ⟨_, k.symm, P.apply_symm_apply z⟩, by
        rintro ⟨l, hl, rfl⟩
        exact (hl.symm.trans (congrArg j (P.symm_apply_apply l).symm))⟩,
    fun a => by rw [combinedGeneratorSystem, map_zero, map_zero, map_eq_zero_iff _ (action_injective2 _)]; rfl,
    fun x => (h.hTranslate6 ⟨σ, mem_fixing_group_of_fixes_image hσ⟩ x).imp fun q k => k.mono fun z k =>
      ⟨k.1, fun a c =>
      k.2 a _ c (hP ▸ P.apply_symm_apply z)⟩⟩
  obtain ⟨H, ϑ, atomEval, hFirstProduct, hSecondProduct, hDeltaLe4⟩ := cg.exists_theta_function_and_linear_lifts
  let η : RealCoordinatePair (Fin g) → ℂ :=
    fun a => Complex.exp (-(Real.pi / 2) * hermitianPairing H (P a) (P a))
  have total_degree_aeval_le_sq := differentiable_pi.1 atomEval.diff
  let A : LinearMap.BilinForm ℝ (RealCoordinatePair (Fin g)) :=
    LinearMap.mk₂ ℝ (fun a b => (hermitianPairing H (P a) (P b)).im)
    (fun _ _ _ => by simp [hermitianPairing, mulVec_add]) (fun _ _ _ => by
      simp [hermitianPairing, mulVec_smul])
    (fun _ _ _ => by simp [hermitianPairing]) fun _ _ _ => by simp [hermitianPairing]
  have pe' : ∀ l, j l = 0 → ∀ a, η (a + l) • ϑ (P (a + l)) = expPiI (A a l) • η a • ϑ (P a) :=
    fun l hl a => by
      simp only [η, map_add, hFirstProduct (P l) ⟨l, hl, rfl⟩, smul_smul, expPiI]
      congr 1
      rw [← Complex.exp_add, ← Complex.exp_add, pairing_add_add,
        pairing_swap_eq_conj atomEval.hermitian2 (P a) (P l)]
      congr 1
      have := Complex.sub_conj (hermitianPairing H (P a) (P l))
      push_cast at this
      change _ = _ * ((hermitianPairing H (P a) (P l)).im : ℂ) + _
      linear_combination (Real.pi / 2 : ℂ) * this
  have t0 : ϑ ≠ 0 := fun z => by
    obtain ⟨c, hc⟩ := hSecondProduct 0 0 G.zero_mem
    exact (theta_four_addition_law h.sg).ne 0 (funext fun b => by
      simpa [z] using congrFun hc b)
  refine ⟨A, fun a => η ((4⁻¹ : ℝ) • a) * ϑ (P ((4⁻¹ : ℝ) • a)) 0, fun a ha b hb =>
    (IsThetaFunction.posSemidef_integral_and_invariant atomEval lt t0).2.1 _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩,
    fun k => ⟨?_, fun l hl => funext fun a => ?_⟩, fun n n0 => ?_⟩
  · obtain ⟨f, f1, f2⟩ :=
      exists_holomorphic_quadratic_correction h.sg atomEval.hermitian2 fun a b => hP ▸ k a b
    refine ⟨fun z => Complex.exp (-(Real.pi / 32) * f z) * ϑ ((4⁻¹ : ℂ) • z) 0,
      ((f1.const_mul _).cexp).mul ((total_degree_aeval_le_sq 0).comp (by fun_prop)), fun a => ?_⟩
    have e : P ((4⁻¹ : ℝ) • a) = (4⁻¹ : ℂ) • periodMap Ω a := by
      rw [map_smul, hP, ← Complex.coe_smul]
      norm_num
    simp only [η, e, f2, expPiI, ← mul_assoc, ← Complex.exp_add]
    congr 2
    simp only [hermitianPairing, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    simp
    ring
  · have e := congrFun (pe' (4 • l) (by rw [map_nsmul, show j l = 0 from hl, smul_zero])
      ((4⁻¹ : ℝ) • a)) 0
    rw [twisted_translate, show (4⁻¹ : ℝ) • (a + 16 • l) = (4⁻¹ : ℝ) • a + 4 • l by module]
    simp only [Pi.smul_apply, smul_eq_mul] at e
    rw [e, ← mul_assoc, ← exp_pi_i_add, k, ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ,
      symplectic_smul_left, symplectic_smul_left, symplectic_smul_right,
        symplectic_skew l]
    push_cast
    rw [show _ + _ = (0 : ℂ) by ring, exp_pi_i_zero, one_mul]
  · obtain ⟨U, d, hU⟩ := hDeltaLe4 n n0
    refine ⟨P.symm.toLinearEquiv.toLinearMap ∘ₗ U, d, fun a ha => ?_⟩
    obtain ⟨u1, hLeMul3, hLeU⟩ := hU a ha
    have p (x) : P ((P.symm.toLinearEquiv.toLinearMap ∘ₗ U) x) = U x := P.apply_symm_apply _
    refine ⟨⟨mem_fixing_group_of_fixes_image hσ, u1⟩, ?_, fun b hb => (hLeU b hb).trans (by
      rw [← p a, ← p b]; rfl)⟩
    beta_reduce
    rw [show ∀ x : RealCoordinatePair (Fin g), (4⁻¹ : ℝ) • 4 • x = x from fun x => by module]
    simp only [η, p]
    refine Eq.trans (congrArg σ ?_) ((congrFun hLeMul3 0).trans (mul_assoc _ _ _))
    have : boundedToRealPair (0 : BoundedCoordinatePair (Fin g) 4) = 0 := by ext <;> simp [boundedToRealPair]
    rw [thetaCoordinates, this, twisted_translate_zero, Nat.cast_smul_eq_nsmul]

variable (j) in
def IsIntegralOnKernel (B : LinearMap.BilinForm ℝ (RealCoordinatePair (Fin g))) : Prop :=
  ∀ a ∈ j.ker, ∀ b ∈ j.ker, ∃ n : ℤ, B a b = n

variable (j φ) in
def RespectsTorsionPairing (B : LinearMap.BilinForm ℝ (RealCoordinatePair (Fin g))) (σ : RingAut ℂ) : Prop :=
  ∀ (n : ℕ) a b a' b', n ≠ 0 → j (n • a) = 0 → j (n • b) = 0 → IsActionLift j φ σ a a' →
    IsActionLift j φ σ b b' →
    σ (expPiI (16 * symplecticPairing3 a b) ^ (2 * n)) = expPiI (B a' b') ^ (2 * n)

variable {B B' : LinearMap.BilinForm ℝ (RealCoordinatePair (Fin g))}

theorem respects_pairing_of_linear_lifts (hσ : ∀ z ∈ M, σ (e z) = e z) (hB : IsIntegralOnKernel j B)
    (h : ∀ n : ℕ, n ≠ 0 →
    ∃ U : RealCoordinatePair (Fin g) →ₗ[ℝ] RealCoordinatePair (Fin g), ∀ a, j (n • a) = 0 →
      IsActionLift j φ σ a (U a) ∧
      ∀ b, j (n • b) = 0 → σ (expPiI (16 * symplecticPairing3 a b)) = expPiI (B (U a) (U b))) :
        RespectsTorsionPairing j φ B σ := by
  intro n a b a' b' n0 ha hb m m'
  obtain ⟨U, hU⟩ := h n n0
  obtain ⟨x, hx⟩ :=
    hB _ (action_lift_sub_mem_kernel m (hU a ha).1) _
    ((action_lift_nsmul_zero_iff hσ m' n).1 hb)
  obtain ⟨y, hy⟩ :=
    hB _ ((action_lift_nsmul_zero_iff hσ (hU a ha).1 n).1 ha) _ (action_lift_sub_mem_kernel m'
    (hU b hb).1)
  rw [map_pow, (hU a ha).2 b hb, ← exp_pi_i_nat_mul, ← exp_pi_i_nat_mul]
  simp only [map_nsmul, map_sub, LinearMap.sub_apply, LinearMap.smul_apply, smul_sub] at hx hy
  simp only [nsmul_eq_mul] at hx hy
  refine (exp_pi_i_eq_of_add_two_int (x + y) ?_).symm
  have : ((n * (B a' b' - B (U a) (U b)) : ℝ) : ℂ) = (x + y : ℝ) := by
    rw [← hx, ← hy]
    congr 1
    ring
  push_cast at this ⊢
  linear_combination 2 * this

theorem torsion_pairing_form_unique (h : ThetaAction Ω j φ) (hσ : ∀ z ∈ M,
    σ (e z) = e z) (k : RespectsTorsionPairing j φ B σ)
    (k' : RespectsTorsionPairing j φ B' σ) : B = B' := by
  obtain ⟨m, m0, hm⟩ := h.ker.2
  refine bilinForm_ext_scaled_basis m0 fun i i' => ?_
  have h1 := hm _ (standard_pair_basis_mem_lattice i)
  have h2 := hm _ (standard_pair_basis_mem_lattice i')
  generalize m • standardPairBasis g i = x at h1
  generalize m • standardPairBasis g i' = y at h2
  obtain ⟨n, hn⟩ := exists_nat_gt |B x y - B' x y|
  have n1 : (0 : ℝ) < n := (abs_nonneg _).trans_lt hn
  have n0 : n ≠ 0 := by exact_mod_cast n1.ne'
  have c : ∀ x : RealCoordinatePair (Fin g), n • (n : ℝ)⁻¹ • x = x := fun x => by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ n1.ne']
  obtain ⟨a, ha⟩ := (exists_action_lift_and_preimage h hσ ((n : ℝ)⁻¹ • x)).2
  obtain ⟨b, hb⟩ := (exists_action_lift_and_preimage h hσ ((n : ℝ)⁻¹ • y)).2
  have a1 := (action_lift_nsmul_zero_iff hσ ha n).2 (by rwa [c])
  have b1 := (action_lift_nsmul_zero_iff hσ hb n).2 (by rwa [c])
  have q := (k n a b _ _ n0 a1 b1 ha hb).symm.trans (k' n a b _ _ n0 a1 b1 ha hb)
  rw [← exp_pi_i_nat_mul, ← exp_pi_i_nat_mul] at q
  obtain ⟨z, hz⟩ :=
    is_integer_of_exp_two_pi_i_eq_one (r := (B x y - B' x y) / n) (mul_right_cancel₀
    (exp_pi_i_ne_zero ((2 * n : ℕ) * (B' ((n : ℝ)⁻¹ • x) ((n : ℝ)⁻¹ • y) : ℝ))) (by
      have : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n0
      rw [← exp_pi_i_add, one_mul, ← q]
      congr 1
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      push_cast
      field_simp
      ring))
  have : |(z : ℝ)| < 1 := by rwa [← hz, abs_div, abs_of_pos n1, div_lt_one n1]
  rw [Int.abs_lt_one_iff.1 (show |z| < 1 by exact_mod_cast this), Int.cast_zero,
    div_eq_zero_iff] at hz
  exact sub_eq_zero.1 (hz.resolve_right n1.ne')

theorem torsion_pairing_power_algebraic (h : ThetaAction Ω j φ) (n0 : n ≠ 0) (ha : j (n • a) = 0)
    (hb : j (n • b) = 0) :
    ∃ z, e z = expPiI (16 * symplecticPairing3 a b) ^ (2 * n) := by
  obtain ⟨l, hl⟩ := mem_lattice_iff_int_pair_eq.1 (h.ker.1 ha)
  obtain ⟨l', hl'⟩ := mem_lattice_iff_int_pair_eq.1 (h.ker.1 hb)
  have := symplectic_lattice_pair l l'
  rw [hl, hl', ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, symplectic_smul_left,
    symplectic_smul_right] at this
  refine mem_range_of_is_algebraic2 e (@IsAlgebraic.of_pow _ _ _ _ e.toAlgebra _ n
    (Nat.pos_of_ne_zero n0) ?_)
  rw [← pow_mul, ← exp_pi_i_nat_mul, exp_pi_i_eq_of_add_two_int (t := 0) (16 * (l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1)) (by
    have := congrArg ((↑) : ℝ → ℂ) this
    push_cast at this ⊢
    linear_combination 32 * this), exp_pi_i_zero]
  exact @isAlgebraic_one _ _ _ _ e.toAlgebra _

theorem countable_integral_forms (h : ThetaAction Ω j φ) :
    {B | IsIntegralOnKernel j B}.Countable := by
  obtain ⟨m, m0, hm⟩ := h.ker.2
  refine Set.Countable.mono (fun B k => ?_) (Set.Countable.preimage
    (f := fun (B : LinearMap.BilinForm ℝ (RealCoordinatePair (Fin g))) (i : (Fin g ⊕ Fin g) ×
      (Fin g ⊕ Fin g)) =>
      B (m • standardPairBasis g i.1) (m • standardPairBasis g i.2)) (Set.countable_univ_pi fun _ =>
      Set.countable_range ((↑) : ℤ → ℝ)) fun B B' k => bilinForm_ext_scaled_basis m0 fun i i' =>
        congrFun k (i, i'))
  intro i _
  obtain ⟨z, hz⟩ :=
    k _ (hm _ (standard_pair_basis_mem_lattice i.1)) _
    (hm _ (standard_pair_basis_mem_lattice i.2))
  exact ⟨z, hz.symm⟩

theorem exists_finset_fixing_scaled_pairing (h : ThetaAction Ω j φ) :
    ∃ S : Finset RationalAlgebraicClosure, ∀ γ : absoluteFixingGroup M, (∀ z ∈ S, γ.1 z = z) →
    ∀ σ : RingAut ℂ, (∀ z, σ (e z) = e (γ.1 z)) → RespectsTorsionPairing j φ (scaledSymplecticForm g) σ := by
  have hFixK2 : ∀ {γ : absoluteFixingGroup M} {σ : RingAut ℂ}, (∀ z, σ (e z) = e (γ.1 z)) → ∀ z ∈ M,
    σ (e z) = e z :=
    fun {γ σ} h z hz => by rw [h, γ.2 z hz]
  have := (countable_integral_forms h).to_subtype
  have fin : ∀ (n : ℕ) a b, n ≠ 0 → j (n • a) = 0 → j (n • b) = 0 → ∃ S : Finset RationalAlgebraicClosure,
      ∀ (γ γ' : absoluteFixingGroup M) (σ σ' : RingAut ℂ), (∀ z, σ (e z) = e (γ.1 z)) →
      (∀ z, σ' (e z) = e (γ'.1 z)) → (∀ z ∈ S, γ'.1 z = γ.1 z) →
      (∀ a', IsActionLift j φ σ a a' → IsActionLift j φ σ' a a') ∧ (∀ b', IsActionLift j φ σ b b' →
        IsActionLift j φ σ' b b') ∧
        σ (expPiI (16 * symplecticPairing3 a b) ^ (2 * n)) = σ'
          (expPiI (16 * symplecticPairing3 a b) ^ (2 * n)) := fun n a b n0 ha hb => by
    classical
    obtain ⟨S, hS⟩ := torsion_action_determined_by_finset h n0 ha
    obtain ⟨S', hS'⟩ := torsion_action_determined_by_finset h n0 hb
    obtain ⟨z, hz⟩ := torsion_pairing_power_algebraic h n0 ha hb
    exact ⟨insert z (S ∪ S'), fun γ γ' σ σ' h₃ h₄ h₅ => ⟨hS σ σ' (hFixK2 h₃) (hFixK2 h₄) fun z hz => by
      rw [h₃, h₄, h₅ z (by simp [hz])], hS' σ σ' (hFixK2 h₃) (hFixK2 h₄) fun z hz => by
      rw [h₃, h₄, h₅ z (by simp [hz])], by rw [← hz, h₃, h₄, h₅ z (by simp)]⟩⟩
  obtain ⟨B, γ₀, S, -, k⟩ :=
    exists_basic_open_subset_of_countable_cover (M := M) (ι := {B | IsIntegralOnKernel j B}) ∅
    (fun B => {γ | ∀ σ : RingAut ℂ, (∀ z, σ (e z) = e (γ.1 z)) → RespectsTorsionPairing j φ B.1 σ})
    (fun γ _ => by
      obtain ⟨σ₀, h₀⟩ := exists_complex_aut_lifting_aut e γ.1
      obtain ⟨B, F, a1, -, a2⟩ := exists_integral_form_and_theta_lifts h (hFixK2 h₀)
      refine ⟨⟨B, a1⟩, fun σ hσ n a b a' b' n0 ha hb m m' => ?_⟩
      obtain ⟨S, hS⟩ := fin n a b n0 ha hb
      obtain ⟨u₁, secondVolume, u₃⟩ := hS γ γ σ σ₀ hσ h₀ fun _ _ => rfl
      exact u₃.trans (respects_pairing_of_linear_lifts (hFixK2 h₀) a1 (fun n n0 => let ⟨U, _, k⟩ := a2 n n0
        ⟨U, fun a ha => ⟨(k a ha).1, (k a ha).2.2⟩⟩) n a b a' b' n0 ha hb (u₁ _ m) (secondVolume _ m')))
    fun B γ _ q => by
      simp only [Set.mem_ofPred_eq, RespectsTorsionPairing, not_forall] at q
      obtain ⟨σ, hσ, n, a, b, a', b', n0, ha, hb, m, m', q⟩ := q
      obtain ⟨S, hS⟩ := fin n a b n0 ha hb
      refine ⟨S, fun γ' _ h₂ h₃ => ?_⟩
      obtain ⟨σ', h'⟩ := exists_complex_aut_lifting_aut e γ'.1
      obtain ⟨u₁, secondVolume, u₃⟩ := hS γ γ' σ σ' hσ h' h₂
      exact q (u₃.trans (h₃ σ' h' n a b a' b' n0 ha hb (u₁ _ m) (secondVolume _ m')))
  refine ⟨S, fun γ hγ σ hσ n a b a' b' n0 ha hb m m' => ?_⟩
  obtain ⟨σ₀, h₀⟩ := exists_complex_aut_lifting_aut e γ₀.1
  obtain ⟨a'', q⟩ := (exists_action_lift_and_preimage h (hFixK2 h₀) a').1
  obtain ⟨b'', q'⟩ := (exists_action_lift_and_preimage h (hFixK2 h₀) b').1
  have e1 := k γ₀ (by
    simp) (fun _ _ => rfl) σ₀ h₀ n a' b' a'' b'' n0
      ((action_lift_nsmul_zero_iff (hFixK2 hσ) m n).1 ha)
    ((action_lift_nsmul_zero_iff (hFixK2 hσ) m' n).1 hb) q q'
  have e2 := k (γ₀ * γ) (by simp) (fun z hz => congrArg γ₀.1 (hγ z hz)) (σ₀ * σ)
    (fun z => (congrArg σ₀ (hσ z)).trans (h₀ _)) n a b a'' b'' n0 ha hb
      (action_lift_mul m q) (action_lift_mul m' q')
  refine (σ₀.injective (e2.trans e1.symm)).trans ?_
  simp [scaledSymplecticForm]

end

theorem ThetaAction.exists_finset_theta_torsion_lifts [NumberField M] {j : RealCoordinatePair (Fin g) →+ A}
    {φ : pointwiseFixingSubgroup (e '' M) →* Module.End ℤ A}
    (h : ThetaAction Ω j φ) :
    ∃ S : Finset RationalAlgebraicClosure, ∀ σ : pointwiseFixingSubgroup (e '' M), (∀ z ∈ S, σ.1 (e z) = e z) → ∀ n : ℕ,
      n ≠ 0 →
      ∃ (U : RealCoordinatePair (Fin g) →ₗ[ℝ] RealCoordinatePair (Fin g)) (d : ℂ), (∀ l ∈ standardLattice g,
        U l ∈ standardLattice g) ∧ ∀ a, n • a ∈ standardLattice g →
        φ σ (j a) = j (U a) ∧ σ.1 (theta7 Ω a) = d * theta7 Ω (U a) ∧
          ∀ b, n • b ∈ standardLattice g →
            σ.1 (expPiI (symplecticPairing3 a b)) = expPiI (symplecticPairing3 (U a) (U b)) := by
  classical
  obtain ⟨m, m0, hm⟩ := h.ker.2
  obtain ⟨S₀, h₀⟩ := exists_finset_fixing_scaled_pairing h
  obtain ⟨c, hc⟩ : ∃ c, c = 16 * m := ⟨_, rfl⟩
  have c0 : c ≠ 0 := by omega
  have c1 : ((2 * c : ℕ) : ℝ) ≠ 0 := by positivity
  have inv : ∀ {k : ℕ} (x : RealCoordinatePair (Fin g)), (k : ℝ) ≠ 0 → k • (k : ℝ)⁻¹ • x = x :=
    fun x hk => by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ hk]
  choose S hS using fun i => torsion_action_determined_by_finset h (n := m * (2 * c))
    (a := ((2 * c : ℕ) : ℝ)⁻¹ • standardPairBasis g i) (by positivity) (by
      rw [mul_smul, inv _ c1]
      exact hm _ (standard_pair_basis_mem_lattice i))
  refine ⟨S₀ ∪ Finset.univ.biUnion S, fun ⟨σ, h₁⟩ h₂ n n0 => ?_⟩
  obtain ⟨γ, hσ⟩ := exists_fixing_group_elem_of_complex_aut e (K := M) fun z hz => h₁ _ ⟨z, hz, rfl⟩
  have hγ (z) (hz : z ∈ S₀ ∪ Finset.univ.biUnion S) : γ.1 z = z :=
    e.injective ((hσ z).symm.trans (h₂ z hz))
  have hFixK2 : ∀ z ∈ M, σ (e z) = e z := fun z hz => by rw [hσ, γ.2 z hz]
  obtain ⟨B, F, a1, a2, a3⟩ := exists_integral_form_and_theta_lifts h hFixK2
  obtain rfl :=
    torsion_pairing_form_unique h hFixK2 (respects_pairing_of_linear_lifts hFixK2 a1 fun n n0 =>
    let ⟨U, _, k⟩ := a3 n n0
    ⟨U, fun a ha => ⟨(k a ha).1, (k a ha).2.2⟩⟩)
    (h₀ γ (fun z hz => hγ z (Finset.mem_union_left _ hz)) σ hσ)
  obtain ⟨f1, f2⟩ := a2 fun _ _ => rfl
  obtain ⟨U, d, hU⟩ := a3 (m * (n * (2 * c)) * 4) (by positivity)
  let Λ : AddSubgroup (RealCoordinatePair (Fin g)) :=
    (standardLattice g).comap (nsmulAddMonoidHom (n * (2 * c)))
  have four : ∀ x : RealCoordinatePair (Fin g), 4 • (4 : ℝ)⁻¹ • x = x := fun x => by
    simpa only [Nat.cast_ofNat] using inv (k := 4) x (by norm_num)
  have l1 : ∀ a ∈ Λ, j ((m * (n * (2 * c)) * 4) • (4 : ℝ)⁻¹ • a) = 0 := fun a ha => by
    rw [mul_smul, four, mul_smul]
    exact hm _ ha
  have routing_lower_bound : ∀ a ∈ Λ, IsActionLift j φ σ a (U a) := fun a ha => (hU a (by
    rw [mul_smul, smul_comm, map_nsmul, mul_smul, hm ((n * (2 * c)) • a) ha, smul_zero])).1
  have routing_index_count_le_two_pow_T : ∀ {k : ℕ} a, k ∣ n * (2 * c) → k • a ∈ standardLattice g → a ∈ Λ := fun a ⟨r, hr⟩ ha => by
    change (n * (2 * c)) • a ∈ standardLattice g
    rw [hr, mul_comm, mul_smul]
    exact nsmul_mem ha r
  have u0 : ∀ i, ((2 * c : ℕ) : ℝ)⁻¹ • (U (standardPairBasis g i) - standardPairBasis g i) ∈ standardLattice g :=
    fun i => by
    have := h.ker.1 (action_lift_sub_mem_kernel
      (routing_lower_bound _ (routing_index_count_le_two_pow_T _ (dvd_mul_left _ _) ((inv _ c1).symm ▸ standard_pair_basis_mem_lattice i)))
      (hS i 1 σ (fun _ _ => rfl) hFixK2 (fun z hz => ((hσ z).trans (congrArg e (hγ z
        (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hz⟩))))).symm) _
        (action_lift_one _)))
    rwa [map_smul, ← smul_sub] at this
  have u1 : ∀ l, ∃ l',
    U (integerToRealPair l) = integerToRealPair l + ((2 * c : ℕ) : ℝ) • integerToRealPair l' := fun l => by
    obtain ⟨l', e⟩ :=
      mem_lattice_iff_int_pair_eq.1 (lattice_le_of_basis_mem (G := (standardLattice g).comap
      (((2 * c : ℕ) : ℝ)⁻¹ • (U - LinearMap.id)).toAddMonoidHom) u0 (mem_lattice_iff_int_pair_eq.2 ⟨l,
        rfl⟩))
    exact ⟨l', by
      rw [e]
      exact eq_add_of_sub_eq' (smul_inv_smul₀ c1 _).symm⟩
  have hMul7 : ∀ a ∈ Λ, ∀ b ∈ Λ,
    σ (expPiI (symplecticPairing3 a b)) = expPiI (symplecticPairing3 (U a) (U b)) := fun a ha b hb => by
    have := (hU _ (l1 a ha)).2.2 _ (l1 b hb)
    simp only [scaledSymplecticForm, LinearMap.mk₂_apply] at this
    simp only [map_smul, symplectic_smul_left, symplectic_smul_right] at this
    convert this using 3 <;> push_cast <;> ring
  have : NeZero c := ⟨c0⟩
  obtain ⟨d', hd⟩ :=
    transformed_theta_proportional (σ := σ) (m := c) h.sg h.sg (hc ▸ ⟨8 * m, by
      ring⟩) h.sg.theta_is_theta_form f1
    h.sg.theta_ne_zero (fun l => by
      rw [← Int.cast_natCast, ← lattice_cast_zsmul, h.sg.theta_lattice_translation,
        Even.neg_one_zpow ⟨8 * m * c * (l.1 ⬝ᵥ l.2), by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul, hc]
        push_cast
        ring⟩, one_smul])
    (fun l => by
      rw [Nat.cast_smul_eq_nsmul, hc, mul_smul]
      exact f2 _ (hm _ (mem_lattice_iff_int_pair_eq.2 ⟨l, rfl⟩))) U Λ (c := d)
    (fun l => (u1 l).elim fun l' e => ⟨(c : ℤ) • l', by
      rw [e, lattice_cast_add, lattice_cast_zsmul, lattice_cast_zsmul, smul_smul]
      push_cast
      rfl⟩)
    (fun l l' e => (u1 l).elim fun l'' e' => ⟨l' + (-2 : ℤ) • l'', by
      rw [lattice_cast_add, lattice_cast_zsmul, smul_add, ← e, e']
      push_cast
      module⟩)
    (fun a ha => by
      have := (hU _ (l1 a ha)).2.1
      rwa [← map_nsmul, four] at this) hMul7
    (fun l => routing_index_count_le_two_pow_T _ (one_dvd _) (by simpa using mem_lattice_iff_int_pair_eq.2 ⟨l, rfl⟩))
    fun b => routing_index_count_le_two_pow_T (k := c) _ ⟨n * 2, by ring⟩ ((smul_torsion_point_is_lattice b).elim fun l e =>
      mem_lattice_iff_int_pair_eq.2 ⟨l, by rw [← e, Nat.cast_smul_eq_nsmul]⟩)
  have routing_cost_le_q_mul_overflow : ∀ a, n • a ∈ standardLattice g → a ∈ Λ := fun a => routing_index_count_le_two_pow_T a (dvd_mul_right _ _)
  refine ⟨U, d', fun l hl => ?_, fun a ha => ⟨(routing_lower_bound a (routing_cost_le_q_mul_overflow a ha)).2, hd a (routing_cost_le_q_mul_overflow a ha),
    fun b hb => hMul7 a (routing_cost_le_q_mul_overflow a ha) b (routing_cost_le_q_mul_overflow b hb)⟩⟩
  obtain ⟨l, rfl⟩ := mem_lattice_iff_int_pair_eq.1 hl
  obtain ⟨l', e⟩ := u1 l
  rw [e, Nat.cast_smul_eq_nsmul]
  exact add_mem hl (nsmul_mem (mem_lattice_iff_int_pair_eq.2 ⟨l', rfl⟩) _)

end ArithBounds.CoordinateBoundParameters.Torsion7
