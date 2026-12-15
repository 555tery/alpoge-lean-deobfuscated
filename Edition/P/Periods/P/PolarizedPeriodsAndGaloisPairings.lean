/- Reading edition
Constructs cyclotomic characters and period representations, then uses torsion pairing
transport and matrix congruences to establish polarized Galois compatibility.
-/

import P.Periods.S.SymplecticPeriodNormalForm
import P.Periods.P.PolarizationActionsAndCongruenceRigidity
import P.Periods.T.ThetaHeightAndNormalizedExponential

section

open ArithBounds.AbelianVariety2 ArithBounds.IsArithmeticSubgroup
namespace Reduction24

open Matrix Module

theorem exists_cyclotomicCharacter (K : AlgebraicIntermediateField2) :
    ∃ χ : absoluteFixingGroup2 K →* ProfiniteIntegers2, IsCyclotomicCharacter χ := by
  have c (N : ℕ+) := HasEnoughRootsOfUnity.natCard_rootsOfUnity AlgebraicClosureRat N
  refine ⟨MonoidHom.pi fun N => (Units.coeHom _).comp ((modularCyclotomicCharacter AlgebraicClosureRat (c N)).comp
    (absoluteFixingGroup2 K).subtype),
    fun s N ζ h => ?_⟩
  exact modularCyclotomicCharacter.spec AlgebraicClosureRat (c N) s.1 (rootsOfUnity.mkOfPowEq ζ h).2

theorem exists_torsion_galois_representation {κ G Γ : Type} [Fintype κ] [DecidableEq κ] [AddCommGroup G] [Monoid Γ]
    [DistribMulAction Γ G]
    {π : (κ → ℚ) →+ G} (ker : ∀ q, π q = 0 ↔ ∃ m : κ → ℤ, q = fun i => (m i : ℚ))
    (hSurj28 : ∀ (N : ℕ+) P, (N : ℕ) • P = 0 → P ∈ π.range) : ∃ ρ : Γ →* Matrix κ κ ProfiniteIntegers2,
      ∀ (s : Γ) (N : ℕ+) (m m' : κ → ℤ), s • π (fun i => m i / N) = π (fun i => m' i / N) ↔
        (ρ s).map (· N) *ᵥ (fun i => (m i : ZMod N)) = fun i => (m' i : ZMod N) := by
  have z (N : ℕ+) : ((N : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 N.ne_zero
  let ν (N : ℕ+) : (κ → ℤ) →+ G :=
    π.comp (.mk' (fun m i => m i / N) fun a b => by ext; simp [add_div])
  have eq (N : ℕ+) (m m') : ν N m = ν N m' ↔ (fun i => (m i : ZMod N)) = fun i =>
    (m' i : ZMod N) := by
    rw [← sub_eq_zero, ← map_sub, eq_comm (b := fun i => (m' i : ZMod N))]
    simp only [funext_iff, ZMod.intCast_eq_intCast_iff_dvd_sub]
    refine (ker _).trans (.trans (exists_congr fun k => funext_iff.trans (forall_congr' fun i =>
      (div_eq_iff (z N)).trans ?_)) Classical.skolem.symm)
    rw [mul_comm]
    norm_cast
  choose c hc using fun (s : Γ) (N : ℕ+) (j : κ) => show ∃ m, s • ν N (Pi.single j 1) = ν N m by
    have t : (N : ℕ) • s • ν N (Pi.single j 1) = 0 := by
      rw [smul_comm, ← map_nsmul, (eq N _ 0).2 (by ext; simp), map_zero, smul_zero]
    obtain ⟨q, e⟩ := hSurj28 N _ t
    obtain ⟨m, k⟩ := (ker _).1 ((π.map_nsmul _ _).trans (e ▸ t))
    exact ⟨m, e.symm.trans (congrArg π (funext fun i => (eq_div_iff (z N)).2 (by
      simpa [mul_comm] using congrFun k i)))⟩
  let r (s : Γ) : Matrix κ κ ProfiniteIntegers2 := of fun i j N => c s N j i
  have spec (s : Γ) (N : ℕ+) (m m' : κ → ℤ) : s • ν N m = ν N m' ↔
      (r s).map (· N) *ᵥ (fun i => (m i : ZMod N)) = fun i => (m' i : ZMod N) := by
    have : s • ν N m = ν N (∑ j, m j • c s N j) := by
      conv_lhs => rw [pi_eq_sum_univ' m]
      simp only [map_sum, map_zsmul, Finset.smul_sum, smul_comm s, hc]
    rw [this, eq]
    exact iff_of_eq (congrArg (· = _) (funext fun i => by simp [r, mulVec, dotProduct, mul_comm]))
  have lift (N : ℕ+) (v : κ → ZMod N) : ∃ m : κ → ℤ, v = fun i => (m i : ZMod N) :=
    ⟨fun i => (v i).cast, by simp⟩
  have ext {a b : Matrix κ κ ProfiniteIntegers2} (h : ∀ (N : ℕ+) (m : κ → ℤ), a.map (· N) *ᵥ (fun i =>
    (m i : ZMod N)) =
      b.map (· N) *ᵥ fun i => (m i : ZMod N)) : a = b := Matrix.ext fun i j => funext fun N =>
    congrFun₂ (ext_iff_mulVec.2 fun v => (lift N v).elim fun m e => e ▸ h N m) i j
  refine ⟨⟨⟨r, ext fun N m => ?_⟩, fun s t => ext fun N m => ?_⟩, spec⟩
  · rw [(spec 1 N m m).1 (one_smul _ _), Matrix.map_one _ rfl rfl, one_mulVec]
  · obtain ⟨a, ha⟩ := lift N ((r t).map (· N) *ᵥ fun i => (m i : ZMod N))
    obtain ⟨b, hb⟩ := lift N ((r s).map (· N) *ᵥ fun i => (a i : ZMod N))
    rw [show (r s * r t).map (· N) = _ from Matrix.map_mul (f := Pi.evalRingHom _ N),
      ← mulVec_mulVec]
    exact ((spec _ N m b).1 (by rw [mul_smul, (spec t N m a).2 ha, (spec s N a b).2 hb])).trans
      (hb.symm.trans (congrArg _ ha.symm))

theorem exists_period_presentation {g : ℕ} (Λ : AddSubgroup (Fin g → ℂ)) [DiscreteTopology Λ]
    (h : Submodule.span ℝ (Λ : Set (Fin g → ℂ)) = ⊤) :
      ∃ (P : Matrix (Fin g) (symplecticIndex g) ℂ) (j : _), IsComplexStructure P j ∧
      ∀ z, z ∈ Λ ↔ ∃ m : symplecticIndex g → ℤ, z = P *ᵥ fun i => (m i : ℂ) := by
  have : DiscreteTopology Λ.toIntSubmodule := ‹_›
  have : IsZLattice ℝ Λ.toIntSubmodule := ⟨h⟩
  let b₀ := (finBasisOfFinrankEq ℤ Λ.toIntSubmodule (n := g + g) (by
    simp [ZLattice.rank ℝ, finrank_pi_fintype, mul_two])).reindex finSumFinEquiv.symm
  let b := b₀.ofZLatticeBasis ℝ
  have v (x : symplecticIndex g → ℝ) : ((of fun k i => b i k) *ᵥ fun i => (x i : ℂ)) = b.equivFun.symm x := by
    ext k
    simp [mulVec, dotProduct, mul_comm]
  refine ⟨of fun k i => b i k, of fun i k => b.repr (Complex.I • b k) i, ⟨Matrix.ext fun k i =>
    congrFun
    ((v _).trans (b.equivFun.symm_apply_apply _)) k, funext v ▸ b.equivFun.symm.bijective⟩, fun z =>
      ?_⟩
  refine .trans (b := z ∈ Submodule.span ℤ (Set.range b)) (by rw [Basis.ofZLatticeBasis_span]; rfl)
    ((Submodule.mem_span_range_iff_exists_fun ℤ).trans (exists_congr fun m =>
      eq_comm.trans (iff_of_eq
      (congrArg _ (funext fun k => ?_)))))
  simp [mulVec, dotProduct, mul_comm]

theorem exists_period_data_and_finite_fixers : HasGaloisTorsionLaws := fun K _ => by
  refine ⟨exists_cyclotomicCharacter K, fun A e => ⟨?_, fun g F N => ?_⟩⟩
  · obtain ⟨U, t, u, x⟩ := exists_uniformization A (e.comp (algebraMap K AlgebraicClosureRat))
    obtain ⟨d, s⟩ := uniformization_kernel_is_lattice K (Abelian2.toVariety4 A) U t _ u ⟨x.1, x.2, x.3, x.4⟩
    obtain ⟨P, j, p, k⟩ := @exists_period_presentation _ u.ker d s
    have inj : Function.Injective (Points4.mapPoints A (i := algebraMap K AlgebraicClosureRat) e rfl) :=
      map_points_injective_of_fields (Abelian2.toVariety4 A) e rfl
    let w : (symplecticIndex (dimension6 A) → ℚ) →+ _ :=
      u.comp (P.mulVecLin.toAddMonoidHom.comp ((Rat.castHom ℂ).toAddMonoidHom.compLeft _))
    have ker (q) : w q = 0 ↔ ∃ m : _ → ℤ, q = fun i => (m i : ℚ) :=
      (k _).trans (exists_congr fun m =>
      ⟨fun o => funext fun i => by
        exact_mod_cast congrFun (p.2.1 (a₁ := fun i => q i) (a₂ := fun i => m i) o) i, fun o => by
          subst o
          exact congrArg _ (funext fun i => by simp)⟩)
    choose τ hτ using fun q => show ∃ R : GeometricPoints2 A, Points4.mapPoints A e rfl R = w q by
      refine complex_torsion_lifts_to_geometric (A := Abelian2.toVariety4 A)
        (algebraically_closed_torsion_of_geom geometric_division_and_torsion) rfl
        (Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) =>
          (q i).den_nz) ((w.map_nsmul _ _).symm.trans
          ((ker _).2 ⟨fun i => (∏ l ∈ Finset.univ.erase i, (q l).den : ℕ) * (q i).num,
            funext fun i => ?_⟩))
      rw [Pi.smul_apply, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), nsmul_eq_mul,
        Nat.cast_mul, mul_assoc,
        Rat.den_mul_eq_num, Int.cast_mul, Int.cast_natCast]
    let π : (symplecticIndex (dimension6 A) → ℚ) →+ GeometricPoints2 A :=
      .mk' τ fun a b => inj (by simp only [map_add, hτ])
    obtain ⟨ρ, hρ⟩ := exists_torsion_galois_representation (Γ := absoluteFixingGroup2 K) (π := π) (fun q => by
      rw [← ker, ← hτ, map_eq_zero_iff _ inj]
      rfl) fun N R o => by
        obtain ⟨z, hz⟩ := x.surj (Points4.mapPoints A e rfl R)
        obtain ⟨m, q⟩ :=
          (k ((N : ℕ) • z)).1 (by
            rw [AddMonoidHom.mem_ker, map_nsmul, hz, ← map_nsmul, o, map_zero])
        refine ⟨fun i => m i / N,
          inj ((hτ _).trans (.trans (congrArg u (nsmul_right_injective N.ne_zero ?_)) hz))⟩
        beta_reduce
        rw [q, ← map_nsmul]
        exact congrArg _ (funext fun i => by simp [mul_div_cancel₀])
    exact ⟨⟨U, t, u, P, j, π, ρ, rfl, x, p, k, hτ, hρ⟩⟩
  · have inj : Function.Injective (Points4.mapPoints A (i := algebraMap K AlgebraicClosureRat) e rfl) :=
      map_points_injective_of_fields (Abelian2.toVariety4 A) e rfl
    refine (exists_finite_fixer_of_finite_set
      (finite_geometric_torsion2 geometric_division_and_torsion
      (Abelian2.toVariety4 A) N.ne_zero)).imp fun Z h s f =>
      ext_iff_mulVec.2 fun v => ?_
    have := (F.hGaloisAction s N (fun i => (v i).cast) _).1
      (h s f _ (show (N : ℕ) • F.torsion _ = 0 from inj (by
      rw [map_zero, ← F.torsion.map_nsmul, F.map_torsion, F.kernel]
      exact ⟨fun i => (v i).cast, congrArg _ (funext fun i => by
        simp [mul_div_cancel₀, -ZMod.intCast_cast])⟩)))
    simpa using this

end Reduction24

end

section

open ArithBounds.AbelianVariety2 ArithBounds.ThetaUniformization ArithBounds.Embedding6 ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix

open scoped ComplexOrder

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {K : AlgebraicIntermediateField} {e : RationalAlgebraicClosure →+* ℂ}

private theorem exists_hermitian_form_of_normalForm {A : Type} [AddCommGroup A] {j : RealCoordinatePair (Fin g) →+ A}
    {σ : RingAut ℂ}
    {φ : pointwiseFixingSubgroup (e '' K) →* Module.End ℤ A} (h : Torsion7.ThetaAction Ω j φ)
      (hσ : ∀ z ∈ K, σ (e z) = e z) :
    ∃ (H : Matrix (Fin g) (Fin g) ℂ) (B : LinearMap.BilinForm ℝ (RealCoordinatePair (Fin g))),
      H.PosSemidef ∧
      (∀ a b, B a b = (hermitianPairing H (periodMap Ω a) (periodMap Ω b)).im) ∧
        Torsion7.IsIntegralOnKernel j B ∧ Torsion7.RespectsTorsionPairing j φ B σ := by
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
    ((φ ⟨σ, Torsion7.mem_fixing_group_of_fixes_image hσ⟩).toAddMonoidHom.comp
      (j.comp (AddMonoidHom.snd _ _))).eqLocus
      (j.comp (P.symm.toLinearEquiv.toLinearMap.toAddMonoidHom.comp (AddMonoidHom.fst _ _)))
  have combinedGeneratorSystem {z a} :
    (z, a) ∈ G ↔ φ ⟨σ, Torsion7.mem_fixing_group_of_fixes_image hσ⟩ (j a) = j (P.symm z) := Iff.rfl
  have cg : Torsion7.ThetaCorrespondence Ω σ Λ j.ker G := ⟨h.sg, lt, h.ker,
    fun z => (Torsion7.exists_action_lift_and_preimage h hσ (P.symm z)).2.imp fun _ k => k.2,
    fun a => (Torsion7.exists_action_lift_and_preimage h hσ a).1.elim fun a' k => ⟨P a', combinedGeneratorSystem.2 (by
      rw [P.symm_apply_apply, k.2])⟩,
    fun z => by
      rw [combinedGeneratorSystem, map_zero, map_zero]
      exact ⟨fun k => ⟨_, k.symm, P.apply_symm_apply z⟩, by
        rintro ⟨l, hl, rfl⟩
        exact (hl.symm.trans (congrArg j (P.symm_apply_apply l).symm))⟩,
    fun a => by rw [combinedGeneratorSystem, map_zero, map_zero,
      map_eq_zero_iff _ (Torsion7.action_injective2 _)]; rfl,
    fun x => (h.hTranslate6 ⟨σ, Torsion7.mem_fixing_group_of_fixes_image hσ⟩ x).imp fun q k =>
      k.mono fun z k => ⟨k.1, fun a c =>
      k.2 a _ c (hP ▸ P.apply_symm_apply z)⟩⟩
  obtain ⟨H, ϑ, atomEval, -, hSecondProduct, hDeltaLe4⟩ := cg.exists_theta_function_and_linear_lifts
  let A : LinearMap.BilinForm ℝ (RealCoordinatePair (Fin g)) :=
    LinearMap.mk₂ ℝ (fun a b => (hermitianPairing H (P a) (P b)).im)
    (fun _ _ _ => by simp [hermitianPairing, mulVec_add]) (fun _ _ _ => by
      simp [hermitianPairing, mulVec_smul])
    (fun _ _ _ => by simp [hermitianPairing]) fun _ _ _ => by simp [hermitianPairing]
  have t0 : ϑ ≠ 0 := fun z => by
    obtain ⟨c, hc⟩ := hSecondProduct 0 0 G.zero_mem
    exact (theta_four_addition_law h.sg).ne 0 (funext fun b => by
      simpa [z] using congrFun hc b)
  have int : Torsion7.IsIntegralOnKernel j A :=
    fun a ha b hb => (IsThetaFunction.posSemidef_integral_and_invariant atomEval lt t0).2.1 _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  refine ⟨H, A, (IsThetaFunction.posSemidef_integral_and_invariant atomEval lt t0).1, fun a b => hP ▸ rfl, int,
    Torsion7.respects_pairing_of_linear_lifts hσ int fun n n0 => ?_⟩
  obtain ⟨U, d, hU⟩ := hDeltaLe4 n n0
  have p (x) : P ((P.symm.toLinearEquiv.toLinearMap ∘ₗ U) x) = U x := P.apply_symm_apply _
  exact ⟨P.symm.toLinearEquiv.toLinearMap ∘ₗ U, fun a ha =>
    ⟨⟨Torsion7.mem_fixing_group_of_fixes_image hσ, (hU a ha).1⟩, fun b hb =>
    ((hU a ha).2.2 b hb).trans (by rw [← p a, ← p b]; rfl)⟩⟩

def TransformsWeilPairing {A : AbelianVariety4 K} (j : RealCoordinatePair (Fin g) →+ Abelian2.ComplexPoints2 A e)
    (γ : absoluteFixingGroup K) (σ : RingAut ℂ)
    (B : RealCoordinatePair (Fin g) → RealCoordinatePair (Fin g) → ℝ) : Prop :=
  ∀ (n : ℕ) (P Q : AlgebraicPoints2 A) a b a' b', n ≠ 0 → n • P = 0 → n • Q = 0 →
    Points2.mapPoints A e rfl P = j a →
    Points2.mapPoints A e rfl Q = j b → Points2.mapPoints A e rfl (γ • P) = j a' →
      Points2.mapPoints A e rfl (γ • Q) = j b' →
      σ (expPiI (16 * symplecticPairing3 a b) ^ (2 * n)) = expPiI (B a' b') ^ (2 * n)

open CategoryTheory in
theorem exists_complex_lift_pairing [NumberField K] {A : AbelianVariety4 K}
    {j : RealCoordinatePair (Fin g) →+ Abelian2.ComplexPoints2 A e} (t : Abelian2.IsPeriodUniformization A Ω j)
    (γ : absoluteFixingGroup K) :
    ∃ σ : RingAut ℂ, (∀ z, σ (e z) = e (γ.1 z)) ∧
      (∃ (H : Matrix (Fin g) (Fin g) ℂ) (B : LinearMap.BilinForm ℝ (RealCoordinatePair (Fin g))),
        H.PosSemidef ∧
        (∀ a b, B a b = (hermitianPairing H (periodMap Ω a) (periodMap Ω b)).im) ∧
          Torsion7.IsIntegralOnKernel j B ∧ TransformsWeilPairing j γ σ fun a b => B a b) ∧
      ((∀ P : AlgebraicPoints2 A, 8 • P = 0 → γ • P = P) → σ Complex.I = Complex.I →
        TransformsWeilPairing j γ σ fun a b => 16 * symplecticPairing3 a b) := by
  obtain ⟨k₁, m, m0, k₂⟩ := t.ker
  let io := Points2.mapPoints A (i := algebraMap K RationalAlgebraicClosure) e rfl
  have inj : Function.Injective io := map_points_injective_of_fields A e rfl
  have alg {n : ℕ} (z : n ≠ 0) {y : Abelian2.ComplexPoints2 A e} (q : n • y = 0) : ∃ P, io P = y :=
    complex_torsion_lifts_to_geometric
      (algebraically_closed_torsion_of_geom geometric_division_and_torsion) rfl z q
  have fx (σ : pointwiseFixingSubgroup (e '' K)) : ∀ z ∈ K, σ.1 (e z) = e z := fun z k => σ.2 _ ⟨z, k, rfl⟩
  let φ : pointwiseFixingSubgroup (e '' K) →* Module.End ℤ (Abelian2.ComplexPoints2 A e) :=
    { toFun σ := (Abelian2.complexPointAutAction A (fx σ)).toIntLinearMap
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
  have ga : Torsion7.ThetaAction Ω j φ := ⟨t.sg, ⟨k₁, m, m0, k₂⟩,
    fun σ a => t.surjective _, fun n y z q => by
      obtain ⟨P, rfl⟩ := alg z q
      obtain ⟨S, hS⟩ := exists_finite_fixer_of_point P
      refine ⟨S, fun σ k => ?_⟩
      obtain ⟨ν, hν⟩ := exists_fixing_group_elem_of_complex_aut e (fx σ)
      rw [exists_gl_conj_of_reindex σ ν hν, hS ν fun z w => e.injective ((hν z).symm.trans (k z w))],
    fun σ => t.local_theta_compatibility (fx σ)⟩
  obtain ⟨σ, hσ⟩ := exists_complex_aut_extending_field_aut e γ.1
  have hSigmaFix : ∀ z ∈ K, σ (e z) = e z := fun z hz => by rw [hσ, γ.2 z hz]
  have key {B} (h : Torsion7.RespectsTorsionPairing j φ B σ) : TransformsWeilPairing j γ σ fun a b => B a b :=
    fun n P Q a b a' b' n0 hP hQ ha hb ha' hb' => h n a b a' b' n0
      (by rw [map_nsmul, ← ha, ← map_nsmul, hP, map_zero]) (by
        rw [map_nsmul, ← hb, ← map_nsmul, hQ, map_zero])
      ⟨Torsion7.mem_fixing_group_of_fixes_image hSigmaFix, by
        rw [← ha, ← ha']; exact exists_gl_conj_of_reindex _ γ hσ P⟩ ⟨Torsion7.mem_fixing_group_of_fixes_image hSigmaFix, by
          rw [← hb, ← hb']; exact exists_gl_conj_of_reindex _ γ hσ Q⟩
  obtain ⟨H, B, h₁, h₂, h₃, h₄⟩ := exists_hermitian_form_of_normalForm ga hSigmaFix
  refine ⟨σ, hσ, ⟨H, B, h₁, h₂, h₃, key h₄⟩, fun f i =>
    key (Abelian2.pairing_control_of_fix_eight_torsion ga ⟨σ,
      Torsion7.mem_fixing_group_of_fixes_image hSigmaFix⟩ (fun a ha => ?_) i)⟩
  rw [map_nsmul] at ha
  obtain ⟨P, hP⟩ := alg (by decide) ha
  rw [← hP, exists_gl_conj_of_reindex _ γ hσ, f P (inj (by rw [map_nsmul, hP, ha, map_zero]))]

end Reduction24

end

section

open ArithBounds.AbelianVariety2 ArithBounds.IsArithmeticSubgroup ArithBounds.ThetaUniformization ArithBounds.Embedding6 ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix
open scoped ComplexOrder

variable {K : AlgebraicIntermediateField} {A : AbelianVariety5 K} {e : RationalAlgebraicClosure →+* ℂ} {g : ℕ}
    {F : AnalyticUniformization2 A e g} {χ : absoluteFixingGroup2 K →* ProfiniteIntegers2}
  {s : absoluteFixingGroup2 K} {σ : RingAut ℂ} {E D : Matrix (symplecticIndex g) (symplecticIndex g) ℤ}

private theorem IsCyclotomicCharacter.apply_root_of_unity_eq_pow_character (h : IsCyclotomicCharacter χ) (hσ : ∀ z, σ (e z) = e (s.1 z)) (N : ℕ+)
    {w : ℂ}
    (hw : w ^ (N : ℕ) = 1) : σ w = w ^ (χ s N).val := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot RationalAlgebraicClosure N
  obtain ⟨i, -, rfl⟩ := (hζ.map_of_injective e.injective).eq_pow_of_pow_eq_one hw
  rw [map_pow, hσ, h s N ζ hζ.pow_eq_one, map_pow, pow_right_comm]

theorem pairing_conj_of_cyclotomic (h : IsCyclotomicCharacter χ) (hσ : ∀ z,
    σ (e z) = e (s.1 z)) {j : RealCoordinatePair (Fin g) →+ Abelian2.ComplexPoints2 (Abelian2.toVariety4 A) e}
    {T : (symplecticIndex g → ℝ) →ₗ[ℝ] RealCoordinatePair (Fin g)} (hj : ∀ x, j (T x) = F.exp (F.period *ᵥ fun i =>
      (x i : ℂ)))
    (hE : ∀ x y, symplecticPairing3 (T x) (T y) = x ⬝ᵥ E.map (↑) *ᵥ y) {B} (hD : ∀ x y,
      B (T x) (T y) = x ⬝ᵥ D.map (↑) *ᵥ y)
    (pair : TransformsWeilPairing (A := Abelian2.toVariety4 A) j ⟨s.1, s.2⟩ σ B) (N : ℕ+) :
      ∃ R : Matrix (symplecticIndex g) (symplecticIndex g) ℤ,
      R.map (↑) = (F.law s).map (· (16 * N)) ∧ R.map (↑) = (F.law s).map (· N) ∧
        ∀ i k, (16 * N : ℤ) ∣ (Rᵀ * D * R) i k - 16 * ((χ s N).val * E i k) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ+, n = 16 * N := ⟨_, rfl⟩
  have cast : (n : ℕ) = 16 * N := by rw [hn]; rfl
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 N.ne_zero
  obtain ⟨R, hR⟩ : ∃ R : Matrix (symplecticIndex g) (symplecticIndex g) ℤ, R.map (↑) = (F.law s).map (· n) :=
    ⟨of fun i k => (F.law s i k n).val, by ext; simp⟩
  have col (M : ℕ+) :
    R.map (↑) = (F.law s).map (· M) ↔ ∀ k, s • F.torsion (fun i => (1 : Matrix _ _ ℤ) i k / M) =
      F.torsion fun i => R i k / M := by
    simp only [F.hGaloisAction, ← ext_iff, funext_iff]
    exact forall_comm.trans (forall₂_congr fun k i => by
      simp [mulVec, dotProduct, one_apply, eq_comm])
  have law := (col n).1 hR
  have pt (m : symplecticIndex g → ℤ) :
    Points2.mapPoints (Abelian2.toVariety4 A) e rfl (F.torsion fun i => m i / n) =
      j (T ((n : ℝ)⁻¹ • fun i => (m i : ℝ))) :=
    (F.map_torsion _).trans ((hj _).trans (congrArg (fun v =>
      F.exp (F.period *ᵥ v)) (funext fun i => by
      simp [div_eq_inv_mul]))).symm
  have kill (m : symplecticIndex g → ℤ) : (n : ℕ) • F.torsion (fun i => m i / n) = 0 :=
    map_points_injective_of_fields (Abelian2.toVariety4 A) e rfl
      (((congrArg _ (map_nsmul F.torsion _ _).symm).trans
      ((F.map_torsion _).trans ((F.kernel _).2 ⟨m, congrArg _ (funext fun i => by
        simp [mul_div_cancel₀])⟩))).trans (map_zero _).symm)
  refine ⟨R, hn ▸ hR, (col N).2 fun k => ?_, fun i k => ?_⟩
  · have up (m : symplecticIndex g → ℤ) : (fun i => (m i / N : ℚ)) = 16 • fun i => (m i / n : ℚ) :=
      funext fun i => by
      simp only [cast, Pi.smul_apply, nsmul_eq_mul]
      push_cast
      field_simp
    rw [up fun i => R i k, up fun i => (1 : Matrix _ _ ℤ) i k, map_nsmul, map_nsmul, smul_comm, law]
  have root := Complex.isPrimitiveRoot_exp n n.ne_zero
  have value (c z : ℤ) : expPiI (c * ((n : ℝ)⁻¹ * ((n : ℝ)⁻¹ * z) : ℝ)) ^ (2 * n : ℕ) =
      (Complex.exp (2 * Real.pi * Complex.I / n) ^ c) ^ z := by
    rw [expPiI, ← Complex.exp_nat_mul, ← Complex.exp_int_mul, ← Complex.exp_int_mul, cast]
    congr 1
    push_cast
    field_simp
  have := pair n _ _ _ _ _ _ n.ne_zero (kill _) (kill _) (pt _) (pt _) ((congrArg _ (law i)).trans
    (pt _))
    ((congrArg _ (law k)).trans (pt _))
  have entry (X Y : Matrix (symplecticIndex g) (symplecticIndex g) ℤ) :
    (fun a => (X a i : ℝ)) ⬝ᵥ Y.map (↑) *ᵥ (fun a => (X a k : ℝ)) =
      (Xᵀ * Y * X) i k := by
    rw [Matrix.mul_assoc]
    simp only [mul_apply, dotProduct, mulVec, map_apply, transpose_apply, Int.cast_sum,
      Int.cast_mul]
  simp only [hE, hD, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, entry,
    transpose_one, Matrix.one_mul,
    Matrix.mul_one] at this
  replace this :=
    ((congrArg σ (value 16 _)).symm.trans this).trans ((congrArg (expPiI · ^ _) (by simp)).trans
    (value 1 ((Rᵀ * D * R) i k)))
  generalize Complex.exp _ = ζ at root this
  rw [map_zpow₀, h.apply_root_of_unity_eq_pow_character hσ N (by rw [← root.pow_eq_one, cast, pow_mul]; rfl), ← zpow_natCast,
    ← _root_.zpow_mul,
    ← _root_.zpow_mul, zpow_one] at this
  have := (root.zpow_eq_one_iff_dvd _).1 ((zpow_sub₀ (root.ne_zero n.ne_zero) _ _).trans
    ((div_eq_one_iff_eq (zpow_ne_zero _ (root.ne_zero n.ne_zero))).2 this.symm))
  rwa [cast] at this

theorem law_of_integral_congruence (h : ∀ N : ℕ+, ∃ R : Matrix (symplecticIndex g) (symplecticIndex g) ℤ,
    R.map (↑) = (F.law s).map (· N) ∧ ∀ i k, (16 * N : ℤ) ∣ (Rᵀ * (16 • D) * R) i k - 16 *
      ((χ s N).val * E i k)) :
    ScalesPolarization (F.law s) (χ s) E D := by
  ext i k N
  obtain ⟨R, hR, h⟩ := h N
  have := h i k
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, nsmul_eq_mul, Nat.cast_ofNat, ← mul_sub,
    mul_dvd_mul_iff_left (by norm_num), ← ZMod.intCast_eq_intCast_iff_dvd_sub] at this
  replace hR (a b) : F.law s a b N = R a b := (congrFun₂ hR a b).symm
  simpa [mul_apply, hR] using this.symm

theorem polarized_period_galois_compat : PolarizationsGaloisInvariant := fun K _ A e g F χ hχ E k hE => by
  obtain ⟨Ω, N, C, hOmegaPos, hN, hP, hC⟩ := exists_normalized_period_matrix2 F.riemann_form hE.alternating hE.positive
  have det := hE.positive.det_pos.ne'
  have cast (X : Matrix (symplecticIndex g) (symplecticIndex g) ℤ) (R : Type) [CommRing R] :
    (X.map ((↑) : ℤ → R)).det = X.det :=
    ((Int.castRingHom R).map_det X).symm
  rw [det_mul, cast, mul_ne_zero_iff, Int.cast_ne_zero] at det
  have jacDet : C.det ≠ 0 := fun z => det.2 (by rw [← hC, det_mul, z, mul_zero])
  obtain ⟨P, hper⟩ := hOmegaPos.exists_period_map_equiv
  let T : (symplecticIndex g → ℝ) →ₗ[ℝ] RealCoordinatePair (Fin g) :=
    (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).toLinearMap ∘ₗ (C.map (↑)).mulVecLin
  have hT (x) : N *ᵥ periodMap Ω (T x) = F.period *ᵥ fun i => (x i : ℂ) := by
    rw [← hP, ← mulVec_mulVec, ← mulVec_mulVec, fromCols_mulVec, one_mulVec, periodMap]
    congr 3 <;> exact funext fun i => by simp [T, complexifyVector, mulVec, dotProduct]
  have hM4 (m : symplecticIndex g → ℤ) :
    T (fun i => m i) = integerToRealPair ((C *ᵥ m) ∘ Sum.inl, (C *ᵥ m) ∘ Sum.inr) := by
    ext <;> simp [T, integerToRealPair, mulVec, dotProduct]
  have inj : Function.Injective N.mulVec :=
    mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det N).2 hN.isUnit)
  let j : RealCoordinatePair (Fin g) →+ Abelian2.ComplexPoints2 (Abelian2.toVariety4 A) e :=
    (F.exp.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = F.exp (N *ᵥ periodMap Ω a) := by rw [← hper]; rfl
  have hjT (x) : j (T x) = F.exp (F.period *ᵥ fun i => (x i : ℂ)) := by rw [hj, hT]
  have zero (m : symplecticIndex g → ℤ) : j (T fun i => m i) = 0 := (hjT _).trans ((F.kernel _).2 ⟨m, by simp⟩)
  have t : Abelian2.IsPeriodUniformization (Abelian2.toVariety4 A) Ω j := ⟨F.dim_eq, hOmegaPos, ⟨fun a z => by
      obtain ⟨m, hm⟩ := (F.kernel _).1 ((hj a).symm.trans z)
      exact mem_lattice_iff_eq_int_pair.2 ⟨_, (P.injective (by
        rw [hper]; exact inj (by rw [hT, hm]; simp))).trans (hM4 m)⟩,
    C.det.natAbs, Int.natAbs_ne_zero.2 jacDet, fun l hl => by
      obtain ⟨l, rfl⟩ := mem_lattice_iff_eq_int_pair.1 hl
      have := zero (C.adjugate *ᵥ Sum.elim l.1 l.2)
      rw [hM4, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec,
        show integerToRealPair _ = C.det • integerToRealPair l by
        ext <;> simp [integerToRealPair], map_zsmul] at this
      rwa [map_nsmul, natAbs_nsmul_eq_zero]⟩, _, F.parameter, F.exp, N,
    ⟨F.exponential.1, F.exponential.2, F.exponential.3, F.exponential.4⟩, hN, hj⟩
  have hsym (x y) : symplecticPairing3 (T x) (T y) = x ⬝ᵥ E.map (↑) *ᵥ y := by
    have : E.map ((↑) : ℤ → ℝ) = (C.map (↑))ᵀ * -J (Fin g) ℝ * C.map (↑) := by
      rw [← hC, ← map_J _ (Int.castRingHom ℝ)]
      ext
      simp only [mul_apply, map_apply, transpose_apply, Matrix.neg_apply, Int.cast_sum,
        Int.cast_mul, Int.cast_neg,
        eq_intCast]
    rw [this, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, neg_mulVec, J,
      fromBlocks_mulVec]
    simp [T, symplecticPairing3, dotProduct, neg_mulVec, sub_eq_add_neg, add_comm]
  have scale (X : Matrix (symplecticIndex g) (symplecticIndex g) ℤ) : (16 • X).map ((↑) : ℤ → ℝ) = (16 : ℝ) • X.map (↑) :=
    ext fun a b => Int.cast_mul 16 (X a b)
  refine ⟨fun s => ?_, fun s h₁ h₂ => ?_⟩
  · obtain ⟨σ, hσ, ⟨H, B, hNormZero, hB, int, pair⟩, -⟩ := exists_complex_lift_pairing t ⟨s.1, s.2⟩
    choose D hD using fun a b => int _ (zero (Pi.single a 1)) _ (zero (Pi.single b 1))
    replace hD (x y) : B (T x) (T y) = x ⬝ᵥ (of D).map (↑) *ᵥ y := by
      rw [← toBilin'_apply', show (of D).map _ = LinearMap.BilinForm.toMatrix' (B.comp T T) from ?_,
        toBilin'_toMatrix']
      · rfl
      ext a b
      have u (a : symplecticIndex g) : (fun i => ((Pi.single a 1 : _ → ℤ) i : ℝ)) = Pi.single a 1 :=
        funext fun i => by simp [Pi.single_apply]
      simp [← hD, u]
    have lift := pairing_conj_of_cyclotomic hχ hσ hjT hsym hD pair
    obtain ⟨E', hEPrime⟩ : ∃ E', of D = 16 • E' := by
      obtain ⟨R, hR, -, h⟩ := lift 1
      have unit : IsUnit (R.map ((↑) : ℤ → ZMod 16)) :=
        (show _ = _ from hR) ▸ ((Group.isUnit s).map F.law).map
          (Pi.evalRingHom _ (16 * 1)).mapMatrix
      have : (R.map (↑))ᵀ * (of D).map ((↑) : ℤ → ZMod 16) * R.map (↑) = 0 := by
        ext a b
        simpa [mul_apply] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 16).2
          ((dvd_sub_left (dvd_mul_right _ _)).1 (h a b))
      rw [unit.mul_left_eq_zero, ((isUnit_transpose _).2 unit).mul_right_eq_zero] at this
      choose E' hEPrime using fun a b => (ZMod.intCast_zmod_eq_zero_iff_dvd _ 16).1 (congrFun₂ this a b)
      exact ⟨of E', ext fun a b => (hEPrime a b).trans (nsmul_eq_mul _ _).symm⟩
    rw [hEPrime] at lift hD
    have conj := law_of_integral_congruence (s := s) fun N => (lift N).imp fun _ h => h.2
    replace hD (x y) :
      16 * (x ⬝ᵥ E'.map (↑) *ᵥ y) = (hermitianPairing H (periodMap Ω (T x))
      (periodMap Ω (T y))).im := by
      rw [← hB, hD, scale, smul_mulVec,
        dotProduct_smul, smul_eq_mul]
    have re (x y) :
      16 * (x ⬝ᵥ (F.complexᵀ * E'.map (↑)) *ᵥ y) = (hermitianPairing H (periodMap Ω (T x))
      (periodMap Ω (T y))).re := by
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, hD,
        show periodMap Ω (T (F.complex *ᵥ x)) =
        Complex.I • periodMap Ω (T x) from inj (by
          rw [mulVec_smul, hT, hT, ← smul_mulVec, ← F.riemann_form.1, ← mulVec_mulVec]
          exact congrArg _ (funext fun i => by simp [mulVec, dotProduct]))]
      simp [hermitianPairing, mulVec_smul]
    have single (X : Matrix (symplecticIndex g) (symplecticIndex g) ℝ) (a b) :
      X a b = Pi.single a 1 ⬝ᵥ X *ᵥ Pi.single b 1 := by simp
    refine ⟨E', ext fun a b => Int.cast_injective (α := ℝ) (mul_left_cancel₀ (by
      norm_num : (16 : ℝ) ≠ 0) ?_),
      (PosSemidef.of_dotProduct_mulVec_nonneg (ext fun a b => mul_left_cancel₀ (by
        norm_num : (16 : ℝ) ≠ 0) ?_)
        fun x => nonneg_of_mul_nonneg_right
          ((Complex.nonneg_iff.1 (hNormZero.dotProduct_mulVec_nonneg _)).1.trans_eq
          (re x x).symm) (by norm_num)).posDef_iff_det_ne_zero.2 ?_, conj⟩
    · have := (congrArg (16 * ·) (single (E'.map (↑)) b a)).trans (hD _ _)
      rw [pairing_swap_eq_conj hNormZero.1, Complex.conj_im, ← hD, ← single] at this
      simpa using this
    · rw [conjTranspose_apply, star_trivial, single (_ * _) a b, single (_ * _) b a, re, re,
        pairing_swap_eq_conj hNormZero.1, Complex.conj_re]
    rw [det_mul, cast]
    refine mul_ne_zero det.1 (Int.cast_ne_zero.2 fun z => det.2 (zero_dvd_iff.1 (ProfiniteIntegers2.int_dvd_of_coe_dvd ?_)))
    have := congrArg Matrix.det conj
    rw [det_mul, det_mul, det_smul, cast, cast, z, Int.cast_zero, mul_zero, zero_mul, eq_comm,
      (((Group.isUnit s).map χ).pow _).mul_right_eq_zero] at this
    simp [this]
  obtain ⟨σ, hσ, -, pair⟩ := exists_complex_lift_pairing t ⟨s.1, s.2⟩
  refine law_of_integral_congruence fun N => (pairing_conj_of_cyclotomic hχ hσ hjT hsym (fun x y => ?_)
    (pair (fun Q hQ => ?_) ?_) N).imp fun _ h => h.2
  · rw [hsym, scale, smul_mulVec, dotProduct_smul,
      smul_eq_mul]
  · obtain ⟨z, hz⟩ := F.exponential.surj (Points2.mapPoints (Abelian2.toVariety4 A) e rfl Q)
    obtain ⟨m, hm⟩ := (F.kernel (16 • z)).1 ((map_nsmul _ _ _).trans ((congrArg _ hz).trans
      (((map_nsmul (Points2.mapPoints (Abelian2.toVariety4 A) e rfl) 16 Q).symm.trans (by
        rw [show 16 = 2 * 8 from rfl, mul_smul, hQ, smul_zero, map_zero]
        rfl)))))
    obtain rfl : F.torsion (fun i => m i / (16 : ℕ+)) = Q :=
      map_points_injective_of_fields (Abelian2.toVariety4 A) e rfl
      ((F.map_torsion _).trans ((congrArg _ (nsmul_right_injective (show 16 ≠ 0 by norm_num) (by
        beta_reduce
        rw [hm, ← mulVec_smul]
        exact congrArg _ (funext fun i => by simp [mul_div_cancel₀])))).trans hz))
    exact (F.hGaloisAction s 16 m m).2 (by rw [h₁, one_mulVec])
  · rw [hχ.apply_root_of_unity_eq_pow_character (s := s) hσ 16 (by
      rw [show ((16 : ℕ+) : ℕ) = 4 * 4 from rfl, pow_mul, Complex.I_pow_four, one_pow]), h₂]
    exact pow_one _

end Reduction24

end
