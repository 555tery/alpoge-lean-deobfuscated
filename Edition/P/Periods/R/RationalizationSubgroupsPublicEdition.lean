/- Reading edition
Public version defining vanishing-shift subgroups for lattice sections over rational and
real points, with stability under negation, scaling, translated products and the Galois
action on rational torsion points.
-/

import P.Periods.G.GaloisRepresentationOnThetaSections
import P.Periods.C.ComplexStableSubspacesAndLatticeProjections

open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix

def vanishingShiftSubgroup {E : Type} [AddCommGroup E] {S : Set (E → ℂ)} (neg : ∀ F ∈ S,
    (fun a => F (-a)) ∈ S) (M : AddSubgroup E) :
    AddSubgroup E where
  carrier := {y | ∀ F ∈ S, ∀ x, (∀ m ∈ M, F (x + m) = 0) → F (x + y) = 0}
  zero_mem' _ _ _ h := h 0 M.zero_mem
  add_mem' {y y'} hy hy' F hF x h := by
    rw [← add_assoc]
    refine hy' F hF _ fun m hm => ?_
    rw [add_right_comm]
    exact hy F hF _ fun m' hm' => (add_assoc x m m').symm ▸ h _ (M.add_mem hm hm')
  neg_mem' {y} hy F hF x h := by
    simpa [add_comm] using hy _ (neg F hF) (-x) fun m hm => by
      simpa [add_comm] using h _ (M.neg_mem hm)

variable {g k q r N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {F F' G : RealCoordinatePair (Fin g) → ℂ}

theorem PeriodicThetaForm.scale_transfer_props (h : PeriodicThetaForm N Ω (r ^ 2) F) (r₀ : r ≠ 0) :
    PeriodicThetaForm (r * N) Ω 1 fun a => F ((r : ℝ)⁻¹ • a) := by
  have r₁ : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  obtain ⟨f, f₁, f₂⟩ := h.hTranslate6
  refine ⟨⟨fun z => f ((r : ℂ)⁻¹ • z), f₁.comp (by fun_prop), fun a => ?_⟩, fun l => funext fun a =>
    ?_⟩
  · simp only [f₂, period_map_smul, Prod.smul_fst, complexify_vector_smul, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    push_cast
    congr 2
    field_simp
  · rw [← congrFun (h.period l) _]
    simp only [twisted_translate, smul_add, symplectic_smul_left, symplectic_smul_right,
      smul_smul, Nat.cast_mul,
      inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 r₀ : (r : ℝ) ≠ 0)]
    push_cast
    congr 2
    field_simp

theorem PeriodicThetaForm.mul_translate (h : IsPeriodMatrix Ω) (hF : PeriodicThetaForm N Ω q F)
    (hG : PeriodicThetaForm N Ω q G) (x : RealCoordinatePair (Fin g)) :
    PeriodicThetaForm N Ω (q + q) fun a => F (x + a) * G (-x + a) := by
  have zero {F} (hF : IsThetaForm Ω q F) : PeriodicThetaForm 0 Ω q F :=
    ⟨hF, fun l => funext fun a => by simp [twisted_translate, symplecticPairing3, expPiI]⟩
  refine ⟨?_, fun l => funext fun a => ?_⟩
  · convert ((zero (hF.hTranslate6.twisted_translate h x)).mul (zero (hG.hTranslate6.twisted_translate h (-x)))).hTranslate6
      using 2 with a
    simp only [Pi.mul_apply, twisted_translate, add_comm a]
    rw [mul_mul_mul_comm, ← exp_pi_i_add, symplectic_neg_left]
    simp [exp_pi_i_zero]
  · rw [← congrFun (hF.period l) _, ← congrFun (hG.period l) _]
    simp only [twisted_translate, add_assoc]
    rw [mul_mul_mul_comm, ← exp_pi_i_add, symplectic_add_right, symplectic_add_right,
      symplectic_skew _ (-x), symplectic_neg_left, symplectic_skew x]
    push_cast
    congr 2
    ring

theorem PeriodicThetaForm.exists_half_translate (h : IsPeriodMatrix Ω) (hN : Even N) (N₀ : N ≠ 0)
    (hF : PeriodicThetaForm N Ω 1 F) (x y : RealCoordinatePair (Fin g)) :
    ∃ u : RealCoordinatePair (Fin g) → ℂ, u y ≠ 0 ∧ PeriodicThetaForm (2 * N) Ω 1 fun a =>
      F (x + (2 : ℝ)⁻¹ • a) * u a := by
  obtain ⟨b, hb⟩ := Function.ne_iff.1 (thetaCoordinates_ne_zero h hN N₀ (-x + (2 : ℝ)⁻¹ • y))
  obtain ⟨c, hc⟩ := Function.ne_iff.1 (thetaCoordinates_ne_zero h hN N₀ ((2 : ℝ)⁻¹ • y))
  refine ⟨fun a => thetaCoordinate2 N Ω (-x + (2 : ℝ)⁻¹ • a) b * thetaCoordinate2 N Ω ((2 : ℝ)⁻¹ • a) c ^ 2,
    mul_ne_zero hb (pow_ne_zero 2 hc), ?_⟩
  simpa [mul_assoc] using PeriodicThetaForm.scale_transfer_props (r := 2)
    ((hF.mul_translate h (periodicThetaForm_thetaCoordinate h hN b) x).mul ((periodicThetaForm_thetaCoordinate h hN c).pow 2))
      two_ne_zero

def rationalToRealLinear : RationalCoordinatePair (Fin g) →ₗ[ℚ] RealCoordinatePair (Fin g) where
  toFun := rationalToRealPair
  map_add' a b := by ext <;> simp [rationalToRealPair]
  map_smul' t a := by ext <;> simp [rationalToRealPair, Rat.smul_def]

theorem exists_rational_linear_map {e : RealCoordinatePair (Fin g) →ₗ[ℝ] RealCoordinatePair (Fin g)} (h : ∀ l,
    isTorsionPair (e (integerToRealPair l))) :
    ∃ p : RationalCoordinatePair (Fin g) →ₗ[ℚ] RationalCoordinatePair (Fin g), ∀ a,
      rationalToRealPair (p a) = e (rationalToRealPair a) := by
  have key (a) : (e.restrictScalars ℚ ∘ₗ rationalToRealLinear) a ∈ LinearMap.range rationalToRealLinear := by
    obtain ⟨m, m₀, hm⟩ := exists_nsmul_mem_lattice a
    obtain ⟨l, hl⟩ := mem_lattice_iff_real_int_pair.1 hm
    obtain ⟨b, hb⟩ := exists_rational_pair_of_torsion (h l)
    rw [← Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 m₀ : (m : ℚ) ≠ 0), ← map_smul,
      Nat.cast_smul_eq_nsmul]
    exact ⟨b, hb.trans (congrArg e hl.symm)⟩
  exact ⟨(LinearEquiv.ofInjective rationalToRealLinear rational_to_real_injective2).symm.toLinearMap ∘ₗ
    LinearMap.codRestrict _ _ key,
    fun a => LinearEquiv.ofInjective_symm_apply (f := rationalToRealLinear) (h := rational_to_real_injective2) _⟩

variable {L : AddSubgroup (RationalCoordinatePair (Fin g))}

theorem IsPeriodicThetaForm.comp_neg2 (h : IsPeriodicThetaForm Ω L q F) : IsPeriodicThetaForm Ω L q fun a => F (-a) := by
  obtain ⟨f, f₁, f₂⟩ := h.1
  refine ⟨⟨fun z => f (-z), f₁.comp differentiable_id.neg, fun a => ?_⟩, fun l hl => funext fun a =>
    ?_⟩
  · simp only [f₂, period_map_neg, Prod.fst_neg, complexify_vector_neg, neg_dotProduct, dotProduct_neg,
      neg_neg]
  · rw [← congrFun (h.2 _ (neg_mem hl)) _,
      show rationalToRealPair (-l) = -rationalToRealPair l from map_neg rationalToRealLinear l]
    simp only [twisted_translate, neg_add, symplectic_neg_left, symplectic_skew _ (-a),
      ← symplectic_skew]

namespace GaloisThetaSystem

variable {Γ : Subgroup (RingAut ℂ)} {X : GaloisThetaSystem g k Γ} {σ : Γ} {a a' : RationalCoordinatePair (Fin g)}

theorem conj_eval_eq_zero_iff (h' : IsPeriodicThetaForm X.Ω X.lattice q F') (c : GaloisCompatible σ.1
    (X.action σ) F F')
    (e : X.action σ a = a') : F' (rationalToRealPair a') = 0 ↔ F (rationalToRealPair a) = 0 := by
  obtain ⟨n, n₀, hn⟩ := c a
  obtain ⟨b, hb⟩ := X.exists_galois_label_image σ n₀ a
  have hl : -b + a' ∈ X.lattice :=
    QuotientAddGroup.eq.1 (by simpa [MapsDivided, e, eq_comm] using MapsDivided.of_dvd3 n₀ (one_dvd n) hb)
  rw [← σ.1.map_eq_zero_iff (x := F _), hn b hb, ← congrFun (h'.2 _ hl) (rationalToRealPair b),
    twisted_translate, mul_eq_zero, or_iff_right (exp_pi_i_ne_zero _),
    ← show rationalToRealPair _ = rationalToRealPair _ + rationalToRealPair _ from map_add rationalToRealLinear _ _,
      add_neg_cancel_left]

variable (X) in
def fixedSubgroup : AddSubgroup (RationalCoordinatePair (Fin g)) where
  carrier := {a | (a : RationalCoordinatePair (Fin g) ⧸ X.lattice) ∈ X.fixedPoints2}
  zero_mem' σ := map_zero (X.action σ)
  add_mem' ha hb σ := (map_add (X.action σ) _ _).trans (congrArg₂ _ (ha σ) (hb σ))
  neg_mem' ha σ := (map_neg (X.action σ) _).trans (congrArg _ (ha σ))

variable (X q) in
def vanishingSubgroup3 : AddSubgroup (RationalCoordinatePair (Fin g)) :=
  vanishingShiftSubgroup (S := (· ∘ rationalToRealPair) '' {F | IsPeriodicThetaForm X.Ω X.lattice q F})
    (fun _ ⟨F, h, e⟩ => ⟨_, h.comp_neg2, funext fun a => e ▸ congrArg F (map_neg rationalToRealLinear a).symm⟩)
      X.fixedSubgroup

variable (X q) in
noncomputable def realVanishingSubgroup : AddSubgroup (RealCoordinatePair (Fin g)) :=
  vanishingShiftSubgroup (S := {F | IsPeriodicThetaForm X.Ω X.lattice q F}) (fun _ h => h.comp_neg2)
    ((X.vanishingSubgroup3 q).map rationalToRealLinear.toAddMonoidHom)

theorem mem_realVanishing_iff : rationalToRealPair a ∈ X.realVanishingSubgroup q ↔ a ∈ X.vanishingSubgroup3 q := by
  refine ⟨?_, fun h F _ x z => z _ ⟨a, h, rfl⟩⟩
  rintro h _ ⟨F, hF, rfl⟩ x z
  refine (congrArg F (map_add rationalToRealLinear x a)).trans (h F hF _ ?_)
  rintro _ ⟨m, hm, rfl⟩
  exact (congrArg F (map_add rationalToRealLinear x m)).symm.trans (hm _ ⟨F, hF, rfl⟩ x z)

theorem action_mem_rationalization (r₀ : r ≠ 0) (hr : Even r) (h : a ∈ X.vanishingSubgroup3 (r ^ 2))
    (e : X.action σ a = a') :
    a' ∈ X.vanishingSubgroup3 (r ^ 2) := by
  obtain ⟨ρ, c, -⟩ := X.exists_galois_rep_on_sections r₀ hr
  rintro _ ⟨F, hF, rfl⟩ x' z
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (X.action σ⁻¹ x')
  have key {b b' : RationalCoordinatePair (Fin g)} (e : X.action σ⁻¹ b' = b) :=
    conj_eval_eq_zero_iff (ρ σ⁻¹ ⟨F, hF⟩).2 (c σ⁻¹ ⟨F, hF⟩)
    (a := x' + b') (a' :=
      x + b) (by rw [QuotientAddGroup.mk_add, map_add, ← hx, e, QuotientAddGroup.mk_add])
  refine (key ?_).1 (h _ ⟨_, (ρ σ⁻¹ ⟨F, hF⟩).2, rfl⟩ x fun m hm => (key (hm _)).2 (z m hm))
  rw [← e]
  change (X.action σ⁻¹ * X.action σ) _ = _
  rw [← map_mul, inv_mul_cancel, map_one, AddMonoid.End.one_apply]

theorem toSection2 (h : IsPeriodicThetaForm X.Ω X.lattice q F) : PeriodicThetaForm k X.Ω q F := ⟨h.1, fun l => by
  obtain ⟨a, ha⟩ := exists_rational_pair_of_torsion (lattice_cast_is_torsion l)
  have e := h.2 _ (X.exponent a (mem_lattice_iff_real_int_pair.2 ⟨l, ha⟩))
  rwa [show rationalToRealPair (k • a) = k • rationalToRealPair a from map_nsmul rationalToRealLinear k a, ha,
    ← Nat.cast_smul_eq_nsmul ℝ] at e⟩

end GaloisThetaSystem

theorem exists_separating_projection_bound (cut : ThetaZeroLocusProjection) : HasComputableSeparationBound := by
  refine ⟨fun t => relationDegree2 t (2 * (t * t)) ^ 2, by unfold relationDegree2; fun_prop,
    fun g k r t Γ X ht r₀ hr h => ?_⟩
  have r₁ : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  have N₀ := mul_ne_zero r₀ X.ne_zero
  let H := (X.realVanishingSubgroup (r ^ 2)).comap (DistribSMul.toAddMonoidHom _ ((r : ℝ)⁻¹ * 2⁻¹))
  have mem (a) : (2 * r : ℝ) • a ∈ H ↔ a ∈ X.realVanishingSubgroup (r ^ 2) := by
    change ((r : ℝ)⁻¹ * 2⁻¹) • (2 * r : ℝ) • a ∈ X.realVanishingSubgroup (r ^ 2) ↔ _
    rw [← _root_.mul_inv_rev, inv_smul_smul₀ (mul_ne_zero two_ne_zero r₁)]
  obtain ⟨e, he, range, index⟩ :=
    cut g (2 * (r * k)) X.Ω H {G | PeriodicThetaForm _ X.Ω 1 G ∧ ∀ x ∈ H, G x = 0} X.isPeriodMatrix
    (even_two_mul _) (mul_ne_zero two_ne_zero N₀) (fun _ => And.left) fun y =>
      ⟨fun hy G hG => hG.2 y hy,
      fun hy F hF x z => by
        obtain ⟨u, u₀, hu⟩ :=
          ((X.toSection2 hF).scale_transfer_props r₀).exists_half_translate X.isPeriodMatrix (hr.mul_right k) N₀ ((r : ℝ) • x) y
        simp only [smul_add, inv_smul_smul₀ r₁, smul_smul (r : ℝ)⁻¹ 2⁻¹] at hu
        exact eq_zero_of_ne_zero_of_mul_right_eq_zero u₀ (hy _ ⟨hu, fun a ha =>
          mul_eq_zero_of_left (ha F hF x z) _⟩)⟩
  obtain ⟨d, hd⟩ := Nat.factorial_dvd_factorial (show relationDegree2 g (2 * (r * k)) ^ 2 ≤
      relationDegree2 t (2 * (t * t)) ^ 2 by
    have : t ≠ 0 := by omega
    unfold relationDegree2
    gcongr <;> first | omega | exact Nat.one_le_iff_ne_zero.2 (by positivity))
  have c₀ := (relationDegree2 t (2 * (t * t)) ^ 2).factorial_ne_zero
  generalize (relationDegree2 t _ ^ 2).factorial = c at hd c₀ ⊢
  have low {a} (ha : a ∈ X.fixedSubgroup) : a ∈ X.vanishingSubgroup3 (r ^ 2) := fun _ _ _ z => z a ha
  have period {a} (ha : a ∈ X.lattice) : a ∈ X.vanishingSubgroup3 (r ^ 2) := low fun σ => by
    rw [(QuotientAddGroup.eq_zero_iff a).2 ha, map_zero]
  replace index {a} (ha : a ∈ X.vanishingSubgroup3 (r ^ 2)) :
    ∃ l, (c : ℝ) • (rationalToRealPair a - e (rationalToRealPair a)) = (k : ℝ) • integerToRealPair l := by
    obtain ⟨l, hl⟩ := index _ ((mem _).2 (X.mem_realVanishing_iff.2 ha))
    refine ⟨(d : ℤ) • l, smul_right_injective _ (mul_ne_zero two_ne_zero r₁) ?_⟩
    rw [← Nat.cast_smul_eq_nsmul ℝ, map_smul] at hl
    simp only [hd, lattice_cast_zsmul, Nat.cast_mul, Nat.cast_ofNat, Int.cast_natCast] at hl ⊢
    linear_combination (norm := module) (d : ℝ) • hl
  obtain ⟨p, hp⟩ := exists_rational_linear_map (e := e) fun l => by
    obtain ⟨a, ha⟩ := exists_rational_pair_of_torsion (lattice_cast_is_torsion l)
    obtain ⟨l', hl'⟩ :=
      index (period (X.exponent a (mem_lattice_iff_real_int_pair.2 ⟨l, ha⟩)))
    rw [show rationalToRealPair (k • a) = k • rationalToRealPair a from map_nsmul rationalToRealLinear k a, ha,
      ← Nat.cast_smul_eq_nsmul ℝ, map_smul, ← smul_sub,
      smul_comm] at hl'
    refine ⟨c, (c : ℤ) • l + (-1 : ℤ) • l', c₀, ?_⟩
    rw [lattice_cast_add, lattice_cast_zsmul, lattice_cast_zsmul,
      ← smul_right_injective _ (Nat.cast_ne_zero.2 X.ne_zero) hl']
    simp [smul_sub]
  replace index {a} (ha : a ∈ X.vanishingSubgroup3 (r ^ 2)) : c • a - p (c • a) ∈ X.lattice := by
    obtain ⟨l, hl⟩ := index ha
    obtain ⟨b, hb⟩ := exists_rational_pair_of_torsion (lattice_cast_is_torsion l)
    convert X.exponent b (mem_lattice_iff_real_int_pair.2 ⟨l, hb⟩) using 1
    refine rational_to_real_injective2 ?_
    rw [← hp, ← hb, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul] at hl
    rw [map_nsmul, ← smul_sub]
    exact (map_nsmul rationalToRealLinear c _).trans (((congrArg _ (map_sub rationalToRealLinear _ _)).trans hl).trans
      (map_nsmul rationalToRealLinear k b).symm)
  replace range (a) : p a ∈ X.vanishingSubgroup3 (r ^ 2) := by
    rw [← X.mem_realVanishing_iff, ← mem, hp, ← map_smul]
    exact range _
  have sym_withTensor_eq_ratSymp (a b : RationalCoordinatePair (Fin g)) :
    symplecticPairing3 (rationalToRealPair a) (rationalToRealPair b) = rationalSymplecticPairing a b := by
      simp [symplecticPairing3, rationalSymplecticPairing, rationalToRealPair, dotProduct]
  refine ⟨p, ⟨he.linear.imp fun A hA a => by
    rw [hp, hA], fun a b => ?_, fun a => rational_to_real_injective2 ?_, ?_, fun l hl => ?_,
    fun σ a => ?_⟩, fun y hy => ?_⟩
  · exact Rat.cast_injective (α := ℝ) (by rw [← sym_withTensor_eq_ratSymp, ← sym_withTensor_eq_ratSymp, hp, hp, he.adjoint])
  · rw [hp, hp, he.idempotent]
  · rintro rfl
    refine h fun F hF z => eq_zero_of_vanishing_rational X.isPeriodMatrix hF.1 fun a => ?_
    simpa using range a _ ⟨F, hF, rfl⟩ 0 fun m hm => by simpa using z m hm
  · simpa only [sub_sub_cancel, map_nsmul] using sub_mem (nsmul_mem hl c) (index (period hl))
  · obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective (X.action σ (p ((c : ℚ)⁻¹ • a)))
    refine ⟨c • b,
      .trans ?_ (QuotientAddGroup.eq_iff_sub_mem.2
      (index (X.action_mem_rationalization r₀ hr (range _) hb.symm)))⟩
    rw [QuotientAddGroup.mk_nsmul, hb, ← map_nsmul, ← QuotientAddGroup.mk_nsmul, ← map_nsmul,
      ← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 c₀)]
  · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact ⟨c • a, QuotientAddGroup.eq_iff_sub_mem.2 (index (low hy))⟩

end Reduction24
