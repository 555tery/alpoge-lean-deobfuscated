/- Reading edition
Derives bounded generation from scaled duality and constructs a computably bounded
factorial multiple of an element satisfying e² = ce as a left multiple of an adjoint sum.
-/

import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Data.Int.Star
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.SimpleRing.Principal
import P.ExplicitBounds.C.ComputabilityRulesAndIntegerEnumeration
import P.Periods.E.ExplicitArithmeticAndThetaBoundFunctions
import P.AdditionalResults.E.EquivariantLatticesAndIntegralCoordinates

section

namespace ExplicitArithmeticBounds

open RealInnerProductSpace Module Matrix

theorem le_of_sq_le_mul {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b * a) : a ≤ b := by
  by_contra! c
  nlinarith

namespace AdjointEmbedding

variable {R V : Type} [Ring R] [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F : AdjointEmbedding R V}
    {t : ℕ}

variable (F) in
def GeneratedByShort (t : ℕ) : Prop :=
  ∀ a, ∃ n : ℕ, n ≠ 0 ∧ n • a ∈ AddSubgroup.closure {b | ‖F.embed b‖ ≤ t}

theorem isSeparated2 : IsSeparated3 F.embed := fun a ha => by
  obtain ⟨z, hz⟩ := F.integral a a
  have h0 : 0 < ‖F.embed a‖ := norm_pos_iff.2 ((map_ne_zero_iff _ F.injective).2 ha)
  rw [real_inner_self_eq_norm_sq] at hz
  have h1 : 0 < z := Int.cast_pos.1 (hz ▸ pow_pos h0 2)
  rw [← one_le_sq_iff₀ h0.le, hz]
  exact_mod_cast h1

theorem GeneratedByShort.mem_of_short_mem (h : F.GeneratedByShort t) (f : R →+ V) {W : Submodule ℝ V} (hf : ∀ b, ‖F.embed b‖ ≤ t →
    f b ∈ W) (a : R) :
    f a ∈ W := by
  obtain ⟨n, n₀, hn⟩ := h a
  have e : f (n • a) ∈ W := (AddSubgroup.closure_le (W.toAddSubgroup.comap f)).2 hf hn
  rwa [map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, W.smul_mem_iff (Nat.cast_ne_zero.2 n₀)] at e

variable [FiniteDimensional ℝ V]

theorem GeneratedByShort.exists_inner_eq_smul_functional2 (h : F.GeneratedByShort t) (ht : finrank ℝ V ≤ t) (φ : R →+ ℤ) :
    ∃ χ, ∀ a, ⟪F.embed a, F.embed χ⟫ = factorialPowerFactorial t * φ a := by
  classical
  obtain ⟨κ, b, -, hs, hi⟩ :=
    exists_linearIndependent' ℝ fun b : {b // ‖F.embed b‖ ≤ t} => F.embed b
  have := hi.finite
  have := Fintype.ofFinite κ
  have basis : ShortSpanningFamily F.embed (fun k => (b k).1) t :=
    ⟨hi, h.mem_of_short_mem _ fun c hc => hs.ge (Submodule.subset_span ⟨⟨c, hc⟩, rfl⟩), fun k => (b k).2⟩
  obtain ⟨c, hc, -⟩ := basis.exists_factorial_coordinates isSeparated2 le_rfl
  choose g hg using F.integral
  obtain ⟨G, hG⟩ := exists_mul_eq_factorial_smul_one (G := of fun i j => g (b i) (b j)) (X := t * t)
    (fun e => det_gram_ne_zero_iff_linearIndependent.2 hi <| by
      rw [← Int.cast_eq_zero (α := ℝ), Int.cast_det] at e
      exact (congrArg det (Matrix.ext fun i j => hg _ _)).trans e)
    (fun i j => by
      rw [← Int.cast_le (R := ℝ), Int.cast_abs, of_apply, ← hg]
      push_cast
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (b i).2 (b j).2
        (norm_nonneg _) t.cast_nonneg))
    (hi.fintype_card_le_finrank.trans ht)
  refine ⟨∑ j, ((fun i => φ (b i)) ᵥ* G) j • (b j).1, fun a => ?_⟩
  generalize hχ : F.embed (∑ j, ((fun i => φ (b i)) ᵥ* G) j • (b j).1) = χ
  have on : ∀ m, ⟪F.embed (b m), χ⟫ = factorialPowerFactorial t * φ (b m) := fun m => by
    have e := congrFun (vecMul_vecMul (fun i => φ (b i)) G (of fun i j => g (b i) (b j))) m
    rw [hG, vecMul_smul, vecMul_one, Pi.smul_apply, nsmul_eq_mul] at e
    rw [← Int.cast_natCast (factorialPowerFactorial t), ← Int.cast_mul, factorialPowerFactorial, ← e, ← hχ,
      real_inner_comm, map_sum,
      sum_inner, vecMul, dotProduct, Int.cast_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left, hg, Int.cast_mul, of_apply]
  generalize (2 * Fintype.card κ * t + 1) ^ Fintype.card κ = n at hc
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 n.factorial_ne_zero) ?_
  rw [← real_inner_smul_left, Nat.cast_smul_eq_nsmul, ← map_nsmul, mul_left_comm,
    ← Int.cast_natCast n.factorial,
    ← Int.cast_mul, ← nsmul_eq_mul n.factorial, ← map_nsmul, hc, map_sum, map_sum, sum_inner,
      Int.cast_sum,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [map_zsmul, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left, on, smul_eq_mul,
      Int.cast_mul,
      mul_left_comm]

theorem GeneratedByShort.exists_bounded_coordinates2 (h : F.GeneratedByShort t) (ht : finrank ℝ V ≤ t) (M : Submodule R R) :
    ∃ (r n : ℕ) (x : Fin r → M) (c : M →+ Fin r → ℤ), r ≤ t ∧ n ≠ 0 ∧ Function.Injective c ∧
      (∀ k, c (x k) = Pi.single k (n : ℤ)) ∧
        ∀ (a : R) k l, |(c (a • x k) l : ℝ)| ≤ approximationBound t * (t + 2) ^ t * ‖F.embed a‖ := by
  obtain ⟨ι, r, x, hr, hA, hι, basis⟩ :=
    exists_equivariant_short_basis (A := fun (a : R) (m : M) => a • m) (B := F.action)
    (fun a => ⟨_, F.action_adjoint a⟩) ht
    (fun W hW a v hWitness => h.mem_of_short_mem ((LinearMap.applyₗ v).toAddMonoidHom.comp F.action) (fun b hb => hW b
      (fun u => (F.norm_action_le2 b u).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))) v hWitness) a)
    (ι := F.embed.comp M.subtype.toAddMonoidHom) (fun a m => F.embed_mul a m)
    fun m hm => isSeparated2 _ (mt Submodule.coe_eq_zero.1 hm)
  obtain ⟨c, c1, c2, finiteness_branch_of_auxiliary_results⟩ := basis.exists_factorial_coordinates hι (K := shortBasisBound t) <| by
    rw [Fintype.card_fin, shortBasisBound]
    gcongr
    omega
  refine ⟨r, _, x, c, hr, Nat.factorial_ne_zero _, (injective_iff_map_eq_zero c).2 fun m hm => ?_,
    c2, fun a k l => ?_⟩
  · by_contra m₀
    have e := congrArg ι (c1 m)
    simp only [hm, Pi.zero_apply, zero_smul, Finset.sum_const_zero, map_zero, map_nsmul] at e
    rw [← Nat.cast_smul_eq_nsmul ℝ,
      smul_eq_zero_iff_right (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))] at e
    have := hι m m₀
    rw [e, norm_zero] at this
    linarith
  · refine (finiteness_branch_of_auxiliary_results _ l).trans ?_
    rw [hA, mul_assoc (approximationBound t : ℝ), mul_comm _ ‖F.embed a‖]
    refine mul_le_mul_of_nonneg_left ((F.norm_action_le2 _ _).trans ?_) (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast basis.short k) (norm_nonneg _)

theorem GeneratedByShort.exists_adjoint_sum_of_idempotent (h : F.GeneratedByShort t) (ht : finrank ℝ V ≤ t) {e : R} (he : e * e = e) :
    ∃ (r : ℕ) (x : Fin r → R) (w : R), (∀ k, x k * e = x k) ∧
      w * ∑ k, F.adjoint (x k) * x k = (finalCoordinateBound t).factorial • e := by
  let M : Submodule R R := LinearMap.eqLocus (LinearMap.toSpanSingleton R R e) LinearMap.id
  let u : M := ⟨e, he⟩
  have hu : ∀ m : M, (m : R) • u = m := fun m => Subtype.ext m.2
  obtain ⟨r, n, x, c, hr, n₀, hc, c1, c2⟩ := h.exists_bounded_coordinates2 ht M
  choose χ hχ using fun l => h.exists_inner_eq_smul_functional2 ht
    (((Pi.evalAddMonoidHom _ l).comp c).comp (LinearMap.toSpanSingleton R M u).toAddMonoidHom)
  replace hχ : ∀ l (m : M), ⟪F.embed m, F.embed (χ l)⟫ = factorialPowerFactorial t * c m l := fun l m =>
    (hχ l m).trans (congrArg (fun y => (factorialPowerFactorial t : ℝ) * c y l) (hu m))
  set s : M := ∑ k, F.adjoint (x k) • x k with hs
  have expand : ∀ a : R, a • s = ∑ k, (a * F.adjoint (x k)) • x k := fun a => by
    simp only [hs, Finset.smul_sum, mul_smul]
  have linear : ∀ z : Fin r → ℤ, c ((∑ l, z l • χ l) • s) = z ᵥ* of fun l => c (χ l • s) :=
    fun z => by
    simp only [Finset.sum_smul, smul_assoc, map_sum, map_zsmul, vecMul_eq_sum]
    rfl
  have short : ∀ l k, ‖F.embed (χ l * F.adjoint (x k))‖ ≤ factorialPowerFactorial t * (approximationBound t *
    (t + 2) ^ t) :=
    fun l k => by
      refine le_of_sq_le_mul (by positivity) ?_
      rw [← real_inner_self_eq_norm_sq, ← F.innerEmbedMul, mul_assoc (factorialPowerFactorial t : ℝ)]
      exact (hχ l (_ • x k)).trans_le (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (c2 _ k l))
        (Nat.cast_nonneg _))
  obtain ⟨G, hG⟩ := exists_mul_eq_factorial_smul_one (G := of fun l => c (χ l • s))
    (X := approximationBound t * (t * (factorialPowerFactorial t * (approximationBound t * (t + 2) ^ t) *
      (t + 2) ^ t))) (t := t)
    (fun e => by
      obtain ⟨z, z₀, hz⟩ := exists_vecMul_eq_zero_iff.2 e
      have pair : ∀ m : M, ⟪F.embed m,
        F.embed (∑ l, z l • χ l)⟫ = factorialPowerFactorial t * (z ⬝ᵥ c m : ℤ) := fun m => by
        rw [map_sum, inner_sum, dotProduct, Int.cast_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by
          rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right, hχ, Int.cast_mul,
            mul_left_comm]
      have p := pair ((∑ l, z l • χ l) • s)
      rw [linear, hz, dotProduct_zero, Int.cast_zero, mul_zero, expand, Submodule.coe_sum, map_sum,
        sum_inner] at p
      simp only [Submodule.coe_smul, smul_eq_mul, F.innerEmbedMul (_ * _)] at p
      refine z₀ (funext fun k => ?_)
      have q := pair (x k)
      rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => real_inner_self_nonneg] at p
      rw [← one_mul (x k : R), F.innerEmbedMul, inner_self_eq_zero.1 (p k (Finset.mem_univ k)),
        inner_zero_right, c1,
        dotProduct_single] at q
      simpa [factorialPowerFactorial, Nat.factorial_ne_zero, n₀] using q)
    (fun l k => by
      rw [← Int.cast_le (R := ℝ), of_apply, expand, map_sum, Finset.sum_apply]
      push_cast
      refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun i _ =>
        (c2 _ i k).trans (mul_le_mul_of_nonneg_left (short l i) (by positivity)))).trans ?_
      rw [Finset.card_fin, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hr) (by positivity)).trans_eq ?_
      ring)
    ((Fintype.card_fin r).trans_le hr)
  refine ⟨r, fun k => x k, ∑ l, (c u ᵥ* G) l • χ l, fun k => (x k).2, ?_⟩
  have key : (∑ l, (c u ᵥ* G) l • χ l) • s = (finalCoordinateBound t).factorial • u := hc <| by
    rw [linear, vecMul_vecMul, hG, vecMul_smul, vecMul_one, map_nsmul, finalCoordinateBound]
  simpa only [hs, Submodule.coe_smul, Submodule.coe_sum, smul_eq_mul, AddSubmonoidClass.coe_nsmul]
    using congrArg Subtype.val key

end AdjointEmbedding

end ExplicitArithmeticBounds

end

namespace ExplicitArithmeticBounds

open RealInnerProductSpace Module

variable {M V : Type} [AddCommGroup M] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {t d : ℕ}

private theorem exists_rescaled_short_new_vector {ι : M →+ V} (hι : IsSeparated3 ι) {r ρ : ℕ} {x : Fin r → M}
    (hx : ∀ k, ‖ι (x k)‖ ≤ ρ) {W : Submodule ℝ V} (hW : W = Submodule.span ℝ (Set.range fun k =>
      ι (x k)))
    (out : ∃ m, ι m ∉ W) : ∃ (ι' : M →+ V) (y : M), (∀ m, ‖ι' m‖ ≤ ‖ι m‖) ∧ IsSeparated3 ι' ∧
      (∀ k, ι' (x k) = ι (x k)) ∧ ι' y ∉ W ∧ ‖ι' y‖ ≤ r * ρ + 2 := by
  classical
  have ex : ∃ n : ℕ, ∃ y, ι y ∉ W ∧ ‖scaleOrthComplement2 W ((1 / 2) ^ n) (ι y)‖ ≤ r * ρ + 2 := by
    obtain ⟨y, hy, hn⟩ := exists_outside_projection_le hx hW out
    have h0 : 0 < ‖ι y - W.starProjection (ι y)‖ + 1 := by positivity
    obtain ⟨n, h⟩ := exists_pow_lt_of_lt_one (inv_pos.2 h0) (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨n, y, hy, (norm_add_le _ _).trans (add_le_add hn ?_)⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [← one_div, lt_div_iff₀ h0] at h
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n]
  obtain ⟨y, hy, hn⟩ := Nat.find_spec ex
  refine ⟨AddMonoidHom.mk' (fun m => scaleOrthComplement2 W ((1 / 2) ^ Nat.find ex) (ι m)) fun a b => by
    rw [map_add, contract_toward_add],
    y, fun m => ?_, fun m hm => ?_, fun k => contract_toward_eq_of_mem _ (hW ▸ Submodule.subset_span ⟨k, rfl⟩),
    fun h => hy (mem_of_contract_toward_mem (by positivity) h), hn⟩
  · refine le_of_sq_le_sq ?_ (norm_nonneg _)
    have h := norm_contract_toward_sq W 1 (ι m)
    rw [contract_toward_one, one_pow, one_mul] at h
    rw [AddMonoidHom.mk'_apply, norm_contract_toward_sq, h]
    exact add_le_add_right (mul_le_of_le_one_left (sq_nonneg _)
      (pow_le_one₀ (by positivity) (pow_le_one₀ (by positivity) (by norm_num)))) _
  · rw [AddMonoidHom.mk'_apply]
    by_cases hmMem5 : ι m ∈ W
    · rw [contract_toward_eq_of_mem _ hmMem5]; exact hι m hm
    rcases hk : Nat.find ex with _ | k
    · rw [pow_zero, contract_toward_one]; exact hι m hm
    · have h2 : r * ρ + 2 < ‖scaleOrthComplement2 W ((1 / 2) ^ k) (ι m)‖ :=
        lt_of_not_ge fun h => Nat.find_min ex (m := k) (by omega) ⟨m, hmMem5, h⟩
      have h3 := norm_contract_le_twice_half W ((1 / 2) ^ k) (ι m)
      have h4 : (0 : ℝ) ≤ r * ρ := by positivity
      rw [pow_succ]
      linarith

theorem exists_rescaled_short_basis (ht : finrank ℝ V ≤ t) {ι : M →+ V} (hι : IsSeparated3 ι) :
    ∃ (ι' : M →+ V) (r : ℕ) (x : Fin r → M), r ≤ t ∧ (∀ m, ‖ι' m‖ ≤ ‖ι m‖) ∧ IsSeparated3 ι' ∧
      ShortSpanningFamily ι' x ((t + 2) ^ t) := by
  by_contra H
  have key : ∀ r ≤ t + 1, ∃ (ι' : M →+ V) (x : Fin r → M), (∀ m, ‖ι' m‖ ≤ ‖ι m‖) ∧ IsSeparated3 ι' ∧
      (LinearIndependent ℝ fun k => ι' (x k)) ∧ ∀ k, ‖ι' (x k)‖ ≤ ((t + 2) ^ r : ℕ) := by
    intro r
    induction r with
    | zero =>
      exact fun _ => ⟨ι, Fin.elim0, fun _ => le_rfl, hι, linearIndependent_empty_type, fun k =>
        k.elim0⟩
    | succ r ih =>
      intro hr
      obtain ⟨ι', x, h1, h2, h3, h4⟩ := ih (by omega)
      obtain ⟨j, y, hjProp, hyProp, hFamProp, hExtProp, hAux⟩ := exists_rescaled_short_new_vector h2 h4 rfl (by
        by_contra! h
        exact H ⟨ι', r, x, by omega, h1, h2, h3, h, fun k => (h4 k).trans
          (Nat.cast_le.2 (Nat.pow_le_pow_right (by omega) (by omega)))⟩)
      have e : (fun k => j ((Fin.cons y x : Fin (r + 1) → M) k)) = Fin.cons (j y) fun k =>
        ι' (x k) :=
        funext (Fin.cases rfl hFamProp)
      refine ⟨j, Fin.cons y x, fun m => (hjProp m).trans (h1 m), hyProp,
        e ▸ linearIndependent_finCons.2 ⟨h3, hExtProp⟩,
        Fin.cases (hAux.trans ?_) fun k => ?_⟩
      · have := Nat.one_le_pow r (t + 2) (by omega)
        have := Nat.mul_le_mul_right ((t + 2) ^ r) (show r ≤ t by omega)
        exact_mod_cast (by rw [pow_succ']; linarith : r * (t + 2) ^ r + 2 ≤ (t + 2) ^ (r + 1))
      · rw [Fin.cons_succ, hFamProp]
        exact (h4 k).trans (Nat.cast_le.2 (Nat.pow_le_pow_right (by omega) (by omega)))
  obtain ⟨ι', x, -, -, h, -⟩ := key (t + 1) le_rfl
  have := h.fintype_card_le_finrank
  rw [Fintype.card_fin] at this
  omega

open Matrix in
theorem exists_nsmul_mem_short_span_of_dual (ht : finrank ℝ V ≤ t) {ι : M →+ V} (hι : IsSeparated3 ι) (d₀ : d ≠ 0)
    (dual : ∀ φ : M →+ ℤ, ∃ χ, ∀ m, ⟪ι m, ι χ⟫ = d * φ m) (m : M) :
    ∃ n : ℕ, n ≠ 0 ∧ n • m ∈ AddSubgroup.closure {b | ‖ι b‖ ≤ (d * approximationBound t : ℕ)} := by
  obtain ⟨j, r, x, hr, le, hj, basis⟩ := exists_rescaled_short_basis ht hι
  obtain ⟨c, c1, c2, finiteness_branch_of_auxiliary_results⟩ := basis.exists_factorial_coordinates hj (K := shortBasisBound t) <| by
    rw [Fintype.card_fin, shortBasisBound]
    gcongr
    omega
  have inj : Function.Injective c :=
    (injective_iff_map_eq_zero c).2 fun m hm => by_contra fun m₀ => by
    have e := congrArg j (c1 m)
    simp only [hm, Pi.zero_apply, zero_smul, Finset.sum_const_zero, map_zero, map_nsmul] at e
    rw [← Nat.cast_smul_eq_nsmul ℝ,
      smul_eq_zero_iff_right (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))] at e
    exact (hj m m₀).not_gt (by simp [e])
  choose χ hχ using fun l => dual ((Pi.evalAddMonoidHom _ l).comp c)
  replace hχ : ∀ l m, ⟪ι m, ι (χ l)⟫ = d * c m l := hχ
  have linear : ∀ z : Fin r → ℤ, c (∑ l, z l • χ l) = z ᵥ* of fun l => c (χ l) := fun z => by
    simp only [map_sum, map_zsmul, vecMul_eq_sum]
    rfl
  have det : (of fun l => c (χ l)).det ≠ 0 := fun e => by
    obtain ⟨z, z₀, hz⟩ := exists_vecMul_eq_zero_iff.2 e
    refine z₀ (funext fun k => ?_)
    have q : ⟪ι (x k), ι (∑ l, z l • χ l)⟫ = d * (z ⬝ᵥ c (x k) : ℤ) := by
      rw [map_sum, inner_sum, dotProduct, Int.cast_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by
        rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right, hχ, Int.cast_mul,
          mul_left_comm]
    rw [(map_eq_zero_iff c inj).1 ((linear z).trans hz), map_zero, inner_zero_right, c2,
      dotProduct_single] at q
    simpa [d₀, Nat.factorial_ne_zero] using q
  obtain ⟨G, hG⟩ := exists_mul_eq_factorial_smul_one det (X := ∑ p : Fin r × Fin r, (c (χ p.1) p.2).natAbs)
    (fun i k => by
      rw [Int.abs_eq_natAbs, Nat.cast_le]
      exact Finset.single_le_sum (f := fun p : Fin r × Fin r => (c (χ p.1) p.2).natAbs) (fun _ _ =>
        Nat.zero_le _)
        (Finset.mem_univ (i, k))) le_rfl
  have key := linear (c m ᵥ* G)
  rw [vecMul_vecMul, hG, vecMul_smul, vecMul_one, ← map_nsmul] at key
  refine ⟨_, Nat.factorial_ne_zero _, inj key ▸ sum_mem fun l _ =>
    zsmul_mem (AddSubgroup.subset_closure ?_) _⟩
  refine le_of_sq_le_mul (Nat.cast_nonneg _) ?_
  rw [← real_inner_self_eq_norm_sq, hχ, Nat.cast_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((finiteness_branch_of_auxiliary_results _ l).trans
    (mul_le_mul_of_nonneg_left (le _) (Nat.cast_nonneg _)))) (Nat.cast_nonneg _)

end ExplicitArithmeticBounds

namespace ExplicitArithmeticBounds

open RealInnerProductSpace Module Matrix

variable {R V : Type} [Ring R] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
  {F : AdjointEmbedding R V} {t c : ℕ}

theorem computable_coordinate_bound : Computable approximationBound := by
  unfold approximationBound shortBasisBound
  fun_prop

theorem computable_scaled_idempotent_bound : Computable combinedBoundWithExtraFactor := by
  have h := computable_coordinate_bound
  unfold combinedBoundWithExtraFactor factorialPowerFactorial
  fun_prop

theorem AdjointEmbedding.GeneratedByShort.exists_adjoint_sum_of_scaled_idem (h : F.GeneratedByShort t) (ht : finrank ℝ V ≤ t)
    (c₀ : c ≠ 0) (hc : c ≤ t)
    {e : R} (he : e * e = c • e) : ∃ (r : ℕ) (x : Fin r → R) (w : R), (∀ k, x k * e = c • x k) ∧
      w * ∑ k, F.adjoint (x k) * x k = (combinedBoundWithExtraFactor t).factorial • e := by
  let M : Submodule R R := LinearMap.eqLocus (LinearMap.toSpanSingleton R R e) (c • LinearMap.id)
  let u : M := ⟨e, he⟩
  have hu : ∀ m : M, (m : R) • u = c • m := fun m => Subtype.ext m.2
  obtain ⟨r, n, x, y, hr, n₀, hy, hyCond, y2⟩ := h.exists_bounded_coordinates2 ht M
  choose χ hχ using fun l => h.exists_inner_eq_smul_functional2 ht
    (((Pi.evalAddMonoidHom _ l).comp y).comp (LinearMap.toSpanSingleton R M u).toAddMonoidHom)
  replace hχ : ∀ l (m : M), ⟪F.embed m, F.embed (χ l)⟫ = factorialPowerFactorial t * c * y m l := fun l m =>
    (hχ l m).trans ((congrArg (fun z => (factorialPowerFactorial t : ℝ) * y z l) (hu m)).trans (by
      simp [mul_assoc]))
  set s : M := ∑ k, F.adjoint (x k) • x k with hs
  have expand : ∀ a : R, a • s = ∑ k, (a * F.adjoint (x k)) • x k := fun a => by
    simp only [hs, Finset.smul_sum, mul_smul]
  have linear : ∀ z : Fin r → ℤ, y ((∑ l, z l • χ l) • s) = z ᵥ* of fun l => y (χ l • s) :=
    fun z => by
    simp only [Finset.sum_smul, smul_assoc, map_sum, map_zsmul, vecMul_eq_sum]
    rfl
  have short : ∀ l k, ‖F.embed (χ l * F.adjoint (x k))‖ ≤ factorialPowerFactorial t * t * (approximationBound t *
    (t + 2) ^ t) :=
    fun l k => by
      refine le_of_sq_le_mul (by positivity) ?_
      rw [← real_inner_self_eq_norm_sq, ← F.innerEmbedMul, mul_assoc (factorialPowerFactorial t * t : ℝ)]
      exact (hχ l (_ • x k)).trans_le ((mul_le_mul_of_nonneg_left ((le_abs_self _).trans (y2 _ k l))
        (by positivity)).trans (by gcongr))
  obtain ⟨G, hG⟩ := exists_mul_eq_factorial_smul_one (G := of fun l => y (χ l • s))
    (X := approximationBound t * (t * (factorialPowerFactorial t * t * (approximationBound t * (t + 2) ^ t) *
      (t + 2) ^ t))) (t := t)
    (fun e => by
      obtain ⟨z, z₀, hz⟩ := exists_vecMul_eq_zero_iff.2 e
      have pair : ∀ m : M, ⟪F.embed m, F.embed (∑ l, z l • χ l)⟫ = factorialPowerFactorial t * c *
        (z ⬝ᵥ y m : ℤ) := fun m => by
        rw [map_sum, inner_sum, dotProduct, Int.cast_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by
          rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right, hχ, Int.cast_mul,
            mul_left_comm]
      have p := pair ((∑ l, z l • χ l) • s)
      rw [linear, hz, dotProduct_zero, Int.cast_zero, mul_zero, expand, Submodule.coe_sum, map_sum,
        sum_inner] at p
      simp only [Submodule.coe_smul, smul_eq_mul, F.innerEmbedMul (_ * _)] at p
      refine z₀ (funext fun k => ?_)
      have q := pair (x k)
      rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => real_inner_self_nonneg] at p
      rw [← one_mul (x k : R), F.innerEmbedMul, inner_self_eq_zero.1 (p k (Finset.mem_univ k)),
        inner_zero_right, hyCond,
        dotProduct_single] at q
      simpa [factorialPowerFactorial, Nat.factorial_ne_zero, n₀, c₀] using q)
    (fun l k => by
      rw [← Int.cast_le (R := ℝ), of_apply, expand, map_sum, Finset.sum_apply]
      push_cast
      refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun i _ =>
        (y2 _ i k).trans (mul_le_mul_of_nonneg_left (short l i) (by positivity)))).trans ?_
      rw [Finset.card_fin, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hr) (by positivity)).trans_eq ?_
      ring)
    ((Fintype.card_fin r).trans_le hr)
  refine ⟨r, fun k => x k, ∑ l, (y u ᵥ* G) l • χ l, fun k => (x k).2, ?_⟩
  have key : (∑ l, (y u ᵥ* G) l • χ l) • s = (combinedBoundWithExtraFactor t).factorial • u := hy <| by
    rw [linear, vecMul_vecMul, hG, vecMul_smul, vecMul_one, map_nsmul, combinedBoundWithExtraFactor]
  simpa only [hs, Submodule.coe_smul, Submodule.coe_sum, smul_eq_mul, AddSubmonoidClass.coe_nsmul]
    using congrArg Subtype.val key

end ExplicitArithmeticBounds
