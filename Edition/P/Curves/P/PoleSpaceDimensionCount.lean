/- Reading edition
Computes dimensions of pole-bounded spaces via rank additivity of quotients of integral
closures of t and t⁻¹, giving a Riemann–Roch type count m·n+1.
-/

import P.Curves.C.CurveArithmeticDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

namespace riemann_roch_dimension_proof

open Module Submodule

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem rank_quot_add {N M P : Submodule k K} (hNM : N ≤ M) (hAux8 : M ≤ P) :
    Module.rank k (Quot P N) = Module.rank k (Quot P M) + Module.rank k (Quot M N) := by
  have hS : N.submoduleOf P ≤ M.submoduleOf P := fun x hx => hNM hx
  let g : Quot P N →ₗ[k] Quot P M := Submodule.factor hS
  let f : M →ₗ[k] Quot P N := (N.submoduleOf P).mkQ ∘ₗ Submodule.inclusion hAux8
  have hg : Function.Surjective g := by
    intro q
    obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact ⟨Submodule.Quotient.mk p, rfl⟩
  have hKer : LinearMap.ker f = N.submoduleOf M := by
    ext x
    show (N.submoduleOf P).mkQ (Submodule.inclusion hAux8 x) = 0 ↔ x ∈ N.submoduleOf M
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Iff.rfl
  have hrange : LinearMap.range f = LinearMap.ker g := by
    ext q
    obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    constructor
    · rintro ⟨x, hx⟩
      have h1 := (Submodule.Quotient.eq _).mp hx
      simp only [LinearMap.mem_ker, g]
      rw [← Submodule.mkQ_apply, Submodule.factor_mk, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      have h2 : ((p : K)) = (x : K) - ((Submodule.inclusion hAux8 x - p : P) : K) := by
        simp
      show (p : K) ∈ M
      rw [h2]
      exact M.sub_mem x.2 (hNM h1)
    · intro hp
      simp only [LinearMap.mem_ker, g] at hp
      rw [← Submodule.mkQ_apply, Submodule.factor_mk, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero] at hp
      exact ⟨⟨p, hp⟩, rfl⟩
  have e1 : Quot M N ≃ₗ[k] LinearMap.range f :=
    (Submodule.quotEquivOfEq _ _ hKer.symm).trans f.quotKerEquivRange
  have h3 := LinearMap.rank_range_add_rank_ker g
  rw [LinearMap.range_eq_top.mpr hg, rank_top, ← hrange, ← e1.rank_eq] at h3
  exact h3.symm

theorem rank_quot_eq_zero_of_le {M N : Submodule k K} (h : M ≤ N) : Module.rank k (Quot M N) = 0 := by
  have : Subsingleton (Quot M N) := by
    constructor
    intro a b
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    rw [Submodule.Quotient.eq]
    exact h (M.sub_mem a.2 b.2)
  exact rank_subsingleton' k _

theorem rank_quot_eq_of_injective_map (f : K →ₗ[k] K) (hf : Function.Injective f) {M N M' N' : Submodule k K}
    (hM : M.map f = M') (hN : N.map f = N') :
    Module.rank k (Quot M N) = Module.rank k (Quot M' N') := by
  subst hM hN
  let e := M.equivMapOfInjective f hf
  refine (Submodule.Quotient.equiv (N.submoduleOf M) ((N.map f).submoduleOf (M.map f)) e ?_).rank_eq
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  · intro hy
    obtain ⟨z, hz, hzy⟩ := hy
    obtain ⟨w, hw, hwy⟩ := y.2
    have hzw : z = w := hf (hzy.trans hwy.symm)
    subst hzw
    refine ⟨⟨z, hw⟩, hz, ?_⟩
    ext
    simp [e, hwy]

theorem rank_quot_inf_eq_sup (p p' : Submodule k K) :
    Module.rank k (Quot p (p ⊓ p')) = Module.rank k (Quot (p ⊔ p') p') := by
  refine ((Submodule.quotEquivOfEq _ _ ?_).trans
    (LinearMap.quotientInfEquivSupQuotient p p')).rank_eq
  ext x
  simp [Submodule.submoduleOf]

theorem rank_eq_quot_add {hNonneg2 L : Submodule k K} (h : hNonneg2 ≤ L) :
    Module.rank k L = Module.rank k (Quot L hNonneg2) + Module.rank k hNonneg2 := by
  rw [← (Submodule.submoduleOfEquivOfLe h).rank_eq]
  exact (Submodule.rank_quotient_add_rank _).symm

end riemann_roch_dimension_proof

namespace riemann_roch_dimension_proof

open Module Submodule

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem mem_map_mulLeft_iff {B : Submodule k K} {u x : K} (hu : u ≠ 0) :
    x ∈ B.map (LinearMap.mulLeft k u) ↔ u⁻¹ * x ∈ B := by
  constructor
  · rintro ⟨b, hb, rfl⟩
    simpa [← mul_assoc, inv_mul_cancel₀ hu] using hb
  · intro h
    exact ⟨u⁻¹ * x, h, by simp [← mul_assoc, mul_inv_cancel₀ hu]⟩

theorem mem_closure_iff_is_integral2 {t x : K} : x ∈ integralClosureAdjoin k t ↔ IsIntegral (Algebra.adjoin k {t}) x := by
  unfold integralClosureAdjoin
  rw [Subalgebra.mem_restrictScalars, mem_integralClosure_iff]

theorem self_mem_closure4 (t : K) : t ∈ integralClosureAdjoin k t :=
  mem_closure_iff_is_integral2.mpr (isIntegral_algebraMap (R := Algebra.adjoin k {t}) (A := K)
    (x := ⟨t, Algebra.subset_adjoin (Set.mem_singleton t)⟩))

theorem pole_eq_red {t : K} (hPos12 : t ≠ 0) (m : ℕ) : polePowerSpace k t m =
    (integralClosureAdjoin k t).toSubmodule ⊓ (integralClosureAdjoin k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m)) := by
  apply le_antisymm
  · rw [polePowerSpace, Submodule.span_le]
    rintro f ⟨h1, h2⟩
    refine ⟨mem_closure_iff_is_integral2.mpr h1, (mem_map_mulLeft_iff (pow_ne_zero _ hPos12)).mpr ?_⟩
    rw [← div_eq_inv_mul]
    exact mem_closure_iff_is_integral2.mpr h2
  · rintro f ⟨h1, h2⟩
    apply Submodule.subset_span
    refine ⟨mem_closure_iff_is_integral2.mp h1, ?_⟩
    rw [div_eq_inv_mul]
    exact mem_closure_iff_is_integral2.mp ((mem_map_mulLeft_iff (pow_ne_zero _ hPos12)).mp h2)

section
variable {t : K} (hPos12 : t ≠ 0)
include hPos12

theorem mul_mem_map_mulLeft {m : ℕ} {b x : K} (hb : b ∈ integralClosureAdjoin k t⁻¹)
    (hx : x ∈ (integralClosureAdjoin k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m))) :
    b * x ∈ (integralClosureAdjoin k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m)) := by
  rw [mem_map_mulLeft_iff (pow_ne_zero _ hPos12)] at hx ⊢
  rw [mul_left_comm]
  exact (Subalgebra.mem_toSubmodule _).mpr (mul_mem hb hx)

theorem map_mulLeft_pow_mono {m m' : ℕ} (h : m ≤ m') :
    (integralClosureAdjoin k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m)) ≤
      (integralClosureAdjoin k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m')) := by
  have hs : ∀ j : ℕ, (integralClosureAdjoin k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ j)) ≤
      (integralClosureAdjoin k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ (j + 1))) := by
    intro j x hx
    rw [mem_map_mulLeft_iff (pow_ne_zero _ hPos12)] at hx ⊢
    have : (t ^ (j + 1))⁻¹ * x = t⁻¹ * ((t ^ j)⁻¹ * x) := by
      rw [pow_succ, mul_inv, mul_comm (t ^ j)⁻¹, mul_assoc]
    rw [this]
    exact (Subalgebra.mem_toSubmodule _).mpr (mul_mem (self_mem_closure4 _) hx)
  exact monotone_nat_of_le_succ hs h

theorem le_map_mulLeft_pow (m : ℕ) : (integralClosureAdjoin k t⁻¹).toSubmodule ≤
    (integralClosureAdjoin k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m)) := by
  intro x hx
  rw [mem_map_mulLeft_iff (pow_ne_zero _ hPos12), ← inv_pow]
  exact (Subalgebra.mem_toSubmodule _).mpr (mul_mem (pow_mem (self_mem_closure4 _) _) hx)

omit hPos12 in
theorem scale_lower_bound (m : ℕ) : (integralClosureAdjoin k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m)) ≤
    (integralClosureAdjoin k t ⊔ integralClosureAdjoin k t⁻¹).toSubmodule := by
  rintro x ⟨b, hb, rfl⟩
  exact (Subalgebra.mem_toSubmodule _).mpr
    (mul_mem (pow_mem (Algebra.mem_sup_left (self_mem_closure4 t)) _) (Algebra.mem_sup_right hb))

theorem rank_quot_map_pow (n : ℕ) (hn : Module.rank k (Quot (integralClosureAdjoin k t⁻¹).toSubmodule
      ((integralClosureAdjoin k t⁻¹).toSubmodule.map (LinearMap.mulLeft k t⁻¹))) = n) (m : ℕ) :
    Module.rank k (Quot ((integralClosureAdjoin k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m)))
      (integralClosureAdjoin k t⁻¹).toSubmodule) = ((m * n : ℕ) : Cardinal) := by
  induction m with
  | zero =>
    rw [rank_quot_eq_zero_of_le]
    · simp
    · intro x hx
      rw [mem_map_mulLeft_iff (pow_ne_zero _ hPos12)] at hx
      simpa using hx
  | succ m ih =>
    rw [rank_quot_add (le_map_mulLeft_pow hPos12 m) (map_mulLeft_pow_mono hPos12 (Nat.le_succ m)), ih]
    have hMapEq12 : Module.rank k (Quot ((integralClosureAdjoin k t⁻¹).toSubmodule.map
        (LinearMap.mulLeft k (t ^ (m + 1)))) ((integralClosureAdjoin k t⁻¹).toSubmodule.map
        (LinearMap.mulLeft k (t ^ m)))) = n := by
      rw [← hn]
      symm
      refine rank_quot_eq_of_injective_map (LinearMap.mulLeft k (t ^ (m + 1))) ?_ rfl ?_
      · intro a b hab
        exact mul_left_cancel₀ (pow_ne_zero _ hPos12) hab
      · ext x
        rw [mem_map_mulLeft_iff (pow_ne_zero _ hPos12), mem_map_mulLeft_iff (inv_ne_zero hPos12),
          mem_map_mulLeft_iff (pow_ne_zero _ hPos12)]
        have : t⁻¹⁻¹ * ((t ^ (m + 1))⁻¹ * x) = (t ^ m)⁻¹ * x := by
          rw [inv_inv, ← mul_assoc, pow_succ, mul_inv, mul_comm (t ^ m)⁻¹, ← mul_assoc,
            mul_inv_cancel₀ hPos12, one_mul]
        rw [this]
    rw [hMapEq12]
    push_cast
    ring

end

end riemann_roch_dimension_proof

namespace riemann_roch_dimension_proof

open Module Submodule

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem inf_closures_eq_constants {t : K}
    (h2 : ∀ W : ValuationSubring K, Over k W → ((integralClosureAdjoin k t : Set K) ⊆ W ↔ t ∈ W))
    (h2' : ∀ W : ValuationSubring K, Over k W → ((integralClosureAdjoin k t⁻¹ : Set K) ⊆ W ↔ t⁻¹ ∈ W))
    (hPl : ∀ f : K, (∀ W : ValuationSubring K, Over k W → f ∈ W) ↔ IsAlgebraic k f)
    (hc : ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x) :
    (integralClosureAdjoin k t).toSubmodule ⊓ (integralClosureAdjoin k t⁻¹).toSubmodule = k ∙ (1 : K) := by
  apply le_antisymm
  · rintro f ⟨h0, h1⟩
    have imported_bound_spec : ∀ W : ValuationSubring K, Over k W → f ∈ W := by
      intro W hW
      rcases W.mem_or_inv_mem t with h | h
      · exact (h2 W hW).mpr h h0
      · exact (h2' W hW).mpr h h1
    obtain ⟨c, hc'⟩ := hc f ((hPl f).mp imported_bound_spec)
    exact Submodule.mem_span_singleton.mpr ⟨c, by rw [Algebra.smul_def, mul_one, hc']⟩
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact ⟨one_mem (integralClosureAdjoin k t), one_mem (integralClosureAdjoin k t⁻¹)⟩

theorem eventually_overlap_le_sup_map_pow {t : K} (hPos12 : t ≠ 0)
    [Module.Finite k (Quot (integralClosureAdjoin k t).toSubmodule
      ((integralClosureAdjoin k t).toSubmodule.map (LinearMap.mulLeft k t)))]
    (h3 : ∀ f, f ∈ integralClosureAdjoin k t ⊔ integralClosureAdjoin k t⁻¹ ↔ ∃ n : ℕ, t ^ n * f ∈ integralClosureAdjoin k t)
    (hTLe : ∀ f, f ∈ integralClosureAdjoin k t⁻¹ ⊔ integralClosureAdjoin k t⁻¹⁻¹ ↔ ∃ n : ℕ, t⁻¹ ^ n * f ∈ integralClosureAdjoin k t⁻¹) :
    ∃ m0 : ℕ, ∀ m, m0 ≤ m → (integralClosureAdjoin k t ⊔ integralClosureAdjoin k t⁻¹).toSubmodule ≤
      (integralClosureAdjoin k t).toSubmodule ⊔
        (integralClosureAdjoin k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m)) := by
  obtain ⟨r, s, hs⟩ := Module.Finite.exists_fin (R := k) (M := Quot (integralClosureAdjoin k t).toSubmodule
      ((integralClosureAdjoin k t).toSubmodule.map (LinearMap.mulLeft k t)))
  choose y hy using fun i => Submodule.Quotient.mk_surjective _ (s i)
  have hM : ∀ i, ∃ n : ℕ,
      (y i : K) ∈ (integralClosureAdjoin k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ n)) := by
    intro i
    obtain ⟨n, hn⟩ := (hTLe (y i)).mp (by rw [inv_inv]; exact Algebra.mem_sup_right (y i).2)
    refine ⟨n, (mem_map_mulLeft_iff (pow_ne_zero _ hPos12)).mpr ?_⟩
    rw [← inv_pow]
    exact hn
  choose M hM using hM
  refine ⟨Finset.univ.sup M, fun m hm => ?_⟩
  have hy' : ∀ i, (y i : K) ∈ (integralClosureAdjoin k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m)) :=
    fun i => map_mulLeft_pow_mono hPos12 ((Finset.le_sup (Finset.mem_univ i)).trans hm) (hM i)
  have key : ∀ j : ℕ, ∀ x ∈ integralClosureAdjoin k t, t⁻¹ ^ j * x ∈ (integralClosureAdjoin k t).toSubmodule ⊔
      (integralClosureAdjoin k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m)) := by
    intro j
    induction j with
    | zero =>
      intro x hx
      rw [pow_zero, one_mul]
      exact Submodule.mem_sup_left hx
    | succ j ih =>
      intro x hx
      have hx' : Submodule.Quotient.mk (p := ((integralClosureAdjoin k t).toSubmodule.map
          (LinearMap.mulLeft k t)).submoduleOf (integralClosureAdjoin k t).toSubmodule)
          (⟨x, hx⟩ : (integralClosureAdjoin k t).toSubmodule) ∈ span k (Set.range s) := by
        rw [hs]; exact Submodule.mem_top
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hx'
      have hdiff : (⟨x, hx⟩ : (integralClosureAdjoin k t).toSubmodule) - ∑ i, c i • y i ∈
          ((integralClosureAdjoin k t).toSubmodule.map (LinearMap.mulLeft k t)).submoduleOf
            (integralClosureAdjoin k t).toSubmodule := by
        rw [← Submodule.Quotient.eq, ← hc, ← Submodule.mkQ_apply, map_sum]
        simp only [map_smul, Submodule.mkQ_apply, hy]
      obtain ⟨x1, hx1, hJSub3⟩ := hdiff
      have hxe : x = ∑ i, c i • (y i : K) + t * x1 := by
        have h := hJSub3
        simp only [LinearMap.mulLeft_apply, Submodule.subtype_apply, AddSubgroupClass.coe_sub,
          Submodule.coe_sum, Submodule.coe_smul] at h
        linear_combination -h
      rw [hxe, mul_add, Finset.mul_sum]
      refine add_mem (Submodule.mem_sup_right (Submodule.sum_mem _ fun i _ => ?_)) ?_
      · rw [mul_smul_comm]
        exact Submodule.smul_mem _ _ (mul_mem_map_mulLeft hPos12 (pow_mem (self_mem_closure4 _) _) (hy' i))
      · have : t⁻¹ ^ (j + 1) * (t * x1) = t⁻¹ ^ j * x1 := by
          rw [pow_succ, mul_assoc, ← mul_assoc t⁻¹ t x1, inv_mul_cancel₀ hPos12, one_mul]
        rw [this]
        exact ih x1 hx1
  intro f hf
  obtain ⟨n, hn⟩ := (h3 f).mp hf
  have : f = t⁻¹ ^ n * (t ^ n * f) := by
    rw [← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hPos12), one_mul]
  rw [this]
  exact key n _ hn

end riemann_roch_dimension_proof

namespace riemann_roch_dimension_proof

open Module Submodule

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem finite_dimensional_and_riemann_roch_formula {t : K} (hPos12 : t ≠ 0) (n : ℕ)
    (hn : Module.rank k (Quot (integralClosureAdjoin k t⁻¹).toSubmodule
      ((integralClosureAdjoin k t⁻¹).toSubmodule.map (LinearMap.mulLeft k t⁻¹))) = n)
    (hLBound : Module.rank k ↥((integralClosureAdjoin k t).toSubmodule ⊓ (integralClosureAdjoin k t⁻¹).toSubmodule) = 1)
    (m : ℕ) (hm : (integralClosureAdjoin k t ⊔ integralClosureAdjoin k t⁻¹).toSubmodule ≤
      (integralClosureAdjoin k t).toSubmodule ⊔ (integralClosureAdjoin k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m))) :
    FiniteDimensional k (H (integralClosureAdjoin k t) (integralClosureAdjoin k t⁻¹)) ∧
      finrank k (polePowerSpace k t m) + finrank k (H (integralClosureAdjoin k t) (integralClosureAdjoin k t⁻¹)) = m * n + 1 := by
  have h5 := rank_quot_map_pow hPos12 n hn m
  have hLogHeight4 := le_map_mulLeft_pow hPos12 (k := k) m
  have hPBound3 := scale_lower_bound (k := k) (t := t) m
  rw [pole_eq_red hPos12 m]
  unfold H
  set importedConstantZero := (integralClosureAdjoin k t).toSubmodule with hB0
  set hBOne := (integralClosureAdjoin k t⁻¹).toSubmodule with hB1
  set P := hBOne.map (LinearMap.mulLeft k (t ^ m)) with hP
  have hFactor9 : importedConstantZero ≤ (integralClosureAdjoin k t ⊔ integralClosureAdjoin k t⁻¹).toSubmodule :=
      fun x hx => Algebra.mem_sup_left hx
  have hEvalEq2 : hBOne ≤ (integralClosureAdjoin k t ⊔ integralClosureAdjoin k t⁻¹).toSubmodule :=
    fun x hx => Algebra.mem_sup_right hx
  have hsup : P ⊔ (importedConstantZero ⊔ hBOne) = (integralClosureAdjoin k t ⊔ integralClosureAdjoin k t⁻¹).toSubmodule :=
    le_antisymm (sup_le hPBound3 (sup_le hFactor9 hEvalEq2))
      (hm.trans (sup_le (le_sup_left.trans le_sup_right) le_sup_left))
  have hCongr3 : P ⊓ importedConstantZero ⊔ hBOne = P ⊓ (importedConstantZero ⊔ hBOne) :=
      inf_sup_assoc_of_le importedConstantZero hLogHeight4
  have h1 := rank_quot_add (le_sup_right : hBOne ≤ P ⊓ importedConstantZero ⊔ hBOne) (sup_le inf_le_left hLogHeight4)
  have h2 := rank_quot_inf_eq_sup P (importedConstantZero ⊔ hBOne)
  rw [hsup] at h2
  have h3 := (rank_quot_inf_eq_sup (P ⊓ importedConstantZero) hBOne).symm
  have hinf : P ⊓ importedConstantZero ⊓ hBOne = importedConstantZero ⊓ hBOne := by
    rw [inf_assoc]
    exact inf_eq_right.mpr (inf_le_right.trans hLogHeight4)
  rw [hinf] at h3
  have h4 := rank_eq_quot_add (le_inf (inf_le_right.trans hLogHeight4) inf_le_left : importedConstantZero ⊓
      hBOne ≤ P ⊓ importedConstantZero)
  rw [hCongr3] at h1
  rw [hCongr3] at h3
  rw [h5, h2, h3] at h1
  rw [hLBound] at h4
  have hlt := Cardinal.add_lt_aleph0_iff.mp (by rw [← h1]; exact Cardinal.natCast_lt_aleph0)
  have hHeightAux17 := Module.rank_lt_aleph0_iff.mp hlt.1
  have hQf := Module.rank_lt_aleph0_iff.mp hlt.2
  have hLAux4 : FiniteDimensional k ↥(P ⊓ importedConstantZero) := by
    apply Module.rank_lt_aleph0_iff.mp
    rw [h4]
    exact Cardinal.add_lt_aleph0 hlt.2 Cardinal.one_lt_aleph0
  refine ⟨hHeightAux17, ?_⟩
  rw [inf_comm]
  rw [← Module.finrank_eq_rank, ← Module.finrank_eq_rank] at h1
  rw [← Module.finrank_eq_rank, ← Module.finrank_eq_rank] at h4
  norm_cast at h1 h4
  omega

end riemann_roch_dimension_proof

theorem riemann_roch_dimension_proof : RiemannRochGenusFromInputs := by
  intro _ hPairs hReductionInput4 hPl k K _ _ _ _ hExt2 hF3 t ht
  have hPos12 : t ≠ 0 := by
    rintro rfl
    exact ht isAlgebraic_zero
  have hti : Transcendental k t⁻¹ := fun h => ht (IsAlgebraic.inv_iff.mp h)
  obtain ⟨hfd, -, -⟩ := hPairs k K hExt2
  have := hfd t ht
  obtain ⟨-, h2, h3, -, h5⟩ := hReductionInput4 k K hExt2 t ht
  obtain ⟨-, h2', hTLe, -, hFiveBound⟩ := hReductionInput4 k K hExt2 t⁻¹ hti
  obtain ⟨-, hP2, -, -⟩ := hPl k K hExt2
  have hadj : IntermediateField.adjoin k {t⁻¹} = IntermediateField.adjoin k {t} := le_antisymm
    (IntermediateField.adjoin_simple_le_iff.mpr
      (IntermediateField.inv_mem _ (IntermediateField.mem_adjoin_simple_self k t)))
    (IntermediateField.adjoin_simple_le_iff.mpr (by
      simpa using IntermediateField.inv_mem _ (IntermediateField.mem_adjoin_simple_self k t⁻¹)))
  rw [hadj] at hFiveBound
  have hnpos : 0 < Module.finrank (IntermediateField.adjoin k {t}) K := Module.finrank_pos
  have := Module.finite_of_finrank_pos (h5 ▸ hnpos)
  have := Module.finite_of_finrank_pos (hFiveBound ▸ hnpos)
  have hn : Module.rank k (Quot (integralClosureAdjoin k t⁻¹).toSubmodule
      ((integralClosureAdjoin k t⁻¹).toSubmodule.map (LinearMap.mulLeft k t⁻¹))) =
      Module.finrank (IntermediateField.adjoin k {t}) K := by
    rw [← Module.finrank_eq_rank, hFiveBound]
  have hLBound : Module.rank k ↥((integralClosureAdjoin k t).toSubmodule ⊓ (integralClosureAdjoin k t⁻¹).toSubmodule) = 1 := by
    rw [riemann_roch_dimension_proof.inf_closures_eq_constants h2 h2' hP2 hF3.2, ← Module.finrank_eq_rank,
      finrank_span_singleton one_ne_zero, Nat.cast_one]
  obtain ⟨m0, hm0⟩ := riemann_roch_dimension_proof.eventually_overlap_le_sup_map_pow hPos12 h3 hTLe
  refine ⟨(riemann_roch_dimension_proof.finite_dimensional_and_riemann_roch_formula hPos12 _ hn hLBound m0 (hm0 m0 le_rfl)).1, ?_⟩
  rw [Filter.eventually_atTop]
  exact ⟨m0, fun m hm => (riemann_roch_dimension_proof.finite_dimensional_and_riemann_roch_formula hPos12 _ hn hLBound m (hm0 m hm)).2⟩

end ArithmeticCore.SmoothCurveData
