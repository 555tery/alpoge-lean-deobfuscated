/- Reading edition
Builds sums of products of translated Weierstrass ℘ times squared lattice theta functions
at p-torsion points, proving they are nonzero regular sections with translation symmetry
and vanishing derivatives at half periods.
-/

module
public import P.Consequences.T.TorsionMultiplicityEstimateFramework
public import Mathlib.Analysis.Meromorphic.NormalForm
public import Mathlib.Topology.Algebra.Module.Cardinality

@[expose] public section

noncomputable section
namespace ArithmeticResults.EllipticTorsionTheory.TorsionSectionConstruction
open PeriodPair Filter Topology

variable {Λ : PeriodPair} {p : ℕ}

theorem period_comb_div_mem_lattice_iff (hp : p ≠ 0) (x y : ℤ) :
    ((x : ℂ) * Λ.ω₁ + y * Λ.ω₂) / p ∈ Λ.lattice ↔ (x : ZMod p) = 0 ∧ (y : ZMod p) = 0 := by
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  have key : ∀ z : ℤ, ((z : ℚ) / p).den = 1 ↔ (z : ZMod p) = 0 := by
    intro z
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Rat.den_eq_one_iff]
    constructor
    · intro h
      refine ⟨((z : ℚ) / p).num, ?_⟩
      have h2 : (z : ℚ) = p * ((z : ℚ) / p).num := by rw [h]; field_simp
      exact_mod_cast h2
    · rintro ⟨k, rfl⟩
      have : ((((p : ℤ) * k : ℤ) : ℚ) / p) = (k : ℚ) := by push_cast; field_simp
      rw [this, Rat.num_intCast]
  have e : ((x : ℂ) * Λ.ω₁ + y * Λ.ω₂) / p = (((x : ℚ) / p : ℚ) : ℂ) * Λ.ω₁ + (((y : ℚ) / p : ℚ) : ℂ) * Λ.ω₂ := by
    push_cast; ring
  rw [e, mul_ω₁_add_mul_ω₂_mem_lattice, key, key]

theorem torsion_lift_eq_int_cast (a : Fin 2 → ZMod p) :
    torsionLift Λ a = ((((a 0).val : ℤ) : ℂ) * Λ.ω₁ + (((a 1).val : ℤ) : ℂ) * Λ.ω₂) / p := by
  simp [torsionLift]

theorem p_mul_torsionPoint_mem_lattice (hp : p ≠ 0) (a : Fin 2 → ZMod p) :
    (p : ℂ) * torsionLift Λ a ∈ Λ.lattice := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  rw [torsionLift, mul_div_cancel₀ _ hp']
  have h := add_mem (Submodule.smul_mem Λ.lattice ((a 0).val : ℤ) Λ.ω₁_mem_lattice)
    (Submodule.smul_mem Λ.lattice ((a 1).val : ℤ) Λ.ω₂_mem_lattice)
  simpa [zsmul_eq_mul] using h

theorem torsionPoint_eq_of_sub_mem_lattice [NeZero p] {a b : Fin 2 → ZMod p}
    (h : torsionLift Λ a - torsionLift Λ b ∈ Λ.lattice) : a = b := by
  have e : torsionLift Λ a - torsionLift Λ b = ((((a 0).val - (b 0).val : ℤ) : ℂ) * Λ.ω₁ +
      (((a 1).val - (b 1).val : ℤ) : ℂ) * Λ.ω₂) / p := by
    rw [torsion_lift_eq_int_cast, torsion_lift_eq_int_cast]; push_cast; ring
  rw [e, period_comb_div_mem_lattice_iff (NeZero.ne p)] at h
  obtain ⟨h0, h1⟩ := h
  push_cast [ZMod.natCast_val, ZMod.cast_id', id] at h0 h1
  funext i
  fin_cases i
  · exact sub_eq_zero.1 h0
  · exact sub_eq_zero.1 h1

theorem torsion_lift_add_sub_mem_lattice2 [NeZero p] (a b : Fin 2 → ZMod p) :
    torsionLift Λ a + torsionLift Λ b - torsionLift Λ (a + b) ∈ Λ.lattice := by
  have e : torsionLift Λ a + torsionLift Λ b - torsionLift Λ (a + b) =
      ((((a 0).val + (b 0).val - (a 0 + b 0).val : ℤ) : ℂ) * Λ.ω₁ +
      (((a 1).val + (b 1).val - (a 1 + b 1).val : ℤ) : ℂ) * Λ.ω₂) / p := by
    simp only [torsion_lift_eq_int_cast, Pi.add_apply]; push_cast; ring
  rw [e, period_comb_div_mem_lattice_iff (NeZero.ne p)]
  push_cast [ZMod.natCast_val, ZMod.cast_id', id]
  constructor <;> ring

theorem half_period_add_torsion_not_mem (hodd : p % 2 = 1) (g : Fin 2 → ZMod p) (i : Fin 2) :
    ![Λ.ω₁ / 2, Λ.ω₂ / 2] i + torsionLift Λ g ∉ Λ.lattice := by
  have hp : (p : ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have odd : ∀ n : ℕ, ((1 / 2 + (n : ℚ) / p : ℚ)).den ≠ 1 := by
    intro n h
    rw [Rat.den_eq_one_iff] at h
    have h2 : ((((1 / 2 + (n : ℚ) / p : ℚ)).num : ℚ)) * (2 * p) = p + 2 * n := by
      rw [h]; field_simp
    have h3 : 2 * ((((1 / 2 + (n : ℚ) / p : ℚ)).num) * p) = (p : ℤ) + 2 * n := by
      have : ((((1 / 2 + (n : ℚ) / p : ℚ)).num * (2 * p) : ℤ) : ℚ) = ((p + 2 * n : ℤ) : ℚ) := by
        push_cast; exact h2
      have := Int.cast_injective this
      linarith
    generalize (((1 / 2 + (n : ℚ) / p : ℚ)).num) * p = m at h3
    omega
  fin_cases i
  · have e : ![Λ.ω₁ / 2, Λ.ω₂ / 2] 0 + torsionLift Λ g = ((1 / 2 + ((g 0).val : ℚ) / p : ℚ) : ℂ) * Λ.ω₁ +
        ((((g 1).val : ℚ) / p : ℚ) : ℂ) * Λ.ω₂ := by
      simp [torsionLift]; ring
    simp only [Fin.zero_eta] at e ⊢
    rw [e, mul_ω₁_add_mul_ω₂_mem_lattice]
    exact fun h => odd _ h.1
  · have e : ![Λ.ω₁ / 2, Λ.ω₂ / 2] 1 + torsionLift Λ g = ((((g 0).val : ℚ) / p : ℚ) : ℂ) * Λ.ω₁ +
        ((1 / 2 + ((g 1).val : ℚ) / p : ℚ) : ℂ) * Λ.ω₂ := by
      simp [torsionLift]; ring
    simp only [Fin.mk_one] at e ⊢
    rw [e, mul_ω₁_add_mul_ω₂_mem_lattice]
    exact fun h => odd _ h.2

theorem continuous_eq_of_eq_off_shifted_lattice {u v : ℂ → ℂ} (hu : Continuous u) (hWitness : Continuous v) (t : ℂ)
    (h : ∀ w, w + t ∉ Λ.lattice → u w = v w) : u = v := by
  have : Countable Λ.lattice := Countable.of_equiv _ Λ.latticeEquivProd.toEquiv.symm
  have hc : ((· + t) ⁻¹' (Λ.lattice : Set ℂ)).Countable :=
    (Set.countable_coe_iff.mp this).preimage (add_left_injective t)
  exact Continuous.ext_on (hc.dense_compl ℝ) hu hWitness fun w hw => h w hw

def weierstrassThetaSqRaw (Λ : PeriodPair) (θ : ℂ → ℂ) (p : ℕ) (t w : ℂ) : ℂ :=
  Λ.weierstrassP (w + t) * θ (p * w) ^ 2

def term (Λ : PeriodPair) (θ : ℂ → ℂ) (p : ℕ) (t : ℂ) : ℂ → ℂ :=
  toMeromorphicNFOn (weierstrassThetaSqRaw Λ θ p t) Set.univ

variable {η : ℂ →ₗ[ℝ] ℂ} {θ : ℂ → ℂ}

theorem analyticAt_theta_comp_mul (hθ : IsLatticeTheta Λ η θ) (x : ℂ) : AnalyticAt ℂ (fun w => θ (p * w)) x :=
  (hθ.differentiable.analyticAt _).comp (analyticAt_const.mul analyticAt_id)

theorem meromorphicOn_weierstrassThetaSqRaw (hθ : IsLatticeTheta Λ η θ) (t : ℂ) :
    MeromorphicOn (weierstrassThetaSqRaw Λ θ p t) Set.univ := by
  intro x _
  have h1 : MeromorphicAt (fun w => Λ.weierstrassP (w + t)) x :=
    (meromorphicAt_comp_add_const_iff_meromorphicAt (c := t)).2 (Λ.meromorphic_weierstrassP (x + t))
  exact h1.mul ((analyticAt_theta_comp_mul hθ x).pow 2).meromorphicAt

theorem analyticAt_raw_of_not_mem_lattice {t x : ℂ} (hθ : IsLatticeTheta Λ η θ) (h : x + t ∉ Λ.lattice) :
    AnalyticAt ℂ (weierstrassThetaSqRaw Λ θ p t) x := by
  have h1 : AnalyticAt ℂ (fun w => Λ.weierstrassP (w + t)) x :=
    (Λ.analyticOnNhd_weierstrassP (x + t) h).comp (f := fun w => w + t) (analyticAt_id.add analyticAt_const)
  exact h1.mul ((analyticAt_theta_comp_mul hθ x).pow 2)

theorem meromorphicOrderAt_raw_eq_zero {t x : ℂ} (hθ : IsLatticeTheta Λ η θ) (hp : p ≠ 0) (ht : (p : ℂ) * t ∈ Λ.lattice)
    (h : x + t ∈ Λ.lattice) : meromorphicOrderAt (weierstrassThetaSqRaw Λ θ p t) x = 0 := by
  have hpx : (p : ℂ) * x ∈ Λ.lattice := by
    have := sub_mem (Submodule.smul_mem Λ.lattice (p : ℤ) h) ht
    simpa [zsmul_eq_mul, mul_add] using this
  have h1 : meromorphicOrderAt (fun w => Λ.weierstrassP (w + t)) x = -2 :=
    (meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt (f := Λ.weierstrassP) (c := t)).trans
      (Λ.order_weierstrassP _ h)
  have hA := analyticAt_theta_comp_mul (p := p) hθ x
  have hd : deriv (fun w => θ (p * w)) x ≠ 0 := by
    rw [deriv_comp_mul_left]
    exact smul_ne_zero (by exact_mod_cast hp) (hθ.simple _ hpx)
  have h2 : analyticOrderAt (fun w => θ (p * w)) x = 1 :=
    hA.analyticOrderAt_eq_one_of_zero_deriv_ne_zero ((hθ.zero_iff _).2 hpx) hd
  have hOneLeM3 : MeromorphicAt (fun w => Λ.weierstrassP (w + t)) x :=
    (meromorphicAt_comp_add_const_iff_meromorphicAt (c := t)).2 (Λ.meromorphic_weierstrassP (x + t))
  rw [show weierstrassThetaSqRaw Λ θ p t =
    (fun w => Λ.weierstrassP (w + t)) * (fun w => θ (p * w)) ^ 2 from rfl,
    meromorphicOrderAt_mul hOneLeM3 (hA.meromorphicAt.pow 2), meromorphicOrderAt_pow hA.meromorphicAt,
    hA.meromorphicOrderAt_eq, h2, h1]
  rfl

theorem meromorphicOrderAt_raw_nonneg {t : ℂ} (hθ : IsLatticeTheta Λ η θ) (hp : p ≠ 0) (ht : (p : ℂ) * t ∈ Λ.lattice)
    (x : ℂ) : 0 ≤ meromorphicOrderAt (weierstrassThetaSqRaw Λ θ p t) x := by
  by_cases h : x + t ∈ Λ.lattice
  · rw [meromorphicOrderAt_raw_eq_zero hθ hp ht h]
  · rw [(analyticAt_raw_of_not_mem_lattice hθ h).meromorphicOrderAt_eq]
    cases analyticOrderAt (weierstrassThetaSqRaw Λ θ p t) x <;> simp

theorem analyticAt_term {t : ℂ} (hθ : IsLatticeTheta Λ η θ) (hp : p ≠ 0) (ht : (p : ℂ) * t ∈ Λ.lattice)
    (x : ℂ) : AnalyticAt ℂ (term Λ θ p t) x := by
  have N := meromorphicNFOn_toMeromorphicNFOn (weierstrassThetaSqRaw Λ θ p t) Set.univ (Set.mem_univ x)
  refine N.meromorphicOrderAt_nonneg_iff_analyticAt.1 ?_
  rw [meromorphicOrderAt_toMeromorphicNFOn (meromorphicOn_weierstrassThetaSqRaw hθ t) (Set.mem_univ x)]
  exact meromorphicOrderAt_raw_nonneg hθ hp ht x

theorem differentiable_term_of_torsion {t : ℂ} (hθ : IsLatticeTheta Λ η θ) (hp : p ≠ 0) (ht : (p : ℂ) * t ∈ Λ.lattice) :
    Differentiable ℂ (term Λ θ p t) := fun x => (analyticAt_term hθ hp ht x).differentiableAt

theorem term_eq_weierstrass_p_mul_theta_sq {t x : ℂ} (hθ : IsLatticeTheta Λ η θ) (h : x + t ∉ Λ.lattice) :
    term Λ θ p t x = Λ.weierstrassP (x + t) * θ (p * x) ^ 2 := by
  change toMeromorphicNFOn (weierstrassThetaSqRaw Λ θ p t) Set.univ x = _
  rw [toMeromorphicNFOn_eq_toMeromorphicNFAt (meromorphicOn_weierstrassThetaSqRaw hθ t) (Set.mem_univ x),
    toMeromorphicNFAt_eq_self.2 (analyticAt_raw_of_not_mem_lattice hθ h).meromorphicNFAt]
  rfl

theorem term_ne_zero_of_mem_lattice {t x : ℂ} (hθ : IsLatticeTheta Λ η θ) (hp : p ≠ 0) (ht : (p : ℂ) * t ∈ Λ.lattice)
    (h : x + t ∈ Λ.lattice) : term Λ θ p t x ≠ 0 := by
  have N := meromorphicNFOn_toMeromorphicNFOn (weierstrassThetaSqRaw Λ θ p t) Set.univ (Set.mem_univ x)
  refine N.meromorphicOrderAt_eq_zero_iff.1 ?_
  rw [meromorphicOrderAt_toMeromorphicNFOn (meromorphicOn_weierstrassThetaSqRaw hθ t) (Set.mem_univ x)]
  exact meromorphicOrderAt_raw_eq_zero hθ hp ht h

theorem term_eq_zero_at_torsion {t x : ℂ} (hθ : IsLatticeTheta Λ η θ) (hx : (p : ℂ) * x ∈ Λ.lattice)
    (h : x + t ∉ Λ.lattice) : term Λ θ p t x = 0 := by
  rw [term_eq_weierstrass_p_mul_theta_sq hθ h, (hθ.zero_iff _).2 hx]
  ring

theorem term_translate_by_torsion {t t' δ : ℂ} (hθ : IsLatticeTheta Λ η θ) (hp : p ≠ 0) (ht : (p : ℂ) * t ∈ Λ.lattice)
    (ht' : (p : ℂ) * t' ∈ Λ.lattice) (hδ : (p : ℂ) * δ ∈ Λ.lattice) (hTMul : t + δ - t' ∈ Λ.lattice)
    (w : ℂ) : term Λ θ p t (w + δ) =
      Complex.exp (η (p * δ) * (2 * (p * w) + p * δ)) * term Λ θ p t' w := by
  have hc := (differentiable_term_of_torsion hθ hp ht).continuous
  have hc' := (differentiable_term_of_torsion hθ hp ht').continuous
  refine congrFun (continuous_eq_of_eq_off_shifted_lattice (Λ := Λ) (u := fun w => term Λ θ p t (w + δ))
    (v := fun w => Complex.exp (η (p * δ) * (2 * (p * w) + p * δ)) * term Λ θ p t' w)
    (hc.comp (continuous_id.add continuous_const)) (by fun_prop) t' fun w hw => ?_) w
  have hw' : w + δ + t ∉ Λ.lattice := by
    intro hm
    apply hw
    have := sub_mem hm hTMul
    rwa [show w + δ + t - (t + δ - t') = w + t' by ring] at this
  rw [term_eq_weierstrass_p_mul_theta_sq hθ hw', term_eq_weierstrass_p_mul_theta_sq hθ hw]
  obtain ⟨s, hs⟩ := hθ.period _ hδ
  have hP : Λ.weierstrassP (w + δ + t) = Λ.weierstrassP (w + t') := by
    rw [show w + δ + t = w + t' + ((⟨t + δ - t', hTMul⟩ : Λ.lattice) : ℂ) by simp; ring,
      Λ.weierstrassP_add_coe]
  have hSqrtLe4 : ((s : ℤ) : ℂ) ^ 2 = 1 := by
    rcases Int.units_eq_one_or s with h | h <;> simp [h]
  rw [hP, show (p : ℂ) * (w + δ) = p * w + p * δ by ring, hs, mul_pow, mul_pow, hSqrtLe4,
    ← Complex.exp_nat_mul]
  push_cast
  ring_nf

theorem term_isSection {t : ℂ} (hθ : IsLatticeTheta Λ η θ) (hp : p ≠ 0) (ht : (p : ℂ) * t ∈ Λ.lattice) :
    IsThetaSection Λ η (p ^ 2) (term Λ θ p t) := by
  refine ⟨differentiable_term_of_torsion hθ hp ht, fun ω hω z => ?_⟩
  have hpOmega : (p : ℂ) * ω ∈ Λ.lattice := by
    simpa [zsmul_eq_mul] using Submodule.smul_mem Λ.lattice (p : ℤ) hω
  rw [term_translate_by_torsion hθ hp ht ht hpOmega (by simpa using hω) z]
  have hη : η (p * ω) = p * η ω := by
    rw [show (p : ℂ) * ω = (p : ℝ) • ω by simp [Complex.real_smul], map_smul, Complex.real_smul]
    simp
  rw [hη]
  push_cast
  ring_nf

def weightedThetaTermProductSum (Λ : PeriodPair) (θ : ℂ → ℂ) (p : ℕ) [NeZero p] (c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (z : Fin 2 → ℂ) : ℂ :=
  ∑ m, c m * (term Λ θ p (torsionLift Λ (m 0)) (z 0) * term Λ θ p (torsionLift Λ (m 1)) (z 1))

variable [NeZero p]

theorem torsionSectionSum_mem_regular (hθ : IsLatticeTheta Λ η θ) (c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) :
    weightedThetaTermProductSum Λ θ p c ∈ thetaProductSpace Λ η (p ^ 2) := by
  have e : weightedThetaTermProductSum Λ θ p c = ∑ m, c m • fun z : Fin 2 → ℂ =>
      term Λ θ p (torsionLift Λ (m 0)) (z 0) * term Λ θ p (torsionLift Λ (m 1)) (z 1) := by
    funext z; simp [weightedThetaTermProductSum, Finset.sum_apply]
  have hp := NeZero.ne p
  rw [e]
  exact Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨_, _, term_isSection hθ hp (p_mul_torsionPoint_mem_lattice hp _),
      term_isSection hθ hp (p_mul_torsionPoint_mem_lattice hp _), rfl⟩)

theorem term_neg_torsion_eq_zero_of_ne (hθ : IsLatticeTheta Λ η θ) {g g' : Fin 2 → ZMod p} (h : g ≠ g') :
    term Λ θ p (torsionLift Λ g) (-torsionLift Λ g') = 0 := by
  refine term_eq_zero_at_torsion hθ ?_ fun hm => h (torsionPoint_eq_of_sub_mem_lattice (Λ := Λ) ?_)
  · simpa [mul_neg] using neg_mem (p_mul_torsionPoint_mem_lattice (Λ := Λ) (NeZero.ne p) g')
  · rwa [neg_add_eq_sub] at hm

theorem term_neg_torsion_ne_zero (hθ : IsLatticeTheta Λ η θ) (g : Fin 2 → ZMod p) :
    term Λ θ p (torsionLift Λ g) (-torsionLift Λ g) ≠ 0 :=
  term_ne_zero_of_mem_lattice hθ (NeZero.ne p) (p_mul_torsionPoint_mem_lattice (NeZero.ne p) g)
    (by rw [neg_add_cancel]; exact zero_mem _)

theorem torsionSectionSum_ne_zero (hθ : IsLatticeTheta Λ η θ) {c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (hc : c ≠ 0) :
    weightedThetaTermProductSum Λ θ p c ≠ 0 := by
  obtain ⟨m', hm'⟩ := Function.ne_iff.1 hc
  intro hf
  have hVal2 : weightedThetaTermProductSum Λ θ p c ![-torsionLift Λ (m' 0), -torsionLift Λ (m' 1)] =
      c m' * (term Λ θ p (torsionLift Λ (m' 0)) (-torsionLift Λ (m' 0)) *
        term Λ θ p (torsionLift Λ (m' 1)) (-torsionLift Λ (m' 1))) := by
    rw [weightedThetaTermProductSum, Finset.sum_eq_single m']
    · rfl
    · intro m _ hm
      have : m 0 ≠ m' 0 ∨ m 1 ≠ m' 1 := by
        by_contra hcon
        push Not at hcon
        apply hm
        funext i
        fin_cases i
        exacts [hcon.1, hcon.2]
      rcases this with h | h
      · simp [term_neg_torsion_eq_zero_of_ne hθ h]
      · simp [term_neg_torsion_eq_zero_of_ne hθ h]
    · simp
  rw [hf] at hVal2
  exact mul_ne_zero hm' (mul_ne_zero (term_neg_torsion_ne_zero hθ _) (term_neg_torsion_ne_zero hθ _)) hVal2.symm

theorem torsionSectionSum_unit_translation (hθ : IsLatticeTheta Λ η θ) {A : AddSubgroup (Matrix (Fin 2) (Fin 2) (ZMod p))}
    {c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (hA : ∀ a ∈ A, ∀ m, c (m + a) = c m) :
    HasUnitTranslationFactors (torsionSubgroupLifts Λ A) (weightedThetaTermProductSum Λ θ p c) := by
  rintro γ ⟨a, ha, hγ⟩
  have hp := NeZero.ne p
  have hpGammaMem : ∀ i, (p : ℂ) * γ i ∈ Λ.lattice := fun i => by
    have := add_mem (Submodule.smul_mem Λ.lattice (p : ℤ) (hγ i)) (p_mul_torsionPoint_mem_lattice hp (a i))
    simpa [zsmul_eq_mul, mul_sub] using this
  have hshift : ∀ i g w, term Λ θ p (torsionLift Λ g) (w + γ i) =
      Complex.exp (η (p * γ i) * (2 * (p * w) + p * γ i)) * term Λ θ p (torsionLift Λ (g + a i)) w := by
    intro i g w
    refine term_translate_by_torsion hθ hp (p_mul_torsionPoint_mem_lattice hp _) (p_mul_torsionPoint_mem_lattice hp _) (hpGammaMem i) ?_ w
    have := add_mem (hγ i) (torsion_lift_add_sub_mem_lattice2 (Λ := Λ) g (a i))
    convert this using 1
    ring
  refine ⟨fun z => Complex.exp (η (p * γ 0) * (2 * (p * z 0) + p * γ 0)) *
    Complex.exp (η (p * γ 1) * (2 * (p * z 1) + p * γ 1)), ?_, fun z => ⟨mul_ne_zero (Complex.exp_ne_zero _)
      (Complex.exp_ne_zero _), ?_⟩⟩
  · show AnalyticOnNhd ℂ _ Set.univ
    intro x _
    have hc : ∀ i : Fin 2, AnalyticAt ℂ (fun z : Fin 2 → ℂ => z i) x := fun i =>
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) i).analyticAt x
    have he : ∀ i : Fin 2, AnalyticAt ℂ
        (fun z : Fin 2 → ℂ => Complex.exp (η (p * γ i) * (2 * (p * z i) + p * γ i))) x := fun i =>
      (analyticAt_const.mul ((analyticAt_const.mul (analyticAt_const.mul (hc i))).add analyticAt_const)).cexp
    exact (he 0).mul (he 1)
  · set φ : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ := fun m =>
      term Λ θ p (torsionLift Λ (m 0)) (z 0) * term Λ θ p (torsionLift Λ (m 1)) (z 1) with hφ
    have hsum : ∑ m, c m * φ (m + a) = ∑ m, c m * φ m := by
      calc _ = ∑ m, c (m + a) * φ (m + a) := Finset.sum_congr rfl fun m _ => by rw [hA a ha m]
        _ = _ := Equiv.sum_comp (Equiv.addRight a) (fun m => c m * φ m)
    have e : weightedThetaTermProductSum Λ θ p c z = ∑ m, c m * φ m := rfl
    rw [e, ← hsum, Finset.mul_sum, weightedThetaTermProductSum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Pi.add_apply, Pi.add_apply, hshift 0 (m 0), hshift 1 (m 1), hφ]
    show _ = _ * (c m * (term Λ θ p (torsionLift Λ (m 0 + a 0)) (z 0) *
      term Λ θ p (torsionLift Λ (m 1 + a 1)) (z 1)))
    ring

theorem torsionSectionSum_eq_product_mul_theta (hθ : IsLatticeTheta Λ η θ) (c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) {z : Fin 2 → ℂ}
    (hz : ∀ i (g : Fin 2 → ZMod p), z i + torsionLift Λ g ∉ Λ.lattice) :
    weightedThetaTermProductSum Λ θ p c z = weightedWeierstrassPProductSum Λ c z * (θ (p * z 0) ^ 2 * θ (p * z 1) ^ 2) := by
  rw [weightedThetaTermProductSum, weightedWeierstrassPProductSum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [term_eq_weierstrass_p_mul_theta_sq hθ (hz 0 _), term_eq_weierstrass_p_mul_theta_sq hθ (hz 1 _), Fin.prod_univ_two]
  ring

theorem torsionSectionSum_iteratedDeriv_zero (hθ : IsLatticeTheta Λ η θ) (hodd : p % 2 = 1) {c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ}
    {T : ℕ} (hInitial : ∀ v, ∀ k < T, torsionDirectionalDeriv Λ c v k = 0) (v : Fin 2 → ℂ) (k : ℕ) (hk : k < T) :
    iteratedDeriv k (fun t : ℂ => weightedThetaTermProductSum Λ θ p c (![Λ.ω₁ / 2, Λ.ω₂ / 2] + t • v)) 0 = 0 := by
  set h₀ : Fin 2 → ℂ := ![Λ.ω₁ / 2, Λ.ω₂ / 2] with hh₀
  have hCoordAnalytic : ∀ i, AnalyticAt ℂ (fun t : ℂ => (h₀ + t • v) i) 0 := fun i => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; fun_prop
  have hnot : ∀ i (g : Fin 2 → ZMod p), (h₀ + (0 : ℂ) • v) i + torsionLift Λ g ∉ Λ.lattice := by
    intro i g
    simpa [hh₀] using half_period_add_torsion_not_mem (Λ := Λ) hodd g i
  have hApproxDist : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ i (g : Fin 2 → ZMod p),
      (h₀ + t • v) i + torsionLift Λ g ∉ Λ.lattice := by
    simp only [eventually_all]
    intro i g
    have hc : Continuous fun t : ℂ => (h₀ + t • v) i + torsionLift Λ g := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; fun_prop
    exact hc.continuousAt.preimage_mem_nhds (Λ.isClosed_lattice.isOpen_compl.mem_nhds (hnot i g))
  set S : ℂ → ℂ := fun t => weightedWeierstrassPProductSum Λ c (h₀ + t • v) with hSDef
  set Θ : ℂ → ℂ := fun t => θ (p * (h₀ + t • v) 0) ^ 2 * θ (p * (h₀ + t • v) 1) ^ 2 with hThetaDef2
  have heq : (fun t : ℂ => weightedThetaTermProductSum Λ θ p c (h₀ + t • v)) =ᶠ[𝓝 0] S * Θ := by
    filter_upwards [hApproxDist] with t ht
    exact torsionSectionSum_eq_product_mul_theta hθ c ht
  have hP : ∀ i (g : Fin 2 → ZMod p),
      AnalyticAt ℂ (fun t : ℂ => Λ.weierstrassP ((h₀ + t • v) i + torsionLift Λ g)) 0 := fun i g =>
    (Λ.analyticOnNhd_weierstrassP _ (hnot i g)).comp (f := fun t : ℂ => (h₀ + t • v) i + torsionLift Λ g)
      ((hCoordAnalytic i).add analyticAt_const)
  have hS : AnalyticAt ℂ S 0 :=
    Finset.analyticAt_fun_sum _ fun m _ =>
      analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => hP i (m i))
  have hT : ∀ i, AnalyticAt ℂ (fun t : ℂ => θ (p * (h₀ + t • v) i)) 0 := fun i =>
    (hθ.differentiable.analyticAt _).comp (analyticAt_const.mul (hCoordAnalytic i))
  have hΘ : AnalyticAt ℂ Θ 0 := ((hT 0).pow 2).mul ((hT 1).pow 2)
  have hValEq : (T : ℕ∞) ≤ analyticOrderAt S 0 :=
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hS).2 fun i hi => hInitial v i hi
  have hOrderBound4 : (T : ℕ∞) ≤ analyticOrderAt (S * Θ) 0 := by
    rw [analyticOrderAt_mul hS hΘ]
    exact hValEq.trans le_self_add
  rw [Filter.EventuallyEq.iteratedDeriv_eq k heq]
  exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hS.mul hΘ)).1 hOrderBound4 k hk

end ArithmeticResults.EllipticTorsionTheory.TorsionSectionConstruction

namespace ArithmeticResults.EllipticTorsionTheory
open TorsionSectionConstruction

theorem torsion_section_construction_holds : TorsionSectionConstruction := by
  intro Λ η θ hθ p _ A c T hp hc hA hInitial
  have hodd : p % 2 = 1 := Nat.odd_iff.1 ((Fact.out : p.Prime).odd_of_ne_two (by omega))
  exact ⟨weightedThetaTermProductSum Λ θ p c, torsionSectionSum_mem_regular hθ c, torsionSectionSum_ne_zero hθ hc,
      torsionSectionSum_unit_translation hθ hA,
    fun v k hk => torsionSectionSum_iteratedDeriv_zero hθ hodd hInitial v k hk⟩

end ArithmeticResults.EllipticTorsionTheory
