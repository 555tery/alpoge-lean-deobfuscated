/- Reading edition
Defines single and double shear updates of coordinate families modulo prime powers and
shows they preserve nondegeneracy. Under tail-sum dominance conditions on weights,
combinations are unchanged by these shears or by unimodular row operations.
-/

module

public import P.Auxiliary.P.PrimePowerFiltrationCombinationLaws

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.ElementaryShear
open MetricCone PrimeCoordinates Function

variable {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ}

section Uniform2
variable {R : Type} [CommRing R] [Fintype R] {E : σ → SampleDomain → R}

theorem nondegenerate_update_unimodular (hE : Uniform2 fun ω δ => E δ ω) (hNonzero : α ≠ γ) {β : R} (hβ : IsUnit β) (χ : R) :
    Uniform2 fun ω δ => update E α (fun ω => β * E α ω + χ * E γ ω) δ ω := by
  obtain ⟨β, rfl⟩ := hβ
  let e : (σ → R) ≃ (σ → R) :=
    { toFun := fun x => update x α (β * x α + χ * x γ)
      invFun := fun y => update y α (↑β⁻¹ * (y α - χ * y γ))
      left_inv := fun x => by simp [update_of_ne hNonzero.symm]
      right_inv := fun y => by simp [update_of_ne hNonzero.symm] }
  convert hE.comp (uniform_fibers_equiv e) using 1
  funext ω δ
  exact apply_update (fun _ (Z : SampleDomain → R) => Z ω) E α _ δ

theorem nondegenerate_fin_two_iff_pair (hE : Uniform2 fun ω δ => E δ ω) (hNonzero : α ≠ γ) : Uniform2 fun ω => (E α ω, E γ ω) :=
  hE.comp (uniform_fibers_surjective_add_hom ((Pi.evalAddMonoidHom (fun _ => R) α).prod (Pi.evalAddMonoidHom (fun _ => R) γ))
    fun x => ⟨update (fun _ => x.2) α x.1, by simp [update_of_ne hNonzero.symm]⟩)
end Uniform2

section PrimePowers2
variable {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ}

theorem nonempty_lift_int {β χ : ZMod (p ^ n)} {s : ZMod p} (h : s * reduceModPrime β = reduceModPrime χ) :
    ∃ χ' : ZMod (p ^ n), χ = β * s.val + p * χ' := by
  have cast : ((β.val * s.val : ℤ) : ZMod p) = ((χ.val : ℤ) : ZMod p) := by
    rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val, mul_comm]
    exact h
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 cast
  refine ⟨k, ?_⟩
  have := congrArg (Int.cast : ℤ → ZMod (p ^ n)) hk
  push_cast at this
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at this
  linear_combination this

theorem exists_digit_decomp_one (χ : ZMod (p ^ n)) : ∃ χ' : ZMod (p ^ n), χ = 1 * (reduceModPrime χ).val + p * χ' := by
  refine ⟨(χ.val / p : ℕ), ?_⟩
  rw [reduceModPrime, ZMod.val_natCast, one_mul, ← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div, ZMod.natCast_zmod_val]

theorem is_unit_val_sub_of_ne {s t : ZMod p} (h : s ≠ t) : IsUnit ((t.val : ZMod (p ^ n)) - s.val) := by
  have prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 Fact.out
  have hPNotDvdSub : ¬ (p : ℤ) ∣ t.val - s.val := fun d => h (by
    simpa using (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 d)
  have := (ZMod.coe_int_isUnit_iff_isCoprime ((t.val : ℤ) - s.val) (p ^ n)).2 (by
    rw [Nat.cast_pow]
    exact (prime.irreducible.coprime_iff_not_dvd.2 hPNotDvdSub).pow_left)
  simpa using this
end PrimePowers2

variable {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ} {E : σ → SampleDomain → ZMod (p ^ n)}

def shearValue (E : σ → SampleDomain → ZMod (p ^ n)) (α γ : σ) (s : ZMod p) (ω : SampleDomain) : ZMod (p ^ n) := E α ω + s.val * E γ ω
def joinedRays (E : σ → SampleDomain → ZMod (p ^ n)) (α γ : σ) (s : ZMod p) : σ → SampleDomain → ZMod (p ^ n) :=
  update E α (shearValue E α γ s)
def doubleShear (E : σ → SampleDomain → ZMod (p ^ n)) (α γ : σ) (s t : ZMod p) : σ → SampleDomain → ZMod (p ^ n) :=
  update (joinedRays E α γ s) γ (shearValue E α γ t)

section Algebra
omit [Fintype σ] [Fact p.Prime] [NeZero p]

theorem shear_eq_update_one_mul (s : ZMod p) : joinedRays E α γ s = update E α fun ω => 1 * E α ω + s.val * E γ ω := by
  simp only [one_mul]
  rfl

theorem double_shear_eq_update (hNonzero : α ≠ γ) (s t : ZMod p) : doubleShear E α γ s t = update (joinedRays E α γ s) γ
    fun ω => ((t.val : ZMod (p ^ n)) - s.val) * joinedRays E α γ s γ ω + 1 * joinedRays E α γ s α ω := by
  rw [doubleShear]
  congr 1
  funext ω
  simp only [joinedRays, shearValue, update_self, update_of_ne hNonzero.symm]
  ring

theorem double_shear_swap (hNonzero : α ≠ γ) (s t : ZMod p) : doubleShear E α γ t s ∘ Equiv.swap α γ = doubleShear E α γ s t := by
  funext δ
  rcases eq_or_ne δ α with rfl | hα
  · simp [doubleShear, joinedRays, update_of_ne hNonzero]
  rcases eq_or_ne δ γ with rfl | hγ
  · simp [doubleShear, joinedRays, update_of_ne hNonzero]
  · simp [doubleShear, joinedRays, Equiv.swap_apply_of_ne_of_ne hα hγ, update_of_ne hα, update_of_ne hγ]
end Algebra

variable (hE : Uniform2 fun ω δ => E δ ω) (hNonzero : α ≠ γ)
include hE hNonzero

omit [Fact p.Prime] in
theorem nondegenerate_shear (s : ZMod p) : Uniform2 fun ω δ => joinedRays E α γ s δ ω :=
  shear_eq_update_one_mul (E := E) s ▸ nondegenerate_update_unimodular hE hNonzero isUnit_one _

theorem nondegenerate_double_shear {s t : ZMod p} (h : s ≠ t) : Uniform2 fun ω δ => doubleShear E α γ s t δ ω :=
  double_shear_eq_update (E := E) hNonzero s t ▸ nondegenerate_update_unimodular (nondegenerate_shear hE
      hNonzero s) hNonzero.symm (is_unit_val_sub_of_ne h) _

variable {W : PrimeCoordinates.ResidueClosureModel p} {η : ℝ} {Λ : Finset ℝ} (𝒥 :
    PrimeCoordinates.CombinationSystem W n η Λ) {w : σ × Λ × Fin n → ℝ≥0}

theorem comb_update_of_tail_le {β : ZMod (p ^ n)} (hβ : IsUnit β) (χ : ZMod (p ^ n))
    (h : ∀ l m, level2 (fun j => w (α, l, j)) m ≤ level2 (fun j => w (γ, l, j)) m) :
    𝒥.comb (update E α fun ω => β * E α ω + χ * E γ ω) w = 𝒥.comb E w := by
  obtain ⟨β, rfl⟩ := hβ
  simpa using 𝒥.shearMatrix E w α γ β χ 0 hNonzero hE h

theorem comb_update_eq_shear_of_shifted_tail_le {β χ χ' : ZMod (p ^ n)} (hβ : IsUnit β) {s : ZMod p} (hs : χ = β * s.val + p * χ')
    (h : ∀ l m, level2 (fun j => w (α, l, j)) (m + 1) ≤ level2 (fun j => w (γ, l, j)) m) :
    𝒥.comb (update E α fun ω => β * E α ω + χ * E γ ω) w = 𝒥.comb (joinedRays E α γ s) w := by
  obtain ⟨β, rfl⟩ := hβ
  rw [← 𝒥.shearMatrix (joinedRays E α γ s) w α γ β χ' 1 hNonzero (nondegenerate_shear hE hNonzero s) h, joinedRays, update_idem]
  congr 2
  funext ω
  simp only [hs, shearValue, update_self, update_of_ne hNonzero.symm, Fin.val_one, pow_one]
  ring

theorem comb_shear_of_tail_le (s : ZMod p) (h : ∀ l m, level2 (fun j => w (α, l, j)) m ≤ level2 (fun j => w (γ, l, j)) m) :
    𝒥.comb (joinedRays E α γ s) w = 𝒥.comb E w := by
  rw [shear_eq_update_one_mul, comb_update_of_tail_le hE hNonzero 𝒥 isUnit_one _ h]

theorem comb_shear_eq_double_of_tail_ge {s t : ZMod p} (hst : s ≠ t)
    (h : ∀ l m, level2 (fun j => w (γ, l, j)) m ≤ level2 (fun j => w (α, l, j)) m) :
    𝒥.comb (joinedRays E α γ s) w = 𝒥.comb (doubleShear E α γ s t) w := by
  rw [double_shear_eq_update hNonzero, comb_update_of_tail_le (nondegenerate_shear hE hNonzero s) hNonzero.symm 𝒥
      (is_unit_val_sub_of_ne hst) _ h]

theorem comb_shear_eq_double_swap {s t : ZMod p} (hst : s ≠ t)
    (h : ∀ l m, level2 (fun j => w (γ, l, j)) m ≤ level2 (fun j => w (α, l, j)) m) :
    𝒥.comb (joinedRays E α γ t) w = 𝒥.comb (doubleShear E α γ s t) fun q => w (Equiv.swap α γ q.1, q.2) := by
  rw [comb_shear_eq_double_of_tail_ge hE hNonzero 𝒥 hst.symm h, ← double_shear_swap hNonzero s t]
  exact 𝒥.sub _ (Equiv.swap α γ).toEmbedding w (nondegenerate_double_shear hE hNonzero hst.symm) fun q hq =>
    absurd ((Equiv.swap α γ).surjective q.1) hq

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.ElementaryShear
