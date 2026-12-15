/- Reading edition
Defines pointwise fixing groups and residue congruences, establishes finite restriction
and fixed field results, and formulates a p-adic norm descent statement for inertia
invariants.
-/

import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.Valuation.Integral

namespace ArithBounds.Embedding6

section Jacobian
variable {Ω : Type} [Field Ω]

def pointwiseFixingSubgroup (S : Set Ω) : Subgroup (RingAut Ω) where
  carrier := {g | ∀ z ∈ S, g z = z}
  one_mem' _ _ := rfl
  mul_mem' {a b} ha hb z hz := by
    show a (b z) = z
    rw [hb z hz, ha z hz]
  inv_mem' {a} ha z hz := by
    show a.symm z = z
    rw [RingEquiv.symm_apply_eq, ha z hz]

end Jacobian

abbrev RationalAlgebraicClosure := AlgebraicClosure ℚ

abbrev AlgebraicIntermediateField := IntermediateField ℚ RationalAlgebraicClosure

noncomputable abbrev absoluteFixingGroup (k : AlgebraicIntermediateField) := pointwiseFixingSubgroup (k : Set RationalAlgebraicClosure)

def IsResiduePowerAction {p : ℕ} [Fact p.Prime] (e : RationalAlgebraicClosure →+* PadicAlgCl p) (q : ℕ)
    (g : RingAut RationalAlgebraicClosure) : Prop :=
  ∀ z, ‖e z‖ ≤ 1 → ‖e (g z - z ^ q)‖ < 1

def IsInertiaAboveBound (m : ℕ) (g : RingAut RationalAlgebraicClosure) : Prop :=
  ∃ (p : ℕ) (_ : Fact p.Prime) (e : RationalAlgebraicClosure →+* PadicAlgCl p), m < p ∧ IsResiduePowerAction e 1 g

def ContainsFiniteSetFixer {k : AlgebraicIntermediateField} (N : Subgroup (absoluteFixingGroup k)) : Prop :=
  ∃ S : Finset RationalAlgebraicClosure, ∀ g : absoluteFixingGroup k, (∀ z ∈ S, g.1 z = z) → g ∈ N

end ArithBounds.Embedding6

namespace ArithBounds.Embedding6

section KernelLocalData
variable (k : Type) [Field k] (p : ℕ) [Fact p.Prime]

def HasIntegralPadicNormExponents : Prop :=
  ∀ (ι : k →+* PadicAlgCl p) (z : k), z ≠ 0 → ∃ m : ℤ, ‖ι z‖ = (p : ℝ) ^ m

end KernelLocalData

end ArithBounds.Embedding6

namespace ArithBounds.Embedding6

open Filter

theorem norm_le_one_of_is_integral2 {F : Type*} [NormedField F] [IsUltrametricDist F] {x : F}
    (hx : IsIntegral ℤ x) : ‖x‖ ≤ 1 := by
  have := (Valuation.integer.integers (NormedField.valuation (K := F))).mem_of_integral
    (hx.tower_top)
  exact_mod_cast (Valuation.mem_integer_iff _ _).1 this

theorem padic_norm_int_eq_one_of_lt (p : ℕ) [hp : Fact p.Prime] {d : ℤ} (h0 : d ≠ 0)
    (h : d.natAbs < p) :
    ‖(d : PadicAlgCl p)‖ = 1 := by
  rw [← map_intCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap',
    Padic.norm_intCast_eq_one_iff, Int.isCoprime_iff_gcd_eq_one]
  exact ((Nat.Prime.coprime_iff_not_dvd hp.out).2
    (Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.2 h0) h)).symm

theorem eventually_padic_norm_le_one {M : Type} [Field M] [NumberField M] (z : M) :
    ∀ᶠ m in atTop, ∀ (q : ℕ) [Fact q.Prime], m < q → ∀ ι : M →+* PadicAlgCl q, ‖ι z‖ ≤ 1 := by
  have hz : IsAlgebraic ℤ z :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ M).2 (Algebra.IsAlgebraic.isAlgebraic z)
  obtain ⟨d, hd, hi⟩ := hz.exists_integral_multiple
  filter_upwards [eventually_ge_atTop d.natAbs] with m hm q _ hq ι
  have := norm_le_one_of_is_integral2 (hi.map ι.toIntAlgHom)
  rw [map_zsmul, zsmul_eq_mul, norm_mul, padic_norm_int_eq_one_of_lt q hd (by
    omega), one_mul] at this
  exact this

end ArithBounds.Embedding6

namespace ArithBounds.Embedding6

variable {p : ℕ} [Fact p.Prime]

instance instRationalIsAlgClosure : IsAlgClosure ℚ RationalAlgebraicClosure := by
  convert AlgebraicClosure.instIsAlgClosure ℚ
  all_goals first | rfl | exact Subsingleton.elim _ _

instance instRationalIsGalois : IsGalois ℚ RationalAlgebraicClosure := IsAlgClosure.isGalois ℚ RationalAlgebraicClosure

noncomputable def ringAutToRationalAlgAut : RingAut RationalAlgebraicClosure →* (RationalAlgebraicClosure ≃ₐ[ℚ] RationalAlgebraicClosure) where
  toFun g := { g with commutes' := fun q => by simp }
  map_one' := rfl
  map_mul' _ _ := rfl

theorem exists_finite_stable_field_restriction (S : Finset RationalAlgebraicClosure) :
    ∃ (L : AlgebraicIntermediateField) (_ : FiniteDimensional ℚ L)
    (r : RingAut RationalAlgebraicClosure →* (L ≃ₐ[ℚ] L)), (∀ a ∈ S, a ∈ L) ∧ ∀ g (y : L),
      (r g y : RationalAlgebraicClosure) = g y := by
  let L := FiniteGaloisIntermediateField.adjoin ℚ (S : Set RationalAlgebraicClosure)
  have : Normal ℚ L.toIntermediateField := L.isGalois.to_normal
  exact ⟨L.toIntermediateField, inferInstance,
    (AlgEquiv.restrictNormalHom L).comp ringAutToRationalAlgAut,
    fun a ha => FiniteGaloisIntermediateField.subset_adjoin ℚ (S : Set RationalAlgebraicClosure) ha,
    fun g y => AlgEquiv.restrictNormalHom_apply _ _ y⟩

theorem exists_nonzero_pow_fixes_finset (S : Finset RationalAlgebraicClosure) (g : RingAut RationalAlgebraicClosure) :
    ∃ n ≠ 0, ∀ a ∈ S, (g ^ n) a = a := by
  obtain ⟨L, _, r, hS, hr⟩ := exists_finite_stable_field_restriction S
  refine ⟨Nat.card (L ≃ₐ[ℚ] L), Nat.card_pos.ne', fun a ha => ?_⟩
  have := hr (g ^ Nat.card (L ≃ₐ[ℚ] L)) ⟨a, hS a ha⟩
  rw [map_pow, pow_card_eq_one'] at this
  exact this.symm

end ArithBounds.Embedding6

namespace ArithBounds.Embedding6

open NumberField Module IntermediateField

noncomputable def fixingGroupToRationalAlgAut (k : AlgebraicIntermediateField) :
    absoluteFixingGroup k →* (RationalAlgebraicClosure ≃ₐ[ℚ] RationalAlgebraicClosure) where
  toFun g := { g.1 with commutes' := fun q => by simp }
  map_one' := rfl
  map_mul' _ _ := rfl

theorem fixing_group_to_alg_aut_injective (k : AlgebraicIntermediateField) :
    Function.Injective (fixingGroupToRationalAlgAut k) := fun _ _ h =>
  Subtype.ext (RingEquiv.ext fun z => DFunLike.congr_fun h z)

theorem range_fixing_group_to_alg_aut (k : AlgebraicIntermediateField) :
    (fixingGroupToRationalAlgAut k).range = k.fixingSubgroup := by
  ext f
  rw [IntermediateField.mem_fixingSubgroup_iff]
  exact ⟨fun ⟨g, hg⟩ x hx => hg ▸ g.2 x hx, fun h => ⟨⟨f.toRingEquiv, h⟩, rfl⟩⟩

theorem fixing_subgroup_fixed_field_of_open {k : AlgebraicIntermediateField} [NumberField k]
    {N : Subgroup (absoluteFixingGroup k)} (hN : ContainsFiniteSetFixer N) :
    (fixedField (N.map (fixingGroupToRationalAlgAut k))).fixingSubgroup = N.map
      (fixingGroupToRationalAlgAut k) := by
  have : IsAlgClosure ℚ RationalAlgebraicClosure := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ RationalAlgebraicClosure := IsAlgClosure.isGalois ℚ RationalAlgebraicClosure
  obtain ⟨S, hS⟩ := hN
  have : FiniteDimensional ℚ (adjoin ℚ (S : Set RationalAlgebraicClosure)) :=
    finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have h1 : (k ⊔ adjoin ℚ (S : Set RationalAlgebraicClosure)).fixingSubgroup ≤ N.map (fixingGroupToRationalAlgAut k) := by
    intro f hf
    rw [IntermediateField.mem_fixingSubgroup_iff] at hf
    exact ⟨⟨f.toRingEquiv, fun x hx => hf x (le_sup_left (a := k) hx)⟩,
      hS _ fun z hz => hf z (le_sup_right (a := k) (subset_adjoin ℚ _ hz)), rfl⟩
  exact InfiniteGalois.fixingSubgroup_fixedField ⟨N.map (fixingGroupToRationalAlgAut k),
    Subgroup.isClosed_of_isOpen _
    (Subgroup.isOpen_mono h1 (IntermediateField.fixingSubgroup_isOpen _))⟩

end ArithBounds.Embedding6

namespace ArithBounds.Embedding6

def InertiaFixedNormDescent2 : Prop :=
  ∀ (k : AlgebraicIntermediateField) [NumberField k] (p : ℕ) [Fact p.Prime] (e : RationalAlgebraicClosure →+* PadicAlgCl p)
    (z : RationalAlgebraicClosure),
    (∀ g : absoluteFixingGroup k, IsResiduePowerAction e 1 g.1 → g.1 z = z) → ∃ w : k, ‖e z‖ = ‖e w‖

end ArithBounds.Embedding6

namespace ArithBounds.Embedding6

open NumberField Module IntermediateField

theorem normal_closure_finrank_le_self_pow (k : Type) [Field k] [NumberField k] :
    finrank ℚ (normalClosure ℚ k RationalAlgebraicClosure) ≤ finrank ℚ k ^ finrank ℚ k := by
  classical
  have key : ∀ s : Finset (k →ₐ[ℚ] RationalAlgebraicClosure),
      finrank ℚ (⨆ f ∈ s, f.fieldRange : AlgebraicIntermediateField) ≤ finrank ℚ k ^ s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [show (⨆ f ∈ (∅ : Finset (k →ₐ[ℚ] RationalAlgebraicClosure)), f.fieldRange : AlgebraicIntermediateField) = ⊥ by simp]
      simp
    | insert f s hf ih =>
      rw [Finset.iSup_insert, Finset.card_insert_of_notMem hf, pow_succ']
      refine (finrank_sup_le _ _).trans (Nat.mul_le_mul (le_of_eq ?_) ih)
      exact (AlgEquiv.ofInjectiveField f).toLinearEquiv.finrank_eq.symm
  have := key Finset.univ
  rw [Finset.card_univ, AlgHom.card] at this
  rwa [show normalClosure ℚ k RationalAlgebraicClosure = ⨆ f ∈ (Finset.univ : Finset (k →ₐ[ℚ] RationalAlgebraicClosure)),
    f.fieldRange by
    simp [normalClosure_def]]

end ArithBounds.Embedding6

namespace ArithBounds.Embedding6

open Filter

theorem mem_of_fixed_by_absolute_fixing_group (k : AlgebraicIntermediateField) {z : RationalAlgebraicClosure} (h : ∀ g : absoluteFixingGroup k,
    g.1 z = z) : z ∈ k := by
  have : IsAlgClosure ℚ RationalAlgebraicClosure := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ RationalAlgebraicClosure := IsAlgClosure.isGalois ℚ RationalAlgebraicClosure
  rw [← InfiniteGalois.fixedField_fixingSubgroup k, IntermediateField.mem_fixedField_iff]
  intro f hf
  exact h ⟨f.toRingEquiv, (IntermediateField.mem_fixingSubgroup_iff _ _).1 hf⟩

end ArithBounds.Embedding6
