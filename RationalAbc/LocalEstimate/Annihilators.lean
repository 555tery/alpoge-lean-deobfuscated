import Mathlib.LinearAlgebra.Dual.Lemmas
import RationalAbc.LocalEstimate.TranslationWeights

/-!
# Finite spaces and their annihilators

Each exponent of a monomial of weight at most N is bounded by N divided
by the weight of that coordinate. This gives finite dimensionality after
truncation. Passing from the dual back to polynomial subspaces reverses
inclusions and exchanges sums and intersections.
-/

open MvPolynomial
open RationalAbcReading.Auxiliary RationalAbcReading.Certificates
open RationalAbcReading.WeightedCount.Support RationalAbcReading.WeightedPoint

noncomputable section

namespace RationalAbcReading.LocalEstimate

section Spaces
variable (p : ℕ) {ι : Type} (dep : ι → ℕ) (K : Type) [CommRing K]

-- Project 11 · P.M36453 · lines 51–54
abbrev TruncatedDual (T : ℝ) : Type := Module.Dual K (truncatedSpace p dep K T)

def truncatedAnnihilator (T : ℝ) (N : Submodule K (WittCoordinatePolynomial K dep)) :
    Submodule K (TruncatedDual p dep K T) :=
  (N.comap (truncatedSpace p dep K T).subtype).dualAnnihilator

end Spaces

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}

-- Project 11 · P.M28137 · lines 73–85
theorem finite_bounded_indices [Finite ι] (γ : ℝ) : {a : WittMultiIndex dep | indexWeight p 1 a ≤ γ}.Finite := by
  classical
  let b : WittMultiIndex dep := Finsupp.equivFunOnFinite.symm fun v => ⌈γ / coordWeight p v⌉₊
  refine (Set.finite_Iic b).subset fun a ha v => ?_
  have hsplit : indexWeight p 1 a = indexWeight p 1 (a.erase v) + indexWeight p 1 (Finsupp.single v (a v)) := by
    rw [← indexWeight_add, Finsupp.erase_add_single]
  have hErase : 0 ≤ indexWeight p 1 (a.erase v) := indexWeight_nonneg (fun _ => zero_le_one) _
  have hv : (a v : ℝ) * coordWeight p v ≤ γ := by
    have ha' : indexWeight p 1 a ≤ γ := ha
    rw [hsplit, indexWeight_single, Pi.one_apply, one_mul] at ha'
    linarith
  have hceil : (a v : ℝ) ≤ (⌈γ / coordWeight p v⌉₊ : ℕ) := ((le_div_iff₀ (coordWeight_pos v)).2 hv).trans (Nat.le_ceil _)
  exact_mod_cast hceil

-- Project 11 · P.M28137 · lines 354–409 · adapted
-- Omit the unused finiteness and prime hypotheses from the elementary identities.
section Field
variable {K : Type} [Field K] [Finite ι] {N : ℝ}

theorem finite_truncatedSpace (N : ℝ) : Module.Finite K (truncatedSpace p dep K N) := by
  have hfin : {a : WittMultiIndex dep | indexWeight p 1 a < N}.Finite :=
    (finite_bounded_indices (p := p) N).subset fun a (ha : indexWeight p 1 a < N) => ha.le
  have := hfin.to_subtype
  exact Module.Finite.of_basis (basisRestrictSupport K {a : WittMultiIndex dep | indexWeight p 1 a < N})

instance (N : ℝ) : Module.Finite K (truncatedSpace p dep K N) := finite_truncatedSpace N

variable (p dep K) in
def truncatedCoannihilator (N : ℝ) (b : Submodule K (TruncatedDual p dep K N)) :
    Submodule K (WittCoordinatePolynomial K dep) :=
  b.dualCoannihilator.map (truncatedSpace p dep K N).subtype

omit [Fact p.Prime] [Finite ι] in
theorem truncatedCoannihilator_annihilator (M : Submodule K (WittCoordinatePolynomial K dep)) :
    truncatedCoannihilator p dep K N (truncatedAnnihilator p dep K N M) = M ⊓ truncatedSpace p dep K N := by
  rw [truncatedCoannihilator, truncatedAnnihilator, Subspace.dualAnnihilator_dualCoannihilator_eq, Submodule.map_comap_subtype, inf_comm]

omit [Fact p.Prime] [Finite ι] in
theorem truncatedCoannihilator_sup (a b : Submodule K (TruncatedDual p dep K N)) :
    truncatedCoannihilator p dep K N (a ⊔ b) = truncatedCoannihilator p dep K N a ⊓ truncatedCoannihilator p dep K N b := by
  rw [truncatedCoannihilator, Submodule.dualCoannihilator_sup_eq, Submodule.map_inf _ (truncatedSpace p dep K N).injective_subtype]
  rfl

omit [Fact p.Prime] [Finite ι] in
private theorem dualCoannihilator_inf {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]
    (a b : Submodule K (Module.Dual K V)) :
    (a ⊓ b).dualCoannihilator = a.dualCoannihilator ⊔ b.dualCoannihilator := by
  rw [← Subspace.dualAnnihilator_inj, Submodule.dualAnnihilator_sup_eq]
  simp only [Subspace.dualCoannihilator_dualAnnihilator_eq]

theorem truncatedCoannihilator_inf (a b : Submodule K (TruncatedDual p dep K N)) :
    truncatedCoannihilator p dep K N (a ⊓ b) = truncatedCoannihilator p dep K N a ⊔ truncatedCoannihilator p dep K N b := by
  rw [truncatedCoannihilator, dualCoannihilator_inf, Submodule.map_sup]
  rfl

theorem le_iff_truncatedCoannihilator_le {a b : Submodule K (TruncatedDual p dep K N)} :
    a ≤ b ↔ truncatedCoannihilator p dep K N b ≤ truncatedCoannihilator p dep K N a := by
  rw [truncatedCoannihilator, truncatedCoannihilator, Submodule.map_le_map_iff_of_injective (truncatedSpace p dep K N).injective_subtype,
    ← Subspace.dualAnnihilator_le_dualAnnihilator_iff (W := a.dualCoannihilator), Subspace.dualCoannihilator_dualAnnihilator_eq,
    Subspace.dualCoannihilator_dualAnnihilator_eq]

private theorem finite_truncatedCoannihilator (b : Submodule K (TruncatedDual p dep K N)) :
    Module.Finite K (truncatedCoannihilator p dep K N b) :=
  Module.Finite.map _ _

private theorem finrank_add_truncatedCoannihilator (b : Submodule K (TruncatedDual p dep K N)) :
    Module.finrank K b + Module.finrank K (truncatedCoannihilator p dep K N b) = Module.finrank K (truncatedSpace p dep K N) := by
  rw [truncatedCoannihilator, Submodule.finrank_map_subtype_eq, Subspace.finrank_add_finrank_dualCoannihilator_eq]

theorem finrank_le_gain {a b : Submodule K (TruncatedDual p dep K N)}
    {M : Submodule K (WittCoordinatePolynomial K dep)} (hb : M ≤ truncatedCoannihilator p dep K N b)
    (ha : Disjoint M (truncatedCoannihilator p dep K N a)) :
    Module.finrank K M + Module.finrank K b ≤ Module.finrank K ↥(a ⊔ b) := by
  have := finite_truncatedCoannihilator b
  have := finite_truncatedCoannihilator (a ⊔ b)
  have : Module.Finite K M := Submodule.finiteDimensional_of_le hb
  have hle : M ⊔ truncatedCoannihilator p dep K N (a ⊔ b) ≤ truncatedCoannihilator p dep K N b :=
    sup_le hb (le_iff_truncatedCoannihilator_le.1 le_sup_right)
  have hdis : M ⊓ truncatedCoannihilator p dep K N (a ⊔ b) = ⊥ :=
    (ha.mono_right (le_iff_truncatedCoannihilator_le.1 le_sup_left)).eq_bot
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq M (truncatedCoannihilator p dep K N (a ⊔ b))
  rw [hdis, finrank_bot, add_zero] at h1
  have h2 := Submodule.finrank_mono hle
  have h3 := finrank_add_truncatedCoannihilator b
  have h4 := finrank_add_truncatedCoannihilator (a ⊔ b)
  omega

end Field

end RationalAbcReading.LocalEstimate
