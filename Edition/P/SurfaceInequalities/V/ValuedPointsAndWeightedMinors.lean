/- Reading edition
Defines points as fields with maps and absolute values, the filter where those maps are
eventually ring homomorphisms, weighted maximal minor suprema, and algebraic, ratio and
log-ratio definability predicates.
-/

import P.SurfaceInequalities.E.EventualFieldHomomorphisms

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.HasDefinableGraph

open Filter
open scoped NNReal

def valuationToAbsoluteValue {k : Type} [Field k] (β : Valuation k ℝ≥0) : AbsoluteValue k ℝ where
  toFun a := β a
  map_mul' a b := by simp
  nonneg' a := NNReal.coe_nonneg _
  eq_zero' a := by simp
  add_le' a b := by
    have h : β (a + b) ≤ β a + β b := (β.map_add a b).trans (max_le le_self_add le_add_self)
    exact_mod_cast h

theorem mollify_apply {k : Type} [Field k] (β : Valuation k ℝ≥0) : ⇑(valuationToAbsoluteValue β) = fun a => (β a : ℝ) := rfl

theorem mollify_isNonarchimedean {k : Type} [Field k] (β : Valuation k ℝ≥0) : IsNonarchimedean (valuationToAbsoluteValue β) := fun a b => by
  have h := β.map_add a b
  simp only [mollify_apply]
  exact_mod_cast h

section Mat

variable {k J : Type} [Field k] {r : ℕ} (v : k → ℝ) (A : Matrix (Fin r) J k) (ω : J → ℝ)

def norm2 (a : Fin r → k) : ℝ := ⨆ j, v (∑ i, a i * A i j) * ω j

def top : ℝ := ⨆ p : Fin r × J, v (A p.1 p.2) * ω p.2

def weightedMaxMinor : ℝ := ⨆ σ : Fin r → J, v (A.submatrix id σ).det * ∏ j, ω (σ j)

def distortionFactor : ℝ := max 1 (top v A ω) ^ r * max 1 (weightedMaxMinor v A ω)⁻¹

def weightedCramerRatio (p : Fin r → k) : ℝ := (⨆ x : (Fin r → J) × Fin r,
  v ((A.submatrix id x.1).updateCol x.2 p).det * ∏ j ∈ Finset.univ.erase x.2, ω (x.1 j)) / weightedMaxMinor v A ω

end Mat

structure ValuedPoint (K : Type) : Type 1 where
  k : Type
  [field : Field k]
  φ : K → k
  v : AbsoluteValue k ℝ

attribute [instance] ValuedPoint.field

variable {K : Type} [Field K]

variable (K) in
def gen : Filter (ValuedPoint K) := ⨅ p : K × K,
  Filter.principal {τ | τ.φ (p.1 + p.2) = τ.φ p.1 + τ.φ p.2 ∧ τ.φ (p.1 * p.2) = τ.φ p.1 * τ.φ p.2 ∧ τ.φ 1 = 1}

theorem gen_eventuallyRingHom : EventuallyRingHom2 (gen K) fun τ : ValuedPoint K => τ.φ :=
  ⟨fun a b => mem_iInf_of_mem (a, b) fun _ h => h.1, fun a b => mem_iInf_of_mem (a, b) fun _ h => h.2.1,
    mem_iInf_of_mem (0, 0) fun _ h => h.2.2⟩

theorem eventually_of_eventuallyRingHom {I k : Type} [Field k] {U : Filter I} {φ : I → K → k} (h : EventuallyRingHom2 U (B := fun _ => k) φ)
    {p : ValuedPoint K → Prop} (hp : ∀ᶠ τ in gen K, p τ) : ∀ᶠ i in U, ∀ v, p ⟨k, φ i, v⟩ := by
  have ht : Tendsto (fun x : I × AbsoluteValue k ℝ => (⟨k, φ x.1, x.2⟩ : ValuedPoint K)) (U ×ˢ ⊤) (gen K) :=
    tendsto_iInf.mpr fun q => tendsto_principal.mpr
      (tendsto_fst.eventually ((h.add q.1 q.2).and ((h.mul q.1 q.2).and h.one)))
  have := ht.eventually hp
  rw [← principal_univ, eventually_prod_principal_iff] at this
  exact this.mono fun i hi v => hi v trivial

theorem of_eventually_gen {k : Type} [Field k] (φ : K →+* k) {p : ValuedPoint K → Prop} (hp : ∀ᶠ τ in gen K, p τ)
    (v : AbsoluteValue k ℝ) : p ⟨k, φ, v⟩ :=
  (eventually_of_eventuallyRingHom (EventuallyRingHom2.of_ringHom (pure ()) (B := fun _ => k) fun _ => φ) hp :) v

def ValuedPoint.max3 (τ : ValuedPoint K) (S : Finset K) : ℝ := ⨆ a : S, τ.v (τ.φ a)

variable (A : Subfield K)

def IsRegularFamily2 (f : ∀ τ : ValuedPoint K, τ.k) : Prop := ∃ a ∈ A, ∀ᶠ τ in gen K, f τ = τ.φ a

def IsRatioOfValuationSuprema (f : ValuedPoint K → ℝ) : Prop := ∃ S T : Finset K, (S : Set K) ⊆ A ∧ (T : Set K) ⊆ A ∧ (∃ t ∈ T, t ≠ 0) ∧
  ∀ᶠ τ in gen K, f τ = τ.max3 S / τ.max3 T

def IsLogRatioDefinable (f : ValuedPoint K → ℝ) : Prop := ∃ S T : Finset K, (S : Set K) ⊆ A ∧ (T : Set K) ⊆ A ∧ (∃ t ∈ S, t ≠ 0) ∧
  (∃ t ∈ T, t ≠ 0) ∧ ∀ᶠ τ in gen K, f τ = Real.log (τ.max3 S) - Real.log (τ.max3 T)

end ArithmeticCore.BogomolovMiyaokaYauTheory.HasDefinableGraph
