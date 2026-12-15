/- Reading edition
Defines pairs of derivations and scalars acting on a function field, the submodules
preserving affine charts and ideals, their dual forms and local parameter conditions, and
proves chart membership lemmas.
-/

import P.Hyperbolicity.H.HyperbolicProofDependencyChain
import P.Hyperbolicity.H.HomogeneousRelationIdealGenerators

noncomputable section

open MvPolynomial ArithmeticCore.V.SchemeSetting2

namespace ArithmeticCore.Hyperbolic2.Log2.LinearEvaluation

variable {k K : Type} [Field k] [Field K] [Algebra k K]

variable (k K) in
abbrev TwistedDerivation : Type := Derivation k K K × K

def twistedApply (w : TwistedDerivation k K) (y : K) : K := w.1 y + w.2 * y

def localSubring2 (Y : ImportedModel k K) (b : Fin (Y.M + 1)) (q : PrimeSpectrum (Y.chart2 b)) :
    Subring K where
  carrier := Y.localRing2 b q
  mul_mem' := by
    rintro w₁ w₂ ⟨s₁, hs₁, h₁⟩ ⟨s₂, hs₂, h₂⟩
    refine ⟨s₁ * s₂, fun h => (q.isPrime.mem_or_mem h).elim hs₁ hs₂, ?_⟩
    have := mul_mem h₁ h₂
    convert this using 1
    push_cast
    ring
  one_mem' := ⟨1, q.asIdeal.ne_top_iff_one.mp q.isPrime.ne_top, by simp⟩
  add_mem' := by
    rintro w₁ w₂ ⟨s₁, hs₁, h₁⟩ ⟨s₂, hs₂, h₂⟩
    refine ⟨s₁ * s₂, fun h => (q.isPrime.mem_or_mem h).elim hs₁ hs₂, ?_⟩
    have := add_mem (mul_mem s₂.2 h₁) (mul_mem s₁.2 h₂)
    convert this using 1
    push_cast
    ring
  zero_mem' := ⟨1, q.asIdeal.ne_top_iff_one.mp q.isPrime.ne_top, by simp⟩
  neg_mem' := by
    rintro w ⟨s, hs, h⟩
    exact ⟨s, hs, by simpa using neg_mem h⟩

def chartFunction {s : ℕ} (Y₀ : ImportedModel k K) (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k) (d : ℕ)
    (b₀ : Fin (Y₀.M + 1)) (l : Fin s) : K :=
  aeval Y₀.x (g l) / Y₀.x b₀ ^ d

def chartFunctionSpan {s : ℕ} (Y₀ Y : ImportedModel k K) (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k) (d : ℕ)
    (b₀ : Fin (Y₀.M + 1)) (b : Fin (Y.M + 1)) : Submodule (Y.chart2 b) K :=
  Submodule.span (Y.chart2 b) (Set.range (chartFunction Y₀ g d b₀))

def preservingFields (Y : ImportedModel k K) (b : Fin (Y.M + 1)) (J : Submodule (Y.chart2 b) K) :
    Submodule (Y.chart2 b) (TwistedDerivation k K) where
  carrier := {w | (∀ a ∈ Y.chart2 b, w.1 a ∈ Y.chart2 b) ∧ (∀ h ∈ J, w.1 h ∈ J) ∧
    w.2 + w.1 (Y.x b) / Y.x b ∈ Y.chart2 b}
  add_mem' := by
    rintro w₁ w₂ ⟨h₁, j₁, e₁⟩ ⟨h₂, j₂, e₂⟩
    refine ⟨fun a ha => ?_, fun h hh => ?_, ?_⟩
    · simpa using add_mem (h₁ a ha) (h₂ a ha)
    · simpa using J.add_mem (j₁ h hh) (j₂ h hh)
    · have := add_mem e₁ e₂
      convert this using 1
      simp only [Prod.snd_add, Prod.fst_add, Derivation.add_apply]
      ring
  zero_mem' := ⟨fun a _ => by simp, fun h _ => by simp, by simp⟩
  smul_mem' := by
    rintro r w ⟨h₁, j₁, e₁⟩
    refine ⟨fun a ha => ?_, fun h hh => ?_, ?_⟩
    · change (r : K) * w.1 a ∈ Y.chart2 b
      exact mul_mem r.2 (h₁ a ha)
    · exact J.smul_mem r (j₁ h hh)
    · have := mul_mem r.2 e₁
      convert this using 1
      change (r : K) * w.2 + (r : K) * w.1 (Y.x b) / Y.x b = _
      ring

def dualSubmodule2 (Y : ImportedModel k K) (b : Fin (Y.M + 1)) (N : Submodule (Y.chart2 b) (TwistedDerivation k K)) :
    Submodule (Y.chart2 b) (Module.Dual K (TwistedDerivation k K)) where
  carrier := {ω | ∀ w ∈ N, ω w ∈ Y.chart2 b}
  add_mem' := by
    intro ω₁ ω₂ h₁ h₂ w hw
    simpa using add_mem (h₁ w hw) (h₂ w hw)
  zero_mem' := fun w _ => by simp
  smul_mem' := by
    intro r ω h w hw
    change (r : K) * ω w ∈ Y.chart2 b
    exact mul_mem r.2 (h w hw)

def IsLocalParameterSystem {n s : ℕ} (Y₀ Y : ImportedModel k K) (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k) (d : ℕ)
    (b₀ : Fin (Y₀.M + 1)) (b : Fin (Y.M + 1)) (q : PrimeSpectrum (Y.chart2 b)) (z : Fin n → K)
    (a : Fin n → ℕ) (l : Fin s) : Prop :=
  (∀ i, z i ∈ Y.localRing2 b q ∧ z i ≠ 0 ∧
      ∀ w ∈ Y.localRing2 b q, w * (∏ j ∈ Finset.univ.erase i, z j) / z i ∈ Y.localRing2 b q →
        w / z i ∈ Y.localRing2 b q) ∧
    (∀ w ∈ Y.localRing2 b q, ∃ c : Fin n → K, (∀ i, c i ∈ Y.localRing2 b q) ∧
      KaehlerDifferential.D k K w = ∑ i, c i • KaehlerDifferential.D k K (z i)) ∧
    aeval Y₀.x (g l) ≠ 0 ∧ (∏ i, z i ^ a i) / (aeval Y₀.x (g l) / Y₀.x b₀ ^ d) ∈ Y.localRing2 b q ∧
      ∀ l', aeval Y₀.x (g l') / Y₀.x b₀ ^ d / ∏ i, z i ^ a i ∈ Y.localRing2 b q

theorem isSmoothMonomialModel.local {n s d : ℕ} {Y₀ Y : ImportedModel k K}
    {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k} (h : isSmoothMonomialModel Y₀ Y g d n) (b : Fin (Y.M + 1)) :
    Algebra.Smooth k (Y.chart2 b) ∧
      ∃ b₀, Y₀.chart2 b₀ ≤ Y.chart2 b ∧ ∀ q : PrimeSpectrum (Y.chart2 b), q.asIdeal.IsMaximal →
        ∃ (z : Fin n → K) (a : Fin n → ℕ) (l : Fin s), IsLocalParameterSystem Y₀ Y g d b₀ b q z a l :=
  h b

theorem mem_localRing_of_mem_chart (Y : ImportedModel k K) (b : Fin (Y.M + 1))
    (q : PrimeSpectrum (Y.chart2 b)) {w : K} (hw : w ∈ Y.chart2 b) : w ∈ Y.localRing2 b q :=
  ⟨1, q.asIdeal.ne_top_iff_one.mp q.isPrime.ne_top, by simpa using hw⟩

theorem coord_ratio_mem_chart2 (Y : ImportedModel k K) (b i : Fin (Y.M + 1)) : Y.x i / Y.x b ∈ Y.chart2 b :=
  Algebra.subset_adjoin ⟨i, rfl⟩

theorem homogeneous_ratio_mem_chart (Y : ImportedModel k K) (b : Fin (Y.M + 1))
    {F : MvPolynomial (Fin (Y.M + 1)) k} {e : ℕ} (hF : F.IsHomogeneous e) :
    aeval Y.x F / Y.x b ^ e ∈ Y.chart2 b := by
  have h := JacobianRankCriterion.aeval_smul_of_is_homogeneous10 hF (Y.x b)⁻¹ Y.x
  have hx : (Y.x b)⁻¹ • Y.x = fun i => Y.x i / Y.x b := by
    funext i
    simp [div_eq_inv_mul]
  rw [hx, inv_pow, ← div_eq_inv_mul] at h
  rw [← h, ImportedModel.chart2, Algebra.adjoin_range_eq_range_aeval]
  exact ⟨F, rfl⟩

theorem chartFunction_mem_chart {s : ℕ} {Y₀ Y : ImportedModel k K} {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k} {d : ℕ}
    (hg : ∀ l, (g l).IsHomogeneous d) {b₀ : Fin (Y₀.M + 1)} {b : Fin (Y.M + 1)}
    (hb : Y₀.chart2 b₀ ≤ Y.chart2 b) (l : Fin s) : chartFunction Y₀ g d b₀ l ∈ Y.chart2 b :=
  hb (homogeneous_ratio_mem_chart Y₀ b₀ (hg l))

end ArithmeticCore.Hyperbolic2.Log2.LinearEvaluation
