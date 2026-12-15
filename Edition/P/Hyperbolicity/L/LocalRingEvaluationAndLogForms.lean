/- Reading edition
Extends a local ring homomorphism by zero, proves its arithmetic rules on regular
elements, and characterizes logarithmic operators and their dual forms on a chart.
-/

import P.Hyperbolicity.A.ArithmeticChartData

noncomputable section

open MvPolynomial ArithmeticCore.V.SchemeSetting2

namespace ArithmeticCore.Hyperbolic2.Log2.LinearEvaluation

variable {k K : Type} [Field k] [Field K] [Algebra k K] {Y : ImportedModel k K} {b : Fin (Y.M + 1)}
  {q : PrimeSpectrum (Y.chart2 b)}

theorem add_mem_local_ring {u w : K} (hu : u ∈ Y.localRing2 b q) (hw : w ∈ Y.localRing2 b q) :
    u + w ∈ Y.localRing2 b q :=
  (localSubring2 Y b q).add_mem hu hw

theorem mul_mem_local_ring {u w : K} (hu : u ∈ Y.localRing2 b q) (hw : w ∈ Y.localRing2 b q) :
    u * w ∈ Y.localRing2 b q :=
  (localSubring2 Y b q).mul_mem hu hw

theorem one_mem_local_ring : (1 : K) ∈ Y.localRing2 b q :=
  (localSubring2 Y b q).one_mem

theorem zero_mem_local_ring : (0 : K) ∈ Y.localRing2 b q :=
  (localSubring2 Y b q).zero_mem

theorem sum_mem_local_ring {ι : Type} (s : Finset ι) {f : ι → K} (hf : ∀ i ∈ s, f i ∈ Y.localRing2 b q) :
    ∑ i ∈ s, f i ∈ Y.localRing2 b q :=
  (localSubring2 Y b q).sum_mem hf

theorem prod_mem_local_ring {ι : Type} (s : Finset ι) {f : ι → K} (hf : ∀ i ∈ s, f i ∈ Y.localRing2 b q) :
    ∏ i ∈ s, f i ∈ Y.localRing2 b q :=
  (localSubring2 Y b q).prod_mem hf

theorem pow_mem_local_ring {u : K} (hu : u ∈ Y.localRing2 b q) (m : ℕ) : u ^ m ∈ Y.localRing2 b q :=
  (localSubring2 Y b q).pow_mem hu m

open Classical in
def localEval2 (ψ : localSubring2 Y b q →+* ℂ) (w : K) : ℂ :=
  if h : w ∈ Y.localRing2 b q then ψ ⟨w, h⟩ else 0

variable (ψ : localSubring2 Y b q →+* ℂ)

theorem local_eval_of_mem {w : K} (h : w ∈ Y.localRing2 b q) : localEval2 ψ w = ψ ⟨w, h⟩ := by
  classical
  simp only [localEval2]
  exact dite_eq_left h

theorem local_eval_add {u w : K} (hu : u ∈ Y.localRing2 b q) (hw : w ∈ Y.localRing2 b q) :
    localEval2 ψ (u + w) = localEval2 ψ u + localEval2 ψ w := by
  rw [local_eval_of_mem ψ (add_mem_local_ring hu hw), local_eval_of_mem ψ hu, local_eval_of_mem ψ hw, ← map_add]
  rfl

theorem local_eval_mul {u w : K} (hu : u ∈ Y.localRing2 b q) (hw : w ∈ Y.localRing2 b q) :
    localEval2 ψ (u * w) = localEval2 ψ u * localEval2 ψ w := by
  rw [local_eval_of_mem ψ (mul_mem_local_ring hu hw), local_eval_of_mem ψ hu, local_eval_of_mem ψ hw, ← map_mul]
  rfl

theorem local_eval_one : localEval2 ψ 1 = 1 := by
  rw [local_eval_of_mem ψ one_mem_local_ring, ← map_one ψ]
  rfl

theorem local_eval_zero : localEval2 ψ 0 = 0 := by
  rw [local_eval_of_mem ψ zero_mem_local_ring, ← map_zero ψ]
  rfl

theorem local_eval_sum {ι : Type} (s : Finset ι) {f : ι → K} (hf : ∀ i ∈ s, f i ∈ Y.localRing2 b q) :
    localEval2 ψ (∑ i ∈ s, f i) = ∑ i ∈ s, localEval2 ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using local_eval_zero ψ
  | insert j s hj ih =>
    have hs : ∀ i ∈ s, f i ∈ Y.localRing2 b q := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert hj, Finset.sum_insert hj,
      local_eval_add ψ (hf j (Finset.mem_insert_self j s)) (sum_mem_local_ring s hs), ih hs]

theorem local_eval_prod {ι : Type} (s : Finset ι) {f : ι → K} (hf : ∀ i ∈ s, f i ∈ Y.localRing2 b q) :
    localEval2 ψ (∏ i ∈ s, f i) = ∏ i ∈ s, localEval2 ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using local_eval_one ψ
  | insert j s hj ih =>
    have hs : ∀ i ∈ s, f i ∈ Y.localRing2 b q := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert hj, Finset.prod_insert hj,
      local_eval_mul ψ (hf j (Finset.mem_insert_self j s)) (prod_mem_local_ring s hs), ih hs]

theorem local_eval_pow {u : K} (hu : u ∈ Y.localRing2 b q) (m : ℕ) :
    localEval2 ψ (u ^ m) = localEval2 ψ u ^ m := by
  rw [local_eval_of_mem ψ (pow_mem_local_ring hu m), local_eval_of_mem ψ hu, ← map_pow]
  rfl

theorem local_eval_eq_chart_hom [Algebra k ℂ] {φ : Y.chart2 b →ₐ[k] ℂ}
    (hψ : ∀ w : Y.chart2 b, ψ ⟨w, mem_localRing_of_mem_chart Y b q w.2⟩ = φ w) (w : Y.chart2 b) :
    localEval2 ψ w = φ w := by
  rw [local_eval_of_mem ψ (mem_localRing_of_mem_chart Y b q w.2), hψ]

def operatorEvalLinear (y : K) : TwistedDerivation k K →ₗ[K] K where
  toFun w := twistedApply w y
  map_add' u w := by
    simp only [twistedApply, Prod.fst_add, Prod.snd_add, Derivation.add_apply]
    ring
  map_smul' c w := by
    simp only [twistedApply, Prod.smul_fst, Prod.smul_snd, Derivation.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    ring

theorem operator_eval_linear_apply (y : K) (w : TwistedDerivation k K) : operatorEvalLinear y w = twistedApply w y := rfl

theorem mem_log_operators_iff {J : Submodule (Y.chart2 b) K} {w : TwistedDerivation k K} :
    w ∈ preservingFields Y b J ↔ (∀ a ∈ Y.chart2 b, w.1 a ∈ Y.chart2 b) ∧ (∀ h ∈ J, w.1 h ∈ J) ∧
      w.2 + w.1 (Y.x b) / Y.x b ∈ Y.chart2 b :=
  Iff.rfl

theorem mem_log_forms_iff2 {N : Submodule (Y.chart2 b) (TwistedDerivation k K)}
    {ω : Module.Dual K (TwistedDerivation k K)} : ω ∈ dualSubmodule2 Y b N ↔ ∀ w ∈ N, ω w ∈ Y.chart2 b :=
  Iff.rfl

theorem operator_coord_div_mem_chart {J : Submodule (Y.chart2 b) K} {w : TwistedDerivation k K}
    (hw : w ∈ preservingFields Y b J) (l : Fin (Y.M + 1)) : twistedApply w (Y.x l) / Y.x b ∈ Y.chart2 b := by
  obtain ⟨h1, -, h3⟩ := mem_log_operators_iff.mp hw
  have hb := Y.x_ne b
  have key : twistedApply w (Y.x l) / Y.x b =
      w.1 (Y.x l / Y.x b) + Y.x l / Y.x b * (w.2 + w.1 (Y.x b) / Y.x b) := by
    rw [Derivation.leibniz_div]
    simp only [twistedApply, smul_eq_mul]
    field_simp
    ring
  rw [key]
  exact add_mem (h1 _ (coord_ratio_mem_chart2 Y b l)) (mul_mem (coord_ratio_mem_chart2 Y b l) h3)

theorem exists_sum_of_mem_chart_span {s : ℕ} {f : Fin s → K} {u : K}
    (hu : u ∈ Submodule.span (Y.chart2 b) (Set.range f)) :
    ∃ r : Fin s → Y.chart2 b, u = ∑ j, (r j : K) * f j := by
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun (Y.chart2 b)).mp hu
  exact ⟨r, by rw [← hr]; rfl⟩

theorem local_eval_zero_of_mem_span {s : ℕ} {f : Fin s → K} (hf : ∀ j, f j ∈ Y.chart2 b)
    (h0 : ∀ j, localEval2 ψ (f j) = 0) {u : K} (hu : u ∈ Submodule.span (Y.chart2 b) (Set.range f)) :
    localEval2 ψ u = 0 := by
  obtain ⟨r, rfl⟩ := exists_sum_of_mem_chart_span hu
  have hm : ∀ j, (r j : K) ∈ Y.localRing2 b q := fun j => mem_localRing_of_mem_chart Y b q (r j).2
  have hf' : ∀ j, f j ∈ Y.localRing2 b q := fun j => mem_localRing_of_mem_chart Y b q (hf j)
  rw [local_eval_sum ψ _ fun j _ => mul_mem_local_ring (hm j) (hf' j)]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [local_eval_mul ψ (hm j) (hf' j), h0 j, mul_zero]

end ArithmeticCore.Hyperbolic2.Log2.LinearEvaluation
