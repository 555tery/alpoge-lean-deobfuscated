/- Reading edition
Provides linear algebra and divisor tools, including kernel span criteria, residue
evaluation functionals, degrees of reduced divisors, interpolation of prescribed values,
and fiber bounds for points over components.
-/

import P.Arithmetic.H.HypothesisBundleChainFirstHalf

noncomputable section
namespace ArithmeticCore.Pipeline.RiemannRochTools
open coordinateData.V Module
open scoped Classical

theorem mem_span_of_finrank_le {k A I : Type} [Field k] [AddCommGroup A] [Module k A] [FiniteDimensional k A] [Fintype I]
    (δ : A →ₗ[k] (I → k)) (hδ : Function.Surjective δ) {n : ℕ} (r : Fin n → A) (hr : LinearIndependent k r)
    (h0 : ∀ i, δ (r i) = 0) (hn : finrank k A ≤ n + Fintype.card I) {y : A} (hy : δ y = 0) :
    y ∈ Submodule.span k (Set.range r) := by
  have le : Submodule.span k (Set.range r) ≤ LinearMap.ker δ := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact h0 i
  have e1 := LinearMap.finrank_range_add_finrank_ker δ
  rw [LinearMap.range_eq_top.2 hδ, finrank_top, finrank_fintype_fun_eq_card] at e1
  have e2 := finrank_span_eq_card hr
  rw [Fintype.card_fin] at e2
  rw [Submodule.eq_of_le_of_finrank_le le (by omega)]
  exact hy

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [hasGraphSizeBound k F]

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
theorem valuation_div_le_one_of_mem {D : Divisor3 k F} {P : Place2 k F} {t y : F} (ht : t ≠ 0) (hD : D P = -P.ord2 t) (hy : y ∈ combinedStageValue D) :
    P.1 (y / t) ≤ 1 := by
  rw [map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 ht), P.v_eq_sum_V ht, ← hD]
  exact hy P

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
theorem valuation_div_lt_one {P : Place2 k F} {t y : F} {n : ℤ} (ht : t ≠ 0) (hD : n < -P.ord2 t) (hy : P.1 y ≤ WithZero.exp n) :
    P.1 (y / t) < 1 := by
  rw [map_div₀, div_lt_one₀ ((Valuation.pos_iff _).2 ht), P.v_eq_sum_V ht]
  exact hy.trans_lt (WithZero.exp_lt_exp.2 hD)

def normalizedEvaluation2 (D : Divisor3 k F) (P : Place2 k F) (t : F) (ht : t ≠ 0) (hD : D P = -P.ord2 t) : combinedStageValue D →ₗ[k] k where
  toFun y := P.ev (y / t)
  map_add' y z := by
    rw [Submodule.coe_add, add_div, P.ev_add (valuation_div_le_one_of_mem ht hD y.2) (valuation_div_le_one_of_mem ht hD z.2)]
  map_smul' a y := by
    rw [Submodule.coe_smul, Algebra.smul_def, mul_div_assoc, P.ev_mul (valuation_constant_le_one P a) (valuation_div_le_one_of_mem ht hD y.2),
      P.ev_eq_of_residue (a := a) (by simp)]
    rfl

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
theorem sum_single_apply (A : Finset (Place2 k F)) (P : Place2 k F) : (∑ R ∈ A, point2 R) P = if P ∈ A then 1 else 0 := by
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply]

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
theorem degree_sum_single (A : Finset (Place2 k F)) : (∑ R ∈ A, point2 R).degree = A.card := by
  simp [map_sum]

theorem exists_section_with_normalized_evaluations [CharZero k] (hIndexJ : LargeDegreeDimensionAndApproximation) (D : Divisor3 k F) (A : Finset (Place2 k F)) (t : Place2 k F → F)
    (ht : ∀ P, t P ≠ 0) (hD : ∀ P, D P = -P.ord2 (t P)) (hd : 2 * (genus2 k F : ℤ) - 1 + A.card ≤ D.degree)
    (w : Place2 k F → k) : ∃ y ∈ combinedStageValue D, ∀ P ∈ A, P.ev (y / t P) = w P := by
  obtain ⟨y, hy, h⟩ := (hIndexJ k F).2 D (D - ∑ R ∈ A, point2 R) (fun P => by
      rw [Finsupp.sub_apply, sum_single_apply]; split_ifs <;> omega) (by rw [map_sub, degree_sum_single]; omega)
    (fun P => algebraMap k F (w P) * t P) (fun P => by
      rw [map_mul, P.v_eq_sum_V (ht P), ← hD]
      exact mul_le_of_le_one_left' (valuation_constant_le_one P _))
  refine ⟨y, hy, fun P hP => P.ev_eq_of_residue ?_⟩
  have := valuation_div_lt_one (P := P) (ht P) (n := (D - ∑ R ∈ A, point2 R) P) (by
    rw [Finsupp.sub_apply, sum_single_apply, ite_eq_left hP, hD]; omega) (h P)
  rw [Valuation.map_sub_swap]
  simpa [sub_div, ht P] using this

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K}

theorem sigma_mk_injective2 (V : ResidualTranscendentalValuation L W) : Function.Injective fun P => (⟨V, P⟩ : GoodReductionData L W) := fun _ _ e =>
  eq_of_heq (Sigma.mk.inj e).2

def componentPlaces (N : Finset (GoodReductionData L W)) (V : ResidualTranscendentalValuation L W) : Finset (Place2 (IsLocalRing.ResidueField W) V.residueField4) :=
  N.preimage (fun P => ⟨V, P⟩) (sigma_mk_injective2 V).injOn

theorem mem_component_places_iff {N : Finset (GoodReductionData L W)} {V : ResidualTranscendentalValuation L W} {P} : P ∈ componentPlaces N V ↔ ⟨V, P⟩ ∈ N := Finset.mem_preimage

theorem card_stableLead_le {f : L} {m : ℕ} {Q : Fin m → Place2 K L} (ν : MarkedReductionData W f Q) (V : ResidualTranscendentalValuation L W) :
    ((componentPlaces ν.N V).card : ℤ) ≤ ν.componentBranchCount V :=
  Int.ofNat_le.2 (Finset.card_le_card_of_injOn (fun P => (⟨V, P⟩ : GoodReductionData L W))
    (fun P hP => by simpa using mem_component_places_iff.1 hP) (sigma_mk_injective2 V).injOn)

theorem sum_smul_mem_and_residue (V : ResidualTranscendentalValuation L W) {n : ℕ} (e : Fin n → L) (he : ∀ i, e i ∈ V.V) (a : Fin n → W) :
    (∑ i, (a i : K) • e i) ∈ V.V ∧
      V.reduce2 (∑ i, (a i : K) • e i) = ∑ i, IsLocalRing.residue W (a i) • V.reduce2 (e i) := by
  have e1 : (∑ i, (a i : K) • e i) = ((∑ i, V.genericFiberProjection (a i) * ⟨e i, he i⟩ : V.V) : L) := by
    rw [AddSubmonoidClass.coe_finsetSum]
    exact Finset.sum_congr rfl fun i _ => Algebra.smul_def _ _
  rw [e1, V.reduce_coe4, map_sum]
  refine ⟨Subtype.property _, Finset.sum_congr rfl fun i _ => ?_⟩
  rw [map_mul, V.reduce_of_mem3 (he i), Algebra.smul_def]
  rfl

end ArithmeticCore.Pipeline.RiemannRochTools
