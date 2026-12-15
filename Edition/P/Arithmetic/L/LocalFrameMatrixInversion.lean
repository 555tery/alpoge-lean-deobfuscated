/- Reading edition
Constructs left inverses for selected matrices of Eisenstein monomials or trace
coefficients and bounds their denominators using local lattice membership.
-/

module
public import P.Arithmetic.L.LocalIntegralityFromTraceMonomials
public import P.Arithmetic.B.BoundedMinorInversesAndDenominators
public import P.Arithmetic.F.FrameTraceIntegralityCriterion

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {Φ : Type}

namespace FrameSystem

variable {S : FrameSystem F K Φ} {E : Submodule F K} {l : HeightOneSpectrum (𝓞 F)}
  {n D k m N₀ : ℕ} {f : Fin m → K}

omit [NumberField F] in
private theorem mem_of_span_eq (hSpan44 : Submodule.span F (Set.range f) = E) (a : Fin m) : f a ∈ E :=
  hSpan44 ▸ Submodule.subset_span ⟨a, rfl⟩

omit [NumberField F] in
private theorem sum_smul_mem_of_span_eq (hSpan44 : Submodule.span F (Set.range f) = E) (x : Fin m → F) :
    ∑ a, x a • f a ∈ E :=
  Submodule.sum_mem _ fun a _ => E.smul_mem _ (mem_of_span_eq hSpan44 a)

private theorem scaled_coord_valuation_le_one (hli : LinearIndependent F f)
    (hSpan44 : Submodule.span F (Set.range f) = E) (hf : ∀ a, f a ∈ S.levelLattice E k)
    (hN : ∀ s ∈ S.levelLattice E k, ∃ c : Fin m → 𝓞 F, (N₀ : F) • s = ∑ a, (c a : F) • f a)
    {x : Fin m → F} (hs : ∑ a, x a • f a ∈ S.localLattice E k l) (a : Fin m) :
    l.valuation F (N₀ * x a) ≤ 1 := by
  obtain ⟨c, hc, he⟩ := exists_locally_integral_coordinates hSpan44 hf hN hs
  have h0 : ∑ b, ((N₀ : F) * x b - c b) • f b = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, he, sub_self]
  rw [sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hli _ h0 a)]
  exact hc a

theorem exists_eisenstein_monomial_inverse [Finite Φ] (hE : S.FrameBounds E k n D) (hli : LinearIndependent F f)
    (hSpan44 : Submodule.span F (Set.range f) = E) (hf : ∀ a, f a ∈ S.levelLattice E k) (hN₀ : N₀ ≠ 0)
    (hN : ∀ s ∈ S.levelLattice E k, ∃ c : Fin m → 𝓞 F, (N₀ : F) • s = ∑ a, (c a : F) • f a)
    {r : F} (hr0 : r ≠ 0) (hr : l.valuation F r < 1) :
    ∃ (c : Fin m → Φ) (γ : Fin m → Fin m → ℕ) (i : Fin m → ℕ) (M : Matrix (Fin m) (Fin m) F),
      (∀ e, c e ∈ S.initialData6 l ∧ ∑ a, γ e a < n ∧ i e ≤ n * D) ∧
      M * (Matrix.of fun e a => (S.frame (c e)).trivializedProductTraceCoeff k f (γ e) (i e) (f a)) = 1 ∧
      ∀ a e, l.valuation F (n.factorial * (N₀ : F) ^ n * r ^ (n - 1) * M a e) ≤ 1 := by
  have hfE := mem_of_span_eq hSpan44
  have hreg : ∀ c a, (S.frame c).IsIntegralOverParameter ((S.frame c).triv k (f a)) :=
    fun c a => (hE.isBounded c _ (hfE a)).1
  obtain ⟨c₀, hc₀⟩ := S.cellNonempty l
  have hn : 1 ≤ n := (S.frame c₀).degree_pos5.trans_le (hE.degree_le c₀)
  let A : Matrix (S.initialData6 l × Frame.MonomialCoeffIndex m n D) (Fin m) F :=
    Matrix.of fun p b => (S.frame p.1).trivializedProductTraceCoeff k f p.2.1.1 p.2.1.2 (f b)
  have hA : LinearIndependent F A.col := by
    refine LinearIndependent.of_comp
      (LinearMap.funLeft F F fun p => ((⟨c₀, hc₀⟩ : S.initialData6 l), p)) ?_
    exact Frame.linearIndependent_monomialCoeff_cols (hE.degree_le c₀)
      (fun a => hE.isBounded c₀ _ (hfE a)) hli fun b => Submodule.subset_span ⟨b, rfl⟩
  obtain ⟨I, M, hMinorBound3, hM⟩ := exists_minor_inverse_abs_le_one (FinitePlace.mk l).1 A hA
  refine ⟨fun e => (I e).1, fun e => (I e).2.1.1, fun e => (I e).2.1.2, M,
    fun e => ⟨(I e).1.2, (I e).2.2.1, (I e).2.2.2⟩, hMinorBound3, fun a e => ?_⟩
  set t : F := (n.factorial : F) * (N₀ : F) ^ (n - 1) * r ^ (n - 1) with ht
  have hmem : ∑ b, (t * M b e) • f b ∈ S.localLattice E k l := by
    have key := scaled_mem_local_of_integral_traces hE hSpan44 hf hN₀ hN hr0 hr
      (sum_smul_mem_of_span_eq hSpan44 fun b => M b e) ?_
    · simpa only [Finset.smul_sum, smul_smul] using key
    intro c hc γ hγ i hi
    rw [Frame.monomialCoeff_sum_smul (hreg c) (hreg c)]
    have := (mk_le_one_iff_valuation_le_one l _).1 (hM (⟨c, hc⟩, ⟨(γ, i), hγ, hi⟩) e)
    simpa only [Matrix.mul_apply, A, Matrix.of_apply, mul_comm] using this
  have h := scaled_coord_valuation_le_one hli hSpan44 hf hN hmem a
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  convert h using 2
  simp only [ht, Nat.add_sub_cancel, pow_succ]
  ring

private theorem local_mem_of_trace_coeff_bounds (hE : S.FrameBounds E k n D) {c : Φ} (hc : S.initialData6 l = {c})
    {W : ValuationSubring K} {y : K} {G : F[X][Y]} (hW : (S.frame c).IntegralPlaneModel l W y G)
    (hy : (S.frame c).HasPoleBound2 1 y) {s : K} (hs : s ∈ E)
    (h : ∀ j < (S.frame c).degree3, ∀ i ≤ D + n,
      l.valuation F (((S.frame c).tracePoly ((S.frame c).triv k s * y ^ j)).coeff i) ≤ 1) :
    s ∈ S.localLattice E k l := by
  refine ⟨hs, fun c' hc' => ?_⟩
  have hcc : c' = c := by rw [hc] at hc'; exact hc'
  rw [hcc]
  have hb := hE.isBounded c s hs
  refine hW.mem_of_trace_coeffs_integral hb.1 fun j hj i => ?_
  by_cases hi : i ≤ D + n
  · exact h j hj i hi
  rw [coeff_eq_zero_of_natDegree_lt, map_zero]
  · exact zero_le_one
  have h1 := (hb.mul (hy.pow j)).tracePoly_natDegree_le
  have h2 := hE.degree_le c
  omega

theorem exists_trace_coeff_inverse (hE : S.FrameBounds E k n D) (hli : LinearIndependent F f)
    (hSpan44 : Submodule.span F (Set.range f) = E) (hf : ∀ a, f a ∈ S.levelLattice E k) (hN₀ : N₀ ≠ 0)
    (hN : ∀ s ∈ S.levelLattice E k, ∃ c : Fin m → 𝓞 F, (N₀ : F) • s = ∑ a, (c a : F) • f a)
    {c : Φ} (hc : S.initialData6 l = {c}) {W : ValuationSubring K} {y : K} {G : F[X][Y]}
    (hW : (S.frame c).IntegralPlaneModel l W y G) (hy : (S.frame c).HasPoleBound2 1 y) :
    ∃ (j i : Fin m → ℕ) (M : Matrix (Fin m) (Fin m) F), (∀ e, j e < (S.frame c).degree3 ∧ i e ≤ D + n) ∧
      M * (Matrix.of fun e a => ((S.frame c).tracePoly ((S.frame c).triv k (f a) * y ^ j e)).coeff (i e)) = 1 ∧
      ∀ a e, l.valuation F (N₀ * M a e) ≤ 1 := by
  have hfE := mem_of_span_eq hSpan44
  have hLin2 : ∀ (x : Fin m → F) (j i : ℕ),
      ((S.frame c).tracePoly ((S.frame c).triv k (∑ a, x a • f a) * y ^ j)).coeff i =
        ∑ a, x a * ((S.frame c).tracePoly ((S.frame c).triv k (f a) * y ^ j)).coeff i := by
    intro x j i
    rw [map_sum, Finset.sum_mul]
    simp_rw [map_smul, smul_mul_assoc]
    rw [Frame.tracePoly_sum _ _ fun a _ => ((hE.isBounded c _ (hfE a)).mul (hy.pow j)).1,
      finsetSum_coeff]
    simp only [coeff_smul, smul_eq_mul]
  let A : Matrix ((Fin (S.frame c).degree3) × Fin (D + n + 1)) (Fin m) F :=
    Matrix.of fun p a => ((S.frame c).tracePoly ((S.frame c).triv k (f a) * y ^ (p.1 : ℕ))).coeff p.2
  have hA : LinearIndependent F A.col := by
    rw [Fintype.linearIndependent_iff]
    intro x hx a
    by_contra hxa
    have hz : ∀ z : F, ∑ b, (z * x b) • f b ∈ S.localLattice E k l := by
      intro z
      refine local_mem_of_trace_coeff_bounds hE hc hW hy (sum_smul_mem_of_span_eq hSpan44 _) fun j hj i hi => ?_
      have h0 := congrFun hx (⟨j, hj⟩, ⟨i, by omega⟩)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col, Matrix.transpose_apply, A,
        Matrix.of_apply, Pi.zero_apply] at h0
      rw [hLin2]
      simp_rw [mul_assoc, ← Finset.mul_sum, h0, mul_zero, map_zero]
      exact zero_le_one
    obtain ⟨π, hπ⟩ := l.valuation_exists_uniformizer F
    have hPiNeZero : π ≠ 0 := by
      rintro rfl
      rw [map_zero] at hπ
      exact WithZero.exp_ne_zero hπ.symm
    have h := scaled_coord_valuation_le_one hli hSpan44 hf hN (hz ((N₀ * x a * π)⁻¹)) a
    have hNBound : (N₀ : F) ≠ 0 := Nat.cast_ne_zero.2 hN₀
    rw [show (N₀ : F) * ((N₀ * x a * π)⁻¹ * x a) = π⁻¹ by field_simp, map_inv₀, hπ] at h
    simp at h
  obtain ⟨I, M, hMinorBound3, hM⟩ := exists_minor_inverse_abs_le_one (FinitePlace.mk l).1 A hA
  refine ⟨fun e => (I e).1, fun e => (I e).2, M, fun e => ⟨(I e).1.2, Nat.le_of_lt_succ (I e).2.2⟩, hMinorBound3,
    fun a e => scaled_coord_valuation_le_one hli hSpan44 hf hN
      (local_mem_of_trace_coeff_bounds hE hc hW hy (sum_smul_mem_of_span_eq hSpan44 fun b => M b e) fun j hj i hi => ?_) a⟩
  rw [hLin2]
  have := (mk_le_one_iff_valuation_le_one l _).1 (hM (⟨j, hj⟩, ⟨i, by omega⟩) e)
  simpa only [Matrix.mul_apply, A, Matrix.of_apply, mul_comm] using this

end FrameSystem

end ArithmeticCore.FrobeniusProjectiveFiltration
