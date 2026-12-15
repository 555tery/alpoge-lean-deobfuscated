/- Reading edition
Gives a criterion for equality of p-adic embeddings and detects nontrivial Galois action
on an integral basis when inertia fixes the extension.
-/

import P.ExplicitBounds.E.EtaleChartsAndSectionDifferentials
import P.ExplicitBounds.P.PadicRootsOfUnityAndNormDescent

section

open ArithBounds.IsArithmeticSubgroup
namespace Reduction24

open NumberField IntermediateField

def HasGoodReductionAwayFrom (b : ℕ) (δ : AlgebraicClosureRat) {K : AlgebraicIntermediateField2} (A : AbelianVariety5 K) : Prop :=
  dimension6 A ≤ b ∧ ∀ (w : Place4 K) (E : PadicEmbeddingAtPlace w), ‖E.e δ‖ = 1 →
    InertiaFixesTorsion2 A w

end Reduction24

end

section

open ArithBounds.IsArithmeticSubgroup ArithBounds.Embedding6
namespace Reduction24

open NumberField

theorem padic_embeddings_eq_of_same_residues {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
    {ι τ : K →+* PadicAlgCl p}
    (hu : ∀ z, ∃ w, ‖ι z‖ = ‖ι w‖ ∧ τ w = ι w) (h : ∀ x : 𝓞 K, ‖ι x - τ x‖ < 1) : ι = τ := by
  obtain ⟨i, hi⟩ :=
    Finite.exists_max fun i => ‖ι (RingOfIntegers.basis K i) - τ (RingOfIntegers.basis K i)‖
  let j := algebraMap (𝓞 K) K
  have h0 : ∀ x : 𝓞 K, ‖ι x - τ x‖ ≤ _ :=
    IndexSet.norm_le_of_basis_le ((ι.comp j).toAddMonoidHom -
      (τ.comp j).toAddMonoidHom) (norm_nonneg _) hi
  have h1 := h (RingOfIntegers.basis K i)
  have h2 := fun z (hz : ‖ι z‖ ≤ 1) => IndexSet.sub_norm_le_of_integer_bound h1 h0 hz
  have hx := IndexSet.norm_integer_le_one2 ι (RingOfIntegers.basis K i)
  generalize (RingOfIntegers.basis K i : K) = x at h0 h1 h2 hx
  refine IsLocalization.ringHom_ext (nonZeroDivisors (𝓞 K)) (RingHom.ext fun y =>
    sub_eq_zero.1 (norm_le_zero_iff.1 ((h0 y).trans ?_)))
  obtain ⟨N, -, -, hN, h3⟩ := IndexSet.exists_exponent_pow_near_one ι
  have hPowNorm : ∀ i : ℕ, ‖ι x ^ i‖ ≤ 1 :=
    fun i => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx
  have h4 : ‖ι (x ^ (N + 1) - x)‖ < 1 := by
    rw [map_sub, map_pow, show ι x ^ (N + 1) - ι x = ι x * (ι x ^ N - 1) by ring, norm_mul]
    rcases hx.eq_or_lt with h5 | h5
    · rw [h5, one_mul]; exact h3 x h5
    · exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) h5 (IndexSet.norm_sub_le2
        (hPowNorm N) norm_one.le)
  have h6 : ‖ι (x ^ (N + 1) - x) - τ (x ^ (N + 1) - x)‖ ≤ ‖ι (x ^ (N + 1) - x)‖ * ‖ι x - τ x‖ := by
    obtain ⟨w, e, e'⟩ := hu (x ^ (N + 1) - x)
    rcases eq_or_ne (x ^ (N + 1) - x) 0 with h5 | h5
    · simp [h5]
    have pos := norm_pos_iff.2 ((map_ne_zero ι).2 h5)
    have := h2 ((x ^ (N + 1) - x) / w) (by rw [map_div₀, norm_div, ← e, div_self pos.ne'])
    rwa [map_div₀, map_div₀, e', ← sub_div, norm_div, ← e, div_le_iff₀ pos, mul_comm] at this
  generalize ‖ι (x ^ (N + 1) - x)‖ = c at h4 h6
  suffices ‖ι x - τ x‖ ≤ c * ‖ι x - τ x‖ by nlinarith [norm_nonneg (ι x - τ x)]
  set S := ∑ i ∈ Finset.range (N + 1), ι x ^ i * τ x ^ (N + 1 - 1 - i) with hS
  have h7 : ‖S‖ < 1 := by
    have e : S = ((N + 1 : ℕ) : PadicAlgCl p) * ι x ^ N - ∑ i ∈ Finset.range (N + 1),
        ι x ^ i * (ι (x ^ (N + 1 - 1 - i)) - τ (x ^ (N + 1 - 1 - i))) := by
      have := geom_sum₂_self (ι x) (N + 1)
      rw [Nat.add_sub_cancel] at this
      rw [← this, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        simp only [map_pow, Nat.add_sub_cancel]; ring
    rw [e]
    refine IndexSet.norm_sub_lt ?_ (IndexSet.norm_sum_lt _ one_pos fun i _ => ?_)
    · rw [norm_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _)
        (torsionInput.norm_natCast_lt_one_iff_dvd.2 hN) (hPowNorm N)
    · rw [norm_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_right (hPowNorm i) (norm_nonneg _)
        ((h2 _ (by rw [map_pow]; exact hPowNorm _)).trans_lt h1)
  have hAuxBound : ‖1 - S‖ = 1 := by
    simpa using IndexSet.norm_eq_of_sub_lt (a := 1) (b := 1 - S) (by simpa using h7)
  have hDiffEq : ι (x ^ (N + 1) - x) - τ (x ^ (N + 1) - x) = -((1 - S) * (ι x - τ x)) := by
    rw [sub_mul, hS, geom_sum₂_mul, map_sub, map_sub, map_pow, map_pow]; ring
  rwa [hDiffEq, norm_neg, norm_mul, hAuxBound, one_mul] at h6

variable {K L : AlgebraicIntermediateField2} [NumberField K] [NumberField L] {p : ℕ} [Fact p.Prime]
    {ι : AlgebraicClosureRat →+* PadicAlgCl p}

theorem exists_basis_vector_moved_mod_maximal (le : K ≤ L) (h : ∀ γ : absoluteFixingGroup2 K, IsResiduePowerAction2 ι 1 γ.1 →
    ∀ z ∈ L, γ.1 z = z) {κ : Type}
    (b : Module.Basis κ ℤ (𝓞 L)) {γ : absoluteFixingGroup2 K} {z : AlgebraicClosureRat} (hz : z ∈ L) (ne : γ.1 z ≠ z) :
    ∃ i, 1 ≤ ‖ι (γ.1 (b i : L) - (b i : L))‖ := by
  by_contra! c
  refine ne (ι.injective (RingHom.congr_fun (padic_embeddings_eq_of_same_residues (ι := ι.comp (algebraMap L AlgebraicClosureRat))
    (τ := ι.comp ((γ.1 : AlgebraicClosureRat →+* AlgebraicClosureRat).comp (algebraMap L AlgebraicClosureRat))) (fun x => ?_) fun x =>
      ?_) ⟨z, hz⟩).symm)
  · obtain ⟨w, e⟩ := IndexSet.inertia_fixed_norm_descent K p ι x fun s f => h s f x x.2
    exact ⟨⟨w, le w.2⟩, e, congrArg ι (γ.2 w w.2)⟩
  induction b.mem_span x using Submodule.span_induction with
  | mem _ m =>
    obtain ⟨i, rfl⟩ := m
    exact ((norm_sub_rev _ _).trans (congrArg norm (map_sub ι _ _)).symm).trans_lt (c i)
  | zero => simp
  | add _ _ _ _ u v =>
    push_cast
    rw [map_add, map_add, add_sub_add_comm]
    exact IndexSet.norm_add_lt u v
  | smul n y _ u =>
    rw [show ((n • y : 𝓞 L) : L) = n • (y : L) from map_zsmul (algebraMap (𝓞 L) L) n y, map_zsmul,
      map_zsmul,
      ← smul_sub, zsmul_eq_mul, norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right (IsUltrametricDist.norm_intCast_le_one _ _)
      (norm_nonneg _) u

end Reduction24

end
