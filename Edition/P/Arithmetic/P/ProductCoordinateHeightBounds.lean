/- Reading edition
Establishes height bounds for coordinates of products of finite families, derives explicit
bounds from integral basis pairs, and controls bounded linear combinations.
-/

module
public import P.Arithmetic.L.LocalIntegralSpanAndBasisBounds
public import P.Arithmetic.L.LinearSystemSolutionHeightBounds
public import P.Arithmetic.N.NumberFieldHeightsAndLocalBounds

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration

open NumberField StatementData

section
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {m : ℕ} {α : Type}

theorem HasBoundedProductCoordinates.mono {e : α → K} {B B' : ℝ} (h : HasBoundedProductCoordinates F m e B) (hB : B ≤ B') : HasBoundedProductCoordinates F m e B' := by
  obtain ⟨M, b, hb, hT⟩ := h
  exact ⟨M, b, hb, fun τ => (hT τ).imp fun T hT => ⟨fun j => (hT.1 j).trans hB, hT.2⟩⟩

variable (F m) in
theorem exists_product_height_bound_of_finite [Finite α] (e : α → K) : ∃ B, HasBoundedProductCoordinates F m e B := by
  classical
  set p : (Fin m → α) → K := fun τ => ∏ i, e (τ i)
  set V := Submodule.span F (Set.range p)
  have : FiniteDimensional F V := FiniteDimensional.span_of_finite F (Set.finite_range p)
  let b := Module.finBasis F V
  have hp : ∀ τ, p τ ∈ V := fun τ => Submodule.subset_span ⟨τ, rfl⟩
  obtain ⟨B, hB⟩ := Finite.exists_le
    (fun x : (Fin m → α) × Fin (Module.finrank F V) => ht (b.repr ⟨p x.1, hp x.1⟩ x.2))
  refine ⟨B, _, fun j => (b j : K), b.linearIndependent.map' V.subtype V.ker_subtype,
    fun τ => ⟨fun j => b.repr ⟨p τ, hp τ⟩ j, fun j => hB (τ, j), ?_⟩⟩
  have := congrArg Subtype.val (b.sum_repr ⟨p τ, hp τ⟩)
  exact this.symm.trans (by rw [Submodule.coe_sum]; simp)

omit [NumberField F] in
private theorem infinite_place_nat_cast7 (v : InfinitePlace F) (N : ℕ) : v (N : F) = N := by
  rw [← v.norm_embedding_eq, map_natCast, Complex.norm_natCast]

omit [NumberField F] in
private theorem infinite_place_nonneg2 (v : InfinitePlace F) (x : F) : 0 ≤ v x := by
  rw [← v.norm_embedding_eq]
  exact norm_nonneg _

theorem product_height_of_integral_basis_pairs {n n' : ℕ} {E E' : Submodule F K} {Λ Λ' : Submodule (𝓞 F) K}
    {N N' : InfinitePlace F → K → ℝ} {B : ℝ} (hB : 0 ≤ B) {f : Fin n → K} {lam : Fin n → ℝ} {f' : Fin n' → K}
    {alpha2 : Fin n' → ℝ} (hf : IsReducedBasis E Λ N (Real.exp B) f lam)
    (hf' : IsReducedBasis E' Λ' N' (Real.exp B) f' alpha2)
    (hΛ : ∀ s : Fin m → K, (∀ i, s i ∈ Λ) → ∏ i, s i ∈ Λ') (hN : ∀ v, ∀ s ∈ E, 0 ≤ N v s)
    (hmul : ∀ v (s : Fin m → K), (∀ i, s i ∈ E) → N' v (∏ i, s i) ≤ Real.exp B * ∏ i, N v (s i))
    (hLamBound : ∀ a, lam a ≤ Real.exp B) (hLamEq : ∀ a, Real.exp (-B) ≤ alpha2 a) :
    HasBoundedProductCoordinates F m f ((2 * m + 8) * B) := by
  obtain ⟨N₀, hN₀, hSpanEq16, hidx⟩ := hf'.index
  refine ⟨n', f', hf'.linearIndependent, fun τ => ?_⟩
  obtain ⟨c, hc⟩ := hidx _ (hΛ _ fun i => hf.mem (τ i))
  have hN0Ne : (N₀ : F) ≠ 0 := by exact_mod_cast hN₀.ne'
  have hSqrtBound : ∏ i, f (τ i) = ∑ j, ((N₀ : F)⁻¹ * c j) • f' j := by
    rw [← one_smul F (∏ i, f (τ i)), ← inv_mul_cancel₀ hN0Ne, ← smul_smul, hc, Finset.smul_sum]
    simp_rw [smul_smul]
  refine ⟨fun j => (N₀ : F)⁻¹ * c j, fun j => ?_, hSqrtBound⟩
  have hE : ∀ a, f a ∈ E := fun a => hf.span_eq ▸ Submodule.subset_span ⟨a, rfl⟩
  have hNBound3 : ∀ v, N' v (∏ i, f (τ i)) ≤ Real.exp B * Real.exp (m * B) := by
    intro v
    refine (hmul v _ fun i => hE _).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos B).le)
    have := Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => hN v _ (hE (τ i)))
      fun i _ => (hf.norm_le v (τ i)).trans (hLamBound _)
    rwa [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul] at this
  have hTAux2 : ∀ v : InfinitePlace F, v ((N₀ : F)⁻¹ * c j) ≤ Real.exp ((m + 3) * B) := by
    intro v
    have h1 := hf'.abs_le_inv_diag_add v (fun j => (N₀ : F)⁻¹ * c j) j
    rw [← hSqrtBound] at h1
    have h2 : v ((N₀ : F)⁻¹ * c j) * Real.exp (-B) ≤ Real.exp B * (Real.exp B * Real.exp (m * B)) :=
      (mul_le_mul_of_nonneg_left (hLamEq j) (infinite_place_nonneg2 v _)).trans
        (h1.trans (mul_le_mul_of_nonneg_left (hNBound3 v) (Real.exp_pos B).le))
    rw [← Real.exp_add, ← Real.exp_add, ← le_div_iff₀ (Real.exp_pos _), ← Real.exp_sub] at h2
    exact h2.trans_eq (by ring_nf)
  have hcSpec : ∀ v : InfinitePlace F, v (c j : F) ≤ Real.exp ((m + 4) * B) := by
    intro v
    rw [← mul_inv_cancel_left₀ hN0Ne (c j : F), map_mul, infinite_place_nat_cast7]
    calc (N₀ : ℝ) * v ((N₀ : F)⁻¹ * c j) ≤ Real.exp B * Real.exp ((m + 3) * B) :=
          mul_le_mul hSpanEq16 (hTAux2 v) (infinite_place_nonneg2 v _) (Real.exp_pos B).le
      _ = Real.exp ((m + 4) * B) := by rw [← Real.exp_add]; ring_nf
  have hc1 := ht_integer_le_log (c j) (Real.one_le_exp (by positivity)) hcSpec
  rw [Real.log_exp] at hc1
  have hlog : Real.log N₀ ≤ B := by
    rw [Real.log_le_iff_le_exp (by exact_mod_cast hN₀)]
    exact hSpanEq16
  have h3 : 0 ≤ ((m : ℝ) + 3) * B := by positivity
  have := ht_mul_le (N₀ : F)⁻¹ (c j : F)
  rw [ht_inv] at this
  linarith [ht_nat_cast_le_log4 (F := F) N₀]

end

theorem uniform_product_height_linear_comb (m n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (α : Type) (f : Fin n → K)
      (P : α → Fin n → F) (B : ℝ), 0 ≤ B → HasBoundedProductCoordinates F m f B → (∀ i a, ht (P i a) ≤ B) →
      HasBoundedProductCoordinates F m (fun i => ∑ a, P i a • f a) (C * (B + 1)) := by
  have hl : 0 ≤ Real.log ((n : ℝ) ^ m) := by exact_mod_cast Real.log_natCast_nonneg (n ^ m)
  refine ⟨Real.log ((n : ℝ) ^ m) + (n : ℝ) ^ m * (m + 1), by positivity, ?_⟩
  rintro F K _ _ _ _ α f P B hB ⟨M, b, hb, hT⟩ hP
  choose T hTB hExpand27 using hT
  refine ⟨M, b, hb, fun τ => ⟨fun j => ∑ σ : Fin m → Fin n, (∏ i, P (τ i) (σ i)) * T σ j, fun j => ?_, ?_⟩⟩
  · refine (ht_sum_le7 _ _).trans ?_
    have hσ : ∀ σ : Fin m → Fin n, ht ((∏ i, P (τ i) (σ i)) * T σ j) ≤ (m + 1) * B := by
      intro σ
      have := (ht_prod_le2 Finset.univ fun i => P (τ i) (σ i)).trans
        (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hP (τ i) (σ i))
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      linarith [ht_mul_le (∏ i, P (τ i) (σ i)) (T σ j), hTB σ j]
    have := Finset.sum_le_sum fun σ (_ : σ ∈ Finset.univ) => hσ σ
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_pow] at this ⊢
    have h0 : 0 ≤ (n : ℝ) ^ m * (m + 1) := by positivity
    nlinarith [mul_nonneg hl hB, mul_nonneg h0 hB]
  · have hs : ∀ σ : Fin m → Fin n,
        ∏ i, P (τ i) (σ i) • f (σ i) = (∏ i, P (τ i) (σ i)) • ∏ i, f (σ i) := by
      intro σ
      simp only [Algebra.smul_def, Finset.prod_mul_distrib, map_prod]
    simp only [Finset.prod_univ_sum, Fintype.piFinset_univ, hs, hExpand27, Finset.smul_sum, smul_smul,
      Finset.sum_smul]
    exact Finset.sum_comm

end ArithmeticCore.FrobeniusProjectiveFiltration
