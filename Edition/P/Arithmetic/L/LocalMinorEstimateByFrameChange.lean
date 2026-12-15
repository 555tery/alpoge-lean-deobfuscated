/- Reading edition
Combines frame normalization, substitution identities and determinant estimates to bound
evaluation determinants in terms of augmented minors and tangent form coefficients.
-/

module

public import P.Arithmetic.T.TangentHeightLowerBoundAssembly

public section

namespace ArithmeticCore.AmpleCotangent2.TangentHeightLowerBound

open MvPolynomial

theorem formProduct_homogeneous {K : Type} [Field K] {n : ℕ} {α π : Type} {a N₀ m : ℕ}
    (ω : α → MvPolynomial (Fin n) K) (l : π → MvPolynomial (Fin n) K) (hω : ∀ e, (ω e).IsHomogeneous m)
    (hl : ∀ p, (l p).IsHomogeneous 1) (A : Fin a → α) (B : Fin N₀ → π) :
    (formProduct ω l A B).IsHomogeneous (N₀ + a * m) := by
  have h := (IsHomogeneous.prod Finset.univ (fun i => ω (A i)) (fun _ => m) fun i _ => hω (A i)).mul
    (IsHomogeneous.prod Finset.univ (fun j => l (B j)) (fun _ => 1) fun j _ => hl (B j))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h
  rw [add_comm]
  exact h

theorem formProduct_subst {K : Type} [Field K] {n : ℕ} {α π : Type} {a N₀ : ℕ} (G : Matrix (Fin n) (Fin n) K)
    (ω : α → MvPolynomial (Fin n) K) (l : π → MvPolynomial (Fin n) K) (A : Fin a → α) (B : Fin N₀ → π) :
    formProduct (fun e => subst G (ω e)) (fun p => subst G (l p)) A B = subst G (formProduct ω l A B) := by
  simp only [formProduct, subst, map_mul, map_prod]

theorem pow_bound_of_det_relation {V Z Q Q' P R : ℝ} (n e f : ℕ) (hV : 0 ≤ V) (hDataZ : 0 ≤ Z) (hQ' : 0 ≤ Q')
    (hP : 0 ≤ P) (hZLe2 : Z ≤ Q * P) (hQ : Q' ^ n = Q ^ e) (hB : Q' * V * Z ^ f ≤ R) :
    V ^ n * Z ^ (n * f + e) ≤ R ^ n * P ^ e := by
  have hQNonneg : 0 ≤ Q' * V * Z ^ f := by positivity
  calc V ^ n * Z ^ (n * f + e) = V ^ n * (Z ^ f) ^ n * Z ^ e := by rw [pow_add, mul_comm n f, pow_mul]; ring
    _ ≤ V ^ n * (Z ^ f) ^ n * (Q * P) ^ e :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hDataZ hZLe2 e) (by positivity)
    _ = (Q' * V * Z ^ f) ^ n * P ^ e := by rw [mul_pow Q P, ← hQ]; ring
    _ ≤ R ^ n * P ^ e := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hQNonneg hB n) (by positivity)

theorem formProduct_degree_identity (m N₀ : ℕ) : (m + 1) * (2 * N₀ + 1) - N₀ = N₀ + (2 * N₀ + 1) * m + 1 :=
  Nat.sub_eq_of_eq_add (by ring)

theorem local_minor_estimate_of_frame_change : LocalMinorEstimateReduction := by
  intro hRowSelection tangent_relation2 hRatCase hHomog hCardIter hESpec3 hTranslate2 hLocal8 F _ _ r ι ρ deg hρ s n N₀ D τ hτ
  have hN : N₀ ≤ (s.m + 1) * (2 * N₀ + 1) := by nlinarith
  obtain ⟨Λ, hΛ, hB⟩ := hLocal8 F r ι ρ s n N₀ (2 * N₀ + 1) D τ hN
  refine ⟨Λ, hΛ, ?_⟩
  intro v z y b b₀ selectionMatrix htan hzb hmax hLabelBound
  obtain ⟨G, c, hUpper, hDetAux4⟩ := hRowSelection F v r n z y b hLabelBound hzb
  obtain ⟨hrank, hconj⟩ := hESpec3 F n (N₀ + (2 * N₀ + 1) * s.m) D τ hτ
  have hTangent3 := tangent_relation2 F r ι ρ deg hρ n z y G c htan
  have hStrictAux : ∀ j l, v ((fun j => ∑ k, G j k • y k + c j • z) j l) ≤ 1 := by
    intro j l
    simpa [Finset.sum_apply, smul_eq_mul] using hUpper j l
  obtain ⟨hB₁, hB₂⟩ := hB v z _ b b₀ selectionMatrix hTangent3 hzb hmax hStrictAux
  obtain ⟨hdir, hLin2⟩ := hRatCase F r ι ρ s n z y G c b₀ htan
  have hProdBound : ∀ k, (formProduct (restrictedTangentForm s z y b₀) (tangentWedgeForm z y) (selectionMatrix k).1 (selectionMatrix k).2).IsHomogeneous
      (N₀ + (2 * N₀ + 1) * s.m) := fun k =>
    formProduct_homogeneous _ _ (hHomog F r ι ρ s n z y b₀) (hCardIter F r n z y).1 _ _
  have hΔ : (evaluationMatrix2 τ fun k => formProduct (restrictedTangentForm s z (fun j => ∑ k, G j k • y k + c j • z) b₀)
      (tangentWedgeForm z (fun j => ∑ k, G j k • y k + c j • z)) (selectionMatrix k).1 (selectionMatrix k).2).det =
      LinearMap.det (homogeneousSubstitution5 G.transpose (N₀ + (2 * N₀ + 1) * s.m)) *
        (evaluationMatrix2 τ fun k => formProduct (restrictedTangentForm s z y b₀) (tangentWedgeForm z y) (selectionMatrix k).1 (selectionMatrix k).2).det := by
    rw [← hconj G.transpose _ hProdBound]
    congr 2
    funext k
    rw [← formProduct_subst]
    congr 1
    · funext e; exact hdir e
    · funext p; exact hLin2 p
  have hPowBound8 : v (LinearMap.det (homogeneousSubstitution5 G.transpose (N₀ + (2 * N₀ + 1) * s.m))) ^ n =
      v G.det ^ ((N₀ + (2 * N₀ + 1) * s.m) * D) := by
    rw [← map_pow, hTranslate2 F n _ G.transpose, hrank, Matrix.det_transpose, map_pow]
  have hP : 0 ≤ ⨆ I, v (augmentedMinor z y I) := Real.iSup_nonneg fun I => v.nonneg _
  rw [hΔ, map_mul, formProduct_degree_identity] at hB₁ hB₂
  have hExp : ∀ R : ℝ, (R * v (z b₀) ^ ((s.M + s.m + 1) * (2 * N₀ + 1) * D)) ^ n =
      R ^ n * v (z b₀) ^ (n * ((s.M + s.m + 1) * (2 * N₀ + 1) * D)) := fun R => by
    rw [mul_pow, ← pow_mul, mul_comm _ n]
  refine ⟨?_, fun hna => ?_⟩
  · rw [← hExp]
    exact pow_bound_of_det_relation n _ _ (v.nonneg _) (v.nonneg _) (v.nonneg _) hP hDetAux4 hPowBound8 hB₁
  · rw [← hExp]
    exact pow_bound_of_det_relation n _ _ (v.nonneg _) (v.nonneg _) (v.nonneg _) hP hDetAux4 hPowBound8 (hB₂ hna)

end ArithmeticCore.AmpleCotangent2.TangentHeightLowerBound
