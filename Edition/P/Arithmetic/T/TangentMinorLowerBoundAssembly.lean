/- Reading edition
Combines scaling identities for coefficient norms, product estimates and a determinant
exponent identity to assemble the lower bound on tangent form minors.
-/

import P.Arithmetic.L.LocalTangentMinorBoundReduction
import P.Arithmetic.L.LocalMinorEstimateByFrameChange

noncomputable section

namespace ArithmeticCore.WeightedCopyFamily.tangentFormMinorLowerBound

open MvPolynomial Module
open AmpleCotangent2.TangentHeightLowerBound (tangentWedgeForm formProduct homogeneousSubstitution5 formProduct_homogeneous formProduct_subst)

namespace TangentMinorLowerBoundSteps

theorem coeff_norm_C_mul {K σ : Type} [Field K] (v : AbsoluteValue K ℝ) {c : K} (hc : c ≠ 0)
    (p : MvPolynomial σ K) : coeffSumNorm v (C c * p) = v c * coeffSumNorm v p := by
  classical
  unfold coeffSumNorm
  rw [C_mul', support_smul_eq hc, Finset.mul_sum]
  simp only [coeff_smul, smul_eq_mul, map_mul]

theorem coeff_sup_norm_C_mul {K σ : Type} [Field K] (v : AbsoluteValue K ℝ) {c : K} (hc : c ≠ 0)
    (p : MvPolynomial σ K) : coeffSupNorm3 v (C c * p) = v c * coeffSupNorm3 v p := by
  classical
  unfold coeffSupNorm3
  rw [C_mul', support_smul_eq hc, Real.mul_iSup_of_nonneg (v.nonneg c)]
  simp only [coeff_smul, smul_eq_mul, map_mul]

theorem prod_mul_pow_le_pow_card {α : Type} (s : Finset α) (f : α → ℝ) (hf : ∀ i, 0 ≤ f i) {c B : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, f i * c ≤ B) : (∏ i ∈ s, f i) * c ^ s.card ≤ B ^ s.card := by
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun i _ => mul_nonneg (hf i) hc) fun i _ => h i

theorem product_family_norm_bound {K : Type} [Field K] {q a N₀ : ℕ} {α π : Type} (f : MvPolynomial (Fin q) K → ℝ)
    (hf : ∀ p, 0 ≤ f p) (hmul : ∀ (β : Type) (s : Finset β) (g : β → MvPolynomial (Fin q) K),
      f (∏ i ∈ s, g i) ≤ ∏ i ∈ s, f (g i))
    (ω : α → MvPolynomial (Fin q) K) (l : π → MvPolynomial (Fin q) K) (A : Fin a → α) (B : Fin N₀ → π)
    {c omegaUpper Index4 : ℝ} (hc : 0 ≤ c) (hω : ∀ i, f (ω i) * c ≤ omegaUpper) (hl : ∀ p, f (l p) ≤ Index4) :
    f (AmpleCotangent2.TangentHeightLowerBound.formProduct ω l A B) * c ^ a ≤ omegaUpper ^ a * Index4 ^ N₀ := by
  have h2 := hmul Bool Finset.univ fun t => if t then ∏ i, ω (A i) else ∏ j, l (B j)
  simp only [Fintype.prod_bool, ite_true, Bool.false_eq_true, ite_false] at h2
  have hA := prod_mul_pow_le_pow_card Finset.univ (fun i => f (ω (A i))) (fun i => hf _) hc fun i => hω (A i)
  have hB : ∏ j, f (l (B j)) ≤ Index4 ^ N₀ := by
    calc ∏ j, f (l (B j)) ≤ ∏ _j : Fin N₀, Index4 :=
          Finset.prod_le_prod₀ (fun j _ => hf _) fun j _ => hl (B j)
      _ = Index4 ^ N₀ := by simp
  simp only [Finset.card_univ, Fintype.card_fin] at hA
  have h1 := hmul (Fin a) Finset.univ fun i => ω (A i)
  have h3 := hmul (Fin N₀) Finset.univ fun j => l (B j)
  have hP1 : 0 ≤ ∏ i, f (ω (A i)) := Finset.prod_nonneg fun i _ => hf _
  have hPowNonneg10 : 0 ≤ omegaUpper ^ a := le_trans (mul_nonneg hP1 (pow_nonneg hc a)) hA
  unfold AmpleCotangent2.TangentHeightLowerBound.formProduct
  calc f ((∏ i, ω (A i)) * ∏ j, l (B j)) * c ^ a
      ≤ (f (∏ i, ω (A i)) * f (∏ j, l (B j))) * c ^ a :=
        mul_le_mul_of_nonneg_right h2 (pow_nonneg hc a)
    _ = (f (∏ i, ω (A i)) * c ^ a) * f (∏ j, l (B j)) := by ring
    _ ≤ ((∏ i, f (ω (A i))) * c ^ a) * (∏ j, f (l (B j))) :=
        mul_le_mul (mul_le_mul_of_nonneg_right h1 (pow_nonneg hc a)) h3 (hf _)
          (mul_nonneg hP1 (pow_nonneg hc a))
    _ ≤ omegaUpper ^ a * Index4 ^ N₀ := mul_le_mul hA hB (Finset.prod_nonneg fun j _ => hf _) hPowNonneg10

theorem mul_pow_le_of_auxiliary_power_bounds {V V'' D M Z B : ℝ} (q e N R : ℕ) (hV : 0 ≤ V) (hVBound5 : 0 ≤ V'') (hMBound : 0 ≤ M)
    (hDataZ : 0 ≤ Z)
    (hPowBound8 : V'' ^ q = D ^ (N * R) * V ^ q) (hZAuxBound : Z ^ (q + 1) ≤ D * M) (hB : V'' * Z ^ (e * R) ≤ B ^ R) :
    V ^ q * Z ^ (q * e * R + N * R * (q + 1)) ≤ B ^ (R * q) * M ^ (N * R) := by
  have hB' : V'' ^ q * Z ^ (q * e * R) ≤ B ^ (R * q) := by
    calc V'' ^ q * Z ^ (q * e * R) = (V'' * Z ^ (e * R)) ^ q := by rw [mul_pow, ← pow_mul]; ring_nf
      _ ≤ (B ^ R) ^ q := pow_le_pow_left₀ (mul_nonneg hVBound5 (pow_nonneg hDataZ _)) hB q
      _ = B ^ (R * q) := by rw [pow_mul]
  have hM : (Z ^ (q + 1)) ^ (N * R) ≤ (D * M) ^ (N * R) := pow_le_pow_left₀ (pow_nonneg hDataZ _) hZAuxBound _
  calc V ^ q * Z ^ (q * e * R + N * R * (q + 1))
      = V ^ q * Z ^ (q * e * R) * (Z ^ (q + 1)) ^ (N * R) := by rw [← pow_mul, pow_add]; ring_nf
    _ ≤ V ^ q * Z ^ (q * e * R) * (D * M) ^ (N * R) := mul_le_mul_of_nonneg_left hM (mul_nonneg (pow_nonneg hV _) (pow_nonneg hDataZ _))
    _ = V'' ^ q * Z ^ (q * e * R) * M ^ (N * R) := by rw [hPowBound8, mul_pow]; ring
    _ ≤ B ^ (R * q) * M ^ (N * R) := mul_le_mul_of_nonneg_right hB' (pow_nonneg hMBound _)

end TangentMinorLowerBoundSteps

theorem tangent_minor_lower_bound_assembly : TangentMinorLowerBoundSteps := by
  intro hHomog degree_bound integral_bound hBase34 hRowSelection hModular rank_conj hTranslate2 det_bound hProductBound27 hGSize hCardIter F ι τ _ _ _ v n Λ ρ s z q y b₀ a N₀ selectionMatrix hq hτ hm hW hΛ hSizes2 htan hind hb₀
  classical
  intro Δ R N S M Z
  have : Nonempty τ := ⟨b₀⟩
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ (fun l => v (z l)) ⟨b₀, Finset.mem_univ _⟩
  have hmax : ∀ l, v (z l) ≤ v (z b) := fun l => hb l (Finset.mem_univ _)
  have hDataZ : Z = v (z b) := le_antisymm (ciSup_le hmax) (le_ciSup (f := fun l => v (z l)) (Finite.bddAbove_range _) b)
  have hZbNonzero : 0 < v (z b) := lt_of_lt_of_le (v.pos hb₀) (hmax b₀)
  have hzb : z b ≠ 0 := fun h => by simp [h] at hZbNonzero
  have hμ : ∀ l, (fun l => if l ∈ Λ then z l else z b) l ≠ 0 := fun l => by
    simp only []; split_ifs with h
    exacts [hΛ l h, hzb]
  have hSpan5 : (fun l => if l ∈ Λ then z l else z b) b = z b := by simp only []; split_ifs <;> rfl
  obtain ⟨G, c, hUpper, hDetAux4⟩ := hRowSelection F v τ q z y _ b hind hμ hSpan5
  have hMBound : 0 ≤ M := Real.iSup_nonneg fun _ => v.nonneg _
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ⨆ I : Fin (q + 1) → τ,
      v (AmpleCotangent2.augmentedMinor z y I) / ∏ t, v (if I t ∈ Λ then z (I t) else z b) := ⟨_, rfl⟩
  rw [← hP] at hDetAux4
  have hZAuxBound : Z ^ (q + 1) ≤ v G.det * M := by
    have hsup : P * Z ^ (q + 1) ≤ M := by
      rw [hP, Real.iSup_mul_of_nonneg (pow_nonneg (hDataZ ▸ hZbNonzero.le) _)]
      exact ciSup_le fun I => hDataZ ▸ hModular F v τ Λ z q y b hmax hΛ I
    calc Z ^ (q + 1) = 1 * Z ^ (q + 1) := (one_mul _).symm
      _ ≤ (v G.det * P) * Z ^ (q + 1) := mul_le_mul_of_nonneg_right hDetAux4 (pow_nonneg (hDataZ ▸ hZbNonzero.le) _)
      _ = v G.det * (P * Z ^ (q + 1)) := mul_assoc _ _ _
      _ ≤ v G.det * M := mul_le_mul_of_nonneg_left hsup (v.nonneg _)
  obtain ⟨y'', hTransformed⟩ : ∃ y'' : Fin q → τ → F, y'' = fun j => ∑ k, G j k • y k + c j • z := ⟨_, rfl⟩
  have hOff2 : ∀ j l, v (y'' j l) ≤ v (if l ∈ Λ then z l else z b) := fun j l => by
    have h := hUpper j l
    subst hTransformed
    simpa [Finset.sum_apply, smul_eq_mul] using h
  have hValLe14 : ∀ j l, v (y'' j l) ≤ v (z b) := fun j l =>
    (hOff2 j l).trans (by split_ifs; exacts [hmax l, le_rfl])
  obtain ⟨hOmegaAux8, hListAll⟩ := integral_bound F ι τ Λ ρ s z q y G c b₀ hSizes2 htan
  have hIntegralBound13 := (integral_bound F ι τ Λ ρ s z q y G c b hSizes2 htan).1
  rw [← hTransformed] at hOmegaAux8 hListAll hIntegralBound13
  have hGlue : ∀ i, C (z b) ^ (s.W + s.k) * tangentFormPolynomial s z y'' b₀ i =
      C (z b₀) ^ (s.W + s.k) * tangentFormPolynomial s z y'' b i := by
    intro i
    have h := congrArg (AmpleCotangent2.TangentHeightLowerBound.subst G.transpose) (hBase34 F ι τ Λ ρ s z q y hSizes2 htan b₀ b i)
    rw [hOmegaAux8 i, hIntegralBound13 i]
    simpa only [AmpleCotangent2.TangentHeightLowerBound.subst, map_mul, map_pow, aeval_C, algebraMap_eq] using h
  have hFamilyAux : Z = v (z b) := hDataZ
  have hZPos : 0 ≤ Z := hDataZ ▸ hZbNonzero.le
  have hScale9 : ∀ (f : MvPolynomial (Fin q) F → ℝ), (∀ {x : F} (p : MvPolynomial (Fin q) F), x ≠ 0 →
      f (C x * p) = v x * f p) → ∀ i, v (z b) ^ (s.W + s.k) * f (tangentFormPolynomial s z y'' b₀ i) =
        v (z b₀) ^ (s.W + s.k) * f (tangentFormPolynomial s z y'' b i) := by
    intro f hf i
    have h := congrArg f (hGlue i)
    rwa [← map_pow, ← map_pow, hf _ (pow_ne_zero _ hzb), hf _ (pow_ne_zero _ hb₀), map_pow, map_pow] at h
  have hBoxEq : ∀ {x y' B : ℝ}, v (z b) ^ (s.W + s.k) * x = v (z b₀) ^ (s.W + s.k) * y' →
      y' ≤ B * v (z b) ^ s.W → x * Z ^ s.k ≤ B * v (z b₀) ^ (s.W + s.k) := by
    intro x y' B h1 h2
    rw [hFamilyAux]
    refine le_of_mul_le_mul_left ?_ (pow_pos hZbNonzero s.W)
    calc v (z b) ^ s.W * (x * v (z b) ^ s.k) = v (z b) ^ (s.W + s.k) * x := by ring
      _ = v (z b₀) ^ (s.W + s.k) * y' := h1
      _ ≤ v (z b₀) ^ (s.W + s.k) * (B * v (z b) ^ s.W) :=
          mul_le_mul_of_nonneg_left h2 (pow_nonneg (v.nonneg _) _)
      _ = v (z b) ^ s.W * (B * v (z b₀) ^ (s.W + s.k)) := by ring
  have hIntegralAux4 : ∀ i, coeffSumNorm v (tangentFormPolynomial s z y'' b₀ i) * Z ^ s.k ≤
      ((2 * n + 1) ^ (2 * n) * q ^ s.m * S) * v (z b₀) ^ (s.W + s.k) := fun i =>
    hBoxEq (hScale9 (coeffSumNorm v) (fun p hx => TangentMinorLowerBoundSteps.coeff_norm_C_mul v hx p) i)
      (hGSize F v n τ Λ s z q y'' b b i hτ hm hW hmax hΛ hOff2).1
  have hNonarchRow : IsNonarchimedean v → ∀ i, coeffSupNorm3 v (tangentFormPolynomial s z y'' b₀ i) * Z ^ s.k ≤
      S * v (z b₀) ^ (s.W + s.k) := fun hna i =>
    hBoxEq (hScale9 (coeffSupNorm3 v) (fun p hx => TangentMinorLowerBoundSteps.coeff_sup_norm_C_mul v hx p) i)
      ((hGSize F v n τ Λ s z q y'' b b i hτ hm hW hmax hΛ hOff2).2 hna)
  have hLogS : ∀ p, coeffSumNorm v (tangentWedgeForm z y'' p) ≤ 2 * q * Z ^ 2 := fun p =>
    hFamilyAux ▸ (hCardIter F v τ q z y'' b hmax hValLe14 p).1
  have hNonarchEntry : IsNonarchimedean v → ∀ p, coeffSupNorm3 v (tangentWedgeForm z y'' p) ≤ Z ^ 2 := fun hna p =>
    hFamilyAux ▸ (hCardIter F v τ q z y'' b hmax hValLe14 p).2 hna
  have hHomogeneous11 : ∀ k, (formProduct (tangentFormPolynomial s z y b₀) (tangentWedgeForm z y) (selectionMatrix k).1 (selectionMatrix k).2).IsHomogeneous N :=
    fun k => formProduct_homogeneous _ _ (hHomog F τ Λ s z q y b₀) (degree_bound F τ q z y).1 _ _
  have he'' : (fun k => formProduct (tangentFormPolynomial s z y'' b₀) (tangentWedgeForm z y'') (selectionMatrix k).1 (selectionMatrix k).2) =
      fun k => AmpleCotangent2.TangentHeightLowerBound.subst G.transpose
        (formProduct (tangentFormPolynomial s z y b₀) (tangentWedgeForm z y) (selectionMatrix k).1 (selectionMatrix k).2) := by
    funext k
    rw [← formProduct_subst]
    congr 1
    · funext x; exact hOmegaAux8 x
    · funext x; exact hListAll x
  obtain ⟨hrank, hconj⟩ := rank_conj F q N
  have hV : v (homogeneousCoeffMatrix fun k => formProduct (tangentFormPolynomial s z y'' b₀) (tangentWedgeForm z y'') (selectionMatrix k).1 (selectionMatrix k).2).det ^ q =
      v G.det ^ (N * R) * v Δ ^ q := by
    rw [he'', hconj _ _ hHomogeneous11, map_mul, mul_pow, ← map_pow, hTranslate2 F q N G.transpose, hrank,
      Matrix.det_transpose, map_pow]
  have hcard : (Finset.univ : Finset (HomogeneousExponent2 q N)).card = R := Finset.card_univ
  have hbound : ∀ (f : MvPolynomial (Fin q) F → ℝ) (omegaUpper Index4 : ℝ), (∀ p, 0 ≤ f p) →
      (∀ (β : Type) (t : Finset β) (g : β → MvPolynomial (Fin q) F), f (∏ i ∈ t, g i) ≤ ∏ i ∈ t, f (g i)) →
      v (homogeneousCoeffMatrix fun k => formProduct (tangentFormPolynomial s z y'' b₀) (tangentWedgeForm z y'') (selectionMatrix k).1 (selectionMatrix k).2).det ≤
        ∏ k, f (formProduct (tangentFormPolynomial s z y'' b₀) (tangentWedgeForm z y'') (selectionMatrix k).1 (selectionMatrix k).2) →
      (∀ i, f (tangentFormPolynomial s z y'' b₀ i) * Z ^ s.k ≤ omegaUpper) → (∀ p, f (tangentWedgeForm z y'' p) ≤ Index4) →
      v Δ ^ q * Z ^ (q * a * R * s.k + N * R * (q + 1)) ≤ (omegaUpper ^ a * Index4 ^ N₀) ^ (R * q) * M ^ (N * R) := by
    intro f omegaUpper Index4 hfNeZero2 hmul hMapDet hω hl
    have hfac := fun k => TangentMinorLowerBoundSteps.product_family_norm_bound f hfNeZero2 hmul (tangentFormPolynomial s z y'' b₀) (tangentWedgeForm z y'')
      (selectionMatrix k).1 (selectionMatrix k).2 (pow_nonneg hZPos s.k) hω hl
    have imported_bound_spec := TangentMinorLowerBoundSteps.prod_mul_pow_le_pow_card Finset.univ _ (fun k => hfNeZero2 _)
      (pow_nonneg (pow_nonneg hZPos s.k) a) hfac
    rw [hcard] at imported_bound_spec
    have hB : v (homogeneousCoeffMatrix fun k => formProduct (tangentFormPolynomial s z y'' b₀) (tangentWedgeForm z y'') (selectionMatrix k).1 (selectionMatrix k).2).det *
        Z ^ (s.k * a * R) ≤ (omegaUpper ^ a * Index4 ^ N₀) ^ R := by
      rw [pow_mul, pow_mul]
      exact (mul_le_mul_of_nonneg_right hMapDet (pow_nonneg (pow_nonneg (pow_nonneg hZPos _) _) _)).trans imported_bound_spec
    rw [show q * a * R * s.k + N * R * (q + 1) = q * (s.k * a) * R + N * R * (q + 1) by ring]
    exact TangentMinorLowerBoundSteps.mul_pow_le_of_auxiliary_power_bounds q (s.k * a) N R (v.nonneg _) (v.nonneg _) hMBound hZPos hV hZAuxBound hB
  have hSum : ∀ p : MvPolynomial (Fin q) F, 0 ≤ coeffSumNorm v p := fun p =>
    Finset.sum_nonneg fun _ _ => v.nonneg _
  have hSupNonneg2 : ∀ p : MvPolynomial (Fin q) F, 0 ≤ coeffSupNorm3 v p := fun p => Real.iSup_nonneg fun _ => v.nonneg _
  refine ⟨(hbound (coeffSumNorm v) _ _ hSum (fun β t g => (hProductBound27 F v (Fin q) β t g).1) (det_bound F v q N _).1
      hIntegralAux4 hLogS).trans (le_of_eq ?_), fun hna => (hbound (coeffSupNorm3 v) _ _ hSupNonneg2
      (fun β t g => (hProductBound27 F v (Fin q) β t g).2 hna) ((det_bound F v q N _).2 hna) (hNonarchRow hna) (hNonarchEntry hna)).trans
      (le_of_eq ?_)⟩
  · push_cast
    ring
  · ring
