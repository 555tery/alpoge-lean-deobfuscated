/- Reading edition
Combines Galois conjugacy, height estimates for integer vectors and small orthogonal
vectors to derive an integer relation bound from number field estimates.
-/

module
public import P.Roth.S.SuccessiveMinimaAndSubspaceReductions
public import P.Roth.H.HeightAndFrameNormFoundations

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField Matrix

namespace GaloisDescent

variable {K : Type} [Field K] [NumberField K]

theorem infinitePlace_intCast_eq_abs2 (w : InfinitePlace K) (k : ℤ) : w (k : K) = |(k : ℝ)| := by
  rw [← InfinitePlace.norm_embedding_eq, map_intCast, Complex.norm_intCast]

theorem finitePlace_nonneg2 (v : FinitePlace K) (a : K) : 0 ≤ v a := by
  rw [← FinitePlace.norm_embedding_eq]
  exact norm_nonneg _

theorem finitePlace_intCast_le_one2 (v : FinitePlace K) (k : ℤ) : v (k : K) ≤ 1 := by
  have h := FinitePlace.norm_le_one K v.maximalIdeal (k : 𝓞 K)
  rw [← FinitePlace.mk_maximalIdeal v, FinitePlace.mk_apply]
  simpa using h

theorem infiniteNorm_intCast_eq_intSupNorm {n : ℕ} (w : InfinitePlace K) (x : Fin n → ℤ) :
    infiniteNorm2 w (fun i => (x i : K)) = intSupNorm x := by
  unfold infiniteNorm2 intSupNorm
  simp only [infinitePlace_intCast_eq_abs2]

theorem finprod_le_one_of_nonneg2 {α : Type} {g : α → ℝ} (h0 : ∀ a, 0 ≤ g a)
    (h1 : ∀ a, g a ≤ 1) : ∏ᶠ a, g a ≤ 1 := by
  by_cases hs : (Function.mulSupport g).Finite
  · rw [finprod_eq_prod g hs]
    exact Finset.prod_le_one₀ (fun a _ => h0 a) (fun a _ => h1 a)
  · rw [finprod_of_infinite_mulSupport hs]

theorem relativeLogHeight_intCast_le_supNorm_pow {n : ℕ} (x : Fin n → ℤ) :
    relativeMultiplicativeHeight (fun i => (x i : K)) ≤ intSupNorm x ^ Module.finrank ℚ K := by
  have hS : 0 ≤ intSupNorm x := Real.iSup_nonneg fun i => abs_nonneg _
  have hfin : ∏ᶠ v : FinitePlace K, finiteNorm2 v (fun i => (x i : K)) ≤ 1 :=
    finprod_le_one_of_nonneg2 (fun v => Real.iSup_nonneg fun i => finitePlace_nonneg2 v _)
      fun v => Real.iSup_le (fun i => finitePlace_intCast_le_one2 v (x i)) zero_le_one
  have hinf : ∏ w : InfinitePlace K, infiniteNorm2 w (fun i => (x i : K)) ^ w.mult =
      intSupNorm x ^ Module.finrank ℚ K := by
    simp only [infiniteNorm_intCast_eq_intSupNorm]
    rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  unfold relativeMultiplicativeHeight
  rw [hinf]
  exact mul_le_of_le_one_right (pow_nonneg hS _) hfin

theorem relativeLogHeight_eq_mulHeight_of_ne_zero {n : ℕ} {x : Fin n → K} (hx : x ≠ 0) :
    relativeMultiplicativeHeight x = Height.mulHeight x := by
  rw [NumberField.mulHeight_eq hx]
  rfl

theorem mulHeight_sum_elim_neg {ι : Type} [Finite ι] {x : ι → K} (hx : x ≠ 0) :
    Height.mulHeight (Sum.elim x (-x)) = Height.mulHeight x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have : Nonempty ι := ⟨i⟩
  have hx' : Sum.elim x (-x) ≠ 0 := Function.ne_iff.mpr ⟨.inl i, by simpa using hi⟩
  rw [Height.mulHeight_eq hx, Height.mulHeight_eq hx']
  have H (v : AbsoluteValue K ℝ) : ⨆ j, v (Sum.elim x (-x) j) = ⨆ i, v (x i) := by
    refine le_antisymm (ciSup_le fun j => ?_)
      (ciSup_le fun i => Finite.le_ciSup_of_le (Sum.inl i) le_rfl)
    cases j with
    | inl i => exact Finite.le_ciSup_of_le i le_rfl
    | inr i => simpa using Finite.le_ciSup_of_le (f := fun i => v (x i)) i le_rfl
  congr <;> ext1 v
  · exact H v
  · exact H v.val

theorem exists_galois_aut_embedding_eq (M : Type) [Field M] [NumberField M] [IsGalois ℚ M]
    (φ τ : M →+* ℂ) : ∃ g : M ≃ₐ[ℚ] M, ∀ a, φ (g a) = τ a := by
  let Φ : (M ≃ₐ[ℚ] M) → (M →+* ℂ) := fun g => φ.comp (g : M →+* M)
  have hinj : Function.Injective Φ := by
    intro g₁ g₂ h
    ext a
    exact φ.injective (by simpa [Φ] using RingHom.congr_fun h a)
  have hcard : Nat.card (M ≃ₐ[ℚ] M) = Nat.card (M →+* ℂ) := by
    rw [IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card, NumberField.Embeddings.card]
  obtain ⟨g, hg⟩ := ((Nat.bijective_iff_injective_and_card Φ).mpr ⟨hinj, hcard⟩).2 τ
  exact ⟨g, fun a => by simpa [Φ] using RingHom.congr_fun hg a⟩

theorem exists_ne_zero_orthogonal_affineHeight_le {n : ℕ} (hn : 2 ≤ n) {x : Fin n → K} (hx : x ≠ 0) :
    ∃ y : Fin n → K, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ absoluteLogProjectiveHeight y ≤ absoluteLogProjectiveHeight x := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨j₀, hJNeI⟩ := exists_ne i₀
  let X : (Fin n ⊕ Fin n) ⊕ Unit → K := Sum.elim (Sum.elim x (-x)) 0
  let φ : Fin n → (Fin n ⊕ Fin n) ⊕ Unit := fun k =>
    if k = i₀ then .inl (.inl j₀) else if k = j₀ then .inl (.inr i₀) else .inr ()
  let u : Fin n → K := Pi.single i₀ (x j₀) - Pi.single j₀ (x i₀)
  have hu : u = X ∘ φ := by
    funext k
    simp only [u]
    by_cases h1 : k = i₀
    · rw [h1]
      have hφ : φ i₀ = .inl (.inl j₀) := by simp [φ]
      rw [Function.comp_apply, hφ, Pi.sub_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne hJNeI.symm, sub_zero]
      rfl
    · by_cases h2 : k = j₀
      · rw [h2]
        have hφ : φ j₀ = .inl (.inr i₀) := by simp [φ, hJNeI]
        rw [Function.comp_apply, hφ, Pi.sub_apply, Pi.single_eq_same,
          Pi.single_eq_of_ne hJNeI, zero_sub]
        rfl
      · have hφ : φ k = .inr () := by simp [φ, h1, h2]
        rw [Function.comp_apply, hφ, Pi.sub_apply, Pi.single_eq_of_ne h1,
          Pi.single_eq_of_ne h2, sub_zero]
        rfl
  have hu0 : u ≠ 0 := by
    intro h
    have h2 := congrFun h j₀
    simp [u, Pi.single_apply, hJNeI] at h2
    exact hi₀ h2
  refine ⟨u, hu0, ?_, ?_⟩
  · simp only [u]
    rw [sub_dotProduct, single_dotProduct, single_dotProduct]
    ring
  · have hmul : Height.mulHeight u ≤ Height.mulHeight x := by
      rw [hu]
      calc Height.mulHeight (X ∘ φ) ≤ Height.mulHeight X := Height.mulHeight_comp_le φ X
        _ = Height.mulHeight (Sum.elim x (-x)) := Height.mulHeight_sumElim_zero_eq _
        _ = Height.mulHeight x := mulHeight_sum_elim_neg hx
    unfold absoluteLogProjectiveHeight
    rw [relativeLogHeight_eq_mulHeight_of_ne_zero hu0, relativeLogHeight_eq_mulHeight_of_ne_zero hx]
    exact div_le_div_of_nonneg_right (Real.log_le_log (Height.mulHeight_pos _) hmul)
      (Nat.cast_nonneg _)

theorem height_le_rationalSubspaceConstant_mul (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ) (n R d t e : ℕ) (he : e ≤ d.factorial)
    {heightZ hy hL' hL discLog baseDiscLog : ℝ} (hz : heightZ ≤ e * hy + Real.log e)
    (hyh : hy ≤ A n (R * e) e t * (1 + hL' + discLog)) (hHeightLe23 : hL' ≤ hL) (hHeightNonneg12 : 0 ≤ hL')
    (hDiscNonneg : 0 ≤ discLog) (hDiscLe : discLog ≤ C d * (1 + baseDiscLog)) (hDF : 0 ≤ baseDiscLog) :
    heightZ ≤ factorialDegreeSumBound A C n R d t * (1 + hL + baseDiscLog) := by
  have hLNonneg2 : 0 ≤ hL := hHeightNonneg12.trans hHeightLe23
  have hCdNonneg : (0 : ℝ) ≤ C d := Nat.cast_nonneg _
  have hB1 : 1 ≤ 1 + hL + baseDiscLog := by linarith
  have hHeightSumNonneg : 0 ≤ 1 + hL' + discLog := by linarith
  have hHeightSumLe : 1 + hL' + discLog ≤ ((C d : ℝ) + 1) * (1 + hL + baseDiscLog) := by
    nlinarith [mul_nonneg hCdNonneg hLNonneg2]
  have he1 : (e : ℝ) ≤ d.factorial := by exact_mod_cast he
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  have hTermLeSum : (A n (R * e) e t : ℝ) ≤
      ∑ e' ∈ Finset.range (d.factorial + 1), (A n (R * e') e' t : ℝ) :=
    Finset.single_le_sum (f := fun e' => (A n (R * e') e' t : ℝ)) (fun i _ => by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le he))
  have hSumNonneg : (0 : ℝ) ≤ ∑ e' ∈ Finset.range (d.factorial + 1), (A n (R * e') e' t : ℝ) :=
    Finset.sum_nonneg fun i _ => by positivity
  have hFactorialNonneg : (0 : ℝ) ≤ d.factorial := Nat.cast_nonneg _
  have hEMulHeightLe : (e : ℝ) * hy ≤ (d.factorial : ℝ) *
      ((∑ e' ∈ Finset.range (d.factorial + 1), (A n (R * e') e' t : ℝ)) *
        (((C d : ℝ) + 1) * (1 + hL + baseDiscLog))) := by
    calc (e : ℝ) * hy ≤ (e : ℝ) * ((A n (R * e) e t : ℝ) * (1 + hL' + discLog)) :=
          mul_le_mul_of_nonneg_left hyh he0
      _ ≤ _ := mul_le_mul he1 (mul_le_mul hTermLeSum hHeightSumLe hHeightSumNonneg hSumNonneg)
          (mul_nonneg (by positivity) hHeightSumNonneg) hFactorialNonneg
  have hLogELe : Real.log e ≤ (d.factorial : ℝ) * (1 + hL + baseDiscLog) := by
    calc Real.log e ≤ e := Real.log_le_self he0
      _ ≤ d.factorial := he1
      _ ≤ (d.factorial : ℝ) * (1 + hL + baseDiscLog) := le_mul_of_one_le_right hFactorialNonneg hB1
  have hq : ((factorialDegreeSumBound A C n R d t : ℕ) : ℝ) = (d.factorial : ℝ) * ((C d : ℝ) + 1) *
      (∑ e' ∈ Finset.range (d.factorial + 1), (A n (R * e') e' t : ℝ)) + d.factorial + 1 := by
    unfold factorialDegreeSumBound
    push_cast
    ring
  rw [hq]
  calc heightZ ≤ (e : ℝ) * hy + Real.log e := hz
    _ ≤ (d.factorial : ℝ) * ((∑ e' ∈ Finset.range (d.factorial + 1), (A n (R * e') e' t : ℝ)) *
          (((C d : ℝ) + 1) * (1 + hL + baseDiscLog))) + (d.factorial : ℝ) * (1 + hL + baseDiscLog) :=
        add_le_add hEMulHeightLe hLogELe
    _ ≤ (d.factorial : ℝ) * ((∑ e' ∈ Finset.range (d.factorial + 1), (A n (R * e') e' t : ℝ)) *
          (((C d : ℝ) + 1) * (1 + hL + baseDiscLog))) + (d.factorial : ℝ) * (1 + hL + baseDiscLog) +
          (1 + hL + baseDiscLog) := le_add_of_nonneg_right (zero_le_one.trans hB1)
    _ = _ := by ring

end GaloisDescent

open GaloisDescent in
theorem rational_subspace_bound_reduction : RationalSubspaceBoundReduction := by
  intro A C hNF hGalois hBase hInputBound hTRpow n R d t hn F _ _ hF σ L f hIndepAux x hx hP _
  obtain ⟨M, _, _, _, ι, τ, hτ, hExtensionSpec, hdisc⟩ := hGalois d F hF σ
  obtain ⟨e, he⟩ : ∃ e, Module.finrank ℚ M = e := ⟨_, rfl⟩
  rw [he] at hExtensionSpec
  have hτ' : ∀ a, τ (ι a) = σ a := fun a => by rw [← hτ]; rfl
  have hAutCardEqE : Fintype.card (M ≃ₐ[ℚ] M) = e := by
    rw [Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank, he]
  let P : Fin R × (M ≃ₐ[ℚ] M) ≃ Fin (R * e) :=
    (Equiv.prodCongr (Equiv.refl _) (Fintype.equivFinOfCardEq hAutCardEqE)).trans finProdFinEquiv
  let L' : Fin (R * e) → Fin n → M := fun k j => (P.symm k).2 (ι (L (P.symm k).1 j))
  have hL' : ∀ r g, L' (P (r, g)) = fun j => g (ι (L r j)) := by
    intro r g
    funext j
    simp [L']
  choose placeIndex2 hMain using fun w : InfinitePlace M => exists_galois_aut_embedding_eq M w.embedding τ
  let infiniteIndex : InfinitePlace M → Fin n → Fin (R * e) := fun w i => P (f i, placeIndex2 w)
  let finiteIndex : FinitePlace M → Fin n → Fin (R * e) := fun _ i => P (f i, 1)
  let xM : Fin n → M := fun i => (x i : M)
  obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hx (funext h)
  have hXMNeZero : xM ≠ 0 := fun h => hi₀ (by simpa [xM] using congrFun h i₀)
  have hPlaceIndices : PlacewiseLinearIndependent L' ∅ infiniteIndex finiteIndex := by
    refine ⟨fun w => ?_, fun v hVMemEmpty => by simp at hVMemEmpty⟩
    have hRowsEq : (fun i => L' (infiniteIndex w i)) =
        (((placeIndex2 w : M →+* M).comp ι).mapMatrix (Matrix.of fun i j => L (f i) j)).row := by
      funext i j
      simp [infiniteIndex, hL', Matrix.row]
    rw [hRowsEq, Matrix.linearIndependent_rows_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
      ← RingHom.map_det]
    apply IsUnit.map
    rw [← Matrix.isUnit_iff_isUnit_det]
    exact Matrix.linearIndependent_rows_iff_isUnit.mp hIndepAux
  have hPlaceDotEqNorm : ∀ (w : InfinitePlace M) (i : Fin n),
      w (L' (infiniteIndex w i) ⬝ᵥ xM) = ‖∑ j : Fin n, σ (L (f i) j) * (x j : ℂ)‖ := by
    intro w i
    rw [← InfinitePlace.norm_embedding_eq, show infiniteIndex w i = P (f i, placeIndex2 w) from rfl, hL']
    simp only [dotProduct, xM, map_sum, map_mul, map_intCast, hMain, hτ']
  have hnI : ∀ w : InfinitePlace M, infiniteNorm2 w xM = intSupNorm x := fun w => infiniteNorm_intCast_eq_intSupNorm w x
  have hlhs : lhs L' ∅ infiniteIndex finiteIndex xM =
      (∏ i, ‖∑ j : Fin n, σ (L (f i) j) * (x j : ℂ)‖ / intSupNorm x) ^ e := by
    unfold lhs
    rw [Finset.prod_empty, mul_one]
    simp only [hPlaceDotEqNorm, hnI, Finset.prod_pow]
    rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, he]
  have hS1 : 1 ≤ intSupNorm x := by
    have h1 : (1 : ℝ) ≤ |(x i₀ : ℝ)| := by exact_mod_cast Int.one_le_abs hi₀
    exact h1.trans (by unfold intSupNorm; exact Finite.le_ciSup_of_le i₀ le_rfl)
  have hSizePos : 0 < intSupNorm x := one_pos.trans_le hS1
  have hNormProductNonneg : 0 ≤ ∏ i, ‖∑ j : Fin n, σ (L (f i) j) * (x j : ℂ)‖ / intSupNorm x :=
    Finset.prod_nonneg fun i _ => div_nonneg (norm_nonneg _) hSizePos.le
  have hNormProductLe : ∏ i, ‖∑ j : Fin n, σ (L (f i) j) * (x j : ℂ)‖ / intSupNorm x ≤
      intSupNorm x ^ (-((n : ℝ) + 1 / ((t : ℝ) + 1))) := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      show -((n : ℝ) + 1 / ((t : ℝ) + 1)) = -(1 / ((t : ℝ) + 1)) + -(n : ℝ) by ring,
      Real.rpow_add hSizePos, Real.rpow_neg hSizePos.le (n : ℝ), Real.rpow_natCast, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right hP (pow_nonneg hSizePos.le n)
  have hrel : relativeMultiplicativeHeight xM ≤ intSupNorm x ^ e := by
    have h := relativeLogHeight_intCast_le_supNorm_pow (K := M) x
    rwa [he] at h
  obtain ⟨-, -, hpos, -, -, -, hHeightAux, -⟩ := height_basic_facts
  have hXMHeightPos : 0 < relativeMultiplicativeHeight xM := (hpos M n xM hXMNeZero).1
  have hz : -((n : ℝ) + 1 / ((t : ℝ) + 1)) ≤ 0 := by
    have : (0 : ℝ) ≤ 1 / ((t : ℝ) + 1) := by positivity
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hineq : lhs L' ∅ infiniteIndex finiteIndex xM ≤ relativeMultiplicativeHeight xM ^ (-((n : ℝ) + 1 / ((t : ℝ) + 1))) := by
    rw [hlhs]
    calc _ ≤ (intSupNorm x ^ (-((n : ℝ) + 1 / ((t : ℝ) + 1)))) ^ e := pow_le_pow_left₀ hNormProductNonneg hNormProductLe e
      _ = (intSupNorm x ^ e) ^ (-((n : ℝ) + 1 / ((t : ℝ) + 1))) := by
        rw [← Real.rpow_mul_natCast hSizePos.le, ← Real.rpow_natCast_mul hSizePos.le, mul_comm]
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos hXMHeightPos hrel hz
  obtain ⟨y, hy0, hyx, hyh⟩ : ∃ y : Fin n → M, y ≠ 0 ∧ y ⬝ᵥ xM = 0 ∧
      absoluteLogProjectiveHeight y ≤ (A n (R * e) e t : ℝ) * subspaceHeightParameter L' ∅ := by
    by_cases hHeightLt : (A n (R * e) e t : ℝ) * subspaceHeightParameter L' ∅ < absoluteLogProjectiveHeight xM
    · exact hNF n (R * e) e t hn M he L' ∅ infiniteIndex finiteIndex hPlaceIndices xM hXMNeZero hineq hHeightLt
    · push_neg at hHeightLt
      obtain ⟨u, hu0, hUSpec, hUBound⟩ := exists_ne_zero_orthogonal_affineHeight_le hn hXMNeZero
      exact ⟨u, hu0, hUSpec, hUBound.trans hHeightLt⟩
  obtain ⟨z, hZNeZero, hzx, hZBound⟩ := hTRpow M n x y hy0 hyx
  refine ⟨z, hZNeZero, hzx, ?_⟩
  rw [he] at hZBound
  have hFormValueEq : ∀ k, formHeight2 (L' k) = formHeight2 (L (P.symm k).1) := by
    intro k
    unfold formHeight2
    have hc : (Fin.cons 1 (L' k) : Fin (n + 1) → M) =
        fun i => (P.symm k).2.toRingEquiv (ι ((Fin.cons 1 (L (P.symm k).1) : Fin (n + 1) → F) i)) := by
      funext i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩ <;> simp [L']
    rw [hc]
    exact (hInputBound M (P.symm k).2.toRingEquiv (n + 1)
      fun i => ι ((Fin.cons 1 (L (P.symm k).1) : Fin (n + 1) → F) i)).trans
      (hBase F M ι (n + 1) (Fin.cons 1 (L (P.symm k).1)))
  have hHeightLe23 : listHeight2 L' ≤ listHeight2 L := by
    have h0 := (hHeightAux F n R L ∅).2.2.1
    unfold listHeight2 at h0 ⊢
    exact Real.iSup_le (fun k => (hFormValueEq k).le.trans
      (Finite.le_ciSup_of_le (P.symm k).1 le_rfl)) h0
  have hHeightNonneg12 : 0 ≤ listHeight2 L' := (hHeightAux M n (R * e) L' ∅).2.2.1
  have hEmptyPlaceFormula : subspaceHeightParameter L' ∅ = 1 + listHeight2 L' + Real.log |(discr M : ℝ)| := by
    unfold subspaceHeightParameter placesNormProduct
    rw [Finset.prod_empty, Real.log_one, add_zero]
  rw [hEmptyPlaceFormula] at hyh
  exact height_le_rationalSubspaceConstant_mul A C n R d t e hExtensionSpec hZBound hyh hHeightLe23 hHeightNonneg12
      (hHeightAux M n (R * e) L' ∅).1 hdisc
    (hHeightAux F n R L ∅).1

end ArithmeticCore.Roth2.Subspace2
