/- Reading edition
Uses integrality at t and t⁻¹ to bound polynomial coordinates, select replacement basis
elements by weight, and recover the first coordinate by normalized trace.
-/

module
public import P.Consequences.E.EffectiveIntegralBasisReductions

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open Module Polynomial IntermediateField

variable {F K : Type} [Field F] [Field K] [Algebra F K]

private def weightedSpanBound (F : Type) [Field F] [Algebra F K] {m : ℕ} (t : K) (w : Fin (m + 1) → K)
    (dl : Fin (m + 1) → ℕ) (d : ℕ) (x : K) : Prop :=
  ∃ c : Fin (m + 1) → F[X], x = ∑ l, aeval t (c l) * w l ∧ ∀ l i, d < i + dl l → (c l).coeff i = 0

private theorem aeval_reflect_inv_mul_pow {t : K} (ht : t ≠ 0) (p : F[X]) (N : ℕ) (hp : p.natDegree ≤ N) :
    aeval t⁻¹ (reflect N p) * t ^ N = aeval t p := by
  let _ : Invertible t := invertibleOfNonzero ht
  have h := eval₂_reflect_mul_pow (algebraMap F K) t N p hp
  simpa [aeval_def, invOf_eq_inv] using h

section Closure
variable {m : ℕ} {t : K} {w : Fin (m + 1) → K} {dl : Fin (m + 1) → ℕ} {d : ℕ} {x y : K}

private theorem weighted_span_bound_zero {m : ℕ} (t : K) (w : Fin (m + 1) → K) (dl : Fin (m + 1) → ℕ) (d : ℕ) :
    weightedSpanBound F t w dl d 0 := ⟨0, by simp, by simp⟩

private theorem weightedSpanBound.add (hx : weightedSpanBound F t w dl d x) (hy : weightedSpanBound F t w dl d y) :
    weightedSpanBound F t w dl d (x + y) := by
  obtain ⟨c, rfl, hc⟩ := hx
  obtain ⟨c', rfl, hc'⟩ := hy
  exact ⟨c + c', by simp [add_mul, Finset.sum_add_distrib],
    fun l i h => by simp [hc l i h, hc' l i h]⟩

private theorem weightedSpanBound.smul (a : F) (hx : weightedSpanBound F t w dl d x) :
    weightedSpanBound F t w dl d (algebraMap F K a * x) := by
  obtain ⟨c, rfl, hc⟩ := hx
  exact ⟨fun l => C a * c l, by simp [Finset.mul_sum, mul_assoc],
    fun l i h => by simp [coeff_C_mul, hc l i h]⟩

private theorem weightedSpanBound.mono {d' : ℕ} (h : d ≤ d') (hx : weightedSpanBound F t w dl d x) :
    weightedSpanBound F t w dl d' x := by
  obtain ⟨c, rfl, hc⟩ := hx
  exact ⟨c, rfl, fun l i hi => hc l i (lt_of_le_of_lt h hi)⟩

private theorem weightedSpanBound.mul_parameter (hx : weightedSpanBound F t w dl d x) : weightedSpanBound F t w dl (d + 1) (t * x) := by
  obtain ⟨c, rfl, hc⟩ := hx
  refine ⟨fun l => X * c l, by simp [Finset.mul_sum, mul_assoc], fun l i h => ?_⟩
  rcases i with _ | j
  · simp
  · rw [coeff_X_mul]; exact hc l j (by omega)

private theorem weighted_span_bound_generator {m : ℕ} (t : K) (w : Fin (m + 1) → K) (dl : Fin (m + 1) → ℕ)
    (l : Fin (m + 1)) : weightedSpanBound F t w dl (dl l) (w l) := by
  refine ⟨fun k => if k = l then 1 else 0, by simp, fun k i h => ?_⟩
  by_cases hk : k = l
  · subst hk; simp [coeff_one, show i ≠ 0 by omega]
  · simp [hk]

private theorem weightedSpanBound_sum {ι : Type} (s : Finset ι) (f : ι → K)
    (h : ∀ i ∈ s, weightedSpanBound F t w dl d (f i)) : weightedSpanBound F t w dl d (∑ i ∈ s, f i) :=
  Finset.sum_induction f (weightedSpanBound F t w dl d) (fun _ _ => weightedSpanBound.add) (weighted_span_bound_zero t w dl d) h

end Closure

private theorem coe_aeval_adjoin_gen (t : K) (p : F[X]) :
    ((aeval (AdjoinSimple.gen F t) p : F⟮t⟯) : K) = aeval t p := by
  rw [← IntermediateField.algebraMap_apply, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]

private theorem basis_coordinates_unique (𝓑 : IntegralBasisData F K) (a a' : Fin (𝓑.m + 1) → F⟮𝓑.t⟯)
    (h : ∑ l, (a l : K) * 𝓑.ω l = ∑ l, (a' l : K) * 𝓑.ω l) : a = a' :=
  𝓑.ω.equivFun.symm.injective (by
    simpa [Basis.equivFun_symm_apply, Algebra.smul_def, IntermediateField.algebraMap_apply] using h)

private theorem polynomial_coordinates_unique2 (𝓑 : IntegralBasisData F K) (c c' : Fin (𝓑.m + 1) → F[X])
    (h : ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l = ∑ l, aeval 𝓑.t (c' l) * 𝓑.ω l) : c = c' := by
  have := basis_coordinates_unique 𝓑 (fun l => aeval (AdjoinSimple.gen F 𝓑.t) (c l))
    (fun l => aeval (AdjoinSimple.gen F 𝓑.t) (c' l)) (by simpa only [coe_aeval_adjoin_gen] using h)
  exact funext fun l => transcendental_iff_injective.mp 𝓑.transcendental (by
    simpa only [coe_aeval_adjoin_gen] using congrArg (fun f => ((f l : F⟮𝓑.t⟯) : K)) this)

private theorem coe_aeval_inv_adjoin_gen (t : K) (p : F[X]) :
    ((aeval (AdjoinSimple.gen F t)⁻¹ p : F⟮t⟯) : K) = aeval t⁻¹ p := by
  rw [← IntermediateField.algebraMap_apply, ← aeval_algebraMap_apply, map_inv₀,
    AdjoinSimple.algebraMap_gen]

private theorem weighted_bound_of_integrality (𝓑 : IntegralBasisData F K)
    (hA : ∀ f : K, IsIntegral (Algebra.adjoin F {𝓑.t}) f →
      ∃ c : Fin (𝓑.m + 1) → F[X], f = ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l)
    (hB : ∀ f : K, IsIntegral (Algebra.adjoin F {𝓑.t⁻¹}) f →
      ∃ c : Fin (𝓑.m + 1) → F[X], f = ∑ l, aeval 𝓑.t⁻¹ (c l) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l))
    {d : ℕ} {x : K} (hx : x ∈ riemannRochSpace F 𝓑.t d) : weightedSpanBound F 𝓑.t 𝓑.ω 𝓑.d d x := by
  obtain ⟨c, hc⟩ := hA x hx.1
  obtain ⟨e, he⟩ := hB _ hx.2
  have ht : 𝓑.t ≠ 0 := 𝓑.transcendental.ne_zero
  refine ⟨c, hc, fun l i hi => ?_⟩
  set τ := AdjoinSimple.gen F 𝓑.t
  have hl := congrArg (fun f => ((f l : F⟮𝓑.t⟯) : K)) (basis_coordinates_unique 𝓑 (fun l => aeval τ (c l))
    (fun l => τ ^ d * aeval τ⁻¹ (e l) / τ ^ 𝓑.d l) (by
      simp only [IntermediateField.coe_mul, IntermediateField.coe_div, IntermediateField.coe_pow,
        coe_aeval_adjoin_gen, coe_aeval_inv_adjoin_gen, τ, AdjoinSimple.coe_gen, ← hc]
      rw [show x = 𝓑.t ^ d * (x / 𝓑.t ^ d) by field_simp, he, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring))
  simp only [IntermediateField.coe_mul, IntermediateField.coe_div, IntermediateField.coe_pow,
    coe_aeval_adjoin_gen, coe_aeval_inv_adjoin_gen, τ, AdjoinSimple.coe_gen] at hl
  set N := (e l).natDegree
  have hN : (reflect N (e l)).natDegree ≤ N := natDegree_reflect_le.trans (max_le le_rfl le_rfl)
  have hr := aeval_reflect_inv_mul_pow ht (reflect N (e l)) N hN
  rw [reflect_reflect] at hr
  have hPolyBound4 : c l * X ^ (𝓑.d l + N) = X ^ d * reflect N (e l) :=
    transcendental_iff_injective.mp 𝓑.transcendental (by
      simp only [map_mul, map_pow, aeval_X]; rw [← hr, hl]; field_simp; ring)
  have h1 := congrArg (fun p => p.coeff (i + (𝓑.d l + N))) hPolyBound4
  simp only [coeff_mul_X_pow, coeff_X_pow_mul', show d ≤ i + (𝓑.d l + N) by omega,
    ite_true] at h1
  rw [h1]
  exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hN (by omega))

private theorem is_integral_of_mul_preserves_span {R : Subalgebra F K} {m : ℕ} (v : Fin (m + 1) → K)
    (h0 : v 0 = 1) (x : K) (hx : ∀ k, x * v k ∈ Submodule.span R (Set.range v)) :
    IsIntegral R x := by
  refine isIntegral_of_smul_mem_submodule (Submodule.span R (Set.range v)) (fun h => ?_)
    (Submodule.fg_span (Set.finite_range _)) x fun n hn => ?_
  · have h1 : (1 : K) ∈ Submodule.span R (Set.range v) := h0 ▸ Submodule.subset_span ⟨0, rfl⟩
    exact one_ne_zero ((Submodule.mem_bot R).1 (h ▸ h1))
  induction hn using Submodule.span_induction with
  | mem y hy => obtain ⟨k, rfl⟩ := hy; exact hx k
  | zero => simp
  | add y z _ _ hy hz => rw [smul_add]; exact Submodule.add_mem _ hy hz
  | smul r y _ hy => rw [smul_comm]; exact Submodule.smul_mem _ _ hy

private theorem basis_mem_integral_slice (𝓑 : IntegralBasisData F K) (l : Fin (𝓑.m + 1)) :
    𝓑.ω l ∈ riemannRochSpace F 𝓑.t (𝓑.d l) := by
  have hPos12 : 𝓑.t ≠ 0 := 𝓑.transcendental.ne_zero
  refine ⟨is_integral_of_mul_preserves_span 𝓑.ω 𝓑.atZero _ fun k => ?_, is_integral_of_mul_preserves_span
    (fun k => 𝓑.ω k / 𝓑.t ^ 𝓑.d k) (by simp [𝓑.atZero, 𝓑.d_zero]) _ fun k => ?_⟩
  · rw [𝓑.mul_eq]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _
      (⟨_, aeval_mem_adjoin_singleton F _⟩ : Algebra.adjoin F {𝓑.t})
      (Submodule.subset_span ⟨j, rfl⟩)
  rw [div_mul_div_comm, 𝓑.mul_eq, Finset.sum_div]
  refine Submodule.sum_mem _ fun j _ => ?_
  by_cases hT : 𝓑.table l k j = 0
  · simp [hT]
  have hd := 𝓑.tableBound l k j hT
  set M := 𝓑.d l + 𝓑.d k - 𝓑.d j
  have e1 : aeval 𝓑.t (𝓑.table l k j) * 𝓑.ω j / (𝓑.t ^ 𝓑.d l * 𝓑.t ^ 𝓑.d k) =
      aeval 𝓑.t⁻¹ (reflect M (𝓑.table l k j)) * (𝓑.ω j / 𝓑.t ^ 𝓑.d j) := by
    rw [← aeval_reflect_inv_mul_pow hPos12 (𝓑.table l k j) M (by omega), ← pow_add,
      show 𝓑.d l + 𝓑.d k = M + 𝓑.d j by omega, pow_add]
    field_simp
  rw [e1]
  exact Submodule.smul_mem _ (⟨_, aeval_mem_adjoin_singleton F _⟩ : Algebra.adjoin F {𝓑.t⁻¹})
    (Submodule.subset_span ⟨j, rfl⟩)

private theorem coeff_mul_zero_of_weight_bounds {p q : F[X]} {N₁ N₂ δ₁ δ₂ : ℕ}
    (hp : ∀ i, N₁ < i + δ₁ → p.coeff i = 0) (hq : ∀ i, N₂ < i + δ₂ → q.coeff i = 0) (i : ℕ)
    (hi : N₁ + N₂ < i + (δ₁ + δ₂)) : (p * q).coeff i = 0 := by
  refine (coeff_mul p q i).trans (Finset.sum_eq_zero fun x hx => ?_)
  have := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  by_cases h : N₁ < x.1 + δ₁
  · rw [hp _ h, zero_mul]
  · rw [hq _ (by omega), mul_zero]

private theorem weightedSpanBound.mul (𝓑 : IntegralBasisData F K) {a b : ℕ} {x y : K}
    (hx : weightedSpanBound F 𝓑.t 𝓑.ω 𝓑.d a x) (hy : weightedSpanBound F 𝓑.t 𝓑.ω 𝓑.d b y) :
    weightedSpanBound F 𝓑.t 𝓑.ω 𝓑.d (a + b) (x * y) := by
  obtain ⟨c, rfl, hc⟩ := hx
  obtain ⟨c', rfl, hc'⟩ := hy
  refine ⟨fun j => ∑ l, ∑ k, c l * c' k * 𝓑.table l k j, ?_, fun j i hi => ?_⟩
  · have key : ∀ l k, aeval 𝓑.t (c l) * 𝓑.ω l * (aeval 𝓑.t (c' k) * 𝓑.ω k) =
        ∑ j, aeval 𝓑.t (c l) * aeval 𝓑.t (c' k) * aeval 𝓑.t (𝓑.table l k j) * 𝓑.ω j := by
      intro l k
      rw [mul_mul_mul_comm, 𝓑.mul_eq, Finset.mul_sum]
      simp only [mul_assoc]
    rw [Finset.sum_mul_sum]
    simp only [key, map_sum, map_mul, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_comm
  simp only [finsetSum_coeff]
  refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun k _ => ?_
  refine coeff_mul_zero_of_weight_bounds (coeff_mul_zero_of_weight_bounds (hc l) (hc' k)) (N₂ := 𝓑.d l + 𝓑.d k) (δ₂ := 𝓑.d j)
    (fun i hi => ?_) i (by omega)
  by_cases h0 : 𝓑.table l k j = 0
  · simp [h0]
  · exact coeff_eq_zero_of_natDegree_lt (by have := 𝓑.tableBound l k j h0; omega)

private theorem basis_weight_le_of_integral_powers (𝓑 : IntegralBasisData F K)
    (hA : ∀ f : K, IsIntegral (Algebra.adjoin F {𝓑.t}) f →
      ∃ c : Fin (𝓑.m + 1) → F[X], f = ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l)
    (hB : ∀ f : K, IsIntegral (Algebra.adjoin F {𝓑.t⁻¹}) f →
      ∃ c : Fin (𝓑.m + 1) → F[X], f = ∑ l, aeval 𝓑.t⁻¹ (c l) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l))
    (P : F[X][X]) (y : K) (D : ℕ) (hP : importedIsModel P 𝓑.t y) (hMon : P.Monic)
    (hy : ∀ j < P.natDegree, IsIntegral (Algebra.adjoin F {𝓑.t⁻¹}) (y ^ j / 𝓑.t ^ D))
    (l : Fin (𝓑.m + 1)) : 𝓑.d l ≤ D := by
  refine le_of_not_gt fun hlt => ?_
  have : FiniteDimensional F⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
  have hyIntegral : IsIntegral (Algebra.adjoin F {𝓑.t}) y := by
    let tau_pow_mem : Algebra.adjoin F {𝓑.t} := ⟨𝓑.t, Algebra.subset_adjoin (Set.mem_singleton _)⟩
    refine ⟨P.map (aeval tau_pow_mem).toRingHom, hMon.map _, ?_⟩
    rw [eval₂_map]
    convert hP.root using 2
    exact RingHom.ext fun p => Polynomial.aeval_subalgebra_coe p _ tau_pow_mem
  have hy0 : ∀ j < P.natDegree, 𝓑.ω.coord l (y ^ j) = 0 := by
    intro j hj
    obtain ⟨c, hc, hCoeffBound⟩ := weighted_bound_of_integrality 𝓑 hA hB ⟨hyIntegral.pow j, hy j hj⟩
    have hClosed4 : c l = 0 := by ext i; simpa using hCoeffBound l i (by omega)
    rw [hc, map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← coe_aeval_adjoin_gen, ← IntermediateField.algebraMap_apply, ← Algebra.smul_def,
      LinearMap.map_smul, Basis.coord_apply, Basis.repr_self]
    rcases eq_or_ne k l with rfl | hk <;> simp [*]
  have hAdjoin5 : IntermediateField.adjoin F⟮𝓑.t⟯ {y} = ⊤ := restrictScalars_injective F (by
    rw [adjoin_simple_adjoin_simple, restrictScalars_top]; exact hP.adjoin_eq)
  have hIndexWeightEq : (minpoly F⟮𝓑.t⟯ y).natDegree = P.natDegree := by
    rw [← adjoin.finrank (IsIntegral.of_finite _ _), hAdjoin5, finrank_top', hP.natDegree_eq]
  have : Nonempty (Fin (minpoly F⟮𝓑.t⟯ y).natDegree) := ⟨⟨0, hIndexWeightEq ▸ hP.natDegree_pos⟩⟩
  have hSpan := (linearIndependent_pow (K := F⟮𝓑.t⟯) y).span_eq_top_of_card_eq_finrank
    (by rw [Fintype.card_fin, hIndexWeightEq, hP.natDegree_eq])
  have h1 := (Submodule.span_le (p := LinearMap.ker (𝓑.ω.coord l))).2
    (by rintro _ ⟨i, rfl⟩; exact hy0 i (hIndexWeightEq ▸ i.2)) (hSpan ▸ Submodule.mem_top (x := 𝓑.ω l))
  simp at h1

private theorem split_sum_by_top_weight {m : ℕ} (t : K) (ω : Fin (m + 1) → K) (dl : Fin (m + 1) → ℕ)
    (e : ℕ) (c : Fin (m + 1) → F[X]) (hc : ∀ k i, e < i + dl k → (c k).coeff i = 0) :
    ∑ k, aeval t (c k) * ω k = ∑ k, aeval t (if dl k < e then c k else 0) * ω k +
      ∑ k, (if dl k = e then algebraMap F K ((c k).coeff 0) else 0) * ω k := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases lt_trichotomy (dl k) e with h | h | h
  · simp [h, h.ne]
  · rw [eq_C_of_natDegree_le_zero
      (natDegree_le_iff_coeff_eq_zero.2 fun i hi => hc k i (by omega))]
    simp [h]
  · simp [show c k = 0 from Polynomial.ext fun i => by simp [hc k i (by omega)], h.ne',
      not_lt.mpr h.le]

private theorem lower_weight_sum_bound_of_induction {m : ℕ} {t : K} {ω w : Fin (m + 1) → K} {dl : Fin (m + 1) → ℕ} {e : ℕ}
    (IH : ∀ e' < e, ∀ x, weightedSpanBound F t ω dl e' x → weightedSpanBound F t w dl e' x)
    (c : Fin (m + 1) → F[X]) (hc : ∀ k i, e < i + dl k → (c k).coeff i = 0) :
    weightedSpanBound F t w dl e (∑ k, aeval t (if dl k < e then c k else 0) * ω k) := by
  rcases e with _ | e
  · simpa using weighted_span_bound_zero (F := F) t w dl 0
  have hsplit : ∑ k, aeval t (if dl k < e + 1 then c k else 0) * ω k =
      ∑ k, aeval t (if dl k < e + 1 then C ((c k).coeff 0) else 0) * ω k +
        t * ∑ k, aeval t (if dl k < e + 1 then (c k).divX else 0) * ω k := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs
    · conv_lhs => rw [← X_mul_divX_add (c k)]
      simp only [map_add, map_mul, aeval_X, aeval_C]; ring
    · simp
  rw [hsplit]
  refine weightedSpanBound.add ((IH e e.lt_succ_self _ ⟨_, rfl, fun k i hi => ?_⟩).mono e.le_succ)
    (IH e e.lt_succ_self _ ⟨_, rfl, fun k i hi => ?_⟩).mul_parameter <;> split_ifs with hk
  · rw [coeff_C_of_ne_zero (by omega)]
  · simp
  · rw [coeff_divX]; exact hc k (i + 1) (by omega)
  · simp

private theorem weighted_span_of_surjective_blocks {m : ℕ} (t : K) (ω w : Fin (m + 1) → K) (dl : Fin (m + 1) → ℕ)
    (C : Fin (m + 1) → Fin (m + 1) → F[X]) (hw : ∀ l, w l = ∑ k, aeval t (C l k) * ω k)
    (hC : ∀ l k i, dl l < i + dl k → (C l k).coeff i = 0)
    (htop : ∀ (e : ℕ) (a : Fin (m + 1) → F), ∃ x : Fin (m + 1) → F, ∀ k, dl k = e →
      ∑ l ∈ Finset.univ.filter (fun l => dl l = e), x l * (C l k).coeff 0 = a k) :
    ∀ e x, weightedSpanBound F t ω dl e x → weightedSpanBound F t w dl e x := by
  refine fun e => Nat.strong_induction_on e fun e IH => ?_
  rintro x ⟨c, rfl, hc⟩
  obtain ⟨outsidePoint, hxv⟩ := htop e (fun k => (c k).coeff 0)
  have hSumCoeffZero : ∑ k, (if dl k = e then algebraMap F K ((c k).coeff 0) else 0) * ω k =
      ∑ l ∈ Finset.univ.filter (fun l => dl l = e), algebraMap F K (outsidePoint l) * w l +
      ∑ l ∈ Finset.univ.filter (fun l => dl l = e), algebraMap F K (-outsidePoint l) *
        ∑ k, aeval t (if dl k < e then C l k else 0) * ω k := by
    have h1 : ∀ l ∈ Finset.univ.filter (fun l => dl l = e),
        algebraMap F K (outsidePoint l) * w l + algebraMap F K (-outsidePoint l) *
          ∑ k, aeval t (if dl k < e then C l k else 0) * ω k =
        ∑ k, (if dl k = e then algebraMap F K (outsidePoint l * (C l k).coeff 0) else 0) * ω k := by
      intro l hl
      have hl' := (Finset.mem_filter.mp hl).2
      rw [hw l, split_sum_by_top_weight t ω dl e (C l) (fun k i h => hC l k i (by omega)), map_neg]
      rw [show ∀ a S₁ S₂ : K, a * (S₁ + S₂) + -a * S₁ = a * S₂ from fun _ _ _ => by ring,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp [map_mul, mul_assoc]
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : dl k = e
    · simp only [hk, ↓reduceIte]; rw [← Finset.sum_mul, ← map_sum, hxv k hk]
    · simp [hk]
  rw [split_sum_by_top_weight t ω dl e c hc, hSumCoeffZero]
  refine weightedSpanBound.add (lower_weight_sum_bound_of_induction IH c hc) (weightedSpanBound.add
    (weightedSpanBound_sum _ _ fun l hl => weightedSpanBound.smul _ ?_) (weightedSpanBound_sum _ _ fun l hl => weightedSpanBound.smul _ ?_))
  all_goals have hl' := (Finset.mem_filter.mp hl).2
  · exact hl' ▸ weighted_span_bound_generator (F := F) t w dl l
  · exact lower_weight_sum_bound_of_induction IH (C l) (fun k i h => hC l k i (by omega))

private theorem span_inclusions_of_weighted_bounds {m : ℕ} {t : K} (ht : t ≠ 0) (ω w : Fin (m + 1) → K)
    (dl : Fin (m + 1) → ℕ) (h : ∀ l, weightedSpanBound F t w dl (dl l) (ω l)) :
    (∀ c : Fin (m + 1) → F[X], ∃ c' : Fin (m + 1) → F[X],
      ∑ l, aeval t (c l) * ω l = ∑ l, aeval t (c' l) * w l) ∧
    (∀ c : Fin (m + 1) → F[X], ∃ c' : Fin (m + 1) → F[X],
      ∑ l, aeval t⁻¹ (c l) * (ω l / t ^ dl l) = ∑ l, aeval t⁻¹ (c' l) * (w l / t ^ dl l)) ∧
    ∀ l, ω l ∈ Submodule.span F⟮t⟯ (Set.range w) := by
  choose a ha hCoeffBound using h
  have hr : ∀ l k, ∃ r : F[X],
      aeval t⁻¹ r * (w k / t ^ dl k) = aeval t (a l k) * w k / t ^ dl l := by
    intro l k
    have hIndexWeightEq : (a l k * X ^ dl k).natDegree ≤ dl l :=
      natDegree_le_iff_coeff_eq_zero.2 fun j hj => by
        rw [coeff_mul_X_pow']; split_ifs; exacts [hCoeffBound l k _ (by omega), rfl]
    have key := aeval_reflect_inv_mul_pow ht (a l k * X ^ dl k) (dl l) hIndexWeightEq
    rw [map_mul, map_pow, aeval_X] at key
    refine ⟨reflect (dl l) (a l k * X ^ dl k), ?_⟩
    have := pow_ne_zero (dl k) ht; have := pow_ne_zero (dl l) ht
    field_simp
    simp only [one_div]
    linear_combination w k * key
  choose r hr using hr
  refine ⟨fun c => ⟨fun k => ∑ l, c l * a l k, ?_⟩, fun c => ⟨fun k => ∑ l, c l * r l k, ?_⟩, ?_⟩
  · simp only [map_sum, map_mul, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => by
      rw [ha l, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  · simp only [map_sum, map_mul, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [ha l, Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [mul_assoc, hr l k, mul_div_assoc]
  · intro l; rw [ha l]
    refine Submodule.sum_mem _ fun k _ => ?_
    have : aeval t (a l k) = algebraMap F⟮t⟯ K (aeval (AdjoinSimple.gen F t) (a l k)) := by
      rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
    rw [this, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

private theorem exists_top_weight_generators (𝓑 : IntegralBasisData F K)
    (hA : ∀ f : K, IsIntegral (Algebra.adjoin F {𝓑.t}) f →
      ∃ c : Fin (𝓑.m + 1) → F[X], f = ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l)
    (hB : ∀ f : K, IsIntegral (Algebra.adjoin F {𝓑.t⁻¹}) f →
      ∃ c : Fin (𝓑.m + 1) → F[X], f = ∑ l, aeval 𝓑.t⁻¹ (c l) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l))
    (s : Finset K) (e : ℕ) (hs1 : ∀ b ∈ s, b ∈ riemannRochSpace F 𝓑.t e)
    (hSqrtLe4 : ∀ x ∈ riemannRochSpace F 𝓑.t e, x ∈ Submodule.span F (s : Set K)) :
    ∃ (β : Fin (𝓑.m + 1) → K) (C : Fin (𝓑.m + 1) → Fin (𝓑.m + 1) → F[X]),
      (∀ l, 𝓑.d l = e → β l ∈ s ∧ β l = ∑ k, aeval 𝓑.t (C l k) * 𝓑.ω k ∧
        ∀ k i, e < i + 𝓑.d k → (C l k).coeff i = 0) ∧
      ∀ a : Fin (𝓑.m + 1) → F, ∃ x : Fin (𝓑.m + 1) → F, ∀ k, 𝓑.d k = e →
        ∑ l ∈ Finset.univ.filter (fun l => 𝓑.d l = e), x l * (C l k).coeff 0 = a k := by
  classical
  choose! finalCost hcb hRepresentation using fun b hb => weighted_bound_of_integrality 𝓑 hA hB (hs1 b hb)
  let I := {k : Fin (𝓑.m + 1) // 𝓑.d k = e}
  let top : K → I → F := fun b k => (finalCost b k.1).coeff 0
  have hSpan : Submodule.span F (top '' (s : Set K)) = ⊤ := by
    rw [eq_top_iff, ← (Pi.basisFun F I).span_eq, Submodule.span_le]
    rintro _ ⟨k₀, rfl⟩
    obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.mp (hSqrtLe4 _ (k₀.2 ▸ basis_mem_integral_slice 𝓑 k₀.1))
    have hc := polynomial_coordinates_unique2 𝓑 (fun k => ∑ b ∈ s, C (f b) * finalCost b k)
      (fun k => if k = k₀.1 then 1 else 0) (by
        rw [show (∑ l, aeval 𝓑.t (if l = k₀.1 then (1 : F[X]) else 0) * 𝓑.ω l) = 𝓑.ω k₀.1 by
          simp, ← hf]
        simp only [map_sum, map_mul, aeval_C, Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [(congrArg (f b • ·) (hcb b hb) : f b • b = _), Finset.smul_sum]
        simp [Algebra.smul_def])
    have hVal2 : Pi.single k₀ (1 : F) = ∑ b ∈ s, f b • top b := by
      funext k
      have := congrArg (fun p => p.coeff 0) (congrFun hc k.1)
      simp only [finsetSum_coeff, coeff_C_mul] at this
      simp [top, this, Pi.single_apply, Subtype.val_inj, apply_ite (fun p : F[X] => p.coeff 0)]
    rw [Pi.basisFun_apply, hVal2]
    exact Submodule.sum_mem _ fun b hb =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, hb, rfl⟩)
  obtain ⟨T, hTs, hSpan6, hLinearIndependent⟩ := exists_linearIndependent F (top '' (s : Set K))
  have : Fintype T := ((s.finite_toSet.image top).subset hTs).fintype
  let 𝔟 : Basis T F (I → F) := Basis.mk hLinearIndependent (by simp [hSpan6, hSpan])
  let σ : I ≃ T := Fintype.equivOfCardEq ((Module.finrank_eq_card_basis 𝔟).symm.trans
    (Module.finrank_fintype_fun_eq_card F)).symm
  choose choice2 hChoice5 hbTop using fun i : I => hTs (σ i).2
  let other2 : Basis I F (I → F) := 𝔟.reindex σ.symm
  have hOtherEqTop : ∀ i, other2 i = top (choice2 i) := fun i => by simp [other2, 𝔟, hbTop]
  refine ⟨fun l => if h : 𝓑.d l = e then choice2 ⟨l, h⟩ else 0,
    fun l k => if h : 𝓑.d l = e then finalCost (choice2 ⟨l, h⟩) k else 0, fun l hl => ?_, fun a => ?_⟩
  · simp only [hl, dite_true]
    exact ⟨hChoice5 _, hcb _ (hChoice5 _), hRepresentation _ (hChoice5 _)⟩
  · refine ⟨fun l => if h : 𝓑.d l = e then other2.repr (fun k : I => a k.1) ⟨l, h⟩ else 0,
      fun k hk => ?_⟩
    have key := congrFun (other2.sum_repr (fun k : I => a k.1)) ⟨k, hk⟩
    rw [Finset.sum_subtype _ (p := fun l => 𝓑.d l = e) (fun l => by simp)]
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hOtherEqTop] at key
      rw [← key]
      exact Finset.sum_congr rfl fun i _ => by simp only [i.2, dite_true, top]

private theorem trace_eq_first_coord_mul_finrank (𝓑 : IntegralBasisData F K) (c : Fin (𝓑.m + 1) → F[X]) :
    Algebra.trace F⟮𝓑.t⟯ K (∑ k, aeval 𝓑.t (c k) * 𝓑.ω k) =
      aeval (AdjoinSimple.gen F 𝓑.t) (c 0) * (finrank F⟮𝓑.t⟯ K : F⟮𝓑.t⟯) := by
  simp_rw [← coe_aeval_adjoin_gen 𝓑.t, ← IntermediateField.algebraMap_apply, ← Algebra.smul_def,
    map_sum, map_smul, smul_eq_mul]
  rw [Finset.sum_eq_single 0 (fun k _ hk => by rw [𝓑.trace_pow_eq k hk, mul_zero]) (by simp),
    𝓑.atZero, ← map_one (algebraMap F⟮𝓑.t⟯ K), Algebra.trace_algebraMap, nsmul_eq_mul, mul_one]

private theorem normalized_trace_eq_first_coord [CharZero F] (𝓑 : IntegralBasisData F K) (c : Fin (𝓑.m + 1) → F[X]) :
    ((Algebra.trace F⟮𝓑.t⟯ K (∑ k, aeval 𝓑.t (c k) * 𝓑.ω k) : F⟮𝓑.t⟯) : K) /
      (finrank F⟮𝓑.t⟯ K : K) = aeval 𝓑.t (c 0) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have hNonzero : (finrank F⟮𝓑.t⟯ K : K) ≠ 0 :=
    Nat.cast_ne_zero.2 (by rw [finrank_eq_card_basis 𝓑.ω]; simp)
  rw [trace_eq_first_coord_mul_finrank, IntermediateField.coe_mul, coe_aeval_adjoin_gen,
    show ((finrank F⟮𝓑.t⟯ K : F⟮𝓑.t⟯) : K) = finrank F⟮𝓑.t⟯ K from map_natCast (F⟮𝓑.t⟯).val _,
    mul_div_assoc, div_self hNonzero, mul_one]

private theorem trace_zero_of_first_coord_zero (𝓑 : IntegralBasisData F K) (c : Fin (𝓑.m + 1) → F[X]) (hc : c 0 = 0) :
    Algebra.trace F⟮𝓑.t⟯ K (∑ k, aeval 𝓑.t (c k) * 𝓑.ω k) = 0 := by
  rw [trace_eq_first_coord_mul_finrank, hc, map_zero, zero_mul]

theorem basis_replacement_of_lattice_basis : PoleSpaceBasisFromTwoChartExistence := by
  intro hex F K _ _ _ _ P t y D s hK hP hMon hy hs
  obtain ⟨𝓑, rfl, hA, hB⟩ := hex F K hK t hP.transcendental
  have hPos12 : 𝓑.t ≠ 0 := 𝓑.transcendental.ne_zero
  have hD : ∀ l, 𝓑.d l ≤ D := basis_weight_le_of_integral_powers 𝓑 hA hB P y D hP hMon hy
  have hch : ∀ e, ∃ (β : Fin (𝓑.m + 1) → K) (C : Fin (𝓑.m + 1) → Fin (𝓑.m + 1) → F[X]),
      e ≤ D → ((∀ l, 𝓑.d l = e → β l ∈ s e ∧ β l = ∑ k, aeval 𝓑.t (C l k) * 𝓑.ω k ∧
        ∀ k i, e < i + 𝓑.d k → (C l k).coeff i = 0) ∧
      ∀ a : Fin (𝓑.m + 1) → F, ∃ x : Fin (𝓑.m + 1) → F, ∀ k, 𝓑.d k = e →
        ∑ l ∈ Finset.univ.filter (fun l => 𝓑.d l = e), x l * (C l k).coeff 0 = a k) := by
    intro e
    by_cases he : e ≤ D
    · obtain ⟨β, C, h1, h2⟩ := exists_top_weight_generators 𝓑 hA hB (s e) e (hs e he).1 (hs e he).2
      exact ⟨β, C, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, 0, fun h => absurd h he⟩
  choose β C hBetaBound7 using hch
  let C' : Fin (𝓑.m + 1) → Fin (𝓑.m + 1) → F[X] := fun l k =>
    if l = 0 then (if k = 0 then 1 else 0) else (if k = 0 then 0 else C (𝓑.d l) l k)
  let w : Fin (𝓑.m + 1) → K := fun l => ∑ k, aeval 𝓑.t (C' l k) * 𝓑.ω k
  have hC' : ∀ l k i, 𝓑.d l < i + 𝓑.d k → (C' l k).coeff i = 0 := by
    intro l k i h
    by_cases hl : l = 0 <;> by_cases hk : k = 0
    · subst hl hk; rw [𝓑.d_zero] at h; simp [C', coeff_one, show i ≠ 0 by omega]
    · simp [C', hl, hk]
    · simp [C', hl, hk]
    · simp only [C', hl, hk, ite_false]; exact ((hBetaBound7 (𝓑.d l) (hD l)).1 l rfl).2.2 k i h
  have htop : ∀ (e : ℕ) (a : Fin (𝓑.m + 1) → F), ∃ x : Fin (𝓑.m + 1) → F, ∀ k, 𝓑.d k = e →
      ∑ l ∈ Finset.univ.filter (fun l => 𝓑.d l = e), x l * (C' l k).coeff 0 = a k := by
    intro e a
    by_cases he0 : e = 0
    · subst he0
      refine ⟨a, fun k hk => ?_⟩
      have hkReal : k = 0 := by
        by_contra h
        exact absurd hk (Nat.pos_iff_ne_zero.1 (𝓑.d_pos k h))
      subst hkReal
      rw [Finset.sum_eq_single 0]
      · simp [C']
      · intro l hl hLowerBound
        exact absurd (Finset.mem_filter.1 hl).2 (Nat.pos_iff_ne_zero.1 (𝓑.d_pos l hLowerBound))
      · intro h
        exact (h (by simp [𝓑.d_zero])).elim
    · by_cases hELeD : e ≤ D
      · obtain ⟨x, hx⟩ := (hBetaBound7 e hELeD).2 a
        refine ⟨x, fun k hk => ?_⟩
        rw [← hx k hk]
        refine Finset.sum_congr rfl fun l hl => ?_
        have hl' := (Finset.mem_filter.1 hl).2
        have hLowerBound : l ≠ 0 := fun h => he0 (by rw [← hl', h, 𝓑.d_zero])
        have hkReal : k ≠ 0 := fun h => he0 (by rw [← hk, h, 𝓑.d_zero])
        simp only [C', hLowerBound, hkReal, ite_false, hl']
      · exact ⟨0, fun k hk => absurd (hk ▸ hD k) hELeD⟩
  have hAux := weighted_span_of_surjective_blocks 𝓑.t 𝓑.ω w 𝓑.d C' (fun l => rfl) hC' htop
  have hnew : ∀ l, weightedSpanBound F 𝓑.t 𝓑.ω 𝓑.d (𝓑.d l) (w l) := fun l => ⟨C' l, rfl, hC' l⟩
  obtain ⟨hApprox, hBt, homogeneous_eq_span_variable_pow⟩ := span_inclusions_of_weighted_bounds hPos12 𝓑.ω w 𝓑.d
    (fun l => hAux _ _ (weighted_span_bound_generator 𝓑.t 𝓑.ω 𝓑.d l))
  have hle : ⊤ ≤ Submodule.span F⟮𝓑.t⟯ (Set.range w) := by
    rw [← 𝓑.ω.span_eq]
    exact Submodule.span_le.2 (by rintro _ ⟨l, rfl⟩; exact homogeneous_eq_span_variable_pow l)
  have hcard : Fintype.card (Fin (𝓑.m + 1)) = finrank F⟮𝓑.t⟯ K :=
    (finrank_eq_card_basis 𝓑.ω).symm
  let ω' := basisOfTopLeSpanOfCardEqFinrank w hle hcard
  have hOmega : ⇑ω' = w := coe_basisOfTopLeSpanOfCardEqFinrank _ _ _
  have : FiniteDimensional F⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
  have : CharZero F⟮𝓑.t⟯ := charZero_of_injective_algebraMap (algebraMap F F⟮𝓑.t⟯).injective
  have : Algebra.IsSeparable F⟮𝓑.t⟯ K := Algebra.IsSeparable.of_integral _ _
  have hnd := traceForm_nondegenerate F⟮𝓑.t⟯ K
  have hEvalEq4 : ∀ l l', ∃ c : Fin (𝓑.m + 1) → F[X], w l * w l' = ∑ a, aeval 𝓑.t (c a) * w a ∧
      ∀ a i, 𝓑.d l + 𝓑.d l' < i + 𝓑.d a → (c a).coeff i = 0 :=
    fun l l' => hAux _ _ (weightedSpanBound.mul 𝓑 (hnew l) (hnew l'))
  choose of_has_mono hUnitTerm hDegreeBound22 using hEvalEq4
  have hw0 : w 0 = 1 := by simp [w, C', Fin.sum_univ_succ, Fin.succ_ne_zero, 𝓑.atZero]
  have hOmega2 : ω' 0 = 1 := by rw [hOmega, hw0]
  refine ⟨⟨𝓑.t, 𝓑.transcendental, 𝓑.m, ω', 𝓑.d, hOmega2, 𝓑.d_zero, 𝓑.d_pos, ?_, of_has_mono,
      ?_, ?_, (Algebra.traceForm F⟮𝓑.t⟯ K).dualBasis hnd ω', ?_, 𝓑.D, 𝓑.hTrans4⟩,
    rfl, ?_, ?_, hD, hOmega2, ?_⟩
  · exact fun l hl => by rw [hOmega]; exact trace_zero_of_first_coord_zero 𝓑 (C' l) (by simp [C', hl])
  · exact fun l l' => by rw [hOmega]; exact hUnitTerm l l'
  · intro l l' a hNonzero
    by_contra h
    have := hDegreeBound22 l l' a (of_has_mono l l' a).natDegree (by omega)
    exact hNonzero (Polynomial.leadingCoeff_eq_zero.1 this)
  · intro l l'
    rw [← Algebra.traceForm_apply]
    exact LinearMap.BilinForm.apply_dualBasis_right hnd (Algebra.traceForm_isSymm _) ω' l l'
  · intro f hf
    obtain ⟨c, rfl⟩ := hA f hf
    obtain ⟨c', hc'⟩ := hApprox c
    exact ⟨c', by rw [hc']; simp only [hOmega]⟩
  · intro f hf
    obtain ⟨c, rfl⟩ := hB f hf
    obtain ⟨c', hc'⟩ := hBt c
    exact ⟨c', by rw [hc']; simp only [hOmega]⟩
  · intro l hl
    have hb := (hBetaBound7 (𝓑.d l) (hD l)).1 l rfl
    refine ⟨β (𝓑.d l) l, hb.1, ?_⟩
    rw [hP.natDegree_eq, hb.2.1, normalized_trace_eq_first_coord, hOmega]
    simp only [w, C', hl, ite_false]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ (fun k => aeval 𝓑.t (C (𝓑.d l) l k) * 𝓑.ω k)]
    simp [Fin.succ_ne_zero, 𝓑.atZero]

end ArithmeticResults.Curves2
