/- Reading edition
Combines determinant and polynomial evaluation height estimates with iterated growth
bounds and pointwise evaluation identities to derive bounds for curve points.
-/

module
public import P.Consequences.I.IteratedDerivativeResidueIntegrality
public import P.Consequences.N.NormalizedHeightsAndPrimeSupport

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open NumberField Module Polynomial ArithmeticCore.V ArithmeticCore.V.Vojta StatementData

namespace CurvePointBounds

section EffectiveMixedShimuraModelForm
variable {F : Type} [Field F] [NumberField F]

private theorem log_two_le_one2 : Real.log 2 ≤ 1 := by
  have := Real.log_two_lt_d9
  norm_num at this
  linarith

private theorem ht_sum_le_sum_add_log_two6 {ι : Type} (s : Finset ι) (f : ι → F) :
    ht (∑ i ∈ s, f i) ≤ ∑ i ∈ s, (ht (f i) + Real.log 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [ht_add_le (f a) (∑ i ∈ s, f i)]

private theorem ht_prod_le_sum {ι : Type} (s : Finset ι) (f : ι → F) :
    ht (∏ i ∈ s, f i) ≤ ∑ i ∈ s, ht (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    linarith [ht_mul_le (f a) (∏ i ∈ s, f i)]

private theorem ht_nat_cast_le7 (n : ℕ) : ht (n : F) ≤ n := by
  have h := ht_intCast2 (F := F) (n : ℤ)
  rw [Int.cast_natCast] at h
  rw [h]
  have h1 : (0 : ℝ) < max |((n : ℤ) : ℝ)| 1 := lt_max_of_lt_right one_pos
  refine (Real.log_le_sub_one_of_pos h1).trans ?_
  push_cast
  rw [abs_of_nonneg (Nat.cast_nonneg n)]
  rcases le_total (n : ℝ) 1 with h2 | h2
  · rw [max_eq_right h2]; simp
  · rw [max_eq_left h2]; linarith

private theorem ht_det_le_of_entry_bound {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι F) {h : ℝ}
    (hA : ∀ i j, ht (A i j) ≤ h) :
    ht A.det ≤ (Fintype.card ι).factorial * (Fintype.card ι * h + 1) := by
  rw [Matrix.det_apply]
  refine (ht_sum_le_sum_add_log_two6 _ _).trans ?_
  have hValLe7 : ∀ σ : Equiv.Perm ι,
      ht (Equiv.Perm.sign σ • ∏ i, A (σ i) i) + Real.log 2 ≤ Fintype.card ι * h + 1 := by
    intro σ
    have hp : ht (∏ i, A (σ i) i) ≤ Fintype.card ι * h := by
      refine (ht_prod_le_sum _ _).trans ?_
      calc ∑ i, ht (A (σ i) i) ≤ ∑ _i : ι, h := Finset.sum_le_sum fun i _ => hA _ _
        _ = Fintype.card ι * h := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hs : ht (Equiv.Perm.sign σ • ∏ i, A (σ i) i) = ht (∏ i, A (σ i) i) := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e
      · rw [e, one_smul]
      · rw [e, Units.neg_smul, one_smul, ht_neg]
    rw [hs]
    linarith [log_two_le_one2]
  calc _ ≤ ∑ _σ : Equiv.Perm ι, ((Fintype.card ι : ℝ) * h + 1) :=
        Finset.sum_le_sum fun σ _ => hValLe7 σ
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

private theorem ht_eval_le_of_coeff_bound2 {p : F[X]} {s : ℕ} {H : ℝ} (hH : 0 ≤ H) (hp : p.natDegree ≤ s)
    (hc : ∀ j, ht (p.coeff j) ≤ H) {c : F} (hcHAux : ht c ≤ H) :
    ht (p.eval c) ≤ ((s + 1) * (s + 1) : ℕ) * (1 + H) := by
  rw [eval_eq_sum_range' (n := s + 1) (by omega)]
  refine (ht_sum_le_sum_add_log_two6 _ _).trans ?_
  have hValLe7 : ∀ i ∈ Finset.range (s + 1),
      ht (p.coeff i * c ^ i) + Real.log 2 ≤ ((s + 1 : ℕ) : ℝ) * (1 + H) := by
    intro i hi
    have hi' : (i : ℝ) ≤ s := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 := ht_mul_le (p.coeff i) (c ^ i)
    rw [ht_pow] at h1
    have h2 := hc i
    have h0 := ht_nonneg c
    have h3 : (i : ℝ) * ht c ≤ s * H := by nlinarith
    have := log_two_le_one2
    push_cast
    nlinarith
  calc _ ≤ ∑ i ∈ Finset.range (s + 1), (((s + 1 : ℕ) : ℝ) * (1 + H)) := Finset.sum_le_sum hValLe7
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

end EffectiveMixedShimuraModelForm

section SumProduct4

private theorem iterate_le_iterate_succ {G : ℕ → ℕ} (hG : Good G) (i b : ℕ) : G^[i] b ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  refine le_trans ?_ (hG.2 _)
  set Y := G^[i] b
  calc Y ≤ Y + 2 := by omega
    _ = (Y + 2) ^ 1 := (pow_one _).symm
    _ ≤ (Y + 2) ^ (Y + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem iterate_mono4 {G : ℕ → ℕ} (hG : Good G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  induction j with
  | zero => rw [Nat.le_zero.mp h]
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with h' | h'
    · exact (ih (by omega)).trans (iterate_le_iterate_succ hG j b)
    · rw [le_antisymm h h']

private theorem le_iterate_of_le_of_le2 {G : ℕ → ℕ} (hG : Good G) {x i j b : ℕ} (hx : x ≤ G^[i] b) (h : i ≤ j) :
    x ≤ G^[j] b :=
  hx.trans (iterate_mono4 hG h b)

private theorem pow_le_iterate_max_succ2 {G : ℕ → ℕ} (hG : Good G) {x y i j b : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : x ^ y ≤ G^[max i j + 1] b := by
  rw [Function.iterate_succ_apply']
  refine le_trans ?_ (hG.2 _)
  have hx' := le_iterate_of_le_of_le2 hG hx (le_max_left i j)
  have hy' := le_iterate_of_le_of_le2 hG hy (le_max_right i j)
  set Y := G^[max i j] b
  calc x ^ y ≤ (Y + 2) ^ y := Nat.pow_le_pow_left (by omega) _
    _ ≤ (Y + 2) ^ (Y + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem mul_le_iterate_max_succ3 {G : ℕ → ℕ} (hG : Good G) {x y i j b : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : x * y ≤ G^[max i j + 1] b := by
  rw [Function.iterate_succ_apply']
  refine le_trans ?_ (hG.2 _)
  have hx' := le_iterate_of_le_of_le2 hG hx (le_max_left i j)
  have hy' := le_iterate_of_le_of_le2 hG hy (le_max_right i j)
  set Y := G^[max i j] b
  calc x * y ≤ (Y + 2) * (Y + 2) := Nat.mul_le_mul (by omega) (by omega)
    _ = (Y + 2) ^ 2 := by ring
    _ ≤ (Y + 2) ^ (Y + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem add_le_iterate_max_succ3 {G : ℕ → ℕ} (hG : Good G) {x y i j b : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : x + y ≤ G^[max i j + 1] b := by
  rw [Function.iterate_succ_apply']
  refine le_trans ?_ (hG.2 _)
  have hx' := le_iterate_of_le_of_le2 hG hx (le_max_left i j)
  have hy' := le_iterate_of_le_of_le2 hG hy (le_max_right i j)
  set Y := G^[max i j] b
  calc x + y ≤ (Y + 2) * (Y + 2) := by nlinarith
    _ = (Y + 2) ^ 2 := by ring
    _ ≤ (Y + 2) ^ (Y + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem le_second_iterate_of_le_46656 {G : ℕ → ℕ} (hG : Good G) {c : ℕ} (hc : c ≤ 46656) (b : ℕ) :
    c ≤ G^[2] b := by
  have h1 : 4 ≤ G^[1] b := by
    rw [Function.iterate_one]
    refine le_trans ?_ (hG.2 b)
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) _
      _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [Function.iterate_succ_apply']
  refine le_trans ?_ (hG.2 _)
  calc c ≤ 6 ^ 6 := hc.trans (by norm_num)
    _ ≤ (G^[1] b + 2) ^ 6 := Nat.pow_le_pow_left (by omega) _
    _ ≤ (G^[1] b + 2) ^ (G^[1] b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem count_and_factorial_le_growth_iterate {G : ℕ → ℕ} (hG : Good G) (g : ℕ) :
    g ^ 3 * (2 * g + 1) + g * (2 * g + 3) + 2 ≤ G^[99] g ∧
      g.factorial * (g * (2 * g + 1) ^ 2 + 1) + g + 1 ≤ G^[99] g := by
  have hg0 : g ≤ G^[0] g := le_rfl
  have c1 := le_second_iterate_of_le_46656 hG (c := 1) (by norm_num) g
  have c2 := le_second_iterate_of_le_46656 hG (c := 2) (by norm_num) g
  have finiteness_branch_of_auxiliary_results := le_second_iterate_of_le_46656 hG (c := 3) (by norm_num) g
  have hA := add_le_iterate_max_succ3 hG (add_le_iterate_max_succ3 hG (mul_le_iterate_max_succ3 hG
      (pow_le_iterate_max_succ2 hG hg0 finiteness_branch_of_auxiliary_results)
    (add_le_iterate_max_succ3 hG (mul_le_iterate_max_succ3 hG c2 hg0) c1)) (mul_le_iterate_max_succ3 hG hg0
        (add_le_iterate_max_succ3 hG (mul_le_iterate_max_succ3 hG c2 hg0) finiteness_branch_of_auxiliary_results))) c2
  have hFactor2 := (Nat.factorial_le_pow g).trans (pow_le_iterate_max_succ2 hG hg0 hg0)
  have hB := add_le_iterate_max_succ3 hG (add_le_iterate_max_succ3 hG (mul_le_iterate_max_succ3 hG hFactor2
      (add_le_iterate_max_succ3 hG (mul_le_iterate_max_succ3 hG hg0
    (pow_le_iterate_max_succ2 hG (add_le_iterate_max_succ3 hG (mul_le_iterate_max_succ3 hG c2 hg0) c1) c2)) c1)) hg0) c1
  exact ⟨le_iterate_of_le_of_le2 hG hA (by norm_num), le_iterate_of_le_of_le2 hG hB (by norm_num)⟩

end SumProduct4

section Values
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem value_pow_mul (hV : PlaceResidueProperties) (O : points2 F K) {x d : K} (hx : x ∈ O.1)
    (hd : d ∈ O.1) (i : ℕ) : residueValue O (x ^ i * d) = residueValue O x ^ i * residueValue O d := by
  obtain ⟨φ, hφ, -, -⟩ := (hV F K).1 O
  have hxi : x ^ i ∈ O.1 := pow_mem hx i
  rw [← hφ ⟨x ^ i * d, mul_mem hxi hd⟩, ← hφ ⟨x, hx⟩, ← hφ ⟨d, hd⟩, ← map_pow, ← map_mul]
  rfl

end Values

end CurvePointBounds

open CurvePointBounds DerivResidueIntegrality in
theorem point_bounds_of_function_arithmetic : CurvePointBoundsReduction := by
  intro hV _ G G' hL _ F K _ _ _ _ 𝓑 P₀ y g H q hS hP hN
  classical
  have hG := hL.1
  obtain ⟨hCount2, hfac⟩ := count_and_factorial_le_growth_iterate hG g
  have hm : 𝓑.m + 1 ≤ g := by
    have h1 := hS.degree.1
    rw [hS.model.natDegree_eq, Module.finrank_eq_card_basis 𝓑.ω, Fintype.card_fin] at h1
    exact h1
  have hd : ∀ l l' a, (𝓑.table l l' a).natDegree ≤ 2 * g := by
    intro l l' a
    by_cases h : 𝓑.table l l' a = 0
    · simp [h]
    · have := 𝓑.tableBound l l' a h
      have := hS.hSuccDegreeLePow l
      have := hS.hSuccDegreeLePow l'
      omega
  have hcard : Fintype.card 𝓑.Index2 ≤ g := hS.card_le
  have hH : 0 ≤ H := (ht_nonneg _).trans (hS.table 0 0 0 0)
  have hCeilLtSize : ∀ j, 𝓑.t ∈ (q j).1 ∧ ht (residueValue (q j) 𝓑.t) ≤ H := fun j => (hP j).2.2 𝓑.t (Or.inl rfl)
  have hOmegaSpec3 : ∀ j a, 𝓑.ω a ∈ (q j).1 ∧ ht (residueValue (q j) (𝓑.ω a)) ≤ H := fun j a =>
    (hP j).2.2 (𝓑.ω a) (Or.inr (Or.inr (Or.inl ⟨a, rfl⟩)))
  have hqAux : ∀ j a, 𝓑.dual a ∈ (q j).1 ∧ ht (residueValue (q j) (𝓑.dual a)) ≤ H := fun j a =>
    (hP j).2.2 (𝓑.dual a) (Or.inr (Or.inr (Or.inr ⟨a, rfl⟩)))
  set Δ : F → F := fun c => (traceTableDet 𝓑.m 𝓑.table).eval c with hΔ
  set V : Matrix 𝓑.Index2 𝓑.Index2 F := Matrix.of fun j b => residueValue (q j) (𝓑.s b) with hV'
  set S₀ : Finset F := ((Finset.univ : Finset (Fin (𝓑.m + 1) × Fin (𝓑.m + 1) × Fin (𝓑.m + 1))) ×ˢ
    Finset.range (2 * g + 1)).image fun p => (𝓑.table p.1.1 p.1.2.1 p.1.2.2).coeff p.2 with hSZero
  set S₁ : Finset F := {((𝓑.m + 1 : F))⁻¹, V.det⁻¹} with hS₁
  set S₂ : Finset F := Finset.univ.biUnion fun j =>
    ({residueValue (q j) 𝓑.t, (Δ (residueValue (q j) 𝓑.t))⁻¹} ∪ Finset.univ.image fun a => residueValue (q j) (𝓑.ω a)) ∪
      (Finset.range (Fintype.card 𝓑.Index2 + 1)).image fun e => (((e : ℕ) : F) - residueValue (q j) 𝓑.t)⁻¹
    with hS₂
  set bigConst : ℕ := g.factorial * (g * (2 * g + 1) ^ 2 + 1) + g + 1 with hNh
  have hFactorialProdNonneg : (0 : ℝ) ≤ (g.factorial : ℝ) * (g * (2 * g + 1) ^ 2 + 1) := by positivity
  have hgSuccLeBigConst : (g : ℝ) + 1 ≤ bigConst := by rw [hNh]; push_cast; linarith
  have hOneLeBigConst : (1 : ℝ) ≤ bigConst := by have : (0 : ℝ) ≤ g := by positivity
                                                 linarith
  have hfin : ∀ x : F, ht x ≤ bigConst * (1 + H) → ht x ≤ G' g * (1 + H) := fun x hx =>
    hx.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hfac.trans (hL.2 g)) (by linarith))
  refine ⟨(S₀ ∪ S₁ ∪ S₂).filter (· ≠ 0), ?_, ?_, ?_⟩
  ·
    refine (Finset.card_filter_le _ _).trans (le_trans ?_ (hCount2.trans (hL.2 g)))
    have h0 : S₀.card ≤ (𝓑.m + 1) ^ 3 * (2 * g + 1) := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, Finset.card_univ, Finset.card_range]
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring_nf
      rfl
    have h1 : S₁.card ≤ 2 := Finset.card_le_two
    have h2 : S₂.card ≤ Fintype.card 𝓑.Index2 * (2 * g + 3) := by
      have hj : ∀ j, (({residueValue (q j) 𝓑.t, (Δ (residueValue (q j) 𝓑.t))⁻¹} ∪
          Finset.univ.image fun a => residueValue (q j) (𝓑.ω a)) ∪
          (Finset.range (Fintype.card 𝓑.Index2 + 1)).image
            (fun e => (((e : ℕ) : F) - residueValue (q j) 𝓑.t)⁻¹)).card ≤ 2 * g + 3 := by
        intro j
        refine (Finset.card_union_le _ _).trans ?_
        have ha := (Finset.card_union_le ({residueValue (q j) 𝓑.t, (Δ (residueValue (q j) 𝓑.t))⁻¹} : Finset F)
          (Finset.univ.image fun a => residueValue (q j) (𝓑.ω a))).trans
          (Nat.add_le_add Finset.card_le_two Finset.card_image_le)
        have hb := (Finset.card_image_le (s := Finset.range (Fintype.card 𝓑.Index2 + 1))
          (f := fun e => (((e : ℕ) : F) - residueValue (q j) 𝓑.t)⁻¹))
        rw [Finset.card_range] at hb
        rw [Finset.card_univ, Fintype.card_fin] at ha
        omega
      refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun j _ => hj j).trans ?_)
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have h3 : (S₀ ∪ S₁ ∪ S₂).card ≤ S₀.card + S₁.card + S₂.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le S₀ S₁) _)
    have h4 : (𝓑.m + 1) ^ 3 * (2 * g + 1) ≤ g ^ 3 * (2 * g + 1) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm 3)
    have h5 : Fintype.card 𝓑.Index2 * (2 * g + 3) ≤ g * (2 * g + 3) := Nat.mul_le_mul_right _ hcard
    omega
  ·
    intro s hs
    obtain ⟨hs, hs0⟩ := Finset.mem_filter.1 hs
    refine ⟨hs0, hfin s ?_⟩
    rcases Finset.mem_union.1 hs with hs | hs
    · rcases Finset.mem_union.1 hs with hs | hs
      · obtain ⟨⟨⟨l, l', a⟩, j⟩, -, rfl⟩ := Finset.mem_image.1 hs
        exact (hS.table l l' a j).trans (by nlinarith)
      · rcases Finset.mem_insert.1 hs with rfl | hs
        · rw [ht_inv]
          have h1 := ht_nat_cast_le7 (F := F) (𝓑.m + 1)
          push_cast at h1
          have h2 : ((𝓑.m : ℝ) + 1) ≤ g := by exact_mod_cast hm
          nlinarith
        · rw [Finset.mem_singleton.1 hs, ht_inv]
          have hEntryBound : ∀ j b, ht (V j b) ≤ (g + 1) * (1 + H) := by
            intro j b
            have hi : (b.2 : ℕ) ≤ g := by have := hS.hSuccDegreeLePow b.1; omega
            have e : V j b = residueValue (q j) 𝓑.t ^ (b.2 : ℕ) * residueValue (q j) (𝓑.dual b.1) :=
              value_pow_mul hV (q j) (hCeilLtSize j).1 (hqAux j b.1).1 _
            rw [e]
            have h1 := ht_mul_le (residueValue (q j) 𝓑.t ^ (b.2 : ℕ)) (residueValue (q j) (𝓑.dual b.1))
            rw [ht_pow] at h1
            have hi' : ((b.2 : ℕ) : ℝ) ≤ g := by exact_mod_cast hi
            have h2 := (hCeilLtSize j).2
            have h3 := (hqAux j b.1).2
            have h4 := ht_nonneg (residueValue (q j) 𝓑.t)
            nlinarith
          refine (ht_det_le_of_entry_bound V hEntryBound).trans ?_
          have hc : (Fintype.card 𝓑.Index2 : ℝ) ≤ g := by exact_mod_cast hcard
          have hf : ((Fintype.card 𝓑.Index2).factorial : ℝ) ≤ g.factorial := by
            exact_mod_cast Nat.factorial_le hcard
          have hfNeZero2 : (0 : ℝ) < (Fintype.card 𝓑.Index2).factorial := by positivity
          have hg0 : (0 : ℝ) ≤ g := by positivity
          rw [hNh]
          push_cast
          have hA : (Fintype.card 𝓑.Index2 : ℝ) * ((g + 1) * (1 + H)) + 1 ≤
              ((g * (2 * g + 1) ^ 2 + 1 : ℝ)) * (1 + H) := by
            have e1 : (Fintype.card 𝓑.Index2 : ℝ) * ((g + 1) * (1 + H)) ≤ g * ((g + 1) * (1 + H)) :=
              mul_le_mul_of_nonneg_right hc (by positivity)
            have e3 : (g : ℝ) + 1 ≤ (2 * g + 1) ^ 2 := by nlinarith
            have e2 : (g : ℝ) * ((g + 1) * (1 + H)) ≤ g * (2 * g + 1) ^ 2 * (1 + H) := by
              have := mul_le_mul_of_nonneg_right e3 (by positivity : (0 : ℝ) ≤ g * (1 + H))
              nlinarith
            nlinarith
          have hB : (0 : ℝ) ≤ (Fintype.card 𝓑.Index2 : ℝ) * ((g + 1) * (1 + H)) + 1 := by positivity
          nlinarith [Nat.factorial_pos g]
    · obtain ⟨j, -, hs⟩ := Finset.mem_biUnion.1 hs
      rcases Finset.mem_union.1 hs with hs | hs
      · rcases Finset.mem_union.1 hs with hs | hs
        · rcases Finset.mem_insert.1 hs with rfl | hs
          · exact (hCeilLtSize j).2.trans (by nlinarith)
          · rw [Finset.mem_singleton.1 hs, ht_inv, hΔ]
            simp only
            rw [traceTableDet, ← Polynomial.coe_evalRingHom, RingHom.map_det]
            have hEntryBound : ∀ l l', ht (((Polynomial.evalRingHom (residueValue (q j) 𝓑.t)).mapMatrix
                (traceTableMatrix 𝓑.m 𝓑.table)) l l') ≤ ((2 * g + 1) * (2 * g + 1) : ℕ) * (1 + H) :=
              fun l l' => ht_eval_le_of_coeff_bound2 hH (hd l l' 0) (hS.table l l' 0) (hCeilLtSize j).2
            refine (ht_det_le_of_entry_bound _ hEntryBound).trans ?_
            rw [Fintype.card_fin]
            have hc : ((𝓑.m + 1 : ℕ) : ℝ) ≤ g := by exact_mod_cast hm
            have hf : ((𝓑.m + 1).factorial : ℝ) ≤ g.factorial := by
              exact_mod_cast Nat.factorial_le hm
            have hfNeZero2 : (0 : ℝ) < (𝓑.m + 1).factorial := by positivity
            rw [hNh]
            push_cast at hc ⊢
            have hA : ((𝓑.m : ℝ) + 1) * ((2 * g + 1) * (2 * g + 1) * (1 + H)) + 1 ≤
                ((g * (2 * g + 1) ^ 2 + 1 : ℝ)) * (1 + H) := by
              have e1 : ((𝓑.m : ℝ) + 1) * ((2 * g + 1) * (2 * g + 1) * (1 + H)) ≤
                  g * ((2 * g + 1) * (2 * g + 1) * (1 + H)) :=
                mul_le_mul_of_nonneg_right hc (by positivity)
              nlinarith
            have hB : (0 : ℝ) ≤ ((𝓑.m : ℝ) + 1) * ((2 * g + 1) * (2 * g + 1) * (1 + H)) + 1 := by
              positivity
            nlinarith [Nat.factorial_pos g]
        · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hs
          exact (hOmegaSpec3 j a).2.trans (by nlinarith)
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hs
        rw [ht_inv]
        have heBound2 : (e : ℝ) ≤ g := by
          have := Finset.mem_range.1 he
          exact_mod_cast (show e ≤ g by omega)
        have h1 := ht_sub_le ((e : ℕ) : F) (residueValue (q j) 𝓑.t)
        have h2 := ht_nat_cast_le7 (F := F) e
        have h3 := (hCeilLtSize j).2
        have h4 := log_two_le_one2
        nlinarith
  ·
    intro w hw hUpperEstimate3
    have key : ∀ x ∈ S₀ ∪ S₁ ∪ S₂, w x ≤ 1 := fun x hx => by
      by_cases h0 : x = 0
      · rw [h0, map_zero]; exact zero_le_one
      · exact hUpperEstimate3 x (Finset.mem_filter.2 ⟨hx, h0⟩)
    have hT : ∀ l l' a j, w ((𝓑.table l l' a).coeff j) ≤ 1 := by
      intro l l' a j
      by_cases hj : j ≤ 2 * g
      · exact key _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.2
          ⟨((l, l', a), j), Finset.mem_product.2 ⟨Finset.mem_univ _,
            Finset.mem_range.2 (by omega)⟩, rfl⟩)))
      · rw [coeff_eq_zero_of_natDegree_lt (by have := hd l l' a; omega), map_zero]
        exact zero_le_one
    have hm' : w ((𝓑.m + 1 : F))⁻¹ ≤ 1 :=
      key _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _)))
    have growthLabelNode : ∀ j x, x ∈ ({residueValue (q j) 𝓑.t, (Δ (residueValue (q j) 𝓑.t))⁻¹} ∪
        Finset.univ.image fun a => residueValue (q j) (𝓑.ω a)) ∪
          (Finset.range (Fintype.card 𝓑.Index2 + 1)).image
            (fun e => (((e : ℕ) : F) - residueValue (q j) 𝓑.t)⁻¹) → w x ≤ 1 := fun j x hx =>
      key x (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hx⟩))
    have hSlotAdd : ∀ j, w (residueValue (q j) 𝓑.t) ≤ 1 := fun j =>
      growthLabelNode j _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _)))
    have hDeltaBound21 : ∀ j, w (Δ (residueValue (q j) 𝓑.t))⁻¹ ≤ 1 := fun j =>
      growthLabelNode j _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem
        (Finset.mem_singleton_self _))))
    have hOmegaWeightLeOne : ∀ j a, w (residueValue (q j) (𝓑.ω a)) ≤ 1 := fun j a =>
      growthLabelNode j _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.2 ⟨a, Finset.mem_univ _, rfl⟩)))
    refine ⟨fun j b k => (iter_deriv_basis_mem_and_abs_le_one hV 𝓑 y H (q j) (hP j) w hw hT hm' (hSlotAdd j) (hOmegaWeightLeOne j)
      (hDeltaBound21 j) b k).2, hSlotAdd, fun j e he => ?_, ?_⟩
    · exact growthLabelNode j _ (Finset.mem_union_right _ (Finset.mem_image.2
        ⟨e, Finset.mem_range.2 (by omega), rfl⟩))
    · exact key _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_of_mem
        (Finset.mem_singleton_self _))))

end ArithmeticResults.Curves2
