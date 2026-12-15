/- Reading edition
Combines specialization multiplicativity with unit coordinates to prove that at good
finite places each form value is bounded by the maximal coordinate power times a log
Jacobian power.
-/

module
public import P.Arithmetic.U.UnitCoordinatesAtGoodFinitePlace

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveHeights.GaussianChartsFromTransfer
open StatementData NumberField MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.V.AbcCriteria

section Helpers
variable {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F)

private theorem specialization_val_zero : z.val 0 = 0 := by
  simp only [RationalPoint2.val, z.A.zero_mem, dite_true]
  exact map_zero z.φ

private theorem specialization_val_mul {a c : K} (ha : a ∈ z.A) (hc : c ∈ z.A) :
    z.val (a * c) = z.val a * z.val c := by
  simp only [RationalPoint2.val, z.A.mul_mem ha hc, ha, hc, dite_true]
  exact map_mul z.φ ⟨a, ha⟩ ⟨c, hc⟩

private theorem specialization_val_pow {a : K} (ha : a ∈ z.A) (e : ℕ) : z.val (a ^ e) = z.val a ^ e := by
  simp only [RationalPoint2.val, z.A.pow_mem ha e, ha, dite_true]
  exact map_pow z.φ ⟨a, ha⟩ e

end Helpers
variable {G : ℕ → ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}

theorem finite_place_chart_bound (hG : Good G) (hWeightEq3 : HeightTransfer2.ValuationToAbsoluteValueTransfer G)
    (hind : AlgebraicIndependent ℚ (P.x ∘ T)) {g₁ m k t N : ℕ} {u : Fin t → P.K} {f : Fin N → P.K}
    (hF : IsGaussianWitness P m k u f) (hSystem10 : Sized2 P T g₁ m k u f) {F : Type} [Field F] [NumberField F]
    (z : RationalPoint2 P.K F) (hz : ContainsAlgebraicElementsOfSize (G g₁) (P.x ∘ T) z) (w : FinitePlace F)
    (hN : ∀ N' : ℕ, 0 < N' → N' ≤ G g₁ → w (N' : F) = 1)
    (hD : ¬ importedCharts.IsBadFinitePlace P (fun b => z.val (P.x b)) w) :
    ∃ (b : Fin (P.M + 1)) (I : Fin P.n → Fin t), P.logJacobian2 (u ∘ I) ≠ 0 ∧
      (∀ b', w (z.val (P.x b')) ≤ w (z.val (P.x b))) ∧ (∀ l, w (z.val (u (I l))) = 1) ∧
      ∀ i, w (z.val (f i)) ≤ w (z.val (P.x b)) ^ k * w (z.val (P.logJacobian2 (u ∘ I))) ^ m := by
  classical
  have hA : ∀ c, AlgOfSize2 g₁ (P.x ∘ T) c → c ∈ z.A := fun c hc => mem_of_alg_of_size z hG hz hc
  obtain ⟨b, -, hb'⟩ :=
    Finset.exists_max_image Finset.univ (fun b => w (z.val (P.x b))) Finset.univ_nonempty
  have hb : ∀ b', w (z.val (P.x b')) ≤ w (z.val (P.x b)) := fun b' => hb' b' (Finset.mem_univ _)
  obtain ⟨j, hj0, hj1⟩ := exists_good_equation_at_place hG hSystem10 z hz w hD b hb
  let U : Set (Fin t) := {l | w (z.val (u l)) = 1}
  obtain ⟨I₀, hIAux6, hISpec7⟩ := exists_jacobian_unit_coords hG hWeightEq3 hind hF hSystem10 z hz w hN hD
  obtain ⟨I, hIS, hISpec2⟩ := Finset.exists_max_image
    (Finset.univ.filter fun I : Fin P.n → Fin t => (∀ l, I l ∈ U) ∧ P.logJacobian2 (u ∘ I) ≠ 0)
    (fun I => w (z.val (P.logJacobian2 (u ∘ I)))) ⟨I₀, by simpa [U, hIAux6] using hISpec7⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hIS hISpec2
  obtain ⟨hCells2, hI0⟩ := hIS
  refine ⟨b, I, hI0, hb, hCells2, fun i => ?_⟩
  by_cases hfi : f i = 0
  · rw [hfi, specialization_val_zero, map_zero]
    positivity
  obtain ⟨hXMem8, hxNe2⟩ := val_inv_of_bounded z hG hz (hSystem10.coord b).1 (hSystem10.coord b).2 (P.x_ne b)
  obtain ⟨hJi, hJNonneg⟩ := val_inv_of_bounded z hG hz (hSystem10.jac I I).1 (hSystem10.jac I I).2.1 hI0
  have hXValPos : 0 < w (z.val (P.x b)) :=
    lt_of_le_of_ne (apply_nonneg w _) ((map_ne_zero w).2 hxNe2).symm
  have hWeighted : 0 < w (z.val (P.logJacobian2 (u ∘ I))) :=
    lt_of_le_of_ne (apply_nonneg w _) ((map_ne_zero w).2 hJNonneg).symm
  let α := Fin (P.M + 1) ⊕ Unit ⊕ {I' : Fin P.n → Fin t // ∀ l, I' l ∈ U}
  let a : α → P.K := Sum.elim (fun i' => P.x i' / P.x b) (Sum.elim
    (fun _ => (aeval (fun i' => P.x i' / P.x b) (P.g j))⁻¹)
    fun I' => P.logJacobian2 (u ∘ I'.1) / P.logJacobian2 (u ∘ I))
  let c : Option {l : Fin t // l ∉ U} → P.K := fun o => o.elim
    (P.x b ^ k * P.logJacobian2 (u ∘ I) ^ m / f i)
    fun l => if w (z.val (u l.1)) < 1 then u l.1 else (u l.1)⁻¹
  have hcard := hSystem10.card
  have hτ : Fintype.card (coordinateParameterField P T hind).τ ≤ g₁ := by
    change Fintype.card (Fin P.n) ≤ g₁
    rw [Fintype.card_fin]
    omega
  have hα : Fintype.card α ≤ g₁ := by
    have h2 : Fintype.card {I' : Fin P.n → Fin t // ∀ l, I' l ∈ U} ≤ t ^ P.n :=
      (Fintype.card_subtype_le _).trans (by simp)
    simp only [α, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    omega
  have hβ : Fintype.card (Option {l : Fin t // l ∉ U}) ≤ g₁ := by
    have h1 : Fintype.card {l : Fin t // l ∉ U} ≤ t :=
      (Fintype.card_subtype_le _).trans (Fintype.card_fin t).le
    rw [Fintype.card_option]
    omega
  have hsa : ∀ l, AlgOfSize2 g₁ (P.x ∘ T) (a l) := by
    rintro (i' | _ | I')
    · exact hSystem10.ratio i' b
    · exact (hSystem10.form j b).2
    · exact (hSystem10.jac I I'.1).2.2
  have hFourK : ∀ o, AlgOfSize2 g₁ (P.x ∘ T) (c o) := by
    rintro (_ | l)
    · exact hSystem10.quot I b i
    · simp only [c, Option.elim]
      split_ifs
      · exact (hSystem10.unit l.1).1
      · exact (hSystem10.unit l.1).2
  have hA7 : ∀ l, w (z.val (a l)) ≤ 1 := by
    rintro (i' | _ | I')
    · change w (z.val (P.x i' / P.x b)) ≤ 1
      rw [div_eq_mul_inv, specialization_val_mul z (hA _ (hSystem10.coord i').1) (hA _ (hSystem10.coord b).2), hXMem8,
        map_mul, map_inv₀]
      exact mul_inv_le_one_of_le₀ (hb i') hXValPos.le
    · exact hj1
    · change w (z.val (P.logJacobian2 (u ∘ I'.1) / P.logJacobian2 (u ∘ I))) ≤ 1
      by_cases h0 : P.logJacobian2 (u ∘ I'.1) = 0
      · rw [h0, zero_div, specialization_val_zero, map_zero]
        exact zero_le_one
      rw [div_eq_mul_inv, specialization_val_mul z (hA _ (hSystem10.jac I'.1 I).1) (hA _ (hSystem10.jac I I).2.1), hJi,
        map_mul, map_inv₀]
      exact mul_inv_le_one_of_le₀ (hISpec2 I'.1 ⟨I'.2, h0⟩) hWeighted.le
  have hVal2 : ∀ O : ValuationSubring (AlgebraicClosure P.K),
      (∀ q : ℚ, (q : AlgebraicClosure P.K) ∈ O) → (∀ l, algebraMap P.K _ (a l) ∈ O) →
      ∃ o, 1 ≤ O.valuation (algebraMap P.K _ (c o)) := by
    intro O hQ ha
    let valSub := O.comap (algebraMap P.K (AlgebraicClosure P.K))
    have hm : ∀ y, y ∈ valSub ↔ algebraMap P.K _ y ∈ O := fun y => ValuationSubring.mem_comap
    have hQ3 : ∀ q : ℚ, (q : P.K) ∈ valSub := fun q => (hm _).2 (by rw [map_ratCast]; exact hQ q)
    have hb₀ : ∀ i', P.x i' / P.x b ∈ valSub := fun i' => (hm _).2 (ha (Sum.inl i'))
    have hjZero := (hm _).2 (ha (Sum.inr (Sum.inl ())))
    have hI₀ : ∀ I' : Fin P.n → Fin t, (∀ l, I' l ∈ U) → P.logJacobian2 (u ∘ I') ≠ 0 →
        P.logJacobian2 (u ∘ I') / P.logJacobian2 (u ∘ I) ∈ valSub := fun I' h _ =>
      (hm _).2 (ha (Sum.inr (Sum.inr ⟨I', h⟩)))
    rcases normalized_form_mem_or_unit_outside hF valSub hQ3 b hb₀ j hj0 hjZero U I hI0 hI₀ i with
      h | ⟨l, hDimComparison, hLowerBound, hLamBound2, hLogTwo3⟩
    · refine ⟨none, one_le_valuation_of_inv_mem2 O ((map_ne_zero _).2 (div_ne_zero
        (mul_ne_zero (pow_ne_zero _ (P.x_ne b)) (pow_ne_zero _ hI0)) hfi)) ?_⟩
      change (algebraMap P.K _ (P.x b ^ k * P.logJacobian2 (u ∘ I) ^ m / f i))⁻¹ ∈ O
      rw [← map_inv₀, inv_div]
      exact (hm _).1 h
    · refine ⟨some ⟨l, hDimComparison⟩, ?_⟩
      change 1 ≤ O.valuation (algebraMap P.K _ (if w (z.val (u l)) < 1 then u l else (u l)⁻¹))
      split_ifs
      · refine (valuation_eq_one_of_mem_of_inv_mem13 O ((map_ne_zero _).2 hLowerBound) ((hm _).1 hLamBound2) ?_).ge
        rw [← map_inv₀]
        exact (hm _).1 hLogTwo3
      · refine (valuation_eq_one_of_mem_of_inv_mem13 O ((map_ne_zero _).2 (inv_ne_zero hLowerBound))
          ((hm _).1 hLogTwo3) ?_).ge
        rw [← map_inv₀, inv_inv]
        exact (hm _).1 hLamBound2
  obtain ⟨N', hNPrimeBound4, hNPrimeNeZero2, o, ho⟩ :=
    hWeightEq3 (coordinateParameterField P T hind) g₁ _ _ a c ⟨hτ, hα, hsa⟩ ⟨hτ, hβ, hFourK⟩ hVal2 F z w.1 hz hA7
  rw [component_entropy_finite_place, one_mul] at ho
  have h1 : 1 ≤ w (z.val (c o)) := (hN N' hNPrimeNeZero2 hNPrimeBound4).symm.le.trans ho
  rcases o with _ | l
  ·
    have hc : f i * (P.x b ^ k * P.logJacobian2 (u ∘ I) ^ m / f i) =
        P.x b ^ k * P.logJacobian2 (u ∘ I) ^ m := by
      field_simp
    have hxA := hA _ (hSystem10.coord b).1
    have hExists5 := hA _ (hSystem10.jac I I).1
    have hWitness := congrArg (fun y => w (z.val y)) hc
    rw [specialization_val_mul z (hA _ (hSystem10.sec i).1) (hA _ (hSystem10.quot I b i)),
      specialization_val_mul z (z.A.pow_mem hxA k) (z.A.pow_mem hExists5 m), specialization_val_pow z hxA, specialization_val_pow z hExists5,
      map_mul, map_mul, map_pow, map_pow] at hWitness
    rw [← hWitness]
    exact le_mul_of_one_le_right (by positivity) h1
  · exfalso
    have hl : w (z.val (u l.1)) ≠ 1 := l.2
    change 1 ≤ w (z.val (if w (z.val (u l.1)) < 1 then u l.1 else (u l.1)⁻¹)) at h1
    split_ifs at h1 with hlt
    · linarith
    · have hgt : 1 < w (z.val (u l.1)) := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hl)
      have hLowerBound : u l.1 ≠ 0 := by
        intro h0
        rw [h0, specialization_val_zero, map_zero] at hgt
        linarith
      rw [(val_inv_of_bounded z hG hz (hSystem10.unit l.1).1 (hSystem10.unit l.1).2 hLowerBound).1, map_inv₀] at h1
      linarith [inv_lt_one_of_one_lt₀ hgt]

end ArithmeticCore.EffectiveHeights.GaussianChartsFromTransfer
