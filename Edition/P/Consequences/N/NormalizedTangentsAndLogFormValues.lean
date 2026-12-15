/- Reading edition
Shows that chart normalization preserves tangent vectors, expresses logarithmic form
values in normalized coordinates and obtains tangent vectors by differentiating defining
equations.
-/

module
public import P.Consequences.G.GroupLawTransportAcrossEquationSystems
public import P.Consequences.H.HeightControlledChartHomogenization
public import P.Consequences.C.ComparisonOfChartDifferentialFamilies
public import P.Consequences.S.SpecializedEquationAndLawHeightBounds
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open MvPolynomial Module ArithmeticCore.Specialization16 ArithmeticCore.V.Vojta

namespace NormalizedFormTransfer

variable {k : Type} [Field k] {r : ℕ}

private theorem aeval_smul_of_homogeneous {R T σ : Type} [CommSemiring R] [CommSemiring T] [Algebra R T]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : T) (x : σ → T) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  ring

private theorem log_value_eq_normalized_sum {L : Type} [Field L] [Algebra k L] {M : ℕ} {c : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k}
    (hc : ∀ l, (c l).IsHomogeneous M) (b : Fin (r + 1)) {x : Fin (r + 1) → L} (hb : x b ≠ 0)
    (hMemRadical : logValue2 M c ∅ b x x = 0) (y : Fin (r + 1) → L) :
    logValue2 M c ∅ b x y =
      ∑ l, aeval (fun j => x j / x b) (c l) * ((y l * x b - x l * y b) / x b ^ 2) := by
  have hx : x = x b • fun j => x j / x b := funext fun j => by
    simp only [Pi.smul_apply, smul_eq_mul]; field_simp
  have hRealization : ∀ l, aeval x (c l) = x b ^ M * aeval (fun j => x j / x b) (c l) := fun l => by
    conv_lhs => rw [hx]
    exact aeval_smul_of_homogeneous (hc l) _ _
  simp only [logValue2, Finset.notMem_empty, if_false, mul_one] at hMemRadical ⊢
  rw [div_eq_zero_iff, or_iff_left (pow_ne_zero _ hb)] at hMemRadical
  simp only [hRealization] at hMemRadical ⊢
  have hRadLe : ∑ l, aeval (fun j => x j / x b) (c l) * x l = 0 := by
    have : ∑ l, x b ^ M * aeval (fun j => x j / x b) (c l) * x l =
        x b ^ M * ∑ l, aeval (fun j => x j / x b) (c l) * x l := by
      rw [Finset.mul_sum]; simp only [mul_assoc]
    rw [this, mul_eq_zero, or_iff_right (pow_ne_zero _ hb)] at hMemRadical
    exact hMemRadical
  have hsplit : ∑ l, aeval (fun j => x j / x b) (c l) * ((y l * x b - x l * y b) / x b ^ 2) =
      (∑ l, aeval (fun j => x j / x b) (c l) * y l) / x b -
        y b / x b ^ 2 * ∑ l, aeval (fun j => x j / x b) (c l) * x l := by
    rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    field_simp
  rw [hsplit, hRadLe, mul_zero, sub_zero, Finset.sum_div]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ => ?_
  field_simp
  ring

private theorem tangent_normalize {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (hρ : Homogeneous2 ρ) {L : Type}
    [Field L] [Algebra k L] {x y : Fin (r + 1) → L} (h : IsTangentData ρ x y) {b : Fin (r + 1)} (hb : x b ≠ 0) :
    IsTangentData ρ (fun j => x j / x b) (fun l => (y l * x b - x l * y b) / x b ^ 2) := by
  obtain ⟨hx0, hx⟩ := h
  have hsx : (fun j => x j / x b) = (x b)⁻¹ • x := funext fun j => by
    simp only [Pi.smul_apply, smul_eq_mul]; field_simp
  refine ⟨fun h0 => hb ?_, fun i => ?_⟩
  · have := congrFun h0 b
    simpa [hb] using this
  obtain ⟨e, he⟩ := hρ i
  have hEuler : ∑ l, x l * aeval x (pderiv l (ρ i)) = e * aeval x (ρ i) := by
    have := congrArg (aeval x) he.sum_X_mul_pderiv
    simpa [map_sum, nsmul_eq_mul] using this
  refine ⟨?_, ?_⟩
  · rw [hsx, aeval_smul_of_homogeneous he, (hx i).1, mul_zero]
  · have hd : ∀ l, (pderiv l (ρ i)).IsHomogeneous (e - 1) := fun l => he.pderiv (i := l)
    have hs : ∀ l, aeval (fun j => x j / x b) (pderiv l (ρ i)) = (x b)⁻¹ ^ (e - 1) * aeval x (pderiv l (ρ i)) :=
      fun l => by rw [hsx, aeval_smul_of_homogeneous (hd l)]
    simp only [hs]
    have h1 := (hx i).2
    have h2 : ∑ l, x l * aeval x (pderiv l (ρ i)) = 0 := by rw [hEuler, (hx i).1, mul_zero]
    have : ∑ l, (y l * x b - x l * y b) / x b ^ 2 * ((x b)⁻¹ ^ (e - 1) * aeval x (pderiv l (ρ i))) =
        (x b)⁻¹ ^ (e - 1) / x b * ∑ l, y l * aeval x (pderiv l (ρ i)) -
          (x b)⁻¹ ^ (e - 1) * y b / x b ^ 2 * ∑ l, x l * aeval x (pderiv l (ρ i)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      field_simp
    rw [this, h1, h2, mul_zero, mul_zero, sub_zero]

private theorem value_eq_log_value_empty {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : importedLogForms ρ) {L : Type}
    [Field L] [Algebra k L] {o : Fin (r + 1)} {x : Fin (r + 1) → L} (hx : ω.InChart2 o x) (a : Fin ω.g) (D : L → L) :
    ω.value2 a o x D = logValue2 ω.M (ω.c a o) ∅ o x (fun l => D (x l)) := by
  simp [importedLogForms.value2, logValue2, hx.2.1]

private theorem derive_aeval_eq_sum_pderiv {L : Type} [Field L] [Algebra k L] (D : Derivation k L L) (x : Fin (r + 1) → L)
    (p : MvPolynomial (Fin (r + 1)) k) : D (aeval x p) = ∑ l, D (x l) * aeval x (pderiv l p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, Finset.mul_sum, pderiv_X,
      Pi.single_apply, map_add, mul_add, Finset.sum_add_distrib]
    simp [apply_ite, mul_comm, mul_left_comm]

private theorem tangent_of_derivation {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {L : Type} [Field L] [Algebra k L]
    {x : Fin (r + 1) → L} (hx : x ≠ 0) (h : ∀ i, aeval x (ρ i) = 0) (D : Derivation k L L) :
    IsTangentData ρ x (fun l => D (x l)) :=
  ⟨hx, fun i => ⟨h i, by rw [← derive_aeval_eq_sum_pderiv, h i, map_zero]⟩⟩

end NormalizedFormTransfer

open NormalizedFormTransfer in
theorem derive_normalized_form_transfer : NormalizedFormTransfer := by
  intro hReductionInput6 hT G G' hIndexJ hGood7 hComp9 hSize2 S hΛ K _ _ o ζ hζ g m n θ ρ₁ law hθ hex hmn hRho6 hExpansion hRhoAux5 hls hDistEq
  classical
  have hG : Good G := hIndexJ.1
  have hLift2 : Lift G G' := IteratedLift.lift (i := 0) hIndexJ
  have hint : ∀ {L : Type} [Field L] (y : Fin (S.r + 1) → L), y ≠ 0 → Interior2 S.ω.Λ y := fun y hy => by
    obtain ⟨b, hb⟩ := Function.ne_iff.1 hy
    exact ⟨b, hΛ b, hb⟩
  have hDataZ : ∀ y : Fin (S.r + 1) → S.E, y ≠ 0 → (∀ i, aeval y (ρ₁ i) = 0) → ∃ P : S.G.RationalPoint2 S.E, P.Has2 y :=
    fun y hy0 hy => importedLogForms.RationalPoint2.exists_point_of_equations S.homogeneous ((solutions_iff_of_expansion S hΛ hRho6 hExpansion hy0).2 hy) (hint y hy0)
  have hDegLe16 : ∀ i, (ρ₁ i).totalDegree ≤ g := fun i => by
    obtain ⟨q, hq, he⟩ := hRhoAux5 i
    rw [← he]
    exact (AssembleEffectiveHeightBounds.total_degree_specialise_le2 θ q).trans hq.1
  have hLawDeg : ∀ j l, (law j l).totalDegree ≤ g := fun j l => by
    obtain ⟨q, hq, he⟩ := hls j l
    rw [← he]
    exact (total_degree_specialise_le θ q).trans hq.1
  obtain ⟨c, hcBound, hcb⟩ := hComp9 S g m n ρ₁ law hΛ hRho6 hDataZ (fun P Q x y _ _ hP hQ => hDistEq P Q x y hP hQ) hmn hDegLe16
    hLawDeg
  set A := G^[2] g with hA
  have hG0 : G g + 2 ≤ A := hG.add_two_le_growth (G g)
  have hgA : g + 2 ≤ A := (hG.add_two_le_growth g).trans (hG.add_two_le_growth (G g) |>.trans' (by omega))
  have hA2 : (2 : ℝ) ≤ A := by exact_mod_cast (by omega : 2 ≤ A)
  have hfin : finrank ℚ S.k ≤ g := finrank_le_of_exceptional_generator hθ hex
  have hLogEq : S.r ≤ g := by omega
  have hsum := equations_law_coeff_height_sum_le hG hGood7.2.2.2.2.2.2.1 hθ hex hmn hRhoAux5 hls
  have hc1 : ∀ i b l, coeffHeight2 (c i b l) ≤ (A : ℝ) ^ (A + 13) := fun i b l => by
    refine (hcb i b l).2.trans ?_
    calc (G g : ℝ) * _ ≤ (G g : ℝ) * (A : ℝ) ^ (A + 12) := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)
      _ ≤ (A : ℝ) * (A : ℝ) ^ (A + 12) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : G g ≤ A)) (by positivity)
      _ = (A : ℝ) ^ (A + 13) := by ring
  obtain ⟨c', hRows, hDerivativeBound2, hChartSpec8⟩ :=
    exists_homogeneous_chart_forms c (G g) ((A : ℝ) ^ (A + 13)) (by positivity) (fun i b l => (hcb i b l).1) hc1
  set g₂ := G^[5] g with hg₂
  have hAFour : A ≤ G^[4] g := hG.iterate_growth_le_tower (by norm_num) le_rfl
  have hExp : A + A + 15 ≤ G^[4] g := by
    have h1 : A + A ≤ G^[3] g := hG.val_add_le (i := 2) le_rfl le_rfl
    have h2 : 15 ≤ G^[3] g := le_trans (by norm_num) (hG.up (hG.thousand_le_iterate g) (by norm_num : 2 ≤ 3))
    exact hG.val_add_le (i := 3) h1 h2
  have hPowBound8 : A ^ (A + A + 15) ≤ g₂ := hG.twice_pow_le (i := 4) hAFour hExp
  have hALe6 : A ≤ g₂ := hG.iterate_growth_le_tower (by norm_num) le_rfl
  have hNormLe18 : ∀ i b l, coeffHeight2 (c' i b l) ≤ g₂ := fun i b l => by
    refine (hDerivativeBound2 i b l).trans ?_
    have hR5 : ((S.r + 2 : ℕ) : ℝ) ≤ A := by exact_mod_cast (by omega : S.r + 2 ≤ A)
    have hGSq : ((G g + 2 : ℕ) : ℝ) ^ (S.r + 1) ≤ (A : ℝ) ^ A :=
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hG0) _).trans
        (pow_le_pow_right₀ (by linarith) (by omega))
    have hf : (A : ℝ) ^ (A + 13) + finrank ℚ S.k ≤ (A : ℝ) ^ (A + 14) := by
      have : (finrank ℚ S.k : ℝ) ≤ (A : ℝ) ^ (A + 13) :=
        (by exact_mod_cast (by omega : finrank ℚ S.k ≤ A) : (finrank ℚ S.k : ℝ) ≤ A).trans
          (le_self_pow₀ (by linarith) (by omega))
      calc _ ≤ 2 * (A : ℝ) ^ (A + 13) := by linarith
        _ ≤ (A : ℝ) * (A : ℝ) ^ (A + 13) := mul_le_mul_of_nonneg_right hA2 (by positivity)
        _ = _ := by ring
    calc ((S.r : ℝ) + 2) * ((G g : ℝ) + 2) ^ (S.r + 1) * ((A : ℝ) ^ (A + 13) + finrank ℚ S.k)
        ≤ (A : ℝ) * (A : ℝ) ^ A * (A : ℝ) ^ (A + 14) := by
          push_cast at hR5 hGSq
          gcongr
      _ = (A : ℝ) ^ (A + A + 15) := by ring
      _ ≤ g₂ := by exact_mod_cast hPowBound8
  have hTotalDegLe2 : ∀ i b l, (c' i b l).totalDegree ≤ g₂ := fun i b l =>
    (hRows i b l).totalDegree_le.trans (by omega)
  obtain ⟨N, hNBound, hN⟩ := hSize2 g₂ S.k θ S.r hθ (by
    obtain ⟨H, hHNonneg, hErrorBound, hHNonneg2⟩ := hex
    exact ⟨H, hHNonneg, AssembleEffectiveHeightBounds.bounded_mono24 (by omega) hErrorBound, hHNonneg2⟩) (by omega)
  have hNCast : (N : S.k) ≠ 0 := Nat.cast_ne_zero.2 hNBound
  obtain ⟨κ, μ, hKappa13⟩ := exists_mutual_form_coefficients hReductionInput6 hT S hΛ hζ hRho6 hExpansion hcBound
  let c'' : Fin (S.r + 1) → Fin (S.r + 1) → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.k :=
    fun i b l => C (N : S.k) * c' i b l
  have hVal2 : ∀ (L : Type) [Field L] [Algebra S.k L] (x y : Fin (S.r + 1) → L) i b, x b ≠ 0 →
      logValue2 (G g + 1) (c'' i b) ∅ b x y = algebraMap S.k L N *
        ∑ l, aeval (fun j => x j / x b) (c i b l) * ((y l * x b - x l * y b) / x b ^ 2) := by
    intro L _ _ x y i b hb
    rw [← hChartSpec8 L x y i b hb]
    simp only [logValue2, c'', map_mul, aeval_C, Finset.notMem_empty, if_false, mul_one]
    rw [← mul_div_assoc, Finset.mul_sum]
    simp only [mul_assoc]
  have hν : ∀ (L : Type) [Field L] [Algebra S.k L] (x y : Fin (S.r + 1) → L) b, IsTangentData ρ₁ x y → x b ≠ 0 → ∀ i,
      logValue2 (G g + 1) (c'' i b) ∅ b x y =
        ∑ a, algebraMap S.k L (N * κ i a) * logValue2 S.ω.M (S.ω.c a b) ∅ b x y := by
    intro L _ _ x y b h hb i
    have hS := tangent_of_expansion S hExpansion h
    have hMemRadical : ∀ a, logValue2 S.ω.M (S.ω.c a b) ∅ b x x = 0 := fun a => by
      have := S.ω.linearRelation2 L x (fun i => (hS.2 i).1) (hint x hS.1) a b hb
      rwa [hΛ b] at this
    obtain ⟨h1, -⟩ := hKappa13 L _ _ b (tangent_normalize hRho6 h hb) (div_self hb) (by ring)
    rw [hVal2 L x y i b hb, h1 i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [log_value_eq_normalized_sum (S.ω.homogeneous a b) b hb (hMemRadical a) y, map_mul, map_natCast]
    ring
  have hω : ∀ (L : Type) [Field L] [Algebra S.k L] (x y : Fin (S.r + 1) → L) b, IsTangentData ρ₁ x y → x b ≠ 0 → ∀ a,
      logValue2 S.ω.M (S.ω.c a b) ∅ b x y =
        ∑ i, algebraMap S.k L (μ a i / N) * logValue2 (G g + 1) (c'' i b) ∅ b x y := by
    intro L _ _ x y b h hb a
    have hS := tangent_of_expansion S hExpansion h
    have hMemRadical : logValue2 S.ω.M (S.ω.c a b) ∅ b x x = 0 := by
      have := S.ω.linearRelation2 L x (fun i => (hS.2 i).1) (hint x hS.1) a b hb
      rwa [hΛ b] at this
    obtain ⟨-, h2⟩ := hKappa13 L _ _ b (tangent_normalize hRho6 h hb) (div_self hb) (by ring)
    rw [log_value_eq_normalized_sum (S.ω.homogeneous a b) b hb hMemRadical y, h2 a]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hVal2 L x y i b hb, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ hNCast]
  let ω₁ : importedLogForms ρ₁ :=
    { M := G g + 1
      g := S.r + 1
      c := c''
      Λ := fun _ => ∅
      homogeneous := fun a b l => (hRows a b l).C_mul _
      unit := fun _ _ _ _ _ _ _ _ l hl => absurd hl (Finset.notMem_empty l)
      linearRelation2 := fun L _ _ x _ _ a b hb => by
        show logValue2 (G g + 1) (c'' a b) ∅ b x x = 0
        rw [hVal2 L x x a b hb]
        simp
      glue := fun L _ _ x y h _ a b b' hb hb' => by
        show logValue2 (G g + 1) (c'' a b) ∅ b x y = logValue2 (G g + 1) (c'' a b') ∅ b' x y
        rw [hν L x y b h hb a, hν L x y b' h hb' a]
        refine Finset.sum_congr rfl fun a' _ => ?_
        have hS := tangent_of_expansion S hExpansion h
        have := S.ω.glue L x y hS (hint x hS.1) a' b b' hb hb'
        rw [hΛ b, hΛ b'] at this
        rw [this] }
  have hRecover : ∀ {L : Type} [Field L] [Algebra S.k L] {o' : Fin (S.r + 1)} {x : Fin (S.r + 1) → L},
      ω₁.InChart2 o' x → S.ω.InChart2 o' x ∧ x ≠ 0 := fun {L} _ _ {o'} {x} hx => by
    have hx0 : x ≠ 0 := fun h0 => by simpa [h0] using hx.2.1
    exact ⟨⟨hΛ o', hx.2.1, (solutions_iff_of_expansion S hΛ hRho6 hExpansion hx0).2 hx.2.2⟩, hx0⟩
  have hValueAux4 : ∀ (L : Type) [Field L] [Algebra S.k L] (o' : Fin (S.r + 1)) (x : Fin (S.r + 1) → L),
      ω₁.InChart2 o' x → ∀ D : Derivation S.k L L,
      (∀ i, ω₁.value2 i o' x D = ∑ a, algebraMap S.k L (N * κ i a) * S.ω.value2 a o' x D) ∧
      ∀ a, S.ω.value2 a o' x D = ∑ i, algebraMap S.k L (μ a i / N) * ω₁.value2 i o' x D := by
    intro L _ _ o' x hx D
    obtain ⟨hxS, hx0⟩ := hRecover hx
    have ht := tangent_of_derivation hx0 hx.2.2 D
    have hb : x o' ≠ 0 := by rw [hx.2.1]; exact one_ne_zero
    refine ⟨fun i => ?_, fun a => ?_⟩
    · rw [value_eq_log_value_empty ω₁ hx, hν L x _ o' ht hb i]
      simp only [value_eq_log_value_empty S.ω hxS]
    · rw [value_eq_log_value_empty S.ω hxS, hω L x _ o' ht hb a]
      exact Finset.sum_congr rfl fun i _ =>
        congrArg (fun t => algebraMap S.k L (μ a i / N) * t) (value_eq_log_value_empty ω₁ hx i D).symm
  have hSpan : ω₁.Spanning2 := fun L _ _ o' x hx D hD l =>
    S.spanning L o' x (hRecover hx).1 D (fun a => by rw [(hValueAux4 L o' x hx D).2 a]; simp [hD]) l
  have hclosed : ω₁.Closed2 := fun L _ _ o' x hx i D D' => by
    have hSmulCompat : ∀ (E : Derivation S.k L L) (u : S.k) (t : L), E (algebraMap S.k L u * t) = algebraMap S.k L u * E t :=
      fun E u t => by rw [← Algebra.smul_def, E.map_smul, Algebra.smul_def]
    rw [(hValueAux4 L o' x hx D').1 i, (hValueAux4 L o' x hx D).1 i, (hValueAux4 L o' x hx ⁅D, D'⁆).1 i, map_sum, map_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hSmulCompat, hSmulCompat, ← mul_sub, S.closed L o' x (hRecover hx).1 a D D']
  obtain ⟨G₁, e, hLaw3, he⟩ := exists_group_law_of_expansion S hΛ hRho6 hExpansion law hDistEq ω₁ (fun _ => rfl) (fun a a' => N * κ a a')
    (fun L _ _ o' x hx a D => (hValueAux4 L o' x hx D).1 a)
  have hgen : ω₁.IsGenericPoint2 o ζ := by
    obtain ⟨⟨-, hMkEq2, hZRelations⟩, hadj, homogeneous_eq_span_variable_pow⟩ := hζ
    have hZeta : ζ ≠ 0 := fun h0 => by simp [h0] at hMkEq2
    refine ⟨⟨rfl, hMkEq2, (solutions_iff_of_expansion S hΛ hRho6 hExpansion hZeta).1 hZRelations⟩, hadj, fun L _ _ P q m' hq hqPos2 => ?_⟩
    exact homogeneous_eq_span_variable_pow L ⟨P.1, (solutions_iff_of_expansion S hΛ hRho6 hExpansion P.1.rep_nonzero).2 P.2.1, hint _ P.1.rep_nonzero⟩ q m' hq hqPos2
  have hgLe : ∀ {x : ℕ}, x ≤ A → x ≤ G' g := fun hx => hLift2.le (i := 2) hx (by norm_num)
  refine ⟨ω₁, G₁, e, hSpan, hclosed, fun _ => rfl, ⟨hθ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, hgen, he⟩
  · obtain ⟨H, hHNonneg, hErrorBound, hHNonneg2⟩ := hex
    exact ⟨H, hHNonneg, AssembleEffectiveHeightBounds.bounded_mono24 (hgLe (by omega)) hErrorBound, hHNonneg2⟩
  · simpa using hgLe (by omega)
  · exact hgLe (by omega)
  · exact hgLe (x := G g + 1) (by omega)
  · exact hgLe (x := S.r + 1) (by omega)
  · intro i
    obtain ⟨q, hq, he⟩ := hRhoAux5 i
    exact ⟨q, AssembleEffectiveHeightBounds.bounded_mono24 (hgLe (by omega)) hq, he⟩
  · intro a b l
    obtain ⟨q, hq, he⟩ := hN (c' a b l) (hTotalDegLe2 a b l) (hNormLe18 a b l)
    exact ⟨q, AssembleEffectiveHeightBounds.bounded_mono24 (hLift2.le (i := 6) le_rfl (by norm_num)) hq, he⟩
  · exact hLaw3 (fun P => ∃ q, Bounded2 g q ∧ aeval (fun o : Option (Fin (S.r + 1) ⊕ Fin (S.r + 1)) => o.elim (C θ) X) q = P) hls

end ArithmeticResults.LogCotangent2
