/- Reading edition
Combines point evaluation identities, auxiliary existence results, and growth estimates
that absorb weighted sums into the second iterate of a growth function.
-/

module
public import P.Consequences.S.SpecializationPipelineStatements
public import P.Consequences.N.NormalizedHeightsAndPrimeSupport

@[expose] public section

noncomputable section

namespace ArithmeticResults.Curves2

open NumberField Module Polynomial IntermediateField ArithmeticCore.V ArithmeticCore.V.Vojta StatementData
    ArithmeticResults.RelativeHeightBounds Finset

namespace CurveRestrictionBounds

section PolynomialLift

variable {R F : Type} [Field R] [Field F] (z : RationalPoint2 R F)

private theorem val_eq_hom_of_mem7 {a : R} (h : a ∈ z.A) : z.val a = z.φ ⟨a, h⟩ := by
  simp [RationalPoint2.val, h]

private theorem val_mul18 {a b : R} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  rw [val_eq_hom_of_mem7 z ha, val_eq_hom_of_mem7 z hb, val_eq_hom_of_mem7 z (z.A.mul_mem ha hb), ← map_mul]
  rfl

private theorem val_sub8 {a b : R} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a - b) = z.val a - z.val b := by
  rw [val_eq_hom_of_mem7 z ha, val_eq_hom_of_mem7 z hb, val_eq_hom_of_mem7 z (z.A.sub_mem ha hb), ← map_sub]
  rfl

private theorem val_zero2 : z.val 0 = 0 := by
  rw [val_eq_hom_of_mem7 z z.A.zero_mem, ← map_zero z.φ]
  rfl

private theorem val_one2 : z.val 1 = 1 := by
  rw [val_eq_hom_of_mem7 z z.A.one_mem, ← map_one z.φ]
  rfl

private theorem mem_and_val_prod {ι : Type} (s : Finset ι) (f : ι → R) (h : ∀ i ∈ s, f i ∈ z.A) :
    ∏ i ∈ s, f i ∈ z.A ∧ z.val (∏ i ∈ s, f i) = ∏ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty]
    exact ⟨z.A.one_mem, val_one2 z⟩
  | insert a s ha ih =>
    have h' : ∀ i ∈ s, f i ∈ z.A := fun i hi => h i (Finset.mem_insert_of_mem hi)
    obtain ⟨hA, hWitness⟩ := ih h'
    have hfa2 := h a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact ⟨z.A.mul_mem hfa2 hA, by rw [val_mul18 z hfa2 hA, hWitness]⟩

private theorem val_inv_of_nonzero_value {a : R} (ha : a ∈ z.A) (h0 : z.val a ≠ 0) (hinv : a⁻¹ ∈ z.A) :
    z.val a⁻¹ = (z.val a)⁻¹ := by
  have ha0 : a ≠ 0 := fun h => h0 (by rw [h, val_zero2])
  have h1 := val_mul18 z ha hinv
  rw [mul_inv_cancel₀ ha0, val_one2] at h1
  exact eq_inv_of_mul_eq_one_right h1.symm

end PolynomialLift

section Bounds

variable {G : ℕ → ℕ}

private theorem self_le_growth5 (hG : Good G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 b)

private theorem four_le_growth2 (hG : Good G) (b : ℕ) : 4 ≤ G b := by
  have h : (2 : ℕ) ^ 2 ≤ (b + 2) ^ (b + 2) :=
    (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
  exact (by norm_num : 4 = 2 ^ 2) ▸ h.trans (hG.2 b)

private theorem iterate_mono_of_le (hG : Good G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact ih.trans (by rw [Function.iterate_succ_apply']; exact self_le_growth5 hG _)

private theorem hundred_mul_le_growth (hG : Good G) {y : ℕ} (hy : 4 ≤ y) : 100 * y ≤ G y := by
  have h1 : 6 ^ 3 ≤ (y + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : (y + 2) ^ 4 ≤ (y + 2) ^ (y + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  calc 100 * y ≤ (y + 2) * (y + 2) ^ 3 := by nlinarith
    _ = (y + 2) ^ 4 := by ring
    _ ≤ _ := h2
    _ ≤ G y := hG.2 y

private theorem weighted_sum_le_second_iterate (hG : Good G) {b a₁ a₂ a₃ a₄ : ℕ} (h₁ : a₁ ≤ G b) (h₂ : a₂ ≤ G b)
    (h₃ : a₃ ≤ G b) (h₄ : a₄ ≤ G b) : 16 * a₁ + 16 * a₂ + a₃ + a₄ + 64 ≤ G^[2] b := by
  have h4 := four_le_growth2 hG b
  have h := hundred_mul_le_growth hG h4
  rw [show G^[2] b = G (G b) from rfl]
  omega

end Bounds

private theorem degree_compatible_mono {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {t y f : K} {g g' : ℕ}
    {H H' : ℝ} (h : DegreeCompatible F t y g H f) (hg : g ≤ g') (hH : H ≤ H') : DegreeCompatible F t y g' H' f := by
  obtain ⟨A, B, hB, hA, hBAux, hAH, hB8, he⟩ := h
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, hBAux.trans hg,
    fun i j => (hAH i j).trans hH, fun j => (hB8 j).trans hH, he⟩

private theorem nonempty_auxiliary_of_curve_model {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K] {𝓑 : IntegralBasisData k K}
    {ι : Type} [DecidableEq ι] (hLimit4 : CurveBaseChangeWithDerivations) (hK : IsCurveFunctionField k K) (P :
        IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ ι)) :
    Nonempty (IndependentDifferentialExtension P) := by
  obtain ⟨E, _, _, _, _, y, -, hadj, hind, hDerivative⟩ := hLimit4 k K P.L hK
  choose D hDAux2 hD2 using fun j => hDerivative (P.pd j) 0
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  exact ⟨{ E := E, y := y, independent := hind, adjoin_eq := hadj, pd := D, pd_algebraMap := hDAux2
           hPdYZero := fun j f => by simp [hD2] }⟩

end CurveRestrictionBounds

open CurveRestrictionBounds in
theorem assemble_curve_restriction_bounds : CurveRestrictionBounds := by
  intro hSelect hIterRegular hInput hRepresentation13 hTrans hPhiExists2 hTwoPLe hKeyEstimate2 hPow hValuationData
      hESpec3 hFiber hSlotCard hSlotBound4 hComp9 hGSize hDerivLemma hSumSpec3
    hConsequence3 hKeyInput3 G G' hLift2 hLiftAux26 exists_theta_delta F K _ _ _ _ 𝓑 P₀ y g H q P z hS hPl hN hz
  have hG := hLift2.1
  obtain ⟨Γ, hcard, hrep, hΓ, hm⟩ := hRepresentation13 G hG F K 𝓑 P₀ y g H q hS hPl hN
  have hGG' : ∀ b, G b ≤ G' b := fun b => (iterate_mono_of_le hG (by norm_num : 1 ≤ 99) b).trans (hLift2.2 b)
  have hH : 0 ≤ H := (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ArithmeticResults.ht_nonneg _).trans
    hS.height_le
  have hGSq : G (G g) ≤ G' g := (iterate_mono_of_le hG (by norm_num : 2 ≤ 99) g).trans (hLift2.2 g)
  refine ⟨Γ, hcard.trans (hGG' g), fun f hf => degree_compatible_mono (hrep f hf) hGSq
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hGSq) (by linarith)), ?_⟩
  intro M _ _ _ x k D L S hM hx hD hL hT e he β
  have hCeilLtSize : ∀ j, 𝓑.t ∈ (q j).1 := fun j => ((hPl j).2.2 𝓑.t (Or.inl rfl)).1
  have hqAux : ∀ j l, 𝓑.dual l ∈ (q j).1 := fun j l => ((hPl j).2.2 _ (Or.inr (Or.inr (Or.inr ⟨l, rfl⟩)))).1
  have hsq : ∀ j b, 𝓑.s b ∈ (q j).1 := fun j b =>
    show 𝓑.t ^ (b.2 : ℕ) * 𝓑.dual b.1 ∈ (q j).1 from mul_mem (pow_mem (hCeilLtSize j) _) (hqAux j _)
  have hsx : ∀ i a, 𝓑.s a ∈ (x i).1 := fun i a => (hT.deriv i _ (hΓ.2.2.1 a)).1
  obtain ⟨P'⟩ := hPow F K hS.saturated_of_lift_base 𝓑.D (𝓑.Index2 ⊕ M)
  obtain ⟨z', hz'⟩ := hESpec3 F K 𝓑.D (𝓑.Index2 ⊕ M) P' (Sum.elim q x) (by
    rintro (j | i) f hf
    · exact (hPl j).1 f hf
    · exact hx i f hf)
  obtain ⟨-, hVal2⟩ := hInput F K 𝓑 q M x P z P' z' hValuationData (fun j => (hPl j).1) hN hsq hsx hz hz' e D β
  obtain ⟨S', hS'⟩ := hIterRegular P'.L F M L S z' fun j _ => by
    have h := hz'.const ((j : F)⁻¹)
    rw [map_inv₀, map_natCast] at h
    exact h
  obtain ⟨Y⟩ := nonempty_auxiliary_of_curve_model (𝓑 := 𝓑) hFiber hS.saturated_of_lift_base P'
  obtain ⟨𝒪⟩ := hSlotCard F K 𝓑 M P' Y
  obtain ⟨Φ, hΦ⟩ := hPhiExists2 F K 𝓑 M P' Y e
  obtain ⟨Φ₀, hPhiProp2⟩ := hPhiExists2 F K 𝓑 M P' Y 0
  obtain ⟨i₀⟩ := ‹Nonempty M›
  have hconst : ∀ c : F, IsSpecialConstant 𝓑 q c → c ∈ S.V 0 1 0 := by
    intro c hc
    have hf := hΓ.2.2.2.2.2 c hc
    have h := (hT.deriv i₀ _ hf).2 0 (Nat.zero_le _)
    obtain ⟨-, hWitness⟩ := hz'.mem (.inr i₀) _ (hT.deriv i₀ _ hf).1
    change z'.val _ = residueValue (x i₀) _ at hWitness
    rw [AlgHom.commutes, (hz'.const c).2] at hWitness
    rw [Function.iterate_zero, id, ← hWitness] at h
    simpa using h
  have hNodal2 : ∀ e' : ℕ, shiftedParameterProduct P' e' ∈ z'.A ∧
      z'.val (shiftedParameterProduct P' e') = ∏ j, ((e' : F) - residueValue (q j) 𝓑.t) := by
    intro e'
    have hmem : ∀ j ∈ (univ : Finset 𝓑.Index2), (e' : P'.L) - P'.x (.inl j) 𝓑.t ∈ z'.A ∧
        z'.val ((e' : P'.L) - P'.x (.inl j) 𝓑.t) = (e' : F) - residueValue (q j) 𝓑.t := by
      intro j _
      have hc := hz'.const (e' : F)
      rw [map_natCast] at hc
      obtain ⟨hA, hWitness⟩ := hz'.mem (.inl j) 𝓑.t (hCeilLtSize j)
      exact ⟨z'.A.sub_mem hc.1 hA, by rw [val_sub8 z' hc.1 hA, hc.2, hWitness]; rfl⟩
    obtain ⟨hA, hWitness⟩ := mem_and_val_prod z' univ _ fun j hj => (hmem j hj).1
    refine ⟨hA, ?_⟩
    rw [shiftedParameterProduct, hWitness]
    exact Finset.prod_congr rfl fun j hj => (hmem j hj).2
  have hnz : ∀ e' ≤ Fintype.card 𝓑.Index2, ∏ j, ((e' : F) - residueValue (q j) 𝓑.t) ≠ 0 := fun e' hOneLeE4 =>
    Finset.prod_ne_zero_iff.2 fun j _ => sub_ne_zero.2 (hN.2.1 j e' hOneLeE4).symm
  have hDivBound : ∀ e₁ ≤ Fintype.card 𝓑.Index2, ∀ e₂ ≤ Fintype.card 𝓑.Index2,
      shiftedParameterProduct P' e₁ / shiftedParameterProduct P' e₂ ∈ S'.V 0 2 (16 * (𝓑.m + Fintype.card 𝓑.Index2 + 4)) := by
    intro e₁ he₁ e₂ he₂
    obtain ⟨hA₁, hv₁⟩ := hNodal2 e₁
    obtain ⟨hA₂, hv₂⟩ := hNodal2 e₂
    have h0 : z'.val (shiftedParameterProduct P' e₂) ≠ 0 := by rw [hv₂]; exact hnz e₂ he₂
    have hinv := hz'.inv _ hA₂ h0
    rw [hS', div_eq_mul_inv]
    refine ⟨z'.A.mul_mem hA₁ hinv, ?_⟩
    rw [val_mul18 z' hA₁ hinv, val_inv_of_nonzero_value z' hA₂ h0 hinv, hv₁, hv₂]
    have h := (S.mul_mem _ _ _ _ _ _ _ _ (hconst _ (Or.inr (Or.inr ⟨e₁, he₁, Or.inr (Or.inl rfl)⟩)))
      (hconst _ (Or.inr (Or.inr ⟨e₂, he₂, Or.inr (Or.inr rfl)⟩))))
    exact S.mono 0 2 2 0 _ le_rfl (Nat.zero_le _) (by simpa [one_add_one_eq_two] using h)
  have ht : 𝓑.t ∈ Γ := hΓ.1
  have hdiff : ∀ i (e' : ℕ), e' ≤ Fintype.card 𝓑.Index2 →
      (P'.x (.inr i) 𝓑.t - (e' : P'.L))⁻¹ ∈ S'.V (Pi.single i 1) 0 0 := by
    intro i e' hOneLeE4
    obtain ⟨hNonzero, hSizeAux5⟩ := hT.diff i (e' : F) (Or.inr (Or.inr ⟨e', hOneLeE4, rfl⟩))
    obtain ⟨hxA, hxv⟩ := hz'.mem (.inr i) 𝓑.t (hT.deriv i _ ht).1
    change z'.val _ = residueValue (x i) 𝓑.t at hxv
    have hc := hz'.const (e' : F)
    rw [map_natCast] at hc
    have hUAux := z'.A.sub_mem hxA hc.1
    have huv : z'.val (P'.x (.inr i) 𝓑.t - (e' : P'.L)) = residueValue (x i) 𝓑.t - e' := by
      rw [val_sub8 z' hxA hc.1, hxv, hc.2]
    have h0 : z'.val (P'.x (.inr i) 𝓑.t - (e' : P'.L)) ≠ 0 := by rw [huv]; exact sub_ne_zero.2 hNonzero
    have hinv := hz'.inv _ hUAux h0
    rw [hS']
    exact ⟨hinv, by rw [val_inv_of_nonzero_value z' hUAux h0 hinv, huv]; exact hSizeAux5⟩
  set c := 16 * (𝓑.m + Fintype.card 𝓑.Index2 + 4) with hc
  have hcoeff : ∀ (l : M) (n : ℕ) (i : M) (j : ℕ), n + j + 1 ≤ L → 𝒪.coeff (.inr i) j (Y.regularKernelPart l n i) ∈
      S'.V (Pi.single l (n + 1 : ℤ) + Pi.single i (j : ℤ)) 6 (c + 16 * (n + j)) := by
    intro l n i j hnj
    have h := hTrans hSelect hSumSpec3 F K 𝓑 y H q Γ M x L S P' z' Y 𝒪 hPl hN hΓ hx hz' hT l n i j hnj
    rw [hS']
    exact ⟨h.1, by convert h.2 using 2; rw [hc]; ring⟩
  have hMapEq2 : ∀ (l : M) (n : ℕ) a b, n + 1 ≤ L → Φ.matrixValue (Y.normalizedKernelTaylorCoeff l n) a b ∈
      S'.V (Pi.single l (n + 1 : ℤ)) 6 (c + 16 * n) ∧
      Φ₀.matrixValue (Y.normalizedKernelTaylorCoeff l n) a b ∈ S'.V (Pi.single l (n + 1 : ℤ)) 6 (c + 16 * n) := by
    intro l n a b hn
    have h := hTwoPLe hSelect hSumSpec3 F K 𝓑 y H q Γ M x L S P' z' Y e Φ hPl hN hΓ hx hz' hT he hΦ l n a b hn
    have h₀ := hTwoPLe hSelect hSumSpec3 F K 𝓑 y H q Γ M x L S P' z' Y 0 Φ₀ hPl hN hΓ hx hz' hT (Nat.zero_le _) hPhiProp2 l n a b hn
    rw [hS', hS']
    exact ⟨⟨h.1, by convert h.2 using 2; rw [hc]; ring⟩, ⟨h₀.1, by convert h₀.2 using 2; rw [hc]; ring⟩⟩
  have hIndexCardLe2 : Fintype.card 𝓑.Index2 ≤ g := hS.card_le
  have hBoundD : G^[2] (Fintype.card M + 𝓑.m + k) ≤ D := by
    have h₁ : Fintype.card M + 𝓑.m + k ≤ G^[2] (g + k) := by
      have := weighted_sum_le_second_iterate hG (b := g + k) (a₁ := 0) (a₂ := 0) (a₃ := Fintype.card M + k) (a₄ := 𝓑.m)
        (Nat.zero_le _) (Nat.zero_le _) ((by omega : Fintype.card M + k ≤ g + k).trans (self_le_growth5 hG _))
        (hm.trans (hG.1 (by omega)))
      omega
    calc G^[2] (Fintype.card M + 𝓑.m + k) ≤ G^[2] (G^[2] (g + k)) := (hG.1.iterate 2) h₁
      _ = G^[4] (g + k) := by rw [← Function.iterate_add_apply]
      _ ≤ G^[99] (g + k) := iterate_mono_of_le hG (by norm_num) _
      _ ≤ G' (g + k) := hLift2.2 _
      _ ≤ D := hD
  have key := hKeyEstimate2 G hG exists_theta_delta hKeyInput3 hSumSpec3 hConsequence3 hComp9 hGSize hDerivLemma
      F K 𝓑 M P' Y 𝒪 e Φ Φ₀ c k D L S' hBoundD hL
    hcoeff hMapEq2 (fun i => ⟨hdiff i e he, by simpa using hdiff i 0 (Nat.zero_le _)⟩)
    (hDivBound e he 0 (Nat.zero_le _)) (hDivBound 0 (Nat.zero_le _) e he) β
  rw [hS'] at key
  rw [← hVal2]
  refine S.mono _ _ _ _ _ le_rfl ?_ key.2
  have h₁ : c + Fintype.card M + 𝓑.m + D ≤ G^[2] (g + D) := by
    have := weighted_sum_le_second_iterate hG (b := g + D) (a₁ := 𝓑.m) (a₂ := Fintype.card 𝓑.Index2)
      (a₃ := Fintype.card M + D) (a₄ := 𝓑.m) (hm.trans (hG.1 (by omega)))
      ((hIndexCardLe2.trans (by omega : g ≤ g + D)).trans (self_le_growth5 hG _))
      ((by omega : Fintype.card M + D ≤ g + D).trans (self_le_growth5 hG _)) (hm.trans (hG.1 (by omega)))
    rw [hc]
    omega
  calc G^[3] (c + Fintype.card M + 𝓑.m + D) ≤ G^[3] (G^[2] (g + D)) := (hG.1.iterate 3) h₁
    _ = G^[5] (g + D) := by rw [← Function.iterate_add_apply]
    _ ≤ G^[99] (g + D) := iterate_mono_of_le hG (by norm_num) _
    _ ≤ G' (g + D) := hLift2.2 _

end ArithmeticResults.Curves2
