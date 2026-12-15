/- Reading edition
Shows a generic point evaluates bounded algebraic elements compatibly, keeping nonzero
values and inverses nonzero, using growth function iteration bounds and algebraic
independence of the transcendence basis.
-/

import P.GeometricBounds.C.ConeHeightDescentRequirements
import P.GeometricBounds.S.SpecializedFrameHeightsAndDiscriminants

noncomputable section

namespace ArithmeticCore.MilnorWood2.Cone
open MvPolynomial ArithmeticCore.V.Vojta

section Values
variable {K F : Type} [Field K] [Field F] (z : ScaledPoint K F)

private lemma ScaledPoint.val_of_mem17 {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  simp [ScaledPoint.val, h]

private lemma ScaledPoint.val_one2 : z.val 1 = 1 := by
  rw [ScaledPoint.val_of_mem17 z z.A.one_mem]; exact map_one z.φ

private lemma ScaledPoint.val_mul42 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [ScaledPoint.val_of_mem17 z (z.A.mul_mem hx hy), ScaledPoint.val_of_mem17 z hx, ScaledPoint.val_of_mem17 z hy, ← map_mul]; rfl

private lemma ScaledPoint.aeval_mem_and_val_aeval31 {ι : Type} (w : ι → K) (hw : ∀ i, w i ∈ z.A) (p : MvPolynomial ι ℤ) :
    aeval w p ∈ z.A ∧ z.val (aeval w p) = aeval (z.val ∘ w) p := by
  let w' : ι → z.A := fun i => ⟨w i, hw i⟩
  have h1 : aeval w p = z.A.subtype.toIntAlgHom (aeval w' p) := by
    rw [comp_aeval_apply]; rfl
  have hmem : aeval w p ∈ z.A := h1 ▸ (aeval w' p).2
  refine ⟨hmem, ?_⟩
  have h2 : (⟨aeval w p, hmem⟩ : z.A) = aeval w' p := Subtype.ext h1
  have h3 : z.val ∘ w = z.φ.toIntAlgHom ∘ w' := funext fun i => ScaledPoint.val_of_mem17 z (hw i)
  rw [ScaledPoint.val_of_mem17 z hmem, h2, h3]
  exact comp_aeval_apply (f := w') z.φ.toIntAlgHom p

private lemma aeval_mem_closure_range2 {ι : Type} (f : ι → F) (p : MvPolynomial ι ℤ) :
    aeval f p ∈ Subfield.closure (Set.range f) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (Subfield.subset_closure ⟨i, rfl⟩)

end Values

section SelectionBounds

private lemma bounded_mono208 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private lemma algOfSize_mono50 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, bounded_mono208 h hb, he⟩

private lemma bounded_one {σ : Type} (g : ℕ) : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  simpa [support_one] using Nat.one_le_two_pow

private lemma bounded_X {σ : Type} [DecidableEq σ] (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_X i).le, ?_⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  norm_num

private lemma succ_le_growth5 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : b + 1 ≤ G b :=
  (Nat.le_self_pow (by omega) (b + 2)).trans' (by omega) |>.trans (hG.2 b)

private lemma le_iterate_growth4 {G : ℕ → ℕ} (hG : Good G) : ∀ (k b : ℕ), b ≤ G^[k] b
  | 0, _ => le_rfl
  | k + 1, b => by
    rw [Function.iterate_succ_apply']
    exact (le_iterate_growth4 hG k b).trans ((Nat.le_succ _).trans (succ_le_growth5 hG _))

private lemma iterate_growth_mono_in_count2 {G : ℕ → ℕ} (hG : Good G) {k m : ℕ} (h : k ≤ m) (b : ℕ) : G^[k] b ≤ G^[m] b := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Function.iterate_add_apply]
  exact (hG.1.iterate k) (le_iterate_growth4 hG j b)

end SelectionBounds

namespace DifferentialField
variable {n : ℕ} (X : DifferentialField n)

private def toIndependentParameterField8 : IndependentParameterField where
  K := X.K
  τ := Fin n
  y := X.τ
  indep := X.basis.1

private lemma aeval_basis_ne_zero {H : MvPolynomial (Fin n) ℤ} (hH : H ≠ 0) : aeval X.τ H ≠ 0 := by
  intro h
  apply hH
  have h1 : aeval X.τ (map (algebraMap ℤ ℚ) H) = 0 := by rw [aeval_map_algebraMap]; exact h
  have h2 := X.basis.1.eq_zero_of_aeval_eq_zero _ h1
  exact map_injective _ (algebraMap ℤ ℚ).injective_int (h2.trans (map_zero _).symm)

private lemma alg_of_size_basis_elem {G : ℕ → ℕ} (hMAux8 : Size2.ArithmeticSizeBounds G) (l : Fin n) : AlgOfSize2 (G 1) X.τ (X.τ l) := by
  have h0 : AlgOfSize2 1 X.τ (0 : X.K) := ⟨MvPolynomial.X none, X_ne_zero _, bounded_X _, by simp⟩
  exact (hMAux8 X.toIndependentParameterField8 1 0 0 h0 h0).2.2.2.2.1 l

variable {E : Type} [Field E] (z : ScaledPoint X.K E) {G : ℕ → ℕ} {e : ℕ}

private lemma val_ne_zero_and_val_inv4 (hG : Good G) (hMAux8 : Size2.ArithmeticSizeBounds G) (hgen :
    X.ContainsElementsOfSize z e) {g : ℕ} (hg : G g ≤ e)
    {x : X.K} (hx0 : x ≠ 0) (hx : AlgOfSize2 g X.τ x) : z.val x ≠ 0 ∧ z.val x⁻¹ = (z.val x)⁻¹ := by
  have hinv : AlgOfSize2 (G g) X.τ x⁻¹ := (hMAux8 X.toIndependentParameterField8 g x x hx hx).2.2.2.1
  have hxA := hgen x (algOfSize_mono50 (((Nat.le_succ g).trans (succ_le_growth5 hG g)).trans hg) hx)
  have hiAux := hgen _ (algOfSize_mono50 hg hinv)
  have hmul : z.val x * z.val x⁻¹ = 1 := by
    rw [← ScaledPoint.val_mul42 z hxA hiAux, mul_inv_cancel₀ hx0, ScaledPoint.val_one2]
  exact ⟨left_ne_zero_of_mul_eq_one hmul, eq_inv_of_mul_eq_one_right hmul⟩

private lemma val_aeval_ne_zero (hG : Good G) (hMAux8 : Size2.ArithmeticSizeBounds G) (hR : Size2.QuotientClosure G)
    (hgen : X.ContainsElementsOfSize z e)
    {g : ℕ} (hg : G (G g) ≤ e) {ι : Type} (w : ι → X.K) (hw : ∀ i, AlgOfSize2 g X.τ (w i))
    (p : MvPolynomial ι ℤ) (hp : Bounded2 g p) (hNonzero : aeval w p ≠ 0) : z.val (aeval w p) ≠ 0 := by
  have hq : QuotOfSize2 g w (aeval w p) := ⟨p, 1, hp, bounded_one g, by simp, by simp⟩
  have hx : AlgOfSize2 (G g) X.τ (aeval w p) := (hR X.toIndependentParameterField8 g ι).1 w _ hw hq
  exact (X.val_ne_zero_and_val_inv4 z hG hMAux8 hgen hg hNonzero hx).1

end DifferentialField

theorem residueBounds_holds : ResidueBoundsFromBoxEstimates := by
  intro G G' hL hS s n X E _ z hns hgen
  obtain ⟨hG, CanMatch⟩ := hL
  obtain ⟨hMAux8, hR, -, -, hQ, -⟩ := hS
  have hle : ∀ k ≤ 99, G^[k] s ≤ G' s := fun k hk => (iterate_growth_mono_in_count2 hG hk s).trans (CanMatch s)
  have h1 : G s ≤ G' s := hle 1 (by norm_num)
  have h2 : G (G s) ≤ G' s := hle 2 (by norm_num)
  have h3 : G (G (G s)) ≤ G' s := hle 3 (by norm_num)
  have hs : ∀ x, AlgOfSize2 s X.τ x → x ∈ z.A := fun x hx =>
    hgen x (algOfSize_mono50 ((Nat.le_succ s).trans ((succ_le_growth5 hG s).trans h1)) hx)
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨H, hHNonneg, hErrorBound, hEstimate11⟩
    have hτ : ∀ l, AlgOfSize2 (G (s + 1)) X.τ (X.τ l) := fun l =>
      algOfSize_mono50 (hG.1 (by omega)) (X.alg_of_size_basis_elem hMAux8 l)
    have hg : G (G (G (s + 1))) ≤ G' s :=
      (hG.1 (hG.1 (hG.1 (succ_le_growth5 hG s)))).trans (hle 4 (by norm_num))
    have hgs : s ≤ G (s + 1) := (Nat.le_succ s).trans ((Nat.le_succ _).trans (succ_le_growth5 hG _))
    have hTauMem12 : ∀ l, X.τ l ∈ z.A := fun l =>
      hgen _ (algOfSize_mono50 ((show G (s + 1) ≤ G (G (G (s + 1))) from le_iterate_growth4 hG 2 _).trans hg) (hτ l))
    apply X.val_aeval_ne_zero z hG hMAux8 hR hgen hg X.τ hτ H (bounded_mono208 hgs hErrorBound) (X.aeval_basis_ne_zero hHNonneg)
    rw [(ScaledPoint.aeval_mem_and_val_aeval31 z X.τ hTauMem12 H).2]
    exact hEstimate11
  · exact fun x hx0 hx => X.val_ne_zero_and_val_inv4 z hG hMAux8 hgen h1 hx0 hx
  · intro ι _ w hw
    have hwAux5 : ∀ i, w i ∈ z.A := fun i => hs _ (hw i)
    refine ⟨fun p => ⟨(ScaledPoint.aeval_mem_and_val_aeval31 z w hwAux5 p).2, fun hp hz => ?_⟩, fun hcard x hx hxs => ?_⟩
    · by_contra hNonzero
      exact X.val_aeval_ne_zero z hG hMAux8 hR hgen h2 w hw p hp hNonzero ((ScaledPoint.aeval_mem_and_val_aeval31
          z w hwAux5 p).2.trans hz)
    · obtain ⟨a, b, ha, hb, hNonneg6, hab⟩ :=
        (hQ X.toIndependentParameterField8 s ι w x ⟨(show Fintype.card X.toIndependentParameterField8.τ =
            n from Fintype.card_eq_nat_card.trans
          ((Nat.card_eq_fintype_card (α := Fin n)).trans (Fintype.card_fin n))).le.trans hns, hcard, hw⟩ hxs hx : QuotOfSize2 (G s) w x)
      have hwG : ∀ i, AlgOfSize2 (G s) X.τ (w i) := fun i =>
        algOfSize_mono50 ((Nat.le_succ s).trans (succ_le_growth5 hG s)) (hw i)
      have hbv := X.val_aeval_ne_zero z hG hMAux8 hR hgen h3 w hwG b hb hNonneg6
      obtain ⟨hScaleEq, hMapIdentity2⟩ := ScaledPoint.aeval_mem_and_val_aeval31 z w hwAux5 b
      obtain ⟨-, hPlaceAux3⟩ := ScaledPoint.aeval_mem_and_val_aeval31 z w hwAux5 a
      have hVal2 : z.val (aeval w b) * z.val x = z.val (aeval w a) := by
        rw [← ScaledPoint.val_mul42 z hScaleEq (hs x hxs)]
        exact congrArg z.val hab
      have hxv : z.val x = aeval (z.val ∘ w) a / aeval (z.val ∘ w) b := by
        rw [← hPlaceAux3, ← hMapIdentity2, eq_div_iff hbv, mul_comm, hVal2]
      rw [hxv]
      exact div_mem (aeval_mem_closure_range2 _ a) (aeval_mem_closure_range2 _ b)

end ArithmeticCore.MilnorWood2.Cone
