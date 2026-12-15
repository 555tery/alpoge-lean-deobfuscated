/- Reading edition
Combines bounded quotient representations with number field height estimates to control
specialised values using the heights of the generating coordinates.
-/

module
public import P.Vojta.E.EffectiveFieldReductionStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.Field
open StatementData NumberField Height MvPolynomial Module

namespace SpecialisedHeightBoundOfLift

theorem self_le_growth {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) (b + 2))).trans (hG.2 b)

theorem three_mul_le_growth2 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : 3 * b ≤ G b := by
  have h1 : 3 * b ≤ (b + 2) ^ 2 := by nlinarith
  have h2 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  exact h1.trans (h2.trans (hG.2 b))

theorem iterate_le_lift_of_le_ninety_nine4 {G G' : ℕ → ℕ} (hL : Lift G G') {n : ℕ} (hn : n ≤ 99) (b : ℕ) : G^[n] b ≤ G' b :=
  (Function.monotone_iterate_of_id_le (self_le_growth hL.1) hn b).trans (hL.2 b)

theorem alg_of_size_mono2 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (hg : g ≤ g')
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, ⟨hdeg, hsum⟩, hRealization⟩ := hx
  exact ⟨H, hH, ⟨hdeg.trans hg, hsum.trans (Nat.pow_le_pow_right (by omega) hg)⟩, hRealization⟩

theorem bounded_one {σ : Type} (g : ℕ) : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  simp [MvPolynomial.support_one, Nat.one_le_two_pow]

theorem ht_nonneg {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x := by
  unfold ht
  positivity

theorem map_aeval_int {ι A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (v : ι → A)
    (p : MvPolynomial ι ℤ) : φ (aeval v p) = aeval (fun l => φ (v l)) p := by
  induction p using MvPolynomial.induction_on <;> simp_all

theorem val_eq_phi_of_mem10 {K F : Type} [Field K] [Field F] (z : ArithmeticCore.V.RationalPoint2 K F) {x : K} (hx : x ∈ z.A) :
    z.val x = z.φ ⟨x, hx⟩ := by
  simp [ArithmeticCore.V.RationalPoint2.val, hx]

theorem mem_and_val_mul {K F : Type} [Field K] [Field F] (z : ArithmeticCore.V.RationalPoint2 K F) {x x' : K} (hx : x ∈ z.A)
    (hx' : x' ∈ z.A) : z.val (x * x') = z.val x * z.val x' := by
  rw [val_eq_phi_of_mem10 z hx, val_eq_phi_of_mem10 z hx', val_eq_phi_of_mem10 z (z.A.mul_mem hx hx'), ← map_mul]
  rfl

theorem aeval_mem_and_val_aeval22 {ι K F : Type} [Field K] [Field F] (z : ArithmeticCore.V.RationalPoint2 K F) {w : ι →
    K} (hw : ∀ l, w l ∈ z.A)
    (p : MvPolynomial ι ℤ) : aeval w p ∈ z.A ∧ z.val (aeval w p) = aeval (fun l => z.val (w l)) p := by
  let v : ι → z.A := fun l => ⟨w l, hw l⟩
  have he : aeval w p = z.A.subtype (aeval v p) := by
    rw [map_aeval_int]
    rfl
  refine ⟨he ▸ (aeval v p).2, ?_⟩
  have hWitness : (fun l => z.val (w l)) = fun l => z.φ (v l) := funext fun l => val_eq_phi_of_mem10 z (hw l)
  rw [hWitness, ← map_aeval_int, val_eq_phi_of_mem10 z (he ▸ (aeval v p).2)]
  congr 1
  exact Subtype.ext he

end SpecialisedHeightBoundOfLift

open SpecialisedHeightBoundOfLift in
theorem independence_of_quotient_bounds : SpecialisedHeightBoundOfLift := by
  classical
  intro G G' hL hS hQ E g ι _ w S hw hFinite5 hgen
  obtain ⟨hTauSpec14, hIndexCard2, hwa⟩ := hw
  have hq : ∀ f ∈ S, QuotOfSize2 (G g) w f := fun f hf =>
    hS.2.2.2.2.1 E g ι w f ⟨hTauSpec14, hIndexCard2, hwa⟩ (hFinite5.2 f hf) (hgen f hf)
  choose! num den hnd using hq
  have hgLe : g ≤ G g := self_le_growth hL.1 g
  have hGOne : G g ≤ G' g := iterate_le_lift_of_le_ninety_nine4 hL (n := 1) (by omega) g
  have hGSq : G (G g) ≤ G' g := iterate_le_lift_of_le_ninety_nine4 hL (n := 2) (by omega) g
  refine ⟨S ∪ Finset.univ.image w ∪ S.image fun f => (aeval w (den f))⁻¹, ⟨?_, ?_⟩, ?_⟩
  · have h1 := Finset.card_union_le (S ∪ Finset.univ.image w) (S.image fun f => (aeval w (den f))⁻¹)
    have h2 := Finset.card_union_le S (Finset.univ.image w)
    have h3 : (Finset.univ.image w).card ≤ g := Finset.card_image_le.trans (by simpa using hIndexCard2)
    have h4 : (S.image fun f => (aeval w (den f))⁻¹).card ≤ g := Finset.card_image_le.trans hFinite5.1
    have h5 := three_mul_le_growth2 hL.1 g
    have h6 := hFinite5.1
    omega
  · intro x hx
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with (hx | ⟨l, rfl⟩) | ⟨f, hf, rfl⟩
    · exact alg_of_size_mono2 (hgLe.trans hGOne) (hFinite5.2 x hx)
    · exact alg_of_size_mono2 (hgLe.trans hGOne) (hwa l)
    · obtain ⟨-, hb, hNonzero, -⟩ := hnd f hf
      refine alg_of_size_mono2 hGSq ((hS.2.1 E (G g) ι).1 w _ (fun l => alg_of_size_mono2 hgLe (hwa l)) ?_)
      exact ⟨1, den f, bounded_one _, hb, hNonzero, by rw [map_one, mul_inv_cancel₀ hNonzero]⟩
  · intro F _ _ z hz f hf
    have hwAux5 : ∀ l, w l ∈ z.A := fun l => hz _ (by simp)
    have hfA : f ∈ z.A := hz _ (by simp [hf])
    have hiAux : (aeval w (den f))⁻¹ ∈ z.A := hz _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hf))
    obtain ⟨ha, hb, hNonzero, heq⟩ := hnd f hf
    obtain ⟨hScaleEq, hbv⟩ := aeval_mem_and_val_aeval22 z hwAux5 (den f)
    obtain ⟨-, hav⟩ := aeval_mem_and_val_aeval22 z hwAux5 (num f)
    have hBase4 : z.val (aeval w (den f)) * z.val (aeval w (den f))⁻¹ = 1 := by
      rw [← mem_and_val_mul z hScaleEq hiAux, mul_inv_cancel₀ hNonzero, val_eq_phi_of_mem10 z z.A.one_mem]
      exact map_one z.φ
    have hne' : aeval (fun l => z.val (w l)) (den f) ≠ 0 := hbv ▸ left_ne_zero_of_mul_eq_one hBase4
    have heq' : aeval (fun l => z.val (w l)) (den f) * z.val f = aeval (fun l => z.val (w l)) (num f) := by
      rw [← hbv, ← hav, ← mem_and_val_mul z hScaleEq hfA, heq]
    have hHeight := hQ (G g) F ι (fun l => z.val (w l)) (z.val f) ⟨num f, den f, ha, hb, hne', heq'⟩
    have hsum : 0 ≤ 1 + ∑ l, ht (z.val (w l)) :=
      add_nonneg zero_le_one (Finset.sum_nonneg fun l _ => ht_nonneg _)
    exact hHeight.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hGSq) hsum)

end ArithmeticCore.V.Vojta.Field
