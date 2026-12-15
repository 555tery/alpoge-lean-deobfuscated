/- Reading edition
Combines polynomial box estimates and quotient height bounds to establish local
realizability, preservation of nonzero elements, and height bounds for specialized values.
-/

module
public import P.Arithmetic.S.SpecializationBoundMonotonicity

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Main7
open StatementData NumberField MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.Field ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.HeightBoundAssembly

section Point
variable {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F)

private theorem aeval_mem_and_val_aeval16 {ι : Type} (u : ι → K) (hu : ∀ l, u l ∈ z.A) (p : MvPolynomial ι ℤ) :
    aeval u p ∈ z.A ∧ z.val (aeval u p) = aeval (z.val ∘ u) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [eq_intCast, map_intCast]
    exact ⟨intCast_mem z.A a, val_int_cast4 z a⟩
  | add p q hp hq =>
    simp only [map_add]
    exact ⟨z.A.add_mem hp.1 hq.1, by rw [mem_and_val_add z hp.1 hq.1, hp.2, hq.2]⟩
  | mul_X p i hp =>
    simp only [map_mul, aeval_X]
    exact ⟨z.A.mul_mem hp.1 (hu i), by rw [mem_and_val_mul z hp.1 (hu i), hp.2]; rfl⟩

private theorem specialises_of_mem {ι : Type} (u : ι → K) (hu : ∀ l, u l ∈ z.A) : Specialises2 u (z.val ∘ u) :=
  fun f hf => by rw [← (aeval_mem_and_val_aeval16 z u hu f).2, hf, val_zero2]

private theorem mem_and_quot_of_size_of_val_ne_zero (hz : InvMemOfValNeZero z) {ι : Type} {u : ι → K} (hu : ∀ l, u l ∈ z.A) {e : ℕ} {x : K}
    {a b : MvPolynomial ι ℤ} (ha : Bounded2 e a) (hb : Bounded2 e b) (hNonneg6 : aeval u b ≠ 0)
    (hx : aeval u b * x = aeval u a) (hWitness : z.val (aeval u b) ≠ 0) :
    x ∈ z.A ∧ QuotOfSize2 e (z.val ∘ u) (z.val x) := by
  obtain ⟨hScaleEq, hbv⟩ := aeval_mem_and_val_aeval16 z u hu b
  obtain ⟨hAbsLe, hav⟩ := aeval_mem_and_val_aeval16 z u hu a
  have hxe : x = aeval u a / aeval u b := eq_div_of_mul_eq hNonneg6 (by rw [mul_comm]; exact hx)
  obtain ⟨hxA, hxv⟩ := div_mem_and_val_div5 z hz hAbsLe hScaleEq hWitness
  rw [← hxe] at hxA hxv
  refine ⟨hxA, a, b, ha, hb, by rw [← hbv]; exact hWitness, ?_⟩
  rw [← hbv, ← hav, hxv]
  field_simp

end Point

private theorem bounded_one {σ : Type} (k : ℕ) : Bounded2 k (1 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simp [Nat.one_le_two_pow]⟩

namespace GaussianRayAgreement
variable (X : GaussianRayAgreement)

private def constantsFunctionsAndCoordinates : (X.γ ⊕ X.ι) ⊕ Fin X.s → X.K := Sum.elim (Sum.elim X.c X.w) X.T

variable {X}

private theorem cone_generators_mem : ∀ l, X.constantsFunctionsAndCoordinates l ∈ X.z.A := by
  rintro ((k | l) | i)
  exacts [X.mem.1 k, X.mem.2.1 l, X.mem.2.2 i]

private theorem cone_generators_alg_of_size {g : ℕ} (hS : X.Size2 g) : ∀ l, AlgOfSize2 g X.y (X.constantsFunctionsAndCoordinates l) := by
  rintro ((k | l) | i)
  exacts [hS.size.1 k, hS.size.2.1 l, hS.size.2.2 i]

private theorem cone_generators_comp_eq_y : X.constantsFunctionsAndCoordinates ∘ Sum.elim (fun i => Sum.inl (Sum.inl (X.j i))) Sum.inr = X.y := by
  funext i
  rcases i with i | i <;> rfl

private theorem gen_cone_generators_eq_top {g : ℕ} (hS : X.Size2 g) : gen X.constantsFunctionsAndCoordinates = ⊤ := by
  refine eq_top_iff.2 (hS.top ▸ IntermediateField.adjoin.mono _ _ _ ?_)
  rintro _ ⟨l, rfl⟩
  exact ⟨Sum.inl l, rfl⟩

private theorem card_y_index_le {g : ℕ} (hS : X.Size2 g) : Fintype.card (Fin X.m ⊕ Fin X.s) ≤ g := by
  have := hS.card_le; omega

private theorem card_cone_generator_index_le {g : ℕ} (hS : X.Size2 g) : Fintype.card ((X.γ ⊕ X.ι) ⊕ Fin X.s) ≤ g := by
  have := hS.card_le
  simp only [Fintype.card_sum, Fintype.card_fin] at this ⊢
  omega

variable {G : ℕ → ℕ}

private theorem quot_of_size_of_mem_gen (additionLawsExistIff : Size2.BoxEstimates G) {g : ℕ} (hS : X.Size2 g) {ι : Type} [Fintype ι] (u : ι → X.K)
    (hc : Fintype.card ι ≤ g) (hu : ∀ l, AlgOfSize2 g X.y (u l)) {x : X.K} (hx : AlgOfSize2 g X.y x)
    (hxu : x ∈ gen u) : QuotOfSize2 (G g) u x :=
  additionLawsExistIff.2.2.2.2.1 (ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.HeightBoundAssembly.GaussianRayAgreement.independentFamilyOfSize X hS) g ι u x ⟨card_y_index_le hS, hc, hu⟩ hx hxu

private theorem val_aeval_ne_zero_of_not_exceptional (hG : Good G) (additionLawsExistIff : Size2.BoxEstimates G) {g e : ℕ} (hS : X.Size2 g)
    (hE : ¬ Exceptional2 e (X.z.val ∘ X.y)) (he : G (G g) ≤ e) {b : MvPolynomial ((X.γ ⊕ X.ι) ⊕ Fin X.s) ℤ}
    (hb : Bounded2 (G g) b) (hNonneg6 : aeval X.constantsFunctionsAndCoordinates b ≠ 0) : X.z.val (aeval X.constantsFunctionsAndCoordinates b) ≠ 0 := by
  intro hWitness
  obtain ⟨H, hHNonneg, hErrorBound, hH⟩ := additionLawsExistIff.2.2.2.2.2.2.2.2.1 (ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.HeightBoundAssembly.GaussianRayAgreement.independentFamilyOfSize X hS) (G g)
    _ X.constantsFunctionsAndCoordinates _ b cone_generators_comp_eq_y (fun l => alg_of_size_mono2 (cone_generators_alg_of_size hS l) (hG.lowerTail g).le) hb hNonneg6
  have h0 := hH ℚ (X.z.val ∘ X.constantsFunctionsAndCoordinates) (specialises_of_mem X.z X.constantsFunctionsAndCoordinates cone_generators_mem)
    (by rw [← (aeval_mem_and_val_aeval16 X.z X.constantsFunctionsAndCoordinates cone_generators_mem b).2]; exact hWitness)
  refine hE ⟨H, hHNonneg, polynomial_bound_mono hErrorBound he, ?_⟩
  have hc : (X.z.val ∘ X.constantsFunctionsAndCoordinates) ∘ Sum.elim (fun i => Sum.inl (Sum.inl (X.j i))) Sum.inr = X.z.val ∘ X.y :=
    congrArg (X.z.val ∘ ·) cone_generators_comp_eq_y
  exact (congrArg (fun f => aeval f H) hc).symm.trans h0

private theorem val_ne_zero_of_bounded_elements (additionLawsExistIff : Size2.BoxEstimates G) {g e k : ℕ} (hS : X.Size2 g) (hR : ContainsAlgebraicElementsOfSize e X.y X.z)
    {x : X.K} (hx : AlgOfSize2 k X.y x) (hk : k ≤ e) (hGrowth5 : G k ≤ e) (hx0 : x ≠ 0) : X.z.val x ≠ 0 := by
  have hi := (additionLawsExistIff.1 (ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.HeightBoundAssembly.GaussianRayAgreement.independentFamilyOfSize X hS) k x x hx hx).2.2.2.1
  have h1 := hR x (alg_of_size_mono2 hx hk)
  have h2 := hR x⁻¹ (alg_of_size_mono2 hi hGrowth5)
  intro h0
  have h := mem_and_val_mul X.z h1 h2
  rw [mul_inv_cancel₀ hx0, val_one2, h0, zero_mul] at h
  exact one_ne_zero h

private theorem val_aeval_ne_zero_of_bounded_elements (hG : Good G) (additionLawsExistIff : Size2.BoxEstimates G) {g e : ℕ} (hS : X.Size2 g)
    (hR : ContainsAlgebraicElementsOfSize e X.y X.z) (he : G (G (G g)) ≤ e) {ι : Type} [Fintype ι] {u : ι → X.K}
    (hu : ∀ l, AlgOfSize2 g X.y (u l)) {b : MvPolynomial ι ℤ} (hb : Bounded2 (G g) b) (hNonneg6 : aeval u b ≠ 0) :
    X.z.val (aeval u b) ≠ 0 := by
  have hs : AlgOfSize2 (G (G g)) X.y (aeval u b) :=
    (additionLawsExistIff.2.1 (ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.HeightBoundAssembly.GaussianRayAgreement.independentFamilyOfSize X hS) (G g) ι).1 u _
      (fun l => alg_of_size_mono2 (hu l) (hG.lowerTail g).le) ⟨b, 1, hb, bounded_one _, by simp, by rw [map_one]; exact one_mul _⟩
  exact val_ne_zero_of_bounded_elements additionLawsExistIff hS hR hs ((hG.lowerTail _).le.trans he) he hNonneg6

private theorem locally_realizable_of_admissible2 {G' : ℕ → ℕ} (hL : Lift G G') (additionLawsExistIff : Size2.BoxEstimates G) {g : ℕ} {J : ℝ}
    (h : X.StronglyAdmissible G' g J) : X.Admissible4 g g J := by
  obtain ⟨hS, hT, g', hg', hPolyBound, hExit⟩ := h
  have hG := hL.1
  have hGBound5 : g ≤ G' g' := hg'.trans ((hG.le_growth_iterate 99 g').trans (hL.2 g'))
  refine ⟨hS, hT, ⟨(Nat.cast_le.2 hGBound5).trans hPolyBound.1, fun k => ?_⟩, fun f hf => ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hGBound5) (ht_nonneg _)).trans (hPolyBound.2 k)
  obtain ⟨a, b, ha, hb, hNonneg6, hx⟩ :=
    quot_of_size_of_mem_gen additionLawsExistIff hS X.constantsFunctionsAndCoordinates (card_cone_generator_index_le hS) (cone_generators_alg_of_size hS) hf ((gen_cone_generators_eq_top hS).symm ▸ IntermediateField.mem_top)
  have hWitness := val_aeval_ne_zero_of_not_exceptional hG additionLawsExistIff hS (fun h => hExit (Or.inl h))
    ((hG.iterate_growth_le_tower (i := 2) (by norm_num) le_rfl).trans (hL.2 g)) hb hNonneg6
  exact (mem_and_quot_of_size_of_val_ne_zero X.z X.isLocal cone_generators_mem ha hb hNonneg6 hx hWitness).1

private theorem residue_bounds_of_locally_realizable {G' : ℕ → ℕ} (hL : Lift G G') (additionLawsExistIff : Size2.BoxEstimates G) (hQ : QuotientHeightBound G) {g : ℕ}
    {J : ℝ} (h : X.Admissible4 g (G' g) J) (f : X.K) (hf : AlgOfSize2 g X.y f) :
    (f ≠ 0 → X.z.val f ≠ 0) ∧ ht (X.z.val f) ≤ G' g * J ∧
      (f ∈ X.κ → ht (X.z.val f) ≤ G' g * (1 + ∑ k, ht (X.z.val (X.c k)))) := by
  obtain ⟨hS, hT, hPolyBound, hR⟩ := h
  have hG := hL.1
  have CanMatch : ∀ i ≤ 99, G^[i] g ≤ G' g := fun i hi => (hG.iterate_growth_le_tower hi le_rfl).trans (hL.2 g)
  have h3 : G (G (G g)) ≤ G' g := CanMatch 3 (by norm_num)
  have h2 : G (G g) ≤ G' g := CanMatch 2 (by norm_num)
  have h1 : (1 : ℝ) ≤ G' g := by
    have : 1 ≤ G' g := le_trans (by omega) ((hG.add_le_iterate 99 g).trans (hL.2 g))
    exact_mod_cast this
  have hJ1 : (1 : ℝ) ≤ J := h1.trans hPolyBound.1
  have hJNonneg : (0 : ℝ) ≤ J := by linarith
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  refine ⟨fun h0 => val_ne_zero_of_bounded_elements additionLawsExistIff hS hR hf (CanMatch 0 (by norm_num)) (CanMatch 1 (by norm_num)) h0, ?_, ?_⟩
  · have hc : ∀ k, ht (X.z.val (X.c k)) ≤ J := fun k => by
      have := hPolyBound.2 k
      have := ht_nonneg (X.z.val (X.c k))
      nlinarith
    obtain ⟨a, b, ha, hb, hNonneg6, hx⟩ :=
      quot_of_size_of_mem_gen additionLawsExistIff hS X.constantsFunctionsAndCoordinates (card_cone_generator_index_le hS) (cone_generators_alg_of_size hS) hf ((gen_cone_generators_eq_top hS).symm ▸ IntermediateField.mem_top)
    have hWitness := val_aeval_ne_zero_of_bounded_elements hG additionLawsExistIff hS hR h3 (cone_generators_alg_of_size hS) hb hNonneg6
    have hq := hQ (G g) ℚ _ (X.z.val ∘ X.constantsFunctionsAndCoordinates) (X.z.val f) (mem_and_quot_of_size_of_val_ne_zero X.z X.isLocal cone_generators_mem ha hb hNonneg6 hx hWitness).2
    have hl : ∀ l, ht ((X.z.val ∘ X.constantsFunctionsAndCoordinates) l) ≤ (g + 1) * J := by
      rintro ((k | l) | i)
      · exact (hc k).trans (by nlinarith)
      · exact (hT.1 l).trans (by nlinarith)
      · exact (hT.2 i).trans (by nlinarith)
    have hsum : ∑ l, ht ((X.z.val ∘ X.constantsFunctionsAndCoordinates) l) ≤ g * ((g + 1) * J) := by
      refine (Finset.sum_le_sum fun l _ => hl l).trans ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_cone_generator_index_le hS) (by nlinarith)
    have hn : G (G g) * (g + 1) ^ 2 ≤ G' g := by
      have hy : (g + 1) ^ 2 ≤ G^[2] g :=
        ((Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) (by omega))).trans
          ((hG.2 g).trans (hG.iterate_growth_le_tower (i := 1) (by norm_num) le_rfl))
      exact (hG.val_prod_le_add (i := 2) (b := g) (x := G (G g)) le_rfl hy).trans (CanMatch 3 (by norm_num))
    calc ht (X.z.val f) ≤ G (G g) * (1 + ∑ l, ht ((X.z.val ∘ X.constantsFunctionsAndCoordinates) l)) := hq
      _ ≤ G (G g) * ((g + 1) ^ 2 * J) := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        nlinarith [mul_nonneg hg0 hJNonneg]
      _ = ((G (G g) * (g + 1) ^ 2 : ℕ) : ℝ) * J := by push_cast; ring
      _ ≤ G' g * J := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hJNonneg
  · intro hκ
    rw [hS.base] at hκ
    obtain ⟨a, b, ha, hb, hNonneg6, hx⟩ := quot_of_size_of_mem_gen additionLawsExistIff hS X.c (by have := hS.card_le; omega) hS.size.1 hf hκ
    have hWitness := val_aeval_ne_zero_of_bounded_elements hG additionLawsExistIff hS hR h3 hS.size.1 hb hNonneg6
    have hq := hQ (G g) ℚ _ (X.z.val ∘ X.c) (X.z.val f) (mem_and_quot_of_size_of_val_ne_zero X.z X.isLocal X.mem.1 ha hb hNonneg6 hx hWitness).2
    exact hq.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h2)
      (add_nonneg zero_le_one (Finset.sum_nonneg fun k _ => ht_nonneg _)))

end GaussianRayAgreement

theorem place_properties_of_box_estimates : ResidueBoundsFromBoxEstimates := fun _ _ hL additionLawsExistIff hQ _ _ _ =>
  ⟨GaussianRayAgreement.locally_realizable_of_admissible2 hL additionLawsExistIff, GaussianRayAgreement.residue_bounds_of_locally_realizable hL additionLawsExistIff hQ⟩

end ArithmeticCore.V.Main7
