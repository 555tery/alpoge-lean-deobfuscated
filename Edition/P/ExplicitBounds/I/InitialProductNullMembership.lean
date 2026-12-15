/- Reading edition
Transports span and relation membership through copy embeddings and combines per-copy
bounds to show the initial interpolated product lies in the first null stage plus
relations.
-/

import P.ExplicitBounds.S.SubstitutedFormAuxiliaryMembership
import P.ExplicitBounds.E.EncodingBudgetInequalities

section

noncomputable section

namespace ArithBounds.AlgebraicStep

open AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithBounds.WittPolynomials
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

section Helpers

variable {p : ℕ}

private theorem mem_null_succ_of_bounds [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type} {n k : ℕ}
    {rr : CoordinateFamily p κ (CoordPolynomial K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → CoordPolynomial K fun _ : ι => n}
    {j : ℕ} {x : CoordPolynomial K fun _ : ι => n} (h1 : x ∈ weightAtMost p (fun _ : ι => n) K 1 k)
    (h2 : x ∈ weightAtMost p (fun _ : ι => n) K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ ArithmeticCore.relationSpace p K n k rr ⊔
      ArithmeticCore.null p K n k rr τ γ U j) * weightAtMost p (fun _ : ι => n) K 1 k) :
    x ∈ ArithmeticCore.null p K n k rr τ γ U (j + 1) :=
  Submodule.mem_sup_right
    (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)

private theorem mem_mul_of_le_le {R A : Type} [CommSemiring R] [Semiring A] [Algebra R A]
    {M M' N N' : Submodule R A} (hM : M ≤ M') (hN : N ≤ N') {x : A} (hx : x ∈ M * N) :
    x ∈ M' * N' :=
  mul_le_mul' hM hN hx

private theorem embedCopy_mem_mul [Fact p.Prime] {d r m : ℕ} (i : Fin d)
    {M : Submodule (PrimeFieldClosure p) (CoordPolynomial (PrimeFieldClosure p) (uniformDepth r m))}
    {M' : Submodule (PrimeFieldClosure p) (CoordPolynomial (PrimeFieldClosure p) (uniformDepthProd d r m))}
    (hM : M.map (embedCopy p _ d r m i).toLinearMap ≤ M') {a : ℝ} {x : CoordPolynomial (PrimeFieldClosure p) (uniformDepth r m)}
    (hx : x ∈ M * weightAtMost p (uniformDepth r m) _ 1 a) :
    embedCopy p _ d r m i x ∈ M' * weightAtMost p (uniformDepthProd d r m) _ 1 a := by
  have hN : (weightAtMost p (uniformDepth r m) (PrimeFieldClosure p) 1 a).map (embedCopy p _ d r m i).toLinearMap ≤
      weightAtMost p (uniformDepthProd d r m) _ 1 a :=
    Submodule.map_le_iff_le_comap.2 fun Q hQ => embedCopy_mem_weightAtMost p d r m i 1 a Q hQ
  have hx' := Submodule.mem_map_of_mem (f := (embedCopy p _ d r m i).toLinearMap) hx
  rw [Submodule.map_mul] at hx'
  exact mem_mul_of_le_le hM hN hx'

private theorem embedCopy_mem_span_sup [Fact p.Prime] (d r m k : ℕ) (i : Fin d)
    (S : Set (CoordPolynomial (PrimeFieldClosure p) (uniformDepth r m))) (a b : ℝ) {x : CoordPolynomial
        (PrimeFieldClosure p) (uniformDepth r m)}
    (hx : x ∈ Submodule.span _ S * weightAtMost p (uniformDepth r m) _ 1 a ⊔
      relationSubspace p (PrimeFieldClosure p) r m k * weightAtMost p (uniformDepth r m) _ 1 b) :
    embedCopy p _ d r m i x ∈
      Submodule.span _ ((embedCopy p _ d r m i).toLinearMap '' S) *
          weightAtMost p (uniformDepthProd d r m) _ 1 a ⊔
        relationSubspaceProd p (PrimeFieldClosure p) d r m k * weightAtMost p (uniformDepthProd d r m) _ 1 b := by
  obtain ⟨u, hu, v, hWitness, rfl⟩ := Submodule.mem_sup.1 hx
  rw [map_add]
  exact add_mem (Submodule.mem_sup_left (embedCopy_mem_mul i (Submodule.map_span _ _).le hu))
    (Submodule.mem_sup_right
      (embedCopy_mem_mul i (relationSubspace_map_le p d r m k i) hWitness))

private theorem map_span_frobenius_le [Fact p.Prime] (d r m k G : ℕ) (i : Fin d) :
    (Submodule.span (PrimeFieldClosure p) {frobeniusVar p _ r m ArithmeticCore.HeightElimination.AuxVar2.energy ^ G} ⊔
        relationSubspace p (PrimeFieldClosure p) r m k).map (embedCopy p _ d r m i).toLinearMap ≤
      Submodule.span (PrimeFieldClosure p) {wittFrobeniusSubstitution p (uniformDepthProd d r m) _ (X
          (ArithmeticCore.HeightElimination.AuxVar2.energy, i)) ^ G} ⊔
        relationSubspaceProd p (PrimeFieldClosure p) d r m k := by
  rw [Submodule.map_sup, Submodule.map_span, Set.image_singleton]
  refine sup_le_sup (le_of_eq ?_) (relationSubspace_map_le p d r m k i)
  rw [AlgHom.toLinearMap_apply, map_pow, frobeniusVar, embedCopy_frobenius, rename_X]

private theorem prod_mem_null_one [Fact p.Prime] {d r s l m κ k : ℕ} (τ : ArithmeticCore.HeightElimination.AuxVar2 r → ℝ)
    (hk : d * (auxDegreeBound r s l m + ArithmeticCore.HeightElimination.baseMultiplicity m * (l - (2 * s + 1))) ≤ k)
    (g : Fin d → CoordPolynomial (PrimeFieldClosure p) (uniformDepthProd d r m))
    (hg : ∀ i, g i ∈ weightAtMost p (uniformDepthProd d r m) _ 1 (auxDegreeBound r s l m) ∧
      g i ∈ weightAtMost p (uniformDepthProd d r m) _ (fun x => τ x.1) (weightedBudget r s l m τ) ∧
      g i ∈ (Submodule.span _
          {wittFrobeniusSubstitution p (uniformDepthProd d r m) (PrimeFieldClosure p)
              (X (ArithmeticCore.HeightElimination.AuxVar2.energy,
              i)) ^ (ArithmeticCore.HeightElimination.baseMultiplicity
              m * (l - (2 * s + 1)))} ⊔
        relationSubspaceProd p _ d r m k) *
          weightAtMost p (uniformDepthProd d r m) _ 1 (auxDegreeBound r s l m)) :
    ∏ i, g i ∈ ArithmeticCore.HeightElimination.relationNullSubmodule p (PrimeFieldClosure p) d r m k τ
        (ArithmeticCore.HeightElimination.indicatorWeight d r s l m κ τ)
        (ArithmeticCore.HeightElimination.vanishingOrders d s l m κ)
        1 := by
  classical
  set G := ArithmeticCore.HeightElimination.baseMultiplicity m * (l - (2 * s + 1))
  have hG : (0 : ℝ) ≤ G := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ auxDegreeBound r s l m := Nat.cast_nonneg _
  have hScaledLeK : (d : ℝ) * (auxDegreeBound r s l m + G) ≤ k := by exact_mod_cast hk
  have hdNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hA : ∀ i : Fin d, Submodule.span (PrimeFieldClosure p)
      {wittFrobeniusSubstitution p (uniformDepthProd d r m) (PrimeFieldClosure p)
          (X (ArithmeticCore.HeightElimination.AuxVar2.energy, i)) ^ G} ≤
        weightAtMost p (uniformDepthProd d r m) _ 1 G := fun i => by
    have hX : wittFrobeniusSubstitution p (uniformDepthProd d r m) (PrimeFieldClosure p)
        (X (ArithmeticCore.HeightElimination.AuxVar2.energy, i)) ∈
        weightAtMost p (uniformDepthProd d r m) _ 1 1 := by
      simpa using frobeniusLift_mem_weightAtMost2 (p := p) (fun _ => Nat.le_add_left 1 m)
        (isHomogeneous_X (PrimeFieldClosure p) (ArithmeticCore.HeightElimination.AuxVar2.energy, i))
    exact (Submodule.span_singleton_le_iff_mem _ _).2 (by simpa using pow_mem_weight_le hX G)
  have hy : ∀ i, g i ∈ Submodule.span (PrimeFieldClosure p)
      {wittFrobeniusSubstitution p (uniformDepthProd d r m) (PrimeFieldClosure p)
          (X (ArithmeticCore.HeightElimination.AuxVar2.energy, i)) ^ G} *
        weightAtMost p (uniformDepthProd d r m) _ 1 (auxDegreeBound r s l m) ⊔
      relationSubspaceProd p _ d r m k *
        weightAtMost p (uniformDepthProd d r m) _ 1 (auxDegreeBound r s l m) := fun i => by
    rw [← Submodule.sup_mul]; exact (hg i).2.2
  have hP := (prod_mem_sup_mul_weightAtMost (relationSubspaceProd p _ d r m k) _ g
    (β := G + auxDegreeBound r s l m) le_rfl (by linarith) (by linarith) hA hy (fun i => (hg i).1)
    Finset.univ).2
  rw [Finset.card_univ, Fintype.card_fin] at hP
  refine mem_null_succ_of_bounds (rr := relationFamilyProd p _ d r m) (j := 0) ?_ ?_ fun _ => ?_
  · refine mem_weight_at_most_of_le (prod_mem_weightAtMost _ g _ fun i _ => (hg i).1) ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith [mul_nonneg hdNonneg hG]
  · refine mem_weight_at_most_of_le (prod_mem_weightAtMost _ g _ fun i _ => (hg i).2.1) (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ArithmeticCore.HeightElimination.indicatorWeight,
      weightedBudget]
    push_cast; ring
  · obtain ⟨u, hu, v, hWitness, huv⟩ := Submodule.mem_sup.1 hP
    rw [← huv]
    refine add_mem (mem_mul_of_le_le ?_ (weight_at_most_mono3 (by nlinarith [mul_nonneg hdNonneg hG])) hu)
      (mem_mul_of_le_le (le_sup_right.trans le_sup_left) (weight_at_most_mono3 (by linarith)) hWitness)
    rw [Submodule.prod_span_singleton, Finset.prod_pow]
    exact le_sup_left.trans le_sup_left

end Helpers

theorem interpolatedProduct_zero_mem (s l m κ d r k : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) (hl : 2 * s + 1 ≤ l)
    (hk : ArithmeticCore.HeightElimination.requiredDegree d r s l m κ ≤ k) (p : ℕ) [Fact p.Prime] (hp : k < p)
    (h : MvPolynomial (Fin 2) (PrimeFieldClosure p)) (δ : ℕ) (h0 : h ≠ 0) (hh : h.IsHomogeneous δ)
    (hδ : δ ≤ κ) (hFrobeniusLiftMem : wittFrobeniusSubstitution p _ (PrimeFieldClosure p) h ∈
        auxiliaryProductSpace p (PrimeFieldClosure p) m (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ)
    (τ : ArithmeticCore.HeightElimination.AuxVar2 r → ℝ) (hτ : ∀ x, 0 ≤ τ x) :
    wittFrobeniusSubstitution p (uniformDepthProd d r m) _ (interpolatedProduct (PrimeFieldClosure p) d r h κ δ 0) ∈
      (ArithmeticCore.HeightElimination.relationNullSubmodule p (PrimeFieldClosure p) d r m k τ
          (ArithmeticCore.HeightElimination.indicatorWeight d r s l m κ τ)
          (ArithmeticCore.HeightElimination.vanishingOrders d s l m κ) 1 ⊔
          relationSubspaceProd p (PrimeFieldClosure p) d r m k) *
        weightAtMost p (uniformDepthProd d r m) _ 1 ((ArithmeticCore.HeightElimination.requiredDegree d r s l m κ / 2 : ℕ) : ℝ) := by
  obtain ⟨hScaleSpec, -, hScaleAux⟩ := encode_dominates_parameters s l m κ d r hd hr
  have htd : h.totalDegree ≤ δ := (hh.totalDegree h0).le
  set y := wittFrobeniusSubstitution p (uniformDepth r m) _
    (aeval (![X ArithmeticCore.HeightElimination.AuxVar2.a, X ArithmeticCore.HeightElimination.AuxVar2.c -
        X ArithmeticCore.HeightElimination.AuxVar2.a] : Fin 2 → MvPolynomial
        (ArithmeticCore.HeightElimination.AuxVar2 r) (PrimeFieldClosure p)) h)
  have hTauEstimate := frobenius_substForm_mem_aux_sup p r s l m k hr hl (by omega) (by omega) τ hτ h δ htd
    hFrobeniusLiftMem
  have hStageZeroEq : wittFrobeniusSubstitution p (uniformDepthProd d r m) _ (interpolatedProduct (PrimeFieldClosure p) d r h κ δ 0) =
      ∏ i, embedCopy p _ d r m i y := by
    simp [interpolatedProduct, y, embedCopy_frobenius, substFormCopy_eq_rename]
  rw [hStageZeroEq]
  have hg0 : (0 : ℝ) ≤ gapExponent r s l m := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ auxDegreeBound r s l m := Nat.cast_nonneg _
  have hRDeltaNonneg : (0 : ℝ) ≤ r * δ := by positivity
  have hdNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hA : ∀ i,
      Submodule.span (PrimeFieldClosure p) ((embedCopy p _ d r m i).toLinearMap '' auxiliaryGenerators p r s l m k τ) ≤
        weightAtMost p (uniformDepthProd d r m) _ 1 (auxDegreeBound r s l m) := fun i =>
    Submodule.span_le.2 (by rintro _ ⟨Q, hQ, rfl⟩; exact embedCopy_mem_weightAtMost p d r m i 1 _ Q hQ.2.1)
  have hP := (prod_mem_sup_mul_weightAtMost (relationSubspaceProd p _ d r m k)
    (fun i => Submodule.span _ ((embedCopy p _ d r m i).toLinearMap '' auxiliaryGenerators p r s l m k τ))
    (fun i => embedCopy p _ d r m i y)
    (β := auxDegreeBound r s l m + (2 * gapExponent r s l m + ((r : ℝ) + 1) * δ)) le_rfl
    (by nlinarith) (by nlinarith) hA (fun i => embedCopy_mem_span_sup d r m k i _ _ _ hTauEstimate)
    (fun i => embedCopy_mem_weightAtMost p d r m i 1 _ _ (frobenius_substForm_mem_weightAtMost p _ r m h δ htd))
    Finset.univ).2
  rw [Finset.card_univ, Fintype.card_fin] at hP
  have hb := (Nat.cast_le (α := ℝ)).2 (step_budget_le_half_encode d r s l m κ δ hd hr hδ)
  push_cast at hb
  have hSpanProdLe : ∏ i, Submodule.span (PrimeFieldClosure p)
      ((embedCopy p _ d r m i).toLinearMap '' auxiliaryGenerators p r s l m k τ) ≤
        ArithmeticCore.HeightElimination.relationNullSubmodule p (PrimeFieldClosure p) d r m k τ
            (ArithmeticCore.HeightElimination.indicatorWeight d r s l m κ τ)
            (ArithmeticCore.HeightElimination.vanishingOrders d s l m κ) 1 :=
            by
    rw [Submodule.prod_span]
    refine Submodule.span_le.2 fun z hz => ?_
    obtain ⟨g, hg, rfl⟩ := (Set.mem_finsetProd _ _ _).1 hz
    refine prod_mem_null_one τ ((null_budget_le_encode d r s l m κ hr).trans hk) g fun i => ?_
    obtain ⟨Q, hQ, hImageEq⟩ := hg (Finset.mem_univ i)
    rw [← hImageEq]
    exact ⟨embedCopy_mem_weightAtMost p d r m i 1 _ Q hQ.2.1, embedCopy_mem_weightAtMost p d r m i τ _ Q hQ.2.2,
      embedCopy_mem_mul i (map_span_frobenius_le d r m k _ i) hQ.1⟩
  obtain ⟨u, hu, v, hWitness, huv⟩ := Submodule.mem_sup.1 hP
  rw [← huv]
  refine add_mem (mem_mul_of_le_le (hSpanProdLe.trans le_sup_left) (weight_at_most_mono3 ?_) hu)
    (mem_mul_of_le_le le_sup_right (weight_at_most_mono3 ?_) hWitness)
  · nlinarith [mul_nonneg hdNonneg hK0]
  · nlinarith

end ArithBounds.AlgebraicStep
