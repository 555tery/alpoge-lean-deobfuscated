/- Reading edition
Relates the Frobenius lift of integer polynomials to Witt homogenization, proving weight
identities, compatibility with sums, powers and renaming, and combines degree budgets to
verify the lifted factor criterion.
-/

import P.ExplicitBounds.W.WittHomogenizationAlgebra
import P.ExplicitBounds.S.SubstitutionDegreeBounds
import P.ExplicitBounds.W.WeightedWittBezoutIdentities
import P.CoordinateModels.W.WittWeightFiltrationsAndAnnihilators
import P.CoordinateModels.W.WeightSubmoduleMonotonicity
import P.CoordinateModels.F.FrobeniusDescentForWittPolynomials
import P.CoordinateModels.D.DepthReductionViaFrobeniusEmbedding

open scoped BigOperators
noncomputable section
namespace ArithBounds.WeightedHomogenization
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

variable {ι κ φ : Type} {n s k : ℕ}

private theorem weight_map_domain {σ τ : Type} (g : σ → τ) (w : τ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight w (Finsupp.mapDomain g a) = Finsupp.weight (fun v => w (g v)) a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [Finsupp.mapDomain_add, map_add, map_add, ha, hb]
  | single u k => rw [Finsupp.mapDomain_single, Finsupp.weight_single, Finsupp.weight_single]

private theorem weight_const_mul {σ : Type} (c : ℕ) (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => c * w v) a = c * Finsupp.weight w a := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem weight_up {σ τ : Type} (f : σ → τ) (e : σ → ℕ) (w : τ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight w (PolynomialElimination.up f e a) = Finsupp.weight (fun v => e v * w (f v)) a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | single u k =>
    rw [PolynomialElimination.up_single, Finsupp.weight_single, Finsupp.weight_single, smul_eq_mul,
      smul_eq_mul]
    ring

private theorem weight_mono2 {σ : Type} {w w' : σ → ℕ} (h : ∀ v, w v ≤ w' v) (a : σ →₀ ℕ) :
    Finsupp.weight w a ≤ Finsupp.weight w' a := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  exact Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ (h v)

section wittFrobeniusSubstitution
variable (p : ℕ) (hn : 0 < n)

private abbrev frobeniusExponentMap : (LiftedVar ι φ s →₀ ℕ) →+ WittMultiIndex (fun _ : LiftedVar ι φ s => n) :=
  PolynomialElimination.up (PolynomialElimination.map_const_bot (dep := fun _ : LiftedVar ι φ s => n) fun _ => hn)
    fun _ => p ^ (n - 1)

private theorem frobeniusLift_X (K : Type) [Field K] (l : LiftedVar ι φ s) :
    wittFrobeniusSubstitution p (fun _ : LiftedVar ι φ s => n) K (X l) =
      X (PolynomialElimination.map_const_bot (dep := fun _ : LiftedVar ι φ s => n) (fun _ => hn) l) ^ p ^ (n - 1) := by
  rw [wittFrobeniusSubstitution, aeval_X]
  simp only [wittVariables, WittVector.coeff_mk, hn, ↓reduceDIte]
  rfl

private theorem frobeniusLift_map_sum_monomial (K : Type) [Field K] {α : Type} (S : Finset α)
    (m : α → LiftedVar ι φ s →₀ ℕ) (c : α → ℤ) :
    wittFrobeniusSubstitution p (fun _ : LiftedVar ι φ s => n) K
            (map (Int.castRingHom K) (∑ a ∈ S, monomial (m a) (c a))) =
      ∑ a ∈ S, monomial (frobeniusExponentMap p hn (m a)) (Int.castRingHom K (c a)) := by
  simp only [map_sum, map_monomial]
  exact Finset.sum_congr rfl fun a _ => PolynomialElimination.map_monomial_of_map_X_pow (frobeniusLift_X p hn K) _ _

private theorem rename_inl_eq_sum (U : MvPolynomial ι ℤ) :
    rename (Sum.inl : ι → LiftedVar ι φ s) U =
      ∑ a ∈ U.support, monomial (Finsupp.mapDomain Sum.inl a) (U.coeff a) := by
  conv_lhs => rw [U.as_sum]
  simp only [map_sum, rename_monomial]

private theorem totalWeight_mapDomain_inl (τ : ι → ℝ) (a : ι →₀ ℕ) :
    tupleWeight p n k τ (frobeniusExponentMap (s := s) (φ := φ) p hn (Finsupp.mapDomain Sum.inl a)) =
      p ^ (n - 1) * Finsupp.weight (scaledWeight n k τ) a := by
  rw [tupleWeight, weight_up, weight_map_domain, ← weight_const_mul]
  refine congrArg (fun w => Finsupp.weight w a) (funext fun v => ?_)
  simp only [PolynomialElimination.map_const_bot, pow_zero, mul_one]
  rfl

end wittFrobeniusSubstitution

section homogenize
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (hn : 0 < n) (τ : ι → ℝ)

omit [Fact p.Prime] in
private theorem homogenizeWitt_monomial (N : ℕ) (m : WittMultiIndex (fun _ : LiftedVar ι φ s => n)) (c : K) :
    homogenizeToWeight p K n k hn τ N (monomial m c) =
      monomial (m + Finsupp.single (homogenizingCoord n hn) (N - tupleWeight p n k τ m)) c := by
  classical
  by_cases hc : c = 0
  · simp [homogenizeToWeight, hc]
  · simp [homogenizeToWeight, support_monomial, hc]

private theorem homogenizeWitt_sum (N : ℕ) {α : Type} (S : Finset α)
    (F : α → CoordPolynomial K (fun _ : LiftedVar ι φ s => n)) :
    homogenizeToWeight p K n k hn τ N (∑ a ∈ S, F a) = ∑ a ∈ S, homogenizeToWeight p K n k hn τ N (F a) :=
  map_sum (AddMonoidHom.mk' _ (homogenizeWitt_add (hn := hn) (τ := τ) N)) F S

private theorem homogenizeWitt_pow {B : CoordPolynomial K (fun _ : LiftedVar ι φ s => n)} {E : ℕ}
    (hB : B ∈ weightAtMost p _ K (liftedWeight n k τ) E) (m : ℕ) :
    homogenizeToWeight p K n k hn τ (p ^ (n - 1) * (m * E)) (B ^ m) =
      homogenizeToWeight p K n k hn τ (p ^ (n - 1) * E) B ^ m := by
  induction m with
  | zero => rw [zero_mul, mul_zero, pow_zero, pow_zero, homogenizeWitt_one, pow_zero]
  | succ m ih =>
    have hCastMulAux := (mem_weightAtMost_iff2 _ _).1
      (by simpa only [← Nat.cast_mul] using pow_mem_weight_le hB m)
    rw [pow_succ, pow_succ, ← ih, ← homogenizeWitt_mul hCastMulAux ((mem_weightAtMost_iff2 _ _).1 hB)]
    congr 1
    ring

variable (p)

private theorem homogenizeWitt_lift_rename (U : MvPolynomial ι ℤ) :
    homogenizeToWeight p (PrimeCoordinates.PrimeFieldClosure p) n k hn τ (p ^ (n - 1) * weightedDegree (scaledWeight n k τ) U)
        (wittFrobeniusSubstitution p _ (PrimeCoordinates.PrimeFieldClosure p)
          (map (Int.castRingHom _) (rename (Sum.inl : ι → LiftedVar ι φ s) U))) =
      wittFrobeniusSubstitution p _ (PrimeCoordinates.PrimeFieldClosure p) (map (Int.castRingHom _) (homogenizeWith (s := s) (φ := φ)
        (scaledWeight n k τ) (weightedDegree (scaledWeight n k τ) U) U)) := by
  rw [rename_inl_eq_sum, homogenizeWith, frobeniusLift_map_sum_monomial p hn, frobeniusLift_map_sum_monomial p hn, homogenizeWitt_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [homogenizeWitt_monomial, totalWeight_mapDomain_inl, map_add, PolynomialElimination.up_single,
    ← mul_tsub]
  rfl

include hn in
private theorem lift_rename_mem_weighted (U : MvPolynomial ι ℤ) :
    wittFrobeniusSubstitution p _ (PrimeCoordinates.PrimeFieldClosure p) (map (Int.castRingHom _) (rename (Sum.inl : ι →
        LiftedVar ι φ s) U)) ∈
      tupleWeightAtMost p (PrimeCoordinates.PrimeFieldClosure p) n k τ (p ^ (n - 1) * weightedDegree (scaledWeight n k τ) U) := by
  rw [rename_inl_eq_sum, frobeniusLift_map_sum_monomial p hn]
  refine Submodule.sum_mem _ fun a ha => (monomial_mem_restrictSupport _).2 (Or.inl ?_)
  change tupleWeight p n k τ _ ≤ _
  rw [totalWeight_mapDomain_inl]
  exact Nat.mul_le_mul_left _ (Finset.le_sup (f := fun a => Finsupp.weight _ a) ha)

include hn in
private theorem lift_mem_weightAtMost {d : ℕ} (V : MvPolynomial (LiftedVar ι φ s) ℤ)
    (hV : V.totalDegree ≤ d) :
    wittFrobeniusSubstitution p _ (PrimeCoordinates.PrimeFieldClosure p) (map (Int.castRingHom _) V) ∈
      weightAtMost p (fun _ : LiftedVar ι φ s => n) (PrimeCoordinates.PrimeFieldClosure p) 1 d := by
  have h := frobeniusLift_map_sum_monomial p hn (PrimeCoordinates.PrimeFieldClosure p) V.support id V.coeff
  simp only [id, ← V.as_sum] at h
  rw [h]
  refine Submodule.sum_mem _ fun a ha => (monomial_mem_restrictSupport _).2 (Or.inl ?_)
  change indexWeight p 1 _ ≤ (d : ℝ)
  rw [PolynomialElimination.indexWeight_up_base (fun _ => hn)]
  have h1 : Finsupp.weight (fun _ => (1 : ℕ)) a ≤ d := by
    rw [← DFunLike.congr_fun Finsupp.degree_eq_weight_one a]
    exact (le_totalDegree ha).trans hV
  exact_mod_cast h1

end homogenize

private theorem degree_budget_bounds {c G U : ℕ} (hk : 1 ≤ k) (hnk : n ≤ k) (hG : G ≤ k)
    (hc : c = (n + 1) * k ^ 2) (hU : U ≤ c * k) :
    G * U + c * k + n * k ≤ extendedDegreeBound n k ∧ G * k + 2 * G + n * k ≤ extendedDegreeBound n k := by
  have hE : extendedDegreeBound n k = 12 * (c * k ^ 3) := by rw [extendedDegreeBound, scaleFactor2, hc]; ring
  have hKLeSq : k ≤ k ^ 2 := Nat.le_self_pow two_ne_zero k
  have hKSqLeCube : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right hk (by norm_num)
  have hKSqLeC : k ^ 2 ≤ c := hc ▸ Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
  have e1 : G * U ≤ c * k ^ 3 :=
    calc G * U ≤ k * (c * k) := Nat.mul_le_mul hG hU
      _ = c * k ^ 2 := by ring
      _ ≤ c * k ^ 3 := Nat.mul_le_mul_left _ hKSqLeCube
  have e2 : c * k ≤ c * k ^ 3 := Nat.mul_le_mul_left _ (hKLeSq.trans hKSqLeCube)
  have hKSqLeCMulCube : k ^ 2 ≤ c * k ^ 3 := hKSqLeC.trans (Nat.le_mul_of_pos_right _ (pow_pos hk 3))
  have hNMulKLeKSq : n * k ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hnk
  have hGMulKLeKSq : G * k ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hG
  constructor <;> omega

theorem lifted_factor_criterion (hn : 0 < n) (hnk : n ≤ k) {τ : ι → ℝ} (ρ : κ → MvPolynomial ι ℤ)
    {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} (p : ℕ) [Fact p.Prime]
    (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) {j : ℕ} (hj : j < s) (f : φ)
    (hu : (u j f).totalDegree ≤ k) (hg : g j f ≤ k) {A : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι => n}
    (hA : A ∈ weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 k) :
    weightedHomogenization (s := s) (φ := φ) p (PrimeCoordinates.PrimeFieldClosure p) n k τ (liftPowers p n u g j f * A) ∈
        weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) (liftedWeight n k τ) (extendedDegreeBound n k) ∧
      homogenizeToDegree p (PrimeCoordinates.PrimeFieldClosure p) n k hn τ (extendedDegreeBound n k)
          (weightedHomogenization (s := s) p (PrimeCoordinates.PrimeFieldClosure p) n k τ (liftPowers p n u g j f * A)) ∈
        (Submodule.span _ {auxiliaryLiftPowers (s := s) p n g j f} ⊔
            ArithmeticCore.relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n (sizeBound k)
                (extendedRelationFamily (s := s) p n k τ ρ
                u)) *
          weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 (2 * (extendedDegreeBound n k : ℝ)) := by
  have hk : 1 ≤ k := hn.trans_le hnk
  obtain ⟨c, hc⟩ : ∃ c, c = (n + 1) * k ^ 2 := ⟨_, rfl⟩
  have hw : ∀ l, scaledWeight n k τ l ≤ c := fun l => by
    rw [scaledWeight, Nat.ceil_le, hc, scaleFactor2]
    push_cast
    nlinarith [(hτ l).2, (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2)]
  set w := scaledWeight n k τ
  set U := weightedDegree w (u j f)
  set G := g j f
  have hU : U ≤ c * k := Finset.sup_le fun a ha => by
    have h1 : Finsupp.weight (fun _ : ι => (1 : ℕ)) a ≤ k := by
      rw [← DFunLike.congr_fun Finsupp.degree_eq_weight_one a]
      exact (le_totalDegree ha).trans hu
    calc Finsupp.weight w a ≤ Finsupp.weight (fun _ => c * 1) a :=
          weight_mono2 (fun l => by rw [mul_one]; exact hw l) a
      _ = c * Finsupp.weight (fun _ : ι => (1 : ℕ)) a := weight_const_mul c _ a
      _ ≤ c * k := Nat.mul_le_mul_left _ h1
  obtain ⟨hGBound, hUBound⟩ := degree_budget_bounds hk hnk hg hc hU
  have hGU : G * U ≤ extendedDegreeBound n k := by omega
  have hAMem : A ∈ weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) (fun l => (w l : ℝ)) ((c : ℝ) * k) := by
    refine WeightBounds.relax_weight_bound (ω' := fun _ => (c : ℝ)) (fun l => by exact_mod_cast hw l)
      le_rfl (mem_weightAtMost_iff.2 fun a ha => ?_)
    rw [WeightBounds.constant_indexWeight]
    exact mul_le_mul_of_nonneg_left (mem_weightAtMost_iff.1 hA a ha) (Nat.cast_nonneg _)
  obtain ⟨hφA, hPhiAux⟩ := substitution_degree_bound (s := s) (φ := φ) k τ hn hA hAMem
  set Φ := weightedHomogenization (s := s) (φ := φ) p (PrimeCoordinates.PrimeFieldClosure p) n k τ A
  set B := wittFrobeniusSubstitution p _ (PrimeCoordinates.PrimeFieldClosure p)
    (map (Int.castRingHom _) (rename (Sum.inl : ι → LiftedVar ι φ s) (u j f)))
  have hφ : weightedHomogenization (s := s) (φ := φ) p (PrimeCoordinates.PrimeFieldClosure p) n k τ (liftPowers p n u g j f * A) =
      B ^ G * Φ := by
    simp only [liftPowers, map_mul, map_pow, substitution_lift_map, B, Φ, G]
  have hAtU := lift_rename_mem_weighted (s := s) (φ := φ) (k := k) p hn τ (u j f)
  have hB := (mem_weightAtMost_iff2 _ _).2 hAtU
  have hFirstBound3 : (G : ℝ) * U + c * k + n * k ≤ extendedDegreeBound n k := by exact_mod_cast hGBound
  have hKNonneg : (0 : ℝ) ≤ k := k.cast_nonneg
  refine ⟨?_, ?_⟩
  · rw [hφ]
    refine WeightBounds.relax_weight_bound (fun _ => le_rfl) ?_ (mul_mem_weightAtMost (pow_mem_weight_le hB G) hφA)
    linarith
  have hΦ : Φ ∈ weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) (liftedWeight n k τ)
      ((extendedDegreeBound n k - G * U : ℕ) : ℝ) := by
    refine WeightBounds.relax_weight_bound (fun _ => le_rfl) ?_ hφA
    rw [Nat.cast_sub hGU]
    push_cast
    linarith
  have hBPowMem : B ^ G ∈ tupleWeightAtMost p (PrimeCoordinates.PrimeFieldClosure p) n k τ (p ^ (n - 1) * (G * U)) :=
    (mem_weightAtMost_iff2 _ _).1 (by simpa only [← Nat.cast_mul] using pow_mem_weight_le hB G)
  have hsplit := homogenizeWitt_mul (hn := hn) hBPowMem ((mem_weightAtMost_iff2 _ _).1 hΦ)
  rw [← mul_add, Nat.add_sub_cancel' hGU] at hsplit
  rw [hφ, homogenizeToDegree, hsplit, homogenizeWitt_pow hn τ hB, homogenizeWitt_lift_rename p hn τ]
  have hCastMulDivCancel : ∀ m : ℕ, ((p ^ (n - 1) * m : ℕ) : ℝ) / (p : ℝ) ^ (n - 1) = m := fun m => by
    rw [Nat.cast_mul, Nat.cast_pow, mul_div_cancel_left₀ _
      (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))]
  have hH := homogenizeWitt_degree_bound (k := k) (hn := hn) (τ := τ)
    (N := p ^ (n - 1) * (extendedDegreeBound n k - G * U)) hPhiAux
  rw [hCastMulDivCancel] at hH
  have hY := homogenizeWitt_degree_bound (k := k) (hn := hn) (τ := τ) (N := p ^ (n - 1) * U)
    (lift_mem_weightAtMost p hn (rename (Sum.inl : ι → LiftedVar ι φ s) (u j f))
      ((totalDegree_rename_le _ _).trans hu))
  rw [hCastMulDivCancel, homogenizeWitt_lift_rename p hn τ] at hY
  have hX : ∀ l : LiftedVar ι φ s, wittFrobeniusSubstitution p (fun _ : LiftedVar ι φ s =>
      n) (PrimeCoordinates.PrimeFieldClosure p) (X l) ∈
      weightAtMost p (fun _ : LiftedVar ι φ s => n) (PrimeCoordinates.PrimeFieldClosure p) 1 1 := fun l => by
    simpa using lift_mem_weightAtMost p hn (X l) (totalDegree_X l).le
  have hrel := extended_relation_coeff_power_bound (s := s) (k := k) hn hk τ ρ u p
    (Sum.inr ((⟨j, hj⟩, f), 0))
  rw [extended_relation_coeff_zero_power hn τ ρ u p] at hrel
  have hRightZeroEq : loweredSystem n k τ ρ u (Sum.inr ((⟨j, hj⟩, f), (0 : Fin 2))) =
      homogenizeWith (s := s) (φ := φ) w U (u j f) -
        X (auxVar ⟨j, hj⟩ f 0) * X (auxVar ⟨j, hj⟩ f 1) := rfl
  rw [hRightZeroEq] at hrel
  simp only [map_sub, map_mul, map_X] at hrel
  have hFrobeniusPowEq : auxiliaryLiftPowers (s := s) p n g j f =
      wittFrobeniusSubstitution p _ (PrimeCoordinates.PrimeFieldClosure p) (X (auxVar (φ := φ) (ι := ι) ⟨j, hj⟩ f 0)) ^ G := by
    simp only [auxiliaryLiftPowers, factorVar, hj, ↓reduceDIte, map_X, G]
  rw [hFrobeniusPowEq]
  generalize wittFrobeniusSubstitution p _ (PrimeCoordinates.PrimeFieldClosure p) (map (Int.castRingHom _)
    (homogenizeWith (s := s) (φ := φ) w U (u j f))) = Y at hY hrel ⊢
  generalize homogenizeToWeight p (PrimeCoordinates.PrimeFieldClosure p) n k hn τ (p ^ (n - 1) * (extendedDegreeBound n k - G * U))
    Φ = H at hH ⊢
  have hXAtZero := hX (auxVar ⟨j, hj⟩ f 0)
  have he := hX (auxVar ⟨j, hj⟩ f 1)
  generalize wittFrobeniusSubstitution p _ (PrimeCoordinates.PrimeFieldClosure p) (X (auxVar (φ := φ) (ι := ι) ⟨j, hj⟩ f 0)) = v
    at hXAtZero hrel ⊢
  generalize wittFrobeniusSubstitution p _ (PrimeCoordinates.PrimeFieldClosure p) (X (auxVar (φ := φ) (ι := ι) ⟨j, hj⟩ f 1)) = e
    at he hrel ⊢
  set D : ℝ := k + U + 2
  have hYMem : Y ∈ weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 D := WeightBounds.relax_weight_bound (fun _ => le_rfl)
    (by simp only [D]; linarith) hY
  have hWeightMem3 : v * e ∈ weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 D :=
      WeightBounds.relax_weight_bound (fun _ => le_rfl)
    (by simp only [D]; linarith [(U.cast_nonneg : (0 : ℝ) ≤ U)])
    (mul_mem_weightAtMost hXAtZero he)
  have hQ : ∑ i ∈ Finset.range G, Y ^ i * (v * e) ^ (G - 1 - i) ∈
      weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 (G * D) := by
    refine Submodule.sum_mem _ fun i hi => WeightBounds.relax_weight_bound (fun _ => le_rfl) ?_
      (mul_mem_weightAtMost (pow_mem_weight_le hYMem i) (pow_mem_weight_le hWeightMem3 _))
    have hi' : i + (G - 1 - i) ≤ G := by have := Finset.mem_range.1 hi; omega
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi') (by positivity)
  have heq : Y ^ G * H = v ^ G * (e ^ G * H) +
      (Y - v * e) * ((∑ i ∈ Finset.range G, Y ^ i * (v * e) ^ (G - 1 - i)) * H) := by
    linear_combination (-H) * geom_sum₂_mul Y (v * e) G
  have hcs : ((extendedDegreeBound n k - G * U : ℕ) : ℝ) = extendedDegreeBound n k - (G : ℝ) * U := by
    rw [Nat.cast_sub hGU, Nat.cast_mul]
  have hSecondBound2 : (G : ℝ) * k + 2 * G + n * k ≤ extendedDegreeBound n k := by exact_mod_cast hUBound
  rw [hcs] at hH
  rw [heq]
  refine add_mem (Submodule.mul_mem_mul
      (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) ?_)
    (Submodule.mul_mem_mul (Submodule.mem_sup_right hrel) ?_)
  · refine WeightBounds.relax_weight_bound (fun _ => le_rfl) ?_ (mul_mem_weightAtMost (pow_mem_weight_le he _) hH)
    nlinarith [(G.cast_nonneg : (0 : ℝ) ≤ G), (U.cast_nonneg : (0 : ℝ) ≤ U)]
  · refine WeightBounds.relax_weight_bound (fun _ => le_rfl) ?_ (mul_mem_weightAtMost hQ hH)
    simp only [D]
    linarith

end ArithBounds.WeightedHomogenization
