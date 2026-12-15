/- Reading edition
Computes Frobenius lifts of monomials and renamed polynomials under scaled weights,
records binomial alternating-sum identities and unit-shifted variable evaluations, and
combines these into the constraint reduction.
-/

import P.Arithmetic.W.WittHomogenizationConstraintReduction
import P.CoordinateModels.W.WittWeightFiltrationsAndAnnihilators
import P.CoordinateModels.W.WeightSubmoduleMonotonicity
import P.CoordinateModels.F.FrobeniusDescentForWittPolynomials

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.E.PositivelyHomogeneous
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

private theorem weight_map_domain5 {σ τ : Type} (g : σ → τ) (w : τ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight w (Finsupp.mapDomain g a) = Finsupp.weight (fun v => w (g v)) a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [Finsupp.mapDomain_add, map_add, map_add, ha, hb]
  | single u k => rw [Finsupp.mapDomain_single, Finsupp.weight_single, Finsupp.weight_single]

private theorem weight_const_mul2 {σ : Type} (c : ℕ) (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => c * w v) a = c * Finsupp.weight w a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, mul_add]
  | single u k => rw [Finsupp.weight_single, Finsupp.weight_single, smul_eq_mul, smul_eq_mul]; ring

private theorem weight_up {σ τ : Type} (f : σ → τ) (e : σ → ℕ) (w : τ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight w (PolynomialElimination.up f e a) = Finsupp.weight (fun v => e v * w (f v)) a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | single u k => rw [PolynomialElimination.up_single, Finsupp.weight_single, Finsupp.weight_single,
                    smul_eq_mul, smul_eq_mul]; ring

private theorem finsupp_weight_mono2 {σ : Type} {w w' : σ → ℕ} (h : ∀ v, w v ≤ w' v) (a : σ →₀ ℕ) :
    Finsupp.weight w a ≤ Finsupp.weight w' a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add]; exact add_le_add ha hb
  | single u k => rw [Finsupp.weight_single, Finsupp.weight_single, smul_eq_mul, smul_eq_mul]; exact
                    Nat.mul_le_mul_left _ (h u)

private theorem monomial_mem_restrictSupport2 {σ K : Type} [CommRing K] {S : Set (σ →₀ ℕ)}
    {m : σ →₀ ℕ} (hm : m ∈ S) (c : K) :
    monomial m c ∈ restrictSupport K S :=
  (mem_restrictSupport_iff _).2 fun x hx => by
    rw [Finset.mem_coe] at hx
    rwa [Finset.mem_singleton.1 (support_monomial_subset hx)]

section wittFrobeniusSubstitution
variable {ι φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n)

private abbrev frobeniusExponentMap2 : (ExtendedIndex2 ι φ s →₀ ℕ) →+ WittMultiIndex (fun _ : ExtendedIndex2 ι φ s => n) :=
  PolynomialElimination.up (PolynomialElimination.map_const_bot (dep := fun _ : ExtendedIndex2 ι φ s => n) fun _ => hn) fun _ => p ^ (n - 1)

private theorem frobenius_lift_X_const_depth (K : Type) [Field K] (l : ExtendedIndex2 ι φ s) :
    wittFrobeniusSubstitution p (fun _ : ExtendedIndex2 ι φ s => n) K (X l) =
      X (PolynomialElimination.map_const_bot (dep := fun _ : ExtendedIndex2 ι φ s => n) (fun _ => hn) l) ^ p ^ (n - 1) := by
  rw [wittFrobeniusSubstitution, aeval_X]
  simp only [wittVariables, WittVector.coeff_mk, dif_pos hn]
  rfl

private theorem frobeniusLift_monomial (K : Type) [Field K] (b : ExtendedIndex2 ι φ s →₀ ℕ) (c : K) :
    wittFrobeniusSubstitution p (fun _ : ExtendedIndex2 ι φ s => n) K (monomial b c) = monomial (frobeniusExponentMap2 p hn b) c :=
  PolynomialElimination.map_monomial_of_map_X_pow (frobenius_lift_X_const_depth p hn K) b c

private theorem frobenius_lift_map_sum_monomial (K : Type) [Field K] {α : Type} (S : Finset α) (m : α → ExtendedIndex2 ι φ s →₀ ℕ)
    (c : α → ℤ) :
    wittFrobeniusSubstitution p (fun _ : ExtendedIndex2 ι φ s => n) K (map (Int.castRingHom K) (∑ a ∈ S, monomial (m a) (c a))) =
      ∑ a ∈ S, monomial (frobeniusExponentMap2 p hn (m a)) (Int.castRingHom K (c a)) := by
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [map_monomial, frobeniusLift_monomial]

private theorem rename_inl_eq_sum_monomial (U : MvPolynomial ι ℤ) :
    rename (Sum.inl : ι → ExtendedIndex2 ι φ s) U =
      ∑ a ∈ U.support, monomial (Finsupp.mapDomain (Sum.inl : ι → ExtendedIndex2 ι φ s) a) (U.coeff a) := by
  conv_lhs => rw [U.as_sum]
  rw [map_sum]
  exact Finset.sum_congr rfl fun a _ => rename_monomial _ _ _

private theorem scaledCoordWeight_frobenius_inl (k : ℕ) (τ : ι → ℝ) (a : ι →₀ ℕ) :
    scaledCoordWeight p n k τ (frobeniusExponentMap2 (s := s) (φ := φ) p hn (Finsupp.mapDomain Sum.inl a)) =
      p ^ (n - 1) * Finsupp.weight (ackermannBound2 n k τ) a := by
  rw [scaledCoordWeight, weight_up, weight_map_domain5, ← weight_const_mul2]
  refine congrArg (fun w => Finsupp.weight w a) (funext fun v => ?_)
  simp only [PolynomialElimination.map_const_bot, pow_zero, mul_one]
  rfl

end wittFrobeniusSubstitution

section additionLawsExistIff
variable {ι φ : Type} [Fintype ι] [Fintype φ] {n s k : ℕ} (hn : 0 < n) (τ : ι → ℝ) {p : ℕ}
  [Fact p.Prime]
  {K : Type} [Field K]

private theorem HomogenizationLaws.homogenize_mul2 (hHL : HomogenizationLaws) {N N' : ℕ} {F G : CoordPolynomial K (fun _ : ExtendedIndex2 ι φ s => n)}
    (hF : F ∈ scaledWeightAtMost p K n k τ N) (hG : G ∈ scaledWeightAtMost p K n k τ N') :
    LocalModels p K n k hn τ (N + N') (F * G) = LocalModels p K n k hn τ N F * LocalModels p K n k hn τ N' G :=
  (hHL ι φ n s k hn τ p K N N' F G).1 hF hG

private theorem HomogenizationLaws.homogenize_one2 (hHL : HomogenizationLaws) (N : ℕ) :
    LocalModels (ι := ι) (φ := φ) (s := s) p K n k hn τ N 1 = X (special_sets_and_minimal_closure n hn) ^ N :=
  (hHL ι φ n s k hn τ p K 0 N 0 0).2.1

private theorem HomogenizationLaws.homogenize_add3 (hHL : HomogenizationLaws) (N : ℕ) (F G : CoordPolynomial K (fun _ : ExtendedIndex2 ι φ s => n)) :
    LocalModels p K n k hn τ N (F + G) = LocalModels p K n k hn τ N F + LocalModels p K n k hn τ N G :=
  (hHL ι φ n s k hn τ p K N N F G).2.2.1

private theorem HomogenizationLaws.homogenize_mem_weight_at_most2 (hHL : HomogenizationLaws) (N : ℕ)
    {F : CoordPolynomial K (fun _ : ExtendedIndex2 ι φ s => n)} {d : ℝ}
    (hF : F ∈ weightAtMost p _ K 1 d) : LocalModels p K n k hn τ N F ∈ weightAtMost p _ K 1 (d + N / (p : ℝ) ^ (n - 1)) :=
  (hHL ι φ n s k hn τ p K N N F F).2.2.2.2.2.1 d hF

include hn in
private theorem HomogenizationLaws.mem_weight_at_most_iff_scaled_weight (hHL : HomogenizationLaws) (E : ℕ) (F : CoordPolynomial K (fun _ : ExtendedIndex2 ι φ s => n)) :
    F ∈ weightAtMost p _ K (extendedWeight n k τ) E ↔ F ∈ scaledWeightAtMost p K n k τ (p ^ (n - 1) * E) :=
  (hHL ι φ n s k hn τ p K 0 0 F F).2.2.2.2.2.2.2.1 E

private theorem homogenize_monomial2 (N : ℕ) (m : WittMultiIndex (fun _ : ExtendedIndex2 ι φ s => n)) (c : K) :
    LocalModels p K n k hn τ N (monomial m c) = monomial
        (m + Finsupp.single (special_sets_and_minimal_closure n hn) (N - scaledCoordWeight p n k τ m)) c := by
  classical
  by_cases hc : c = 0
  · simp [LocalModels, hc]
  · rw [LocalModels, support_monomial, if_neg hc, Finset.sum_singleton, coeff_monomial, if_pos rfl]

private theorem HomogenizationLaws.homogenize_sum (hHL : HomogenizationLaws) (N : ℕ) {α : Type} (S : Finset α)
    (F : α → CoordPolynomial K (fun _ : ExtendedIndex2 ι φ s => n)) :
    LocalModels p K n k hn τ N (∑ a ∈ S, F a) = ∑ a ∈ S, LocalModels p K n k hn τ N (F a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [LocalModels]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hHL.homogenize_add3 hn τ, ih]

private theorem HomogenizationLaws.graded_pow (hHL : HomogenizationLaws) {B : CoordPolynomial K (fun _ : ExtendedIndex2 ι φ s => n)} {E : ℕ}
    (hB : B ∈ weightAtMost p _ K (extendedWeight n k τ) E) (m : ℕ) :
    LocalModels p K n k hn τ (p ^ (n - 1) * (m * E)) (B ^ m) = LocalModels p K n k hn τ (p ^ (n - 1) * E) B ^ m := by
  induction m with
  | zero => rw [zero_mul, mul_zero, pow_zero, pow_zero, hHL.homogenize_one2 hn τ, pow_zero]
  | succ m ih =>
    have hPowMem2 : B ^ m ∈ scaledWeightAtMost p K n k τ (p ^ (n - 1) * (m * E)) := by
      have h := pow_mem_weight_le hB m
      rw [← Nat.cast_mul] at h
      exact (hHL.mem_weight_at_most_iff_scaled_weight hn τ _ _).1 h
    have hMem58 : B ∈ scaledWeightAtMost p K n k τ (p ^ (n - 1) * E) := (hHL.mem_weight_at_most_iff_scaled_weight hn τ _ _).1 hB
    rw [pow_succ, pow_succ, ← ih, ← hHL.homogenize_mul2 hn τ hPowMem2 hMem58]
    congr 1
    ring

end additionLawsExistIff

section hom
variable {ι φ : Type} [Fintype ι] [Fintype φ] {n s k : ℕ} (hn : 0 < n) (τ : ι → ℝ) (p : ℕ)
  [Fact p.Prime]

private theorem HomogenizationLaws.graded_frobenius_rename_eq_hom (hHL : HomogenizationLaws) (U : MvPolynomial ι ℤ) :
    LocalModels p (PrimeCoordinates.PrimeFieldClosure p) n k hn τ (p ^ (n - 1) * weightedDegree2 (ackermannBound2 n k τ) U)
        (wittFrobeniusSubstitution p _ (PrimeCoordinates.PrimeFieldClosure p) (map (Int.castRingHom _) (rename (Sum.inl : ι → ExtendedIndex2 ι φ s) U))) =
      wittFrobeniusSubstitution p _ (PrimeCoordinates.PrimeFieldClosure p) (map (Int.castRingHom _)
              (hom (s := s) (φ := φ) (ackermannBound2 n k τ) (weightedDegree2 (ackermannBound2 n k τ) U) U)) := by
  rw [rename_inl_eq_sum_monomial, hom, frobenius_lift_map_sum_monomial p hn, frobenius_lift_map_sum_monomial p hn, hHL.homogenize_sum hn τ]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [homogenize_monomial2, scaledCoordWeight_frobenius_inl, map_add, PolynomialElimination.up_single, ← mul_tsub]
  rfl

include hn in
private theorem frobenius_rename_mem_scaledWeight (U : MvPolynomial ι ℤ) :
    wittFrobeniusSubstitution p _ (PrimeCoordinates.PrimeFieldClosure p) (map (Int.castRingHom _) (rename (Sum.inl : ι → ExtendedIndex2 ι φ s) U)) ∈
      scaledWeightAtMost p (PrimeCoordinates.PrimeFieldClosure p) n k τ (p ^ (n - 1) * weightedDegree2 (ackermannBound2 n k τ) U) := by
  rw [rename_inl_eq_sum_monomial, frobenius_lift_map_sum_monomial p hn]
  refine Submodule.sum_mem _ fun a ha => monomial_mem_restrictSupport2 ?_ _
  show scaledCoordWeight p n k τ _ ≤ _
  rw [scaledCoordWeight_frobenius_inl]
  exact Nat.mul_le_mul_left _ (Finset.le_sup (f := fun a => Finsupp.weight (ackermannBound2 n k τ) a) ha)

include hn in
private theorem frobenius_rename_mem_weightAtMost {d : ℕ} (U : MvPolynomial ι ℤ) (hU : U.totalDegree ≤ d) :
    wittFrobeniusSubstitution p _ (PrimeCoordinates.PrimeFieldClosure p) (map (Int.castRingHom _) (rename (Sum.inl : ι → ExtendedIndex2 ι φ s) U)) ∈
      weightAtMost p (fun _ : ExtendedIndex2 ι φ s => n) (PrimeCoordinates.PrimeFieldClosure p) 1 d := by
  rw [rename_inl_eq_sum_monomial, frobenius_lift_map_sum_monomial p hn]
  refine Submodule.sum_mem _ fun a ha => monomial_mem_restrictSupport2 ?_ _
  show indexWeight p 1 _ ≤ (d : ℝ)
  rw [PolynomialElimination.indexWeight_up_base (fun _ => hn), weight_map_domain5]
  have h1 : Finsupp.weight (fun _ : ι => (1 : ℕ)) a ≤ d := by
    rw [← DFunLike.congr_fun Finsupp.degree_eq_weight_one a]
    exact (le_totalDegree ha).trans hU
  exact_mod_cast h1

end hom

private theorem auxiliary_degree_bounds {n k G c0 weightedDegree2 : ℕ} (hk : 1 ≤ k) (hnk : n ≤ k) (hG : G ≤ k)
    (hc0 : c0 = (n + 1) * k ^ 2)
    (hDegLe25 : weightedDegree2 ≤ c0 * k) :
    G * weightedDegree2 + c0 * k + n * k ≤ degreeBudget2 n k ∧ G * k + 2 * G + n * k ≤ degreeBudget2 n k := by
  have hE : degreeBudget2 n k = 12 * (c0 * k ^ 3) := by rw [degreeBudget2, stageCount, hc0]; ring
  have hkLeCube : k ≤ k ^ 3 := by
    calc k = k ^ 1 := (pow_one k).symm
      _ ≤ k ^ 3 := Nat.pow_le_pow_right hk (by norm_num)
  have hkSqLeC : k ^ 2 ≤ c0 := by rw [hc0]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
  have hkLeSq : k ≤ k ^ 2 := by
    calc k = k ^ 1 := (pow_one k).symm
      _ ≤ k ^ 2 := Nat.pow_le_pow_right hk (by norm_num)
  have e1 : G * weightedDegree2 ≤ c0 * k ^ 3 :=
    calc G * weightedDegree2 ≤ k * (c0 * k) := Nat.mul_le_mul hG hDegLe25
      _ = c0 * k ^ 2 := by ring
      _ ≤ c0 * k ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk (by norm_num))
  have e2 : c0 * k ≤ c0 * k ^ 3 := Nat.mul_le_mul_left _ hkLeCube
  have hkSqLeCMulCube : k ^ 2 ≤ c0 * k ^ 3 :=
    calc k ^ 2 ≤ c0 := hkSqLeC
      _ = c0 * 1 := (mul_one c0).symm
      _ ≤ c0 * k ^ 3 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ hk)
  have hNMulKLeKSq : n * k ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hnk
  have hGMulKLeKSq : G * k ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hG
  constructor <;> omega

theorem constraint_reduction_assembly : ConstraintReductionAssembly := by
  intro hHL hPL hBC ι κ φ _ _ _ n s k hn hnk τ ρ u g p _ hτ j hj f hf hg A hA
  classical
  have hk : 1 ≤ k := hn.trans_le hnk
  obtain ⟨c0, hc0⟩ : ∃ c0, c0 = (n + 1) * k ^ 2 := ⟨_, rfl⟩
  have hAckermannLe : ∀ l, ackermannBound2 n k τ l ≤ c0 := fun l => by
    rw [ackermannBound2, Nat.ceil_le, hc0, stageCount]
    push_cast
    have h := mul_le_mul_of_nonneg_left (hτ l).2
        (by positivity : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2)
    linarith
  have hDegLe25 : weightedDegree2 (ackermannBound2 n k τ) (u j f) ≤ c0 * k := by
    unfold weightedDegree2
    refine Finset.sup_le fun a ha => ?_
    have h1 : Finsupp.weight (fun _ : ι => (1 : ℕ)) a ≤ k := by
      rw [← DFunLike.congr_fun Finsupp.degree_eq_weight_one a]
      exact (le_totalDegree ha).trans hf
    calc Finsupp.weight (ackermannBound2 n k τ) a ≤ Finsupp.weight (fun _ => c0 * 1) a :=
          finsupp_weight_mono2 (fun l => by rw [mul_one]; exact hAckermannLe l) a
      _ = c0 * Finsupp.weight (fun _ : ι => (1 : ℕ)) a := weight_const_mul2 c0 (fun _ => 1) a
      _ ≤ c0 * k := Nat.mul_le_mul_left _ h1
  obtain ⟨hFirstBound, hSecondBound⟩ := auxiliary_degree_bounds hk hnk hg hc0 hDegLe25
  have hGE : g j f * weightedDegree2 (ackermannBound2 n k τ) (u j f) ≤ degreeBudget2 n k := by omega
  have hkCastNonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  obtain ⟨-, -, hPowLe, hPowerSpec⟩ := hPL ι φ n s k hn τ p (PrimeCoordinates.PrimeFieldClosure p) A
  have hAMem : A ∈ weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) (fun l => (ackermannBound2 n k τ l : ℝ)) ((c0 : ℝ) * k) := by
    refine WeightBounds.relax_weight_bound (ω' := fun _ => (c0 : ℝ))
        (fun l => by exact_mod_cast hAckermannLe l) le_rfl ?_
    refine mem_weightAtMost_iff.2 fun a ha => ?_
    rw [WeightBounds.constant_indexWeight]
    exact mul_le_mul_of_nonneg_left (mem_weightAtMost_iff.1 hA a ha) (Nat.cast_nonneg _)
  obtain ⟨hφA, hPowMem⟩ := hPowLe k ((c0 : ℝ) * k) hA hAMem
  have hφ : scaledSubstitution (s := s) (φ := φ) p (PrimeCoordinates.PrimeFieldClosure p) n k τ (liftedConstraintPow p n u g j f * A) =
      wittFrobeniusSubstitution p _ (PrimeCoordinates.PrimeFieldClosure p) (map (Int.castRingHom _)
              (rename (Sum.inl : ι → ExtendedIndex2 ι φ s) (u j f))) ^ g j f *
        scaledSubstitution (s := s) (φ := φ) p (PrimeCoordinates.PrimeFieldClosure p) n k τ A := by
    rw [map_mul, show liftedConstraintPow p n u g j f =
        wittFrobeniusSubstitution p _ _ (map (Int.castRingHom _) (u j f)) ^ g j f from rfl, map_pow, hPowerSpec]
  have hMem58 := frobenius_rename_mem_scaledWeight (φ := φ) (s := s) (k := k) hn τ p (u j f)
  have hLiftBackward := (hHL.mem_weight_at_most_iff_scaled_weight hn τ _ _).2 hMem58
  refine ⟨?_, ?_⟩
  · rw [hφ]
    refine WeightBounds.relax_weight_bound (fun _ => le_rfl) ?_ (mul_mem_weightAtMost (pow_mem_weight_le hLiftBackward (g j f)) hφA)
    have h := (Nat.cast_le (α := ℝ)).2 hFirstBound
    push_cast at h
    linarith
  have hA2 : scaledSubstitution (s := s) (φ := φ) p (PrimeCoordinates.PrimeFieldClosure p) n k τ A ∈
      weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) (extendedWeight n k τ)
              ((degreeBudget2 n k - g j f * weightedDegree2 (ackermannBound2 n k τ) (u j f) : ℕ) : ℝ) := by
    refine WeightBounds.relax_weight_bound (fun _ => le_rfl) ?_ hφA
    have h := (Nat.cast_le (α := ℝ)).2 hFirstBound
    rw [Nat.cast_sub hGE]
    push_cast at h ⊢
    linarith
  have hUpper4 := (hHL.mem_weight_at_most_iff_scaled_weight hn τ _ _).1 hA2
  have hFrobeniusPowMem : wittFrobeniusSubstitution p _ (PrimeCoordinates.PrimeFieldClosure p) (map (Int.castRingHom _)
      (rename (Sum.inl : ι → ExtendedIndex2 ι φ s) (u j f))) ^ g j f ∈
      scaledWeightAtMost p (PrimeCoordinates.PrimeFieldClosure p) n k τ (p ^ (n - 1) * (g j f * weightedDegree2 (ackermannBound2 n k τ) (u j f))) := by
    have h := pow_mem_weight_le hLiftBackward (g j f)
    rw [← Nat.cast_mul] at h
    exact (hHL.mem_weight_at_most_iff_scaled_weight hn τ _ _).1 h
  have hsplit := hHL.homogenize_mul2 hn τ hFrobeniusPowMem hUpper4
  rw [← mul_add, Nat.add_sub_cancel' hGE] at hsplit
  rw [hφ, show HeightNormalization p (PrimeCoordinates.PrimeFieldClosure p) n k hn τ (degreeBudget2 n k) =
      LocalModels p (PrimeCoordinates.PrimeFieldClosure p) n k hn τ (p ^ (n - 1) * degreeBudget2 n k) from rfl,
    hsplit, hHL.graded_pow hn τ hLiftBackward, hHL.graded_frobenius_rename_eq_hom hn τ p]
  have hp0 : ((p : ℝ) ^ (n - 1)) ≠ 0 := pow_ne_zero _
      (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have hCastMulDivCancel : ∀ m : ℕ, ((p ^ (n - 1) * m : ℕ) : ℝ) / (p : ℝ) ^ (n - 1) = m := fun m => by
    rw [Nat.cast_mul, Nat.cast_pow, mul_div_cancel_left₀ _ hp0]
  have hH := hHL.homogenize_mem_weight_at_most2 (k := k) hn τ
      (p ^ (n - 1) * (degreeBudget2 n k - g j f * weightedDegree2 (ackermannBound2 n k τ) (u j f))) hPowMem
  rw [hCastMulDivCancel] at hH
  have hWeightedDegreeLift := hHL.homogenize_mem_weight_at_most2 (k := k) hn τ (p ^ (n - 1) * weightedDegree2 (ackermannBound2 n k τ) (u j f))
    (frobenius_rename_mem_weightAtMost (φ := φ) (s := s) hn p (u j f) hf)
  rw [hCastMulDivCancel, hHL.graded_frobenius_rename_eq_hom hn τ p] at hWeightedDegreeLift
  have hX1 : ∀ l : ExtendedIndex2 ι φ s, wittFrobeniusSubstitution p (fun _ : ExtendedIndex2 ι φ s => n) (PrimeCoordinates.PrimeFieldClosure p) (X l) ∈
      weightAtMost p (fun _ : ExtendedIndex2 ι φ s => n) (PrimeCoordinates.PrimeFieldClosure p) 1 1 := fun l => by
    have h := homogeneous_lift_exactWeight (p := p) (dep := fun _ : ExtendedIndex2 ι φ s => n) (fun _ => hn)
        (isHomogeneous_X (PrimeCoordinates.PrimeFieldClosure p) l)
    rw [Nat.cast_one] at h
    exact WeightBounds.exactWeight_implies_upper_bound h
  obtain ⟨hCoordinateBound, hCoordinateSpec⟩ := hBC ι κ φ n s k hn hk τ ρ u p (Sum.inr ((⟨j, hj⟩, f), 0))
  have hRightCoordEq : relationPolys n k τ ρ u (Sum.inr ((⟨j, hj⟩, f), (0 : Fin 2))) =
      hom (s := s) (φ := φ) (ackermannBound2 n k τ) (weightedDegree2 (ackermannBound2 n k τ) (u j f)) (u j f) - X (hQBound8 ⟨j, hj⟩ f 0) * X
          (hQBound8 ⟨j, hj⟩ f 1) := rfl
  rw [hCoordinateBound, hRightCoordEq] at hCoordinateSpec
  simp only [map_sub, map_mul, map_X] at hCoordinateSpec
  have hFrobeniusPowEq : slotFrobeniusPow (s := s) p n g j f =
      wittFrobeniusSubstitution p _ (PrimeCoordinates.PrimeFieldClosure p) (X (hQBound8 (φ := φ) (ι := ι) ⟨j, hj⟩ f 0)) ^ g j f := by
    simp only [slotFrobeniusPow, stageChoice2, dif_pos hj, map_X]
  rw [hFrobeniusPowEq]
  generalize wittFrobeniusSubstitution p _ (PrimeCoordinates.PrimeFieldClosure p) (map (Int.castRingHom _)
    (hom (s := s) (φ := φ) (ackermannBound2 n k τ) (weightedDegree2 (ackermannBound2 n k τ) (u j f)) (u j f))) = Y at hWeightedDegreeLift hCoordinateSpec ⊢
  generalize LocalModels p (PrimeCoordinates.PrimeFieldClosure p) n k hn τ
      (p ^ (n - 1) * (degreeBudget2 n k - g j f * weightedDegree2 (ackermannBound2 n k τ) (u j f)))
    (scaledSubstitution (s := s) (φ := φ) p (PrimeCoordinates.PrimeFieldClosure p) n k τ A) = H at hH ⊢
  have hv1 := hX1 (hQBound8 ⟨j, hj⟩ f 0)
  have he1 := hX1 (hQBound8 ⟨j, hj⟩ f 1)
  generalize wittFrobeniusSubstitution p _ (PrimeCoordinates.PrimeFieldClosure p) (X (hQBound8 (φ := φ) (ι := ι) ⟨j, hj⟩ f 0)) = bv at hv1 hCoordinateSpec ⊢
  generalize wittFrobeniusSubstitution p _ (PrimeCoordinates.PrimeFieldClosure p) (X (hQBound8 (φ := φ) (ι := ι) ⟨j, hj⟩ f 1)) = boxFinset at he1 hCoordinateSpec ⊢
  have hD0 : (0 : ℝ) ≤ k + weightedDegree2 (ackermannBound2 n k τ) (u j f) + 2 := by positivity
  have hDegreeAux2 := WeightBounds.relax_weight_bound (fun _ => le_rfl) (by linarith) hWeightedDegreeLift
      (γ' := k + weightedDegree2 (ackermannBound2 n k τ) (u j f) + 2)
  have hxD := WeightBounds.relax_weight_bound (fun _ => le_rfl)
    (by linarith [Nat.cast_nonneg (α := ℝ) (weightedDegree2 (ackermannBound2 n k τ) (u j f))]) (mul_mem_weightAtMost hv1 he1)
    (γ' := k + weightedDegree2 (ackermannBound2 n k τ) (u j f) + 2)
  have hQ : (∑ i ∈ Finset.range (g j f), Y ^ i * (bv * boxFinset) ^ (g j f - 1 - i)) ∈
      weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 (g j f * (k + weightedDegree2 (ackermannBound2 n k τ) (u j f) + 2)) := by
    refine Submodule.sum_mem _ fun i hi => ?_
    have hi' : i + (g j f - 1 - i) ≤ g j f := by have := Finset.mem_range.1 hi; omega
    refine WeightBounds.relax_weight_bound (fun _ => le_rfl) ?_ (mul_mem_weightAtMost (pow_mem_weight_le hDegreeAux2 i) (pow_mem_weight_le hxD _))
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi') hD0
  have hGeomSumMul := geom_sum₂_mul Y (bv * boxFinset) (g j f)
  have heq : Y ^ g j f * H = bv ^ g j f * (boxFinset ^ g j f * H) +
      (Y - bv * boxFinset) * ((∑ i ∈ Finset.range (g j f), Y ^ i * (bv * boxFinset) ^ (g j f - 1 - i)) * H) := by
    linear_combination (-H) * hGeomSumMul
  have hcs : ((degreeBudget2 n k - g j f * weightedDegree2 (ackermannBound2 n k τ) (u j f) : ℕ) : ℝ) =
      degreeBudget2 n k - (g j f : ℝ) * weightedDegree2 (ackermannBound2 n k τ) (u j f) := by rw [Nat.cast_sub hGE, Nat.cast_mul]
  have h2 := (Nat.cast_le (α := ℝ)).2 hSecondBound
  push_cast at h2
  have hgk : (0 : ℝ) ≤ (g j f : ℝ) * k := by positivity
  have hMulDegreeNonneg : (0 : ℝ) ≤ (g j f : ℝ) * weightedDegree2 (ackermannBound2 n k τ) (u j f) := by positivity
  rw [heq]
  refine add_mem (Submodule.mul_mem_mul (Submodule.mem_sup_left
      (Submodule.mem_span_singleton_self _)) ?_)
    (Submodule.mul_mem_mul (Submodule.mem_sup_right hCoordinateSpec) ?_)
  · refine WeightBounds.relax_weight_bound (fun _ => le_rfl) ?_ (mul_mem_weightAtMost (pow_mem_weight_le he1 _) hH)
    rw [hcs]
    linarith [Nat.cast_nonneg (α := ℝ) (g j f)]
  · refine WeightBounds.relax_weight_bound (fun _ => le_rfl) ?_ (mul_mem_weightAtMost hQ hH)
    rw [hcs]
    linarith

end ArithmeticCore.E.PositivelyHomogeneous

end

end

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.E.PositivelyHomogeneous
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

theorem signed_choose_succ_identity (k i : ℕ) :
    (-1 : ℤ) ^ (i + 1) * ((k + 1 + (i + 1) - 1).choose (i + 1) : ℤ) + (-1) ^ i *
        ((k + 1 + i - 1).choose i : ℤ) =
      (-1) ^ (i + 1) * ((k + (i + 1) - 1).choose (i + 1) : ℤ) := by
  have h1 : k + 1 + (i + 1) - 1 = (k + i) + 1 := by omega
  have h2 : k + 1 + i - 1 = k + i := by omega
  have h3 : k + (i + 1) - 1 = k + i := by omega
  rw [h1, h2, h3, Nat.choose_succ_succ, pow_succ]
  push_cast
  ring

theorem sum_mul_one_add_of_pow_eq_zero {R : Type*} [CommRing R] (x : R) (m : ℕ) (hx : x ^ (m + 1) = 0)
    (a b : ℕ → ℤ) (h0 : a 0 = b 0) (h : ∀ i, a (i + 1) + a i = b (i + 1)) :
    (∑ i ∈ Finset.range (m + 1), (a i : R) * x ^ i) * (1 + x) =
      ∑ i ∈ Finset.range (m + 1), (b i : R) * x ^ i := by
  have e1 : (∑ i ∈ Finset.range (m + 1), (a i : R) * x ^ i) * x =
      ∑ i ∈ Finset.range m, (a i : R) * x ^ (i + 1) := by
    rw [Finset.sum_mul, Finset.sum_range_succ, mul_assoc, ← pow_succ, hx, mul_zero, add_zero]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc, ← pow_succ]
  rw [mul_add, mul_one, e1, Finset.sum_range_succ' (fun i => (a i : R) * x ^ i),
    Finset.sum_range_succ' (fun i => (b i : R) * x ^ i), ← h0]
  simp only [← h, Int.cast_add, add_mul, Finset.sum_add_distrib]
  ring

theorem coeff_pow_eq_zero_of_coeff_zero_eq_zero {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p]
    (x : WittVector p S)
    (hx : x.coeff 0 = 0) (m : ℕ) : ∀ j < m, (x ^ m).coeff j = 0 := by
  induction m with
  | zero => intro j hj; omega
  | succ m ih =>
    intro j hj
    set y := x ^ m with hy
    have e1 := WittVector.eq_iterate_verschiebung ih
    have e2 : x = (⇑(WittVector.verschiebung (p := p) (R := S)))^[1] (x.shift 1) :=
      WittVector.eq_iterate_verschiebung fun i hi => by
        obtain rfl : i = 0 := by omega
        exact hx
    rw [pow_succ, ← hy, e1, e2, WittVector.iterate_verschiebung_mul]
    exact WittVector.iterate_verschiebung_coeff_eq_zero _ hj

section
variable {ι φ : Type} {s : ℕ}

theorem unitShiftedVariables_inl (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) (l : ι) :
    unitShiftedVariables (ι := ι) (φ := φ) (s := s) p K n (Sum.inl l) =
        wittVariables p (fun _ : ExtendedIndex2 ι φ s => n) K (Sum.inl l) := rfl

theorem unitShiftedVariables_pivot (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) :
    unitShiftedVariables (ι := ι) (φ := φ) (s := s) p K n pairGradingTwist = 1 + pivotTailWitt p K n := rfl

theorem unitShiftedVariables_slot (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) (q : (Fin s × φ) × Fin 4) :
    unitShiftedVariables (ι := ι) (φ := φ) (s := s) p K n (Sum.inr (Sum.inr q)) =
      wittVariables p (fun _ : ExtendedIndex2 ι φ s => n) K (Sum.inr (Sum.inr q)) := rfl

theorem dehomogenize_X_pivot (K : Type) [Field K] (n : ℕ) (hn : 0 < n) :
    dehomogenize6 (ι := ι) (φ := φ) (s := s) K n hn (X (special_sets_and_minimal_closure n hn)) = 1 := by
  rw [dehomogenize6]
  refine (aeval_X _ _).trans ?_
  exact if_pos rfl

theorem dehomogenize_X_of_ne2 (K : Type) [Field K] (n : ℕ) (hn : 0 < n) (v : CoordIndex (fun _ : ExtendedIndex2 ι φ s => n))
    (hWitness : v ≠ special_sets_and_minimal_closure n hn) : dehomogenize6 K n hn (X v) = X v := by
  rw [dehomogenize6]
  refine (aeval_X _ _).trans ?_
  exact if_neg hWitness

theorem pivotTail_coeff_zero (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (n : ℕ) :
    (pivotTailWitt (ι := ι) (φ := φ) (s := s) p K n).coeff 0 = 0 := by
  simp [pivotTailWitt]

theorem truncate_truncatedInversePow (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 0 < n) (levelStepCount : ℕ) :
    WittVector.truncate n (truncatedInversePow (ι := ι) (φ := φ) (s := s) p (PrimeCoordinates.PrimeFieldClosure p) n levelStepCount) *
      WittVector.truncate n (1 + pivotTailWitt (ι := ι) (φ := φ) (s := s) p (PrimeCoordinates.PrimeFieldClosure p) n) ^ levelStepCount = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set N := WittVector.truncate (m + 1) (pivotTailWitt (ι := ι) (φ := φ) (s := s) p (PrimeCoordinates.PrimeFieldClosure p)
      (m + 1)) with hNSpec
  have hN : N ^ (m + 1) = 0 := by
    rw [hNSpec, ← map_pow]
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, coeff_pow_eq_zero_of_coeff_zero_eq_zero _ (pivotTail_coeff_zero p _ _) (m + 1) i i.isLt]
    simp
  have hB : ∀ levelStepCount, WittVector.truncate (m + 1)
      (truncatedInversePow (ι := ι) (φ := φ) (s := s) p (PrimeCoordinates.PrimeFieldClosure p) (m + 1) levelStepCount) =
      ∑ i ∈ Finset.range (m + 1), ((((-1 : ℤ) ^ i * ((levelStepCount + i - 1).choose i : ℤ) : ℤ)) :
        TruncatedWittVector p (m + 1) _) * N ^ i := by
    intro levelStepCount
    simp only [truncatedInversePow, map_sum, map_mul, map_intCast, map_pow, hNSpec]
  rw [map_add, map_one, ← hNSpec]
  induction levelStepCount with
  | zero =>
    rw [hB, pow_zero, mul_one, Finset.sum_range_succ']
    simp
  | succ levelStepCount ih =>
    rw [hB] at ih ⊢
    have step := sum_mul_one_add_of_pow_eq_zero N m hN
        (fun i => (-1 : ℤ) ^ i * ((levelStepCount + 1 + i - 1).choose i : ℤ))
      (fun i => (-1 : ℤ) ^ i * ((levelStepCount + i - 1).choose i : ℤ)) (by simp) (fun i => signed_choose_succ_identity levelStepCount i)
    beta_reduce at step
    rw [pow_succ, mul_comm ((1 + N) ^ levelStepCount), ← mul_assoc, step, ih]

end

end ArithmeticCore.E.PositivelyHomogeneous

end

end
