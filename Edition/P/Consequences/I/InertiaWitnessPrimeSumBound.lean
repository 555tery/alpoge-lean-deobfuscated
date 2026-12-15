/- Reading edition
Combines inertia movement and finite trace witnesses with a weighted prime estimate to
bound a sum of logarithms of primes where j is integral.
-/

module
public import P.Consequences.S.SerreUniformityReductionStatements
import P.Consequences.T.TraceZeroPrimeSumBound
import P.Consequences.P.PrimeVanishingOrdersOverNumberFields
import P.Consequences.R.RadicalAndDenominatorLogBounds

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

theorem order_six_mul_prime_mul_eq_zero {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)}
    {l p m : ℕ} (hl : l.Prime) (hw : w.valuation L (l : L) < 1) (h6 : ¬ l ∣ 6 * p) (hm : ¬ l ∣ m) :
    projectiveVanishingOrder w (6 * p * m : L) = 0 := by
  have h : ¬ l ∣ 6 * p * m := fun h => (hl.dvd_mul.mp h).elim h6 hm
  have := order_natCast_eq_zero_of_not_dvd hl hw h
  push_cast at this
  exact this

theorem order_six_mul_prime_eq_zero {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)}
    {l p : ℕ} (hl : l.Prime) (hw : w.valuation L (l : L) < 1) (h6 : ¬ l ∣ 6 * p) :
    projectiveVanishingOrder w (6 * p : L) = 0 := by
  have := order_natCast_eq_zero_of_not_dvd hl hw h6
  push_cast at this
  exact this

theorem log_prime_sum_le_of_inertia_witnesses (hIM : ramifiedInertiaWitness) (hGEq3 : localOrderHeightBound) {F : Type}
    [Field F] [NumberField F] {W : WeierstrassCurve F} {p d : ℕ} [Fact p.Prime] {L : Type} [Field L]
    [NumberField L] (f : Frame W p L) (hW : IsNormalizerCartanSetup W p) (hd : finrank ℚ F ≤ d)
    (hp : 10 ^ 40 ≤ p) (Ψ : (F →+* L) → (F →+* L) → Finset (Matrix (Fin 2) (Fin 2) (ZMod p)))
    (M : (F →+* L) → (F →+* L) → ℕ)
    (hΨ : ∀ a b, a ≠ b → (Ψ a b).card ≤ 6 * d ^ 2 + 2 ∧
      (∀ ψ ∈ Ψ a b, ψ.det ≠ 0 ∧ IsIsogenyAvoiding ψ (f.τ a) (f.τ b)) ∧
      ∀ (w : HeightOneSpectrum (𝓞 L)) (s : L ≃ₐ[ℚ] L), projectiveVanishingOrder w (6 * p * M a b : L) = 0 →
        0 ≤ projectiveVanishingOrder w (a (jInv2 W)) → (∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) →
        (s : L →+* L).comp a = b → ∃ ψ ∈ Ψ a b, ((f.S s a).adjugate * ψ).trace = 0)
    (P : Finset ℕ) (hP : ∀ l ∈ P, l.Prime ∧ (l : ℤ) ∣ discr F ∧ ¬ l ∣ 6 * p ∧
      (∀ a b, a ≠ b → ¬ l ∣ M a b) ∧
      ∀ v : HeightOneSpectrum (𝓞 F), (l : 𝓞 F) ∈ v.asIdeal → v.valuation F (jInv2 W) ≤ 1) :
    ∑ l ∈ P, log l ≤ (finrank ℚ F : ℝ) ^ 2 * (6 * d ^ 2 + 2) *
      (16 * 10 ^ 30 * d ^ 2 * (2 * ht (jInv2 W) + log p ^ 3) / (p : ℝ) ^ (1 / 4 : ℝ)) := by
  classical
  have : IsGalois ℚ L := f.twoVarietyResultProof
  have hNonzero : Nonempty (F →+* L) := f.embeds
  have : Finite (F →+* L) := finite_ringHom (L := L) F
  let : Fintype (F →+* L) := Fintype.ofFinite _
  obtain ⟨T, r, hT, hsum⟩ := exists_places_sum_log_primes (L := L) P (fun l hl => (hP l hl).1)
  set C : ℝ := 16 * 10 ^ 30 * d ^ 2 * (2 * ht (jInv2 W) + log p ^ 3) / (p : ℝ) ^ (1 / 4 : ℝ)
  have hHeight : 0 ≤ ht (jInv2 W) := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hLogP3 : 0 ≤ log (p : ℝ) :=
    log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have hCNonneg : 0 ≤ C := by positivity
  have hDegPos : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hAux : ∀ w, ∃ k : (F →+* L) × (F →+* L) × Matrix (Fin 2) (Fin 2) (ZMod p), w ∈ T →
      k.1 ≠ k.2.1 ∧ k.2.2 ∈ Ψ k.1 k.2.1 ∧ ∃ s : L ≃ₐ[ℚ] L,
        (∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) ∧ (s : L →+* L).comp k.1 = k.2.1 ∧
          ((f.S s k.1).adjugate * k.2.2).trace = 0 := by
    intro w
    by_cases hw : w ∈ T
    · obtain ⟨hrAux2, hrw⟩ := hT w hw
      obtain ⟨hl, hdisc, hlSpec2, hLogMax, hUpperEstimate⟩ := hP _ hrAux2
      obtain ⟨s, a, hs, hDist8⟩ := hIM F L (r w) w hNonzero hl hdisc hrw
      have hab : a ≠ (s : L →+* L).comp a := fun h => hDist8 h.symm
      obtain ⟨ψ, hψ, hStepError⟩ := (hΨ a _ hab).2.2 w s
        (order_six_mul_prime_mul_eq_zero hl hrw hlSpec2 (hLogMax _ _ hab)) (order_nonneg_of_integral_at_prime a hrw hUpperEstimate) hs rfl
      exact ⟨(a, (s : L →+* L).comp a, ψ), fun _ => ⟨hab, hψ, s, hs, rfl, hStepError⟩⟩
    · obtain ⟨a⟩ := hNonzero
      exact ⟨(a, a, 0), fun h => absurd h hw⟩
  choose κ hκ using hAux
  have hFiberSum : ∀ k ∈ T.image κ, (∑ w ∈ T with κ w = k,
      (projectiveVanishingOrder w (r w : L) : ℝ) * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L ≤ C := by
    intro k hk
    obtain ⟨w₀, hw₀, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hab, hψ, -⟩ := hκ w₀ hw₀
    obtain ⟨hDetAux4, hInf⟩ := (hΨ _ _ hab).2.1 _ hψ
    refine trace_zero_prime_sum_le hGEq3 f hW hd hp hab hDetAux4 hInf _ r ?_
    intro w hw
    obtain ⟨hTEstimate, hWeightAux2⟩ := Finset.mem_filter.mp hw
    obtain ⟨hrAux2, hrw⟩ := hT w hTEstimate
    obtain ⟨hl, -, hlSpec2, -, hUpperEstimate⟩ := hP _ hrAux2
    have hw' := hκ w hTEstimate
    rw [hWeightAux2] at hw'
    obtain ⟨-, -, s, hs, hsab, hStepError⟩ := hw'
    exact ⟨hl, hrw, order_six_mul_prime_eq_zero hl hrw hlSpec2, order_nonneg_of_integral_at_prime _ hrw hUpperEstimate, s, hs, hsab, hStepError⟩
  have hCardIcc : ((T.image κ).card : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 * (6 * d ^ 2 + 2) := by
    set U := (Finset.univ : Finset ((F →+* L) × (F →+* L))).filter (fun exists_fourth_roots => exists_fourth_roots.1 ≠ exists_fourth_roots.2)
    have hsub : T.image κ ⊆ U.biUnion (fun exists_fourth_roots => (Ψ exists_fourth_roots.1 exists_fourth_roots.2).image (fun ψ => (exists_fourth_roots.1, exists_fourth_roots.2, ψ))) := by
      intro k hk
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨hab, hψ, -⟩ := hκ w hw
      rw [Finset.mem_biUnion]
      exact ⟨((κ w).1, (κ w).2.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩,
        Finset.mem_image.mpr ⟨_, hψ, rfl⟩⟩
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_biUnion_le_card_mul U _ (6 * d ^ 2 + 2)
      (fun exists_fourth_roots hab => Finset.card_image_le.trans (hΨ _ _ (Finset.mem_filter.mp hab).2).1))
    have hhom : Fintype.card (F →+* L) ≤ finrank ℚ F := by
      rw [← Nat.card_eq_fintype_card]
      exact card_ringHom_le_finrank (L := L) F
    have hU : U.card ≤ finrank ℚ F ^ 2 := by
      refine (Finset.card_filter_le _ _).trans ?_
      rw [Finset.card_univ, Fintype.card_prod, sq]
      exact Nat.mul_le_mul hhom hhom
    have h2 : (T.image κ).card ≤ finrank ℚ F ^ 2 * (6 * d ^ 2 + 2) :=
      h1.trans (Nat.mul_le_mul_right _ hU)
    exact_mod_cast h2
  have hMainBound : ∑ l ∈ P, log (l : ℝ) =
      (∑ w ∈ T, (projectiveVanishingOrder w (r w : L) : ℝ) * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L := by
    rw [hsum, mul_div_cancel_left₀ _ hDegPos.ne']
  rw [hMainBound, ← Finset.sum_fiberwise_of_maps_to (g := κ) (t := T.image κ)
    (fun w hw => Finset.mem_image_of_mem κ hw), Finset.sum_div]
  calc _ ≤ ∑ k ∈ T.image κ, C := Finset.sum_le_sum hFiberSum
    _ = (T.image κ).card * C := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hCardIcc hCNonneg

end ArithmeticResults.DegreeTheory
