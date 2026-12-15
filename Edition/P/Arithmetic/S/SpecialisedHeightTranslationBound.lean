/- Reading edition
Transfers height and place estimates from a generic model to its integer specialisation to
derive a translation bound, and assembles the reduction from finite generic covers.
-/

module
public import P.Arithmetic.G.GenericModelSpecialisation

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.PolyNorms
open ArithmeticCore ArithmeticCore.UniformSelection.Core ArithmeticCore.UniformSelection.Height4 MvPolynomial NumberField

namespace TranslationBound

theorem integer_log_height_le_mul_log2 {x : ℤ} {X b : ℕ} (hX : 1 ≤ X) (h : x.natAbs ≤ X ^ b) : integerLogHeight x ≤ b * Real.log X := by
  rw [← Real.log_pow]
  refine Real.log_le_log (by positivity) (max_le (one_le_pow₀ (Nat.one_le_cast.2 hX)) ?_)
  rw [← Int.cast_abs, ← Nat.cast_natAbs]
  exact_mod_cast h

theorem translation_bound_of_specialisation (hT : SpecialisationTransfer) {γ Φ B : Type} {s : ℕ} {𝓖 : ImportedModel γ s Φ B} {c : γ → ℤ}
    {𝓜 : ImportedModel Empty s Φ B} (hs : IsModelSpecialization 𝓖 c 𝓜) {X b κ m J₀ Q N : ℕ} (hc : ∀ g, (c g).natAbs ≤ X ^ b) (hX : 2 ≤ X)
    (hV : modelTranslationBoundAt 𝓖 b κ m J₀ Q) (hN : 2 * (J₀ + Q * b ^ 2) ≤ N) {J : ℝ} (hIndexJ : N * Real.log X ≤ J) {t : Fin s → ℚ}
    {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {ϑ : L} {w : Nat.Primes → pairConsistencyIndicator L} {β : Nat.Primes → B}
    {τ : L →+* ℂ} {βi : B} (hat : ModelSpecialization 𝓜 b t L ϑ) (ht : ∀ i, Height.logHeight₁ (t i) ≤ b * J)
    (hw : ∀ q : Nat.Primes, Over (w q) q ∧ (b < (q : ℕ) → ∀ i, IsFixedByInertia (w q) (𝓜.val Empty.elim t ϑ (𝓜.fr (β q) i))))
    (hsum : J / b ≤ (∑ᶠ q : Nat.Primes, (normalizedValue2 (w q) q (𝓜.val Empty.elim t ϑ (𝓜.twistedBlock (β q))) -
        𝓜.firstErrorBound Empty.elim t ϑ (w q) (β q)) * Real.log (q : ℕ)) - Real.log ‖τ (𝓜.val Empty.elim t ϑ (𝓜.twistedBlock βi))‖) :
    IsTranslationBound κ m J t := by
  obtain ⟨hH, hP, hVal2⟩ := hT 𝓖 c 𝓜 hs
  obtain ⟨-, hfr, -, -, -, -, -, hph⟩ := hs.tree
  have routing_lower_bound : 1 / 2 ≤ Real.log X :=
    le_trans (by linarith [Real.log_two_gt_d9]) (Real.log_le_log two_pos (by exact_mod_cast hX))
  have relativeMass : 0 ≤ Real.log X := by linarith
  have hN' : (2 * (J₀ + Q * b ^ 2) : ℝ) * Real.log X ≤ J :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hN) relativeMass).trans hIndexJ
  have a1 : (J₀ : ℝ) * (1 / 2) ≤ J₀ * Real.log X := mul_le_mul_of_nonneg_left routing_lower_bound (Nat.cast_nonneg _)
  have a2 : (Q * b ^ 2 : ℝ) * (1 / 2) ≤ Q * b ^ 2 * Real.log X := mul_le_mul_of_nonneg_left routing_lower_bound (by positivity)
  have a3 : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
  have hMulLeftLe : (0 : ℝ) ≤ Q * b ^ 2 := by positivity
  have hQZero2 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have scaleK : (b : ℝ) ≤ b ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero b
  have root : evalConstraintExpr c (fun i => (t i : L)) ϑ 𝓖.W = 0 := by
    have := hat.root
    rwa [evalConstraintExpr, Polynomial.eval₂_eq_eval_map, ← (hP L _).2.1, ← Polynomial.eval₂_eq_eval_map] at this
  refine hV J c t b.factorial (by linarith) (fun g => ?_) (hH hat.published_result) ht ((hP ℚ t).1 ▸ hat.ne)
    (fun f => (hP ℚ t).2.2 f ▸ hat.sep f) (Int.natCast_ne_zero.2 b.factorial_ne_zero) ?_ L ϑ w β τ βi hat.card
    ((hP L _).2.1 ▸ hat.split.1) (fun f => (hP L _).2.2 f ▸ hat.split.2 f) root (fun q => ⟨(hw q).1, fun h i => ?_⟩) ?_
  · have := mul_le_mul_of_nonneg_left ((integer_log_height_le_mul_log2 (by omega) (hc g)).trans (mul_le_mul_of_nonneg_right scaleK relativeMass)) hQZero2
    linarith
  · have h₁ : integerLogHeight (b.factorial : ℤ) ≤ b * Real.log (b + 1 : ℕ) :=
      integer_log_height_le_mul_log2 (Nat.succ_pos b) (b.factorial_le_pow.trans (Nat.pow_le_pow_left b.le_succ b))
    have h₂ : Real.log (b + 1 : ℕ) ≤ b := by
      simpa using Real.log_le_sub_one_of_pos (x := (b + 1 : ℕ)) (by positivity)
    have := mul_le_mul_of_nonneg_left (h₁.trans (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg b))) hQZero2
    linarith
  · rw [hVal2, hfr]
    exact (hw q).2 (not_le.1 fun hq => h (Int.natCast_dvd_natCast.2 (q.2.dvd_factorial.2 hq))) i
  · simpa only [ImportedModel.firstErrorBound, hVal2, hfr, hph] using hsum

theorem finite_bddAbove {I : Type} [Finite I] (f : I → ℕ) : ∃ N, ∀ i, f i ≤ N :=
  (Set.finite_range f).bddAbove.imp fun _ h i => h ⟨i, rfl⟩

end TranslationBound
open TranslationBound

theorem generic_cover_reduction_holds : GenericCoverReduction := by
  intro hT hG hV d
  choose 𝒢 fin _ cover using fun (b s : ℕ) (S : Finset (Frame d s)) => hG (FrameLabel d s S) S s b
  have : ∀ b s S, Finite (𝒢 b s S) := fun b s S => (fin b s S).to_subtype
  choose κ J₀ Q hQ using fun (b : ℕ) (i : Σ (s : Fin d) (S : Finset (Frame d (s + 1))), 𝒢 (b + 1) (s + 1) S) =>
    hV _ _ _ _ i.2.2.1 (b + 1) (Nat.succ_pos _) b.succ_pos
  choose ackermannBound2 hErrorBound4 using fun b => finite_bddAbove (κ b)
  choose dyadicThreshold hPhiAux2 using fun b m => finite_bddAbove fun i => 2 * (J₀ b i m + Q b i m * (b + 1) ^ 2)
  refine ⟨fun b => ackermannBound2 (b - 1), fun b => dyadicThreshold (b - 1), fun G hkLeG s S 𝓜 X b m J t L _ _ _ ϑ w β τ βi hs hs2 hdb hX hOff2 hIndexJ hat
    ht hw hsum => ?_⟩
  obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  obtain ⟨𝓖, hCoverFamily, c, homogeneous_eq_span_variable_pow, hc⟩ := cover _ _ S X 𝓜 hOff2
  obtain ⟨H, H0, diagonalEqualizer, hVanish13⟩ := translation_bound_of_specialisation hT homogeneous_eq_span_variable_pow hc hX (hQ b ⟨⟨s, hs2⟩, S, 𝓖, hCoverFamily⟩ m)
    (hPhiAux2 b m ⟨⟨s, hs2⟩, S, 𝓖, hCoverFamily⟩) hIndexJ hat ht hw hsum
  exact ⟨H, H0, ⟨diagonalEqualizer.1.trans ((hErrorBound4 b _).trans (hkLeG (b + 1))), diagonalEqualizer.2⟩, hVanish13⟩

end ArithmeticCore.UniformSelection.PolyNorms
