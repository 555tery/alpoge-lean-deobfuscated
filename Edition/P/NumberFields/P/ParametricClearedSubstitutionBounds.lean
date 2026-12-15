/- Reading edition
Defines auxiliary polynomials with cleared denominators, proves compatibility with
specialization and ring maps, and bounds their complexity by g² + g + 4.
-/

import P.NumberFields.A.AuxiliaryRelationReductionInterfaces
import P.Vojta.C.ChartDegreeAndRadiusInequalities
import P.Vojta.H.HomogeneousBoundsFromElimination
import P.Vojta.S.SpecializationOfClearedAuxiliaryRelations
import P.NumberFields.B.BalancedAlgebraicIntegerFactorization

noncomputable section
namespace ArithmeticCore.NumberFields.Constants2.ExplicitInequalities2.ClearedSubstitutionBounds
open MvPolynomial NumberField Module ArithmeticCore.V
open ArithmeticCore.V.QuotientClosure (specialize)
open ArithmeticCore.V.Vojta (Bounded2)
open ArithmeticCore.V.Vojta.TransferCertificate.FixedDegree4 (bounded_X bounded_sub bounded_monomial_one2)
open ArithmeticCore.V.Vojta.Size2.MonicRootAddMulBound (bounded_add2 bounded_mul26 bounded_mono92)
open ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs.HomogeneousHypersurfaceHeightBound (bounded_rename22)
open ArithmeticCore.V.QuotientClosure.AuxiliaryPolynomials2 (specialize_rename specialize_rename_inr)

variable {γ α β σ μ : Type}

def clearedMonomial (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (E : ℕ)
    (mon : μ → σ →₀ ℕ) : β ⊕ Unit ⊕ μ × μ → MvPolynomial (γ ⊕ AuxiliaryRelationVar α β μ) ℤ
  | .inl l => rename (Sum.map id (Sum.inl ∘ Sum.inl)) den * X (.inr (.inl (.inr l))) -
      rename (Sum.map id (Sum.inl ∘ Sum.inl)) (num l)
  | .inr (.inl _) => X (.inr (.inr (.inl 1))) -
      (1 + X (.inr (.inr (.inl 0))) * rename (Sum.map id (Sum.inl ∘ Sum.inl)) den ^ E)
  | .inr (.inr (b, i)) => X (.inr (.inr (.inr (.inr (b, i, true))))) -
      (X (.inr (.inr (.inr (.inl b)))) * rename (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e) (monomial (mon i) 1) +
        X (.inr (.inr (.inl 2))) * X (.inr (.inr (.inr (.inr (b, i, false))))))

theorem eval_cleared_monomial {R : Type} [CommRing R] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (E : ℕ) (mon : μ → σ →₀ ℕ) (c : γ → R)
    (q : β ⊕ Unit ⊕ μ × μ) :
    specialize c (clearedMonomial den num e E mon q) =
      clearedSubstitution (specialize c den) (fun l => specialize c (num l)) e E mon q := by
  have hX : ∀ v : AuxiliaryRelationVar α β μ, specialize c (X (Sum.inr v) : MvPolynomial (γ ⊕ AuxiliaryRelationVar α β μ) ℤ) = X v :=
    fun v => by simp [specialize]
  have hsub : ∀ P Q : MvPolynomial (γ ⊕ AuxiliaryRelationVar α β μ) ℤ, specialize c (P - Q) = specialize c P - specialize c Q :=
    fun P Q => map_sub _ P Q
  have hSpecializeAdd : ∀ P Q : MvPolynomial (γ ⊕ AuxiliaryRelationVar α β μ) ℤ, specialize c (P + Q) = specialize c P + specialize c Q :=
    fun P Q => map_add _ P Q
  have hmul : ∀ P Q : MvPolynomial (γ ⊕ AuxiliaryRelationVar α β μ) ℤ, specialize c (P * Q) = specialize c P * specialize c Q :=
    fun P Q => map_mul _ P Q
  have hSpecializePow : ∀ (P : MvPolynomial (γ ⊕ AuxiliaryRelationVar α β μ) ℤ) (m : ℕ), specialize c (P ^ m) = specialize c P ^ m :=
    fun P m => map_pow _ P m
  have hSpecializeOne : specialize c (1 : MvPolynomial (γ ⊕ AuxiliaryRelationVar α β μ) ℤ) = 1 := map_one _
  rcases q with l | _ | ⟨b, i⟩
  · simp only [clearedMonomial, clearedSubstitution, hsub, hmul, hX, specialize_rename]
  · simp only [clearedMonomial, clearedSubstitution, hsub, hSpecializeAdd, hmul, hSpecializePow, hSpecializeOne, hX, specialize_rename]
  · simp only [clearedMonomial, clearedSubstitution, hsub, hSpecializeAdd, hmul, hX]
    rw [show (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e : σ → γ ⊕ AuxiliaryRelationVar α β μ) = Sum.inr ∘ (Sum.inl ∘ Sum.inl ∘ e) from rfl,
      specialize_rename_inr]
    simp

theorem bounded_one {τ : Type} : Bounded2 0 (1 : MvPolynomial τ ℤ) := by
  have h := bounded_monomial_one2 (τ := τ) 0
  simpa using h

theorem bounded_pow {τ : Type} {g : ℕ} {P : MvPolynomial τ ℤ} (hP : Bounded2 g P) (m : ℕ) :
    Bounded2 (g * m) (P ^ m) := by
  induction m with
  | zero => simpa using (bounded_one (τ := τ))
  | succ m ih =>
    rw [pow_succ, Nat.mul_succ]
    exact bounded_mul26 ih hP

theorem specialize_den_num_relation (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α)
    (E : ℕ) (mon : μ → σ →₀ ℕ) {g : ℕ} (hg : 1 ≤ g) (hden : Bounded2 g den) (hnum : ∀ l, Bounded2 g (num l))
    (hE : E ≤ g) (hMonDeg : ∀ i, (mon i).degree ≤ g) (q : β ⊕ Unit ⊕ μ × μ) :
    Bounded2 (g * g + g + 4) (clearedMonomial den num e E mon q) := by
  have hMulELeMulG : g * E ≤ g * g := Nat.mul_le_mul_left g hE
  rcases q with l | _ | ⟨b, i⟩
  · simp only [clearedMonomial]
    exact bounded_mono92 (by omega) (bounded_sub (bounded_mul26 (bounded_rename22 _ hden) (bounded_X _))
      (bounded_mono92 (by omega) (bounded_rename22 _ (hnum l))))
  · simp only [clearedMonomial]
    have h1 := bounded_mul26 (bounded_X (Sum.inr (Sum.inr (Sum.inl 0)) : γ ⊕ AuxiliaryRelationVar α β μ))
      (bounded_pow (bounded_rename22 (Sum.map id (Sum.inl ∘ Sum.inl)) hden) E)
    have h2 := bounded_add2 (bounded_mono92 (Nat.zero_le (1 + g * E)) bounded_one) h1
    exact bounded_mono92 (by omega) (bounded_sub (bounded_mono92 (by omega : 1 ≤ 1 + g * E + 1) (bounded_X _)) h2)
  · simp only [clearedMonomial]
    have h1 := bounded_mul26 (bounded_X (Sum.inr (Sum.inr (Sum.inr (Sum.inl b))) : γ ⊕ AuxiliaryRelationVar α β μ))
      (bounded_rename22 (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e) (bounded_monomial_one2 (mon i)))
    have h2 := bounded_mul26 (bounded_X (Sum.inr (Sum.inr (Sum.inl 2)) : γ ⊕ AuxiliaryRelationVar α β μ))
      (bounded_X (Sum.inr (Sum.inr (Sum.inr (Sum.inr (b, i, false)))) : γ ⊕ AuxiliaryRelationVar α β μ))
    have h3 := bounded_add2 (bounded_mono92 (by have := hMonDeg i; omega : 1 + (mon i).degree ≤ g + 1) h1)
      (bounded_mono92 (by omega : 1 + 1 ≤ g + 1) h2)
    exact bounded_mono92 (by nlinarith) (bounded_sub (bounded_mono92 (by omega : 1 ≤ g + 1 + 1) (bounded_X _)) h3)

theorem map_specialize {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (c : γ → R)
    (P : MvPolynomial (γ ⊕ α) ℤ) : map f (specialize c P) = specialize (f ∘ c) P := by
  unfold specialize
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP => cases i <;> simp [hP]

theorem logNorm_natCast {F : Type} [Field F] [NumberField F] (w : ℕ) (hw : 1 ≤ w) :
    logNorm2 (w : 𝓞 F) = Real.log w := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hnorm : Algebra.norm ℤ (w : 𝓞 F) = (w : ℤ) ^ finrank ℚ F := by
    rw [show (w : 𝓞 F) = algebraMap ℤ (𝓞 F) (w : ℤ) by simp, Algebra.norm_algebraMap, RingOfIntegers.rank]
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast hw
  unfold logNorm2 ArithmeticCore.integerLogHeight
  rw [hnorm]
  push_cast
  rw [abs_of_nonneg (by positivity), max_eq_right (one_le_pow₀ hw1), Real.log_pow]
  field_simp

theorem coeff_zero_ne_zero_of_is_unit3 {p : ℕ} [Fact p.Prime] {x : ResidueClosureWittVectors p} (hx : IsUnit x) : x.coeff 0 ≠ 0 := by
  have h := hx.map WittVector.constantCoeff
  exact h.ne_zero

end ArithmeticCore.NumberFields.Constants2.ExplicitInequalities2.ClearedSubstitutionBounds
