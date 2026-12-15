/- Reading edition
Shows that the product over ℓ shifted and rescaled arguments agrees coefficientwise modulo
ℓ with the polynomial obtained by conjugating expansion coefficients and raising variables
to ℓth powers.
-/

module
public import P.Consequences.T.TranslatedQSeriesCharacteristicPolynomialPart2
public import P.Consequences.C.CyclicPowerBasisCharpolyPart3
public import P.Consequences.P.PowerBasisCharpolySpecializationPart3
public import P.Consequences.P.PrimePowerSumPolynomialRemainderPart3
public import P.Consequences.Q.QExpansionFrobeniusCongruencePart2
public import P.Consequences.C.CoeffwiseIntegralExpansionAlgebraPart3

@[expose] public section
namespace ArithmeticResults

open UpperHalfPlane MvPolynomial

private theorem option_equiv_symm_C_eq_rename {ι : Type*} (a : MvPolynomial ι ℂ) :
    (MvPolynomial.optionEquivLeft ℂ ι).symm (Polynomial.C a) = MvPolynomial.rename some a := by
  induction a using MvPolynomial.induction_on with
  | C x => simp [MvPolynomial.optionEquivLeft_symm_C_C]
  | add a b ha hb => rw [Polynomial.C_add, map_add, map_add, ha, hb]
  | mul_X a i ha =>
    rw [Polynomial.C_mul, map_mul, map_mul, ha, MvPolynomial.optionEquivLeft_symm_C_X,
      MvPolynomial.rename_X]

private theorem option_equiv_symm_map_eq_sum {ι κ : Type*} (Q : Polynomial (MvPolynomial κ ℤ))
    (φ : MvPolynomial κ ℤ →+* MvPolynomial ι ℂ) :
    (MvPolynomial.optionEquivLeft ℂ ι).symm (Q.map φ) =
      ∑ n ∈ Q.support, MvPolynomial.rename some (φ (Q.coeff n)) * MvPolynomial.X none ^ n := by
  conv_lhs => rw [Q.as_sum_support_C_mul_X_pow]
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X, map_sum, map_mul, map_pow, option_equiv_symm_C_eq_rename,
    MvPolynomial.optionEquivLeft_symm_X]


theorem prod_translates_frobenius_congruence {ι : Type*} (p l : ℕ) [Fact p.Prime] (hl : l.Prime)
    {σ : ℂ ≃+* ℂ} (hσ : σ (rootOfUnity p) = rootOfUnity p ^ l) (s : Finset ι) {A : ℕ}
    {F H : ι → ℍ → ℂ} {c : ι → ℕ → ℂ} (hc : ∀ i ∈ s, ∀ n, c i n ∈ cyclotomicIntegers p)
    (hF : ∀ i ∈ s, HasShiftedQExpansion p (l * A) (F i) (c i))
    (hH : ∀ i ∈ s, HasShiftedQExpansion p (l * A) (H i) fun n => σ (c i n)) :
    HasCoeffQExpansionsIn p (multipleSubgroup (cyclotomicIntegers p) l) fun τ =>
      ∏ j : Fin l, (MvPolynomial.X none - ∑ i ∈ s, MvPolynomial.X (some i) *
          MvPolynomial.C (F i (ofComplex (((τ : ℂ) + p * (j : ℕ)) / l)))) -
        (MvPolynomial.X none ^ l -
          ∑ i ∈ s, MvPolynomial.X (some i) ^ l * MvPolynomial.C (H i τ)) := by
  classical
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hLowerBound : 0 < l := hl.pos
  have hR : ∀ x ∈ cyclotomicIntegers p, ∀ y ∈ (cyclotomicIntegers p).toAddSubgroup,
      x * y ∈ (cyclotomicIntegers p).toAddSubgroup := fun x hx y hy => (cyclotomicIntegers p).mul_mem hx hy
  have hM : ∀ x ∈ cyclotomicIntegers p, ∀ y ∈ multipleSubgroup (cyclotomicIntegers p) l,
      x * y ∈ multipleSubgroup (cyclotomicIntegers p) l := fun x hx y hy => mul_mem_scaledSubgroup hx hy
  obtain ⟨Q, hQ⟩ := charpoly_generic_powerBasisMulMatrix_mod l hl
  obtain ⟨Φ, hΦ⟩ := sum_vars_prime_pow_eq_sum_pow_add_mul l hl s
  obtain ⟨g, hg⟩ : ∃ g : ι → ℕ → ℍ → ℂ,
      ∀ i r, g i r = if i ∈ s then residueClassQSeries p A l r (c i) else 0 := ⟨_, fun _ _ => rfl⟩
  have hgs : ∀ i ∈ s, ∀ r, g i r = residueClassQSeries p A l r (c i) := fun i hi r => by simp [hg, hi]
  have hgx : ∀ i r, HasQExpansionIn p (cyclotomicIntegers p).toAddSubgroup (g i r) := by
    intro i r
    by_cases hi : i ∈ s
    · rw [hgs i hi]
      exact ⟨A, fun n => c i (l * n + r), fun n => hc i hi _,
        has_shifted_q_expansion_residue_class hp hLowerBound (hF i hi) r⟩
    · simp only [hg, hi, ↓reduceIte]
      exact HasQExpansionIn.const (zero_mem _)
  obtain ⟨G, hG⟩ : ∃ G : ℍ → Fin l → MvPolynomial ι ℂ,
      ∀ τ r, G τ r = ∑ i ∈ s, MvPolynomial.X i * MvPolynomial.C (g i r τ) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℍ → Fin l → MvPolynomial ι ℂ, ∀ τ r, Ψ τ r =
      MvPolynomial.eval₂ (Int.castRingHom _)
        (fun i => MvPolynomial.X i * MvPolynomial.C (g i r τ)) Φ :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ι → ℍ → ℂ, ∀ i τ, E i τ =
      ∑ r : Fin l, Function.Periodic.qParam p τ ^ (r : ℕ) *
        (g i r τ ^ l - residueClassQSeries p A l r (fun n => σ (c i n)) (heckeAction l none τ)) :=
    ⟨_, fun _ _ => rfl⟩
  have hGAtX : ∀ r, HasCoeffQExpansionsIn p (cyclotomicIntegers p).toAddSubgroup fun τ => G τ r := by
    intro r
    simp only [hG]
    exact HasCoeffQExpansionsIn.sum2 s fun i _ =>
      HasCoeffQExpansionsIn.mul hp hR (coeffwise_X i) (coeffwise_C (hgx i r))
  have hEvalQ2 : HasCoeffQExpansionsIn p (cyclotomicIntegers p).toAddSubgroup fun τ =>
      (MvPolynomial.C (Function.Periodic.qParam p τ) : MvPolynomial ι ℂ) :=
    coeffwise_C (qParam_integral _)
  have hAux6 : HasCoeffQExpansionsIn p (cyclotomicIntegers p).toAddSubgroup fun τ =>
      ∑ n ∈ Q.support, MvPolynomial.rename some (MvPolynomial.eval₂ (Int.castRingHom _)
        (fun k => Option.elim k (MvPolynomial.C (Function.Periodic.qParam p τ)) (G τ))
        (Q.coeff n)) *
        MvPolynomial.X none ^ n := by
    refine HasCoeffQExpansionsIn.sum2 _ fun n _ => HasCoeffQExpansionsIn.mul hp hR ?_
      (HasCoeffQExpansionsIn.pow hp (coeffwise_X none) n)
    refine HasCoeffQExpansionsIn.rename (Option.some_injective _) (HasCoeffQExpansionsIn.eval₂ hp (Q.coeff n)
      (h := fun k τ => Option.elim k (MvPolynomial.C (Function.Periodic.qParam p τ)) (G τ)) ?_)
    rintro (_ | r)
    · exact hEvalQ2
    · exact hGAtX r
  have hMulLe2 : HasCoeffQExpansionsIn p (cyclotomicIntegers p).toAddSubgroup fun τ =>
      MvPolynomial.rename some (∑ r : Fin l,
        MvPolynomial.C (Function.Periodic.qParam p τ) ^ (r : ℕ) * Ψ τ r) := by
    refine HasCoeffQExpansionsIn.rename (Option.some_injective _) (HasCoeffQExpansionsIn.sum2 _ fun r _ =>
      HasCoeffQExpansionsIn.mul hp hR (HasCoeffQExpansionsIn.pow hp hEvalQ2 r) ?_)
    simp only [hΨ]
    exact HasCoeffQExpansionsIn.eval₂ hp Φ fun i =>
      HasCoeffQExpansionsIn.mul hp hR (coeffwise_X i) (coeffwise_C (hgx i r))
  have hExistsE : ∀ i ∈ s, HasQExpansionIn p (multipleSubgroup (cyclotomicIntegers p) l) (E i) := by
    intro i hi
    have : E i = fun τ => E i τ := rfl
    rw [this]
    simp only [hE]
    refine HasQExpansionIn.sum2 _ fun r _ => HasQExpansionIn.mul hp (I := (cyclotomicIntegers p).toAddSubgroup)
      (fun x hx y hy => mul_mem_scaledSubgroup hx hy)
      (HasQExpansionIn.pow hp (qParam_integral _) r) ?_
    rw [hgs i hi]
    exact HasQExpansionIn.pow_sub_twist_of_shifted_qexp p l hl hσ (fun n => hc i hi (l * n + r))
      (has_shifted_q_expansion_residue_class hp hLowerBound (hF i hi) r) (has_shifted_q_expansion_residue_class
          hp hLowerBound (hH i hi) r)
  have hfin := (((HasCoeffQExpansionsIn.natCast_mul2 l (hAux6.sub2 hMulLe2)).sub2 (HasCoeffQExpansionsIn.sum2 s fun i hi =>
    HasCoeffQExpansionsIn.mul hp hM (HasCoeffQExpansionsIn.pow hp (coeffwise_X (some i)) l)
      (coeffwise_C (hExistsE i hi)))))
  convert hfin using 1
  funext τ
  have hProdBound := prod_translates_eq_charpoly hp hLowerBound s hF τ
  have hPolyFamily : (fun r : Fin l => ∑ i ∈ s, MvPolynomial.X i *
      MvPolynomial.C (residueClassQSeries p A l r (c i) τ)) = G τ := by
    funext r
    rw [hG]
    exact Finset.sum_congr rfl fun i hi => by rw [hgs i hi]
  rw [hPolyFamily, power_basis_charpoly_of_universal hQ] at hProdBound
  have hPowBound8 : ∀ r : Fin l, G τ r ^ l =
      ∑ i ∈ s, MvPolynomial.X i ^ l * MvPolynomial.C (g i r τ ^ l) + l * Ψ τ r := by
    intro r
    have := congrArg (MvPolynomial.eval₂Hom (Int.castRingHom (MvPolynomial ι ℂ))
      fun i => MvPolynomial.X i * MvPolynomial.C (g i r τ)) hΦ
    simpa [hG, hΨ, map_sum, mul_pow] using this
  have hk : ((heckeAction l none τ : ℍ) : ℂ) = l * τ := by
    have hMapAux4 : 0 < ((l : ℂ) * τ).im := by
      simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr hLowerBound : (0 : ℝ) < l) τ.im_pos
    simp only [heckeAction]
    rw [ofComplex_apply_of_im_pos hMapAux4]
  have hHTau : ∀ i ∈ s, H i τ = ∑ r : Fin l, Function.Periodic.qParam p τ ^ (r : ℕ) *
      residueClassQSeries p A l r (fun n => σ (c i n)) (heckeAction l none τ) := by
    intro i hi
    have h1 := (hH i hi).eval_translate_div_eq_sum_residue_classes hp hLowerBound (heckeAction l none τ) 0
    have h2 : ofComplex ((((heckeAction l none τ : ℍ) : ℂ) + p * ((0 : ℕ) : ℂ)) / l) = τ := by
      simp [hk, hLowerBound.ne', ofComplex_apply]
    have h3 : Function.Periodic.qParam ((l : ℝ) * p) (heckeAction l none τ) =
        Function.Periodic.qParam p τ := by
      simp only [Function.Periodic.qParam, hk]
      congr 1
      push_cast
      have hl' : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hLowerBound.ne'
      have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
      rw [div_eq_div_iff (mul_ne_zero hl' hp') hp']
      ring
    rw [h2] at h1
    rw [h1]
    simp [h3]
  have hEFamily : ∀ i ∈ s, E i τ = ∑ r : Fin l, Function.Periodic.qParam p τ ^ (r : ℕ) * g i r τ ^ l -
      H i τ := by
    intro i hi
    rw [hE, hHTau i hi, ← Finset.sum_sub_distrib]
    simp only [mul_sub]
  have hsum : MvPolynomial.rename some (∑ r : Fin l,
      MvPolynomial.C (Function.Periodic.qParam p τ) ^ (r : ℕ) * G τ r ^ l) =
      ∑ i ∈ s, MvPolynomial.X (some i) ^ l * MvPolynomial.C (∑ r : Fin l,
        Function.Periodic.qParam p τ ^ (r : ℕ) * g i r τ ^ l) +
      (l : MvPolynomial (Option ι) ℂ) * MvPolynomial.rename some (∑ r : Fin l,
        MvPolynomial.C (Function.Periodic.qParam p τ) ^ (r : ℕ) * Ψ τ r) := by
    simp only [hPowBound8, mul_add, Finset.sum_add_distrib, map_add, Finset.mul_sum, map_sum, map_mul,
      map_pow, map_natCast, MvPolynomial.rename_X, MvPolynomial.rename_C]
    rw [Finset.sum_comm]
    refine congrArg₂ (· + ·) ?_ ?_
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by ring
    · exact Finset.sum_congr rfl fun r _ => by ring
  rw [hProdBound, map_add, map_sub, map_mul, map_pow, map_natCast, MvPolynomial.optionEquivLeft_symm_X,
    option_equiv_symm_C_eq_rename, hsum, option_equiv_symm_map_eq_sum, MvPolynomial.coe_eval₂Hom]
  have hSumPoly : ∑ i ∈ s, MvPolynomial.X (some i) ^ l * MvPolynomial.C (E i τ) =
      ∑ i ∈ s, MvPolynomial.X (some i) ^ l * MvPolynomial.C (∑ r : Fin l,
        Function.Periodic.qParam p τ ^ (r : ℕ) * g i r τ ^ l) -
      ∑ i ∈ s, MvPolynomial.X (some i) ^ l * MvPolynomial.C (H i τ) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i hi => by rw [hEFamily i hi, map_sub, mul_sub]
  rw [hSumPoly]
  ring

end ArithmeticResults
