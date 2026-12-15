/- Reading edition
Encodes subsets of repeated variables by frequency profiles and proves that the flattened
polynomial reproduces the original evaluation and admits an explicit Taylor expansion.
-/

import P.NumberFields.P.PresentationAndTaylorLiftingImplications

noncomputable section
namespace ArithmeticCore.NumberFields.FlattenedTaylor
open NumberField Module MvPolynomial Finset

variable {r k : ℕ}

abbrev blockIndex2 (j : Fin (r * k)) : Fin r := (finProdFinEquiv.symm j).1

def blockMultiDegree (J : Finset (Fin (r * k))) : Fin r →₀ ℕ := ∑ j ∈ J, Finsupp.single (blockIndex2 j) 1

def profileSubset (μ : Fin r →₀ ℕ) : Finset (Fin (r * k)) :=
  univ.filter fun j => ((finProdFinEquiv.symm j).2 : ℕ) < μ (finProdFinEquiv.symm j).1

theorem frequency_profile_apply (J : Finset (Fin (r * k))) (i : Fin r) :
    blockMultiDegree J i = (J.filter fun j => blockIndex2 j = i).card := by
  simp [blockMultiDegree, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole]

theorem frequency_profile_degree (J : Finset (Fin (r * k))) : (blockMultiDegree J).degree = J.card := by
  simp [blockMultiDegree, map_sum]

theorem frequency_profile_prod {M : Type} [CommMonoid M] (J : Finset (Fin (r * k))) (f : Fin r → M) :
    (blockMultiDegree J).prod (fun i n => f i ^ n) = ∏ j ∈ J, f (blockIndex2 j) := by
  rw [blockMultiDegree, ← Finsupp.prod_finsetSum_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [Finsupp.prod_single_index]

theorem frequency_profile_subset {μ : Fin r →₀ ℕ} (hμ : ∀ i, μ i ≤ k) :
    blockMultiDegree (profileSubset (k := k) μ) = μ := by
  ext i
  rw [frequency_profile_apply]
  have : ((profileSubset (k := k) μ).filter fun j => blockIndex2 j = i) =
      (univ.filter fun t : Fin k => (t : ℕ) < μ i).map
        ⟨fun t => finProdFinEquiv (i, t), fun a b h => by simpa using h⟩ := by
    ext j
    simp only [profileSubset, mem_filter, mem_univ, true_and, mem_map]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(finProdFinEquiv.symm j).2, by rw [← h2]; exact h1, ?_⟩
      rw [← h2]
      exact finProdFinEquiv.apply_symm_apply j
    · rintro ⟨t, ht, rfl⟩
      change ((finProdFinEquiv.symm (finProdFinEquiv (i, t))).2 : ℕ) <
          μ (finProdFinEquiv.symm (finProdFinEquiv (i, t))).1 ∧
        (finProdFinEquiv.symm (finProdFinEquiv (i, t))).1 = i
      rw [Equiv.symm_apply_apply]
      exact ⟨ht, rfl⟩
  rw [this, card_map]
  have h := Fin.card_filter_val_lt (n := k) (m := μ i)
  have := hμ i
  rw [h]
  omega

section FieldSection3
variable {F : Type} [Field F]

def flattenedCoeff (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ) (I : Finset (Fin (r * k))) :
    𝓞 F :=
  ∑ J, (c J : 𝓞 F) * squarefreeMonomialDerivative (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) I J

def flattenedPolynomial (c : Finset (Fin (r * k)) → ℤ) : MvPolynomial (Fin r) ℤ :=
  ∑ J, monomial (blockMultiDegree J) (c J)

theorem taylor_frequency_monomial (s : Fin r → 𝓞 F) (J : Finset (Fin (r * k))) (a : ℤ) :
    taylorExpansion s (monomial (blockMultiDegree J) a) =
      ∑ I ∈ J.powerset, monomial (blockMultiDegree I) ((a : 𝓞 F) * ∏ j ∈ J \ I, s (blockIndex2 j)) := by
  rw [taylorExpansion, aeval_monomial, frequency_profile_prod]
  have hShiftEq : ∀ j : Fin (r * k),
      (C (s (blockIndex2 j)) + X (blockIndex2 j) : MvPolynomial (Fin r) (𝓞 F)) =
        X (blockIndex2 j) + C (s (blockIndex2 j)) := fun _ => add_comm _ _
  simp only [hShiftEq]
  rw [prod_add, mul_sum]
  refine sum_congr rfl fun I _ => ?_
  have hX :
      ∏ j ∈ I, (X (blockIndex2 j) : MvPolynomial (Fin r) (𝓞 F)) = monomial (blockMultiDegree I) 1 := by
    rw [blockMultiDegree, monomial_sum_one]
    rfl
  rw [hX, ← map_prod C, eq_intCast,
    ← map_intCast (C : 𝓞 F →+* MvPolynomial (Fin r) (𝓞 F)) a, mul_comm (monomial _ _),
    ← mul_assoc, ← map_mul, C_mul_monomial, mul_one]

theorem taylor_flattened_polynomial (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ) :
    taylorExpansion s (flattenedPolynomial c) = ∑ I, monomial (blockMultiDegree I) (flattenedCoeff s c I) := by
  have h1 : taylorExpansion s (flattenedPolynomial c) = ∑ J, taylorExpansion s (monomial (blockMultiDegree J) (c J)) :=
    map_sum (aeval _) _ _
  rw [h1]
  simp_rw [taylor_frequency_monomial, flattenedCoeff, map_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun J _ => ?_
  have hPowersetEq : J.powerset = univ.filter (· ⊆ J) := by
    ext
    simp
  rw [hPowersetEq, sum_filter]
  refine sum_congr rfl fun I _ => ?_
  unfold squarefreeMonomialDerivative
  split_ifs
  · rfl
  · simp

theorem flattened_eq_aeval (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ) :
    value2 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) c = aeval s (flattenedPolynomial c) := by
  rw [value2, flattenedPolynomial, map_sum]
  refine sum_congr rfl fun J _ => ?_
  rw [aeval_monomial, frequency_profile_prod, squarefreeMonomialDerivative, ite_eq_left (empty_subset J), sdiff_empty, eq_intCast]

end FieldSection3

end ArithmeticCore.NumberFields.FlattenedTaylor
