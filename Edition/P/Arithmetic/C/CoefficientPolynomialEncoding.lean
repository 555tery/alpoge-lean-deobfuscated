/- Reading edition
Shows that bounded degree multivariate polynomials are faithfully encoded by their
coefficients indexed through exponent vectors in Fin (n + 1), giving degree bounds,
coefficient membership and a surjective encoding of all data.
-/

module

public import P.Arithmetic.F.FourPointDefinabilityInterfaces

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.UniformBoundsImplyCenteredGaussian
open MvPolynomial
open Fintype (card)

namespace CoefficientEncoding

section Exponent
variable {ν : Type} [Fintype ν] {n : ℕ}

def stageExponent (m : ν → Fin (n + 1)) : ν →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ)

theorem stageExponent_apply (m : ν → Fin (n + 1)) (i : ν) : stageExponent m i = m i := rfl

theorem stage_exponent_injective : Function.Injective (stageExponent (ν := ν) (n := n)) := by
  intro m m' h
  funext i
  exact Fin.ext (by simpa [stageExponent_apply] using DFunLike.congr_fun h i)

theorem stageExponent_sum (m : ν → Fin (n + 1)) : ((stageExponent m).sum fun _ e => e) = ∑ i, (m i : ℕ) := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  rfl

theorem exists_stageExponent_of_sum_le (α : ν →₀ ℕ) (h : (α.sum fun _ e => e) ≤ n) :
    ∃ m : ν → Fin (n + 1), ∑ i, (m i : ℕ) ≤ n ∧ stageExponent m = α := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  refine ⟨fun i => ⟨α i, Nat.lt_succ_of_le
    ((Finset.single_le_sum (fun j _ => Nat.zero_le (α j)) (Finset.mem_univ i)).trans h)⟩, h, ?_⟩
  ext i
  rfl

end Exponent

section Decode
variable {γ σ S : Type} [Fintype σ] [DecidableEq σ] [CommRing S] {s r n : ℕ}
  (u : IntegralVars γ σ s r n → S) (b : Fin (card σ)) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) (k : Fin n)

theorem coeffPoly_eq_sum_monomial : coeffPolys u b I l k = ∑ m ∈ Finset.univ.filter
    (fun m : (Fin s → σ ⊕ Fin r) → Fin (n + 1) => ∑ i, (m i : ℕ) ≤ n),
    monomial (stageExponent m) (u (.inr (.inl (b, I, l, k, m)))) := rfl

theorem coeff_coeffPoly_stageExponent (m : (Fin s → σ ⊕ Fin r) → Fin (n + 1)) (hm : ∑ i, (m i : ℕ) ≤ n) :
    (coeffPolys u b I l k).coeff (stageExponent m) = u (.inr (.inl (b, I, l, k, m))) := by
  rw [coeffPoly_eq_sum_monomial, coeff_sum, Finset.sum_eq_single m]
  · rw [coeff_monomial]
    exact ite_eq_left_iff.2 fun h => (h rfl).elim
  · intro m' _ hNonzero
    rw [coeff_monomial]
    exact ite_eq_right_iff.2 fun h => (hNonzero (stage_exponent_injective h)).elim
  · intro hm'
    simp [hm] at hm'

theorem coeff_coeffPoly_eq_zero (α : (Fin s → σ ⊕ Fin r) →₀ ℕ)
    (h : ∀ m : (Fin s → σ ⊕ Fin r) → Fin (n + 1), ∑ i, (m i : ℕ) ≤ n → stageExponent m ≠ α) :
    (coeffPolys u b I l k).coeff α = 0 := by
  rw [coeffPoly_eq_sum_monomial, coeff_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [coeff_monomial]
  exact ite_eq_right_iff.2 fun h' => (h m (Finset.mem_filter.1 hm).2 h').elim

theorem totalDegree_coeffPoly_le : (coeffPolys u b I l k).totalDegree ≤ n := by
  rw [coeffPoly_eq_sum_monomial]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  exact (totalDegree_monomial_le _ _).trans ((stageExponent_sum m).le.trans (Finset.mem_filter.1 hm).2)

theorem coeff_coeffPoly_mem (α : (Fin s → σ ⊕ Fin r) →₀ ℕ) :
    (coeffPolys u b I l k).coeff α ∈ insert 0 (Set.range u) := by
  by_cases h : ∃ m : (Fin s → σ ⊕ Fin r) → Fin (n + 1), ∑ i, (m i : ℕ) ≤ n ∧ stageExponent m = α
  · obtain ⟨m, hm, rfl⟩ := h
    rw [coeff_coeffPoly_stageExponent u b I l k m hm]
    exact Set.mem_insert_of_mem _ ⟨_, rfl⟩
  · push Not at h
    rw [coeff_coeffPoly_eq_zero u b I l k α h]
    exact Set.mem_insert _ _

end Decode

section Encode
variable {γ σ S : Type} [Fintype σ] [DecidableEq σ] [CommRing S] {s r n : ℕ}

def encodeIntegralVars (z : Fin (card σ) → γ → S)
    (q : Fin (card σ) → (Fin s → σ ⊕ Fin r) → σ ⊕ Fin r → Fin n → MvPolynomial (Fin s → σ ⊕ Fin r) S)
    (t₀ : Fin s → S) (hRatePos : S) : IntegralVars γ σ s r n → S
  | .inl (b, k) => z b k
  | .inr (.inl (b, I, l, k, m)) => (q b I l k).coeff (stageExponent m)
  | .inr (.inr (.inl j)) => t₀ j
  | .inr (.inr (.inr _)) => hRatePos

theorem coeffPoly_encode (z : Fin (card σ) → γ → S)
    (q : Fin (card σ) → (Fin s → σ ⊕ Fin r) → σ ⊕ Fin r → Fin n → MvPolynomial (Fin s → σ ⊕ Fin r) S)
    (t₀ : Fin s → S) (hRatePos : S) (hq : ∀ b I l k, (q b I l k).totalDegree ≤ n) :
    coeffPolys (encodeIntegralVars (γ := γ) z q t₀ hRatePos) = q := by
  funext b I l k
  ext α
  by_cases h : ∃ m : (Fin s → σ ⊕ Fin r) → Fin (n + 1), ∑ i, (m i : ℕ) ≤ n ∧ stageExponent m = α
  · obtain ⟨m, hm, rfl⟩ := h
    rw [coeff_coeffPoly_stageExponent _ b I l k m hm]
    rfl
  · push Not at h
    rw [coeff_coeffPoly_eq_zero _ b I l k α h]
    by_contra hNonzero
    obtain ⟨m, hm, he⟩ := exists_stageExponent_of_sum_le α
      ((le_totalDegree (mem_support_iff.2 (Ne.symm hNonzero))).trans (hq b I l k))
    exact h m hm he

end Encode

end CoefficientEncoding

theorem encoding_correct : coefficientEncodingSpec := by
  intro γ σ S _ _ _ s r n
  exact ⟨fun u b I l k => ⟨CoefficientEncoding.totalDegree_coeffPoly_le u b I l k, CoefficientEncoding.coeff_coeffPoly_mem u b I l k⟩,
    fun z q t₀ hRatePos hq => ⟨CoefficientEncoding.encodeIntegralVars z q t₀ hRatePos, rfl,
        CoefficientEncoding.coeffPoly_encode z q t₀ hRatePos hq, rfl, rfl⟩⟩

end ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.UniformBoundsImplyCenteredGaussian
