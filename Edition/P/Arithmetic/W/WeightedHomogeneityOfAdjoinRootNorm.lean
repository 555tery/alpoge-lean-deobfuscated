/- Reading edition
Establishes weighted homogeneity under monic division and proves that the norm of a
polynomial of weight w modulo a suitable degree N polynomial is homogeneous of degree Nw.
-/

import Mathlib
import P.Arithmetic.N.NumberFieldCurveHeightStatements
import P.Arithmetic.A.AdjoinRootNormBaseChange

noncomputable section
namespace ArithmeticCore.D
open Polynomial

section Weight
variable {K : Type} [Field K]

theorem unit_weight_homogeneous_iff {σ : Type} (p : MvPolynomial σ K) (n : ℕ) :
    p.IsWeightedHomogeneous (fun _ => (1 : ℤ)) (n : ℤ) ↔ p.IsHomogeneous n := by
  have hw : ∀ d : σ →₀ ℕ, Finsupp.weight (fun _ => (1 : ℤ)) d = (Finsupp.weight (1 : σ → ℕ) d : ℤ) := by
    intro d
    simp [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]
  constructor
  · intro h d hd
    exact_mod_cast (hw d).symm.trans (h hd)
  · intro h d hd
    rw [hw, h hd]

def WeightedHomogeneousPoly (a : ℕ) (n : ℤ) (u : (BinaryPolynomial K)[X]) : Prop :=
  ∀ i : ℕ, (u.coeff i).IsWeightedHomogeneous (fun _ => (1 : ℤ)) (n - a * i)

namespace WeightedHomogeneousPoly
variable {a : ℕ}

private theorem mem_weighted_homogeneous_submodule_iff (m : ℤ) (p : BinaryPolynomial K) :
    p ∈ MvPolynomial.weightedHomogeneousSubmodule K (fun _ => (1 : ℤ)) m ↔
      p.IsWeightedHomogeneous (fun _ => (1 : ℤ)) m :=
  MvPolynomial.mem_weightedHomogeneousSubmodule K _ m p

theorem topPath (n : ℤ) : WeightedHomogeneousPoly a n (0 : (BinaryPolynomial K)[X]) := by
  intro i d hd
  simp at hd

theorem mul {n m : ℤ} {u v : (BinaryPolynomial K)[X]} (hu : WeightedHomogeneousPoly a n u) (hWitness : WeightedHomogeneousPoly a m v) :
    WeightedHomogeneousPoly a (n + m) (u * v) := by
  intro k
  rw [coeff_mul, ← mem_weighted_homogeneous_submodule_iff]
  refine Submodule.sum_mem _ fun x hx => ?_
  have hxk : x.1 + x.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have he : n + m - a * (k : ℤ) = (n - a * (x.1 : ℤ)) + (m - a * (x.2 : ℤ)) := by
    rw [← hxk]; push_cast; ring
  rw [mem_weighted_homogeneous_submodule_iff, he]
  exact (hu x.1).mul (hWitness x.2)

theorem sub2 {n : ℤ} {u v : (BinaryPolynomial K)[X]} (hu : WeightedHomogeneousPoly a n u) (hWitness : WeightedHomogeneousPoly a n v) :
    WeightedHomogeneousPoly a n (u - v) := by
  intro i
  rw [coeff_sub, ← mem_weighted_homogeneous_submodule_iff]
  exact Submodule.sub_mem _ ((mem_weighted_homogeneous_submodule_iff _ _).2 (hu i)) ((mem_weighted_homogeneous_submodule_iff _ _).2 (hWitness i))

theorem add {n : ℤ} {u v : (BinaryPolynomial K)[X]} (hu : WeightedHomogeneousPoly a n u) (hWitness : WeightedHomogeneousPoly a n v) :
    WeightedHomogeneousPoly a n (u + v) := by
  intro i
  rw [coeff_add, ← mem_weighted_homogeneous_submodule_iff]
  exact Submodule.add_mem _ ((mem_weighted_homogeneous_submodule_iff _ _).2 (hu i)) ((mem_weighted_homogeneous_submodule_iff _ _).2 (hWitness i))

theorem X_pow2 (j : ℕ) : WeightedHomogeneousPoly a (a * (j : ℤ)) (X ^ j : (BinaryPolynomial K)[X]) := by
  intro i
  rw [coeff_X_pow]
  split_ifs with h
  · subst h
    rw [sub_self]
    simpa using MvPolynomial.isWeightedHomogeneous_C (fun _ : Fin 2 => (1 : ℤ)) (1 : K)
  · intro d hd
    simp at hd

theorem exists_weighted_division {N : ℕ} {G : (BinaryPolynomial K)[X]} (hG : G.Monic) (hN : G.natDegree = N)
    (hw : WeightedHomogeneousPoly a (a * (N : ℤ)) G) :
    ∀ (k : ℕ) (n : ℤ) (u : (BinaryPolynomial K)[X]), u.natDegree = k → WeightedHomogeneousPoly a n u →
      ∃ f r : (BinaryPolynomial K)[X], WeightedHomogeneousPoly a (n - a * (N : ℤ)) f ∧ WeightedHomogeneousPoly a n r ∧ r.degree < G.degree ∧
        r + G * f = u := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro n u hk hu
  by_cases hb : u.degree < G.degree
  · exact ⟨0, u, topPath _, hu, hb, by simp⟩
  rw [not_lt] at hb
  have hNLeK : N ≤ k := hN ▸ hk ▸ natDegree_le_natDegree hb
  have hGNeZero : G ≠ 0 := hG.ne_zero
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [degree_zero, le_bot_iff, degree_eq_bot] at hb
    exact hGNeZero hb
  have hlc : u.coeff k ≠ 0 := by
    rw [← hk]; exact leadingCoeff_ne_zero.mpr hu0
  set c : (BinaryPolynomial K)[X] := C (u.coeff k) * X ^ (k - N) with hcEq
  have hCWeighted : WeightedHomogeneousPoly a (n - a * (N : ℤ)) c := by
    intro i
    rw [hcEq, coeff_C_mul_X_pow]
    split_ifs with h
    · subst h
      have he : n - a * (N : ℤ) - a * ((k - N : ℕ) : ℤ) = n - a * (k : ℤ) := by
        rw [Nat.cast_sub hNLeK]; ring
      rw [he]
      exact hu k
    · intro d hd
      simp at hd
  have hCGWeighted : WeightedHomogeneousPoly a n (c * G) := by
    have := mul hCWeighted hw
    rwa [sub_add_cancel] at this
  have hSubWeighted : WeightedHomogeneousPoly a n (u - c * G) := sub2 hu hCGWeighted
  by_cases hu' : u - c * G = 0
  · refine ⟨c, 0, hCWeighted, topPath _, ?_, ?_⟩
    · rw [degree_zero, bot_lt_iff_ne_bot, Ne, degree_eq_bot]; exact hGNeZero
    · linear_combination (-1 : (BinaryPolynomial K)[X]) * hu'
  have hDegreeCGEq : (c * G).degree = u.degree := by
    rw [hG.degree_mul, hcEq, degree_C_mul_X_pow _ hlc, degree_eq_natDegree hGNeZero,
      degree_eq_natDegree hu0, hN, hk, ← Nat.cast_add, Nat.sub_add_cancel hNLeK]
  have hlead : u.leadingCoeff = (c * G).leadingCoeff := by
    rw [leadingCoeff_mul_monic hG, hcEq, leadingCoeff_C_mul_X_pow, leadingCoeff, hk]
  have hlt : (u - c * G).degree < u.degree := degree_sub_lt_left hDegreeCGEq.symm hu0 hlead
  have hSubNatDegreeLt : (u - c * G).natDegree < k := hk ▸ natDegree_lt_natDegree hu' hlt
  obtain ⟨f, r, hf, hr, hrd, he⟩ := ih _ hSubNatDegreeLt n (u - c * G) rfl hSubWeighted
  refine ⟨f + c, r, add hf hCWeighted, hr, hrd, ?_⟩
  linear_combination he

theorem mod_by_monic {N : ℕ} {n : ℤ} {G u : (BinaryPolynomial K)[X]} (hG : G.Monic) (hN : G.natDegree = N)
    (hw : WeightedHomogeneousPoly a (a * (N : ℤ)) G) (hu : WeightedHomogeneousPoly a n u) : WeightedHomogeneousPoly a n (u %ₘ G) := by
  obtain ⟨f, r, -, hr, hrd, he⟩ := exists_weighted_division hG hN hw _ n u rfl hu
  rw [(div_modByMonic_unique f r hG ⟨he, hrd⟩).2]
  exact hr

end WeightedHomogeneousPoly

theorem WeightedMonicForm.weighted_homogeneous {a N : ℕ} {G : (BinaryPolynomial K)[X]} (hG : WeightedMonicForm a N G) : WeightedHomogeneousPoly a (a * (N : ℤ)) G := by
  intro i
  by_cases hi : i ≤ N
  · have he : a * (N : ℤ) - a * (i : ℤ) = ((a * (N - i) : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_sub hi]; ring
    rw [he, unit_weight_homogeneous_iff]
    exact hG.hom i hi
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)]
    intro d hd
    simp at hd

theorem adjoin_root_norm_is_homogeneous {K : Type} [Field K] {a N w : ℕ} {G H : (BinaryPolynomial K)[X]} (hG : WeightedMonicForm a N G)
    (hH : ∀ i, (H.coeff i).IsHomogeneous (w - a * i)) (hCoeffZero24 : ∀ i, w < a * i → H.coeff i = 0) :
    (normInAdjoinRoot G H).IsHomogeneous (N * w) := by
  have hHWeighted : WeightedHomogeneousPoly a (w : ℤ) H := by
    intro i
    by_cases hi : a * i ≤ w
    · have he : (w : ℤ) - a * (i : ℤ) = ((w - a * i : ℕ) : ℤ) := by
        rw [Nat.cast_sub hi, Nat.cast_mul]
      rw [he, unit_weight_homogeneous_iff]
      exact hH i
    · rw [hCoeffZero24 i (by omega)]
      intro d hd
      simp at hd
  have hGSpec := hG.weighted_homogeneous
  set b := (AdjoinRoot.powerBasis' hG.monic).basis with hb
  have hdim : (AdjoinRoot.powerBasis' hG.monic).dim = N := by
    rw [AdjoinRoot.powerBasis'_dim, hG.deg]
  have hentry : ∀ i j : Fin (AdjoinRoot.powerBasis' hG.monic).dim,
      (Algebra.leftMulMatrix b (AdjoinRoot.mk G H) i j).IsWeightedHomogeneous (fun _ => (1 : ℤ))
        ((w : ℤ) + a * (j : ℕ) - a * (i : ℕ)) := by
    intro i j
    rw [hb, left_mul_matrix_mk_eq_coeff_mod_by_monic2]
    exact (WeightedHomogeneousPoly.mod_by_monic hG.monic hG.deg hGSpec (hHWeighted.mul (WeightedHomogeneousPoly.X_pow2 (j : ℕ)))) i
  rw [← unit_weight_homogeneous_iff, normInAdjoinRoot, Algebra.norm_eq_matrix_det b, Matrix.det_apply',
    ← WeightedHomogeneousPoly.mem_weighted_homogeneous_submodule_iff]
  refine Submodule.sum_mem _ fun σ _ => ?_
  rw [WeightedHomogeneousPoly.mem_weighted_homogeneous_submodule_iff, ← zero_add ((N * w : ℕ) : ℤ)]
  refine MvPolynomial.IsWeightedHomogeneous.mul ?_ ?_
  · rw [← map_intCast (MvPolynomial.C : K →+* BinaryPolynomial K)]
    exact MvPolynomial.isWeightedHomogeneous_C _ _
  · have hsum : ∑ i, ((w : ℤ) + a * ((i : Fin (AdjoinRoot.powerBasis' hG.monic).dim) : ℕ) - a * ((σ i : Fin _) : ℕ))
        = ((N * w : ℕ) : ℤ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Equiv.sum_comp σ (fun i : Fin (AdjoinRoot.powerBasis' hG.monic).dim => (a : ℤ) * ((i : ℕ) : ℤ)),
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, hdim]
      push_cast; ring
    rw [← hsum]
    exact MvPolynomial.IsWeightedHomogeneous.prod _ _ _ fun i _ => hentry (σ i) i

end Weight

end ArithmeticCore.D
