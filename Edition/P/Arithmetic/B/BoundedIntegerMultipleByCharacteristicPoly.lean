/- Reading edition
Uses matrix powers and characteristic polynomial bounds to construct a nonzero integer
polynomial divisible after scalar extension by a given nonzero specialization.
-/

import P.Arithmetic.V.VarietyHeightReductionStatements
import P.Vojta.C.CompanionMatricesForRootArithmetic

noncomputable section
namespace ArithmeticCore.VarietyHeights
open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.Size2
open scoped Matrix

namespace IntegerMultipleFromCharpoly

private theorem bounded_rename_unit_none {σ : Type} {g : ℕ} {μ : MvPolynomial Unit ℤ} (h : Bounded2 g μ) :
    Bounded2 g (rename (fun _ : Unit => (none : Option σ)) μ) := by
  classical
  have hinj : Function.Injective (fun _ : Unit => (none : Option σ)) := fun a b _ => Subsingleton.elim a b
  refine ⟨(totalDegree_rename_le _ μ).trans h.1, le_trans (le_of_eq ?_) h.2⟩
  rw [support_rename_of_injective hinj,
    Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective hinj hab]
  exact Finset.sum_congr rfl fun d _ => by rw [coeff_rename_mapDomain _ hinj]

private theorem bounded_pow {σ : Type} {e : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 e P) (k : ℕ) :
    Bounded2 (k * e) (P ^ k) := by
  refine ⟨(totalDegree_pow P k).trans (Nat.mul_le_mul_left k hP.1), ?_⟩
  have h := ArithmeticCore.UniformSelection.PolyNorms.coeff_l1_norm_pow_le P k
  unfold ArithmeticCore.UniformSelection.PolyNorms.coeffNatAbsSum5 at h
  refine h.trans ((Nat.pow_le_pow_left hP.2 k).trans_eq ?_)
  rw [← pow_mul, mul_comm]

private theorem bounded_coeff_optionEquivLeft {σ : Type} {g : ℕ} {H : MvPolynomial (Option σ) ℤ}
    (hH : Bounded2 g H) (k : ℕ) : Bounded2 g ((optionEquivLeft ℤ σ H).coeff k) := by
  classical
  refine ⟨(totalDegree_coeff_optionEquivLeft_le ℤ σ H k).trans hH.1, le_trans ?_ hH.2⟩
  have hinj : Set.InjOn (Finsupp.optionElim k)
      (((optionEquivLeft ℤ σ H).coeff k).support : Set (σ →₀ ℕ)) := by
    intro m _ m' _ h
    simpa [Finsupp.some_optionElim] using congrArg Finsupp.some h
  calc ∑ m ∈ ((optionEquivLeft ℤ σ H).coeff k).support, (((optionEquivLeft ℤ σ H).coeff k).coeff m).natAbs
      = ∑ m ∈ ((optionEquivLeft ℤ σ H).coeff k).support, (H.coeff (Finsupp.optionElim k m)).natAbs :=
        Finset.sum_congr rfl fun m _ => by rw [optionEquivLeft_coeff_coeff]
    _ = ∑ n ∈ ((optionEquivLeft ℤ σ H).coeff k).support.image (Finsupp.optionElim k), (H.coeff n).natAbs :=
        by rw [Finset.sum_image hinj]
    _ ≤ ∑ n ∈ H.support, (H.coeff n).natAbs := by
        refine Finset.sum_le_sum_of_subset fun n hn => ?_
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
        exact (mem_support_coeff_optionEquivLeft ℤ).1 hm

private theorem eval2_optionEquivLeft2 {σ K : Type} [CommRing K] [Algebra ℤ K] (y : σ → K) (x : K)
    (H : MvPolynomial (Option σ) ℤ) :
    (optionEquivLeft ℤ σ H).eval₂ (aeval y).toRingHom x = aeval (fun o : Option σ => o.elim x y) H := by
  have h : (Polynomial.eval₂RingHom (aeval y).toRingHom x).comp (optionEquivLeft ℤ σ).toRingEquiv.toRingHom =
      (aeval (fun o : Option σ => o.elim x y)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · intro o
      cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact DFunLike.congr_fun h H

private theorem bounded_sum17 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) (n : ℕ)
    (h : ∀ i ∈ s, Bounded2 n (f i)) : Bounded2 (n + s.card) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using MonicRootAddMulBound.bounded_zero n
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, ← add_assoc]
    exact MonicRootAddMulBound.bounded_add2
      (MonicRootAddMulBound.bounded_mono92 (Nat.le_add_right _ _) (h a (Finset.mem_insert_self a s)))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem bounded_mul_entry {σ ι : Type} [Fintype ι] {a b : ℕ} (A B : Matrix ι ι (MvPolynomial σ ℤ))
    (hA : ∀ i j, Bounded2 a (A i j)) (hB : ∀ i j, Bounded2 b (B i j)) (i j : ι) :
    Bounded2 (a + b + Fintype.card ι) ((A * B) i j) := by
  have h := bounded_sum17 Finset.univ (fun l => A i l * B l j) (a + b)
    fun l _ => MonicRootAddMulBound.bounded_mul26 (hA i l) (hB l j)
  rw [Finset.card_univ] at h
  rw [Matrix.mul_apply]
  exact h

private theorem bounded_pow_entry {σ ι : Type} [Fintype ι] [DecidableEq ι] {a : ℕ}
    (A : Matrix ι ι (MvPolynomial σ ℤ)) (hA : ∀ i j, Bounded2 a (A i j)) (j : ℕ) (i l : ι) :
    Bounded2 (j * (a + Fintype.card ι)) ((A ^ j) i l) := by
  induction j generalizing i l with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs
    · exact MonicRootAddMulBound.bounded_one _
    · exact MonicRootAddMulBound.bounded_zero _
  | succ j ih =>
    rw [pow_succ]
    refine MonicRootAddMulBound.bounded_mono92 (le_of_eq ?_) (bounded_mul_entry _ _ ih hA i l)
    ring

private theorem sum_companionMatrix_mul_pow {R K : Type} [CommRing R] [CommRing K] (φ : R →+* K) (q : Polynomial R)
    (hq : q.Monic) (α : K) (hα : q.eval₂ φ α = 0) (i : Fin q.natDegree) :
    ∑ k : Fin q.natDegree, φ (MonicRootAddMulBound.companionMatrix q i k) * α ^ (k : ℕ) = α ^ ((i : ℕ) + 1) := by
  by_cases hd : (i : ℕ) + 1 = q.natDegree
  · have hk : ∀ k : Fin q.natDegree,
        φ (MonicRootAddMulBound.companionMatrix q i k) * α ^ (k : ℕ) = -(φ (q.coeff k) * α ^ (k : ℕ)) := by
      intro k
      have hNonzero : (i : ℕ) + 1 ≠ k := by omega
      simp only [MonicRootAddMulBound.companionMatrix, hNonzero, eq_true hd, ↓reduceIte, map_neg, neg_mul]
    rw [Finset.sum_congr rfl fun k _ => hk k, Finset.sum_neg_distrib,
      Fin.sum_univ_eq_sum_range (fun k => φ (q.coeff k) * α ^ k)]
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, Polynomial.Monic.coeff_natDegree hq, map_one,
      one_mul] at hα
    rw [hd]
    linear_combination -hα
  · have hlt : (i : ℕ) + 1 < q.natDegree := by omega
    rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, hlt⟩]
    · simp [MonicRootAddMulBound.companionMatrix]
    · intro k _ hk
      have hNonzero : (i : ℕ) + 1 ≠ k := fun h => hk (Fin.ext h.symm)
      simp [MonicRootAddMulBound.companionMatrix, hNonzero, hd]
    · simp

private theorem pow_mulVec_of_eigenvector {S ι : Type} [CommRing S] [Fintype ι] [DecidableEq ι] (T : Matrix ι ι S)
    (u : ι → S) (α : S) (h : T *ᵥ u = α • u) (j : ℕ) : (T ^ j) *ᵥ u = α ^ j • u := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, h, smul_smul, pow_succ]

private theorem sum_smul_mulVec {S ι κ : Type} [CommRing S] [Fintype ι] (s : Finset κ) (r : κ → S)
    (A : κ → Matrix ι ι S) (u : ι → S) : (∑ j ∈ s, r j • A j) *ᵥ u = ∑ j ∈ s, r j • (A j *ᵥ u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.add_mulVec, Matrix.smul_mulVec, ih]

private theorem root_dvd_coeff_of_lower_eq_zero {S : Type} [CommRing S] [IsDomain S] (p : Polynomial S) (t : S)
    (ht : t ≠ 0) (hp : p.eval t = 0) (n : ℕ) (hn : ∀ d < n, p.coeff d = 0) : t ∣ p.coeff n := by
  obtain ⟨q, rfl⟩ := Polynomial.X_pow_dvd_iff.2 hn
  rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at hp
  have hq : q.eval t = 0 := (mul_eq_zero.1 hp).resolve_left (pow_ne_zero _ ht)
  rw [Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self]
  have h := congrArg (Polynomial.eval t) (Polynomial.divX_mul_X_add q)
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, hq] at h
  exact ⟨-(q.divX.eval t), by linear_combination h⟩

end IntegerMultipleFromCharpoly

open IntegerMultipleFromCharpoly in
theorem integer_multiple_of_charpoly_bound : VarietyHeights.IntegerMultipleFromCharpoly := by
  intro hχ g k σ _ _ θ Φ Ψ hθ hΦ hΨ
  classical
  obtain ⟨μ, hμ0, hSpan5, hRelBound4⟩ := hθ
  set φ : MvPolynomial σ ℤ →+* MvPolynomial σ k := (aeval (X : σ → MvPolynomial σ k)).toRingHom with hPhiEq4
  have hφ : ∀ p, φ p = map (Int.castRingHom k) p := fun p => by
    rw [hPhiEq4]
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | mul_X p i hp => rw [map_mul, map_mul, hp]; simp
  have hPhiInj : Function.Injective φ := by
    have h : (φ : MvPolynomial σ ℤ → MvPolynomial σ k) = map (Int.castRingHom k) := funext hφ
    rw [h]
    exact map_injective _ (Int.castRingHom k).injective_int
  have hRb := bounded_rename_unit_none (σ := σ) hSpan5
  set P := optionEquivLeft ℤ σ (rename (fun _ : Unit => (none : Option σ)) μ) with hPEq
  have hP0 : P ≠ 0 := (map_ne_zero_iff _ (optionEquivLeft ℤ σ).injective).2
    ((map_ne_zero_iff _ (rename_injective _ fun a b _ => Subsingleton.elim a b)).2 hμ0)
  have hEvalZero27 : P.eval₂ φ (C θ) = 0 := by
    have h : ∀ q : MvPolynomial Unit ℤ, aeval (fun o : Option σ => o.elim (C θ) (X : σ → MvPolynomial σ k))
        (rename (fun _ : Unit => (none : Option σ)) q) = C (aeval (fun _ : Unit => θ) q) := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p i hp => simp [hp]
    rw [hPhiEq4, hPEq, eval2_optionEquivLeft2, h, hRelBound4, map_zero]
  have hPolyBound3 : P.natDegree ≤ g := by
    rw [hPEq, natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree _ none).trans hRb.1
  have hd : 1 ≤ P.natDegree := by
    by_contra hlt
    have h0 : P.natDegree = 0 := by omega
    have hC := Polynomial.eq_C_of_natDegree_eq_zero h0
    rw [hC, Polynomial.eval₂_C] at hEvalZero27
    refine hP0 ?_
    rw [hC, (map_eq_zero_iff φ hPhiInj).1 hEvalZero27, map_zero]
  set c := P.leadingCoeff
  have hc0 : φ c ≠ 0 := (map_ne_zero_iff φ hPhiInj).2 (Polynomial.leadingCoeff_ne_zero.2 hP0)
  have hcb : Bounded2 g c := bounded_coeff_optionEquivLeft hRb _
  set W := P.integralNormalization with hCast2
  have hWAux : W.Monic := Polynomial.monic_integralNormalization hP0
  have hTotalDegLe : W.natDegree = P.natDegree := Polynomial.natDegree_integralNormalization
  have hFrame : ∀ j, Bounded2 (g * g) (W.coeff j) := fun j => by
    rw [hCast2, Polynomial.integralNormalization_coeff]
    split_ifs
    · exact MonicRootAddMulBound.bounded_one _
    · have h := MonicRootAddMulBound.bounded_mul26 (bounded_coeff_optionEquivLeft hRb j)
        (bounded_pow (bounded_coeff_optionEquivLeft hRb P.natDegree) (P.natDegree - 1 - j))
      refine MonicRootAddMulBound.bounded_mono92 ?_ h
      have ht : (P.natDegree - 1 - j) + 1 ≤ g := by omega
      calc g + (P.natDegree - 1 - j) * g = ((P.natDegree - 1 - j) + 1) * g := by ring
        _ ≤ g * g := Nat.mul_le_mul_right g ht
  set α : MvPolynomial σ k := φ c * C θ with hAlphaEq2
  have hRootW : W.eval₂ φ α = 0 := by
    have h := Polynomial.integralNormalization_eval₂_leadingCoeff_mul hd φ (C θ)
    rw [hEvalZero27, mul_zero] at h
    exact h
  set T := MonicRootAddMulBound.companionMatrix W
  have hBoundAux4 : ∀ a b, Bounded2 (g * g) (T a b) := MonicRootAddMulBound.bounded_companion_entry W hFrame
  set u : Fin W.natDegree → MvPolynomial σ k := fun i => α ^ (i : ℕ) with huEq
  have hTPow : (T.map φ) *ᵥ u = α • u := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, ← pow_succ']
    exact sum_companionMatrix_mul_pow φ W hWAux α hRootW i
  set Q := optionEquivLeft ℤ σ Φ with hQDef
  have hDegBound2 : Q.natDegree ≤ g := by
    rw [hQDef, natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree _ none).trans hΦ.1
  set M : Matrix (Fin W.natDegree) (Fin W.natDegree) (MvPolynomial σ ℤ) :=
    ∑ j ∈ Finset.range (g + 1), (c ^ (g - j) * Q.coeff j) • T ^ j with hMDef
  have he : Fintype.card (Fin W.natDegree) ≤ g := by
    rw [Fintype.card_fin, hTotalDegLe]
    exact hPolyBound3
  have hMb : ∀ a b, Bounded2 ((g + 1) ^ 3) (M a b) := by
    intro a b
    rw [hMDef, Matrix.sum_apply]
    refine MonicRootAddMulBound.bounded_mono92 ?_ (bounded_sum17 _ _ (g * g + g + g * (g * g + g)) fun j hj => ?_)
    · rw [Finset.card_range]
      nlinarith
    · have hj : j ≤ g := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      rw [Matrix.smul_apply, smul_eq_mul]
      refine MonicRootAddMulBound.bounded_mono92 ?_ (MonicRootAddMulBound.bounded_mul26
        (MonicRootAddMulBound.bounded_mul26 (bounded_pow hcb (g - j)) (bounded_coeff_optionEquivLeft hΦ j))
        (bounded_pow_entry T hBoundAux4 j a b))
      have h1 : (g - j) * g ≤ g * g := Nat.mul_le_mul_right g (Nat.sub_le g j)
      have h2 : j * (g * g + Fintype.card (Fin W.natDegree)) ≤ g * (g * g + g) :=
        Nat.mul_le_mul hj (by omega)
      omega
  have hMapEq8 : M.map φ = ∑ j ∈ Finset.range (g + 1), φ (c ^ (g - j) * Q.coeff j) • (T.map φ) ^ j := by
    ext a b
    simp only [hMDef, Matrix.map_apply, Matrix.sum_apply, map_sum, Matrix.smul_apply, smul_eq_mul, map_mul,
      ← Matrix.map_pow]
  have hsum : ∑ j ∈ Finset.range (g + 1), φ (c ^ (g - j) * Q.coeff j) * α ^ j = φ c ^ g * Ψ := by
    have hTransform2 : Ψ = Q.eval₂ φ (C θ) := by rw [hPhiEq4, hQDef, eval2_optionEquivLeft2]
    rw [hTransform2, Polynomial.eval₂_eq_sum_range' φ (Nat.lt_succ_of_le hDegBound2), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ g := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [map_mul, map_pow, hAlphaEq2, mul_pow, ← pow_sub_mul_pow (φ c) hj']
    ring
  have hMAux3 : (M.map φ) *ᵥ u = (φ c ^ g * Ψ) • u := by
    rw [hMapEq8, sum_smul_mulVec, ← hsum, Finset.sum_smul]
    exact Finset.sum_congr rfl fun j _ => by rw [pow_mulVec_of_eigenvector _ u α hTPow j, smul_smul]
  have hu0 : u ≠ 0 := fun h => by
    have h1 := congrFun h ⟨0, by omega⟩
    simp [huEq] at h1
  have hPos12 : φ c ^ g * Ψ ≠ 0 := mul_ne_zero (pow_ne_zero _ hc0) hΨ
  have hCharpolyRoot : (M.charpoly.map φ).eval (φ c ^ g * Ψ) = 0 := by
    rw [← Matrix.charpoly_map, Matrix.eval_charpoly]
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨u, hu0, ?_⟩
    rw [Matrix.sub_mulVec, hMAux3]
    funext x
    simp [Matrix.scalar_apply]
  have hdvd : φ c ^ g * Ψ ∣ φ M.charpoly.trailingCoeff := by
    have h := root_dvd_coeff_of_lower_eq_zero (M.charpoly.map φ) _ hPos12 hCharpolyRoot M.charpoly.natTrailingDegree
      fun d hd => by rw [Polynomial.coeff_map, Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd, map_zero]
    rw [Polynomial.coeff_map] at h
    exact h
  have hB := hχ M ((g + 1) ^ 3) hMb
  refine ⟨M.charpoly.trailingCoeff, Polynomial.trailingCoeff_nonzero_iff_nonzero.2 (Matrix.charpoly_monic M).ne_zero,
    MonicRootAddMulBound.bounded_mono92 ?_ (hB.2 _), ?_⟩
  · have h3 : Fintype.card (Fin W.natDegree) + (g + 1) ^ 3 + 1 ≤ (g + 2) ^ 3 := by nlinarith
    calc (Fintype.card (Fin W.natDegree) + (g + 1) ^ 3 + 1) ^ 2 ≤ ((g + 2) ^ 3) ^ 2 := Nat.pow_le_pow_left h3 2
      _ = (g + 2) ^ 6 := by ring
  · rw [← hφ]
    exact (dvd_mul_left Ψ (φ c ^ g)).trans hdvd

end ArithmeticCore.VarietyHeights
