/- Reading edition
Uses Hasse derivatives and a common rescaling factor to replace the defining equations by
bounded monic equations with simple roots while preserving the restricted coordinates.
-/

module
public import P.Arithmetic.S.SharpInequalityTangentReduction

@[expose] public section

noncomputable section
namespace ArithmeticCore.One
namespace SimpleRootReduction
open Polynomial

section CommutativeRing
variable {A : Type*} [CommRing A]

theorem coeff_comp_c_mul_x (p : A[X]) (a : A) (k : ℕ) : (p.comp (C a * X)).coeff k = p.coeff k * a ^ k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp, coeff_add, hp, hq, coeff_add, add_mul]
  | monomial n u =>
    rw [monomial_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, coeff_monomial]
    by_cases h : k = n
    · subst h; simp
    · simp [h, Ne.symm h]

def rescale2 (p : A[X]) (m c c' : ℕ) : A[X] :=
  ∑ k ∈ Finset.range (m + 1),
    monomial k (if k = m then 1 else p.coeff k * ((c ^ (m - 1 - k) * c' ^ (m - k) : ℕ) : A))

theorem coeff_rescale2 (p : A[X]) (m c c' k : ℕ) : (rescale2 p m c c').coeff k =
    if k ≤ m then (if k = m then 1 else p.coeff k * ((c ^ (m - 1 - k) * c' ^ (m - k) : ℕ) : A)) else 0 := by
  simp only [rescale2, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq' (Finset.range (m + 1)) k]
  simp [Finset.mem_range]

theorem natDegree_rescale_le (p : A[X]) (m c c' : ℕ) : (rescale2 p m c c').natDegree ≤ m :=
  natDegree_le_iff_coeff_eq_zero.2 fun k hk => by rw [coeff_rescale2, ite_eq_right (by omega)]

theorem monic_rescale (p : A[X]) (m c c' : ℕ) : (rescale2 p m c c').Monic :=
  monic_of_natDegree_le_of_coeff_eq_one m (natDegree_rescale_le p m c c') (by simp [coeff_rescale2])

theorem rescale_comp_c_mul_x (p : A[X]) {m c c' : ℕ} (hm : 1 ≤ m) (hc : p.coeff m = c) (hp : p.natDegree ≤ m) :
    (rescale2 p m c c').comp (C ((c * c' : ℕ) : A) * X) = C ((c ^ (m - 1) * c' ^ m : ℕ) : A) * p := by
  ext k
  rw [coeff_comp_c_mul_x, coeff_rescale2, coeff_C_mul]
  rcases lt_trichotomy k m with h | rfl | h
  · obtain ⟨j, rfl⟩ : ∃ j, m = k + 1 + j := ⟨m - k - 1, by omega⟩
    rw [ite_eq_left h.le, ite_eq_right h.ne, show k + 1 + j - 1 - k = j by omega, show k + 1 + j - k = j + 1 by omega,
      show k + 1 + j - 1 = k + j by omega]
    push_cast; ring
  · simp only [le_refl, ite_true, hc]
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; push_cast; ring
  · rw [ite_eq_right (by omega), coeff_eq_zero_of_natDegree_lt (hp.trans_lt h)]; simp

end CommutativeRing

section Order
variable {K : Type*} [Field K]

def rootOrder (g : K[X]) (z : K) : ℕ := (taylor z g).natTrailingDegree

theorem one_le_rootOrder_of_eval_eq_zero {g : K[X]} {z : K} (hg : g ≠ 0) (hz : g.eval z = 0) : 1 ≤ rootOrder g z := by
  by_contra h
  have h0 : rootOrder g z = 0 := by omega
  have : (taylor z g).trailingCoeff = 0 := by
    rw [trailingCoeff, ← rootOrder, h0, taylor_coeff_zero, hz]
  exact hg ((taylor_eq_zero z g).1 (trailingCoeff_eq_zero.1 this))

theorem rootOrder_le_natDegree (g : K[X]) (z : K) : rootOrder g z ≤ g.natDegree :=
  (natTrailingDegree_le_natDegree _).trans (natDegree_taylor g z).le

theorem hasseDeriv_pred_rootOrder_eval_eq_zero (g : K[X]) (z : K) (hg : g ≠ 0) (hz : g.eval z = 0) :
    (hasseDeriv (rootOrder g z - 1) g).eval z = 0 := by
  rw [← taylor_coeff]
  exact coeff_eq_zero_of_lt_natTrailingDegree (by have := one_le_rootOrder_of_eval_eq_zero hg hz; unfold rootOrder at this ⊢; omega)

theorem derivative_hasseDeriv_rootOrder_eval_ne_zero [CharZero K] (g : K[X]) (z : K) (hg : g ≠ 0) (hz : g.eval z = 0) :
    (derivative (hasseDeriv (rootOrder g z - 1) g)).eval z ≠ 0 := by
  have h1 := one_le_rootOrder_of_eval_eq_zero hg hz
  have hcomp := congrArg (fun L => L g) (hasseDeriv_comp (R := K) 1 (rootOrder g z - 1))
  simp only [LinearMap.comp_apply, hasseDeriv_one, LinearMap.smul_apply] at hcomp
  rw [hcomp, show 1 + (rootOrder g z - 1) = rootOrder g z by omega, Nat.choose_one_right, eval_smul,
    ← taylor_coeff, nsmul_eq_mul]
  refine mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) ?_
  have : (taylor z g).trailingCoeff ≠ 0 := fun h => hg ((taylor_eq_zero z g).1 (trailingCoeff_eq_zero.1 h))
  exact this

end Order

section TranscendenceBasisAlgSize
open ArithmeticCore.UniformSelection.PolyNorms
variable {σ : Type}

theorem coeffL1Norm_C_mul_le (n : ℤ) (P : MvPolynomial σ ℤ) : coeffNatAbsSum5 (MvPolynomial.C n * P) ≤ n.natAbs * coeffNatAbsSum5 P := by
  unfold coeffNatAbsSum5
  rw [Finset.mul_sum]
  calc ∑ u ∈ (MvPolynomial.C n * P).support, ((MvPolynomial.C n * P).coeff u).natAbs
      ≤ ∑ u ∈ P.support, ((MvPolynomial.C n * P).coeff u).natAbs := by
        refine Finset.sum_le_sum_of_subset fun u hu => ?_
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at hu
        exact MvPolynomial.mem_support_iff.2 (right_ne_zero_of_mul hu)
    _ = _ := Finset.sum_congr rfl fun u _ => by rw [MvPolynomial.coeff_C_mul, Int.natAbs_mul]

theorem small_c_mul {X b B : ℕ} (n : ℤ) (P : MvPolynomial σ ℤ) (hP : Small2 X b P) (hb : b ≤ B)
    (hn : n.natAbs * X ^ b ≤ X ^ B) : Small2 X B (MvPolynomial.C n * P) :=
  ⟨(MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C, zero_add]; exact hP.1.trans hb),
    (coeffL1Norm_C_mul_le n P).trans ((Nat.mul_le_mul_left _ hP.2).trans hn)⟩

theorem small_one {X B : ℕ} (hX : 1 ≤ X) : Small2 X B (1 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simpa [coeffNatAbsSum5] using Nat.one_le_pow _ _ hX⟩

theorem boundedStructure_zero {X B : ℕ} : Small2 X B (0 : MvPolynomial σ ℤ) := ⟨by simp, by simp [coeffNatAbsSum5]⟩

end TranscendenceBasisAlgSize

section State
open ArithmeticCore.UniformSelection.PolyNorms
variable {X b s r d : ℕ} {a : Fin d → ℚ} (S : SumProductState X b s r a)

def specializedEqn (i : Fin r) : ℚ[X] := (S.eqn i).map (MvPolynomial.aeval S.leftCoordinateMap).toRingHom

def order (i : Fin r) : ℕ := rootOrder (specializedEqn S i) (scaledDependentCoord S i)

def reducedEqn (i : Fin r) : Polynomial (MvPolynomial (Fin s) ℤ) := hasseDeriv (order S i - 1) (S.eqn i)

def reducedDegree (i : Fin r) : ℕ := (S.eqn i).natDegree - (order S i - 1)

def leadingBinom (i : Fin r) : ℕ := (S.eqn i).natDegree.choose (order S i - 1)

def otherBinomProd (i : Fin r) : ℕ := ∏ j ∈ Finset.univ.erase i, leadingBinom S j

def binomProd : ℕ := ∏ j, leadingBinom S j

def rescaledEqn (i : Fin r) : Polynomial (MvPolynomial (Fin s) ℤ) :=
  rescale2 (reducedEqn S i) (reducedDegree S i) (leadingBinom S i) (otherBinomProd S i)

variable (i : Fin r)

theorem specializedEqn_ne_zero : specializedEqn S i ≠ 0 :=
  ((S.entries2 i).1.map _).ne_zero

theorem specializedEqn_eval_eq_zero : (specializedEqn S i).eval (scaledDependentCoord S i) = 0 := by
  rw [specializedEqn, eval_map]; exact (S.entries2 i).2.2

theorem one_le_order : 1 ≤ order S i := one_le_rootOrder_of_eval_eq_zero (specializedEqn_ne_zero S i) (specializedEqn_eval_eq_zero S i)

theorem order_le_natDegree : order S i ≤ (S.eqn i).natDegree :=
  (rootOrder_le_natDegree _ _).trans ((S.entries2 i).1.natDegree_map _).le

theorem one_le_reducedDegree : 1 ≤ reducedDegree S i := by
  have := one_le_order S i; have := order_le_natDegree S i; unfold reducedDegree; omega

theorem coeff_reducedEqn (k : ℕ) : (reducedEqn S i).coeff k =
    ((k + (order S i - 1)).choose (order S i - 1) : MvPolynomial (Fin s) ℤ) * (S.eqn i).coeff (k + (order S i - 1)) :=
  hasseDeriv_coeff _ _ k

theorem coeff_reducedEqn_reducedDegree :
    (reducedEqn S i).coeff (reducedDegree S i) = (leadingBinom S i : MvPolynomial (Fin s) ℤ) := by
  have := one_le_order S i; have := order_le_natDegree S i
  rw [coeff_reducedEqn, reducedDegree, show (S.eqn i).natDegree - (order S i - 1) + (order S i - 1) =
    (S.eqn i).natDegree by omega, (S.entries2 i).1.coeff_natDegree, mul_one, leadingBinom]

theorem natDegree_reducedEqn_le : (reducedEqn S i).natDegree ≤ reducedDegree S i :=
  natDegree_le_iff_coeff_eq_zero.2 fun k hk => by
    have := one_le_order S i
    rw [coeff_reducedEqn, coeff_eq_zero_of_natDegree_lt (by unfold reducedDegree at hk; omega), mul_zero]

theorem reducedEqn_eval_eq_zero :
    (reducedEqn S i).eval₂ (MvPolynomial.aeval S.leftCoordinateMap).toRingHom (scaledDependentCoord S i) = 0 := by
  rw [← eval_map, reducedEqn, ← hasseDeriv_map]
  exact hasseDeriv_pred_rootOrder_eval_eq_zero _ _ (specializedEqn_ne_zero S i) (specializedEqn_eval_eq_zero S i)

theorem derivative_reducedEqn_eval_ne_zero :
    (derivative (reducedEqn S i)).eval₂ (MvPolynomial.aeval S.leftCoordinateMap).toRingHom (scaledDependentCoord S i) ≠ 0 := by
  rw [← eval_map, ← derivative_map, reducedEqn, ← hasseDeriv_map]
  exact derivative_hasseDeriv_rootOrder_eval_ne_zero _ _ (specializedEqn_ne_zero S i) (specializedEqn_eval_eq_zero S i)

theorem leadingBinom_pos : 0 < leadingBinom S i := Nat.choose_pos (by have := order_le_natDegree S i; omega)

theorem binomProd_eq_mul : binomProd S = leadingBinom S i * otherBinomProd S i :=
  (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm

theorem otherBinomProd_pos : 0 < otherBinomProd S i := Finset.prod_pos fun j _ => leadingBinom_pos S j

end State

section Root
open ArithmeticCore.UniformSelection.PolyNorms
variable {X b s r d : ℕ} {a : Fin d → ℚ} (S : SumProductState X b s r a) (i : Fin r)

theorem binomProd_pos : 0 < binomProd S := Finset.prod_pos fun j _ => leadingBinom_pos S j

theorem rescaledEqn_root_isSimple :
    (rescaledEqn S i).eval₂ (MvPolynomial.aeval S.leftCoordinateMap).toRingHom ((binomProd S : ℚ) * scaledDependentCoord S i) = 0 ∧
    (derivative (rescaledEqn S i)).eval₂ (MvPolynomial.aeval S.leftCoordinateMap).toRingHom
      ((binomProd S : ℚ) * scaledDependentCoord S i) ≠ 0 := by
  have hc := rescale_comp_c_mul_x (reducedEqn S i) (c' := otherBinomProd S i) (one_le_reducedDegree S i)
    (coeff_reducedEqn_reducedDegree S i) (natDegree_reducedEqn_le S i)
  have hK : ((leadingBinom S i * otherBinomProd S i : ℕ) : ℚ) = binomProd S := by rw [binomProd_eq_mul S i]
  have hN : ((leadingBinom S i ^ (reducedDegree S i - 1) * otherBinomProd S i ^ reducedDegree S i : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.mul_ne_zero (pow_ne_zero _ (leadingBinom_pos S i).ne') (pow_ne_zero _ (otherBinomProd_pos S i).ne'))
  unfold rescaledEqn
  constructor
  · have h := congrArg (eval₂ (MvPolynomial.aeval S.leftCoordinateMap).toRingHom (scaledDependentCoord S i)) hc
    simp only [eval₂_comp, eval₂_mul, eval₂_C, eval₂_X] at h
    simp only [map_natCast, hK, reducedEqn_eval_eq_zero, mul_zero] at h
    exact h
  · intro h0
    have h := congrArg (fun p => eval₂ (MvPolynomial.aeval S.leftCoordinateMap).toRingHom (scaledDependentCoord S i) (derivative p)) hc
    simp only [derivative_comp, derivative_C_mul] at h
    simp only [eval₂_mul, eval₂_comp, eval₂_C, eval₂_X] at h
    simp only [map_natCast, hK, h0, mul_zero] at h
    exact mul_ne_zero hN (derivative_reducedEqn_eval_ne_zero S i) h.symm

end Root

section Bounds
open ArithmeticCore.UniformSelection.PolyNorms
variable {X b s r d : ℕ} {a : Fin d → ℚ} (S : SumProductState X b s r a) (i : Fin r)

theorem pow_mul_le_pow_cube {X b : ℕ} (hX : 1 ≤ X) :
    X ^ b * ((X ^ b) ^ b * ((X ^ b) ^ b) ^ b) * X ^ b ≤ X ^ ((b + 2) ^ 3) := by
  simp only [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right hX (by nlinarith)

theorem leadingBinom_le_pow (hX : 2 ≤ X) : leadingBinom S i ≤ X ^ b :=
  (Nat.choose_le_two_pow _ _).trans
    ((Nat.pow_le_pow_right two_pos (S.entries2 i).2.1.1).trans (Nat.pow_le_pow_left hX b))

theorem prod_leadingBinom_le (hX : 2 ≤ X) (hr : r ≤ b) (t : Finset (Fin r)) : ∏ j ∈ t, leadingBinom S j ≤ (X ^ b) ^ b :=
  (Finset.prod_le_pow_card t _ _ fun j _ => leadingBinom_le_pow S j hX).trans
    (Nat.pow_le_pow_right (pow_pos (by omega) _) ((Finset.card_le_univ t).trans (by simpa using hr)))

theorem small_coeff_rescaledEqn (hX : 2 ≤ X) (hr : r ≤ b) (k : ℕ) :
    Small2 X ((b + 2) ^ 3) ((rescaledEqn S i).coeff k) := by
  have hX1 : 1 ≤ X := by omega
  have hComp := (S.entries2 i).2.1.1
  have ho := one_le_order S i
  have ho' := order_le_natDegree S i
  rw [rescaledEqn, coeff_rescale2]
  split_ifs with h1 h2
  · exact small_one hX1
  · have hk : k < reducedDegree S i := lt_of_le_of_ne h1 h2
    unfold reducedDegree at hk h1
    set e := leadingBinom S i ^ (reducedDegree S i - 1 - k) * otherBinomProd S i ^ (reducedDegree S i - k)
    set M := (k + (order S i - 1)).choose (order S i - 1) * e
    have hcoeff : (reducedEqn S i).coeff k * ((e : ℕ) : MvPolynomial (Fin s) ℤ) =
        MvPolynomial.C (M : ℤ) * (S.eqn i).coeff (k + (order S i - 1)) := by
      rw [coeff_reducedEqn]; simp only [M, map_natCast]; push_cast; ring
    rw [hcoeff]
    refine small_c_mul _ _ ((S.entries2 i).2.1.2 _) ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by norm_num) _)) ?_
    rw [Int.natAbs_natCast]
    refine le_trans (Nat.mul_le_mul_right _ ?_) (pow_mul_le_pow_cube hX1)
    have hOneLeXPow2 : 1 ≤ X ^ b := Nat.one_le_pow _ _ (by omega)
    have hLeB : reducedDegree S i ≤ b := (Nat.sub_le _ _).trans hComp
    refine Nat.mul_le_mul ?_ (Nat.mul_le_mul ?_ ?_)
    · exact (Nat.choose_le_two_pow _ _).trans
        ((Nat.pow_le_pow_right two_pos (by omega)).trans (Nat.pow_le_pow_left hX b))
    · exact (Nat.pow_le_pow_left (leadingBinom_le_pow S i hX) _).trans (Nat.pow_le_pow_right hOneLeXPow2 (by omega))
    · exact (Nat.pow_le_pow_left (prod_leadingBinom_le S hX hr _) _).trans
        (Nat.pow_le_pow_right (Nat.one_le_pow _ _ hOneLeXPow2) (by omega))
  · exact boundedStructure_zero

end Bounds

end SimpleRootReduction

open SimpleRootReduction ArithmeticCore.UniformSelection.PolyNorms in
theorem sum_product_state_bounds : SimpleRootReduction := by
  intro X b s r d a S hX hr
  have hX1 : 1 ≤ X := by omega
  have hB : b ≤ (b + 2) ^ 3 := (Nat.le_add_right b 2).trans (Nat.le_self_pow (by norm_num) _)
  have hXB : X ^ b ≤ X ^ ((b + 2) ^ 3) := Nat.pow_le_pow_right hX1 hB
  have hOneLeXPow2 : 1 ≤ X ^ b := Nat.one_le_pow _ _ (by omega)
  have hRowEq : ∀ i, (((S.scale * (binomProd S : ℤ) : ℤ) : ℚ) * ∑ l, (S.left (.inr i) l : ℚ) * a l) =
      (binomProd S : ℚ) * scaledDependentCoord S i := fun i => by
    simp only [scaledDependentCoord]; push_cast; ring
  let S' : SumProductState X ((b + 2) ^ 3) s r a :=
    { left := S.left
      right := S.right
      inv := ⟨S.inv.1, S.inv.2.1, fun i j => (S.inv.2.2.1 i j).trans hXB, fun i j => (S.inv.2.2.2 i j).trans hXB⟩
      scale := S.scale * binomProd S
      leadingBound := ⟨mul_ne_zero S.leadingBound.1 (Nat.cast_ne_zero.2 (binomProd_pos S).ne'), by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        refine (Nat.mul_le_mul S.leadingBound.2 (prod_leadingBinom_le S hX hr _)).trans (le_trans ?_ (pow_mul_le_pow_cube hX1))
        calc X ^ b * (X ^ b) ^ b = X ^ b * ((X ^ b) ^ b * 1) * 1 := by ring
          _ ≤ X ^ b * ((X ^ b) ^ b * ((X ^ b) ^ b) ^ b) * X ^ b :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (Nat.one_le_pow _ _ hOneLeXPow2))))
              hOneLeXPow2⟩
      eqn := rescaledEqn S
      entries2 := fun i => ⟨monic_rescale _ _ _ _,
        ⟨(natDegree_rescale_le _ _ _ _).trans ((Nat.sub_le _ _).trans ((S.entries2 i).2.1.1.trans hB)),
          small_coeff_rescaledEqn S i hX hr⟩, by rw [hRowEq]; exact (rescaledEqn_root_isSimple S i).1⟩ }
  refine ⟨S', rfl, fun i => ?_⟩
  have := (rescaledEqn_root_isSimple S i).2
  rwa [← hRowEq] at this

end ArithmeticCore.One
