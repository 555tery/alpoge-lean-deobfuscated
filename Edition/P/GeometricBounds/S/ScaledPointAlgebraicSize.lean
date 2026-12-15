/- Reading edition
Tracks algebraic size of weighted powers, products, inverses and rescaled coordinates of a
weighted point, showing they stay bounded by iterates of a growth function.
-/

import P.GeometricBounds.C.ConeHeightDescentRequirements
import P.GeometricBounds.S.SpecializedFrameHeightsAndDiscriminants
import P.Vojta.B.BoundedIntegerPolynomialClosure

noncomputable section

namespace ArithmeticCore.MilnorWood2.Cone.ScaledPointSizeBounds
open MvPolynomial ArithmeticCore.V.Vojta

variable {n : ℕ}

private abbrev toIndependentParameterField7 (X : DifferentialField n) : IndependentParameterField := ⟨X.K, Fin n, X.τ, X.basis.1⟩

private theorem bounded_mono212 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P := (polynomial_bound_properties2 σ σ g g' P P).1 h hP

private theorem bounded_one {σ : Type} (g : ℕ) : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  have := (polynomial_bound_properties2 σ σ g g 1 1).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  simpa using this

private theorem bounded_X {σ : Type} (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) :=
  (polynomial_bound_properties2 σ σ 1 1 (X i) (X i)).2.2.1 i

private theorem bounded_zero {σ : Type} (g : ℕ) : Bounded2 g (0 : MvPolynomial σ ℤ) :=
  (polynomial_bound_properties2 σ σ g g 0 0).2.1

private theorem bounded_mul60 {σ : Type} {g g' : ℕ} {P R : MvPolynomial σ ℤ} (hP : Bounded2 g P)
    (hR : Bounded2 g' R) : Bounded2 (g + g') (P * R) :=
  (polynomial_bound_properties2 σ σ g g' P R).2.2.2.2.2.2.1 hP hR

private theorem bounded_pow {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) (k : ℕ) :
    Bounded2 (k * g) (P ^ k) :=
  (polynomial_bound_properties2 σ σ g g P P).2.2.2.2.2.2.2.1 hP k

private theorem bounded_X_pow {σ : Type} (i : σ) (k : ℕ) : Bounded2 k (X i ^ k : MvPolynomial σ ℤ) := by
  simpa using bounded_pow (bounded_X i) k

private theorem bounded_aeval {σ τ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P)
    (f : σ → MvPolynomial τ ℤ) (hf : ∀ i, Bounded2 g' (f i)) : Bounded2 (g + g * g') (aeval f P) :=
  (polynomial_bound_properties2 σ τ g g' P P).2.2.2.2.2.2.2.2.2.2.2.1 hP f hf

private theorem alg_of_size_mono2 {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K} (h : g ≤ g')
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, hB, hz⟩ := hx
  exact ⟨H, hH, bounded_mono212 h hB, hz⟩

private theorem alg_of_size_aeval3 {G : ℕ → ℕ} (hSize2 : Size2.BoxEstimates G) {X : DifferentialField n} {ι : Type} {g : ℕ}
    (w : ι → X.K) (hw : ∀ l, AlgOfSize2 g X.τ (w l)) {P : MvPolynomial ι ℤ} (hP : Bounded2 g P) :
    AlgOfSize2 (G g) X.τ (aeval w P) :=
  (hSize2.2.1 (toIndependentParameterField7 X) g ι).1 w (aeval w P) hw ⟨P, 1, hP,
      bounded_one g, by simp, by rw [map_one]; exact one_mul (aeval w P : X.K)⟩

private theorem alg_of_size_inv {G : ℕ → ℕ} (hSize2 : Size2.BoxEstimates G) {X : DifferentialField n} {g : ℕ} {a : X.K}
    (ha : AlgOfSize2 g X.τ a) : AlgOfSize2 (G g) X.τ a⁻¹ :=
  (hSize2.1 (toIndependentParameterField7 X) g a a ha ha).2.2.2.1

private theorem pow_eq_aeval_ite (Q : System) {K : Type} [Field K] (x : Fin Q.N → K) (p : Fin Q.N) :
    Q.pow x p = aeval x (if 0 < Q.wt p then (X p ^ (Q.W / (Q.wt p).toNat) : MvPolynomial (Fin Q.N) ℤ) else 0) := by
  unfold System.pow; split_ifs <;> simp

theorem alg_of_size_system_pow {G : ℕ → ℕ} (hSize2 : Size2.BoxEstimates G) {Q : System} {X : DifferentialField n}
    {x : Fin Q.N → X.K} {s : ℕ} (hW : Q.W ≤ s) (hx : ∀ p, AlgOfSize2 s X.τ (x p)) (p : Fin Q.N) :
    AlgOfSize2 (G s) X.τ (Q.pow x p) := by
  rw [pow_eq_aeval_ite]
  refine alg_of_size_aeval3 hSize2 x hx ?_
  split_ifs
  · exact bounded_mono212 ((Nat.div_le_self _ _).trans hW) (bounded_X_pow p _)
  · exact bounded_zero s

theorem alg_of_size_pow_mul_pow {G : ℕ → ℕ} (hSize2 : Size2.BoxEstimates G) {Q : System} {X : DifferentialField n}
    {x : Fin Q.N → X.K} {a : X.K} {s : ℕ} (hW : Q.W ≤ s) (hx : ∀ p, AlgOfSize2 s X.τ (x p))
    (ha : AlgOfSize2 s X.τ a) (p : Fin Q.N) (e : ℕ) :
    AlgOfSize2 (G (s + Q.W + e)) X.τ (Q.pow x p * a ^ e) := by
  let w : Option (Fin Q.N) → X.K := fun o => o.elim a x
  have hw : ∀ l, AlgOfSize2 (s + Q.W + e) X.τ (w l) := by
    rintro (_ | q)
    · exact alg_of_size_mono2 (by omega) ha
    · exact alg_of_size_mono2 (by omega) (hx q)
  have key : Q.pow x p * a ^ e = aeval w ((if 0 < Q.wt p then
      (MvPolynomial.X (some p) ^ (Q.W / (Q.wt p).toNat) : MvPolynomial (Option (Fin Q.N)) ℤ) else 0) *
      MvPolynomial.X none ^ e) := by
    unfold System.pow; split_ifs <;> simp [w]
  rw [key]
  refine alg_of_size_aeval3 hSize2 w hw (bounded_mono212 ?_ (bounded_mul60 (g := Q.W) ?_ (bounded_X_pow none e)))
  · omega
  · split_ifs
    · exact bounded_mono212 (Nat.div_le_self _ _) (bounded_X_pow _ _)
    · exact bounded_zero _

private theorem natAbs_wt_le_W {Q : System} (hL : Q.BoxEstimates) (p : Fin Q.N) : (Q.wt p).natAbs ≤ Q.W := by
  by_cases h : Q.wt p = 0
  · simp [h]
  · have hd := hL.weights.2.1 p h
    exact Nat.le_of_dvd hL.weights.1 (Int.natAbs_dvd_natAbs.2 hd |>.trans (by simp))

private def scaledMonomial (Q : System) (p : Fin Q.N) : MvPolynomial (Fin Q.N ⊕ Bool) ℤ :=
  MvPolynomial.X (Sum.inl p) * if 0 ≤ Q.wt p then MvPolynomial.X (Sum.inr false) ^ (Q.wt p).toNat
    else MvPolynomial.X (Sum.inr true) ^ (-Q.wt p).toNat

private theorem aeval_scaledMonomial (Q : System) {K : Type} [Field K] (z : Fin Q.N → K) (a : K) (p : Fin Q.N) :
    aeval (Sum.elim z fun b => if b then a else a⁻¹) (scaledMonomial Q p) = Q.scale_transfer_props a⁻¹ z p := by
  unfold scaledMonomial System.scale_transfer_props
  split_ifs with h
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le h
    simp [hk, mul_comm]
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -Q.wt p by omega)
    have hw : Q.wt p = -(k : ℤ) := by omega
    simp [hw, mul_comm]

private theorem bounded_scaledMonomial {Q : System} (hL : Q.BoxEstimates) {s : ℕ} (hW : Q.W ≤ s) (p : Fin Q.N) :
    Bounded2 (1 + s) (scaledMonomial Q p) := by
  have hp := natAbs_wt_le_W hL p
  unfold scaledMonomial
  refine bounded_mul60 (bounded_X _) ?_
  split_ifs
  · exact bounded_mono212 (by omega) (bounded_X_pow _ _)
  · exact bounded_mono212 (by omega) (bounded_X_pow _ _)

theorem alg_of_size_scaled_point {G : ℕ → ℕ} (hG : Good G) (hSize2 : Size2.BoxEstimates G) {Q : System} {X : DifferentialField n}
    {z : Fin Q.N → X.K} {a : X.K} {s : ℕ} (hL : Q.BoxEstimates) (hQ : Q.Size2 s) (hz : ∀ p, AlgOfSize2 s X.τ (z p))
    (ha : AlgOfSize2 s X.τ a) :
    (∀ p, AlgOfSize2 (G^[4] s) X.τ (Q.scale_transfer_props a⁻¹ z p)) ∧
      ∀ S l, AlgOfSize2 (G^[4] s) X.τ (aeval (Q.scale_transfer_props a⁻¹ z) (Q.δ S l))⁻¹ := by
  have hGrowthLe3 : ∀ b, b + 2 ≤ G b := fun b =>
    le_trans (Nat.le_self_pow (by omega) _) (hG.2 b)
  have hsG : s + 2 ≤ G s := hGrowthLe3 s
  have hW : Q.W ≤ s := by have := hQ.1; omega
  let w : Fin Q.N ⊕ Bool → X.K := Sum.elim z fun b => if b then a else a⁻¹
  have hw : ∀ l, AlgOfSize2 (G s) X.τ (w l) := by
    rintro (q | _ | _)
    · exact alg_of_size_mono2 (by omega) (hz q)
    · exact alg_of_size_inv hSize2 ha
    · exact alg_of_size_mono2 (by omega) ha
  have hInd2 : ∀ b, b ≤ G b := fun b => by have := hGrowthLe3 b; omega
  have hThreeLtFour : G^[3] s ≤ G^[4] s := by
    rw [Function.iterate_succ_apply']; exact hInd2 _
  have hTwentyFour : G^[2] s ≤ G^[4] s := by
    refine le_trans ?_ hThreeLtFour; rw [Function.iterate_succ_apply' G 2]; exact hInd2 _
  have hScale9 : ∀ p, AlgOfSize2 (G^[2] s) X.τ (Q.scale_transfer_props a⁻¹ z p) := fun p => by
    rw [← aeval_scaledMonomial]
    exact alg_of_size_aeval3 hSize2 w hw (bounded_mono212 (by omega) (bounded_scaledMonomial hL hW p))
  refine ⟨fun p => alg_of_size_mono2 hTwentyFour (hScale9 p), fun S l => ?_⟩
  have hB : Bounded2 (s + s * (1 + s)) (aeval (scaledMonomial Q) (Q.δ S l)) :=
    bounded_aeval ((hQ.2 l).2 S).2 _ (bounded_scaledMonomial hL hW)
  have hle : s + s * (1 + s) ≤ G s := by
    have h1 : (s + 2) ^ 2 ≤ (s + 2) ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 := hG.2 s
    nlinarith
  have hVal2 : aeval (Q.scale_transfer_props a⁻¹ z) (Q.δ S l) = aeval w (aeval (scaledMonomial Q) (Q.δ S l)) := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    rw [show (fun i => aeval w (scaledMonomial Q i)) = Q.scale_transfer_props a⁻¹ z from funext (aeval_scaledMonomial Q z a)]
  rw [hVal2]
  exact alg_of_size_mono2 hThreeLtFour (alg_of_size_inv hSize2 (alg_of_size_aeval3 hSize2 w hw (bounded_mono212 hle hB)))

end ArithmeticCore.MilnorWood2.Cone.ScaledPointSizeBounds
