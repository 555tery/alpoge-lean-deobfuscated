/- Reading edition
Relates scaled polynomial evaluation to integer coordinate polynomials after truncated
Witt substitution and factors the norm polynomial into linear forms over Witt vectors.
-/

import P.ExplicitBounds.W.WittMatrixSubstitution
import P.ExplicitBounds.W.WittIntegerUnitsAndCharacteristic

section

noncomputable section

namespace ArithBounds.IntegralCoordinateTransfer

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField

variable {p : ℕ} [Fact p.Prime]

private theorem eval_scaled_mul_inv_pow {A S σ : Type} [CommRing A] [CommRing S] (g : A →+* S)
    (Δ : A) (u : S) (hu : u * g Δ = 1) (e : ℕ) (P : MvPolynomial σ A) (hP : P.totalDegree ≤ e)
    (Y : σ → S) : u ^ e * eval₂ g Y (homogenizeAt Δ e P) = eval₂ g (fun l => u * Y l) P := by
  conv_rhs => rw [P.as_sum]
  rw [homogenizeAt, eval₂_sum, eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le ((le_totalDegree hm).trans hP)
  have huPow : u ^ r * g Δ ^ r = 1 := by rw [← mul_pow, hu, one_pow]
  have hum : (m.prod fun _ t => u ^ t) = u ^ m.sum fun _ t => t := Finset.prod_pow_eq_pow_sum _ _ _
  simp only [eval₂_monomial, map_mul, map_pow, mul_pow, Finsupp.prod_mul, hum, hr,
    Nat.add_sub_cancel_left, pow_add]
  linear_combination (g (P.coeff m) * u ^ (m.sum fun _ t => t) * m.prod fun l t => Y l ^ t) * huPow

private theorem eval_eq_coordinate_sum {A S ι : Type} [CommRing A] [CommRing S] {d k : ℕ} (θ : A)
    (Δ : ℤ) (ρ' : Fin d → MvPolynomial (ι × Fin d) ℤ) (P : MvPolynomial ι A) (g : A →+* S)
    (U : ι × Fin d → S) (u : S) (hu : u * (Δ : S) = 1) (hP : P.totalDegree ≤ k)
    (hrel : ∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom A) (ρ' b) =
      aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a)) (homogenizeAt (Δ : A) (k + 1) P)) :
    eval₂ g (fun l => u * ∑ a : Fin d, g (θ ^ (a : ℕ)) * U (l, a)) P =
      u ^ (k + 1) * ∑ b : Fin d, g (θ ^ (b : ℕ)) * aeval U (ρ' b) := by
  rw [← eval_scaled_mul_inv_pow g (Δ : A) u (by rwa [map_intCast]) (k + 1) P (hP.trans k.le_succ)]
  have h := congrArg (eval₂Hom g U) hrel
  simp only [map_sum, map_mul, eval₂Hom_C, coe_eval₂Hom, eval₂_map, aeval_def, hom_eval₂,
    MvPolynomial.algebraMap_eq, eval₂Hom_comp_C, eval₂Hom_X'] at h
  rw [← h]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 2
  exact Subsingleton.elim _ _

private theorem witt_map_algebra_endomorphism {K σ : Type} [CommRing K]
    (ψ : MvPolynomial σ K →ₐ[K] MvPolynomial σ K) :
    (WittVector.map (p := p) ψ.toRingHom).comp (WittVector.map (C : K →+* MvPolynomial σ K)) =
      WittVector.map C :=
  RingHom.ext fun x => WittVector.ext fun m => by simp

private theorem truncate_eval_of_truncate_eq {A R ι : Type} [CommRing A] [CommRing R] (n : ℕ)
    (g : A →+* WittVector p R) (φ : WittVector p R →+* WittVector p R) (hφ : φ.comp g = g)
    (x y : ι → WittVector p R)
    (hxy : ∀ l, WittVector.truncate n (φ (x l)) = WittVector.truncate n (y l))
    (P : MvPolynomial ι A) :
    WittVector.truncate n (φ (eval₂ g x P)) = WittVector.truncate n (eval₂ g y P) := by
  rw [hom_eval₂, hφ, hom_eval₂, hom_eval₂]
  exact congrArg (eval₂ _ · P) (funext hxy)

private theorem truncate_map_witt_variable (K : Type) [Field K] (ι : Type) (d n : ℕ)
    (c : Fin d → Fin d → WittVector p K) (l : ι) (q : Fin d) :
    WittVector.truncate n (WittVector.map (wittMatrixSubst p K ι d n c).toRingHom
        (wittVariables p (fun _ : ι × Fin d => n) K (l, q))) =
      WittVector.truncate n (∑ a : Fin d,
        WittVector.map (C : K →+* CoordPolynomial K (fun _ : ι × Fin d => n)) (c q a) *
          wittVariables p (fun _ : ι × Fin d => n) K (l, a)) :=
  truncate_map_ev_genericWitt (K := K) (dep := fun _ : ι × Fin d => n)
    (fun q' => ∑ a : Fin d, WittVector.map (C : K →+* CoordPolynomial K (fun _ : ι × Fin d => n)) (c q'.2 a) *
      wittVariables p (fun _ : ι × Fin d => n) K (q'.1, a)) (l, q)

private theorem coeff_eq_of_truncate_eq {R : Type} [CommRing R] {n j : ℕ} {x y : WittVector p R}
    (h : WittVector.truncate n x = WittVector.truncate n y) (hj : j < n) :
    x.coeff j = y.coeff j := by
  simpa using congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) h

theorem witt_coeff_eq_coordinate_sum {F : Type} [Field F] [NumberField F] {d : ℕ} {ι κ : Type}
    (n k : ℕ) (θ : 𝓞 F) (Δ : ℤ) (ρ' : κ × Fin d → MvPolynomial (ι × Fin d) ℤ)
    (ρ : κ → MvPolynomial ι (𝓞 F)) (p : ℕ) [Fact p.Prime]
    (σ : Fin d → (𝓞 F →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p))) (hp : ¬ (p : ℤ) ∣ Δ)
    (hIndexWeightEq : ∀ i, (ρ i).totalDegree ≤ k)
    (hrel : ∀ i, ∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom (𝓞 F)) (ρ' (i, b)) =
      aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a))
        (homogenizeAt (Δ : 𝓞 F) (k + 1) (ρ i)))
    (i : κ) (q : Fin d) (j : ℕ) (hj : j < n) :
    (WittVector.map (wittMatrixSubst p (PrimeCoordinates.PrimeFieldClosure p) ι d n
        (fun q a => Ring.inverse (Δ : WittVector p (PrimeCoordinates.PrimeFieldClosure p)) * σ q (θ ^ (a : ℕ)))).toRingHom
      (eval₂ ((WittVector.map C).comp (σ q))
        (fun l => wittVariables p (fun _ : ι × Fin d => n) (PrimeCoordinates.PrimeFieldClosure p) (l, q)) (ρ i))).coeff j =
    (∑ b : Fin d,
      WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p)
          (fun _ : ι × Fin d => n))
        (Ring.inverse (Δ : WittVector p (PrimeCoordinates.PrimeFieldClosure p)) ^ (k + 1) * σ q (θ ^ (b : ℕ))) *
      aeval (wittVariables p (fun _ : ι × Fin d => n) (PrimeCoordinates.PrimeFieldClosure p)) (ρ' (i, b))).coeff j := by
  have hunit := ArithBounds.WittRootLifting.isUnit_intCast_of_not_dvd p (PrimeCoordinates.PrimeFieldClosure p) Δ hp
  have hu : WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial
      (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι × Fin d => n))
      (Ring.inverse (Δ : WittVector p (PrimeCoordinates.PrimeFieldClosure p))) * (Δ : WittVector p _) = 1 := by
    rw [← map_intCast (WittVector.map (p := p)
      (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p)
          (fun _ : ι × Fin d => n))) Δ, ← map_mul,
      Ring.inverse_mul_cancel _ hunit, map_one]
  have hE := eval_eq_coordinate_sum θ Δ (fun b => ρ' (i, b)) (ρ i) ((WittVector.map C).comp (σ q))
    (wittVariables p (fun _ : ι × Fin d => n) (PrimeCoordinates.PrimeFieldClosure p)) _ hu (hIndexWeightEq i) (hrel i)
  simp only [RingHom.comp_apply, map_mul, map_pow, mul_assoc, ← Finset.mul_sum] at hE ⊢
  rw [← hE]
  refine coeff_eq_of_truncate_eq ?_ hj
  refine truncate_eval_of_truncate_eq n _ _ ?_ _ _ (fun l => ?_) (ρ i)
  · rw [← RingHom.comp_assoc, witt_map_algebra_endomorphism]
  · rw [truncate_map_witt_variable, Finset.mul_sum]
    simp only [map_mul, map_pow, mul_assoc]

theorem prod_linear_forms_eq_norm_polynomial {F : Type} [Field F] [NumberField F] {d : ℕ} (θ : 𝓞 F)
    (Nf : MvPolynomial (Fin d) ℤ) (p : ℕ) [Fact p.Prime]
    (σ : Fin d → (𝓞 F →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p)))
    (hEvalNorm3 : ∀ m : Fin d → ℤ, eval m Nf = Algebra.norm ℤ (∑ a : Fin d, m a • θ ^ (a : ℕ)))
    (hσ : ∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (PrimeCoordinates.PrimeFieldClosure p))) :
    ∏ i : Fin d, ∑ a : Fin d, C (σ i (θ ^ (a : ℕ))) * X a = map (Int.castRingHom _) Nf := by
  have := ArithBounds.WittRootLifting.wittVector_charZero p (PrimeCoordinates.PrimeFieldClosure p)
  refine funext_set (fun _ => Set.range ((↑) : ℤ → WittVector p (PrimeCoordinates.PrimeFieldClosure p)))
    (fun _ => Set.infinite_range_of_injective Int.cast_injective) fun x hx => ?_
  choose m hm using fun a => hx a (Set.mem_univ a)
  obtain rfl : x = fun a => (m a : WittVector p (PrimeCoordinates.PrimeFieldClosure p)) := funext fun a => (hm a).symm
  have h := hσ (∑ a : Fin d, m a • θ ^ (a : ℕ))
  rw [← hEvalNorm3] at h
  simp only [map_sum, zsmul_eq_mul, map_mul, map_intCast] at h
  simp only [map_prod, map_sum, map_mul, eval_C, eval_X, eval_map]
  refine (?_ : _ = ((eval m Nf : ℤ) : WittVector p (PrimeCoordinates.PrimeFieldClosure p))).trans
    (hom_eval₂ Nf (RingHom.id ℤ) (Int.castRingHom (WittVector p (PrimeCoordinates.PrimeFieldClosure p))) m)
  rw [← h]
  simp only [mul_comm]

end ArithBounds.IntegralCoordinateTransfer
