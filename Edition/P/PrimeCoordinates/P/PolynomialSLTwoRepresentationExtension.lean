/- Reading edition
Extends SL2 representations with polynomial unipotent families over an infinite field to
field extensions by transferring polynomial identities for unipotent, Weyl and torus
elements.
-/

module
public import P.PrimeCoordinates.S.SL2PresentationByUnipotents
public import P.PrimeCoordinates.T.TensorSeparationAndGenericParameters

@[expose] public section

open scoped TensorProduct BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.RegularElements
open Matrix
variable {K : Type} [Field K] {A : Type} [Ring A] [Algebra K A]
variable {P R : Type} [CommRing P] [Algebra K P] [CommRing R] [Algebra K R]

def unitsPush (A : Type) [Ring A] [Algebra K A] (φ : P →ₐ[K] R) : (P ⊗[K] A)ˣ →* (R ⊗[K] A)ˣ :=
  Units.map (push A φ : P ⊗[K] A →* R ⊗[K] A)

def const (R : Type) [CommRing R] [Algebra K R] : Aˣ →* (R ⊗[K] A)ˣ :=
  Units.map ((Algebra.TensorProduct.includeRight : A →ₐ[K] R ⊗[K] A) : A →* R ⊗[K] A)

@[simp] theorem unitsPush_val (φ : P →ₐ[K] R) (z : (P ⊗[K] A)ˣ) : (unitsPush A φ z).1 = push A φ z.1 := rfl
@[simp] theorem const_val (a : Aˣ) : (const (K := K) R a).1 = (1 : R) ⊗ₜ a.1 := rfl

theorem SeparatedByPoints.units_ext (hP : SeparatedByPoints K P) {z z' : (P ⊗[K] A)ˣ}
    (h : ∀ φ : P →ₐ[K] K, unitsPush A φ z = unitsPush A φ z') : z = z' :=
  Units.ext (hP.ext fun φ => by rw [← unitsPush_val, ← unitsPush_val, h φ])

private theorem transfer [Infinite K]
    (f g : ∀ (R : Type) [CommRing R] [Algebra K R], Rˣ → Rˣ → R → R → R ⊗[K] A)
    (hf : ∀ (R : Type) [CommRing R] [Algebra K R] (φ : GeneralPosition2 K →ₐ[K] R) s t a b,
      push A φ (f (GeneralPosition2 K) s t a b) =
        f R (Units.map (φ : GeneralPosition2 K →* R) s) (Units.map (φ : GeneralPosition2 K →* R) t) (φ a) (φ b))
    (hg : ∀ (R : Type) [CommRing R] [Algebra K R] (φ : GeneralPosition2 K →ₐ[K] R) s t a b,
      push A φ (g (GeneralPosition2 K) s t a b) =
        g R (Units.map (φ : GeneralPosition2 K →* R) s) (Units.map (φ : GeneralPosition2 K →* R) t) (φ a) (φ b))
    (hK : ∀ s t a b, f K s t a b = g K s t a b) (R : Type) [CommRing R] [Algebra K R]
    (s t : Rˣ) (a b : R) :
    f R s t a b = g R s t a b := by
  obtain ⟨φ, s', t', a', b', rfl, rfl, rfl, rfl⟩ := exists_limit_of_approx (K := K) s t a b
  rw [← hf, ← hg]
  exact congrArg _ (separatedByPoints_generic.ext fun ψ => by rw [hf, hg, hK])

structure PolynomialOneParamFamily (K A : Type) [Field K] [Ring A] [Algebra K A] where
  N : ℕ
  U : ℕ → A
  e : K → Aˣ
  exp_add2 : ∀ a b, e (a + b) = e a * e b
  eEq : ∀ a, (e a).1 = ∑ l ∈ Finset.range N, a ^ l • U l

namespace PolynomialOneParamFamily
variable (p : PolynomialOneParamFamily K A)

def tensorEval (α : R) : R ⊗[K] A := ∑ l ∈ Finset.range p.N, (α ^ l) ⊗ₜ p.U l

theorem push_tensorEval (φ : P →ₐ[K] R) (α : P) : push A φ (p.tensorEval α) = p.tensorEval (φ α) := by
  simp [tensorEval, map_sum]

theorem tensorEval_algebraMap (a : K) : (p.tensorEval (algebraMap K R a) : R ⊗[K] A) = 1 ⊗ₜ (p.e a).1 := by
  rw [tensorEval, p.eEq, TensorProduct.tmul_sum]
  exact Finset.sum_congr rfl fun l _ => by
    rw [← map_pow, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]

theorem tensorEval_base (a : K) : (p.tensorEval a : K ⊗[K] A) = 1 ⊗ₜ (p.e a).1 := p.tensorEval_algebraMap (R := K) a

private theorem e_zero : p.e 0 = 1 := by simpa using p.exp_add2 0 0

theorem tensorEval_zero : (p.tensorEval (0 : R) : R ⊗[K] A) = 1 := by
  rw [← map_zero (algebraMap K R), tensorEval_algebraMap, e_zero]
  rfl

theorem tensorEval_add [Infinite K] (a b : R) : (p.tensorEval (a + b) : R ⊗[K] A) = p.tensorEval a * p.tensorEval b :=
  transfer (fun _ _ _ _ _ a b => p.tensorEval (a + b)) (fun _ _ _ _ _ a b => p.tensorEval a * p.tensorEval b)
    (fun _ _ _ φ _ _ a b => by rw [push_tensorEval, map_add])
    (fun _ _ _ φ _ _ a b => by rw [map_mul, push_tensorEval, push_tensorEval])
    (fun _ _ a b => by
      rw [tensorEval_base, tensorEval_base, tensorEval_base, p.exp_add2, Units.val_mul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul])
    R 1 1 a b

def scaleParameter [Infinite K] (α : R) : (R ⊗[K] A)ˣ :=
  ⟨p.tensorEval α, p.tensorEval (-α), by rw [← p.tensorEval_add, add_neg_cancel, p.tensorEval_zero],
    by rw [← p.tensorEval_add, neg_add_cancel, p.tensorEval_zero]⟩

variable [Infinite K]
@[simp] theorem scaleParameter_val (α : R) : (p.scaleParameter α).1 = p.tensorEval α := rfl
theorem scale_parameter_add (a b : R) : p.scaleParameter (a + b) = p.scaleParameter a * p.scaleParameter b := Units.ext (p.tensorEval_add a b)
theorem unitsPush_scaleParameter (φ : P →ₐ[K] R) (α : P) : unitsPush A φ (p.scaleParameter α) = p.scaleParameter (φ α) :=
  Units.ext (by rw [unitsPush_val, scaleParameter_val, scaleParameter_val, push_tensorEval])
theorem scaleParameter_algebraMap (a : K) : p.scaleParameter (algebraMap K R a) = const R (p.e a) :=
  Units.ext (by rw [scaleParameter_val, const_val, tensorEval_algebraMap])
theorem scaleParameter_base (a : K) : p.scaleParameter a = const K (p.e a) :=
  Units.ext (by rw [scaleParameter_val, const_val, tensorEval_base])
end PolynomialOneParamFamily

def weylWord {G : Type} [Group G] (u v : R → G) (t : Rˣ) : G := u t * v (-(t⁻¹ : Rˣ)) * u t

theorem weylElement_eq_weylWord {F G : Type} [Field F] [Group G] (u v : F → G) (t : Fˣ) :
    weylElement u v t = weylWord u v t := by
  simp [weylElement, weylWord]

theorem sl2_ext_of_matrix {g h : SpecialLinearGroup (Fin 2) R} (e : (g : Matrix (Fin 2) (Fin 2) R) = h) :
    g = h := Subtype.ext e
theorem lowerUnipotent_coe (a : R) : (lowerUnipotent a : Matrix (Fin 2) (Fin 2) R) = !![1, 0; a, 1] := rfl
theorem upperUnipotent_coe (a : R) : (upperUnipotent a : Matrix (Fin 2) (Fin 2) R) = !![1, a; 0, 1] := rfl
theorem diagonalTorus_coe (t : Rˣ) :
    (diagonalTorus t : Matrix (Fin 2) (Fin 2) R) = !![((t⁻¹ : Rˣ) : R), 0; 0, (t : R)] := rfl

private theorem sl_two_mul_apply (g k : SpecialLinearGroup (Fin 2) R) (i j : Fin 2) :
    ((g * k : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) i j =
      (g : Matrix (Fin 2) (Fin 2) R) i 0 * (k : Matrix (Fin 2) (Fin 2) R) 0 j +
        (g : Matrix (Fin 2) (Fin 2) R) i 1 * (k : Matrix (Fin 2) (Fin 2) R) 1 j := by
  change (g.1 * k.1) i j = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

theorem lowerUnipotent_add (a b : R) : lowerUnipotent (a + b) = lowerUnipotent a * lowerUnipotent b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl_two_mul_apply, lowerUnipotent_coe]

theorem upperUnipotent_add (a b : R) : upperUnipotent (a + b) = upperUnipotent a * upperUnipotent b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl_two_mul_apply, upperUnipotent_coe, add_comm]

theorem map_lowerUnipotent (f : P →+* R) (a : P) : SpecialLinearGroup.map f (lowerUnipotent a) = lowerUnipotent (f a) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lowerUnipotent_coe, SpecialLinearGroup.map_apply_coe]

theorem map_upperUnipotent (f : P →+* R) (a : P) : SpecialLinearGroup.map f (upperUnipotent a) = upperUnipotent (f a) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upperUnipotent_coe, SpecialLinearGroup.map_apply_coe]

theorem weylWord_coe (t : Rˣ) :
    ((weylWord lowerUnipotent upperUnipotent t : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
      !![0, -((t⁻¹ : Rˣ) : R); (t : R), 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [weylWord, sl_two_mul_apply, lowerUnipotent_coe, upperUnipotent_coe]

theorem weylWord_mul_lowerUnipotent (t : Rˣ) (a : R) :
    weylWord lowerUnipotent upperUnipotent t * lowerUnipotent a = upperUnipotent (-a * (t⁻¹ : Rˣ) ^ 2) * weylWord lowerUnipotent upperUnipotent t := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl_two_mul_apply, weylWord_coe, lowerUnipotent_coe, upperUnipotent_coe]
  linear_combination (-((t⁻¹ : Rˣ) * a)) * t.inv_mul

theorem weylWord_mul_upperUnipotent (t : Rˣ) (b : R) :
    weylWord lowerUnipotent upperUnipotent t * upperUnipotent b = lowerUnipotent (-(t ^ 2 * b)) * weylWord lowerUnipotent upperUnipotent t := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl_two_mul_apply, weylWord_coe, lowerUnipotent_coe, upperUnipotent_coe]
  linear_combination (-((t : R) * b)) * t.mul_inv

theorem weylWord_mul_inv_eq_torus (t : Rˣ) : weylWord lowerUnipotent upperUnipotent t * (weylWord lowerUnipotent upperUnipotent 1)⁻¹ = diagonalTorus t := by
  rw [mul_inv_eq_iff_eq_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl_two_mul_apply, weylWord_coe, diagonalTorus_coe]

theorem diagonalTorus_mul (s t : Rˣ) : diagonalTorus (s * t) = diagonalTorus s * diagonalTorus t := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl_two_mul_apply, diagonalTorus_coe, mul_comm]

structure DegreeCompatible (K A : Type) [Field K] [Ring A] [Algebra K A] where
  ρ : SpecialLinearGroup (Fin 2) K →* Aˣ
  u : PolynomialOneParamFamily K A
  v : PolynomialOneParamFamily K A
  lowerAction : ∀ a, u.e a = ρ (lowerUnipotent a)
  e_eq : ∀ a, v.e a = ρ (upperUnipotent a)

namespace DegreeCompatible
variable [Infinite K] (r : DegreeCompatible K A)

def n₀ (t : Rˣ) : (R ⊗[K] A)ˣ := weylWord r.u.scaleParameter r.v.scaleParameter t

theorem unitsPush_weylUnit (φ : P →ₐ[K] R) (t : Pˣ) :
    unitsPush A φ (r.n₀ t) = r.n₀ (Units.map (φ : P →* R) t) := by
  simp [n₀, weylWord, PolynomialOneParamFamily.unitsPush_scaleParameter, Units.coe_map_inv]

theorem weylUnit_base (t : Kˣ) : r.n₀ t = const K (r.ρ (weylWord lowerUnipotent upperUnipotent t)) := by
  simp only [n₀, weylWord, PolynomialOneParamFamily.scaleParameter_base, r.lowerAction, r.e_eq, map_mul]

theorem weylUnit_mul_lower (t : Rˣ) (a : R) : r.n₀ t * r.u.scaleParameter a = r.v.scaleParameter (-a * (t⁻¹ : Rˣ) ^ 2) * r.n₀ t :=
  Units.ext <| transfer (fun _ _ _ _ t a _ => (r.n₀ t * r.u.scaleParameter a).1)
    (fun R _ _ _ t a _ => (r.v.scaleParameter (-a * (t⁻¹ : Rˣ) ^ 2) * r.n₀ t).1)
    (fun _ _ _ φ _ t a _ => by rw [← unitsPush_val, map_mul, r.unitsPush_weylUnit, r.u.unitsPush_scaleParameter])
    (fun _ _ _ φ _ t a _ => by
      rw [← unitsPush_val, map_mul, r.unitsPush_weylUnit, r.v.unitsPush_scaleParameter]
      simp)
    (fun _ t a _ => by
      rw [r.weylUnit_base, r.u.scaleParameter_base, r.v.scaleParameter_base, r.lowerAction, r.e_eq]
      simp only [← map_mul, weylWord_mul_lowerUnipotent])
    R 1 t a 0

theorem weylUnit_mul_upper (t : Rˣ) (b : R) : r.n₀ t * r.v.scaleParameter b = r.u.scaleParameter (-(t ^ 2 * b)) * r.n₀ t :=
  Units.ext <| transfer (fun _ _ _ _ t b _ => (r.n₀ t * r.v.scaleParameter b).1)
    (fun _ _ _ _ t b _ => (r.u.scaleParameter (-(t ^ 2 * b)) * r.n₀ t).1)
    (fun _ _ _ φ _ t b _ => by rw [← unitsPush_val, map_mul, r.unitsPush_weylUnit, r.v.unitsPush_scaleParameter])
    (fun _ _ _ φ _ t b _ => by
      rw [← unitsPush_val, map_mul, r.unitsPush_weylUnit, r.u.unitsPush_scaleParameter]
      simp)
    (fun _ t b _ => by
      rw [r.weylUnit_base, r.u.scaleParameter_base, r.v.scaleParameter_base, r.lowerAction, r.e_eq]
      simp only [← map_mul, weylWord_mul_upperUnipotent])
    R 1 t b 0

def h₀ (t : Rˣ) : (R ⊗[K] A)ˣ := r.n₀ t * (r.n₀ 1)⁻¹

theorem unitsPush_torusUnit (φ : P →ₐ[K] R) (t : Pˣ) :
    unitsPush A φ (r.h₀ t) = r.h₀ (Units.map (φ : P →* R) t) := by
  simp [h₀, unitsPush_weylUnit]

theorem torusUnit_base (t : Kˣ) : r.h₀ t = const K (r.ρ (diagonalTorus t)) := by
  simp only [h₀, weylUnit_base, ← map_inv, ← map_mul, weylWord_mul_inv_eq_torus]

theorem torusUnit_mul (s t : Rˣ) : r.h₀ (s * t) = r.h₀ s * r.h₀ t :=
  Units.ext <| transfer (fun _ _ _ s t _ _ => (r.h₀ (s * t)).1)
    (fun _ _ _ s t _ _ => (r.h₀ s * r.h₀ t).1)
    (fun _ _ _ φ s t _ _ => by rw [← unitsPush_val, r.unitsPush_torusUnit, map_mul])
    (fun _ _ _ φ s t _ _ => by rw [← unitsPush_val, map_mul, r.unitsPush_torusUnit, r.unitsPush_torusUnit])
    (fun s t _ _ => by rw [torusUnit_base, torusUnit_base, torusUnit_base, diagonalTorus_mul, map_mul, map_mul])
    R s t 0 0

theorem torusUnit_val_of_weights (I : Finset ℤ) (w : ℤ → ℤ) (π : ℤ → A)
    (h : ∀ t : Kˣ, (r.ρ (diagonalTorus t)).1 = ∑ i ∈ I, (t : K) ^ w i • π i) (t : Rˣ) :
    (r.h₀ t).1 = ∑ i ∈ I, ((t ^ w i : Rˣ) : R) ⊗ₜ π i :=
  transfer (fun _ _ _ _ t _ _ => (r.h₀ t).1)
    (fun R _ _ _ t _ _ => ∑ i ∈ I, ((t ^ w i : Rˣ) : R) ⊗ₜ π i)
    (fun _ _ _ φ _ t _ _ => by rw [← unitsPush_val, r.unitsPush_torusUnit])
    (fun _ _ _ φ _ t _ _ => by
      simp only [map_sum, push_tmul, ← map_zpow, Units.coe_map, MonoidHom.coe_coe])
    (fun _ t _ _ => by
      rw [torusUnit_base, const_val, h t, TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← TensorProduct.smul_tmul, smul_eq_mul, mul_one, Units.val_zpow_eq_zpow_val])
    R 1 t 0 0

theorem exists_graded_extension_with_bounds (F : Type) [Field F] [Algebra K F] :
    ∃ ϱ : SpecialLinearGroup (Fin 2) F →* (F ⊗[K] A)ˣ, (∀ a, ϱ (lowerUnipotent a) = r.u.scaleParameter a) ∧
      (∀ b, ϱ (upperUnipotent b) = r.v.scaleParameter b) ∧ (∀ t, ϱ (diagonalTorus t) = r.h₀ t) ∧
      ∀ g, ϱ (SpecialLinearGroup.map (algebraMap K F) g) = const F (r.ρ g) := by
  have hw : ∀ t : Fˣ, weylElement r.u.scaleParameter r.v.scaleParameter (t : F) = r.n₀ t := fun t => weylElement_eq_weylWord _ _ t
  obtain ⟨ϱ, hl, hu⟩ := exists_hom_of_unipotent_relations (F := F) r.u.scaleParameter r.v.scaleParameter r.u.scale_parameter_add r.v.scale_parameter_add
    (fun t ht a => by
      rw [← Units.val_mk0 ht, hw, r.weylUnit_mul_lower]
      simp [div_eq_mul_inv])
    (fun t ht b => by rw [← Units.val_mk0 ht, hw, r.weylUnit_mul_upper])
    (fun s hs t ht => by
      rw [← Units.val_mk0 hs, ← Units.val_mk0 ht, ← Units.val_one, ← Units.val_mul]
      simp only [hw]
      exact (r.torusUnit_mul _ _).symm)
  have hd : ∀ t, ϱ (diagonalTorus t) = r.h₀ t := fun t => by
    simp [← weylWord_mul_inv_eq_torus, weylWord, hl, hu, h₀, n₀]
  refine ⟨ϱ, hl, hu, hd, fun g => DFunLike.congr_fun
    (MonoidHom.eq_of_eqOn_dense (closure_unipotents_eq_top (A := K))
      (f := ϱ.comp (SpecialLinearGroup.map (algebraMap K F))) (g := (const F).comp r.ρ) ?_) g⟩
  rintro _ (⟨a, rfl⟩ | ⟨b, rfl⟩)
  · simp [map_lowerUnipotent, hl, r.u.scaleParameter_algebraMap, r.lowerAction]
  · simp [map_upperUnipotent, hu, r.v.scaleParameter_algebraMap, r.e_eq]
end DegreeCompatible
end AuxiliaryTheory.PrimeCoordinates.RegularElements
