/- Reading edition
Extends polynomial one-parameter unipotent families to units over base-changed algebras,
verifies SL2 Weyl and torus relations generically, and assembles a homomorphism from
SL2(F) extending the given representation.
-/

module

public import P.PrimeCoordinates.S.SpecialLinearTwoGeneratorsAndRelations
public import P.PrimeCoordinates.G.GenericPointSeparation

@[expose] public section

open scoped TensorProduct BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.GenericSL2Extension
open Matrix
variable {K : Type} [Field K] {A : Type} [Ring A] [Algebra K A]
variable {P R : Type} [CommRing P] [Algebra K P] [CommRing R] [Algebra K R]

def unitsPush (A : Type) [Ring A] [Algebra K A] (φ : P →ₐ[K] R) : (P ⊗[K] A)ˣ →* (R ⊗[K] A)ˣ :=
  Units.map (push A φ : P ⊗[K] A →* R ⊗[K] A)

def const (R : Type) [CommRing R] [Algebra K R] : Aˣ →* (R ⊗[K] A)ˣ :=
  Units.map ((Algebra.TensorProduct.includeRight : A →ₐ[K] R ⊗[K] A) : A →* R ⊗[K] A)

@[simp] theorem unitsPush_val (φ : P →ₐ[K] R) (z : (P ⊗[K] A)ˣ) : (unitsPush A φ z).1 = push A φ z.1 := rfl
@[simp] theorem const_val (a : Aˣ) : (const (K := K) R a).1 = (1 : R) ⊗ₜ a.1 := rfl

theorem SeparatedByPoints.units_ext (hP : SeparatedByPoints K P) {z z' : (P ⊗[K] A)ˣ} (h : ∀ φ : P →ₐ[K] K, unitsPush A φ z = unitsPush A φ z') : z = z' :=
  Units.ext (hP.ext fun φ => congrArg Units.val (h φ))

structure PolynomialOneParamFamily (K A : Type) [Field K] [Ring A] [Algebra K A] where
  N : ℕ
  U : ℕ → A
  e : K → Aˣ
  map_add_eq_mul2 : ∀ a b, e (a + b) = e a * e b
  evalExpand : ∀ a, (e a).1 = ∑ l ∈ Finset.range N, a ^ l • U l

namespace PolynomialOneParamFamily
variable (p : PolynomialOneParamFamily K A)

def tensorEval (α : R) : R ⊗[K] A := ∑ l ∈ Finset.range p.N, (α ^ l) ⊗ₜ p.U l

theorem push_tensorEval (φ : P →ₐ[K] R) (α : P) : push A φ (p.tensorEval α) = p.tensorEval (φ α) := by
  simp [tensorEval, map_sum]

theorem tensorEval_algebraMap (a : K) : (p.tensorEval (algebraMap K R a) : R ⊗[K] A) = 1 ⊗ₜ (p.e a).1 := by
  rw [p.evalExpand, TensorProduct.tmul_sum, tensorEval]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← TensorProduct.smul_tmul, ← map_pow, Algebra.algebraMap_eq_smul_one]

theorem tensorEval_base (a : K) : (p.tensorEval a : K ⊗[K] A) = 1 ⊗ₜ (p.e a).1 := p.tensorEval_algebraMap a

theorem tensorEval_zero : (p.tensorEval (0 : R) : R ⊗[K] A) = 1 := by
  have h : p.e 0 = 1 := by simpa using p.map_add_eq_mul2 0 0
  have := p.tensorEval_algebraMap (R := R) 0
  rwa [map_zero, h] at this

theorem tensorEval_add [Infinite K] (a b : R) : (p.tensorEval (a + b) : R ⊗[K] A) = p.tensorEval a * p.tensorEval b := by
  obtain ⟨φ, -, -, a', b', -, -, rfl, rfl⟩ := exists_specialization_two_units_two_elements (K := K) 1 1 a b
  have : (p.tensorEval (a' + b') : FourVariableLocalization K ⊗[K] A) = p.tensorEval a' * p.tensorEval b' := separatedByPoints_generic.ext fun ψ => by
    simp [push_tensorEval, tensorEval_base, p.map_add_eq_mul2]
  simpa [push_tensorEval] using congrArg (push A φ) this

def scaleParameter [Infinite K] (α : R) : (R ⊗[K] A)ˣ :=
  ⟨p.tensorEval α, p.tensorEval (-α), by rw [← tensorEval_add, add_neg_cancel, tensorEval_zero], by rw [← tensorEval_add, neg_add_cancel, tensorEval_zero]⟩

variable [Infinite K]
@[simp] theorem scaleParameter_val (α : R) : (p.scaleParameter α).1 = p.tensorEval α := rfl
theorem scale_parameter_add (a b : R) : p.scaleParameter (a + b) = p.scaleParameter a * p.scaleParameter b := Units.ext (p.tensorEval_add a b)
theorem unitsPush_scaleParameter (φ : P →ₐ[K] R) (α : P) : unitsPush A φ (p.scaleParameter α) = p.scaleParameter (φ α) := Units.ext (p.push_tensorEval φ α)
theorem scaleParameter_algebraMap (a : K) : p.scaleParameter (algebraMap K R a) = const R (p.e a) := Units.ext (p.tensorEval_algebraMap a)
theorem scaleParameter_base (a : K) : p.scaleParameter a = const K (p.e a) := p.scaleParameter_algebraMap a
end PolynomialOneParamFamily

def weylWord {G : Type} [Group G] (u v : R → G) (t : Rˣ) : G := u t * v (-(t⁻¹ : Rˣ)) * u t

theorem weylElement_eq_weylWord {F G : Type} [Field F] [Group G] (u v : F → G) (t : Fˣ) : weylElement u v t = weylWord u v t := by
  simp [weylElement, weylWord]

theorem sl2_ext_of_matrix {g h : SpecialLinearGroup (Fin 2) R} (e : (g : Matrix (Fin 2) (Fin 2) R) = h) : g = h :=
  Subtype.ext e
theorem lowerUnipotent_coe (a : R) : (lowerUnipotent a : Matrix (Fin 2) (Fin 2) R) = !![1, 0; a, 1] := rfl
theorem upperUnipotent_coe (a : R) : (upperUnipotent a : Matrix (Fin 2) (Fin 2) R) = !![1, a; 0, 1] := rfl
theorem diagonalTorus_coe (t : Rˣ) : (diagonalTorus t : Matrix (Fin 2) (Fin 2) R) = !![((t⁻¹ : Rˣ) : R), 0; 0, (t : R)] := rfl

theorem lowerUnipotent_add (a b : R) : lowerUnipotent (a + b) = lowerUnipotent a * lowerUnipotent b := by
  apply sl2_ext_of_matrix
  simp [lowerUnipotent_coe]

theorem upperUnipotent_add (a b : R) : upperUnipotent (a + b) = upperUnipotent a * upperUnipotent b := by
  apply sl2_ext_of_matrix
  simp [upperUnipotent_coe, add_comm]

theorem map_lowerUnipotent (f : P →+* R) (a : P) : SpecialLinearGroup.map f (lowerUnipotent a) = lowerUnipotent (f a) := by
  apply sl2_ext_of_matrix
  change (!![1, 0; a, 1] : Matrix (Fin 2) (Fin 2) P).map f = !![1, 0; f a, 1]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem map_upperUnipotent (f : P →+* R) (a : P) : SpecialLinearGroup.map f (upperUnipotent a) = upperUnipotent (f a) := by
  apply sl2_ext_of_matrix
  change (!![1, a; 0, 1] : Matrix (Fin 2) (Fin 2) P).map f = !![1, f a; 0, 1]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem weylWord_coe (t : Rˣ) : ((weylWord lowerUnipotent upperUnipotent t : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
    !![0, -((t⁻¹ : Rˣ) : R); (t : R), 0] := by
  simp [weylWord, lowerUnipotent_coe, upperUnipotent_coe]

theorem weylWord_mul_lowerUnipotent (t : Rˣ) (a : R) :
    weylWord lowerUnipotent upperUnipotent t * lowerUnipotent a = upperUnipotent (-a * (t⁻¹ : Rˣ) ^ 2) * weylWord lowerUnipotent upperUnipotent t := by
  apply sl2_ext_of_matrix
  simp [weylWord_coe, lowerUnipotent_coe, upperUnipotent_coe, pow_two, mul_assoc, mul_comm a]

theorem weylWord_mul_upperUnipotent (t : Rˣ) (b : R) :
    weylWord lowerUnipotent upperUnipotent t * upperUnipotent b = lowerUnipotent (-(t ^ 2 * b)) * weylWord lowerUnipotent upperUnipotent t := by
  apply sl2_ext_of_matrix
  have : (t : R) ^ 2 * b * (t⁻¹ : Rˣ) = t * b := by
    rw [pow_two, mul_right_comm, Units.mul_inv_cancel_right]
  simp [weylWord_coe, lowerUnipotent_coe, upperUnipotent_coe, this]

theorem weylWord_mul_inv_eq_torus (t : Rˣ) : weylWord lowerUnipotent upperUnipotent t * (weylWord lowerUnipotent upperUnipotent 1)⁻¹ = diagonalTorus t := by
  rw [mul_inv_eq_iff_eq_mul]
  apply sl2_ext_of_matrix
  simp [weylWord_coe, diagonalTorus_coe]

theorem diagonalTorus_mul (s t : Rˣ) : diagonalTorus (s * t) = diagonalTorus s * diagonalTorus t := by
  apply sl2_ext_of_matrix
  simp [diagonalTorus_coe, mul_comm]

structure DegreeCompatible (K A : Type) [Field K] [Ring A] [Algebra K A] where
  ρ : SpecialLinearGroup (Fin 2) K →* Aˣ
  u : PolynomialOneParamFamily K A
  v : PolynomialOneParamFamily K A
  lowerAction : ∀ a, u.e a = ρ (lowerUnipotent a)
  upperAction : ∀ a, v.e a = ρ (upperUnipotent a)

namespace DegreeCompatible
variable [Infinite K] (r : DegreeCompatible K A)

def n₀ (t : Rˣ) : (R ⊗[K] A)ˣ := weylWord r.u.scaleParameter r.v.scaleParameter t

theorem unitsPush_weylUnit (φ : P →ₐ[K] R) (t : Pˣ) : unitsPush A φ (r.n₀ t) = r.n₀ (Units.map (φ : P →* R) t) := by
  simp [n₀, weylWord, PolynomialOneParamFamily.unitsPush_scaleParameter]

theorem weylUnit_base (t : Kˣ) : r.n₀ t = const K (r.ρ (weylWord lowerUnipotent upperUnipotent t)) := by
  simp only [n₀, weylWord, PolynomialOneParamFamily.scaleParameter_base, r.lowerAction, r.upperAction, map_mul]

theorem weylUnit_mul_lower (t : Rˣ) (a : R) : r.n₀ t * r.u.scaleParameter a = r.v.scaleParameter (-a * (t⁻¹ : Rˣ) ^ 2) * r.n₀ t := by
  obtain ⟨φ, -, t', a', -, -, rfl, rfl, -⟩ := exists_specialization_two_units_two_elements (K := K) 1 t a 0
  have : r.n₀ t' * r.u.scaleParameter a' = r.v.scaleParameter (-a' * (t'⁻¹ : (FourVariableLocalization K)ˣ) ^ 2) * r.n₀ t' := separatedByPoints_generic.units_ext fun ψ => by
    have := congrArg (fun g => const (K := K) K (r.ρ g)) (weylWord_mul_lowerUnipotent (Units.map (ψ : FourVariableLocalization K →* K) t') (ψ a'))
    simpa [unitsPush_weylUnit, PolynomialOneParamFamily.unitsPush_scaleParameter, weylUnit_base, PolynomialOneParamFamily.scaleParameter_base, r.lowerAction, r.upperAction] using this
  simpa [unitsPush_weylUnit, PolynomialOneParamFamily.unitsPush_scaleParameter] using congrArg (unitsPush A φ) this

theorem weylUnit_mul_upper (t : Rˣ) (b : R) : r.n₀ t * r.v.scaleParameter b = r.u.scaleParameter (-(t ^ 2 * b)) * r.n₀ t := by
  obtain ⟨φ, -, t', b', -, -, rfl, rfl, -⟩ := exists_specialization_two_units_two_elements (K := K) 1 t b 0
  have : r.n₀ t' * r.v.scaleParameter b' = r.u.scaleParameter (-(t' ^ 2 * b')) * r.n₀ t' := separatedByPoints_generic.units_ext fun ψ => by
    have := congrArg (fun g => const (K := K) K (r.ρ g)) (weylWord_mul_upperUnipotent (Units.map (ψ : FourVariableLocalization K →* K) t') (ψ b'))
    simpa [unitsPush_weylUnit, PolynomialOneParamFamily.unitsPush_scaleParameter, weylUnit_base, PolynomialOneParamFamily.scaleParameter_base, r.lowerAction, r.upperAction] using this
  simpa [unitsPush_weylUnit, PolynomialOneParamFamily.unitsPush_scaleParameter] using congrArg (unitsPush A φ) this

def h₀ (t : Rˣ) : (R ⊗[K] A)ˣ := r.n₀ t * (r.n₀ 1)⁻¹

theorem unitsPush_torusUnit (φ : P →ₐ[K] R) (t : Pˣ) : unitsPush A φ (r.h₀ t) = r.h₀ (Units.map (φ : P →* R) t) := by
  simp [h₀, unitsPush_weylUnit]

theorem torusUnit_base (t : Kˣ) : r.h₀ t = const K (r.ρ (diagonalTorus t)) := by
  simp only [h₀, weylUnit_base, ← weylWord_mul_inv_eq_torus, map_mul, map_inv]

theorem torusUnit_mul (s t : Rˣ) : r.h₀ (s * t) = r.h₀ s * r.h₀ t := by
  obtain ⟨φ, s', t', -, -, rfl, rfl, -, -⟩ := exists_specialization_two_units_two_elements (K := K) s t 0 0
  have : r.h₀ (s' * t') = r.h₀ s' * r.h₀ t' := separatedByPoints_generic.units_ext fun ψ => by
    simp [unitsPush_torusUnit, torusUnit_base, diagonalTorus_mul]
  simpa [unitsPush_torusUnit] using congrArg (unitsPush A φ) this

theorem torusUnit_val_of_weights (I : Finset ℤ) (w : ℤ → ℤ) (π : ℤ → A)
    (h : ∀ t : Kˣ, (r.ρ (diagonalTorus t)).1 = ∑ i ∈ I, (t : K) ^ w i • π i) (t : Rˣ) :
    (r.h₀ t).1 = ∑ i ∈ I, ((t ^ w i : Rˣ) : R) ⊗ₜ π i := by
  obtain ⟨φ, -, t', -, -, -, rfl, -, -⟩ := exists_specialization_two_units_two_elements (K := K) 1 t 0 0
  have hp : ∀ {S : Type} [CommRing S] [Algebra K S] (ψ : FourVariableLocalization K →ₐ[K] S),
      push A ψ (∑ i ∈ I, ((t' ^ w i : (FourVariableLocalization K)ˣ) : FourVariableLocalization K) ⊗ₜ π i) =
        ∑ i ∈ I, ((Units.map (ψ : FourVariableLocalization K →* S) t' ^ w i : Sˣ) : S) ⊗ₜ π i := by
    intro S _ _ ψ
    simp only [map_sum, push_tmul, ← map_zpow]
    rfl
  have : (r.h₀ t').1 = ∑ i ∈ I, ((t' ^ w i : (FourVariableLocalization K)ˣ) : FourVariableLocalization K) ⊗ₜ π i := separatedByPoints_generic.ext fun ψ => by
    rw [hp, ← unitsPush_val, unitsPush_torusUnit, torusUnit_base, const_val, h, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← TensorProduct.smul_tmul, Units.val_zpow_eq_zpow_val, smul_eq_mul, mul_one]
  rw [← hp, ← this, ← unitsPush_val, unitsPush_torusUnit]

theorem exists_graded_extension_with_bounds (F : Type) [Field F] [Algebra K F] :
    ∃ ϱ : SpecialLinearGroup (Fin 2) F →* (F ⊗[K] A)ˣ, (∀ a, ϱ (lowerUnipotent a) = r.u.scaleParameter a) ∧
      (∀ b, ϱ (upperUnipotent b) = r.v.scaleParameter b) ∧ (∀ t, ϱ (diagonalTorus t) = r.h₀ t) ∧
      ∀ g, ϱ (SpecialLinearGroup.map (algebraMap K F) g) = const F (r.ρ g) := by
  have hw : ∀ (t : F) (ht : t ≠ 0), weylElement r.u.scaleParameter r.v.scaleParameter t = r.n₀ (Units.mk0 t ht) := fun t ht =>
    weylElement_eq_weylWord r.u.scaleParameter r.v.scaleParameter (Units.mk0 t ht)
  have hw₁ : weylElement r.u.scaleParameter r.v.scaleParameter (1 : F) = r.n₀ 1 := weylElement_eq_weylWord r.u.scaleParameter r.v.scaleParameter (1 : Fˣ)
  obtain ⟨ϱ, hu, hv⟩ := exists_hom_of_unipotent_relations (F := F) r.u.scaleParameter r.v.scaleParameter r.u.scale_parameter_add r.v.scale_parameter_add
    (fun t ht a => by rw [hw t ht, weylUnit_mul_lower]; simp [div_eq_mul_inv])
    (fun t ht b => by rw [hw t ht, weylUnit_mul_upper]; simp)
    (fun s hs t ht => by
      rw [hw s hs, hw t ht, hw _ (mul_ne_zero hs ht), hw₁, Units.mk0_mul]
      exact (r.torusUnit_mul _ _).symm)
  refine ⟨ϱ, hu, hv, fun t => ?_, fun g => ?_⟩
  · simp only [← weylWord_mul_inv_eq_torus, h₀, n₀, weylWord, map_mul, map_inv, hu, hv]
  · have := MonoidHom.eq_of_eqOn_dense (closure_unipotents_eq_top (A := K))
      (f := ϱ.comp (SpecialLinearGroup.map (algebraMap K F))) (g := (const F).comp r.ρ) (by
        rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
        · simp only [MonoidHom.comp_apply, map_lowerUnipotent, hu, PolynomialOneParamFamily.scaleParameter_algebraMap, r.lowerAction]
        · simp only [MonoidHom.comp_apply, map_upperUnipotent, hv, PolynomialOneParamFamily.scaleParameter_algebraMap, r.upperAction])
    exact DFunLike.congr_fun this g
end DegreeCompatible
end AuxiliaryTheory.PrimeCoordinates.GenericSL2Extension
