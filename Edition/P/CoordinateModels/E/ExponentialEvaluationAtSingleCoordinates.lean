/- Reading edition
Evaluates exponential polynomials at Witt families supported on one coordinate, relating
them to one-variable restrictions, nsmul to powers, and extracting pth powers of
coefficients in characteristic p.
-/

module
public import P.CoordinateModels.D.DifferentialOperatorStructureConstants

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials.Reduction12
open MvPolynomial WittAuxiliary.WittVanishing

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {A : Type} [CommRing A]

def restrictToVar (v : CoordIndex dep) : CoordPolynomial A dep →ₐ[A] Polynomial A := aeval fun u => if u = v then Polynomial.X else 0

theorem restrictToVar_coeff (v : CoordIndex dep) (T : CoordPolynomial A dep) (s : ℕ) : (restrictToVar v T).coeff s =
    T.coeff (Finsupp.single v s) := by
  induction T using MvPolynomial.induction_on generalizing s with
  | C a =>
    rw [restrictToVar, aeval_C, coeff_C, Polynomial.algebraMap_apply, Polynomial.coeff_C]
    simp [eq_comm]
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P u hP =>
    rw [map_mul, coeff_mul_X', restrictToVar, aeval_X, ← restrictToVar]
    by_cases hu : u = v
    · subst hu
      cases s with
      | zero => simp
      | succ s => simp [hP, Finsupp.single_add]
    · simp [hu]

def singleWittPoint (p : ℕ) [Fact p.Prime] {S : Type} [CommRing S] (l : ι) (i : ℕ) (τ : S) : CoordinateFamily p ι S :=
    Pi.single l (shiftedTeich p i τ)

theorem singleWittPoint_coeff {S : Type} [CommRing S] (l l' : ι) (i j : ℕ) (τ : S) :
    (singleWittPoint p l i τ l').coeff j = if l' = l ∧ j = i then τ else 0 := by
  unfold singleWittPoint
  by_cases h : l' = l
  · subst h
    simp [shiftedTeich_coeff]
  · simp [h]

theorem p_smul_singleWittPoint {S : Type} [CommRing S] [CharP S p] (l : ι) (i : ℕ) (τ : S) :
    p • singleWittPoint p l i τ = singleWittPoint p l (i + 1) (τ ^ p) := by
  funext l'
  rw [Pi.smul_apply, nsmul_eq_mul, mul_comm]
  ext j
  cases j with
  | zero => simp [WittVector.mul_charP_coeff_zero, singleWittPoint_coeff]
  | succ j =>
    rw [WittVector.mul_charP_coeff_succ, singleWittPoint_coeff, singleWittPoint_coeff]
    simp [(Fact.out : p.Prime).ne_zero]

theorem ev_singleWittPoint_X_pow (v : CoordIndex dep) (m : ℕ) (T : CoordPolynomial A dep) :
    ev A dep (singleWittPoint p v.1.1 v.1.2 (Polynomial.X ^ m : Polynomial A)) T = Polynomial.expand A m (restrictToVar v T) := by
  have : ev A dep (singleWittPoint p v.1.1 v.1.2 (Polynomial.X ^ m : Polynomial A)) =
      (Polynomial.expand A m).comp (restrictToVar v) := by
    refine algHom_ext fun u => ?_
    have hu : (u.1.1 = v.1.1 ∧ u.1.2 = v.1.2) ↔ u = v := by
      rw [← Prod.ext_iff]
      exact Subtype.ext_iff.symm
    rw [ev_X, singleWittPoint_coeff, AlgHom.comp_apply, restrictToVar, aeval_X]
    simp only [hu]
    split_ifs <;> simp
  rw [this, AlgHom.comp_apply]

omit [DecidableEq ι] in
theorem ev_nsmul_eq_pow {S : Type} [CommRing S] [Algebra A S] {T : CoordPolynomial A dep} (h0 : constantCoeff T = 1)
    (h : ∀ x y : CoordinateFamily p ι S, ev A dep (x + y) T = ev A dep x T * ev A dep y T) (x : CoordinateFamily p ι S) (k : ℕ) :
    ev A dep (k • x) T = ev A dep x T ^ k := by
  induction k with
  | zero => rw [zero_smul, ev_zero, h0, map_one, pow_zero]
  | succ k ih => rw [succ_nsmul, h, ih, pow_succ]

theorem ev_singleWittPoint_coeff_mul_p [CharP A p] {T : CoordPolynomial A dep} (h0 : constantCoeff T = 1)
    (h : ∀ x y : CoordinateFamily p ι (Polynomial A), ev A dep (x + y) T = ev A dep x T * ev A dep y T) (v : CoordIndex dep) (s : ℕ) :
    (ev A dep (singleWittPoint p v.1.1 (v.1.2 + 1) (Polynomial.X ^ p : Polynomial A)) T).coeff (s * p) =
      T.coeff (Finsupp.single v s) ^ p := by
  have h1 := ev_singleWittPoint_X_pow (p := p) v 1 T
  rw [pow_one, Polynomial.expand_one] at h1
  rw [← p_smul_singleWittPoint, ev_nsmul_eq_pow h0 h, h1, ← Polynomial.map_frobenius_expand, Polynomial.coeff_map,
    Polynomial.coeff_expand_mul (Fact.out : p.Prime).pos, restrictToVar_coeff, frobenius_def]

theorem ev_singleWittPoint_top {S : Type} [CommRing S] [Algebra A S] (l : ι) (τ : S) (T : CoordPolynomial A dep) :
    ev A dep (singleWittPoint p l (dep l) τ) T = algebraMap A S (constantCoeff T) := by
  have : ev A dep (singleWittPoint p l (dep l) τ) = ev A dep (0 : CoordinateFamily p ι S) := by
    refine algHom_ext fun u => ?_
    rw [ev_X, ev_X, singleWittPoint_coeff, ite_eq_right]
    · simp
    · rintro ⟨rfl, h⟩
      exact u.2.ne h
  rw [this, ev_zero]

end AuxiliaryTheory.CoordinateModels.WittPolynomials.Reduction12
