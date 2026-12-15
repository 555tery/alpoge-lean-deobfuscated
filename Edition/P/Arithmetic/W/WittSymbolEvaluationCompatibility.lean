/- Reading edition
Identifies evaluated Witt symbol coordinates and Frobenius lifts, proves vanishing on the
relation submodule, and shows that evaluation commutes with extension.
-/

import P.Arithmetic.F.FlatnessAuxiliaryStatements

noncomputable section
namespace ArithmeticCore.Flat
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.NumberFields

namespace EvaluationCompatibility

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {ι : Type}

theorem map_eval_int {A B σ : Type} [CommRing A] [CommRing B] (k : A →+* B) (g : σ → A)
    (f : MvPolynomial σ ℤ) : k (eval₂ (Int.castRingHom A) g f) = eval₂ (Int.castRingHom B) (k ∘ g) f := by
  rw [eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

theorem witt_variables_coeff2 (l : ι) (j : ℕ) :
    (wittVariables p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p) l).coeff j = if h : j < n then X ⟨(l, j), h⟩ else 0 := rfl

theorem ev_X_eq_coeff2 {S : Type} [CommRing S] [Algebra (PrimeCoordinates.PrimeFieldClosure p) S] (z :
    CoordinateFamily p ι S) (v : CoordIndex fun _ : ι => n) :
    ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) z (X v) = (z v.1.1).coeff v.1.2 := by
  simp [ev]

theorem ev_symbol_coeff (z : ι → ResidueClosureWittVectors p) (f : MvPolynomial ι ℤ) {j : ℕ} (hj : j < n) :
    ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) z ((symbol p n f).coeff j) = (aeval z f).coeff j := by
  have h1 : ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) z ((symbol p n f).coeff j) =
      (WittVector.map (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) z).toRingHom (symbol p n f)).coeff j :=
    (WittVector.map_coeff _ _ _).symm
  have key : ∀ w : ResidueClosureWittVectors p, w.coeff j = (WittVector.truncate (p := p) n w).coeff ⟨j, hj⟩ := fun w =>
    (WittVector.coeff_truncate w ⟨j, hj⟩).symm
  rw [h1, key, key (aeval z f), symbol, map_eval_int, map_eval_int, aeval_def, algebraMap_int_eq,
    map_eval_int]
  congr 2
  funext l
  ext i
  simp only [Function.comp_apply, WittVector.coeff_truncate, WittVector.map_coeff, witt_variables_coeff2, dif_pos i.2]
  exact ev_X_eq_coeff2 z ⟨(l, i), i.2⟩

theorem int_frobenius_lift_eq_eval (f : MvPolynomial ι ℤ) : frobeniusSymbol p n f =
    eval₂ (Int.castRingHom _) (fun l => (wittVariables p (fun _ : ι =>
        n) (PrimeCoordinates.PrimeFieldClosure p) l).coeff 0 ^ p ^ (n - 1)) f := by
  rw [frobeniusSymbol, wittFrobeniusSubstitution, aeval_def, eval₂_map]
  congr 1

theorem ev_int_frobenius_lift (hn : 0 < n) (z : ι → ResidueClosureWittVectors p) (f : MvPolynomial ι ℤ) :
    ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) z (frobeniusSymbol p n f) = (aeval z f).coeff 0 ^ p ^ (n - 1) := by
  haveI : CharP (PrimeCoordinates.PrimeFieldClosure p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (PrimeCoordinates.PrimeFieldClosure p)).injective p
  have h1 : (aeval z f).coeff 0 ^ p ^ (n - 1) =
      iterateFrobenius (PrimeCoordinates.PrimeFieldClosure p) p (n - 1) (WittVector.constantCoeff (aeval z f)) := by
    rw [iterateFrobenius_def]
    rfl
  have h2 := map_eval_int (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) z).toRingHom
    (fun l => (wittVariables p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p) l).coeff 0 ^ p ^ (n - 1)) f
  rw [h1, int_frobenius_lift_eq_eval, aeval_def, algebraMap_int_eq, map_eval_int, map_eval_int]
  refine h2.trans ?_
  congr 1
  funext l
  change ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) z ((wittVariables p (fun _ : ι =>
      n) (PrimeCoordinates.PrimeFieldClosure p) l).coeff 0 ^ p ^ (n - 1)) =
    iterateFrobenius (PrimeCoordinates.PrimeFieldClosure p) p (n - 1) ((z l).coeff 0)
  rw [map_pow, witt_variables_coeff2, dif_pos hn, iterateFrobenius_def]
  exact congrArg (· ^ p ^ (n - 1)) (ev_X_eq_coeff2 z ⟨(l, 0), hn⟩)

theorem ev_eq_zero_of_mem_relation_product {κ : Type} {k : ℕ} {ρ : κ → MvPolynomial ι ℤ} (z : ι →
    ResidueClosureWittVectors p) (hz : ∀ i, aeval z (ρ i) = 0)
    {P : CombinationSystem p n ι} (hP : P ∈ truncatedRelationSpace p n k ρ) : ev (PrimeCoordinates.PrimeFieldClosure p)
        (fun _ : ι => n) z P = 0 := by
  have hle : truncatedRelationSpace p n k ρ ≤ LinearMap.ker (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι =>
      n) z).toLinearMap := by
    rw [truncatedRelationSpace]
    refine Submodule.mul_le.2 fun a ha b _ => ?_
    rw [relationSpace, Submodule.mem_map] at ha
    obtain ⟨G, hG, rfl⟩ := ha
    rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply, map_mul, AlgHom.toLinearMap_apply]
    have hcomp : ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) z (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : κ => n)
        (fun i => symbol p n (ρ i)) G) = aeval (fun _ => (0 : PrimeCoordinates.PrimeFieldClosure p)) G := by
      rw [ev, ← AlgHom.comp_apply, ev, comp_aeval]
      congr 2
      funext v
      exact (ev_symbol_coeff (n := n) (j := v.1.2) z (ρ v.1.1) v.2).trans (by rw [hz, WittVector.zero_coeff])
    rw [hcomp, aeval_zero', Algebra.algebraMap_self, RingHom.id_apply]
    have h0 : constantCoeff G = 0 := by
      rw [constantCoeff_eq]
      by_contra h
      have hs := ((mem_restrictSupport_iff _).1 hG.1) (mem_support_iff.2 h)
      simp [indexWeight] at hs
      exact absurd hs (by norm_num)
    rw [h0, zero_mul]
  exact hle hP

theorem ev_extend {Φ Ψ : Type} (z' : Ext ι Φ Ψ → ResidueClosureWittVectors p) (P : CombinationSystem p n ι) :
    ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ => n) z' (extend2 p n P) = ev (PrimeCoordinates.PrimeFieldClosure p)
        (fun _ : ι => n) (fun l => z' (.inl l)) P := by
  have h : (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ => n) z').comp
      (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) fun l => wittVariables p (fun _ : Ext ι Φ Ψ =>
          n) (PrimeCoordinates.PrimeFieldClosure p) (.inl l)) =
      ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) fun l => z' (.inl l) := by
    apply MvPolynomial.algHom_ext
    intro v
    rw [AlgHom.comp_apply, ev_X_eq_coeff2, witt_variables_coeff2, dif_pos v.2, ev_X_eq_coeff2]
    exact ev_X_eq_coeff2 z' _
  exact AlgHom.congr_fun h P

end EvaluationCompatibility

theorem evaluation_compatibility : EvaluationCompatibility := by
  intro p _ n k ι κ ρ z hn
  exact ⟨fun f => EvaluationCompatibility.ev_int_frobenius_lift hn z f, fun f j hj => EvaluationCompatibility.ev_symbol_coeff z f hj,
    fun hz P hP => EvaluationCompatibility.ev_eq_zero_of_mem_relation_product z hz hP, fun Φ Ψ z' P =>
        EvaluationCompatibility.ev_extend z' P⟩

end ArithmeticCore.Flat
