/- Reading edition
Projects real polynomial coefficients through rational linear functionals and proves that
a polynomial vanishing on every lifted natural pair is zero.
-/

import P.Arithmetic.P.PackingDegreeOnUnimodularSectorUnions

noncomputable section
namespace ArithmeticCore.Deduction2.SectorPacking2
open MvPolynomial ArithmeticCore.Deduction2.BinaryValues2 ArithmeticCore.Deduction2.sourceSectorPacking UnimodularSparsity
  SectorUnionDegree

namespace PolynomialDescent

def projectCoefficients (φ : Module.Dual ℚ ℝ) (f : MvPolynomial (Fin 2) ℝ) : BinaryPolynomial2 :=
  ∑ d ∈ f.support, monomial d (φ (f.coeff d))

theorem eval_project_coefficients (φ : Module.Dual ℚ ℝ) (f : MvPolynomial (Fin 2) ℝ)
    (x : Fin 2 → ℚ) : eval x (projectCoefficients φ f) = φ (eval (fun i => (x i : ℝ)) f) := by
  have hp : ∀ d : Fin 2 →₀ ℕ, (d.prod fun i k => (x i : ℝ) ^ k) =
      ((d.prod fun i k => x i ^ k : ℚ) : ℝ) := by
    intro d
    simp [Finsupp.prod]
  conv_rhs => rw [f.as_sum]
  simp only [projectCoefficients, map_sum, eval_monomial]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [hp, mul_comm (f.coeff d), ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]

theorem eval_map_rat_to_real2 (g : BinaryPolynomial2) (x : Fin 2 → ℚ) :
    eval (fun i => (x i : ℝ)) (map (algebraMap ℚ ℝ) g) = (eval x g : ℝ) := by
  have h := aeval_algebraMap_apply (B := ℝ) x g
  rw [eval_map, ← aeval_def]
  simpa [Function.comp_def] using h

theorem cast_int_pair_through_rat (z : ℤ × ℤ) :
    (fun i => ((![(z.1 : ℚ), (z.2 : ℚ)] i : ℚ) : ℝ)) = ![(z.1 : ℝ), (z.2 : ℝ)] := by
  funext i
  fin_cases i <;> simp

def liftPolynomials (p : UnimodularSectorPiece) (k : ℕ) : Fin 2 → MvPolynomial (Fin 2) ℝ :=
  linearSubstitutionImages (((p.a : ℝ) * p.d - p.b * p.c) * p.d) (((p.a : ℝ) * p.d - p.b * p.c) * (p.d * k - p.b))
    (-(((p.a : ℝ) * p.d - p.b * p.c) * p.c)) (((p.a : ℝ) * p.d - p.b * p.c) * (p.a - p.c * k))

theorem eval_lift_polynomials (p : UnimodularSectorPiece) (k x y : ℕ) :
    (fun i => eval ![(x : ℝ), (y : ℝ)] (liftPolynomials p k i)) =
      ![((inverseShearedLatticePoint p k x y).1 : ℝ), ((inverseShearedLatticePoint p k x y).2 : ℝ)] := by
  funext i
  fin_cases i <;> simp [liftPolynomials, inverseShearedLatticePoint, inverseLatticeMap] <;> ring

theorem eval_lift_polynomials_inverse (p : UnimodularSectorPiece) (k : ℕ) (y : Fin 2 → ℝ) :
    (fun i => eval ![((p.a : ℝ) - k * p.c) * y 0 + ((p.b : ℝ) - k * p.d) * y 1,
      (p.c : ℝ) * y 0 + p.d * y 1] (liftPolynomials p k i)) = y := by
  funext i
  fin_cases i <;> simp [liftPolynomials]
  · linear_combination y 0 * cast_det_mul_det_eq_one (R := ℝ) p
  · linear_combination y 1 * cast_det_mul_det_eq_one (R := ℝ) p

theorem eq_zero_of_vanish_on_lifts (p : UnimodularSectorPiece) (k : ℕ) (D : MvPolynomial (Fin 2) ℝ)
    (hD : ∀ x y : ℕ, eval ![((inverseShearedLatticePoint p k x y).1 : ℝ), ((inverseShearedLatticePoint p k x y).2 :
        ℝ)] D = 0) : D = 0 := by
  set E := aeval (liftPolynomials p k) D with hE
  have hENonneg : E = 0 := by
    set d := E.totalDegree
    refine eq_zero_of_eval_zero_at_prod_finset E
      ![(Finset.range (d + 1)).image (fun i : ℕ => (i : ℝ)),
        (Finset.range (d + 1)).image (fun j : ℕ => (j : ℝ))] ?_ ?_
    · intro i
      have hcard : ((Finset.range (d + 1)).image fun i : ℕ => (i : ℝ)).card = d + 1 := by
        rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      fin_cases i
      · have hle := degreeOf_le_totalDegree E 0
        simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
        omega
      · have hle := degreeOf_le_totalDegree E 1
        simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        omega
    · intro x hx
      obtain ⟨i, -, hxi⟩ := Finset.mem_image.mp (hx 0)
      obtain ⟨j, -, hxj⟩ := Finset.mem_image.mp (hx 1)
      have hx' : x = ![(i : ℝ), (j : ℝ)] := by
        funext m
        fin_cases m
        · simpa using hxi.symm
        · simpa using hxj.symm
      rw [hx', hE, eval_aeval_eq_eval_comp3, eval_lift_polynomials]
      exact hD i j
  refine MvPolynomial.funext fun y => ?_
  rw [map_zero, ← eval_lift_polynomials_inverse p k y, ← eval_aeval_eq_eval_comp3, ← hE, hENonneg, map_zero]

end PolynomialDescent

open PolynomialDescent in
theorem sector_descent_of_inputs : AngularSectorDegreeReduction := by
  intro hCut hPowLe8 s t f hst hf
  have hS := hCut s t hst
  set S : Set (ℚ × ℚ) := {z | ((z.1 : ℝ), (z.2 : ℝ)) ∈ sourceSector s t} with hS4
  have hMemSIff : ∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S ↔ ((z.1 : ℝ), (z.2 : ℝ)) ∈ sourceSector s t := by
    intro z
    simp only [hS4, Set.mem_ofPred_eq, Rat.cast_intCast]
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1 : ℝ) ≠ 0)
  set F := projectCoefficients φ f with hFDef
  have hVal2 : ∀ z : ℤ × ℤ, ((z.1 : ℝ), (z.2 : ℝ)) ∈ sourceSector s t →
      (val F z : ℝ) = eval ![(z.1 : ℝ), (z.2 : ℝ)] f := by
    intro z hz
    obtain ⟨n, hn⟩ := hf.mapsTo hz
    simp only at hn
    rw [val, ev, hFDef, eval_project_coefficients, cast_int_pair_through_rat, ← hn, ← nsmul_one, map_nsmul, hφ, nsmul_one,
      nsmul_eq_mul, mul_one, Rat.cast_natCast]
  obtain ⟨P, hNonzero, hPIn⟩ := id hS
  obtain ⟨p, hpP⟩ := List.exists_mem_of_ne_nil P hNonzero
  obtain ⟨k, hk⟩ := exists_nat_ge (1 / p.α)
  have hAlphaSpec5 : 1 ≤ (k : ℝ) * p.α := (div_le_iff₀ p.pos).1 hk
  have hFSpec : f = map (algebraMap ℚ ℝ) F := by
    rw [← sub_eq_zero]
    refine eq_zero_of_vanish_on_lifts p k _ fun x y => ?_
    have hz := (hMemSIff _).1 ((hPIn _).2 ⟨p, hpP, transformed_grid_mem_piece hAlphaSpec5 x y⟩)
    have hm := eval_map_rat_to_real2 F ![((inverseShearedLatticePoint p k x y).1 : ℚ), ((inverseShearedLatticePoint p k x y).2 : ℚ)]
    rw [cast_int_pair_through_rat] at hm
    rw [map_sub, hm, ← hVal2 _ hz, val, ev, sub_self]
  have hStructure2 : PacksLatticeSet F S := by
    refine ⟨fun z hz => ?_, fun z hz w hw hzw => ?_, ?_⟩
    · obtain ⟨n, hn⟩ := hf.mapsTo ((hMemSIff z).1 hz)
      refine ⟨n, ?_⟩
      have h := hVal2 z ((hMemSIff z).1 hz)
      simp only at hn
      rw [← hn] at h
      exact_mod_cast h.symm
    · have h : eval ![(z.1 : ℝ), (z.2 : ℝ)] f = eval ![(w.1 : ℝ), (w.2 : ℝ)] f := by
        rw [← hVal2 z ((hMemSIff z).1 hz), ← hVal2 w ((hMemSIff w).1 hw), hzw]
      exact hf.injOn ((hMemSIff z).1 hz) ((hMemSIff w).1 hw) h
    · rintro y ⟨n, rfl⟩
      obtain ⟨z, hz, hn⟩ := hf.surjOn (Set.mem_range_self n)
      refine ⟨z, (hMemSIff z).2 hz, ?_⟩
      have h := hVal2 z hz
      simp only at hn
      rw [hn] at h
      exact_mod_cast h
  have hm : (map (algebraMap ℚ ℝ) F).totalDegree = F.totalDegree := by
    simp [totalDegree, support_map_of_injective _ (algebraMap ℚ ℝ).injective]
  rw [hFSpec, hm, hPowLe8 F S hS hStructure2]

end ArithmeticCore.Deduction2.SectorPacking2
