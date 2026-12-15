/- Reading edition
Constructs the closure structure for computable families of integer multivariate
polynomials under composition, variable selection, and algebraic operations from the
underlying polynomial encoding and enumeration hypotheses.
-/

import P.Arithmetic.C.CoefficientNormAndBoundedPolyEnum

noncomputable section

namespace ArithmeticCore.SearchHeights2

open MvPolynomial V.SchemeSetting2 PolyClosureStep

theorem computable_mvpoly_family_closure : PolyClosureStep := by
  intro hC hE
  exact {
    comp := fun {_ _ _ _ _ f} ⟨c, hc, hWitness⟩ hf => ⟨fun a => c (f a), hc.comp hf, fun a => hWitness (f a)⟩
    var := fun {_ _ f} hf => ⟨fun a => [(false, [f a])], by fun_prop, fun a => by simp [SearchProcedure2.val]⟩
    int := fun {_ _ f} hf => ⟨fun a => List.replicate (f a).toNat (false, []) ++ List.replicate (-f a).toNat (true, []),
      by fun_prop, fun a => by
        rw [val_append]
        obtain ⟨n, h | h⟩ := Int.eq_nat_or_neg (f a) <;> simp [SearchProcedure2.val, List.sum_replicate, h]⟩
    add := fun ⟨c, hc, hcSpec⟩ ⟨d, hd, hWeightEq⟩ => ⟨fun a => c a ++ d a, by fun_prop, fun a => by
      rw [ev_append hC, hcSpec, hWeightEq]⟩
    sub := fun ⟨c, hc, hcSpec⟩ ⟨d, hd, hWeightEq⟩ => ⟨fun a => SearchProcedure2.sub2 (c a) (d a), by fun_prop, fun a => by
      rw [val_X_sub hC, hcSpec, hWeightEq]⟩
    mul := fun ⟨c, hc, hcSpec⟩ ⟨d, hd, hWeightEq⟩ => ⟨fun a => SearchProcedure2.mul (c a) (d a), by fun_prop, fun a => by
      rw [val_X_mul hC, hcSpec, hWeightEq]⟩
    ite := fun {_ _ _ _ b _} hb ⟨c, hc, hcSpec⟩ ⟨d, hd, hWeightEq⟩ => ⟨fun a => if b a then c a else d a,
      Computable2.tailComplementSum.ite_guard hb hc hd, fun a => by dsimp only; split_ifs <;> simp [hcSpec, hWeightEq]⟩
    sum := fun {_ _ n _} hn ⟨c, hc, hcSpec⟩ => ⟨fun a => (List.range (n a)).flatMap fun i => c (a, i), by fun_prop,
      fun a => by rw [val_flatMap, range_map_sum_eq_finset_sum]; simp only [hcSpec]⟩
    prod := fun {_ _ n _} hn ⟨c, hc, hcSpec⟩ => ⟨fun a => listProd (List.range (n a)) fun i => c (a, i), by fun_prop,
      fun a => by rw [ev_list_prod hC, range_map_prod_eq_finset_prod]; simp only [hcSpec]⟩
    subst := fun ⟨c, hc, hcSpec⟩ ⟨d, hd, hWeightEq⟩ => ⟨fun a => substitute (c a) fun i => d (a, i), by fun_prop,
      fun a => by rw [ev_substitute hC]; simp only [hWeightEq]; rw [val_eq_aeval_val_X hC, hcSpec]; rfl⟩
    det := fun {_ _ n _} hn ⟨c, hc, hcSpec⟩ => ⟨fun a => substitute (detCode (n a))
      (fun k => c (a, (Nat.unpair k).1, (Nat.unpair k).2)), by fun_prop, fun a => by
        rw [ev_substitute hC]
        simp only [hcSpec]
        rw [val_eq_aeval_val_X hC, ev_det_code hC, genericMatrix, AlgHom.map_det]
        congr 1
        ext i j
        simp [Nat.unpair_pair]⟩
    isZero := fun ⟨c, hc, hcSpec⟩ => ComputablePred.computable_iff.2 ⟨fun a => SearchProcedure2.isZero2 (c a),
      computable_polynomial_is_zero.comp hc, funext fun a => propext (by rw [isZero_iff_val_X_eq_zero hC, hcSpec])⟩
    deriv := computable_polynomial_pderiv
    size := by
      show Computable fun c : SearchProcedure2 => (c.map fun m => m.2.length + 1).sum
      fun_prop
    bounded := fun c v hWitness => bounded_code_val_of_zero_or_X c v hWitness
    enumerate := exists_computable_enum_bounded_polys hC hE }

end ArithmeticCore.SearchHeights2
