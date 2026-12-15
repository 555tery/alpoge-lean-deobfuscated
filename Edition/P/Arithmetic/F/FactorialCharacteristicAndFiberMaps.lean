/- Reading edition
Derives nonvanishing of integer casts from nonvanishing factorials, commutes integer
coefficient maps with evaluation and specialization, and shows matching evaluations give
differences inside the specialized fiber ideal.
-/

module
public import P.Arithmetic.S.SpecializingMinimalPolynomialCharts

@[expose] public section

noncomputable section
namespace ArithmeticCore.Specialization12.SpecializationChart
open MvPolynomial ArithmeticCore.V.Vojta
open scoped Nat

theorem factorial_cast_ne_zero_of_le {k : Type} [Field k] {a b : ℕ} (hab : a ≤ b) (h : (b ! : k) ≠ 0) :
    (a ! : k) ≠ 0 := by
  obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial hab
  intro ha
  apply h
  rw [hm, Nat.cast_mul, ha, zero_mul]

theorem natCast_ne_zero_of_factorial {k : Type} [Field k] {n b : ℕ} (hn : 0 < n) (hnb : n ≤ b) (h : (b ! : k) ≠ 0) :
    (n : k) ≠ 0 := by
  obtain ⟨m, hm⟩ := Nat.dvd_factorial hn hnb
  intro ha
  apply h
  rw [hm, Nat.cast_mul, ha, zero_mul]

theorem intCast_ne_zero_of_factorial {k : Type} [Field k] {z : ℤ} {b : ℕ} (hz : z ≠ 0) (hzb : z.natAbs ≤ b)
    (h : (b ! : k) ≠ 0) : (z : k) ≠ 0 := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg z
  · have hn : 0 < n := by omega
    have := natCast_ne_zero_of_factorial        hn (by simpa using hzb) h
    exact_mod_cast this
  · have hn : 0 < n := by omega
    have := natCast_ne_zero_of_factorial        hn (by simpa using hzb) h
    rw [Int.cast_neg, neg_ne_zero]
    exact_mod_cast this

theorem intMap_aeval {σ ι : Type} (k : Type) [CommRing k] (p : MvPolynomial σ ℤ) (b : σ → MvPolynomial ι ℤ) :
    castPoly2 k (aeval b p) = aeval (fun j => castPoly2 k (b j)) (castPoly2 k p) := by
  have h : (castPoly2 k).comp (aeval b).toRingHom =
      (aeval fun j => castPoly2 k (b j)).toRingHom.comp (castPoly2 k) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun j => ?_) <;> simp
  exact congrArg (fun f => f p) h

theorem map_spec_rename_some {σ : Type} (k : Type) [CommRing k] (ω : k) (p : Polynomial (MvPolynomial σ ℤ)) :
    (p.map (rename some).toRingHom).map (spec k ω) = p.map (castPoly2 k) := by
  rw [Polynomial.map_map]
  congr 1
  refine MvPolynomial.ringHom_ext (fun a => ?_) (fun j => ?_) <;> simp

section
variable {K ι : Type} [Field K]

theorem intMap_sub_eval_mem_fiber {d : ℕ} (w : ι → K) (u : MvPolynomial ι ℤ) (base : Fin d → MvPolynomial ι ℤ)
    (P : MvPolynomial ι ℤ) (k : Type) [Field k] (ω : k) (F : MvPolynomial ι ℤ)
    (Q : Polynomial (MvPolynomial (Option (Fin d)) ℤ))
    (hEvalF2 : aeval w F = evalAtParameters (aeval w u) (fun j => aeval w (base j)) (aeval w P) Q) :
    castPoly2 k F - (Q.map (spec k ω)).eval₂ (aeval fun j => castPoly2 k (base j)).toRingHom (castPoly2 k P) ∈
      stableLead w u ω := by
  set J := stableLead w u ω
  set F' : MvPolynomial ι ℤ := Q.eval₂ (aeval (R := ℤ) fun o : Option (Fin d) => o.elim u base).toRingHom P
  have hcomp : ((aeval w).toRingHom.comp (aeval (R := ℤ) fun o : Option (Fin d) => o.elim u base).toRingHom) =
      (aeval fun o : Option (Fin d) => o.elim (aeval w u) fun j => aeval w (base j)).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun o => ?_)
    · simp
    · cases o <;> simp
  have hF' : aeval w F' = evalAtParameters (aeval w u) (fun j => aeval w (base j)) (aeval w P) Q := by
    change (aeval w).toRingHom F' = _
    rw [Polynomial.hom_eval₂, hcomp]
    rfl
  have h1 : castPoly2 k F - castPoly2 k F' ∈ J := by
    rw [← map_sub]
    refine le_sup_left (a := (differenceChartEquations w).map (castPoly2 k)) (Ideal.mem_map_of_mem _ ?_)
    rw [RingHom.mem_ker, map_sub, hEvalF2, hF', sub_self]
  have hu : Ideal.Quotient.mk J (castPoly2 k u) = Ideal.Quotient.mk J (C ω) := by
    rw [Ideal.Quotient.eq]
    exact le_sup_right (a := (differenceChartEquations w).map (castPoly2 k)) (Ideal.subset_span rfl)
  have hφ : (Ideal.Quotient.mk J).comp ((castPoly2 k).comp (aeval (R := ℤ) fun o : Option (Fin d) => o.elim u base).toRingHom) =
      (Ideal.Quotient.mk J).comp ((aeval fun j => castPoly2 k (base j)).toRingHom.comp (spec k ω)) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun o => ?_)
    · simp
    · cases o with
      | none => simpa using hu
      | some j => simp
  have h2 : castPoly2 k F' - (Q.map (spec k ω)).eval₂ (aeval fun j => castPoly2 k (base j)).toRingHom (castPoly2 k P) ∈ J := by
    rw [← Ideal.Quotient.eq]
    have e1 := Polynomial.hom_eval₂ Q (aeval (R := ℤ) fun o : Option (Fin d) => o.elim u base).toRingHom
      ((Ideal.Quotient.mk J).comp (castPoly2 k)) P
    have e2 := Polynomial.hom_eval₂ Q ((aeval fun j => castPoly2 k (base j)).toRingHom.comp (spec k ω))
      (Ideal.Quotient.mk J) (castPoly2 k P)
    rw [Polynomial.eval₂_map]
    simp only [RingHom.comp_apply] at e1 e2
    rw [e1, e2]
    congr 1
  simpa using J.add_mem h1 h2
end

end ArithmeticCore.Specialization12.SpecializationChart
