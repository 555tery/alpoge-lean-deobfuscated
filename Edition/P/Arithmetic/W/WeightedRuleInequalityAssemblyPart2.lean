/- Reading edition
Combines finite index estimates for individual rule pieces with support and lattice
evaluation bounds to obtain the weighted rule inequality with explicit accumulated error.
-/

import P.Arithmetic.L.LiftedRuleEstimateSpecifications

noncomputable section
namespace ArithmeticCore.E.LiftedConstraints
open AuxiliaryTheory
open AuxiliaryTheory.CoordinateModels (LatticeExpression InfiniteDepthScaling)
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (atomCount)

private theorem sum_map_le_sum_map_add_length_mul {α : Type} (l : List α) (X Y : α → ℝ) (c : ℝ)
    (h : ∀ f ∈ l, X f ≤ Y f + c) : (l.map X).sum ≤ (l.map Y).sum + l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    have h1 := h a (by simp)
    have h2 := ih fun f hf => h f (by simp [hf])
    linarith

private theorem sum_map_mul_right2 {α : Type} (l : List α) (u : α → ℝ) (N : ℝ) :
    (l.map fun f => u f * N).sum = (l.map u).sum * N := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, add_mul]

theorem derive_weighted_rule_inequality : deriveWeightedRuleInequality := by
  intro hPl hApprox hS hMove hWs hUp hML hMLAux hAux hInfBounds
  intro T s m dp w ε L hH hε hw r hr
  obtain ⟨-, -, hThird, -, -, hlen, -⟩ := hAux T hH.wf T.k le_rfl r hr
  have hN := s.N_pos
  have hm1 : (1 : ℝ) ≤ m := by
    have h1 := hH.hOneLeMulN2
    have h2 := hH.N
    have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    nlinarith [mul_nonneg h0 (sub_nonneg.2 h2)]
  have hOneLeM : 1 ≤ m := by exact_mod_cast hm1
  have hK := hH.k
  have hSAtoms : (up T s true r.S).everyAtom (fun a => FieldInequalityAt.withinBounds T m a ∧ FieldInequalityAt.supportedAtVertex T (some r.z) a) :=
    hMove T s m hH r.z r.T r.θ (hH.wf.rule r hr).1
  have hKAtoms : (up T s false (r.K T.o)).everyAtom (fun a => FieldInequalityAt.withinBounds T m a ∧ FieldInequalityAt.supportedAtVertex T none a) :=
    hS T s m hH (r.K T.o) (hH.wf.rule r hr).2.1
  have hSAtomCountLe : atomCount (up T s true r.S) ≤ 7 * m ^ 2 := by
    simpa [ArithmeticCore.Rule2.S, atomCount] using hWs T s m hH true r.S
  have hKAtomCountLe : atomCount (up T s false (r.K T.o)) ≤ 7 * m ^ 3 := by
    have h1 := hWs T s m hH false (r.K T.o)
    have h2 : atomCount (r.K T.o) ≤ m := hThird.trans hK
    calc atomCount (up T s false (r.K T.o)) ≤ 7 * m ^ 2 * atomCount (r.K T.o) := h1
      _ ≤ 7 * m ^ 2 * m := Nat.mul_le_mul_left _ h2
      _ = 7 * m ^ 3 := by ring
  have hSqLeCube : m ^ 2 ≤ m ^ 3 := Nat.pow_le_pow_right hOneLeM (by norm_num)
  have hAtomCountSumLe : atomCount (up T s true r.S) + atomCount (up T s false (r.K T.o)) ≤ w := by omega
  have hEvalSupInf : ((up T s true r.S).eval L.val ⊔ (up T s false (r.K T.o)).eval L.val) ⊓
      L.val (G.InfiniteDepthScaling.cut2 T.dep s r.ω r.γ) ≤ (up T s false (r.K T.o)).eval L.val := by
    have hc : ((G.InfiniteDepthScaling.M T.dep s : LatticeExpression (FieldInequalityAt T)).eval L.val ⊓ L.val (G.InfiniteDepthScaling.cut2 T.dep s r.ω r.γ)) ⊔
        (G.InfiniteDepthScaling.CoordPolynomial T.dep s : LatticeExpression (FieldInequalityAt T)).eval L.val ≤ (up T s false (r.K T.o)).eval L.val :=
      (hInfBounds T s L.val r).1
    exact (inf_le_inf_right _ (sup_le (hUp T s L.val true r.S) (hUp T s L.val false (r.K T.o)))).trans
      (le_sup_left.trans hc)
  have hl : ((r.pl.map fun f => dp r.z f.ϖ * (f.g * s.N)).sum - r.γ * s.N) *
      ValuedLattice.rel (L.ev T true r.S) (L.ev T false (r.K T.o)) ≤
      (r.pl.map fun f => L.finiteIndex r f (L.ev T true r.S) (L.ev T false (r.K T.o))).sum -
        L.Ψ (some r.z) (L.ev T true r.S) - L.Ψ none (L.ev T false (r.K T.o)) + ε :=
    L.hRuleConsistent r hr _ _ (hSAtoms.mono fun _ h => h.1) (hKAtoms.mono fun _ h => h.1) (hSAtoms.mono fun _ h => h.2)
      (hKAtoms.mono fun _ h => h.2) hAtomCountSumLe
      (fun β => (hUp T s L.val true r.S).trans (hML T s L.val β)) hEvalSupInf
  have hTS : -((3 * (atomCount (up T s true r.S) : ℝ) - 2) * ε) ≤ L.Ψ (some r.z) (L.ev T true r.S) :=
    hApprox T s m dp w ε L (some r.z) _ hSAtoms (by omega)
  have hTK : -((3 * (atomCount (up T s false (r.K T.o)) : ℝ) - 2) * ε) ≤ L.Ψ none (L.ev T false (r.K T.o)) :=
    hApprox T s m dp w ε L none _ hKAtoms (by omega)
  have hRealAtomCountSumLe : (atomCount (up T s true r.S) : ℝ) + atomCount (up T s false (r.K T.o)) ≤ w := by exact_mod_cast hAtomCountSumLe
  have hPsiErrorLe : -L.Ψ (some r.z) (L.ev T true r.S) - L.Ψ none (L.ev T false (r.K T.o)) + ε ≤ 3 * w * ε := by
    have := mul_le_mul_of_nonneg_right hRealAtomCountSumLe hε
    nlinarith
  have hPlaceSumLe : (r.pl.map fun f => L.finiteIndex r f (L.ev T true r.S) (L.ev T false (r.K T.o))).sum ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g * (ValuedLattice.rel (L.ev T true r.S) (L.ev T false f.P) +
        ValuedLattice.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))).sum * s.N +
      r.pl.length * (10 * w * ε) := by
    have h := sum_map_le_sum_map_add_length_mul r.pl (fun f => L.finiteIndex r f (L.ev T true r.S) (L.ev T false (r.K T.o)))
      (fun f => dp r.z f.ϖ * f.g * (ValuedLattice.rel (L.ev T true r.S) (L.ev T false f.P) +
        ValuedLattice.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ)))) * s.N) (10 * w * ε) fun f hf => by
        have := hPl T s m dp w ε L hH hε hw r hr f hf
        linarith
    rwa [sum_map_mul_right2] at h
  have hC : (r.pl.map fun f => dp r.z f.ϖ * (f.g * s.N)).sum = (r.pl.map fun f => dp r.z f.ϖ * f.g).sum * s.N := by
    simp only [← mul_assoc]
    exact sum_map_mul_right2 _ _ _
  rw [hC] at hl
  have hCastLengthLeM : (r.pl.length : ℝ) ≤ m := by exact_mod_cast hlen.trans hK
  have hwe : 0 ≤ (w : ℝ) * ε := mul_nonneg (Nat.cast_nonneg _) hε
  have hLengthMulErrorLe : (r.pl.length : ℝ) * (10 * w * ε) ≤ 10 * m * w * ε := by
    have := mul_le_mul_of_nonneg_right hCastLengthLeM hwe
    nlinarith
  have h3 : 3 * (w : ℝ) * ε ≤ 4 * m * w * ε := by nlinarith [mul_le_mul_of_nonneg_right hm1 hwe]
  have hCancelN : s.N * (14 * (m : ℝ) * (w : ℝ) * ε / s.N) = 14 * (m : ℝ) * (w : ℝ) * ε := by
    field_simp
  refine le_of_mul_le_mul_left ?_ hN
  rw [mul_add, hCancelN]
  have hrw : s.N * (((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) *
      ValuedLattice.rel (L.ev T true r.S) (L.ev T false (r.K T.o))) =
      ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum * s.N - r.γ * s.N) *
      ValuedLattice.rel (L.ev T true r.S) (L.ev T false (r.K T.o)) := by ring
  rw [hrw]
  linarith

end ArithmeticCore.E.LiftedConstraints
