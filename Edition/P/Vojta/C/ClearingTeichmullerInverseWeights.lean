/- Reading edition
Separates powers of an adjoined Teichmüller inverse from evaluated monomials and bounds
the filtration weight after clearing those powers.
-/

module
public import P.Vojta.U.UnramifiedPeriodReductionFramework

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.PeriodRepresentation
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

theorem indexWeight_single {ι : Type} {dep : ι → ℕ} (p : ℕ) (w : CoordIndex dep) (e : ℕ) :
    indexWeight p (1 : ι → ℝ) (Finsupp.single w e) = e * coordWeight p w := by
  simp [indexWeight, Finsupp.weight_apply, Finsupp.sum_single_index]

theorem ev_monomial_single_add (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι S : Type} [CommRing S] [Algebra K S]
    {dep : ι → ℕ} (z : ι → WittVector p S) (w : CoordIndex dep) (e : ℕ) (a : WittMultiIndex dep) :
    ev K dep z (monomial (Finsupp.single w e + a) 1) = (z w.1.1).coeff w.1.2 ^ e * ev K dep z (monomial a 1) := by
  rw [show monomial (Finsupp.single w e + a) (1 : K) = monomial (Finsupp.single w e) 1 * monomial a 1 by
    rw [monomial_mul_monomial, one_mul], map_mul, ← X_pow_eq_monomial, map_pow]
  simp only [ev, aeval_X]

theorem ev_teichmuller_monomial (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {η S : Type} [CommRing S]
    [Algebra K S] (x : η → WittVector p S) (u : S) (a : WittMultiIndex fun _ : Option η => n) :
    ev K _ (fun o : Option η => o.elim (WittVector.teichmuller p u) x) (monomial a 1) = 0 ∨
      ∃ (m : ℕ) (b : WittMultiIndex fun _ : η => n),
        ev K _ (fun o : Option η => o.elim (WittVector.teichmuller p u) x) (monomial a 1) =
          u ^ m * ev K _ x (monomial b 1) ∧
        indexWeight p 1 a = m * ((p : ℝ) / p ^ n) + indexWeight p 1 b := by
  induction a using Finsupp.induction
  · exact Or.inr ⟨0, 0, by simp, by simp [indexWeight]⟩
  next w e a _ he ih =>
    rw [ev_monomial_single_add, multiIndexWeight_add, indexWeight_single]
    rcases ih with h | ⟨m, b, h, hd⟩
    · exact Or.inl (by rw [h, mul_zero])
    obtain ⟨⟨o, j⟩, hj⟩ := w
    have hj' : j < n := hj
    cases o with
    | none =>
      rcases Nat.eq_zero_or_pos j with rfl | hpos
      · refine Or.inr ⟨e + m, b, ?_, ?_⟩
        · show (WittVector.teichmuller p u).coeff 0 ^ e *
              ev K _ (fun o : Option η => o.elim (WittVector.teichmuller p u) x) (monomial a 1) =
            u ^ (e + m) * ev K _ x (monomial b 1)
          rw [h, WittVector.teichmuller_coeff_zero]
          ring
        · show (e : ℝ) * coordWeight (dep := fun _ : Option η => n) p ⟨(none, 0), hj'⟩ + indexWeight p 1 a =
            ((e + m : ℕ) : ℝ) * ((p : ℝ) / p ^ n) + indexWeight p 1 b
          rw [hd]
          simp only [coordWeight, zero_add, pow_one]
          push_cast
          ring
      · left
        show (WittVector.teichmuller p u).coeff j ^ e *
            ev K _ (fun o : Option η => o.elim (WittVector.teichmuller p u) x) (monomial a 1) = 0
        rw [WittVector.teichmuller_coeff_pos (p := p) u j hpos, zero_pow he, zero_mul]
    | some l =>
      refine Or.inr ⟨m, Finsupp.single (@id (CoordIndex fun _ : η => n) ⟨(l, j), hj'⟩) e + b, ?_, ?_⟩
      · calc _ = (x l).coeff j ^ e * (u ^ m * ev K _ x (monomial b 1)) :=
              congrArg (fun t => (x l).coeff j ^ e * t) h
          _ = u ^ m * ((x l).coeff j ^ e * ev K _ x (monomial b 1)) := by ring
          _ = _ := congrArg (fun t => u ^ m * t) (ev_monomial_single_add p K x ⟨(l, j), hj'⟩ e b).symm
      · rw [multiIndexWeight_add, indexWeight_single, hd]
        simp only [coordWeight, id]
        ring

theorem clearInverseWeight_holds : TeichmullerInverseWeightClearing := by
  intro p _ K _ _ n η S _ _ x v u c k hn hvu hMapMem y hy
  obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hy
  obtain ⟨P, hP, hMapPEq⟩ := Submodule.mem_map.1 (hMapMem 0 hn)
  rw [AlgHom.toLinearMap_apply, WittVector.teichmuller_coeff_zero] at hMapPEq
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hq : (0 : ℝ) < (p : ℝ) / p ^ n := div_pos hp (pow_pos hp n)
  have hScaledPowCancel : ((k * p ^ (n - 1) : ℕ) : ℝ) * ((p : ℝ) / p ^ n) = k := by
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    push_cast
    rw [pow_succ]
    field_simp
  rw [AlgHom.toLinearMap_apply, ← Q.support_sum_monomial_coeff, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hWeightLeK : indexWeight p 1 a ≤ k := (mem_weightAtMost_iff.1 hQ) a ha
  rw [show monomial a (Q.coeff a) = Q.coeff a • monomial a (1 : K) by rw [smul_monomial, smul_eq_mul, mul_one],
    map_smul, mul_smul_comm]
  refine Submodule.smul_mem _ _ ?_
  rcases ev_teichmuller_monomial p K n x u a with h | ⟨m, b, h, hd⟩
  · rw [h, mul_zero]
    exact Submodule.zero_mem _
  have hb : 0 ≤ indexWeight p 1 b := indexWeight_nonneg (fun _ => zero_le_one) b
  have hScaledMNonneg : 0 ≤ (m : ℝ) * ((p : ℝ) / p ^ n) := mul_nonneg (Nat.cast_nonneg m) hq.le
  have hm : m ≤ k * p ^ (n - 1) := by
    have : (m : ℝ) * ((p : ℝ) / p ^ n) ≤ ((k * p ^ (n - 1) : ℕ) : ℝ) * ((p : ℝ) / p ^ n) := by
      rw [hScaledPowCancel]
      linarith
    exact_mod_cast le_of_mul_le_mul_right this hq
  rw [h, show v ^ (k * p ^ (n - 1)) * (u ^ m * ev K _ x (monomial b 1)) =
      v ^ (k * p ^ (n - 1) - m) * ev K _ x (monomial b 1) by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_add]
    rw [mul_assoc, ← mul_assoc (v ^ m), ← mul_pow, hvu, one_pow, one_mul]]
  have hMonomialMem : monomial b (1 : K) ∈ weightAtMost p (fun _ : η => n) K 1 (indexWeight p 1 b) := mem_weightAtMost_iff.2 fun a' ha' => by
    rw [Finset.mem_singleton.1 (support_monomial_subset ha')]
  refine Submodule.mem_map.2 ⟨P ^ (k * p ^ (n - 1) - m) * monomial b 1, mem_weightAtMost_iff.2 fun a' ha' => ?_, by
    rw [AlgHom.toLinearMap_apply, map_mul, map_pow, hMapPEq]⟩
  refine (mem_weightAtMost_iff.1 (mul_mem_weightAtMost (pow_mem_weight_le hP (k * p ^ (n - 1) - m)) hMonomialMem) a' ha').trans ?_
  have e1 : (c : ℝ) * (p : ℝ) ^ (0 + 1) / p ^ n = c * ((p : ℝ) / p ^ n) := by
    rw [zero_add, pow_one, mul_div_assoc]
  have e2 : (((k * p ^ (n - 1) : ℕ) : ℝ) - m) * (c * ((p : ℝ) / p ^ n)) =
      c * k - c * (m * ((p : ℝ) / p ^ n)) := by
    rw [← hScaledPowCancel]
    ring
  have hCastSuccMul : (((c + 1) * k : ℕ) : ℝ) = c * k + k := by
    push_cast
    ring
  rw [e1, Nat.cast_sub hm, e2, hCastSuccMul]
  nlinarith [mul_nonneg (Nat.cast_nonneg c : (0 : ℝ) ≤ c) hScaledMNonneg]

end ArithmeticCore.V.PeriodRepresentation
