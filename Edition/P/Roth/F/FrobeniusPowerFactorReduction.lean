/- Reading edition
Uses the relation expressing y as a product to reduce powers of its Frobenius lift to
powers of one factor modulo bounded relations.
-/

module
public import P.Roth.F.FactorAuxiliaryAndCountingReductions

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

private theorem mem_weightAtMost_of_le3 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι →
    ℕ} {Q : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) dep}
    {γ γ' : ℝ} (h : Q ∈ weightAtMost p dep (PrimeCoordinates.PrimeFieldClosure p) 1 γ) (hγ : γ ≤ γ') :
        Q ∈ weightAtMost p dep (PrimeCoordinates.PrimeFieldClosure p) 1 γ' :=
  mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 h a ha).trans hγ

private theorem frobenius_lift_X_mem_weight_at_most_one3 {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι]
    [DecidableEq ι] {n : ℕ} (hn : 1 ≤ n)
    (l : ι) : wittFrobeniusSubstitution p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p) (X l) ∈
        weightAtMost p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p) 1 1 := by
  have h := homogeneous_lift_exactWeight (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) (dep := fun _ : ι => n) (fun _ => hn)
    (isHomogeneous_X (PrimeCoordinates.PrimeFieldClosure p) l)
  exact mem_weightAtMost_iff.2 fun a ha => (mem_exactWeight_iff.1 h a ha).trans_le (by norm_num)

private theorem eval_frobenius_pow_mem_relationSpace {p : ℕ} [Fact p.Prime] {ι κ : Type} [Fintype κ] [DecidableEq κ] {n k l : ℕ}
    (hn : 1 ≤ n) (r : CoordinateFamily p κ (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι =>
        n)) (j : κ) (hl : 1 ≤ l) (hlk : l ≤ k) :
    ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : κ => n) r (wittFrobeniusSubstitution p (fun _ : κ =>
        n) (PrimeCoordinates.PrimeFieldClosure p) (X j)) ^ l ∈
      relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n k r := by
  have h := homogeneous_lift_exactWeight (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) (dep := fun _ : κ => n) (fun _ => hn)
    ((isHomogeneous_X (PrimeCoordinates.PrimeFieldClosure p) j).pow l)
  refine Submodule.mem_map.2 ⟨wittFrobeniusSubstitution p (fun _ : κ => n) (PrimeCoordinates.PrimeFieldClosure p)
      (X j ^ l), Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine mem_weightedDegGeOne.2 fun a ha => ?_
    rw [mem_exactWeight_iff.1 h a ha, one_mul]
    exact_mod_cast hl
  · refine mem_weightAtMost_iff.2 fun a ha => ?_
    rw [mem_exactWeight_iff.1 h a ha, one_mul]
    exact_mod_cast hlk
  · rw [AlgHom.toLinearMap_apply, map_pow, map_pow]

private theorem eval_frobenius_y_factor_relation {p : ℕ} [Fact p.Prime] {n R : ℕ} (hn : 1 ≤ n) (F : MvPolynomial (Fin 2) ℤ) :
    ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : FactorRelationIdx R => n) (wittFactorRelations p n R F)
        (wittFrobeniusSubstitution p (fun _ : FactorRelationIdx R => n) (PrimeCoordinates.PrimeFieldClosure p) (X (Sum.inl 1))) =
      wittFrobeniusSubstitution p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p) (X (Sum.inl 1)) -
        wittFrobeniusSubstitution p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p) (X (Sum.inl 3)) *
          wittFrobeniusSubstitution p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p) (X (Sum.inl 4)) := by
  have h0 : 0 < n := hn
  have hrel : wittFactorRelations p n R F (Sum.inl 1) =
      wittVariables p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p) (Sum.inl 1) -
        wittVariables p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p) (Sum.inl 3) *
          wittVariables p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p) (Sum.inl 4) := by
    simp [wittFactorRelations, factorRelations]
  have hX : (wittVariables p (fun _ : FactorRelationIdx R => n) (PrimeCoordinates.PrimeFieldClosure p) (Sum.inl 1)).coeff 0 =
      X (⟨(Sum.inl 1, 0), h0⟩ : CoordIndex fun _ : FactorRelationIdx R => n) := by
    simp only [wittVariables, WittVector.coeff_mk, h0, dite_true]
    rfl
  have hRealization : ∀ q : ℕ, ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : FactorRelationIdx R => n) (wittFactorRelations p n R F)
      (X (⟨(Sum.inl 1, 0), h0⟩ : CoordIndex fun _ : FactorRelationIdx R => n) ^ q) =
        WittVector.constantCoeff (wittFactorRelations p n R F (Sum.inl 1)) ^ q := fun q =>
    (map_pow _ _ q).trans (congrArg (· ^ q) (ev_X _ _))
  simp only [wittFrobeniusSubstitution, aeval_X]
  rw [hX]
  refine (hRealization _).trans ?_
  rw [hrel, map_sub, map_mul, sub_pow_char_pow, mul_pow]
  rfl

private theorem frobenius_y_pow_mul_mem_span_sup {p : ℕ} [Fact p.Prime] {n k R K : ℕ} (F : MvPolynomial (Fin 2) ℤ)
    {B : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : FactorSystemVar R => n} (hn : 1 ≤ n) (hKLarge : K ≤ k)
    (hB : B ∈ weightAtMost p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p) 1 ((k - K : ℕ) : ℝ)) :
    wittFrobeniusSubstitution p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p) (X (Sum.inl 1)) ^ K * B ∈
      (Submodule.span (PrimeCoordinates.PrimeFieldClosure p) {wittFrobeniusSubstitution p (fun _ : FactorSystemVar R =>
          n) (PrimeCoordinates.PrimeFieldClosure p) (X (Sum.inl 3)) ^ K} ⊔
        relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n k (wittFactorRelations p n R F)) *
            weightAtMost p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p) 1 k := by
  set y := wittFrobeniusSubstitution p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p) (X (Sum.inl 1)) with hy
  set a := wittFrobeniusSubstitution p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p) (X (Sum.inl 3)) with ha
  set b := wittFrobeniusSubstitution p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p) (X (Sum.inl 4)) with hb
  set ρ := ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : FactorRelationIdx R => n) (wittFactorRelations p n R F)
    (wittFrobeniusSubstitution p (fun _ : FactorRelationIdx R => n) (PrimeCoordinates.PrimeFieldClosure p) (X (Sum.inl 1))) with hρ
  have hRhoBound2 : ρ = y - a * b := eval_frobenius_y_factor_relation hn F
  have hab : a * b = -ρ + y := by
    rw [hRhoBound2]
    ring
  have auxiliaryBlockCompatibility : y ^ K * B = a ^ K * (b ^ K * B) - ∑ m ∈ Finset.range K,
      ((-1) ^ (m + 1) * (K.choose (m + 1) : ℤ)) • (ρ ^ (m + 1) * (y ^ (K - (m + 1)) * B)) := by
    have h1 : a ^ K * (b ^ K * B) = (-ρ + y) ^ K * B := by rw [← hab, mul_pow, mul_assoc]
    have h2 : ∀ m ∈ Finset.range K, (-ρ) ^ (m + 1) * y ^ (K - (m + 1)) * (K.choose (m + 1) : CoordPolynomial
        (PrimeCoordinates.PrimeFieldClosure p) fun _ : FactorSystemVar R => n) * B =
        ((-1) ^ (m + 1) * (K.choose (m + 1) : ℤ)) • (ρ ^ (m + 1) * (y ^ (K - (m + 1)) * B)) := by
      intro m _
      rw [zsmul_eq_mul]
      push_cast
      ring
    rw [h1, add_pow, Finset.sum_range_succ', add_mul, Finset.sum_mul, ← Finset.sum_congr rfl h2]
    simp
  rw [auxiliaryBlockCompatibility]
  refine Submodule.sub_mem _ (Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
    (mem_weightAtMost_of_le3 (mul_mem_weightAtMost (pow_mem_weight_le (frobenius_lift_X_mem_weight_at_most_one3
        hn _) K) hB) ?_)) (Submodule.sum_mem _ fun m hm => ?_)
  · rw [mul_one, ← Nat.cast_add]
    exact_mod_cast (by omega : K + (k - K) ≤ k)
  · have hmAux2 := Finset.mem_range.1 hm
    refine zsmul_mem (Submodule.mul_mem_mul (Submodule.mem_sup_right
      (eval_frobenius_pow_mem_relationSpace hn (wittFactorRelations p n R F) (Sum.inl 1) (by omega) (by omega)))
      (mem_weightAtMost_of_le3 (mul_mem_weightAtMost (pow_mem_weight_le (frobenius_lift_X_mem_weight_at_most_one3 hn _) _) hB) ?_)) _
    rw [mul_one, ← Nat.cast_add]
    exact_mod_cast (by omega : K - (m + 1) + (k - K) ≤ k)

theorem frobenius_y_factor_reduction : frobeniusYFactorReduction := by
  intro p _ n k R K F B hn hKLarge hB
  simp only [MvPolynomial.map_X]
  exact frobenius_y_pow_mul_mem_span_sup F hn hKLarge hB

end ArithmeticCore.Roth2
