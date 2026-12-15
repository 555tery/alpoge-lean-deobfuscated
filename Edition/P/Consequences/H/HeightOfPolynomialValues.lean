/- Reading edition
Bounds the logarithmic height of a vector of bounded integer polynomial values by S times
the height of the projective point (1,b) plus a degree-dependent logarithmic correction.
-/

module
public import P.Vojta.E.EffectiveGrowthAndPolynomialPredicates
public import P.Consequences.L.LocalPolynomialEvaluationBounds
public import P.Vojta.L.LocalToGlobalPolynomialHeightBounds

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2.LocalHeightEstimates
open NumberField Height Module MvPolynomial ArithmeticCore.V.Vojta

private theorem one_le_iSup_option_elim {F κ : Type} [Field F] [Finite κ] (v : AbsoluteValue F ℝ)
    (b : κ → F) : 1 ≤ ⨆ o : Option κ, v (o.elim 1 b) := by
  simpa using ArithmeticCore.V.PairHeightApplications.absVal_le_iSup v (fun o : Option κ => o.elim 1 b) none

private theorem iSup_aeval_le_bound {F κ : Type} [Field F] [Finite κ] {L S : ℕ} (v : AbsoluteValue F ℝ)
    (Q : Fin (L + 1) → MvPolynomial κ ℤ) (b : κ → F) (c : ℝ)
    (h : ∀ j, ∀ R : ℝ, 1 ≤ R → (∀ i, v (b i) ≤ R) → v (aeval b (Q j)) ≤ c * R ^ S) :
    (⨆ j, v (aeval b (Q j))) ≤
      c * ((⨆ k : Unit, v ((fun _ : Unit => (1 : F)) k)) *
        ∏ _j : Unit, (⨆ o : Option κ, v (o.elim 1 b)) ^ S) := by
  simp only [map_one, ciSup_const, one_mul, Finset.univ_unique, Finset.prod_singleton]
  exact ciSup_le fun j => h j _ (one_le_iSup_option_elim v b) fun i =>
    ArithmeticCore.V.PairHeightApplications.absVal_le_iSup v (fun o : Option κ => o.elim 1 b) (some i)

theorem logHeight_aeval_le2 {F κ : Type} [Field F] [NumberField F] [Finite κ] {L S : ℕ}
    (Q : Fin (L + 1) → MvPolynomial κ ℤ) (hQ : ∀ j, Bounded2 S (Q j)) (b : κ → F) :
    logHeight (fun j => aeval b (Q j)) ≤
      S * logHeight (fun o : Option κ => o.elim 1 b) + S * finrank ℚ F * Real.log 2 := by
  have := Fintype.ofFinite κ
  have hBase4 : (fun _ : Unit => (1 : F)) ≠ 0 := fun h => one_ne_zero (congrFun h ())
  have hb : ∀ _j : Unit, (fun o : Option κ => o.elim 1 b) ≠ 0 :=
    fun _ h => one_ne_zero (congrFun h none)
  have key := ArithmeticCore.V.PairHeightApplications.logHeight_le_of_local_bounds3 (fun j => aeval b (Q j))
    (fun _ : Unit => (1 : F)) hBase4 (fun _ : Unit => fun o : Option κ => o.elim 1 b) hb (fun _ => S)
    (c := 2 ^ S) (one_le_pow₀ one_le_two)
    (fun v _ => iSup_aeval_le_bound v Q b _ fun j _R hR hbAux2 => by
      simpa [mul_pow] using abs_aeval_le_of_bounded v (hQ j) b hR hbAux2)
    (fun v hWitness => (iSup_aeval_le_bound (S := S) v Q b 1 fun j _R hR hbAux2 => by
      simpa using abs_aeval_le_pow_of_nonarchimedean v
        (AdmissibleAbsValues.isNonarchimedean v hWitness) (hQ j) b hR hbAux2).trans_eq (one_mul _))
  have hcard : (Multiset.card (AdmissibleAbsValues.archAbsVal (K := F)) : ℝ) = finrank ℚ F := by
    exact_mod_cast totalWeight_eq_finrank F
  have hHeightOne2 : logHeight (fun _ : Unit => (1 : F)) = 0 := logHeight_one
  rw [hcard, hHeightOne2, Real.log_pow] at key
  simp only [Finset.univ_unique, Finset.sum_singleton, zero_add] at key
  linarith

end ArithmeticResults.GeneratedCotangent2.LocalHeightEstimates
