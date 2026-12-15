/- Reading edition
Combines power series derivative divisibility, degree bounds for parameter multiples and
estimates for lifted growth functions in a conditional curve argument.
-/

module
public import P.Consequences.E.EvaluationVanishingChainSpecifications

noncomputable section
namespace ArithmeticResults.Curves2
open NumberField Module Polynomial IntermediateField ArithmeticCore.V ArithmeticCore.V.Vojta StatementData

private theorem pow_pred_dvd_derivative2 {R : Type} [CommRing R] {f : PowerSeries R} {L : ℕ}
    (h : PowerSeries.X ^ L ∣ f) : PowerSeries.X ^ (L - 1) ∣ PowerSeries.derivative (R := R) f := by
  rw [PowerSeries.X_pow_dvd_iff] at h ⊢
  intro k hk
  rw [PowerSeries.coeff_derivative, h (k + 1) (by omega), zero_mul]

private theorem degreeLe_of_le4 {k : Type} [Field k] {W : k[X][X]} {a b : ℕ} (h : DegreeLe2 W a)
    (hab : a ≤ b) : DegreeLe2 W b :=
  ⟨h.1.trans hab, fun i => (h.2 i).trans hab⟩

private theorem degreeCompatible_pow_mul {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
    {t y f : K} {g i : ℕ} {H : ℝ} (hf : DegreeCompatible F t y g H f) (hi : i ≤ g) :
    DegreeCompatible F t y (g + g) H (t ^ i * f) := by
  obtain ⟨A, B, hB, hA, hBAux, hAH, hB8, heq⟩ := hf
  have h0 : ht (0 : F) ≤ H := by
    have := hB8 (B.natDegree + 1)
    rwa [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)] at this
  refine ⟨Polynomial.C (Polynomial.X ^ i) * A, B, hB, ⟨?_, fun k => ?_⟩, by omega, fun k j => ?_,
    hB8, ?_⟩
  · exact (Polynomial.natDegree_C_mul_le _ _).trans (hA.1.trans (by omega))
  · rw [Polynomial.coeff_C_mul]
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_X_pow]
    have := hA.2 k
    omega
  · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    split_ifs
    · exact hAH _ _
    · exact h0
  · rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, ← mul_assoc, mul_comm (aeval t B), mul_assoc, heq]
    simp

private theorem add_two_le_growth4 {G : ℕ → ℕ} (hG : Good G) (x : ℕ) : x + 2 ≤ G x :=
  (Nat.le_self_pow (by omega) _).trans (hG.2 x)

private theorem self_le_iterate {G : ℕ → ℕ} (hG : Good G) : ∀ k x, x ≤ G^[k] x
  | 0, _ => le_rfl
  | k + 1, x => by
    rw [Function.iterate_succ_apply']
    exact (self_le_iterate hG k x).trans ((Nat.le_add_right _ 2).trans (add_two_le_growth4 hG _))

private theorem iterate_le_iterate_of_le8 {G : ℕ → ℕ} (hG : Good G) {k l : ℕ} (h : k ≤ l) (x : ℕ) :
    G^[k] x ≤ G^[l] x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Function.iterate_add_apply]
  exact hG.1.iterate k (self_le_iterate hG d x)

private theorem iterated_growth_add_two_le_lift {G G' : ℕ → ℕ} (hL : Lift G G') (g D₀ m : ℕ)
    (hm : m ≤ (g + 1) * (D₀ + 1)) : G (G^[3] (g + g + m)) + 2 ≤ G' (g + D₀) := by
  have hG := hL.1
  have h1 : g + g + m ≤ G (g + D₀) := by
    refine le_trans ?_ (hG.2 (g + D₀))
    calc g + g + m ≤ (g + D₀ + 2) ^ 2 := by nlinarith
      _ ≤ (g + D₀ + 2) ^ (g + D₀ + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : G^[4] (g + g + m) ≤ G^[5] (g + D₀) := by
    rw [Function.iterate_succ_apply G 4 (g + D₀)]
    exact hG.1.iterate 4 h1
  calc G (G^[3] (g + g + m)) + 2 = G^[4] (g + g + m) + 2 := by
        rw [Function.iterate_succ_apply' G 3]
    _ ≤ G (G^[4] (g + g + m)) := add_two_le_growth4 hG _
    _ ≤ G (G^[5] (g + D₀)) := hG.1 h2
    _ = G^[6] (g + D₀) := (Function.iterate_succ_apply' G 5 _).symm
    _ ≤ G^[99] (g + D₀) := iterate_le_iterate_of_le8 hG (by norm_num) _
    _ ≤ G' (g + D₀) := hL.2 _

public theorem assemble_lifted_curve_bounds : EvaluationVanishingChain := by
  intro hPeriod5 hHeightEstimates exists_polynomial_data hDerivLemma derive_series_approximation supportFiberLimit
      exists_pair_of_bounds hAlg _ hTLe4 hVLoc G G' hLift2 _ hApproximation11 F K
    _ _ _ _ 𝓑 P₀ y g D₀ H q P z hSized2 hPlain hPBound9 hESpec3 v hHankelBound
  classical
  have : CharZero (AlgebraicClosure F) :=
    charZero_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective
  have hG := hLift2.1
  set n := Fintype.card 𝓑.Index2 with hn
  set D₁ := G' (g + D₀) with hDBound
  have hDAux : D₀ ≤ D₁ :=
    (by omega : D₀ ≤ g + D₀).trans ((self_le_iterate hG 99 _).trans (hLift2.2 _))
  have ht : ∀ j, 𝓑.t ∈ (q j).1 := fun j => ((hPlain j).2.2 𝓑.t (Or.inl rfl)).1
  have hy : ∀ j, y ∈ (q j).1 := fun j => ((hPlain j).2.2 y (Or.inr (Or.inl rfl))).1
  have hs : ∀ j b, 𝓑.s b ∈ (q j).1 := fun j b =>
    mul_mem (pow_mem (ht j) _) ((hPlain j).2.2 _ (Or.inr (Or.inr (Or.inr ⟨b.1, rfl⟩)))).1
  obtain ⟨S, hSc, hSd⟩ := hPeriod5 hTLe4 F K 𝓑 y H q P z hPlain hPBound9 hESpec3 v
  obtain ⟨ψ, u, φ, hAlgebraMapEq, hPsiNonneg, hPsiLocal, hψs, hφ, hPhiNeZero2⟩ :=
    hHeightEstimates F K 𝓑 y H q P z v S hPlain hPBound9 hESpec3 hSc hSd
  have hu0 : ∀ j, PowerSeries.constantCoeff (u j) =
      algebraMap F (AlgebraicClosure F) (residueValue (q j) 𝓑.t) := by
    intro j
    have := hPsiNonneg j ⟨_, ht j⟩
    rw [hAlgebraMapEq j (ht j)] at this
    exact this
  have hK : ∀ e, ∃ p r : (AlgebraicClosure F)[X], e ≤ n → r.coeff 0 = 1 ∧ p.natDegree ≤ D₀ ∧
      r.natDegree ≤ D₀ ∧ PowerSeries.X ^ D₁ ∣ (r : PowerSeries _) * φ e - (p : PowerSeries _) := by
    intro e
    by_cases he : e ≤ n
    · obtain ⟨p, r, h⟩ := exists_pair_of_bounds _ (φ e) D₀ D₁ hDAux fun D h1 h2 => by
        have := hPhiNeZero2 e he D
        rw [hHankelBound e he D h1 h2] at this
        exact this.symm
      exact ⟨p, r, fun _ => h⟩
    · exact ⟨0, 1, fun h => absurd h he⟩
  choose p r hpr using hK
  obtain ⟨σ, hσ⟩ := exists_polynomial_data (AlgebraicClosure F) 𝓑.Index2 u D₀ D₁ p r
    (fun i j h => by
      simp only [hu0] at h
      exact hPBound9.1 ((algebraMap F (AlgebraicClosure F)).injective h))
    (fun j e he h => by
      rw [hu0] at h
      apply hPBound9.2.1 j e he
      apply (algebraMap F (AlgebraicClosure F)).injective
      rw [h, map_natCast])
    (fun e he => by
      obtain ⟨hr0, hp, hr, hd⟩ := hpr e he
      refine ⟨hr0, hp, hr, ?_⟩
      rw [show (r e : PowerSeries _) * ∏ j, ((e : PowerSeries _) - u j) - (p e : PowerSeries _) *
          ∏ j, -u j = ((r e : PowerSeries _) * φ e - (p e : PowerSeries _)) *
          ∏ j, -u j by rw [← hφ e he]; ring]
      exact dvd_mul_of_dvd_left hd _)
  choose W hW using fun j => (hσ j).2.2
  have hT := fun j => hDerivLemma hVLoc F K 𝓑 (q j) (AlgebraicClosure F) (ht j) (σ j) (hPlain j).1
    (by rw [(hσ j).2.1, hu0])
  choose χ hCharpolyRoot hChiNeZero hChiSpec2 hAlgebraMapD hComponent10 hLocalLift5 using hT
  have hAgree : ∀ j f, PowerSeries.X ^ D₁ ∣ ψ j f - χ j f := fun j =>
    hLocalLift5 j (ψ j) D₁ (hPsiNonneg j) (fun f h => by rw [hAlgebraMapEq j (ht j)]; exact hPsiLocal j f h)
      (by rw [hAlgebraMapEq j (ht j)]; exact dvd_sub_comm.mp (hσ j).1)
  set m := (n + 1) * (D₀ + 1) with hm
  have hProductBound3 : m ≤ (g + 1) * (D₀ + 1) := Nat.mul_le_mul_right _ (by have := hSized2.card_le; omega)
  set N := G^[3] (g + g + m) with hN
  have hxFamily : g + g + m ≤ N := self_le_iterate hG 3 _
  have hTwoPowBound : 2 ≤ N := by
    have e3 : G^[3] (g + g + m) = G (G^[2] (g + g + m)) := Function.iterate_succ_apply' G 2 _
    have := add_two_le_growth4 hG (G^[2] (g + g + m))
    omega
  have hGmLeN : G m ≤ N :=
    (hG.1 (by omega : m ≤ g + g + m)).trans (iterate_le_iterate_of_le8 hG (by norm_num : 1 ≤ 3) _)
  have hSA := derive_series_approximation G hG hApproximation11
  have hβ : ∀ b, ∑ j, χ j ⟨_, hs j b⟩ * PowerSeries.derivative (R := AlgebraicClosure F) (σ j) =
      PowerSeries.C (v b) := by
    intro b
    set β := ∑ j, χ j ⟨_, hs j b⟩ * PowerSeries.derivative (R := AlgebraicClosure F) (σ j) -
      PowerSeries.C (v b) with hBetaDef
    suffices β = 0 from sub_eq_zero.mp this
    have hdvd : PowerSeries.X ^ (D₁ - 1) ∣ β := by
      have : β = ∑ j, ((χ j ⟨_, hs j b⟩ - ψ j ⟨_, hs j b⟩) *
          PowerSeries.derivative (R := AlgebraicClosure F) (σ j) +
          ψ j ⟨_, hs j b⟩ * PowerSeries.derivative (R := AlgebraicClosure F) (σ j - u j)) := by
        rw [hBetaDef, ← hψs b (fun j => hs j b), ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_sub]
        ring
      rw [this]
      refine Finset.dvd_sum fun j _ => dvd_add (dvd_mul_of_dvd_left ?_ _)
        ((pow_pred_dvd_derivative2 (hσ j).1).mul_left _)
      exact (pow_dvd_pow _ (Nat.sub_le D₁ 1)).trans (dvd_sub_comm.mp (hAgree j _))
    obtain ⟨-, -, h3⟩ := hApproximation11 (AlgebraicClosure F) N
    obtain ⟨-, h2, -⟩ := hApproximation11 (AlgebraicClosure F) m
    obtain ⟨h1, -, -⟩ := hApproximation11 (AlgebraicClosure F) (G N)
    let c : 𝓑.Index2 → PowerSeries (AlgebraicClosure F) := fun j =>
      if PowerSeries.derivative (R := AlgebraicClosure F) (σ j) = 0 then 0 else χ j ⟨_, hs j b⟩
    let d : 𝓑.Index2 → PowerSeries (AlgebraicClosure F) := fun j =>
      PowerSeries.derivative (R := AlgebraicClosure F) (σ j)
    have hcd : ∑ j, c j * d j = ∑ j, χ j ⟨_, hs j b⟩ *
        PowerSeries.derivative (R := AlgebraicClosure F) (σ j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hz : PowerSeries.derivative (R := AlgebraicClosure F) (σ j) = 0
      · simp [c, d, hz]
      · simp [c, d, hz]
    have hA : ∀ x : 𝓑.Index2 ⊕ 𝓑.Index2, ∃ V : (AlgebraicClosure F)[X][X], V ≠ 0 ∧ DegreeLe2 V N ∧
        V.eval₂ Polynomial.coeToPowerSeries.ringHom (Sum.elim c d x) = 0 := by
      rintro (j | j)
      · by_cases hz : PowerSeries.derivative (R := AlgebraicClosure F) (σ j) = 0
        · refine ⟨Polynomial.X, Polynomial.X_ne_zero, ⟨by rw [Polynomial.natDegree_X]; omega,
            fun i => ?_⟩, by simp [c, hz]⟩
          rw [Polynomial.coeff_X]
          split_ifs <;> simp
        · have := hSA F K P₀ 𝓑.t y (q j) (AlgebraicClosure F) (χ j) (g + g) m H (𝓑.s b) (ht j)
            (hs j b) (hy j) hSized2.model (degreeLe_of_le4 hSized2.degree (by omega))
            (degreeCompatible_pow_mul (hSized2.basis b.1).2 (by have := b.2.isLt; have := hSized2.hSuccDegreeLePow b.1; omega))
            (hChiSpec2 j) (hComponent10 j hz) ⟨W j, (hW j).1, (hW j).2.1, by rw [hCharpolyRoot j]; exact (hW j).2.2⟩
          simp only [Sum.elim_inl, c, hz, ↓reduceIte]
          exact this
      · obtain ⟨V, hV0, hAuxEq6, hImage10⟩ := h2 (σ j) ⟨W j, (hW j).1, (hW j).2.1, (hW j).2.2⟩
        exact ⟨V, hV0, degreeLe_of_le4 hAuxEq6 hGmLeN, hImage10⟩
    let eqv := Fintype.equivFin (𝓑.Index2 ⊕ 𝓑.Index2)
    let a : Fin (Fintype.card (𝓑.Index2 ⊕ 𝓑.Index2)) → PowerSeries (AlgebraicClosure F) :=
      fun i => Sum.elim c d (eqv.symm i)
    let p₀ : MvPolynomial (Fin (Fintype.card (𝓑.Index2 ⊕ 𝓑.Index2))) (AlgebraicClosure F) :=
      ∑ j, MvPolynomial.X (eqv (.inl j)) * MvPolynomial.X (eqv (.inr j)) - MvPolynomial.C (v b)
    have hp₀ : MvPolynomial.aeval a p₀ = ∑ j, c j * d j - PowerSeries.C (v b) := by
      simp [p₀, a]
    have hpZeroDegree : p₀.totalDegree ≤ 2 := by
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (by simp))
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      simp [MvPolynomial.totalDegree_X]
    have hBetaLeA := h3 _ a (Polynomial.X - Polynomial.C p₀) β
      (by have := hSized2.card_le; rw [Fintype.card_sum]; omega) (fun i => hA (eqv.symm i))
      (by rw [Polynomial.natDegree_X_sub_C]; omega)
      (fun k => by
        rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
        refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
        · split_ifs <;> simp
        · split_ifs
          · exact hpZeroDegree.trans hTwoPowBound
          · simp)
      (by
        rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
        exact Polynomial.X_sub_C_ne_zero _)
      (by
        rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
        change β - MvPolynomial.aeval a p₀ = 0
        rw [hp₀, hcd, sub_self])
    refine h1 β hBetaLeA ((pow_dvd_pow _ ?_).trans hdvd)
    have := iterated_growth_add_two_le_lift hLift2 g D₀ m hProductBound3
    rw [← hN, ← hDBound] at this
    omega
  exact supportFiberLimit hAlg F K 𝓑 (AlgebraicClosure F) (fun j => (q j).1) χ v ht hs (fun j => (hPlain j).1)
    hSized2.smooth hChiSpec2 (fun j f => by rw [hCharpolyRoot j]; exact hAlgebraMapD j f _)
    (fun j => by rw [hCharpolyRoot j]; exact hComponent10 j)
    (fun j => ⟨W j, (hW j).1, by rw [hCharpolyRoot j]; exact (hW j).2.2⟩)
    (fun b => by simp only [hCharpolyRoot]; exact hβ b)

end ArithmeticResults.Curves2
