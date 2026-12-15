/- Reading edition
Identifies coefficients of translated Witt polynomials with evaluations of their
derivative operators and combines quotient compatibility with growth estimates.
-/

import P.ExplicitBounds.W.WittChartTaylorCoefficientBounds

noncomputable section
namespace ArithBounds.ProjectiveEstimates.OrderedLevels
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ProjectiveEstimates.WittConstructions
  ProjectiveEstimates.WittConstructions.WittExtension ProjectiveEstimates.WittConstructions.WittSubstitution
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)
open WittChartTaylor

private theorem mul_mul_le_forward_of_le_growth {a : ℕ} {G G' : ℕ → ℕ} (h : ForwardStep a G G') {g n t N : ℕ} (hN : N ≤ G g) :
    n * N * t ≤ G' (g + n + t) := by
  obtain ⟨⟨hmono, hGrowth⟩, hGrowthAux⟩ := h
  have hsq : ∀ y, y * y ≤ G y := fun y => by
    have h1 : y * y ≤ (a + y + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    have h2 : (a + y + 2) ^ 2 ≤ (a + y + 2) ^ (a + 10) ^ 2 :=
      Nat.pow_le_pow_right (by omega) (le_trans (by norm_num : 2 ≤ 10 ^ 2)
          (Nat.pow_le_pow_left (by omega) 2))
    exact h1.trans (h2.trans (hGrowth y))
  have hIdLeG : id ≤ G := fun y => (Nat.le_mul_self y).trans (hsq y)
  have h1 : n * t ≤ G (g + n + t) :=
    (Nat.mul_le_mul (by omega : n ≤ g + n + t) (by omega : t ≤ g + n + t)).trans (hsq _)
  have h2 : N ≤ G (g + n + t) := hN.trans (hmono (by omega))
  have h4 : G (G (g + n + t)) ≤ G^[9] (g + n + t) := by
    rw [show G^[9] (g + n + t) = G^[7] (G^[2] (g + n + t)) by rw [← Function.iterate_add_apply]]
    exact Function.id_le_iterate_of_id_le hIdLeG 7 (G^[2] (g + n + t))
  calc n * N * t = (n * t) * N := by ring
    _ ≤ G (g + n + t) * G (g + n + t) := Nat.mul_le_mul h1 h2
    _ ≤ G (G (g + n + t)) := hsq _
    _ ≤ G^[9] (g + n + t) := h4
    _ ≤ G' (g + n + t) := hGrowthAux _

section Shift
variable {p : ℕ} [Fact p.Prime] {s n t : ℕ} {S : Type} [CommRing S] [Algebra (PrimeFieldClosure p) S]

private theorem ev_translation_mod_ideal (T : CoordinateFamily p (Fin s) S) (N : CoordPolynomial
    (PrimeFieldClosure p) fun _ : Fin s => n) :
    ev (PrimeFieldClosure p) _
        ((fun i => WittConstructions.WittExtension.truncatedWittMap p S s n t (T i)) +
            WittConstructions.WittExtension.truncatedWittVariables p S
            s n t) N =
      Ideal.Quotient.mk _ (ev (PrimeFieldClosure p) _ (CoordinateFamily.map C T + wittVariables p _ S) N) := by
  have e : (fun i => WittConstructions.WittExtension.truncatedWittMap p S s n t (T i)) +
      WittConstructions.WittExtension.truncatedWittVariables p
      S s n t =
      CoordinateFamily.map (Ideal.Quotient.mkₐ (PrimeFieldClosure p) (WittConstructions.WittExtension.truncationIdeal p S s n t) :
        (CoordPolynomial S fun _ : Fin s => n) →+* WittConstructions.WittExtension.TruncatedRing p S s n t)
            (CoordinateFamily.map C T + wittVariables p _ S) := by
    rw [CoordinateFamily.map_add2]
    congr 1
  rw [e, ← ev_map_eq, Ideal.Quotient.mkₐ_eq_mk]

private theorem coeff_translation_eq_ev_derivative (T : CoordinateFamily p (Fin s) S) (N : CoordPolynomial
    (PrimeFieldClosure p) fun _ : Fin s => n)
    (J : WittMultiIndex fun _ : Fin s => n) :
    (ev (PrimeFieldClosure p) _ (CoordinateFamily.map C T + wittVariables p _ S) N).coeff J =
        ev (PrimeFieldClosure p) _ T (D p _ J N) := by
  classical
  rw [ev_add_taylor (CoordinateFamily.map C T) (wittVariables p _ S) N (s := insert J (wittAdditionPullback p _
      (PrimeFieldClosure p) N).support)
    (Finset.subset_insert _ _), coeff_sum, Finset.sum_eq_single J]
  · rw [WittConstructions.WittExtension.ev_wittVariables, map_monomial, map_one, WittConstructions.WittExtension.ev_map_C,
      coeff_C_mul, coeff_monomial]
    simp
  · intro I _ hI
    rw [WittConstructions.WittExtension.ev_wittVariables, map_monomial, map_one, WittConstructions.WittExtension.ev_map_C,
        coeff_C_mul, coeff_monomial]
    simp [hI]
  · intro h
    exact absurd (Finset.mem_insert_self _ _) h
end Shift

theorem translated_witt_forward_bound : operatorsFromWittPerturbations := by
  intro clear a G G' hClearProp hUniversal2 γ Φ _ _ s 𝓜 I n t g hvalid hn
  obtain ⟨fiberSumTensor, hcomp, hBounded⟩ := hvalid
  obtain ⟨N, hNG, hN⟩ := hUniversal2 γ Φ Unit s 𝓜 I g fiberSumTensor hcomp hBounded
  refine ⟨n * N * t, mul_mul_le_forward_of_le_growth hClearProp hNG, fun p _ c hc => ?_⟩
  obtain ⟨ρ, hρ, hRhoProp⟩ := hN p (PrimeFieldClosure p) n (t + 1) c hn hc
  have hRhoCoeffMem : ∀ f, ∀ j < n, ∀ J, ((ρ f).coeff j).coeff J ∈ weightAtMost p _ (PrimeFieldClosure p) 1 ((N :
      ℝ) * indexWeight p 1 J) :=
    fun f j hj J => (hρ f j hj).2 J
  have hWittFamilySpec : ∀ (S : Type) [CommRing S] [Algebra (PrimeFieldClosure p) S] (T : CoordinateFamily p (Fin s) S)
      (Θ : WittVector p S)
      (v : CoordinateFamily p Φ S), isWittFrameRealization 𝓜 p c T Θ v →
          ∃ (theta3 : WittVector p (WittConstructions.WittExtension.TruncatedRing p S
          s n t))
        (v' : CoordinateFamily p Φ (WittConstructions.WittExtension.TruncatedRing p S s n t)),
        isWittFrameRealization 𝓜 p c
            ((fun i => WittConstructions.WittExtension.truncatedWittMap p S s n t (T i)) +
                WittConstructions.WittExtension.truncatedWittVariables
                p S s n t) theta3 v' ∧
        ∀ g, Construction6.coeffsAgreeBelow n (v' g) (WittConstructions.WittExtension.truncatedWittMap p S s n t (v g) *
          WittConstructions.WittExtension.perturbedFamily ρ
              (fun g => WittConstructions.WittExtension.truncatedWittMap p S s n t (v g))
                  (WittConstructions.WittExtension.truncatedWittVariables p S s n t) g) := by
    intro S _ _ T Θ v hSpec26
    have hc' : ∀ g, WittConstructions.WittExtension.truncatedWittMap p S s n t (WittVector.map (algebraMap (PrimeFieldClosure p) S) (c
        g)) =
        WittVector.map (algebraMap (PrimeFieldClosure p) (WittConstructions.WittExtension.TruncatedRing p S s n t)) (c g) :=
            fun g => by
      ext j
      simp only [WittConstructions.WittExtension.truncatedWittMap, WittVector.map_coeff]
      exact (IsScalarTower.algebraMap_apply (PrimeFieldClosure p) S (WittConstructions.WittExtension.TruncatedRing p S s n t)
          _).symm
    have hPoint := WittConstructions.WittExtension.relation_map 𝓜 (WittConstructions.WittExtension.truncatedWittMap p S s n t) hSpec26
    simp only [hc'] at hPoint
    have hHighWeight : ∀ J' : WittMultiIndex fun _ : Fin s => n, ((t + 1 : ℕ) : ℝ) ≤ indexWeight p 1 J' →
        ev (PrimeFieldClosure p) _ (WittConstructions.WittExtension.truncatedWittVariables p S s n t) (monomial J' 1) = 0 :=
            fun J' hJ' => by
      rw [WittConstructions.WittExtension.ev_truncatedWittVariables, map_monomial, map_one]
      exact Ideal.Quotient.eq_zero_iff_mem.2
          (Ideal.subset_span ⟨J', by push_cast at hJ'; exact hJ', rfl⟩)
    exact hRhoProp (WittConstructions.WittExtension.TruncatedRing p S s n t)
        (fun i => WittConstructions.WittExtension.truncatedWittMap p S s n t (T i))
      (WittConstructions.WittExtension.truncatedWittVariables p S s n t) (WittConstructions.WittExtension.truncatedWittMap p S s n t Θ)
          (fun f => WittConstructions.WittExtension.truncatedWittMap p S s n t (v f)) hPoint hHighWeight
  refine ⟨fun J P => mulSubstCoeff p s n ρ J P, fun J hJ2 => ⟨fun k P hP => ?_, ?_, ?_⟩⟩
  · have h := mul_subst_coeff_mem_weight_at_most hn hRhoCoeffMem J hJ2 hP
    refine mem_weightAtMost_iff.2 fun b hb => ((mem_weightAtMost_iff.1 h) b hb).trans ?_
    have hle : N * t ≤ n * N * t := by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ hn
    push_cast
    have hle' : ((N * t : ℕ) : ℝ) ≤ ((n * N * t : ℕ) : ℝ) := by exact_mod_cast hle
    push_cast at hle'
    linarith
  · intro η ψ ζ _ _ 𝒞 b E k P hP f
    obtain ⟨R, hR, hRProp⟩ := hP f
    have hY := homogeneous_taylor_weight_bound (s := s) hn hRhoCoeffMem 𝒞 𝓜.inv b E f hR
    have hH : ∀ a, ((homogeneousTaylorPolynomial p s n 𝒞 𝓜.inv b E ρ f R).coeff J).coeff a ∈
        weightAtMost p _ (PrimeFieldClosure p) 1 ((N * t : ℕ) : ℝ) ∧ ((k : ℤ) * (p : ℤ) ^ (n - 1) <
                WittConstructions.WittSubstitution.pWeight p a →
          ((homogeneousTaylorPolynomial p s n 𝒞 𝓜.inv b E ρ f R).coeff J).coeff a = 0) :=
      fun a => ⟨mem_weightAtMost_iff.2 fun b hb => ((mem_weightAtMost_iff.1 (hY J a).1) b hb).trans (by
        push_cast
        exact mul_le_mul_of_nonneg_left hJ2 (Nat.cast_nonneg N)), (hY J a).2⟩
    obtain ⟨R', hRPrimeMem, hRPrimeProp⟩ := clear_chart_tower_coefficients clear hn 𝒞 𝓜.inv f (N * t) k _ hH
    refine ⟨R', by rwa [← Nat.mul_assoc] at hRPrimeMem, ?_⟩
    intro S _ _ T Θ v u hSpec26
    obtain ⟨theta3, v', hThetaMem10, hv'⟩ := hWittFamilySpec S T Θ v hSpec26
    have hCompose := hRProp (WittConstructions.WittExtension.TruncatedRing p S s n t) _ theta3 v'
      (fun j => Units.map (WittConstructions.WittExtension.truncatedWittMap p S s n t :
          WittVector p S →* WittVector p (WittConstructions.WittExtension.TruncatedRing p S s n t)) (u j)) hThetaMem10
    rw [ev_perturbed_family v hv', homogeneous_eval_perturbed_chart hn 𝒞 𝓜.inv b E v u hv' f R, eval_taylor_quotient_eq_mk,
      eval_taylor_quotient_eq_mk, ← WittConstructions.WittExtension.mk_C_eq_algebraMap, ← map_mul] at hCompose
    have hcoeff := WittConstructions.WittExtension.coeff_eq_of_mk_eq hCompose hJ2
    rw [coeff_map, coeff_C_mul, coeff_map, RingHom.coe_coe, RingHom.coe_coe,
        eval_witt_tower_diagonal] at hcoeff
    have hh := (fiberSumTensor (WittVector p S) _ T Θ v (WittConstructions.WittExtension.vanishes_map _ hc) hSpec26.1 hSpec26.2.1
        hSpec26.2.2).2.1 f.2
    have hinv : (v f.2).coeff 0 * (v (𝓜.inv f.2)).coeff 0 = 1 := by
      rw [← WittVector.mul_coeff_zero, hh, WittVector.one_coeff_zero]
    have hCoeffPow : (v f.2 ^ (n * N * t)).coeff 0 = (v f.2).coeff 0 ^ (n * N * t) := by
      simp only [← WittVector.constantCoeff_apply, map_pow]
    have hab : ((v f.2).coeff 0 ^ (n * N * t)) ^ p ^ (n - 1) *
        ((v (𝓜.inv f.2)).coeff 0 ^ p ^ (n - 1)) ^ (n * (N * t)) = 1 := by
      rw [← Nat.mul_assoc, ← pow_mul, ← pow_mul, mul_comm (n * N * t) (p ^ (n - 1)), ← mul_pow,
          hinv, one_pow]
    change ev (PrimeFieldClosure p) _ v (diagonalEval p Φ n _) = _
    rw [hcoeff, leadingProduct, hRPrimeProp S v u, chart_factor_add_degree, WittVector.mul_coeff_zero, hCoeffPow]
    linear_combination (-((𝒞.homogeneousFactor b E v u f).coeff 0 ^ p ^ (n - 1) *
      evalWittTower n v (𝒞.extendedCoordinates 𝓜.inv v u f)
          ((homogeneousTaylorPolynomial p s n 𝒞 𝓜.inv b E ρ f R).coeff J))) * hab
  · intro hUniversal3 P P' heightBoundProd S _ _ T Θ v hSpec26
    obtain ⟨theta3, v', hThetaMem10, hv'⟩ := hWittFamilySpec S T Θ v hSpec26
    have h := heightBoundProd _ _ theta3 v' hThetaMem10
    rw [ev_perturbed_family v hv', ev_perturbed_family v hv', ← map_mul, ev_translation_mod_ideal, eval_taylor_quotient_eq_mk] at h
    have hcoeff := WittConstructions.WittExtension.coeff_eq_of_mk_eq h hJ2
    rw [coeff_translation_eq_ev_derivative, coeff_map, coeff_mul, map_sum] at hcoeff
    rw [hcoeff]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_mul, RingHom.coe_coe, eval_witt_tower_diagonal, eval_witt_tower_diagonal]
    rfl

end ArithBounds.ProjectiveEstimates.OrderedLevels
