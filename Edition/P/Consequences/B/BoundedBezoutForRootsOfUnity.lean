/- Reading edition
Bounds coefficients after reduction modulo Xʲ − 1, obtains a bounded nonzero integer
Bézout combination under a polynomial hypothesis, and proves compatibility of polynomial
evaluation with conjugation.
-/

module
public import P.Consequences.B.BoundedSpecializationAndFrameMonotonicity
public import P.Consequences.P.PeriodicDisplacementsModuloSubgroups

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open Polynomial ArithmeticCore.V.Vojta

namespace DifferenceMultipleFromPeriod

theorem modByMonic_mul_pow_sub_one {j : ℕ} (hj : j ≠ 0) (p : ℤ[X]) (k : ℕ) :
    (p * X ^ k) %ₘ (X ^ j - 1) = ∑ l ∈ Finset.range (p.natDegree + 1), C (p.coeff l) * X ^ ((l + k) % j) := by
  have hg : (X ^ j - 1 : ℤ[X]).Monic := by simpa using monic_X_pow_sub_C (1 : ℤ) hj
  rw [modByMonic_eq_of_dvd_sub hg (p₂ := ∑ l ∈ Finset.range (p.natDegree + 1), C (p.coeff l) * X ^ ((l + k) % j)),
    (modByMonic_eq_self_iff hg).2]
  · rw [show (X ^ j - 1 : ℤ[X]) = X ^ j - C 1 by rw [C_1], degree_X_pow_sub_C (Nat.pos_of_ne_zero hj),
      degree_lt_iff_coeff_zero]
    intro m hm
    rw [finsetSum_coeff]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [coeff_C_mul_X_pow, ite_eq_right]
    have := Nat.mod_lt (l + k) (Nat.pos_of_ne_zero hj)
    omega
  · rw [show p * X ^ k = ∑ l ∈ Finset.range (p.natDegree + 1), C (p.coeff l) * X ^ l * X ^ k by
      rw [← Finset.sum_mul, ← p.as_sum_range_C_mul_X_pow], ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun l _ => ?_
    rw [mul_assoc, ← pow_add, ← mul_sub]
    refine dvd_mul_of_dvd_right ?_ _
    rw [show (X : ℤ[X]) ^ (l + k) = X ^ ((l + k) % j) * (X ^ j) ^ ((l + k) / j) by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div], ← mul_sub_one]
    refine dvd_mul_of_dvd_right ?_ _
    simpa using sub_dvd_pow_sub_pow (X ^ j : ℤ[X]) 1 ((l + k) / j)

theorem coeff_cyclic_remainder_bound {j c : ℕ} (hj : j ≠ 0) {p : ℤ[X]} (hp : BoundedIntPolynomial c p) (k i : ℕ) :
    |((p * X ^ k) %ₘ (X ^ j - 1)).coeff i| ≤ (((c + 1) * c : ℕ) : ℤ) := by
  rw [modByMonic_mul_pow_sub_one hj, finsetSum_coeff]
  have hPointwise : ∀ l ∈ Finset.range (p.natDegree + 1), |(C (p.coeff l) * X ^ ((l + k) % j)).coeff i| ≤ (c : ℤ) := by
    intro l _
    rw [coeff_C_mul_X_pow]
    split_ifs
    · rw [Int.abs_eq_natAbs]; exact_mod_cast hp.2 l
    · simp
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hPointwise).trans ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact_mod_cast Nat.mul_le_mul_right c (Nat.succ_le_succ hp.1)

theorem exists_bounded_bezout_pow_sub_one {Φ : ℤ[X]} (hΦ : coprimeToCyclotomic Φ) {c j : ℕ} (hc : BoundedIntPolynomial c Φ) (hj : j ≠ 0) :
    ∃ (a b : ℤ[X]) (R : ℤ), R ≠ 0 ∧ R.natAbs ≤ j.factorial * ((c + 1) * c) ^ j ∧
      a * Φ + b * (X ^ j - 1) = C R := by
  classical
  have hg : (X ^ j - 1 : ℤ[X]).Monic := by simpa using monic_X_pow_sub_C (1 : ℤ) hj
  let pb := AdjoinRoot.powerBasis' hg
  have hdim : pb.dim = j := by
    rw [AdjoinRoot.powerBasis'_dim, show (X ^ j - 1 : ℤ[X]) = X ^ j - C 1 by rw [C_1], natDegree_X_pow_sub_C]
  let L := Algebra.leftMulMatrix pb.basis (AdjoinRoot.mk (X ^ j - 1) Φ)
  have hch : aeval (AdjoinRoot.mk (X ^ j - 1) Φ) L.charpoly = 0 := by
    apply Algebra.leftMulMatrix_injective pb.basis
    rw [← Polynomial.aeval_algHom_apply, map_zero]
    exact Matrix.aeval_self_charpoly L
  have hAuxBound6 : ∀ r : ℤ[X], aeval (AdjoinRoot.mk (X ^ j - 1) Φ) r = AdjoinRoot.mk (X ^ j - 1) (aeval Φ r) := by
    intro r
    rw [aeval_def, aeval_def, Polynomial.hom_eval₂]
    congr 1
  obtain ⟨b, hb⟩ : (X ^ j - 1 : ℤ[X]) ∣ Φ * aeval Φ L.charpoly.divX + C (L.charpoly.coeff 0) := by
    have h := hch
    rw [← X_mul_divX_add L.charpoly, map_add, map_mul, aeval_X, aeval_C, hAuxBound6, AdjoinRoot.algebraMap_eq] at h
    rw [← AdjoinRoot.mk_eq_zero, map_add, map_mul, AdjoinRoot.mk_C]
    exact h
  have hDetAux4 : L.det ≠ 0 := by
    obtain ⟨a₀, b₀, R₀, hR₀, h₀⟩ := hΦ j hj
    have e := congrArg (AdjoinRoot.mk (X ^ j - 1)) h₀
    rw [map_add, map_mul, map_mul, AdjoinRoot.mk_self, mul_zero, add_zero, AdjoinRoot.mk_C,
      ← AdjoinRoot.algebraMap_eq] at e
    have en := congrArg (Algebra.norm ℤ) e
    have hn : Algebra.norm ℤ (AdjoinRoot.mk (X ^ j - 1) Φ) = L.det := Algebra.norm_eq_matrix_det pb.basis _
    rw [map_mul, Algebra.norm_algebraMap_of_basis pb.basis, hn] at en
    intro h0
    rw [h0, mul_zero] at en
    exact pow_ne_zero _ hR₀ en.symm
  have hSign := Matrix.det_eq_sign_charpoly_coeff L
  refine ⟨-aeval Φ L.charpoly.divX, b, L.charpoly.coeff 0, fun h0 => hDetAux4 (by rw [hSign, h0, mul_zero]), ?_,
    by linear_combination -hb⟩
  have hEntryBound : ∀ i k, AbsoluteValue.abs (L i k) ≤ (((c + 1) * c : ℕ) : ℤ) := by
    intro i k
    change |Algebra.leftMulMatrix pb.basis (AdjoinRoot.mk (X ^ j - 1) Φ) i k| ≤ _
    rw [Algebra.leftMulMatrix_eq_repr_mul, PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen, ← AdjoinRoot.mk_X]
    dsimp only
    rw [← map_pow, ← map_mul]
    change |((AdjoinRoot.powerBasisAux' hg).repr _ i)| ≤ _
    have hr := AdjoinRoot.powerBasisAux'_repr_apply_to_fun hg (AdjoinRoot.mk (X ^ j - 1) (Φ * X ^ (k : ℕ))) i
    rw [AdjoinRoot.modByMonicHom_mk] at hr
    erw [hr]
    exact coeff_cyclic_remainder_bound hj hc _ _
  have hle := Matrix.det_le hEntryBound
  have hcard : Fintype.card (Fin pb.dim) = j := by rw [Fintype.card_fin, hdim]
  rw [hSign, hcard, AbsoluteValue.abs_apply, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul] at hle
  rw [← Int.ofNat_le, Int.natCast_natAbs]
  push_cast at hle ⊢
  rwa [nsmul_eq_mul] at hle

section Conjugate
variable {W : Type} [AddCommGroup W] {e e' f : Module.End ℤ W}

theorem conjugate_pow (h₁ : e' * e = 1) (h₂ : e * e' = 1) (n : ℕ) : (e' * f * e) ^ n = e' * f ^ n * e := by
  induction n with
  | zero => rw [pow_zero, pow_zero, mul_one, h₁]
  | succ n ih =>
    rw [pow_succ, ih, pow_succ]
    simp only [mul_assoc]
    rw [← mul_assoc e e', h₂, one_mul]

theorem aeval_int_conjugate (h₁ : e' * e = 1) (h₂ : e * e' = 1) (p : ℤ[X]) :
    aeval (e' * f * e) p = e' * aeval f p * e := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, mul_add, add_mul]
  | monomial n a =>
    rw [aeval_monomial, aeval_monomial, conjugate_pow h₁ h₂]
    simp only [← mul_assoc]
    rw [Algebra.commutes a e']

end Conjugate

theorem bounded_mul_X_sub_one {c : ℕ} {Φ : ℤ[X]} (hΦ : BoundedIntPolynomial c Φ) : BoundedIntPolynomial (2 * c + 1) (Φ * (X - C 1)) := by
  refine ⟨natDegree_mul_le.trans (by have := natDegree_X_sub_C_le (1 : ℤ); have := hΦ.1; omega), fun i => ?_⟩
  rw [mul_sub, mul_comm Φ, coeff_sub, mul_comm, C_1, mul_one]
  rcases i with _ | i
  · rw [coeff_mul_X_zero, zero_sub, Int.natAbs_neg]; have := hΦ.2 0; omega
  · rw [coeff_mul_X]
    have := Int.natAbs_sub_le (Φ.coeff i) (Φ.coeff (i + 1))
    have := hΦ.2 i; have := hΦ.2 (i + 1); omega

end DifferenceMultipleFromPeriod

open DifferenceMultipleFromPeriod in
theorem lift_bound_using_cyclic_bezout : DifferenceMultipleFromPeriod := by
  intro G G' hIndexJ hEval6 hOpenAux2 S g θ hab Ω _ _ _ _ _ _ P o ξ T Ψ F hDiff hFg
  classical
  have hG : Good G := hIndexJ.1
  obtain ⟨V, σ, Φ, hV, hVBound3, hSigmaF, hSigmaImage, hΦ, hΦs, hrel⟩ := hEval6 S g θ hab Ω P o ξ T Ψ F hDiff hFg
  have hComp2 : ∀ {i x : ℕ}, i ≤ 99 → x ≤ G^[i] g → x ≤ G' g := fun hi hx =>
    hx.trans ((hG.iterate_growth_le_tower hi le_rfl).trans ((hG.iterate_le_jump (n := 99)
      (by have := hG.add_le_iterate 99 g; omega)).trans (by simpa using hIndexJ.2 g)))
  set c := G g
  have hc1 : c ≤ G^[1] g := le_rfl
  have hcBound3 : c ≤ G^[2] g := hG.up hc1 (by norm_num)
  have hg1 : g ≤ 2 * c + 1 := by have := hG.lowerTail g; omega
  have hc3 : 2 * c + 1 ≤ G^[3] g := by
    have h3 : 3 * c ≤ G^[3] g := hG.val_prod_le_add (x := 3) (le_trans (by norm_num) (hG.thousand_le_iterate g)) hcBound3
    have := hG.lowerTail g
    omega
  set j := (G (2 * c + 1)).factorial
  have hjIterateLe : j ≤ G^[5] g := hG.factorial_le_growth (hG.growth_le_step hc3)
  have h1 : 1 ≤ G^[1] g := by have := hG.lowerTail g; change 1 ≤ G g; omega
  have hB : (c + 1) * c ≤ G^[5] g := hG.up (hG.val_prod_le_add (hG.val_add_le hc1 h1) hcBound3) (by norm_num)
  · have hR := hG.val_prod_le_add (hG.factorial_le_growth hjIterateLe) (hG.up (hG.twice_pow_le hB hjIterateLe) (by norm_num))
    have hPhiNeZero : Φ ≠ 0 := by
      rintro rfl
      obtain ⟨a, b, R, hR, h⟩ := hΦ 1 one_ne_zero
      have h1 := congrArg (Polynomial.eval 1) h
      have h2 : (0 : ℤ) = R := by simpa using h1
      exact hR h2.symm
    obtain ⟨a, b, R, hRBound, hRBound3, hab'⟩ := exists_bounded_bezout_pow_sub_one hΦ hΦs (Nat.factorial_ne_zero (G (2 * c + 1)))
    refine ⟨V, R.natAbs, hV.mono (hComp2 (i := 1) (by norm_num) hc1), hVBound3, Int.natAbs_ne_zero.2 hRBound,
      hComp2 (i := 7) (by norm_num) (hRBound3.trans hR), ?_⟩
    intro x w n hx hgen hn hfix τ hTauFix hResidue6
    have hstab : ∀ ρ : S.E ≃ₐ[S.k] S.E, (∀ t ∈ V, ρ t = t) → ∀ h ∈ Ψ.H, S.act2 ρ h ∈ Ψ.H :=
      fun ρ hρ h hh => ((Ψ.has_finite_field_model ρ fun t ht => hρ t (hVBound3 ht)) h).2.1 hh
    have hSumZero3 : ∀ ρ ∈ F.fixingSubgroup, (∀ t ∈ V, ρ t = t) →
        Polynomial.aeval (S.act2 σ) Φ (S.act2 ρ x - x) ∈ Ψ.H := fun ρ hRhoFix2 hRhoMem5 =>
      hrel x w n hx (hgen.mono (hComp2 (i := 1) (by norm_num) hc1)) hn hfix ρ hRhoFix2 hRhoMem5
    have hper : ∀ ρ ∈ F.fixingSubgroup, (∀ t ∈ V, ρ t = t) →
        (S.act2 σ ^ j) (S.act2 ρ x) - S.act2 ρ x ∈ Ψ.H := by
      intro ρ hRhoFix2 hRhoMem5
      have hInvFixes : ∀ t ∈ V, ρ⁻¹ t = t := fun t ht => by
        rw [AlgEquiv.aut_inv]; exact ρ.symm_apply_eq.2 (hRhoMem5 t ht).symm
      have e₁ : S.act2 ρ⁻¹ * S.act2 ρ = 1 := by rw [← S.arithmeticAction_mul_apply, inv_mul_cancel, S.arithmeticAction_one_apply]
      have e₂ : S.act2 ρ * S.act2 ρ⁻¹ = 1 := by rw [← S.arithmeticAction_mul_apply, mul_inv_cancel, S.arithmeticAction_one_apply]
      have hE : ∀ z, S.act2 ρ (S.act2 ρ⁻¹ z) = z := fun z => by
        rw [← Module.End.mul_apply, e₂, Module.End.one_apply]
      have hconj : S.act2 (ρ⁻¹ * σ * ρ) = S.act2 ρ⁻¹ * S.act2 σ * S.act2 ρ := by rw [S.arithmeticAction_mul_apply, S.arithmeticAction_mul_apply]
      have hx₁ : Polynomial.aeval (S.act2 (ρ⁻¹ * σ * ρ)) (Φ * (X - C 1)) x ∈ Ψ.H := by
        rw [hconj, aeval_int_conjugate e₁ e₂, Module.End.mul_apply, Module.End.mul_apply, map_mul, Module.End.mul_apply]
        refine hstab _ hInvFixes _ ?_
        have hd : Polynomial.aeval (S.act2 σ) (X - C 1 : ℤ[X]) (S.act2 ρ x) = (S.act2 (σ * ρ) x - x) - (S.act2 ρ x - x) := by
          rw [S.arithmeticAction_mul_apply]; simp
        rw [hd, map_sub]
        exact Ψ.H.sub_mem (hSumZero3 _ (F.fixingSubgroup.mul_mem hSigmaF hRhoFix2) fun t ht => by
          rw [AlgEquiv.mul_apply, hRhoMem5 t ht, hSigmaImage t ht]) (hSumZero3 ρ hRhoFix2 hRhoMem5)
      have hd := hOpenAux2 S (2 * c + 1) θ (hab.1.mono hg1) Ω P o ξ T (Ψ.mono hg1) (ρ⁻¹ * σ * ρ) (Φ * (X - C 1)) x w
        (fun t ht => by
          have ht' := hVBound3 ht
          rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hRhoMem5 t ht', hSigmaImage t ht', hInvFixes t ht'])
        (mul_ne_zero hPhiNeZero (X_sub_C_ne_zero 1)) (bounded_mul_X_sub_one hΦs) hx
        (hgen.mono (hComp2 (i := 4) (by norm_num) (hG.growth_le_step hc3))) hx₁
      change (S.act2 (ρ⁻¹ * σ * ρ) ^ j) x - x ∈ Ψ.H at hd
      rw [hconj, conjugate_pow e₁ e₂] at hd
      have := hstab ρ hRhoMem5 _ hd
      rwa [map_sub, Module.End.mul_apply, Module.End.mul_apply, hE] at this
    have h₁ := hper τ hTauFix hResidue6
    have h₀ := hper 1 (one_mem _) fun t _ => rfl
    rw [S.arithmeticAction_one_apply, Module.End.one_apply] at h₀
    have h₂ : (S.act2 σ ^ j) (S.act2 τ x - x) - (S.act2 τ x - x) ∈ Ψ.H := by
      rw [map_sub]
      convert Ψ.H.sub_mem h₁ h₀ using 1
      abel
    have hR3 := torsionCosetAssembly.zsmul_mem_of_polynomial_bezout Ψ.H (hstab σ hSigmaImage) hab' (hSumZero3 τ hTauFix hResidue6) h₂
    have hEstimate20 : ((R.natAbs : ℤ)) • (S.act2 τ x - x) ∈ Ψ.H := by
      rcases Int.natAbs_eq R with h | h
      · rwa [← h]
      · rw [show (R.natAbs : ℤ) = -R by omega, neg_zsmul]
        exact Ψ.H.neg_mem hR3
    rwa [natCast_zsmul] at hEstimate20

end ArithmeticResults.LogCotangent2
