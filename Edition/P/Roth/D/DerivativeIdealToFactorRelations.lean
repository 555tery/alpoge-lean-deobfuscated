/- Reading edition
Combines a bounded Frobenius certificate in a derivative ideal with degree and weight
hypotheses to express a Frobenius-lifted homogeneous form through factor constraint
relations with controlled exponents and thresholds.
-/

module
public import P.Roth.F.FactorAuxiliaryAndCountingReductions
public import P.Roth.W.WeightFiltrationRenamingLemmas
public import P.CoordinateModels.F.FrobeniusDescentForWittPolynomials
import P.CoordinateModels.D.DepthReductionViaFrobeniusEmbedding

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

private theorem witt_submodule_mul_le_mul {ι : Type} {K : Type} [Field K] {dep : ι → ℕ} {M N M' N' : Submodule K (CoordPolynomial K dep)}
    (hM : M ≤ M') (hN : N ≤ N') : M * N ≤ M' * N' :=
  Submodule.mul_le.2 fun m hm x hx => Submodule.mul_mem_mul (hM hm) (hN hx)

theorem deriv_ideal_to_factor_relations (hB : BinaryHomogeneousBezout) {p : ℕ} [Fact p.Prime] {n k R K e H δ t₀ : ℕ}
    {c lam s γ₀ : ℝ} {F : MvPolynomial (Fin 2) ℤ} {Q : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n)}
    {f : MvPolynomial (Fin 2) (PrimeCoordinates.PrimeFieldClosure p)} {τ : FactorSystemVar R → ℝ} (hn : 1 ≤ n) (hfNeZero2 : f ≠ 0)
    (hf : f.IsHomogeneous δ) (hδ : δ + K ≤ H) (hk : 5 * H + e ≤ k) (hQ : Q ∈ exactWeight p (binaryDepth n) (PrimeCoordinates.PrimeFieldClosure p) 1 e)
    (hFrobeniusMem2 : wittFrobeniusSubstitution p (binaryDepth n) (PrimeCoordinates.PrimeFieldClosure p) f ∈ derivativeIdeal p c Q)
    (h0 : ∀ I : WittMultiIndex (binaryDepth n), indexWeight p 1 I ≤ c →
      ∃ P ∈ null p (PrimeCoordinates.PrimeFieldClosure p) n k (wittFactorRelations p n R F) τ (rothVanishingThresholds γ₀ (lam * (4 * H * (1 + s))))
          (fun j f => wittFrobeniusSubstitution p _ _ (MvPolynomial.map (Int.castRingHom _) (factorConstraintPolynomials R j f)) ^
            factorConstraintExponents R (n - 1) K (3 * H) t₀ j f) 1,
        renameBinaryToFactorSystem p n R (wittFrobeniusSubstitution p (binaryDepth n) (PrimeCoordinates.PrimeFieldClosure p) (X 1) ^ K * D p (PrimeCoordinates.PrimeFieldClosure p) I Q) - P ∈
          relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n (K + e) (wittFactorRelations p n R F) *
            weightAtMost p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p) 1 (K + e))
    (hTauNonneg : τ (Sum.inl 0) ≤ (1 + s) * lam) (hτ1 : τ (Sum.inl 1) ≤ (1 + s) * lam) :
    wittFrobeniusSubstitution p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p) (X (Sum.inl 0) * X (Sum.inl 1)) ^ (2 * H) ∈
      null p (PrimeCoordinates.PrimeFieldClosure p) n k (wittFactorRelations p n R F) τ (rothVanishingThresholds γ₀ (lam * (4 * H * (1 + s))))
        (fun j f => wittFrobeniusSubstitution p _ _ (MvPolynomial.map (Int.castRingHom _) (factorConstraintPolynomials R j f)) ^
          factorConstraintExponents R (n - 1) K (3 * H) t₀ j f) 2 := by
  have hBoundLeK : (5 * H + e : ℝ) ≤ k := by exact_mod_cast hk
  have hH : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hnNonneg : 0 < n := hn
  have hFrobeniusX : ∀ l : FactorSystemVar R, wittFrobeniusSubstitution p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p) (X l) =
      X (⟨(l, 0), hnNonneg⟩ : CoordIndex fun _ : FactorSystemVar R => n) ^ p ^ (n - 1) := fun l => by
    rw [wittFrobeniusSubstitution, aeval_X, PolynomialElimination.witt_variable_coeff_of_lt (p := p) (dep := fun _ : FactorSystemVar R => n) ⟨(l, 0), hnNonneg⟩]
    rfl
  have hExpandEq : ∀ ω : FactorSystemVar R → ℝ,
      wittFrobeniusSubstitution p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p) (X (Sum.inl 0) * X (Sum.inl 1)) ^ (2 * H) ∈
        exactWeight p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p) ω (((2 * H : ℕ) : ℝ) * (ω (Sum.inl 0) + ω (Sum.inl 1))) :=
    fun ω => by
      rw [map_mul]
      exact weightedHomog_pow_mem (weightedHomog_mul_mem (frobeniusLift_X_mem_exactWeight2 ω (l := Sum.inl 0) hn) (frobeniusLift_X_mem_exactWeight2 ω (l := Sum.inl 1) hn)) _
  have hEmbedding : ∀ g : MvPolynomial (Fin 2) (PrimeCoordinates.PrimeFieldClosure p), renameBinaryToFactorSystem p n R (wittFrobeniusSubstitution p (binaryDepth n) (PrimeCoordinates.PrimeFieldClosure p) g) =
      wittFrobeniusSubstitution p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p) (rename (binaryVarEmbedding R) g) := fun g => by
    have h : (renameBinaryToFactorSystem p n R).comp (wittFrobeniusSubstitution p (binaryDepth n) (PrimeCoordinates.PrimeFieldClosure p)) =
        (wittFrobeniusSubstitution p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p)).comp (rename (binaryVarEmbedding R)) := by
      refine algHom_ext fun i => ?_
      rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, hFrobeniusX,
        wittFrobeniusSubstitution, aeval_X, PolynomialElimination.witt_variable_coeff_of_lt (p := p) (dep := binaryDepth n) ⟨(i, 0), hnNonneg⟩, map_pow, renameBinaryToFactorSystem]
      exact congrArg (· ^ p ^ (n - 1)) (rename_X _ _)
    exact DFunLike.congr_fun h g
  have hWeightAux13 : ∀ {γ : ℝ} {P : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n)}, P ∈ weightAtMost p (binaryDepth n) (PrimeCoordinates.PrimeFieldClosure p) 1 γ →
      renameBinaryToFactorSystem p n R P ∈ weightAtMost p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p) 1 γ := fun hP =>
    SevenSlotEmbedding.rename_mem_weightedSubmodule (φ := binaryVarEmbedding R) (fun _ => rfl) hP
  have hmono : ∀ {γ γ' : ℝ} {P : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : FactorSystemVar R => n}, γ ≤ γ' →
      P ∈ weightAtMost p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p) 1 γ →
      P ∈ weightAtMost p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p) 1 γ' := fun h hP =>
    mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hP a ha).trans h
  have core : ∀ a : MvPolynomial (Fin 2) (PrimeCoordinates.PrimeFieldClosure p), a.totalDegree ≤ 4 * H →
      renameBinaryToFactorSystem p n R (wittFrobeniusSubstitution p (binaryDepth n) (PrimeCoordinates.PrimeFieldClosure p) (a * (X 1 ^ (H - δ) * f))) ∈
        (relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n k (wittFactorRelations p n R F) ⊔
          null p (PrimeCoordinates.PrimeFieldClosure p) n k (wittFactorRelations p n R F) τ (rothVanishingThresholds γ₀ (lam * (4 * H * (1 + s))))
            (fun j f => wittFrobeniusSubstitution p _ _ (MvPolynomial.map (Int.castRingHom _) (factorConstraintPolynomials R j f)) ^
              factorConstraintExponents R (n - 1) K (3 * H) t₀ j f) 1) *
          weightAtMost p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p) 1 k := by
    intro a ha
    have hfe : wittFrobeniusSubstitution p (binaryDepth n) (PrimeCoordinates.PrimeFieldClosure p) f ∈ exactWeight p (binaryDepth n) (PrimeCoordinates.PrimeFieldClosure p) 1 δ :=
      homogeneous_lift_exactWeight (fun _ => hn) hf
    have hMain := mem_span_derivative_products hQ hfe hFrobeniusMem2
    set c₀ := wittFrobeniusSubstitution p (binaryDepth n) (PrimeCoordinates.PrimeFieldClosure p) (X 1 ^ (H - δ) * a) with hc₀
    have heq : wittFrobeniusSubstitution p (binaryDepth n) (PrimeCoordinates.PrimeFieldClosure p) (a * (X 1 ^ (H - δ) * f)) =
        c₀ * wittFrobeniusSubstitution p (binaryDepth n) (PrimeCoordinates.PrimeFieldClosure p) f := by
      rw [hc₀, ← map_mul]
      congr 1
      ring
    rw [heq]
    generalize wittFrobeniusSubstitution p (binaryDepth n) (PrimeCoordinates.PrimeFieldClosure p) f = B at hMain ⊢
    induction hMain using Submodule.span_induction with
    | zero => rw [mul_zero, map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [mul_add c₀, map_add]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx => rw [mul_smul_comm, map_smul]; exact Submodule.smul_mem _ r hx
    | mem x hx =>
      obtain ⟨I, hI, A, hA, rfl⟩ := hx
      obtain ⟨P, hP, hR⟩ := h0 I hI
      set C := renameBinaryToFactorSystem p n R (wittFrobeniusSubstitution p (binaryDepth n) (PrimeCoordinates.PrimeFieldClosure p) (X 1 ^ (H - δ - K) * a) * A) with hC
      have hPowSplit : (X 1 : MvPolynomial (Fin 2) (PrimeCoordinates.PrimeFieldClosure p)) ^ (H - δ) = X 1 ^ K * X 1 ^ (H - δ - K) := by
        rw [← pow_add]
        congr 1
        omega
      have hsplit : renameBinaryToFactorSystem p n R (c₀ * (D p (PrimeCoordinates.PrimeFieldClosure p) I Q * A)) =
          renameBinaryToFactorSystem p n R (wittFrobeniusSubstitution p (binaryDepth n) (PrimeCoordinates.PrimeFieldClosure p) (X 1) ^ K * D p (PrimeCoordinates.PrimeFieldClosure p) I Q) * C := by
        rw [hC, ← map_mul (renameBinaryToFactorSystem p n R), hc₀, hPowSplit]
        congr 1
        simp only [map_mul, map_pow]
        ring
      have hDegreeAux5 : C ∈ weightAtMost p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p) 1 ((5 * H - K : ℕ) : ℝ) := by
        refine hWeightAux13 (mem_weightAtMost_iff.2 fun b hb => (mem_weightAtMost_iff.1 (mul_mem_weightAtMost (frobenius_lift_mem_weight_at_most2 (fun _ => hn)
          (m := H - δ - K + 4 * H) ?_) hA) b hb).trans ?_)
        · exact (totalDegree_mul _ _).trans (add_le_add (totalDegree_X_pow _ _).le ha)
        · rw [← Nat.cast_add]
          exact Nat.cast_le.2 (by omega)
      rw [hsplit, ← sub_add_cancel (renameBinaryToFactorSystem p n R (wittFrobeniusSubstitution p (binaryDepth n) (PrimeCoordinates.PrimeFieldClosure p) (X 1) ^ K *
        D p (PrimeCoordinates.PrimeFieldClosure p) I Q)) P, add_mul]
      refine Submodule.add_mem _ ?_ ?_
      · have h1 := mul_mem_mul_weight_at_most2 hR hDegreeAux5
        have h2 : relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n (K + e) (wittFactorRelations p n R F) *
            weightAtMost p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p) 1 ((K : ℝ) + e + ((5 * H - K : ℕ) : ℝ)) ≤
            relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n k (wittFactorRelations p n R F) *
              weightAtMost p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p) 1 k :=
          witt_submodule_mul_le_mul (relation_space_mono2 _ (by omega)) fun x hx => hmono (by
            have : K + e + (5 * H - K) ≤ k := by omega
            exact_mod_cast this) hx
        exact witt_submodule_mul_le_mul le_sup_left le_rfl (h2 h1)
      · refine Submodule.mul_mem_mul (Submodule.mem_sup_right hP) (hmono ?_ hDegreeAux5)
        have : 5 * H - K ≤ k := by omega
        exact_mod_cast this
  obtain ⟨⟨a, b, ha, hb, hab⟩, ⟨a', b', ha', hb', hab'⟩⟩ := hB (PrimeCoordinates.PrimeFieldClosure p) f δ H hfNeZero2 hf (by omega)
  have place : ∀ (w : Fin 2) (a b : MvPolynomial (Fin 2) (PrimeCoordinates.PrimeFieldClosure p)), a.totalDegree ≤ 4 * H →
      b.totalDegree ≤ 4 * H → (X 0 * X 1) ^ (2 * H) = a * (X 1 ^ (H - δ) * f) + b * X w ^ (3 * H) →
      wittFrobeniusSubstitution p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p) (X (Sum.inl 0) * X (Sum.inl 1)) ^ (2 * H) ∈
        (Submodule.span (PrimeCoordinates.PrimeFieldClosure p)
            {wittFrobeniusSubstitution p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p) (X (binaryVarEmbedding R w)) ^ (3 * H)} ⊔
          relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n k (wittFactorRelations p n R F) ⊔
          null p (PrimeCoordinates.PrimeFieldClosure p) n k (wittFactorRelations p n R F) τ (rothVanishingThresholds γ₀ (lam * (4 * H * (1 + s))))
            (fun j f => wittFrobeniusSubstitution p _ _ (MvPolynomial.map (Int.castRingHom _) (factorConstraintPolynomials R j f)) ^
              factorConstraintExponents R (n - 1) K (3 * H) t₀ j f) 1) *
          weightAtMost p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p) 1 k := by
    intro w a b ha hb hw
    have hE : wittFrobeniusSubstitution p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p) (X (Sum.inl 0) * X (Sum.inl 1)) ^ (2 * H) =
        renameBinaryToFactorSystem p n R (wittFrobeniusSubstitution p (binaryDepth n) (PrimeCoordinates.PrimeFieldClosure p) (a * (X 1 ^ (H - δ) * f))) +
          wittFrobeniusSubstitution p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p) (X (binaryVarEmbedding R w)) ^ (3 * H) *
            renameBinaryToFactorSystem p n R (wittFrobeniusSubstitution p (binaryDepth n) (PrimeCoordinates.PrimeFieldClosure p) b) := by
      have e1 : wittFrobeniusSubstitution p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p) (X (Sum.inl 0) * X (Sum.inl 1)) ^ (2 * H) =
          renameBinaryToFactorSystem p n R (wittFrobeniusSubstitution p (binaryDepth n) (PrimeCoordinates.PrimeFieldClosure p) ((X 0 * X 1) ^ (2 * H))) := by
        rw [hEmbedding]
        simp only [map_pow, map_mul, rename_X]
        rfl
      have e2 : renameBinaryToFactorSystem p n R (wittFrobeniusSubstitution p (binaryDepth n) (PrimeCoordinates.PrimeFieldClosure p) (X w ^ (3 * H))) =
          wittFrobeniusSubstitution p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p) (X (binaryVarEmbedding R w)) ^ (3 * H) := by
        rw [hEmbedding]
        simp only [map_pow, rename_X]
      rw [e1, hw, map_add, map_add, map_mul (wittFrobeniusSubstitution p (binaryDepth n) (PrimeCoordinates.PrimeFieldClosure p)) b, map_mul (renameBinaryToFactorSystem p n R), e2]
      ring
    rw [hE]
    refine Submodule.add_mem _ (witt_submodule_mul_le_mul (sup_le_sup_right le_sup_right _) le_rfl (core a ha)) ?_
    refine Submodule.mul_mem_mul
      (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
      (hmono ?_ (hWeightAux13 (frobenius_lift_mem_weight_at_most2 (fun _ => hn) hb)))
    have : 4 * H ≤ k := by omega
    exact_mod_cast this
  have hXsAux : wittFrobeniusSubstitution p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p) (X (Sum.inl 0) * X (Sum.inl 1)) ^ (2 * H) ∈
      weightAtMost p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p) 1 k :=
    mem_weightAtMost_iff.2 fun a ha => (mem_exactWeight_iff.1 (hExpandEq 1) a ha).le.trans (by
      simp only [Pi.one_apply]
      push_cast
      nlinarith)
  refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨hXsAux, ?_⟩, ?_⟩)
  · refine mem_weightAtMost_iff.2 fun a ha => (mem_exactWeight_iff.1 (hExpandEq τ) a ha).le.trans ?_
    show ((2 * H : ℕ) : ℝ) * (τ (Sum.inl 0) + τ (Sum.inl 1)) ≤ lam * (4 * H * (1 + s))
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add hTauNonneg hτ1) (by positivity : (0 : ℝ) ≤ 2 * H)]
  · refine (Submodule.mem_iInf _).2 (Sum.forall.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, fun e' => ?_⟩)
    · have h := place 0 a' b' ha' hb' hab'
      have hU : wittFrobeniusSubstitution p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p)
          (MvPolynomial.map (Int.castRingHom _) (factorConstraintPolynomials R 1 (Sum.inl 0))) ^
            factorConstraintExponents R (n - 1) K (3 * H) t₀ 1 (Sum.inl 0) =
          wittFrobeniusSubstitution p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p) (X (binaryVarEmbedding R 0)) ^ (3 * H) := by
        show wittFrobeniusSubstitution p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p)
          (MvPolynomial.map (Int.castRingHom _) (X (Sum.inl 0))) ^ (3 * H) = _
        rw [map_X]
        rfl
      rw [← hU] at h
      exact h
    · have h := place 1 a b ha hb hab
      have hU : wittFrobeniusSubstitution p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p)
          (MvPolynomial.map (Int.castRingHom _) (factorConstraintPolynomials R 1 (Sum.inl 1))) ^
            factorConstraintExponents R (n - 1) K (3 * H) t₀ 1 (Sum.inl 1) =
          wittFrobeniusSubstitution p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p) (X (binaryVarEmbedding R 1)) ^ (3 * H) := by
        show wittFrobeniusSubstitution p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p)
          (MvPolynomial.map (Int.castRingHom _) (X (Sum.inl 1))) ^ (3 * H) = _
        rw [map_X]
        rfl
      rw [← hU] at h
      exact h
    · have hU : wittFrobeniusSubstitution p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p)
          (MvPolynomial.map (Int.castRingHom _) (factorConstraintPolynomials R 1 (Sum.inr e'))) ^
            factorConstraintExponents R (n - 1) K (3 * H) t₀ 1 (Sum.inr e') = 1 := pow_zero _
      have h1 := Submodule.mul_mem_mul (Submodule.mem_span_singleton_self
        (1 : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : FactorSystemVar R => n)) hXsAux
      rw [one_mul] at h1
      simp only [hU]
      exact witt_submodule_mul_le_mul (le_sup_left.trans le_sup_left) le_rfl h1

end ArithmeticCore.Roth2
