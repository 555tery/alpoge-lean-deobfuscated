/- Reading edition
Proves that truncation ideals depend only on low Witt coordinates, that renaming commutes
with Frobenius lifts and preserves weight bounds, and monotonicity and multiplicativity
facts for weight submodules.
-/

module
public import P.Roth.B.BinaryWittAuxiliaryConstructionCriteria
public import P.CoordinateModels.R.ReindexingAndWeightFiltrations

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

theorem truncIdeal_congr_of_coeff_eq {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ} {n : ℕ}
    {f g : WittVector p (CoordPolynomial K dep)} (h : ∀ j < n, f.coeff j = g.coeff j) (t : ℝ) :
    weightIdeal2 p K dep n f t = weightIdeal2 p K dep n g t := by
  have he : ev K (fun _ : Unit => n) (fun _ => f) = ev K (fun _ : Unit => n) (fun _ => g) := by
    refine MvPolynomial.algHom_ext fun v => ?_
    simp only [ev, aeval_X]
    exact h _ v.2
  unfold weightIdeal2
  rw [he]

private theorem weight_ideal_le_of_le {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ} {n : ℕ}
    (f : WittVector p (CoordPolynomial K dep)) {t t' : ℝ} (h : t ≤ t') : weightIdeal2 p K dep n f t' ≤ weightIdeal2 p K dep n f t := by
  unfold weightIdeal2
  exact Ideal.span_mono (SetLike.coe_subset_coe.2 (Submodule.map_mono fun Q hQ =>
    mem_weightedDegGeOne.2 fun a ha => h.trans (mem_weightedDegGeOne.1 hQ a ha)))

theorem rename_frobeniusLift_eq {p : ℕ} [Fact p.Prime] (n : ℕ) (f : MvPolynomial (Fin 2) (PrimeCoordinates.PrimeFieldClosure p)) :
    binaryToTernaryCoords p n (wittFrobeniusSubstitution p (binaryDepth n) (PrimeCoordinates.PrimeFieldClosure p) f) =
      wittFrobeniusSubstitution p (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p) (rename Fin.castSucc f) := by
  have he : (binaryToTernaryCoords p n).comp (wittFrobeniusSubstitution p (binaryDepth n) (PrimeCoordinates.PrimeFieldClosure p)) =
      (wittFrobeniusSubstitution p (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p)).comp (rename Fin.castSucc) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    by_cases hn : 0 < n
    · simp only [AlgHom.comp_apply, wittFrobeniusSubstitution, aeval_X, rename_X, wittVariables, WittVector.coeff_mk,
        binaryDepth, dif_pos hn, map_pow, binaryToTernaryCoords]
      exact congrArg (· ^ p ^ (n - 1)) (rename_X _ _)
    · simp [wittFrobeniusSubstitution, wittVariables, WittVector.coeff_mk, binaryDepth, hn]
  exact DFunLike.congr_fun he f

theorem rename_mem_weightAtMost_castSucc {p : ℕ} [Fact p.Prime] {n : ℕ} {ω : Fin 3 → ℝ} {γ : ℝ} {P :
    CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n)}
    (h : P ∈ weightAtMost p (binaryDepth n) (PrimeCoordinates.PrimeFieldClosure p) (fun i => ω (Fin.castSucc i)) γ) :
    binaryToTernaryCoords p n P ∈ weightAtMost p (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p) ω γ := by
  exact SevenSlotEmbedding.rename_mem_weightedSubmodule (φ := Fin.castSucc) (fun _ => rfl) h

theorem frobeniusLift_X_mem_exactWeight2 {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ} (ω : ι → ℝ) {l : ι}
    (hl : 1 ≤ dep l) : wittFrobeniusSubstitution p dep K (X l) ∈ exactWeight p dep K ω (ω l) := by
  have hWitness : 0 < dep l := hl
  have hb : wittFrobeniusSubstitution p dep K (X l) = X (⟨(l, 0), hWitness⟩ : CoordIndex dep) ^ p ^ (dep l - 1) := by
    rw [wittFrobeniusSubstitution, aeval_X]
    simp only [wittVariables, WittVector.coeff_mk, dif_pos hWitness]
    rfl
  have hX := SevenSlotEmbedding.X_pow_mem_weightedHomog (p := p) (K := K) (ω := ω) (⟨(l, 0), hWitness⟩ : CoordIndex dep) (p ^ (dep l - 1))
  have e : ((p ^ (dep l - 1) : ℕ) : ℝ) * (ω l * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ dep l)) = ω l := by
    have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    obtain ⟨m, hm⟩ : ∃ m, dep l = m + 1 := ⟨dep l - 1, by omega⟩
    rw [hm, Nat.add_sub_cancel]
    push_cast
    field_simp
    ring
  rw [hb, ← e]
  exact hX

theorem frobenius_lift_mem_weight_at_most2 {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {K :
    Type} [Field K] {dep : ι → ℕ} (h0 : ∀ l, 1 ≤ dep l)
    {f : MvPolynomial ι K} {m : ℕ} (hf : f.totalDegree ≤ m) : wittFrobeniusSubstitution p dep K f ∈ weightAtMost p dep K 1 m := by
  rw [← f.sum_homogeneousComponent, map_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi' : (i : ℝ) ≤ m := by
    have := Finset.mem_range.1 hi
    exact_mod_cast (by omega : i ≤ m)
  exact mem_weightAtMost_iff.2 fun a ha =>
    (mem_exactWeight_iff.1 (homogeneous_lift_exactWeight h0 (homogeneousComponent_isHomogeneous i f)) a ha).le.trans hi'

theorem relation_space_mono2 {ι κ : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n k k' : ℕ}
    (r : CoordinateFamily p κ (CoordPolynomial K fun _ : ι => n)) (h : k ≤ k') : relationSpace p K n k r ≤ relationSpace p K n k' r := by
  unfold relationSpace
  refine Submodule.map_mono (inf_le_inf_left _ fun Q hQ => mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hQ a ha).trans ?_)
  exact_mod_cast h

theorem mul_mem_mul_weight_at_most2 {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ}
    {M : Submodule K (CoordPolynomial K dep)} {a b : ℝ} {N c : CoordPolynomial K dep} (hN : N ∈ M *
        weightAtMost p dep K 1 a) (hc : c ∈ weightAtMost p dep K 1 b) :
    N * c ∈ M * weightAtMost p dep K 1 (a + b) := by
  refine Submodule.mul_induction_on (C := fun N => N * c ∈ M * weightAtMost p dep K 1 (a + b)) hN
    (fun x hx y hy => ?_) (fun x y hx hy => ?_)
  · rw [mul_assoc]
    exact Submodule.mul_mem_mul hx (mul_mem_weightAtMost hy hc)
  · rw [add_mul]
    exact add_mem hx hy

end ArithmeticCore.Roth2
