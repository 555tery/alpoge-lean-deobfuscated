/- Reading edition
Establishes monotonicity of Witt relation spaces and arithmetic lifting data, then
combines auxiliary bounds under a lift of growth functions.
-/

module
public import P.Vojta.E.EffectiveHeightTransferStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.TransferCertificate
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField Module StatementData ArithmeticCore.UniformSelection.SplitGadget
open ArithmeticCore.V.QuotientClosure
open ArithmeticCore.HeightElimination (logHouse onePlusLogAbsDiscriminant)
open Fintype (card)

private theorem self_le_apply7 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

private theorem iterate_le_iterate_of_le22 {G : ℕ → ℕ} (hG : Good G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm, Function.iterate_add_apply]
  exact Function.id_le_iterate_of_id_le (self_le_apply7 hG) m _

private theorem sq_add_two_le_apply4 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

private theorem add_le_iterate_succ8 {G : ℕ → ℕ} (hG : Good G) {i b x y : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[i] b) : x + y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  nlinarith [sq_add_two_le_apply4 hG (G^[i] b)]

private theorem mul_le_iterate_succ8 {G : ℕ → ℕ} (hG : Good G) {i b x y : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[i] b) : x * y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  nlinarith [sq_add_two_le_apply4 hG (G^[i] b), Nat.mul_le_mul hx hy]

private theorem apply_le_iterate_succ_of_le2 {G : ℕ → ℕ} (hG : Good G) {i b x : ℕ} (hx : x ≤ G^[i] b) :
    G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

private theorem bounded_mono96 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 g P)
    (hg : g ≤ g') : Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem one_le_discrLogBound (F : Type) [Field F] [NumberField F] : 1 ≤ onePlusLogAbsDiscriminant F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  simpa [onePlusLogAbsDiscriminant] using Real.log_nonneg h

private theorem logHouse_nonneg2 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : 0 ≤ logHouse x :=
  Real.log_nonneg (le_max_left _ _)

private theorem weightAtMost_mono11 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ν : Type}
    {k k' : ℕ} (h : k ≤ k') :
    weightAtMost p (fun _ : ν => n) K 1 (k : ℝ) ≤ weightAtMost p (fun _ : ν => n) K 1 (k' : ℝ) := fun _ hQ =>
  mem_weightAtMost_iff.2 fun b hb => (mem_weightAtMost_iff.1 hQ b hb).trans (Nat.cast_le.2 h)

private theorem relationSpace_mono5 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι κ : Type}
    {k k' : ℕ} (r : CoordinateFamily p κ (CoordPolynomial K fun _ : ι => n)) (h : k ≤ k') :
    relationSpace p K n k r ≤ relationSpace p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (weightAtMost_mono11 h))

private theorem hasWeightedAuxiliarySubspace_mono {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {α β σ : Type}
    {den : MvPolynomial α (WittVector p K)} {num : β → MvPolynomial α (WittVector p K)}
    {e : σ → α} {u : α} {τ : α ⊕ β → ℝ} {γ : ℝ} {a a' κ E k k' : ℕ}
    (h : IsLiftData p K n den num e u τ γ a a' κ E k) (hk : k ≤ k') :
    IsLiftData p K n den num e u τ γ a a' κ E k' := by
  obtain ⟨𝒳, h1, h2, h3, H, hHNonneg, hHStep, hH⟩ := h
  refine ⟨𝒳, h1.trans (weightAtMost_mono11 hk), h2, fun Q hQ => ?_, H, hHNonneg, hHStep,
    SetLike.le_def.1 (mul_le_mul' (sup_le_sup_left (relationSpace_mono5 _ hk) _) (weightAtMost_mono11 hk)) hH⟩
  obtain ⟨B, hB, hB'⟩ := h3 Q hQ
  exact ⟨B, weightAtMost_mono11 hk hB,
    SetLike.le_def.1 (mul_le_mul' (relationSpace_mono5 _ hk) (weightAtMost_mono11 hk)) hB'⟩

private theorem integralRootLifting_mono {γ α β F : Type} [Field F] [NumberField F]
    {den : MvPolynomial (γ ⊕ α) ℤ} {num : β → MvPolynomial (γ ⊕ α) ℤ} {k k' : ℕ} {ρ J : ℝ}
    {c : γ → 𝓞 F} {z : α ⊕ β → 𝓞 F} {τ : α ⊕ β → ℝ} {M : ℤ}
    (h : BoundedRationalSpecialization den num k ρ J c z τ M) (hk : k ≤ k') (hIndexJ : 0 ≤ J) :
    BoundedRationalSpecialization den num k' ρ J c z τ M where
  discr := h.discr
  small := h.small
  size l := ⟨(h.size l).1, (h.size l).2.trans (Nat.cast_le.2 hk)⟩
  hDenom6 := h.hDenom6
  rel := h.rel
  modulus := ⟨h.modulus.1, h.modulus.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) hIndexJ)⟩

theorem lifting_bound_of_transfer_ingredients : WeightedCopiesToRelationOfBounds := by
  intro G G' hGG' hForward bound slope_one_ingredients γ α β σ _ _ _ _ den num e u n k d κ g r hn hk hg hden hnum
    hr
  classical
  have hG := hGG'.1
  obtain ⟨t, ht, htSpec⟩ := hForward n g hn
  set a : ℕ := k * (d * k * t + 1) with ha
  obtain ⟨E, k', hExpPow2, hk'⟩ := htSpec k κ a
  set g₁ : ℕ := g + a + a + (E + k') with hg₁
  have hgLeG1 : g ≤ g₁ := by omega
  have hsize : n + max k k' + d + a + a + κ + E + card γ + card α + card β + card σ ≤ g₁ := by
    have : max k k' ≤ k + k' := max_le (by omega) (by omega)
    omega
  have hr0 : 0 < r := pos_of_mul_pos_right (one_pos.trans_le hr) (Nat.cast_nonneg g)
  have hr₁ : 1 ≤ (g₁ : ℝ) * r :=
    hr.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hgLeG1) hr0.le)
  obtain ⟨ρ, hρ, hMainBound⟩ := slope_one_ingredients γ α β σ den num e u n (max k k') d a a κ E g₁ r hn hsize
    (bounded_mono96 hden hgLeG1) (fun l => bounded_mono96 (hnum l) hgLeG1) hr₁
  have hRhoPos : 0 < ρ := pos_of_mul_pos_right (one_pos.trans_le hρ) (Nat.cast_nonneg _)
  have hbound : G g₁ ≤ G' g := by
    have hgi : ∀ i, g ≤ G^[i] g := fun i => iterate_le_iterate_of_le22 hG (Nat.zero_le i) g
    have up : ∀ {x} i, x ≤ g → x ≤ G^[i] g := fun i hx => hx.trans (hgi i)
    have lift : ∀ {x i} j, x ≤ G^[i] g → i ≤ j → x ≤ G^[j] g := fun _ hx hij =>
      hx.trans (iterate_le_iterate_of_le22 hG hij g)
    have hSq : t ≤ G^[2] g :=
      ht.trans (apply_le_iterate_succ_of_le2 hG (add_le_iterate_succ8 hG (up 0 (by omega)) (hgi 0)))
    have haSix2 : a ≤ G^[6] g :=
      mul_le_iterate_succ8 hG (up 5 (by omega)) (add_le_iterate_succ8 hG (mul_le_iterate_succ8 hG
        (mul_le_iterate_succ8 hG (up 2 (by omega)) (up 2 (by omega))) (lift 3 hSq (by norm_num)))
        (up 4 (by omega)))
    have hs : n + g + k + κ + a ≤ G^[7] g :=
      (show n + g + k + κ + a ≤ (g + g) + a by omega).trans
        (add_le_iterate_succ8 hG (lift 6 (add_le_iterate_succ8 hG (hgi 0) (hgi 0)) (by norm_num)) haSix2)
    have hGIterate : g₁ ≤ G^[9] g :=
      add_le_iterate_succ8 hG (add_le_iterate_succ8 hG (lift 7 (add_le_iterate_succ8 hG (hgi 6) haSix2) le_rfl)
        (lift 7 haSix2 (by norm_num))) (hExpPow2.trans (apply_le_iterate_succ_of_le2 hG hs))
    exact (apply_le_iterate_succ_of_le2 hG hGIterate).trans ((iterate_le_iterate_of_le22 hG (by norm_num) g).trans
      (hGG'.2 g))
  refine ⟨ρ, hρ.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hbound) hRhoPos.le),
    fun F _ _ hd J γ' c z τ M hP hγ hnorm hFrameCond => ?_⟩
  have hIndexJ : 0 < J :=
    pos_of_mul_pos_right ((one_pos.trans_le (one_le_discrLogBound F)).trans_le hP.discr) hRhoPos.le
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ (k : ℝ) := fun l =>
    ⟨(mul_nonneg_iff_of_pos_right hIndexJ).1 ((logHouse_nonneg2 _).trans (hP.size l).1), (hP.size l).2⟩
  refine hMainBound F hd J ((a : ℝ) * γ' + (k : ℝ) * (t : ℝ)) c z τ M
    (integralRootLifting_mono hP (le_max_left _ _) hIndexJ.le) (by positivity) ?_ ?_
  · have key : ((d : ℝ) * ((a : ℝ) * γ' + (k : ℝ) * (t : ℝ)) + 1) * J =
        (a : ℝ) * (((d : ℝ) * γ' + 1 / (k : ℝ)) * J) := by
      have hkReal : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
      rw [ha]
      push_cast
      field_simp
      ring
    rw [key]
    exact mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)
  · intro p _ hp hpBound s hs2
    exact hasWeightedAuxiliarySubspace_mono (hk' p (PrimeCoordinates.PrimeFieldClosure p) α β σ (specialize (s ∘ c) den)
      (fun l => specialize (s ∘ c) (num l)) e u τ γ' (k : ℝ) ((bound γ α den g hden).1 _ _)
      (fun l => (bound γ α (num l) g (hnum l)).1 _ _) hs2 hτ
      (hFrameCond p (lt_of_le_of_lt (le_max_left _ _) hp) hpBound s)) (le_max_right _ _)

end ArithmeticCore.V.Vojta.TransferCertificate
