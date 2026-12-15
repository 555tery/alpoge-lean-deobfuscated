/- Reading edition
Combines exclusion on covering loci with the prime ideal case to exclude exceptional
points by induction on the fiber transcendence degree bound.
-/

module
public import P.Vojta.P.PolynomialRelationsAndTowerHeights

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.SmallHeight
open NumberField Height Module StatementData MvPolynomial

section Point
variable {K F : Type} [Field K] [Field F]

private lemma val_of_mem7 (z : RationalPoint2 K F) {y : K} (hy : y ∈ z.A) : z.val y = z.φ ⟨y, hy⟩ := by
  unfold RationalPoint2.val
  simp [hy]

private lemma val_zero2 (z : RationalPoint2 K F) : z.val 0 = 0 := by
  rw [val_of_mem7 z (zero_mem z.A)]
  exact map_zero z.φ

private lemma val_one2 (z : RationalPoint2 K F) : z.val 1 = 1 := by
  rw [val_of_mem7 z (one_mem z.A)]
  exact map_one z.φ

private lemma val_intCast2 (z : RationalPoint2 K F) (a : ℤ) : z.val (a : K) = a := by
  rw [val_of_mem7 z (intCast_mem z.A a)]
  have : (⟨(a : K), intCast_mem z.A a⟩ : z.A) = (a : z.A) := Subtype.ext (by simp)
  rw [this, map_intCast]

private lemma val_add8 (z : RationalPoint2 K F) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x + y) = z.val x + z.val y := by
  rw [val_of_mem7 z (add_mem hx hy), val_of_mem7 z hx, val_of_mem7 z hy, ← map_add]
  rfl

private lemma val_mul19 (z : RationalPoint2 K F) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x * y) = z.val x * z.val y := by
  rw [val_of_mem7 z (mul_mem hx hy), val_of_mem7 z hx, val_of_mem7 z hy, ← map_mul]
  rfl

private lemma aeval_mem_and_val (z : RationalPoint2 K F) {σ : Type} (e : σ → K) (he : ∀ i, e i ∈ z.A) (f : MvPolynomial σ ℤ) :
    aeval e f ∈ z.A ∧ z.val (aeval e f) = aeval (fun i => z.val (e i)) f := by
  induction f using MvPolynomial.induction_on
  · rename_i a
    rw [aeval_C, aeval_C]
    simp only [algebraMap_int_eq, eq_intCast]
    exact ⟨intCast_mem z.A a, val_intCast2 z a⟩
  · rename_i p q hp hq
    simp only [map_add]
    exact ⟨add_mem hp.1 hq.1, by rw [val_add8 z hp.1 hq.1, hp.2, hq.2]⟩
  · rename_i p i hp
    simp only [map_mul, aeval_X]
    exact ⟨mul_mem hp.1 (he i), by rw [val_mul19 z hp.1 (he i), hp.2]⟩

private lemma val_ne_zero_of_unit3 (z : RationalPoint2 K F) {y : K} (hy : y ∈ z.A) (hy' : y⁻¹ ∈ z.A) (h0 : y ≠ 0) :
    z.val y ≠ 0 := by
  intro hz
  have h1 : z.val (y * y⁻¹) = z.val y * z.val y⁻¹ := val_mul19 z hy hy'
  rw [mul_inv_cancel₀ h0, hz, zero_mul, val_one2] at h1
  exact one_ne_zero h1

end Point

private lemma scale_nonneg (P : Pair) {F : Type} [Field F] [NumberField F] (z : RationalPoint2 P.K F) : 0 ≤ scale_transfer_props P z :=
  div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)

section Family
variable {γ σ L : Type} [CommRing L]

private lemma open_locus_point_of_le {I J : Ideal (MvPolynomial (γ ⊕ σ) ℤ)} {h : MvPolynomial (γ ⊕ σ) ℤ} {c : γ → L}
    {v : σ → L} (hle : I ≤ J) (hIndexJ : IsOpenLocusPoint J h c v) : IsOpenLocusPoint I h c v :=
  ⟨fun f hf => hIndexJ.1 f (hle hf), hIndexJ.2⟩

private lemma open_locus_point_sup_span {I : Ideal (MvPolynomial (γ ⊕ σ) ℤ)} {h a : MvPolynomial (γ ⊕ σ) ℤ} {c : γ → L}
    {v : σ → L} (hI : IsOpenLocusPoint I h c v) (ha : aeval (Sum.elim c v) a = 0) :
    IsOpenLocusPoint (I ⊔ Ideal.span {a}) h c v := by
  refine ⟨fun f hf => ?_, hI.2⟩
  have hle : I ⊔ Ideal.span {a} ≤ RingHom.ker (aeval (Sum.elim c v) : MvPolynomial (γ ⊕ σ) ℤ →ₐ[ℤ] L) :=
    sup_le (fun g hg => RingHom.mem_ker.mpr (hI.1 g hg))
      ((Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr ha))
  exact RingHom.mem_ker.mp (hle hf)

private lemma fiber_transcendence_degree_lt_mono {I J : Ideal (MvPolynomial (γ ⊕ σ) ℤ)} {h : MvPolynomial (γ ⊕ σ) ℤ} {s : ℕ}
    (hle : I ≤ J) (hI : FiberTranscendenceDegreeLt I h s) : FiberTranscendenceDegreeLt J h s := by
  intro L _ _ c v hon
  exact hI L c v (open_locus_point_of_le hle hon)

private lemma lt_sup_span_of_not_mem {I : Ideal (MvPolynomial (γ ⊕ σ) ℤ)} {a : MvPolynomial (γ ⊕ σ) ℤ} (ha : a ∉ I) :
    I < I ⊔ Ideal.span {a} :=
  SetLike.lt_iff_le_and_exists.mpr ⟨le_sup_left, a, Ideal.mem_sup_right (Ideal.mem_span_singleton_self a), ha⟩

end Family

section ExcludesExceptionalPoints
variable {P : Pair} (𝒰 : Frames2 P) {𝒟 : Set ℕ} {ε : ℝ}

private lemma exclusion_of_binary_cover {γ : Type} {I I₁ I₂ : Ideal (MvPolynomial (γ ⊕ 𝒰.Index2) ℤ)}
    {h h₁ h₂ : MvPolynomial (γ ⊕ 𝒰.Index2) ℤ} (G₀ : Finset P.K)
    (hcov : ∀ (F : Type) [Field F] [NumberField F] (z : RationalPoint2 P.K F) (c : γ → F), (∀ g ∈ G₀, g ∈ z.A) →
      IsOpenLocusPoint I h c (fun i => z.val (𝒰.gen i)) →
        IsOpenLocusPoint I₁ h₁ c (fun i => z.val (𝒰.gen i)) ∨ IsOpenLocusPoint I₂ h₂ c (fun i => z.val (𝒰.gen i)))
    (e₁ : 𝒰.ExcludesExceptionalPoints 𝒟 ε I₁ h₁) (e₂ : 𝒰.ExcludesExceptionalPoints 𝒟 ε I₂ h₂) : 𝒰.ExcludesExceptionalPoints 𝒟 ε I h := by
  classical
  obtain ⟨G₁, hG₁⟩ := e₁
  obtain ⟨G₂, hG₂⟩ := e₂
  refine ⟨G₀ ∪ G₁ ∪ G₂, fun d hd => ?_⟩
  obtain ⟨ρ₁, hRho1Pos, H₁⟩ := hG₁ d hd
  obtain ⟨ρ₂, hRho2Pos, H₂⟩ := hG₂ d hd
  refine ⟨min ρ₁ ρ₂, lt_min hRho1Pos hRho2Pos, ?_⟩
  intro F _ _ hF z c hG hc hon hWitness
  have hs := scale_nonneg P z
  have hmono : ∀ ρ', min ρ₁ ρ₂ ≤ ρ' → (∀ j, ht (c j) ≤ ρ' * scale_transfer_props P z) ∧ 𝒰.IsExceptionalPoint ε ρ' z := fun ρ' hle =>
    ⟨fun j => (hc j).trans (mul_le_mul_of_nonneg_right hle hs),
      ⟨hWitness.1.trans (mul_le_mul_of_nonneg_right hle hs), hWitness.2⟩⟩
  rcases hcov F z c (fun g hg => hG g (by simp [hg])) hon with h1 | h2
  · have hm := hmono ρ₁ (min_le_left _ _)
    exact H₁ F hF z c (fun g hg => hG g (by simp [hg])) hm.1 h1 hm.2
  · have hm := hmono ρ₂ (min_le_right _ _)
    exact H₂ F hF z c (fun g hg => hG g (by simp [hg])) hm.1 h2 hm.2

private lemma exclusion_of_no_open_locus_points {γ : Type} {I : Ideal (MvPolynomial (γ ⊕ 𝒰.Index2) ℤ)}
    {h : MvPolynomial (γ ⊕ 𝒰.Index2) ℤ} (G₀ : Finset P.K)
    (hno : ∀ (F : Type) [Field F] [NumberField F] (z : RationalPoint2 P.K F) (c : γ → F), (∀ g ∈ G₀, g ∈ z.A) →
      ¬ IsOpenLocusPoint I h c (fun i => z.val (𝒰.gen i))) : 𝒰.ExcludesExceptionalPoints 𝒟 ε I h := by
  refine ⟨G₀, fun d _ => ⟨1, one_pos, ?_⟩⟩
  intro F _ _ _ z c hG _ hon _
  exact hno F z c hG hon

private lemma fiber_exclusion_bound_zero : 𝒰.FiberExclusionBound 𝒟 ε 0 := by
  intro γ _ I h hdim
  refine exclusion_of_no_open_locus_points 𝒰 ∅ ?_
  intro F _ _ z c _ hon
  exact hdim F c _ hon Fin.elim0 (algebraicIndependent_empty_type_iff.mpr
    (algebraMap (IntermediateField.adjoin ℚ (Set.range c)) F).injective)

private lemma fiber_exclusion_bound_succ (hopen : PrimeFiberExclusionStep 𝒟) (hε : 0 < ε) {s : ℕ} (ih : 𝒰.FiberExclusionBound 𝒟 ε s)
    {γ : Type} [Fintype γ] (h : MvPolynomial (γ ⊕ 𝒰.Index2) ℤ) (I : Ideal (MvPolynomial (γ ⊕ 𝒰.Index2) ℤ)) :
    FiberTranscendenceDegreeLt I h (s + 1) → 𝒰.ExcludesExceptionalPoints 𝒟 ε I h := by
  classical
  induction I using WellFoundedGT.induction with
  | ind I IH => ?_
  intro hdim
  have hSpanStep : ∀ a, a ∉ I → 𝒰.ExcludesExceptionalPoints 𝒟 ε (I ⊔ Ideal.span {a}) h := fun a ha =>
    IH _ (lt_sup_span_of_not_mem ha) (fiber_transcendence_degree_lt_mono le_sup_left hdim)
  by_cases hh : h ∈ I
  · refine exclusion_of_no_open_locus_points 𝒰 ∅ ?_
    intro F _ _ z c _ hon
    exact hon.2 (hon.1 h hh)
  by_cases hprime : I.IsPrime
  swap
  · have hINeTop : I ≠ ⊤ := fun htop => hh (by rw [htop]; exact Submodule.mem_top)
    obtain ⟨a, b, hab, ha, hb⟩ : ∃ a b, a * b ∈ I ∧ a ∉ I ∧ b ∉ I := by
      by_contra hcon
      push Not at hcon
      refine hprime ⟨hINeTop, fun {a b} hab' => ?_⟩
      by_contra hn
      push Not at hn
      exact hn.2 (hcon a b hab' hn.1)
    refine exclusion_of_binary_cover 𝒰 ∅ ?_ (hSpanStep a ha) (hSpanStep b hb)
    intro F _ _ z c _ hon
    have h0 := hon.1 _ hab
    rw [map_mul] at h0
    rcases mul_eq_zero.mp h0 with h0 | h0
    · exact Or.inl (open_locus_point_sup_span hon h0)
    · exact Or.inr (open_locus_point_sup_span hon h0)
  by_cases hdom : Dominates2 I 𝒰.gen
  swap
  · obtain ⟨f, hf⟩ := not_forall.mp hdom
    by_cases hr : rename Sum.inr f ∈ I
    · have hEvalNeZero36 : aeval 𝒰.gen f ≠ 0 := fun h0 => hf (iff_of_true hr h0)
      refine exclusion_of_no_open_locus_points 𝒰 (Finset.univ.image 𝒰.gen ∪ {(aeval 𝒰.gen f)⁻¹}) ?_
      intro F _ _ z c hG hon
      have hWitness := aeval_mem_and_val z 𝒰.gen (fun i => hG _ (by simp)) f
      refine val_ne_zero_of_unit3 z hWitness.1 (hG _ (by simp)) hEvalNeZero36 ?_
      rw [hWitness.2]
      have h0 := hon.1 _ hr
      rwa [aeval_rename, Sum.elim_comp_inr] at h0
    · have hEvalNeZero36 : aeval 𝒰.gen f = 0 := not_not.mp fun h0 => hf (iff_of_false hr h0)
      refine exclusion_of_binary_cover 𝒰 (Finset.univ.image 𝒰.gen) ?_ (hSpanStep _ hr) (hSpanStep _ hr)
      intro F _ _ z c hG hon
      refine Or.inl (open_locus_point_sup_span hon ?_)
      have hWitness := (aeval_mem_and_val z 𝒰.gen (fun i => hG _ (by simp)) f).2
      rw [hEvalNeZero36, val_zero2] at hWitness
      rw [aeval_rename, Sum.elim_comp_inr]
      exact hWitness.symm
  obtain ⟨h', hh', hOpen⟩ := hopen P 𝒰 ε hε s ih γ I h hprime hdom hh hdim
  refine exclusion_of_binary_cover 𝒰 ∅ ?_ hOpen (hSpanStep h' hh')
  intro F _ _ z c _ hon
  by_cases h0 : aeval (Sum.elim c fun i => z.val (𝒰.gen i)) h' = 0
  · exact Or.inr (open_locus_point_sup_span hon h0)
  · exact Or.inl ⟨hon.1, h0⟩

end ExcludesExceptionalPoints

theorem fiber_exclusion_induction : FiberExclusionInduction := by
  intro 𝒟 hopen P 𝒰 ε hε s
  induction s with
  | zero => exact fiber_exclusion_bound_zero 𝒰
  | succ s ih => exact fun γ _ I h => fiber_exclusion_bound_succ 𝒰 hopen hε ih h I

end ArithmeticCore.V.SmallHeight
