/- Reading edition
Combines the quotient of an independent process with a prescribed residue to construct
compatible coordinate replacements preserving two joint box laws on finite subsets.
-/

module

public import P.Auxiliary.B.BoxLawShiftsAndModularEquidistribution

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.RenamingInvariance
open GrowthScale ModularEquidistribution

variable {R : GrowthScale} {σ : Type} [Fintype σ] [DecidableEq σ]

def replaceResidue (Q : ℕ → ℕ) (T X : IntegerProcess) : IntegerProcess := fun i ω => Q i * (T i ω / Q i) + X i ω % Q i

theorem loc_replaceResidue (Q : ℕ → ℕ) {T X : IntegerProcess} (hBasic2 : ∀ i, Loc (T i)) (hXLoc : ∀ i, Loc (X i)) (i : ℕ) :
    Loc (replaceResidue Q T X i) :=
  ((hBasic2 i).pair2 (hXLoc i)).comp fun c => (Q i : ℤ) * (c.1 / Q i) + c.2 % Q i

theorem modEq_replaceResidue (Q : ℕ → ℕ) (T X : IntegerProcess) (i ω) : X i ω ≡ replaceResidue Q T X i ω [ZMOD Q i] := by
  simp [replaceResidue, Int.ModEq]

theorem compatible_replaceResidue {Q : ℕ → ℕ} {X X₂ : IntegerProcess} (h : R.CompatibleOrder Q X₂ X) (T : IntegerProcess) : R.CompatibleOrder Q X₂ (replaceResidue Q T X) :=
  IsInverseScaleError.mono h (fun _ => measureReal_nonneg) fun i =>
    measureReal_mono fun ω hω hc => hω (hc.trans (modEq_replaceResidue Q T X i ω))

theorem approx_equal_replaceResidue {Q : ℕ → ℕ} {X X₂ : IntegerProcess} (h : R.CompatibleOrder Q X₂ X) (T : IntegerProcess) :
    R.ApproxEqualProcesses (replaceResidue Q T X₂) (replaceResidue Q T X) :=
  IsInverseScaleError.mono h (fun _ => measureReal_nonneg) fun i =>
    measureReal_mono fun ω hω hc => hω (congrArg (Q i * (T i ω / Q i) + ·) hc)

theorem refl3 (Q : ℕ → ℕ) (X : IntegerProcess) : R.CompatibleOrder Q X X := by
  simpa [CompatibleOrder] using zero_is_small

theorem symm5 {Q : ℕ → ℕ} {X X₂ : IntegerProcess} (h : R.CompatibleOrder Q X X₂) : R.CompatibleOrder Q X₂ X :=
  IsInverseScaleError.mono h (fun _ => measureReal_nonneg) fun _ => measureReal_mono fun _ hω hc => hω hc.symm

theorem trans3 {Q : ℕ → ℕ} {X Y Z : IntegerProcess} (h : R.CompatibleOrder Q X Y) (h' : R.CompatibleOrder Q Y Z) : R.CompatibleOrder Q X Z := by
  refine (IsInverseScaleError.add h h').mono (fun _ => measureReal_nonneg) fun i => ?_
  refine (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
  exact hω (hc.1.trans hc.2)

theorem indepFun_of_factorization {ι γ : Type} [Fintype ι] [MeasurableSpace γ] {f : SampleDomain → ℤ} {g : SampleDomain → ι → ℤ} {g' : SampleDomain → γ}
    (h : IndepFun f g pairConsistencyIndicator) (F : (ι → ℤ) → γ) (e : ∀ ω, g' ω = F (g ω)) : IndepFun f g' pairConsistencyIndicator := by
  rw [show g' = F ∘ g from funext e]
  exact h.comp measurable_id Measurable.of_discrete

theorem boxLaw_indep_replaceResidue {τ : Type} [Fintype τ] {X T : IntegerProcess} {x} {V : τ → IntegerProcess} (hX : R.BoxLaw X x) (hT : R.BoxLaw T x)
    (l : ∀ β i, Loc (V β i)) (hXV : R.ApproxIndependent X V) (hi : ∀ i, IndepFun (T i) (fun ω => (X i ω, fun β => V β i ω)) pairConsistencyIndicator)
    {Q : ℕ → ℕ} (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (x i)) :
    R.BoxLaw (replaceResidue Q T X) x ∧ R.ApproxIndependent (replaceResidue Q T X) V := by
  have hBasic2 : ∀ i, Loc (T i) := hT.1 ()
  have hXLoc : ∀ i, Loc (X i) := hX.1 ()
  have hj : JointlyUniformIndependent R X x V := nearUniformIndep_of_level hX hXV
  have hn := small_of_J_mul_le_exp (hQ.mono fun _ h => h.2)
  exact box_indep_of_quotient_remainder (Z₁ := fun i ω => T i ω / Q i) (Z₀ := fun i ω => X i ω % Q i) (V := V)
    (fun i => (hBasic2 i).comp (· / (Q i : ℤ))) (fun i => (hXLoc i).comp (· % (Q i : ℤ))) l (hX.2.1 ()) Q hQ
    (IsInverseScaleError.mono' ((hT.box_total_variation_is_small.add hn).add (IsInverseScaleError.add hj hn)) (Eventually.of_forall fun _ => total_variation_nonneg _ _)
      (hQ.mono fun i hQ => tv_div_mod_le (hBasic2 i) (hXLoc i) (PrimeCoordinates.Loc.stack fun β => l β i) (x i) hQ.1 (hi i)))

theorem jointBoxLaw_update {A : σ → IntegerProcess} {z} (h : R.JointBoxLaw A z) (α : σ) {X : IntegerProcess} (hX : R.BoxLaw X (z α))
    (hi : R.ApproxIndependent X fun β : {β // β ≠ α} => A β) : R.JointBoxLaw (Function.update A α X) z := by
  have h₂ := ((h.comp (Function.Embedding.subtype (· ≠ α))).option hX hi).comp
    (Equiv.optionSubtypeNe α).symm.toEmbedding
  convert h₂ using 1 <;> funext β <;> by_cases hβ : β = α <;> simp [hβ]

theorem jointBoxLaw_update_replaceResidue {A : σ → IntegerProcess} {z} (h : R.JointBoxLaw A z) (α : σ) {T : IntegerProcess} (hT : R.BoxLaw T (z α))
    (hi : ∀ i, IndepFun (T i) (fun ω β => A β i ω) pairConsistencyIndicator) {Q : ℕ → ℕ}
    (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (z α i)) :
    R.JointBoxLaw (Function.update A α (replaceResidue Q T (A α))) z := by
  have h₃ := boxLaw_indep_replaceResidue (V := fun β : {β // β ≠ α} => A β) (h.coordinate2 α) hT (fun β => h.1 β)
    (h.approx_indep_of_other_coords α Subtype.val fun β => β.2)
    (fun i => indepFun_of_factorization (hi i) (fun v => (v α, fun β : {β // β ≠ α} => v β)) fun _ => rfl) hQ
  exact jointBoxLaw_update h α h₃.1 h₃.2

theorem jointBoxLaw_update_of_approx_equal {A : σ → IntegerProcess} {z} {α : σ} {X X' : IntegerProcess} (h : R.JointBoxLaw (Function.update A α X) z)
    (l : ∀ i, Loc (X' i)) (e : R.ApproxEqualProcesses X X') : R.JointBoxLaw (Function.update A α X') z := by
  have l' : ∀ β i, Loc (Function.update A α X' β i) := fun β => by
    by_cases hβ : β = α
    · rwa [hβ, Function.update_self]
    · simpa only [Function.update_of_ne hβ] using h.1 β
  refine h.of_close_laws l' (close_laws_of_small_disagreement h.1 l' fun β => ?_)
  by_cases hβ : β = α
  · rwa [hβ, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hβ, Function.update_of_ne hβ]
    exact ApproxEqualProcesses.refl2 _

omit [Fintype σ] in
theorem piecewise_update_of_notMem {s : Finset σ} {α : σ} (hα : α ∉ s) (C A : σ → IntegerProcess) (X : IntegerProcess) :
    s.piecewise (Function.update C α X) A = s.piecewise C A :=
  s.piecewise_congr (fun _ hβ => Function.update_of_ne (ne_of_mem_of_not_mem hβ hα) _ _) fun _ _ => rfl

theorem jointBoxLaw_piecewise_insert {A C : σ → IntegerProcess} {z} {t : Finset σ} {α : σ}
    (h : ∀ s ⊆ t, R.JointBoxLaw (s.piecewise C A) z) {T : IntegerProcess} (hT : R.BoxLaw T (z α))
    (hi : ∀ i, IndepFun (T i) (fun ω β => Sum.elim C A β i ω) pairConsistencyIndicator) {Q : ℕ → ℕ}
    (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (z α i)) {X : IntegerProcess} (hXLoc : ∀ i, Loc (X i))
    (hX : R.CompatibleOrder Q (A α) X) :
    ∀ s ⊆ insert α t, R.JointBoxLaw (s.piecewise (Function.update C α (replaceResidue Q T X)) A) z := by
  intro s hs
  have hs' : s.erase α ⊆ t := Finset.subset_insert_iff.1 hs
  by_cases hAlphaSome : α ∈ s
  · have out : α ∉ s.erase α := s.notMem_erase α
    have ind : ∀ i, IndepFun (T i) (fun ω β => (s.erase α).piecewise C A β i ω) pairConsistencyIndicator := fun i => by
      refine indepFun_of_factorization (hi i) (fun v => (s.erase α).piecewise (v ∘ .inl) (v ∘ .inr)) fun ω => funext fun β => ?_
      by_cases hβ : β ∈ s.erase α
      · simp only [Finset.piecewise_eq_of_mem _ _ _ hβ, Function.comp_apply, Sum.elim_inl]
      · simp only [Finset.piecewise_eq_of_notMem _ _ _ hβ, Function.comp_apply, Sum.elim_inr]
    have one := jointBoxLaw_update_replaceResidue (h _ hs') α hT ind hQ
    rw [Finset.piecewise_eq_of_notMem _ _ _ out] at one
    rw [← Finset.insert_erase hAlphaSome, Finset.piecewise_insert, Function.update_self, piecewise_update_of_notMem out]
    exact jointBoxLaw_update_of_approx_equal one (loc_replaceResidue Q (hT.1 ()) hXLoc) (approx_equal_replaceResidue hX T)
  · rw [piecewise_update_of_notMem hAlphaSome]
    exact h s (Finset.erase_eq_of_notMem hAlphaSome ▸ hs')

theorem exists_compatible_family_on_finset {Z Z₂ : σ → IntegerProcess} {z} (h : R.JointBoxLaw Z z) (h₂ : R.JointBoxLaw Z₂ z) (Q : σ → ℕ → ℕ)
    (hQ : ∀ α, ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q α i ∧ R.J i * Q α i ≤ Real.exp (z α i))
    (hc : ∀ α, R.CompatibleOrder (Q α) (Z α) (Z₂ α)) (t : Finset σ) :
    ∃ C : σ → IntegerProcess, (∀ α i, Loc (C α i)) ∧ (∀ α, R.CompatibleOrder (Q α) (Z α) (C α)) ∧
      (∀ s ⊆ t, R.JointBoxLaw (s.piecewise C Z) z) ∧ ∀ s ⊆ t, R.JointBoxLaw (s.piecewise C Z₂) z := by
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨Z, h.1, fun α => refl3 _ _, fun s hs => ?_, fun s hs => ?_⟩ <;>
      rwa [Finset.subset_empty.1 hs, Finset.piecewise_empty]
  | insert α t hα ih =>
    obtain ⟨C, hDC, auxiliaryOffset, hDataZ, hZNondeg3⟩ := ih
    have l : ∀ β i, Loc (Sum.elim C (Sum.elim Z Z₂) β i) := by
      rintro (β | β | β)
      exacts [hDC β, h.1 β, h₂.1 β]
    obtain ⟨T, hT, hi⟩ := remove_basic_tensor l (h.2.1 α)
    have ind : ∀ (e : σ → σ ⊕ σ) (i : ℕ), IndepFun (T i) (fun ω β => Sum.elim C (Sum.elim Z Z₂ ∘ e) β i ω) pairConsistencyIndicator :=
      fun e i => indepFun_of_factorization (hi i) (fun v β => v (β.map id e)) fun ω => funext fun β => by cases β <;> rfl
    refine ⟨Function.update C α (replaceResidue (Q α) T (Z α)), fun β => ?_, fun β => ?_,
      jointBoxLaw_piecewise_insert hDataZ hT (ind .inl) (hQ α) (h.1 α) (refl3 _ _),
      jointBoxLaw_piecewise_insert hZNondeg3 hT (ind .inr) (hQ α) (h.1 α) (symm5 (hc α))⟩ <;> by_cases hβ : β = α
    · rw [hβ, Function.update_self]
      exact loc_replaceResidue _ (hT.1 ()) (h.1 α)
    · rw [Function.update_of_ne hβ]
      exact hDC β
    · rw [hβ, Function.update_self]
      exact compatible_replaceResidue (refl3 _ _) T
    · rw [Function.update_of_ne hβ]
      exact auxiliaryOffset β

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.RenamingInvariance
