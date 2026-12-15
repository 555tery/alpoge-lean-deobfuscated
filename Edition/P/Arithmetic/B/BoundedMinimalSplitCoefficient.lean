/- Reading edition
Shows a nonzero bounded polynomial, after splitting variables outside T, has a nonzero
bounded coefficient of minimal degree, using injectivity of the index split and
coefficient bookkeeping.
-/

module
public import P.Arithmetic.S.SplitPolynomialLiftExtraction

public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.Size2
open MvPolynomial ArithmeticCore.V.Vojta

private theorem splitOptionIndex_injective {ι : Type} [DecidableEq ι] (T : Finset ι) :
    Function.Injective (splitOptionIndex T) := by
  intro a b hab
  rcases a with _ | a <;> rcases b with _ | b
  · rfl
  · by_cases hb : b ∈ T <;> simp [splitOptionIndex, hb] at hab
  · by_cases ha : a ∈ T <;> simp [splitOptionIndex, ha] at hab
  · by_cases ha : a ∈ T <;> by_cases hb : b ∈ T <;> simp [splitOptionIndex, ha, hb] at hab <;> simp [hab]

private theorem bounded_rename27 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {g : ℕ}
    {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) : Bounded2 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective hf hab]
  simpa [coeff_rename_mapDomain f hf] using hP.2

private theorem coeff_coeff_sum_alg_equiv10 {S R : Type} (V : MvPolynomial (S ⊕ R) ℤ) (β : S →₀ ℕ)
    (γ : R →₀ ℕ) : ((sumAlgEquiv ℤ S R V).coeff β).coeff γ = V.coeff (Finsupp.sumElim β γ) := by
  simp [sumAlgEquiv, AddMonoidAlgebra.curryAlgEquiv, AddMonoidAlgebra.curryRingEquiv,
    AddMonoidAlgebra.curryAddEquiv]

private theorem degree_sum_elim2 {S R : Type} (β : S →₀ ℕ) (γ : R →₀ ℕ) :
    (Finsupp.sumElim β γ).degree = β.degree + γ.degree := by
  have hsplit : Finsupp.sumElim β γ = β.mapDomain Sum.inl + γ.mapDomain Sum.inr := by
    ext (x | x) <;> simp [Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
      Finsupp.mapDomain_apply_of_injective Sum.inr_injective, Finsupp.mapDomain_of_notMem_range]
  rw [hsplit, map_add, Finsupp.degree_mapDomain, Finsupp.degree_mapDomain]

private theorem bounded_coeff_sum_alg_equiv8 {S R : Type} {g : ℕ} {V : MvPolynomial (S ⊕ R) ℤ}
    (hV : Bounded2 g V) (β : S →₀ ℕ) : Bounded2 g ((sumAlgEquiv ℤ S R V).coeff β) := by
  classical
  have hmem : ∀ γ ∈ ((sumAlgEquiv ℤ S R V).coeff β).support, Finsupp.sumElim β γ ∈ V.support := by
    intro γ hγ
    rw [mem_support_iff] at hγ ⊢
    rwa [coeff_coeff_sum_alg_equiv10] at hγ
  have hinj : Function.Injective (Finsupp.sumElim β : (R →₀ ℕ) → (S ⊕ R →₀ ℕ)) := by
    intro γ γ' hγ
    ext x
    simpa using DFunLike.congr_fun hγ (Sum.inr x)
  refine ⟨Finset.sup_le fun γ hγ => ?_, ?_⟩
  · have hle : (Finsupp.sumElim β γ).degree ≤ V.totalDegree := le_totalDegree (hmem γ hγ)
    rw [degree_sum_elim2] at hle
    change γ.degree ≤ g
    have := hV.1
    omega
  · calc ∑ γ ∈ ((sumAlgEquiv ℤ S R V).coeff β).support, (((sumAlgEquiv ℤ S R V).coeff β).coeff γ).natAbs
        = ∑ m ∈ ((sumAlgEquiv ℤ S R V).coeff β).support.map ⟨Finsupp.sumElim β, hinj⟩, (V.coeff m).natAbs := by
          simp [Finset.sum_map]
      _ ≤ ∑ m ∈ V.support, (V.coeff m).natAbs := by
          refine Finset.sum_le_sum_of_subset fun m hm => ?_
          obtain ⟨γ, hγ, rfl⟩ := Finset.mem_map.1 hm
          exact hmem γ hγ
      _ ≤ 2 ^ g := hV.2

theorem bounded_minimal_split_coefficient : BoundedMinimalSplitCoefficient := by
  intro ι _ T W g hW hg
  have hNonzero : splitOptionPolynomial T W ≠ 0 := by
    intro h
    apply hW
    apply rename_injective _ (splitOptionIndex_injective T)
    apply (sumAlgEquiv ℤ _ _).injective
    simpa [splitOptionPolynomial] using h
  obtain ⟨β, hβ, hMin2⟩ :=
    (splitOptionPolynomial T W).support.exists_min_image Finsupp.degree (support_nonempty.2 hNonzero)
  exact ⟨β, mem_support_iff.1 hβ,
    bounded_coeff_sum_alg_equiv8 (bounded_rename27 (splitOptionIndex_injective T) hg) β, hMin2⟩

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.Size2
