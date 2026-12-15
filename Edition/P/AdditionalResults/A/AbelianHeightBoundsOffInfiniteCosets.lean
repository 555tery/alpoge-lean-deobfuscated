/- Reading edition
Transfers logarithmic group laws and closed set equations to abelian charts, using the
empty boundary to eliminate the boundary contribution to height estimates.
-/

import P.AdditionalResults.A.AbelianProjectiveTransferStatements

namespace AbelianSetting2

open CategoryTheory AlgebraicGeometry MonObj NumberField Module MvPolynomial ArithmeticResults.LogCotangent2

namespace AbelianHeightBoundTransfer

variable {K : Ground2} {A : AbelianVariety2 K}

theorem ne_zero_of_ne_zero {m : ℕ} (c : A.importedCharts m) : m ≠ 0 := by
  rintro rfl
  let x : Spec (.of Algebraic2) := ⟨⊥, Ideal.isPrime_bot⟩
  have h : (1 : A.RationalPoint2 (algebraMap K Algebraic2)).left.base x ∈ (⊤ : A.X.left.Opens) := trivial
  rw [← c.cover] at h
  obtain ⟨j, -⟩ := TopologicalSpace.Opens.mem_iSup.1 h
  exact j.elim0

theorem exists_projective_group_model (projModel : ProjectiveGroupModel) (presentation : OrdinaryCotangentRealization) {r : ℕ} (c : A.importedCharts (r + 1)) :
    ∃ (n : ℕ) (ρ : Fin n → MvPolynomial (Fin (r + 1)) K) (ω : importedLogForms ρ) (G : ω.importedGroupLaw)
      (f : Additive (A.RationalPoint2 (algebraMap K Algebraic2)) ≃+ G.RationalPoint2 Algebraic2), Homogeneous2 ρ ∧ ω.Spanning2 ∧
      ω.Closed2 ∧ (∀ b, ω.Λ b = ∅) ∧ ∀ P x, (f (.ofMul P)).Has2 x ↔ c.RepresentsPoint P x := by
  obtain ⟨n, ρ, T, e, hρ, chart2, he⟩ := projModel K A r c
  obtain ⟨ω, G, span, closed, hΛ, hG⟩ := presentation K r (Fin n) ρ hρ T chart2
  obtain ⟨e', heBound2⟩ := hG Algebraic2
  exact ⟨n, ρ, ω, G, e.trans e', hρ, span, closed, hΛ, fun P x => (heBound2 _ x).trans (he P x)⟩

variable {r n : ℕ} {ρ : Fin n → MvPolynomial (Fin (r + 1)) K} {ω : importedLogForms ρ} {G : ω.importedGroupLaw}

theorem isOn_iff_of_chart_coordinates {c : A.importedCharts (r + 1)} {f : Additive (A.RationalPoint2 (algebraMap K Algebraic2)) ≃+ G.RationalPoint2 Algebraic2}
    (hf : ∀ P x, (f (.ofMul P)).Has2 x ↔ c.RepresentsPoint P x) {X : Set A.X.left} {n' : ℕ}
    {σ : Fin n' → MvPolynomial (Fin (r + 1)) K}
    (hσ : ∀ P y, c.RepresentsPoint P y → (Set.range P.left ⊆ X ↔ ∀ i, aeval y (σ i) = 0))
    (P : A.RationalPoint2 (algebraMap K Algebraic2)) : (f (.ofMul P)).On2 σ ↔ Set.range P.left ⊆ X :=
  (hσ P _ ((hf P _).1 ⟨(f (.ofMul P)).1.rep_nonzero, (f (.ofMul P)).1.mk_rep⟩)).symm

theorem boundaryCount_eq_zero_of_empty_boundary (hΛ : ∀ b, ω.Λ b = ∅) {F : Type} [Field F] [NumberField F] (z : Fin (r + 1) → F) :
    ω.boundaryCount2 z = 0 := by
  classical
  refine finsum_eq_zero_of_forall_eq_zero fun v => ?_
  rw [finsum_eq_if, if_neg]
  intro h
  obtain ⟨o, ho⟩ := Finite.exists_max fun j => v.valuation F (z j)
  obtain ⟨j, hj⟩ := h o (hΛ o)
  exact absurd (ho j) (not_le.2 hj)

def comapAdditiveEquiv {M N : Type} [Group M] [AddCommGroup N] (f : Additive M ≃+ N) (H : AddSubgroup N) : Subgroup M :=
  Subgroup.toAddSubgroup.symm (H.comap f.toAddMonoidHom)

theorem mem_pulled_back_subgroup_iff {M N : Type} [Group M] [AddCommGroup N] (f : Additive M ≃+ N) (H : AddSubgroup N)
    (b : M) : b ∈ comapAdditiveEquiv f H ↔ f (.ofMul b) ∈ H :=
  Iff.rfl

end AbelianHeightBoundTransfer

open AbelianHeightBoundTransfer in
theorem abelian_height_bound_of_log_bound : AbelianHeightBoundTransfer := by
  intro projModel cut presentation offCosetsWithIff K _ A m c X hX
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (ne_zero_of_ne_zero c)
  obtain ⟨n', σ, hSigmaHalf, hσ⟩ := cut K A r c X hX
  obtain ⟨n, ρ, ω, G, f, hρ, span, closed, hΛ, hf⟩ := exists_projective_group_model projModel presentation c
  obtain ⟨A₀, B₀, h⟩ := offCosetsWithIff K r (Fin n) (Fin n') ρ hρ ω G span closed σ hSigmaHalf
  refine ⟨B₀, fun F _ hLeAux3 P z hz hP => ?_⟩
  letI : Algebra K F := (IntermediateField.inclusion hLeAux3).toRingHom.toAlgebra
  haveI : IsScalarTower K F Algebraic2 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsAlgClosure F Algebraic2 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) F⟩
  rcases h F Algebraic2 z (f (.ofMul P)) ((hf P _).2 hz) ((isOn_iff_of_chart_coordinates hf hσ P).2 hP) with ⟨H, hH, hb⟩ | hz'
  · refine .inl ⟨comapAdditiveEquiv f H, ?_, fun b hb' => ?_⟩
    · exact Infinite.of_injective (β := H) (fun h => ⟨(f.symm h.1).toMul, by simp [mem_pulled_back_subgroup_iff, h.2]⟩)
        fun h h' e => Subtype.ext (f.symm.injective (by simpa using congrArg (fun x => Additive.ofMul x.1) e))
    · rw [← isOn_iff_of_chart_coordinates hf hσ, ofMul_mul, map_add]
      exact hb _ ((mem_pulled_back_subgroup_iff f H b).1 hb')
  · exact .inr (by simpa [boundaryCount_eq_zero_of_empty_boundary hΛ] using hz')

end AbelianSetting2
