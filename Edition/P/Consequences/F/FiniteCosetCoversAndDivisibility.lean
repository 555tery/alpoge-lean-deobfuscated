/- Reading edition
Uses finite coset covers and a universal point to deduce divisibility under a closed
subgroup hypothesis, and proves integrality when all boundary sets are empty.
-/

module
public import P.Consequences.B.BoundedSpecialisationFrameData
public import P.Consequences.S.SpecialisationLocusInterface

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.TorsionReductionAnnihilatorStatement
open MvPolynomial

variable (S : ProductCompatibility)

theorem exists_finite_coset_representatives {H₀ : AddSubgroup (S.G.RationalPoint2 S.E)} (hfi : (H₀.addSubgroupOf ⊤).FiniteIndex) :
    ∃ R : Set (S.G.RationalPoint2 S.E), R.Finite ∧ ∀ p, ∃ c ∈ R, -c + p ∈ H₀ := by
  have : Finite (↥(⊤ : AddSubgroup (S.G.RationalPoint2 S.E)) ⧸ H₀.addSubgroupOf ⊤) :=
    AddSubgroup.finite_quotient_of_finiteIndex
  refine ⟨Set.range fun a : ↥(⊤ : AddSubgroup (S.G.RationalPoint2 S.E)) ⧸ H₀.addSubgroupOf ⊤ =>
    ((Quotient.out a : ↥(⊤ : AddSubgroup (S.G.RationalPoint2 S.E))) : S.G.RationalPoint2 S.E), Set.finite_range _, fun p => ?_⟩
  let a : ↥(⊤ : AddSubgroup (S.G.RationalPoint2 S.E)) ⧸ H₀.addSubgroupOf ⊤ :=
    QuotientAddGroup.mk ⟨p, AddSubgroup.mem_top p⟩
  refine ⟨_, ⟨a, rfl⟩, ?_⟩
  have h : (QuotientAddGroup.mk (Quotient.out a) : ↥(⊤ : AddSubgroup (S.G.RationalPoint2 S.E)) ⧸ H₀.addSubgroupOf ⊤) =
      QuotientAddGroup.mk ⟨p, AddSubgroup.mem_top p⟩ := Quotient.out_eq a
  rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at h
  simpa using h

theorem exists_cover_piece_closure_contains {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
    {Z : S.G.RationalPoint2 K₀} (hDataZ : S.specialisations Z = Set.univ) {R : Set (S.G.RationalPoint2 S.E)} (hR : R.Finite)
    (A : S.G.RationalPoint2 S.E → Set (S.G.RationalPoint2 S.E)) (hcov : ∀ p, ∃ c ∈ R, p ∈ A c) : ∃ c ∈ R, S.zariskiDominated (A c) Z := by
  classical
  by_contra hno
  push Not at hno
  have hq : ∀ c ∈ R, ∃ (q : MvPolynomial (Fin (S.r + 1)) S.E) (e : ℕ), q.IsHomogeneous e ∧
      (∀ p ∈ A c, aeval p.1.rep q = 0) ∧ aeval Z.1.rep q ≠ 0 := by
    intro c hc
    have h := hno c hc
    unfold ProductCompatibility.zariskiDominated at h
    push Not at h
    exact h
  choose! q e hqHomog hqv hDivMul using hq
  have imported_bound_spec : S.zariskiDominated Set.univ Z := hDataZ ▸ (ProductCompatibility.locus_vanishing_iff_specialises S Z Z).2 fun _ _ _ h => h
  have h0 := imported_bound_spec (∏ c ∈ hR.toFinset, q c) (∑ c ∈ hR.toFinset, e c)
    (IsHomogeneous.prod _ _ _ fun c hc => hqHomog c (hR.mem_toFinset.1 hc)) fun p _ => by
      obtain ⟨c, hc, hcp⟩ := hcov p
      rw [map_prod]
      exact Finset.prod_eq_zero (hR.mem_toFinset.2 hc) (hqv c hc p hcp)
  rw [map_prod] at h0
  exact (Finset.prod_ne_zero_iff.2 fun c hc => hDivMul c (hR.mem_toFinset.1 hc)) h0

theorem divisible_top_of_universal_point (hCE : ClosedSubgroupFiniteIndexModel) {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀]
    [IsScalarTower S.k S.E K₀] {Z : S.G.RationalPoint2 K₀} (hDataZ : S.specialisations Z = Set.univ) :
    isDivisibleSubgroup (⊤ : AddSubgroup (S.G.RationalPoint2 S.E)) := by
  obtain ⟨H₀, -, hfi, hDivEq2, K₁, _, _, _, _, Z₀, -, hCoeffZero⟩ := hCE S ⊤ fun _ _ => AddSubgroup.mem_top _
  obtain ⟨R, hR, hcov⟩ := exists_finite_coset_representatives S hfi
  obtain ⟨c, -, hClosed4⟩ := exists_cover_piece_closure_contains S hDataZ hR (fun c => S.specialisations (Z₀ + S.const K₁ c)) fun p => by
    obtain ⟨c, hc, hcp⟩ := hcov p
    refine ⟨c, hc, ?_⟩
    rw [ProductCompatibility.TranslationStabilizer.specialisations_add_const, hCoeffZero, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
    exact hcp
  have homogeneous_eq_span_variable_pow := (ProductCompatibility.locus_vanishing_iff_specialises S _ Z).1 hClosed4
  have hmem : ∀ p, -c + p ∈ H₀ := fun p => by
    have hZPow : p ∈ S.specialisations Z := hDataZ ▸ Set.mem_univ p
    have hp : p ∈ S.specialisations (Z₀ + S.const K₁ c) := fun q e hq h => hZPow q e hq (homogeneous_eq_span_variable_pow q e hq h)
    rw [ProductCompatibility.TranslationStabilizer.specialisations_add_const, hCoeffZero, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add] at hp
    exact hp
  have imported_bound_spec : ∀ p, p ∈ H₀ := fun p => by
    have h := H₀.sub_mem (hmem p) (hmem 0)
    rwa [add_zero, add_sub_cancel_left] at h
  intro m hm s _
  obtain ⟨s', -, hs'⟩ := hDivEq2 m hm s (imported_bound_spec s)
  exact ⟨s', AddSubgroup.mem_top s', hs'⟩

theorem integral_of_all_boundary_sets_empty (hΛ : ∀ b, S.ω.Λ b = ∅) (O : ValuationSubring S.E) (p : S.G.RationalPoint2 S.E) :
    S.Integral O p := by
  obtain ⟨o, -, ho⟩ := Finset.exists_max_image Finset.univ (fun l => O.valuation (p.1.rep l)) Finset.univ_nonempty
  have hNonzero : p.1.rep o ≠ 0 := by
    intro h0
    apply (importedLogForms.RationalPoint2.has_rep p).ne_zero_of_ne_zero
    funext l
    have h := ho l (Finset.mem_univ l)
    rw [h0, map_zero] at h
    exact (Valuation.zero_iff _).1 (le_antisymm h zero_le)
  refine (ProductCompatibility.integral_iff_integralAt S O (importedLogForms.RationalPoint2.has_rep p)).2 ⟨o, hΛ o, hNonzero, fun l => ?_⟩
  rw [← O.valuation_le_one_iff, map_div₀]
  exact div_le_one_of_le₀ (ho l (Finset.mem_univ l)) zero_le

end ArithmeticResults.LogCotangent2.TorsionReductionAnnihilatorStatement
