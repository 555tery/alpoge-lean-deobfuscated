/- Reading edition
Uses finiteness of bounded integer polynomials and compatibility of regular evaluation to
construct a proper closed subset excluding several exceptional conditions simultaneously.
-/

module
public import P.Arithmetic.A.ArithmeticReductionStatements
public import P.Arithmetic.L.LocalRingsAndPointEvaluation

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2.AtlasMainInequalityReduction
open NumberField Module TopologicalSpace ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.SchemeSetting2 ArithmeticCore.Complete2 Variety2

private theorem bounded_coeff_natAbs_le {e : ℕ} {σ : Type} {H : MvPolynomial σ ℤ} (hH : Bounded2 e H)
    (s : σ →₀ ℕ) : (H.coeff s).natAbs ≤ 2 ^ e := by
  classical
  by_cases hs : s ∈ H.support
  · exact (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs)
      (fun _ _ => Nat.zero_le _) hs).trans hH.2
  · rw [MvPolynomial.mem_support_iff, not_not] at hs
    simp [hs]

private theorem coeff_mem_Icc_of_bounded {e : ℕ} {σ : Type} {H : MvPolynomial σ ℤ} (hH : Bounded2 e H)
    (s : σ →₀ ℕ) : H.coeff s ∈ Set.Icc (-(2 ^ e : ℤ)) (2 ^ e) := by
  have h : ((H.coeff s).natAbs : ℤ) ≤ 2 ^ e := by exact_mod_cast bounded_coeff_natAbs_le hH s
  rw [Int.natCast_natAbs] at h
  exact abs_le.mp h

private theorem bounded_support_le {e : ℕ} {σ : Type} {H : MvPolynomial σ ℤ} (hH : Bounded2 e H)
    {s : σ →₀ ℕ} (hs : s ∈ H.support) (i : σ) : s i ≤ e :=
  (MvPolynomial.monomial_le_degreeOf i hs).trans ((MvPolynomial.degreeOf_le_totalDegree H i).trans hH.1)

private theorem setOf_bounded_finite4 (σ : Type) [Finite σ] (e : ℕ) :
    {H : MvPolynomial σ ℤ | Bounded2 e H}.Finite := by
  classical
  have hT : (Set.univ.pi fun _ : σ → Fin (e + 1) => Set.Icc (-(2 ^ e : ℤ)) (2 ^ e)).Finite :=
    Set.Finite.pi fun _ => Set.finite_Icc _ _
  refine Set.Finite.of_finite_image (f := fun H : MvPolynomial σ ℤ => fun v : σ → Fin (e + 1) =>
    H.coeff (Finsupp.equivFunOnFinite.symm fun i => (v i : ℕ))) (hT.subset ?_) ?_
  · rintro _ ⟨H, hH, rfl⟩ v -
    exact coeff_mem_Icc_of_bounded hH _
  · intro H hH H' hHPrime hHEq
    ext s
    by_cases hs : s ∈ H.support ∨ s ∈ H'.support
    · have key : ∀ i, s i < e + 1 := fun i =>
        Nat.lt_succ_of_le (hs.elim (fun h => bounded_support_le hH h i) fun h => bounded_support_le hHPrime h i)
      have h := congrFun hHEq fun i => ⟨s i, key i⟩
      simpa only [Fin.val_mk, Finsupp.equivFunOnFinite_symm_coe] using h
    · rw [not_or, MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff, not_not, not_not] at hs
      rw [hs.1, hs.2]

private theorem isRegularAt_aeval_and_value_aeval2 {k : Type} [Field k] {V : Variety2 k} {F : Type} [Field F] [Algebra k F]
    (P : V.RationalPoint2 F) {σ : Type} (τ : σ → V.K) (hτ : ∀ j, IsRegularAt2 P.pt (τ j)) (H : MvPolynomial σ ℤ) :
    IsRegularAt2 P.pt (MvPolynomial.aeval τ H) ∧
      P.value2 (MvPolynomial.aeval τ H) = MvPolynomial.aeval (P.value2 ∘ τ) H := by
  induction H using MvPolynomial.induction_on with
  | C a =>
    have h : MvPolynomial.aeval τ (MvPolynomial.C a) = algebraMap k V.K (a : k) := by
      rw [MvPolynomial.aeval_C, eq_intCast, map_intCast]
    refine ⟨h ▸ isRegularAt_algebraMap _ _, ?_⟩
    rw [h, P.value_algebraMap]
    simp
  | add p r hp hr =>
    rw [map_add, map_add, P.value_add5 hp.1 hr.1, hp.2, hr.2]
    exact ⟨(localRing2 P.pt).add_mem hp.1 hr.1, rfl⟩
  | mul_X p j hp =>
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, P.value_mul7 hp.1 (hτ j), hp.2]
    exact ⟨(localRing2 P.pt).mul_mem hp.1 (hτ j), rfl⟩

private def closedComplement {X : Type} [TopologicalSpace X] (U : Opens X) : Closeds X :=
  ⟨(U : Set X)ᶜ, U.isOpen.isClosed_compl⟩

private theorem closed_complement_ne_top_of_mem {X : Type} [TopologicalSpace X] {U : Opens X} {x : X} (hx : x ∈ U) :
    closedComplement U ≠ ⊤ := by
  intro h
  have : x ∈ (closedComplement U : Set X) := by rw [h, Closeds.coe_top]; trivial
  exact this hx

theorem exists_equivalent_closed_lattice (hU : GenericProperClosedFacts) {k : Type} [Field k] [NumberField k] {V : Variety2 k} {q s : ℕ}
    (𝒜 : V.Atlas2 q s) (h𝒜 : ∀ i, ∃ x, x ∈ (𝒜.U i).1) (E : Finset ℕ) (Φ : Finset V.K) (hΦ : 0 ∉ Φ) {ι : Type}
    [Finite ι] (D : ι → V.Divisor2) : ∃ Z : Closeds V.X, Z ≠ ⊤ ∧
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.RationalPoint2 F), P.pt ∉ Z →
        (∀ i, P.pt ∈ (𝒜.U i).1) ∧ (∀ f ∈ Φ, IsUnitAt2 P.pt f) ∧ (∀ a, P.pt ∉ (D a).support2) ∧
          ∀ e ∈ E, ¬ Exceptional2 e (P.value2 ∘ 𝒜.τ) := by
  obtain ⟨expSet, hsupp, hunion⟩ := hU k V
  set S : Set (MvPolynomial (Fin V.dim) ℤ) := {H | H ≠ 0 ∧ ∃ e ∈ E, Bounded2 e H}
  have hSFinite : S.Finite := by
    refine (Set.Finite.biUnion E.finite_toSet fun e _ => setOf_bounded_finite4 (Fin V.dim) e).subset ?_
    rintro H ⟨-, e, he, hH⟩
    exact Set.mem_biUnion he hH
  have hAevalNe : ∀ H ∈ S, MvPolynomial.aeval 𝒜.τ H ≠ 0 := by
    rintro H ⟨hH, -⟩ h
    have h' : MvPolynomial.aeval 𝒜.τ (MvPolynomial.map (algebraMap ℤ ℚ) H) = 0 := by
      rw [MvPolynomial.aeval_map_algebraMap, h]
    have h0 := (algebraicIndependent_iff.1 𝒜.independent) _ h'
    exact hH (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (h0.trans (map_zero _).symm))
  set Ψ : Set V.K := (Φ : Set V.K) ∪ (fun H => MvPolynomial.aeval 𝒜.τ H) '' S
  have hPsiFinite : Ψ.Finite := Φ.finite_toSet.union (hSFinite.image _)
  have hZeroNotMem : (0 : V.K) ∉ Ψ := by
    rintro (h | ⟨H, hH, h⟩)
    · exact hΦ h
    · exact hAevalNe H hH h
  obtain ⟨Z₀, hZ0Proper, hZeroSpec4⟩ := expSet Ψ hPsiFinite hZeroNotMem
  choose suppClosed hSizeBound19 hOffMem using fun a => hsupp (D a)
  let closedFamily : Unit ⊕ Fin (q + 1) ⊕ ι → Closeds V.X
    | .inl _ => Z₀
    | .inr (.inl i) => closedComplement (𝒜.U i).1
    | .inr (.inr a) => suppClosed a
  have hFamilyNeTop : ∀ j, closedFamily j ≠ ⊤ := by
    rintro (_ | i | a)
    · exact hZ0Proper
    · obtain ⟨x, hx⟩ := h𝒜 i
      exact closed_complement_ne_top_of_mem hx
    · exact hSizeBound19 a
  obtain ⟨Z, hZNeTop, hZCover⟩ := hunion _ closedFamily hFamilyNeTop
  refine ⟨Z, hZNeTop, fun F _ _ _ P hP => ?_⟩
  have hoff : ∀ j, P.pt ∉ (closedFamily j : Set V.X) := fun j h => hP (hZCover j h)
  have hU' : ∀ i, P.pt ∈ (𝒜.U i).1 := fun i => by
    by_contra h
    exact hoff (.inr (.inl i)) h
  have hRegular : ∀ f ∈ Ψ, IsUnitAt2 P.pt f := hZeroSpec4 P.pt (hoff (.inl ()))
  refine ⟨hU', fun f hf => hRegular f (Or.inl hf), fun a h => hoff (.inr (.inr a)) (hOffMem a h), ?_⟩
  rintro e he ⟨H, hHNonneg, hErrorBound, hHouseZero⟩
  have hτ : ∀ l, IsRegularAt2 P.pt (𝒜.τ l) := fun l =>
    ((𝒜.embedCoordVars 0) _).2 (Algebra.subset_adjoin (R := k) (Set.mem_range_self (𝒜.base l))) P.pt (hU' 0)
  have hEvalSpec := (isRegularAt_aeval_and_value_aeval2 P 𝒜.τ hτ H).2
  have hunit := hRegular _ (Or.inr ⟨H, ⟨hHNonneg, e, he, hErrorBound⟩, rfl⟩)
  exact (P.value_ne_zero_iff_isUnitAt.2 hunit) (hEvalSpec.trans hHouseZero)

end ArithmeticCore.Complete2.AtlasMainInequalityReduction
