/- Reading edition
Shows that derivations of a characteristic zero field can be restricted to rational
scalars and extended to the algebraically closed base field, yielding constant field
representations of log form relations.
-/

module
public import P.Consequences.P.ProductCompatibilityBoundStatements
public import P.Consequences.S.SpecialisationLocusInterface
public import P.Consequences.D.DerivationsAndTranscendenceBases

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.ProductCompatibility
open MvPolynomial ArithmeticCore.V.Vojta

variable (S : ProductCompatibility)

private theorem derivation_extend_base {Ω : Type} [Field Ω] [CharZero Ω] [Algebra S.E Ω]
    (D : Derivation ℚ Ω Ω) : ∃ D' : Derivation S.E Ω Ω, ∀ x, D' x = D x := by
  have hE : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  refine ⟨{ toFun := D
            map_add' := D.map_add
            map_smul' := fun c x => ?_
            map_one_eq_zero' := D.map_one_eq_zero
            leibniz' := D.leibniz }, fun _ => rfl⟩
  have hc : D (algebraMap S.E Ω c) = 0 :=
    FieldDerivations.derivation_eq_zero_of_isAlgebraic D (hE.isAlgebraic c).algebraMap
  rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, Derivation.leibniz, hc, smul_zero, add_zero,
    smul_eq_mul]

private theorem derivation_restrict_rat {F Ω : Type} [Field F] [Field Ω] [CharZero Ω] [Algebra F Ω]
    (D : Derivation F Ω Ω) : ∃ D' : Derivation ℚ Ω Ω, ∀ x, D' x = D x :=
  ⟨{ toFun := D
     map_add' := D.map_add
     map_smul' := fun c x => map_rat_smul D c x
     map_one_eq_zero' := D.map_one_eq_zero
     leibniz' := D.leibniz }, fun _ => rfl⟩

theorem DifferentialBasisData.exists_log_derivative_combination_expansion {g : ℕ} {θ : S.k} {Ω C : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] [Field C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C]
    [Algebra C Ω] [IsScalarTower S.E C Ω] [IsScalarTower S.k C Ω] {P : S.G.RationalPoint2 Ω} {o : Fin (S.r + 1)}
    {ξ : Fin (S.r + 1) → Ω} (Γ : S.DifferentialBasisData g θ P o ξ C) :
    ∃ t : Fin Γ.p → Fin Γ.a → C, ∀ (D : Derivation S.E Ω Ω) i,
      ∑ b, Γ.lam i b • S.logDerivative D P b = ∑ j, algebraMap C Ω (t i j) * D (algebraMap C Ω (Γ.u j)) := by
  classical
  set y : Fin Γ.a ⊕ Γ.T → Ω := Sum.elim (fun i => algebraMap C Ω (Γ.u i)) fun t : Γ.T => ξ t with hy
  have hbasis : IsTranscendenceBasis ℚ y := Γ.basis
  obtain ⟨e, he⟩ := FieldDerivations.exists_dual_derivation_basis2 (E := ℚ) (C := Ω) (K := Ω) hbasis
  have hExp : ∀ (D : Derivation ℚ Ω Ω) x, D x = ∑ k, D (y k) * e k x := by
    intro D x
    have h0 : (D - ∑ k, D (y k) • e k) x = 0 := by
      refine FieldDerivations.derivation_zero_of_algebraic_adjoin _ ?_ (hbasis.isAlgebraic_field.isAlgebraic x)
      rintro _ ⟨j, rfl⟩
      simp [he, -Fintype.sum_sum_type]
    simpa [sub_eq_zero, -Fintype.sum_sum_type] using h0
  have hcomm : ∀ k l x, e k (e l x) = e l (e k x) := by
    intro k l x
    rw [← sub_eq_zero, ← Derivation.commutator_apply, hExp]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [Derivation.commutator_apply, he, he]
    split_ifs <;> simp
  choose hE5 heE using fun k => derivation_extend_base S (e k)
  have hLogDerivativeEq : ∀ (D : Derivation S.E Ω Ω) b, S.logDerivative D P b = S.ω.value2 b o ξ (D.restrictScalars S.k) :=
    fun D b => S.G.sum_term_eq_triple_form S.homogeneous b (D.restrictScalars S.k) Γ.has_transfer Γ.inChart
  have hLogDerivativeFormula : ∀ (D : Derivation S.E Ω Ω) b, S.logDerivative D P b = ∑ l, aeval ξ (S.ω.c b o l) * D (ξ l) :=
    fun D b => hLogDerivativeEq D b
  have hLin2 : ∀ (D : Derivation S.E Ω Ω) i, ∑ b, Γ.lam i b • S.logDerivative D P b =
      ∑ k, D (y k) * ∑ b, Γ.lam i b • S.logDerivative (hE5 k) P b := by
    intro D i
    obtain ⟨D₀, hDAux⟩ := derivation_restrict_rat D
    have hDXi : ∀ l, D (ξ l) = ∑ k, D (y k) * hE5 k (ξ l) := fun l => by
      rw [← hDAux, hExp]
      simp only [hDAux, heE]
    simp only [hLogDerivativeFormula, Algebra.smul_def, hDXi, Finset.mul_sum]
    refine (Finset.sum_congr rfl fun b _ => Finset.sum_comm).trans ?_
    refine Finset.sum_comm.trans ?_
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun l _ => by ring
  set τ : Fin Γ.p → Fin Γ.a → Ω := fun i j => ∑ b, Γ.lam i b • S.logDerivative (hE5 (Sum.inl j)) P b with hτ
  have hValUZero : ∀ (s : Γ.T) j, hE5 (Sum.inr s) (algebraMap C Ω (Γ.u j)) = 0 := by
    intro s j
    rw [heE]
    simpa [hy] using he (Sum.inr s) (Sum.inl j)
  have hZeroTerm : ∀ s i, ∑ b, Γ.lam i b • S.logDerivative (hE5 (Sum.inr s)) P b = 0 :=
    fun s => (Γ.kernel _).1 (hValUZero s)
  have hEvalEq6 : ∀ (D : Derivation S.E Ω Ω) i,
      ∑ b, Γ.lam i b • S.logDerivative D P b = ∑ j, τ i j * D (algebraMap C Ω (Γ.u j)) := by
    intro D i
    rw [hLin2, Fintype.sum_sum_type]
    simp only [hZeroTerm, mul_zero, Finset.sum_const_zero, add_zero, hy, Sum.elim_inl]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hclosed : ∀ s i j, e (Sum.inr s) (τ i j) = 0 := by
    intro s i j
    have hc : ∀ b, hE5 (Sum.inr s) (S.logDerivative (hE5 (Sum.inl j)) P b) =
        hE5 (Sum.inl j) (S.logDerivative (hE5 (Sum.inr s)) P b) := by
      intro b
      have h : hE5 (Sum.inr s) (S.ω.value2 b o ξ (hE5 (Sum.inl j))) -
          hE5 (Sum.inl j) (S.ω.value2 b o ξ (hE5 (Sum.inr s))) =
          S.ω.value2 b o ξ (fun x => hE5 (Sum.inr s) (hE5 (Sum.inl j) x) - hE5 (Sum.inl j) (hE5 (Sum.inr s) x)) :=
        S.closed Ω o ξ Γ.inChart b ((hE5 (Sum.inr s)).restrictScalars S.k) ((hE5 (Sum.inl j)).restrictScalars S.k)
      rw [hLogDerivativeEq, hLogDerivativeEq, ← sub_eq_zero]
      refine h.trans (Finset.sum_eq_zero fun l _ => ?_)
      simp only [heE, hcomm, sub_self, mul_zero]
    rw [← heE, hτ, map_sum]
    calc ∑ b, hE5 (Sum.inr s) (Γ.lam i b • S.logDerivative (hE5 (Sum.inl j)) P b)
        = ∑ b, hE5 (Sum.inl j) (Γ.lam i b • S.logDerivative (hE5 (Sum.inr s)) P b) :=
          Finset.sum_congr rfl fun b _ => by rw [Derivation.map_smul, Derivation.map_smul, hc]
      _ = hE5 (Sum.inl j) (∑ b, Γ.lam i b • S.logDerivative (hE5 (Sum.inr s)) P b) := (map_sum _ _ _).symm
      _ = 0 := by rw [hZeroTerm, map_zero]
  have halg : ∀ i j, IsAlgebraic (gen fun j => algebraMap C Ω (Γ.u j)) (τ i j) := by
    intro i j
    have : CharZero (gen fun j => algebraMap C Ω (Γ.u j)) :=
      charZero_of_injective_algebraMap (algebraMap ℚ (gen fun j => algebraMap C Ω (Γ.u j))).injective
    refine FieldDerivations.isAlgebraic_of_derivations_zero (fun D => ?_)
    obtain ⟨D₀, hDAux⟩ := derivation_restrict_rat D
    have hU : ∀ j, D₀ (algebraMap C Ω (Γ.u j)) = 0 := fun j => by
      rw [hDAux]
      exact D.map_algebraMap ⟨_, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩
    rw [← hDAux, hExp, Fintype.sum_sum_type]
    simp [hy, hU, hclosed]
  choose t ht using fun i j => RingHom.mem_range.1 ((Γ.closure (τ i j)).2 (halg i j))
  refine ⟨t, fun D i => ?_⟩
  rw [hEvalEq6]
  simp only [ht]

end ArithmeticResults.LogCotangent2.ProductCompatibility
