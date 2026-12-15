/- Reading edition
Shows high-weight derivative operators kill truncated polynomials and identifies images of
support-restricted subspaces with annihilators, combining these to build a projection onto
the truncated dual compatible with multiplication by product polynomials.
-/

module
public import P.CoordinateModels.G.GeneratorSubstitutionDegreeBounds

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials.TruncatedDuality
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K] {N : ℝ}

theorem deriv_eq_zero_of_weight_ge {I : WittMultiIndex dep} (hI : N ≤ indexWeight p 1 I) (Q : truncatedSpace p dep K N) :
    D p K I Q = 0 := by
  rw [← support_eq_empty, Finset.eq_empty_iff_forall_notMem]
  intro a ha
  obtain ⟨b, hb, hab⟩ := slot_degree_of_mem_diff_support ha
  have h1 : indexWeight p 1 b = indexWeight p 1 (a + I) := by rw [indexWeight_eq_slotVectorWeight,
      indexWeight_eq_slotVectorWeight, hab, slot_degree_add]
  have h2 := mem_weight_lt_iff.1 Q.2 b hb
  have h3 := indexWeight_nonneg (p := p) (ω := 1) (fun _ => zero_le_one) a
  rw [multiIndexWeight_add] at h1
  linarith

theorem prime_le_indexWeight_of_overflow {I : WittMultiIndex dep} {l : ι} (h : p ^ dep l ≤ slotDegree p I l) :
    (p : ℝ) ≤ indexWeight p 1 I := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  rw [indexWeight_eq_sum]
  refine le_trans ?_ (Finset.single_le_sum (fun l _ => by simp only [Pi.one_apply]; positivity) (Finset.mem_univ l))
  have h' : (p : ℝ) ^ dep l ≤ slotDegree p I l := by exact_mod_cast h
  rw [Pi.one_apply, one_mul, le_div_iff₀ (pow_pos hp _), mul_comm]
  exact mul_le_mul_of_nonneg_right h' hp.le

section image
variable {A : Type} [CommRing A] [Algebra K A] {T : CoordPolynomial A dep} {ν : ι → ℕ → A}

theorem map_restrictSupport_eq_annihilator (h : IsWittExponential p T) (hν : ∀ l i, ν l i ∈ coeffSpan p K T (Pi.single l (p ^ i)))
    (hT : weightedCoeffBound p K ν T) (ε : A →ₗ[K] TruncatedDual p dep K N) (hε : ∀ I, ε (T.coeff I) =
        conjugationEndomorphism p K N I) (S : (ι → ℕ) → Prop) :
    (restrictSupport K {a : WittMultiIndex dep | S (reversedSlotDegree p a)}).map (ε.comp (gen dep K ν).toLinearMap) =
      truncatedAnnihilator p dep K N (restrictSupport K {a : WittMultiIndex dep | ¬ S (slotDegree p a)}) := by
  rw [annihilator_restrictSupport_eq_span]
  apply le_antisymm
  · rw [restrictSupport_eq_span, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    refine (Submodule.map_span_le ε _ _).2 ?_ ⟨_, gen_monomial_mem_coeffSpan h hν a, rfl⟩
    rintro _ ⟨I, hI, rfl⟩
    rw [hε]
    exact Submodule.subset_span ⟨I, fun h => h (hI ▸ ha), rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨I, hI, rfl⟩
    obtain ⟨φ, hφ, hPhiSpec⟩ := hT I
    refine ⟨φ, restrictSupport_mono K (fun a ha => ?_) hφ, ?_⟩
    · rw [Set.mem_ofPred_eq, show reversedSlotDegree p a = slotDegree p I from ha]
      exact not_not.1 hI
    · rw [LinearMap.comp_apply, hPhiSpec, hε]
end image

variable (p K N) in
def is_trivial_scaling : Module.End K (truncatedSpace p dep K N) →ₗ[K] TruncatedDual p dep K N :=
    LinearMap.llcomp K _ _ _ (conjugationEndomorphism p K N 0)

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem unitFunctional_mul (u u' : Module.End K (truncatedSpace p dep K N)) :
    is_trivial_scaling p K N (u * u') = u'.dualMap (is_trivial_scaling p K N u) := rfl

theorem exists_truncation_map_annihilator [CharP K p] [Infinite K] {c : ℕ → ℕ} (hc : IsWittCharacterSequence p c) (hN : N ≤ p) :
    ∃ π : CoordPolynomial K dep →ₗ[K] TruncatedDual p dep K N,
      (∀ S : (ι → ℕ) → Prop, (restrictSupport K {a : WittMultiIndex dep | S (reversedSlotDegree p a)}).map π =
        truncatedAnnihilator p dep K N (restrictSupport K {a : WittMultiIndex dep | ¬ S (slotDegree p a)})) ∧
      ∀ (z : ι → ℤ) (B M : Submodule K (CoordPolynomial K dep)), B.map π = truncatedAnnihilator p dep K N M →
        (B.map (LinearMap.mulLeft K (integerCharacterPolynomial p dep c K z))).map π =
          truncatedAnnihilator p dep K N (M.comap (translateWitt dep K (integerWittPoint p K z)).toLinearMap) := by
  obtain ⟨t, ht, hTruncation, hOperatorSpec⟩ := exists_truncated_operator_family (p := p) (dep := dep) (K := K) N
  obtain ⟨A, _, _, f, T, hf, hT, hRealization, hVal⟩ := ht.exists_universal_realization
  have hp : (p : A) = 0 := by rw [← map_natCast (algebraMap K A), CharP.cast_eq_zero, map_zero]
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
  have hCoeffZero : ∀ I l i, dep l ≤ i → p ^ i ≤ slotDegree p I l → T.coeff I = 0 := fun I l i hi h => by
    apply hf
    rw [hRealization, map_zero]
    refine LinearMap.ext fun Q => Subtype.ext ?_
    rw [hTruncation]
    exact deriv_eq_zero_of_weight_ge (hN.trans (prime_le_indexWeight_of_overflow ((Nat.pow_le_pow_right hp1 hi).trans h))) Q
  have hM : ∀ l, dep l ≤ Finset.univ.sup dep := fun l => Finset.le_sup (Finset.mem_univ l)
  obtain ⟨ν, hν, -, hNuSpec⟩ := hT.exists_restricted_action hc K (Finset.univ.sup dep) fun I l => hCoeffZero I l _ (hM l)
  have hNuZero : ∀ l i, dep l ≤ i → ν l i = 0 := fun l i hi => by
    refine (Submodule.span_eq_bot.2 ?_).le (hν l i)
    rintro _ ⟨I, hI, rfl⟩
    exact hCoeffZero I l i hi (by rw [hI, Pi.single_eq_same])
  have hgr : weightedCoeffBound p K ν T := hNuSpec ▸ weightedCoeffBound_prod_branchSelector hp hNuZero _
  have hε : ∀ I, ((is_trivial_scaling p K N).comp f.toLinearMap) (T.coeff I) = conjugationEndomorphism p K N I := fun I => by
    refine LinearMap.ext fun Q => ?_
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, hRealization, coeffFunctional_apply, ← constant_coeff_diff (p :=
        p), ← hTruncation]
    rfl
  refine ⟨_, map_restrictSupport_eq_annihilator hT hν hgr _ hε, fun z B M hB => ?_⟩
  have he : f (gen dep K ν (integerCharacterPolynomial p dep c K z)) = val t (integerWittPoint p K z) := by
    rw [gen_productPoly_eq_ev hc.zero hNuZero hM, ← hNuSpec, ← hVal, CoordinateFamily.map_integer_family]
  have hinv : ∀ y y' : CoordinateFamily p ι K, y + y' = 0 → ∀ Q, val t y (val t y' Q) = Q := fun y y' h Q => by
    apply Subtype.ext
    rw [hOperatorSpec, hOperatorSpec, ← translate_witt_add, h, translate_witt_zero, AlgHom.id_apply]
  rw [← annihilator_map_dualMap_eq_comap (hOperatorSpec (integerWittPoint p K z)) (hinv _ _ (add_neg_cancel _))
      (hinv _ _ (neg_add_cancel _)), ← hB,
    ← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  refine LinearMap.ext fun φ => ?_
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply]
  rw [mul_comm, map_mul, map_mul, he, unitFunctional_mul]

end AuxiliaryTheory.CoordinateModels.WittPolynomials.TruncatedDuality
