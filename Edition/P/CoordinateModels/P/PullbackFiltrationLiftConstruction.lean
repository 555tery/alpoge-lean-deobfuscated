/- Reading edition
Defines the filtration on an algebra pulled back along an algebra map from graded spans,
then uses exponential factorizations of a representation to construct the required lift
data.
-/

module
public import P.CoordinateModels.E.ExponentialRefactorizationData

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials.GradedFamilies
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {c : ℕ → ℕ}
  {K A E : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A] [Ring E] [Algebra K E]

def weightedColumnBlocks {t : WittMultiIndex dep →₀ E} (ht : IsWittRepresentation p K t) (f : A →ₐ[K] E) :
    StructuralData K A (ι → ℕ) where
  G S := (gradedPiece p K t S).comap f.toLinearMap
  mono h := Submodule.comap_mono (Submodule.span_mono fun _ ⟨I, hI, e⟩ => ⟨I, h _ hI, e⟩)
  one h := Submodule.subset_span ⟨0, by rwa [slot_degree_zero], by simp [ht.zero]⟩
  mul h x y hx hy := by simpa using ht.mul_mem2 h hx hy

theorem mem_pullbackFiltration_iff {t : WittMultiIndex dep →₀ E} (ht : IsWittRepresentation p K t) {f :
    A →ₐ[K] E} {S : (ι → ℕ) → Prop} {x : A} :
    x ∈ (weightedColumnBlocks ht f).G S ↔ f x ∈ gradedPiece p K t S := Iff.rfl

variable [CharP K p] {D : ℕ} {t : WittMultiIndex (slotLengths dep) →₀ E} {f : A →ₐ[K] E}

theorem exists_val_eq_prod_wittCharacterSeries (hc : IsWittCharacterSequence p c) (ht : IsWittRepresentation p K t)
    (hCut3 : ∀ I (β : CoordIndex dep), p ^ (D + β.1.2 + 1) ≤ slotDegree p I β → t I = 0) (hf : Function.Injective f)
    {T : CoordPolynomial A (slotLengths dep)} (hT : IsWittExponential p T) (hcoeff : ∀ I, f (T.coeff I) = t I)
    (hValEq14 : ∀ y : CoordinateFamily p (CoordIndex dep) K, f (ev A (slotLengths dep) (CoordinateFamily.map
        (algebraMap K A) y) T) = val t y) :
    ∃ n M, SignedDigitExpansion p (weightedColumnBlocks ht f) D n ∧ (∀ β : CoordIndex dep, D + β.1.2 + 1 ≤ M) ∧
        ∀ z : CoordIndex dep → ℤ, val t (integerWittPoint p K z) =
      f (∏ β, ∏ i ∈ Finset.range M, wittCharacterSeries c (β.1.2 + 1) (z β : WittVector p A) (n β i)) := by
  obtain ⟨M, hM⟩ := Finite.exists_le fun β : CoordIndex dep => D + β.1.2 + 1
  obtain ⟨n, h1, h2, h3⟩ := hT.exists_restricted_action hc K M fun I β hI => hf (by
    rw [hcoeff, map_zero, hCut3 I β ((Nat.pow_le_pow_right (Fact.out : p.Prime).pos (hM β)).trans hI)])
  refine ⟨n, M, ⟨fun β i => ?_, h2, fun β x hx => hf ?_⟩, hM, fun z => ?_⟩
  · refine (Submodule.span_le.2 ?_ : coeffSpan p K T _ ≤ _) (h1 β i)
    rintro _ ⟨I, hI, rfl⟩
    exact (mem_pullbackFiltration_iff ht).2 (Submodule.subset_span ⟨I, hI, hcoeff I⟩)
  · have hb : gradedPiece p K t (fun w => p ^ (D + β.1.2 + 1) ≤ w β) ≤ ⊥ := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨I, hI, rfl⟩
      exact hCut3 I β hI
    rw [map_zero]
    exact hb ((mem_pullbackFiltration_iff ht).1 hx)
  · rw [← hValEq14, CoordinateFamily.map_integer_family, h3, map_prod (ev A _ _)]
    refine congrArg f (Finset.prod_congr rfl fun β _ => ?_)
    rw [map_prod]
    exact Finset.prod_congr rfl fun i _ => ev_integer_branchSelector (natCast_eq_zero_of_charP K) z β i _

omit [CharP K p] in
theorem map_mem_iSup_shiftedSpan {ht : IsWittRepresentation p K t} {S : WittMultiIndex dep → Prop} {x : A}
    (hx : x ∈ ((weightedColumnBlocks ht f).comap2 (shift p D)).G S) : f x ∈ ⨆ s ∈ {s | S s}, scaledGradedPiece p K D t s := by
  refine (Submodule.span_le.2 ?_ : gradedPiece p K t _ ≤ _) ((mem_pullbackFiltration_iff ht).1 hx)
  rintro _ ⟨I, ⟨s, hs, hI⟩, rfl⟩
  exact le_iSup₂_of_le (f := fun s (_ : s ∈ {s | S s}) => scaledGradedPiece p K D t s) s hs le_rfl
    (Submodule.subset_span ⟨I, congrFun hI, rfl⟩)

theorem lift_of_digit_factorization (hc : IsWittCharacterSequence p c) {ht : IsWittRepresentation p K t} {n :
    CoordIndex dep → ℕ → A} (h : SignedDigitExpansion p (weightedColumnBlocks ht f) D n) {M' : ℕ}
    {ν : ι → ℕ → A} (g : Refactorization p c (weightedColumnBlocks ht f) D n M' ν) {M : ℕ} (hM : ∀ β : CoordIndex dep, D + β.1.2 + 1 ≤ M)
    (hValEq14 : ∀ z : CoordIndex dep → ℤ, val t (integerWittPoint p K z) =
      f (∏ β, ∏ i ∈ Finset.range M, wittCharacterSeries c (β.1.2 + 1) (z β : WittVector p A) (n β i))) :
    Lift p K D t (integerCharacterPolynomial p dep c K) (f.comp (aeval fun β : CoordIndex dep => ν β.1.1 (dep β.1.1 - 1 - β.1.2)))
      fun β => f (n β D) where
  center_mem β := by
    refine (mem_pullbackFiltration_iff ht).1 ((weightedColumnBlocks ht f).mono ?_ (h.shifted_digit_mem_single β 0))
    rintro _ ⟨_, rfl, rfl⟩ γ
    rfl
  lead a L hL hL' := by
    have e : (L.map fun β => f (n β D) ^ a β).prod = f (∏ β, n β D ^ a β) := by
      rw [← Finset.eq_univ_of_forall (s := L.toFinset) fun β => List.mem_toFinset.2 (hL' β),
        List.prod_toFinset _ hL, map_list_prod, List.map_map]
      simp [Function.comp_def]
    rw [e, AlgHom.comp_apply, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp), ← map_sub]
    exact map_mem_iSup_shiftedSpan (g.lead h hc a)
  point z := by
    have hR : IsAdditiveRelation fun u w : CoordIndex dep → ℕ => ∀ β, w β ≤ u β :=
      ⟨fun _ => le_rfl, fun _ _ _ _ h h' β => add_le_add (h β) (h' β)⟩
    refine ⟨f (∏ β, negPrefixExpProduct p c D n β (z β.1.1)), (mem_pullbackFiltration_iff ht).1 ?_, ?_⟩
    · have := (weightedColumnBlocks ht f).prod_mem2 hR Finset.univ (a := fun β => Pi.single β (2 * p ^ (D + β.1.2)))
        (x := fun β => negPrefixExpProduct p c D n β (z β.1.1)) fun β _ => (weightedColumnBlocks ht f).mono (fun w hw γ => by
          by_cases e : γ = β
          · simpa [e] using hw.1
          · simp [hw.2 γ e]) (h.negPrefixExpProduct_mem_weight_le hc β _)
      rwa [Finset.univ_sum_single fun β : CoordIndex dep => 2 * p ^ (D + β.1.2)] at this
    · have e : aeval (fun β : CoordIndex dep => ν β.1.1 (dep β.1.1 - 1 - β.1.2)) (integerCharacterPolynomial p dep c K z) =
          ∏ β : CoordIndex dep, wittCharacterSeries c (dep β.1.1) (z β.1.1 : WittVector p A) (ν β.1.1 (dep β.1.1 - 1 - β.1.2)) := by
        rw [integerCharacterPolynomial, map_prod]
        refine Finset.prod_congr rfl fun β _ => ?_
        rw [← RingHom.coe_coe, map_witt_character_series, integerWittPoint, map_intCast, RingHom.coe_coe, aeval_X]
      rw [hValEq14, ← map_mul, ← Finset.prod_mul_distrib, AlgHom.comp_apply, e, ← map_sub,
        Finset.prod_congr rfl fun β _ => h.prod_mul_negPrefix_eq_tail hc β (z β.1.1) (hM β)]
      exact (mem_pullbackFiltration_iff ht).1 (g.trivialAbelianVariety h hc z)
  top β := by
    obtain ⟨q, hq, hq'⟩ := h.exists_poly_tail_prod_pow_p hc β
    refine ⟨f (negPrefixExpProduct p c D n β ((p : ℤ) ^ β.1.2)), (mem_pullbackFiltration_iff ht).1
        (h.negPrefixExpProduct_mem_weight_le hc β _), q, hq, ?_⟩
    rw [hValEq14, Finset.prod_eq_single β, ← map_mul, Pi.single_eq_same, h.prod_mul_negPrefix_eq_tail hc β _ (hM β), hq',
      ← map_pow, Polynomial.aeval_algHom_apply]
    · intro γ _ hγ
      rw [Pi.single_eq_of_ne hγ, Int.cast_zero]
      exact Finset.prod_eq_one fun i _ => truncExp_zero_witt hc.zero _ _
    · exact fun hβ => absurd (Finset.mem_univ β) hβ

end AuxiliaryTheory.CoordinateModels.WittPolynomials.GradedFamilies
