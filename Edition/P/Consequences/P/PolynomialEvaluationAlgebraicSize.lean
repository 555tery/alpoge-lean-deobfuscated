/- Reading edition
Bounds polynomial support by degree and variable count, then controls the algebraic size
of evaluated polynomials with bounded coefficients and arguments using five growth
iterations.
-/

module
public import P.Consequences.B.BoundedSpecializationAndFrameMonotonicity
public import P.Consequences.B.BoundedChartArithmetic

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open MvPolynomial ArithmeticCore.V.Vojta

namespace SpecialisationSizeBound

private theorem exponent_le_sum_exponents {n : Type} (s : n →₀ ℕ) (l : n) : s l ≤ s.sum fun _ e => e := by
  by_cases h : l ∈ s.support
  · exact Finset.single_le_sum (f := fun i => s i) (fun _ _ => Nat.zero_le _) h
  · simp [Finsupp.notMem_support_iff.1 h]

private theorem card_support_le_pow_of_card_total_degree_le {E n : Type} [CommSemiring E] [Fintype n] (P : MvPolynomial n E) {g d : ℕ}
    (hn : Fintype.card n ≤ g) (hd : P.totalDegree ≤ d) : Fintype.card P.support ≤ (d + 1) ^ g := by
  classical
  have hle : ∀ (s : P.support) (l : n), (s : n →₀ ℕ) l < d + 1 := fun s l =>
    Nat.lt_succ_of_le (((exponent_le_sum_exponents _ l).trans (le_totalDegree s.2)).trans hd)
  have hinj : Function.Injective fun s : P.support => fun l : n =>
      (⟨(s : n →₀ ℕ) l, hle s l⟩ : Fin (d + 1)) :=
    fun s s' h => Subtype.ext (Finsupp.ext fun l => by simpa using congrArg Fin.val (congrFun h l))
  calc Fintype.card P.support ≤ Fintype.card (n → Fin (d + 1)) := Fintype.card_le_of_injective _ hinj
    _ = (d + 1) ^ Fintype.card n := by simp
    _ ≤ (d + 1) ^ g := Nat.pow_le_pow_right (by omega) hn

theorem alg_of_size_aeval_five_iterates {G : ℕ → ℕ} (hG : Good G) (hR : Size2.QuotientClosure G) {E K τ : Type} [Field E] [Field K]
    [CharZero K] [Algebra E K] [Fintype τ] {y : τ → K} (hy : AlgebraicIndependent ℚ y) {d m : ℕ} (hm : m ≤ d)
    {V : Finset E} (hV : BoundedExceptionalSet d V) (c : MvPolynomial (Fin m) E) (hc : c.totalDegree ≤ d)
    (hVAux4 : ∀ α, c.coeff α ∈ V) (x : Fin m → K) (hx : ∀ l, AlgOfSize2 d y (x l)) :
    AlgOfSize2 (G^[5] d) y (aeval x c) := by
  classical
  let u : Fin m ⊕ V → K := Sum.elim x fun t => algebraMap E K t
  let A₀ : MvPolynomial (Fin m ⊕ V) ℤ :=
    ∑ α ∈ c.support, X (Sum.inr ⟨c.coeff α, hVAux4 α⟩) * ∏ l, X (Sum.inl l) ^ α l
  have hVal2 : aeval u A₀ = aeval x c := by
    simp only [A₀, u, map_sum, map_mul, map_prod, map_pow, aeval_X, Sum.elim_inr, Sum.elim_inl]
    rw [aeval_def, eval₂_eq']
  have hPointwise : ∀ α ∈ c.support,
      Bounded2 (1 + m * d) (X (Sum.inr ⟨c.coeff α, hVAux4 α⟩) * ∏ l, X (Sum.inl l) ^ α l : MvPolynomial (Fin m ⊕ V) ℤ) := by
    intro α hα
    have h := (bounded_X (σ := Fin m ⊕ V) (Sum.inr ⟨c.coeff α, hVAux4 α⟩)).mul
      (Bounded2.abelianProd (g := d) Finset.univ (fun l => (X (Sum.inl l) : MvPolynomial (Fin m ⊕ V) ℤ) ^ α l)
        fun l _ => (bounded_X_pow _ _).mono (((exponent_le_sum_exponents _ l).trans (le_totalDegree hα)).trans hc))
    simpa using h
  have hA₀ : Bounded2 (1 + m * d + c.support.card) A₀ := Bounded2.sum2 _ _ hPointwise
  have hsupp : c.support.card ≤ (d + 1) ^ m := by
    have := card_support_le_pow_of_card_total_degree_le c (g := m) (by simp) hc
    rwa [Fintype.card_coe] at this
  have h1 : d + 1 ≤ G^[1] d := by simpa using hG.lowerTail d
  have h2 : m ≤ G^[1] d := hm.trans (hG.le_growth_iterate 1 d)
  have h3 : (d + 1) ^ m ≤ G^[2] d := hG.twice_pow_le h1 h2
  have h4 : m * d ≤ G^[2] d := hG.val_prod_le_add h2 (hG.le_growth_iterate 1 d)
  have h5 : (d + 1) ^ m + m * d ≤ G^[3] d := hG.val_add_le h3 h4
  have h6 : 1 ≤ G^[3] d := by have := hG.add_le_iterate 3 d; omega
  have hAuxBound : (d + 1) ^ m + m * d + 1 ≤ G^[4] d := hG.val_add_le h5 h6
  have h7 : 1 + m * d + c.support.card ≤ G^[4] d := by omega
  have hu : ∀ i, AlgOfSize2 (G^[4] d) y (u i) := by
    rintro (l | ⟨t, ht⟩)
    · exact (hx l).mono (hG.le_growth_iterate 4 d)
    · obtain ⟨H, hH, hb, hz⟩ := hV.2 t ht
      refine ⟨rename (fun _ : Unit => (none : Option τ)) H, fun h => hH ?_,
        (hb.rename _).mono (hG.le_growth_iterate 4 d), ?_⟩
      · exact rename_injective _ (fun a b _ => Subsingleton.elim a b) (by rw [h, map_zero])
      · rw [aeval_rename]
        have : ((fun o : Option τ => o.elim (u (Sum.inr ⟨t, ht⟩)) y) ∘ fun _ : Unit => (none : Option τ)) =
            algebraMap E K ∘ fun _ => t := rfl
        rw [this, aeval_algebraMap_apply, hz, map_zero]
  have hq : QuotOfSize2 (G^[4] d) u (aeval x c) :=
    ⟨A₀, 1, hA₀.mono h7, bounded_one _, by simp, by rw [map_one, one_mul, hVal2]⟩
  rw [Function.iterate_succ_apply']
  exact (hR { K := K, τ := τ, y := y, indep := hy } (G^[4] d) (Fin m ⊕ V)).1 u _ hu hq

end SpecialisationSizeBound

open SpecialisationSizeBound in
theorem derive_specialisation_size_bound : SpecializationTransferFromEquations := by
  intro G G' hIndexJ hT hC S g K _ _ _ _ Ω _ _ _ _ P o ξ T hr hP ι _ W T' w hι hind hgen η y q b hEtaMulLower2
      hBnd hCoeffEq32 hbs hyMemDiff
  classical
  have hG : Good G := hIndexJ.1
  have hR : Size2.QuotientClosure G := hT.1.2.1
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap S.E K).injective
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap S.E Ω).injective
  haveI : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  have hg1 : 1 ≤ g := by omega
  obtain ⟨prodB, hNonneg6⟩ : ∃ prodB, aeval w (q prodB) ≠ 0 := by
    by_contra h
    push_neg at h
    exact hBnd.ne_zero_of_ne_zero (by ext l; simpa using h l)
  have hqW : aeval W (q prodB) ≠ 0 := fun h => hNonneg6 (hgen.1 _ h)
  have hXiNeZero : ξ prodB ≠ 0 := importedLogForms.RationalPoint2.Specialises2.ne_zero_of_ne_zero (E :=
      S.E) hyMemDiff hP.2.1 hBnd hNonneg6
  obtain ⟨combined, hXi⟩ : ∃ combined : Fin (S.r + 1) → K, combined = (ξ prodB)⁻¹ • ξ := ⟨_, rfl⟩
  obtain ⟨η', hHalf⟩ : ∃ η' : Fin (S.r + 1) → Ω, η' = fun l => (aeval W (q prodB))⁻¹ * aeval W (q l) := ⟨_, rfl⟩
  obtain ⟨y', hy'⟩ : ∃ y' : Fin (S.r + 1) → S.E, y' = fun l => (aeval w (q prodB))⁻¹ * aeval w (q l) := ⟨_, rfl⟩
  have hCombined11 : P.Has2 combined := hXi ▸ hP.2.1.smul (inv_ne_zero hXiNeZero)
  have hEtaHas : η.Has2 η' := by
    rw [hHalf]
    exact hEtaMulLower2.smul (inv_ne_zero hqW)
  have hyy' : y.Has2 y' := by
    rw [hy']
    exact hBnd.smul (inv_ne_zero hNonneg6)
  have hNormalized3 : combined prodB = 1 := by rw [hXi, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hXiNeZero]
  have hEtaHalf : η' prodB = 1 := by rw [hHalf]; exact inv_mul_cancel₀ hqW
  have hyPrimeSpec3 : y' prodB = 1 := by rw [hy']; exact inv_mul_cancel₀ hNonneg6
  have hyT : AlgebraicIndependent ℚ fun t : T => ξ t := (S.algebraic_independent_iff_rat _).1 hP.2.2.1
  have hCombinedSize : ∀ l, AlgOfSize2 (G g) (fun t : T => ξ t) (combined l) := by
    intro l
    have := ProductCompatibility.alg_of_size_aeval_div_aeval hR hyT ξ hP.2.2.2 (a := X l) (b := X prodB) ((bounded_X l).mono hg1)
      ((bounded_X prodB).mono hg1) (by simpa using hXiNeZero)
    simpa [hXi, div_eq_inv_mul] using this
  have hCountBound : Fintype.card T ≤ g := by
    rw [Fintype.card_coe]
    exact (Finset.card_le_univ T).trans (by simpa using hr)
  have hcard : Fintype.card (Fin (S.r + 1)) + Fintype.card T ≤ G g := by
    have := hG.val_add_le (i := 0) (b := g) (x := Fintype.card (Fin (S.r + 1))) (y := Fintype.card T)
      (by simpa using hr) (by simpa using hCountBound)
    simpa using this
  obtain ⟨V, s, hV, -, hDegreeEq8, hEstimate⟩ :=
    hC (G g) (Fin (S.r + 1)) T S.E K (fun t : T => ξ t) combined hcard hP.2.2.1 hCombinedSize
  have hBoundE2 : ∀ c ∈ s, aeval y' c = 0 :=
    (hEstimate S.E y').2 ((importedLogForms.RationalPoint2.specialises_iff_normalized_aeval (E :=
        S.E) hCombined11 hyy' hNormalized3 hyPrimeSpec3).1 hyMemDiff)
  refine (importedLogForms.RationalPoint2.specialises_iff_normalized_aeval (E :=
      S.E) hCombined11 hEtaHas hNormalized3 hEtaHalf).2 ((hEstimate Ω η').1 fun c hc => ?_)
  have hWSpec : AlgebraicIndependent ℚ fun t : T' => W t := (S.algebraic_independent_iff_rat _).1 hind
  obtain ⟨u, -, hUpperBound7⟩ := hCoeffEq32.exists_finite_approx_smul hEtaHas
  have hMulCoordOne : u * b prodB = 1 := by
    have := congrFun hUpperBound7 prodB
    rw [hEtaHalf, Pi.smul_apply, smul_eq_mul] at this
    exact this.symm
  have hQuotNe2 : b prodB ≠ 0 := right_ne_zero_of_mul_eq_one hMulCoordOne
  have hEtaSize : ∀ l, AlgOfSize2 (G^[2] g) (fun t : T' => W t) (η' l) := by
    intro l
    have := ProductCompatibility.alg_of_size_aeval_div_aeval hR hWSpec b hbs (a := X l) (b := X prodB) ((bounded_X l).mono hg1)
      ((bounded_X prodB).mono hg1) (by simpa using hQuotNe2)
    rw [congrFun hUpperBound7 l, Pi.smul_apply, smul_eq_mul, eq_inv_of_mul_eq_one_left hMulCoordOne, ← div_eq_inv_mul]
    simpa using this.mono (hG.le_growth_iterate 1 (G g))
  have hsize := alg_of_size_aeval_five_iterates hG hR hWSpec (d := G^[2] g) (hr.trans (hG.le_growth_iterate 2 g))
    (V := V) hV c (hDegreeEq8 c hc).1 (hDegreeEq8 c hc).2 η' hEtaSize
  have hle : G^[5] (G^[2] g) ≤ G' g := by
    rw [← Function.iterate_add_apply]
    exact (hG.iterate_le_jump (by have := hG.add_le_iterate 99 g; omega)).trans (by simpa using hIndexJ.2 g)
  have hRealization : ∀ {F : Type} [Field F] [Algebra S.E F] (v : ι → F) (u : F),
      aeval (fun o : Option ι => o.elim u v) (bind₁ (fun l => X none * rename some (q l)) c) =
        aeval (fun l => u * aeval v (q l)) c := by
    intro F _ _ v u
    have hf : (fun i => aeval (fun o : Option ι => o.elim u v) (X none * rename some (q i))) =
        fun l => u * aeval v (q l) := by
      funext l
      rw [map_mul, aeval_X, aeval_rename]
      rfl
    rw [aeval_bind₁, hf]
  by_contra h0
  have key := aeval_ne_zero_of_bounded_algebraicity (E := S.E) (hgen.1.adjoin_inverse (q prodB) hNonneg6)
    (fun t : T' => some (t : ι)) hind (hgen.mono hle).2 (bind₁ (fun l => X none * rename some (q l)) c)
    (by rw [hRealization, ← hHalf]; exact hsize) (by rw [hRealization, ← hHalf]; exact h0)
  exact key (by rw [hRealization, ← hy']; exact hBoundE2 c hc)

end ArithmeticResults.LogCotangent2
