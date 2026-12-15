/- Reading edition
Combines infinitesimal form existence with explicit section and transition data to obtain
a projective model of a torus extension equipped with logarithmic forms.
-/

module
public import P.Consequences.I.InfinitesimalTorusDecomposition
public import P.Consequences.P.ProjectiveTorusTangentFormula
public import P.Consequences.L.LogFormChartIndependence
public import P.Consequences.C.ChartPolynomialHomogenization

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open Module MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace TorusExtension
variable {T : ProjectiveGroupFunctor ρ} {t : ℕ} {E : TorusExtension T t}

theorem ChartData.projective_model_of_section_data (hF : InfinitesimalFormExistence) (hρ : Homogeneous2 ρ) (hT : ∀ j, T.degreeBound30 j) (D : E.ChartData) :
    E.HasProjectiveLogFormModel := by
  classical
  obtain ⟨n, ρ', hRhoBound2, hV, hC⟩ := D.exists_homogeneous_lift_equations hρ hT
  let G := D.group hT hV hC
  obtain ⟨o, e, h0⟩ := G.cover (0 : E.CoordinateFamily k)
  obtain ⟨-, M, cF, hhom, hMemRadical, hUnfold⟩ := hF k (ambientDimension r t) (Fin n) ρ' G o e h0
  have hinv : ∀ a l, ∃ (P : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) (κ : Fin t → k),
      D.HasInfinitesimalDecomposition cF a l P κ := fun a l => D.exists_infinitesimal_decomposition hT hV hC h0 hUnfold a l
  choose P κ hValLt4 using hinv
  choose D₀ hDAux using fun (a c : Fin (ambientDimension r t + 1)) (m : Fin (r + 1)) =>
    exists_homogenization_of_chart_poly (k := k) c (fun m => coord2 r t (index r t c).1 m (index r t c).2.2)
      (P a (index r t c).2.1 m)
  let d := Finset.univ.sup fun p : Fin (ambientDimension r t + 1) × Fin (ambientDimension r t + 1) × Fin (r + 1) =>
    D₀ p.1 p.2.1 p.2.2
  have hd : ∀ a c m, D₀ a c m ≤ d := fun a c m =>
    Finset.le_sup (f := fun p : Fin (ambientDimension r t + 1) × Fin (ambientDimension r t + 1) × Fin (r + 1) =>
      D₀ p.1 p.2.1 p.2.2) (Finset.mem_univ (a, c, m))
  choose hBasis2 hHStep hVecAux using fun a c m => hDAux a c m d (hd a c m)
  let mulTable : Fin (ambientDimension r t + 1) → Fin (ambientDimension r t + 1) → Fin (ambientDimension r t + 1) →
      MvPolynomial (Fin (ambientDimension r t + 1)) k := fun a c l =>
    if IsDiagonalChart r t c then cF a c l * MvPolynomial.X c ^ (d + 1)
    else extensionFormCoeffs c d (hBasis2 a c) (κ a (index r t c).2.1) l * MvPolynomial.X c ^ M
  have hCoord : ∀ c : Fin (ambientDimension r t + 1), coord2 r t (index r t c).1 (index r t c).2.1 (index r t c).2.2 = c :=
    fun c => (index r t).symm_apply_apply c
  have hRecover : ∀ l : Fin (r + 1), IsDiagonalChart r t (coord2 r t l l none) := fun l => by
    simp [IsDiagonalChart]
  have hint : ∀ {L : Type} [Field L] [Algebra k L] {x : Fin (ambientDimension r t + 1) → L},
      Interior2 (coordDependencies r t) x → ∃ b₀, x (coord2 r t b₀ b₀ none) ≠ 0 := by
    rintro L _ _ x ⟨c, hc, hx⟩
    obtain ⟨b₀, rfl⟩ := (is_diagonal_chart_iff c).1 ((boundary_eq_empty_iff c).1 hc)
    exact ⟨b₀, hx⟩
  have hNonzero : ∀ {L : Type} [Field L] [Algebra k L] {x : Fin (ambientDimension r t + 1) → L}, (∀ i, aeval x (ρ' i) = 0) →
      Interior2 (coordDependencies r t) x → ∀ {c}, x c ≠ 0 → ∀ ε, x (coord2 r t (index r t c).2.1 (index r t c).2.1 ε) ≠ 0 := by
    intro L _ _ x hx hI c hc ε
    obtain ⟨b₀, hb₀⟩ := hint hI
    exact D.diagonal_weight_coord_ne_zero hT hRhoBound2 hC hx hb₀ hc ε
  have hvc : ∀ {L : Type} [Field L] [Algebra k L] (a c : Fin (ambientDimension r t + 1))
      (x y : Fin (ambientDimension r t + 1) → L), IsDiagonalChart r t c → x c ≠ 0 →
      logValue2 (M + (d + 1)) (mulTable a c) (coordDependencies r t c) c x y = logValue2 M (cF a c) ∅ c x y := by
    intro L _ _ a c x y hc hxc
    rw [(boundary_eq_empty_iff c).2 hc, ← logValue_mul_chart_pow (cF a c) (d + 1) hxc]
    congr 1
    funext l
    simp only [mulTable, if_pos hc]
  have hEvalEq : ∀ {L : Type} [Field L] [Algebra k L] (a c : Fin (ambientDimension r t + 1))
      (x y : Fin (ambientDimension r t + 1) → L), ¬ IsDiagonalChart r t c → x c ≠ 0 →
      logValue2 (M + (d + 1)) (mulTable a c) (coordDependencies r t c) c x y =
        logValue2 (d + 1) (extensionFormCoeffs c d (hBasis2 a c) (κ a (index r t c).2.1)) (coordDependencies r t c) c x y := by
    intro L _ _ a c x y hc hxc
    rw [← logValue_mul_chart_pow (extensionFormCoeffs c d (hBasis2 a c) (κ a (index r t c).2.1)) M hxc, add_comm M]
    congr 1
    funext l
    simp only [mulTable, if_neg hc]
  have hVal2 : ∀ {L : Type} [Field L] [Algebra k L] {x y : Fin (ambientDimension r t + 1) → L},
      ArithmeticCore.Specialization16.IsTangentData ρ' x y → Interior2 (coordDependencies r t) x → ∀ a c, x c ≠ 0 →
      logValue2 (M + (d + 1)) (mulTable a c) (coordDependencies r t c) c x y =
        logValue2 M (cF a (coord2 r t (index r t c).2.1 (index r t c).2.1 none)) ∅
          (coord2 r t (index r t c).2.1 (index r t c).2.1 none) x y := by
    intro L _ _ x y hxy hI a c hxc
    by_cases hc : IsDiagonalChart r t c
    · have hcc : coord2 r t (index r t c).2.1 (index r t c).2.1 none = c := by
        obtain ⟨h1, h2⟩ := hc
        conv_rhs => rw [← hCoord c]
        rw [h1, h2]
      rw [hcc, hvc a c x y hc hxc]
    · have hx : ∀ i, aeval x (ρ' i) = 0 := fun i => (hxy.2 i).1
      have hc' : x (coord2 r t (index r t c).1 (index r t c).2.1 (index r t c).2.2) ≠ 0 := by rwa [hCoord c]
      rw [hEvalEq a c x y hc hxc, log_value_extension_form_coeffs hc d (hBasis2 a c) _ y hxc (hNonzero hx hI hxc none)
          (fun j => hNonzero hx hI hxc _),
        tangent_value_of_decomposition D hT hRhoBound2 hC hhom hMemRadical (hValLt4 a (index r t c).2.1) hxy (hNonzero hx hI hxc none) hc', hCoord c]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hVecAux a c m L x hxc]
      beta_reduce
      field_simp
      ring
  refine ⟨ambientDimension r t, n, ρ', G, fun R _ _ => AddEquiv.refl _, o, e,
    ⟨M + (d + 1), ambientDimension r t + 1, mulTable, coordDependencies r t, ?_, ?_, ?_, ?_⟩, rfl, hRhoBound2, fun R S _ _ _ _ f P => rfl, h0,
    fun b => boundary_eq_empty_iff b, ?_⟩
  · intro a c l
    by_cases hc : IsDiagonalChart r t c
    · simp only [mulTable, if_pos hc]
      exact (hhom a c l).mul (isHomogeneous_X_pow c (d + 1))
    · simp only [mulTable, if_neg hc]
      rw [add_comm M]
      exact (extension_form_coeffs_homogeneous c d (hHStep a c) _ l).mul (isHomogeneous_X_pow c M)
  · intro L _ _ x hx hI c hxc l hl
    rcases boundary_mem_cases hl with rfl | ⟨j, rfl⟩
    · exact hNonzero hx hI hxc none
    · exact hNonzero hx hI hxc _
  · intro L _ _ x hx hI a c hxc
    by_cases hc : IsDiagonalChart r t c
    · rw [hvc a c x x hc hxc]
      have h1 : ∑ l, aeval x (cF a c l) * x l = 0 := by simpa using congrArg (aeval x) (hMemRadical a c)
      simp [logValue2, h1]
    · rw [hEvalEq a c x x hc hxc, log_value_extension_form_coeffs hc d (hBasis2 a c) _ x hxc (hNonzero hx hI hxc none)
        (fun j => hNonzero hx hI hxc _)]
      rw [Finset.sum_eq_zero (fun m _ => by rw [show ∀ u v : L, u * v - v * u = 0 from fun u v => by ring,
          zero_div, mul_zero]),
        Finset.sum_eq_zero (fun j _ => by rw [div_self (hNonzero hx hI hxc _), div_self (hNonzero hx hI hxc none), sub_self,
          mul_zero]), add_zero]
  · intro L _ _ x y hxy hI a b b' hb hb'
    have hx : ∀ i, aeval x (ρ' i) = 0 := fun i => (hxy.2 i).1
    rw [hVal2 hxy hI a b hb, hVal2 hxy hI a b' hb',
      ← CotangentRealizationReduction.normalized_sum_eq_logValue (hhom a _) (hMemRadical a _) (hNonzero hx hI hb none),
      ← CotangentRealizationReduction.normalized_sum_eq_logValue (hhom a _) (hMemRadical a _) (hNonzero hx hI hb' none)]
    exact ProjectiveGroupFunctor.log_form_eq_across_charts G hRhoBound2 hUnfold hxy (hNonzero hx hI hb none) (hNonzero hx hI hb' none) (hRecover _) (hRecover _) a
  · intro R _ _ b x y P Q hP hQ
    show G.FieldInequalityAt (P - Q) o fun a => TrivSqZeroExt.inl (algebraMap k R (e a)) +
      TrivSqZeroExt.inr (∑ l, aeval x (mulTable a b l) * y l)
    by_cases hb : IsDiagonalChart r t b
    · have hxb : x b = 1 := by simpa using congrArg TrivSqZeroExt.fst (G.pointLift hQ).1
      have hFun : (fun a => TrivSqZeroExt.inl (algebraMap k R (e a)) +
          TrivSqZeroExt.inr (∑ l, aeval x (mulTable a b l) * y l) : Fin (ambientDimension r t + 1) → DualNumber R) =
          fun a => TrivSqZeroExt.inl (algebraMap k R (e a)) + TrivSqZeroExt.inr (∑ l, aeval x (cF a b l) * y l) :=
        funext fun a => by simp only [mulTable, if_pos hb, map_mul, map_pow, aeval_X, hxb, one_pow, mul_one]
      rw [hFun]
      exact hUnfold R b x y P Q hP hQ
    · by_cases hR : Subsingleton R
      · have : Subsingleton (DualNumber R) :=
          ⟨fun u v => TrivSqZeroExt.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
        have h := hUnfold R b x y P Q hP hQ
        convert h using 1
      · rw [not_subsingleton_iff_nontrivial] at hR
        have : Nontrivial (DualNumber R) :=
          ⟨⟨0, 1, fun h => zero_ne_one (α := R) (by simpa using congrArg TrivSqZeroExt.fst h)⟩⟩
        exact absurd (G.chartOf2 hQ) hb

end TorusExtension
end ArithmeticResults.LogCotangent2
