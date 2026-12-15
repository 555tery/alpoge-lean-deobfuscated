/- Reading edition
Expands bounded bivariate polynomials in monomials and shows that generators of the
relations between two chart expansions yield a spanning family of pluricanonical sections.
-/

module
public import P.Arithmetic.F.FourCanonicalNumeratorRepresentations
public import P.Arithmetic.H.HeightControlledRationalFunctionRing
public import P.Arithmetic.B.BivariateDegreeAndHomogenization

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration

open NumberField StatementData Polynomial coordinateData.V FunctionFields
open scoped Polynomial.Bivariate

section Triangle

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]

def boundedMonomialValue (D n : ℕ) (u v : A) (t : Fin (D + 1) × Fin n) : A :=
  if (t.1 : ℕ) + t.2 ≤ D then u ^ (t.1 : ℕ) * v ^ (t.2 : ℕ) else 0

def boundedPolynomialOfCoeffs (D n : ℕ) (c : Fin (D + 1) × Fin n → R) : R[X][Y] :=
  ∑ t, if (t.1 : ℕ) + t.2 ≤ D then C (C (c t) * X ^ (t.1 : ℕ)) * Y ^ (t.2 : ℕ) else 0

theorem aevalAeval_boundedPolynomialOfCoeffs (u v : A) (D n : ℕ) (c : Fin (D + 1) × Fin n → R) :
    aevalAeval u v (boundedPolynomialOfCoeffs D n c) = ∑ t, c t • boundedMonomialValue D n u v t := by
  simp only [boundedPolynomialOfCoeffs, boundedMonomialValue, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs <;> simp [Algebra.smul_def, mul_assoc]

theorem degree_boundedPolynomialOfCoeffs_lt (D n : ℕ) (c : Fin (D + 1) × Fin n → R) : (boundedPolynomialOfCoeffs D n c).degree < n := by
  rw [← mem_degreeLT]
  refine Submodule.sum_mem _ fun t _ => ?_
  split_ifs
  · rw [mem_degreeLT]
    exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast t.2.2)
  · exact Submodule.zero_mem _

theorem totalDegreeLE_boundedPolynomialOfCoeffs (D n : ℕ) (c : Fin (D + 1) × Fin n → R) : TotalDegreeLE D (boundedPolynomialOfCoeffs D n c) := by
  refine TotalDegreeLE.sum2 _ fun t _ => ?_
  split_ifs with ht
  · refine ((total_degree_le_C (natDegree_C_mul_X_pow_le _ _)).mul (total_degree_le_Y.pow _)).mono ?_
    omega
  · intro i j hij
    simp at hij

theorem eq_boundedPolynomialOfCoeffs {D n : ℕ} {q : R[X][Y]} (hq : q.degree < n) (hD : TotalDegreeLE D q) :
    q = boundedPolynomialOfCoeffs D n fun t => (q.coeff t.2).coeff t.1 := by
  have hsum {T : Type} [CommRing T] {r : T[X]} {m : ℕ} (h : r.degree < m) :
      ∑ i : Fin m, C (r.coeff i) * X ^ (i : ℕ) = r :=
    (sum_fin (fun i a => C a * X ^ i) (fun _ => by simp) h).trans (sum_C_mul_X_pow_eq r)
  have hc (j : ℕ) : ((q.coeff j)).degree < (D + 1 : ℕ) :=
    degree_le_natDegree.trans_lt <| by
      have := hD.nat_degree_coeff_le_sub j
      exact_mod_cast (show (q.coeff j).natDegree < D + 1 by omega)
  conv_lhs => rw [← hsum hq]
  simp only [boundedPolynomialOfCoeffs, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_lhs => rw [← hsum (hc j)]
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rfl
  · have : (q.coeff j).coeff i = 0 := by
      by_contra h0
      exact h (hD _ _ h0)
    simp [this]

end Triangle

theorem span_range_mul_right {F K : Type} [Field F] [Field K] [Algebra F K] {ι : Type} (w : ι → K) (c : K) :
    Submodule.span F (Set.range fun a => w a * c) =
      (Submodule.span F (Set.range w)).map (LinearMap.mulRight F c) := by
  rw [Submodule.map_span, ← Set.range_comp]
  rfl

namespace Datum3

variable {g d : ℕ} {X : Datum3 g d} {c : ℕ} {α : Type} [Fintype α] {e : α → X.K}
  {la la' : Fin 3 → α → Fin (c + 1)} {G G' : X.F[X][Y]}

abbrev ChartRelationIndex (g k : ℕ) : Type :=
  (Fin (k * (8 * g - 8) ^ 2 + 1) × Fin (8 * g - 8)) ⊕ (Fin (k * (8 * g - 8) ^ 2 + 1) × Fin (8 * g - 8))

def chartRelationTerm (e : α → X.K) (la la' : Fin 3 → α → Fin (c + 1)) (G G' : X.F[X][Y]) (k : ℕ) : ChartRelationIndex g k → X.K :=
  Sum.elim
    (fun t => boundedMonomialValue _ _ (chartX (evalLinearTriple e la)) (chartY (evalLinearTriple e la)) t /
      aevalAeval (chartX (evalLinearTriple e la)) (chartY (evalLinearTriple e la)) (derivative G) ^ (k * (8 * g - 8)))
    fun t => -(boundedMonomialValue _ _ (chartX (evalLinearTriple e la')) (chartY (evalLinearTriple e la')) t *
      (derivativeWrt X.F X.x (chartX (evalLinearTriple e la')) / derivativeWrt X.F X.x (chartX (evalLinearTriple e la))) ^ k /
      aevalAeval (chartX (evalLinearTriple e la')) (chartY (evalLinearTriple e la')) (derivative G') ^ (k * (8 * g - 8)))

theorem span_sections_of_chart_relations (hg : 2 ≤ g) (h : X.IsFourCanonicalChart e la G) (h' : X.IsFourCanonicalChart e la' G')
    (hcov : X.IsChartPairCover e la la' G G') {k : ℕ} (hk : 0 < k) {ι : Type}
    (z : ι → ChartRelationIndex g k → X.F)
    (hz : ∀ c, ∑ i, c i • chartRelationTerm e la la' G G' k i = 0 ↔ c ∈ Submodule.span X.F (Set.range z)) :
    Submodule.span X.F (Set.range fun a => (∑ t, z a (Sum.inl t) • chartRelationTerm e la la' G G' k (Sum.inl t)) *
      derivativeWrt X.F X.x (chartX (evalLinearTriple e la)) ^ k) = X.indexedComponent k := by
  obtain ⟨-, hY, hD⟩ := h.ne_zero_of_ne_zero
  obtain ⟨-, hY', hD'⟩ := h'.ne_zero_of_ne_zero
  let Φ : (ChartRelationIndex g k → X.F) →ₗ[X.F] X.K := ∑ t, (LinearMap.proj (R := X.F) (φ := fun _ => X.F)
    (Sum.inl t : ChartRelationIndex g k)).smulRight
    (chartRelationTerm e la la' G G' k (Sum.inl t) * derivativeWrt X.F X.x (chartX (evalLinearTriple e la)) ^ k)
  have hΦ : ∀ c, Φ c = (∑ t, c (Sum.inl t) • chartRelationTerm e la la' G G' k (Sum.inl t)) *
      derivativeWrt X.F X.x (chartX (evalLinearTriple e la)) ^ k := fun c => by
    simp [Φ, Finset.sum_mul]
  have hinr : ∀ c : ChartRelationIndex g k → X.F, ∑ t, c (Sum.inr t) • chartRelationTerm e la la' G G' k (Sum.inr t) =
      -((∑ t, c (Sum.inr t) • boundedMonomialValue _ _ (chartX (evalLinearTriple e la')) (chartY (evalLinearTriple e la')) t) *
        (derivativeWrt X.F X.x (chartX (evalLinearTriple e la')) / derivativeWrt X.F X.x (chartX (evalLinearTriple e la))) ^ k /
        aevalAeval (chartX (evalLinearTriple e la')) (chartY (evalLinearTriple e la')) (derivative G') ^ (k * (8 * g - 8))) :=
    fun c => by
      simp only [chartRelationTerm, Sum.elim_inr, smul_neg, Finset.sum_neg_distrib, Finset.sum_div, Finset.sum_mul,
        smul_div_assoc, smul_mul_assoc]
  have hrel : ∀ c : ChartRelationIndex g k → X.F, ∑ i, c i • chartRelationTerm e la la' G G' k i = 0 ↔
      ∑ t, c (Sum.inl t) • chartRelationTerm e la la' G G' k (Sum.inl t) =
      (∑ t, c (Sum.inr t) • boundedMonomialValue _ _ (chartX (evalLinearTriple e la')) (chartY (evalLinearTriple e la')) t) *
        (derivativeWrt X.F X.x (chartX (evalLinearTriple e la')) / derivativeWrt X.F X.x (chartX (evalLinearTriple e la))) ^ k /
        aevalAeval (chartX (evalLinearTriple e la')) (chartY (evalLinearTriple e la')) (derivative G') ^ (k * (8 * g - 8)) :=
    fun c => by rw [Fintype.sum_sum_type, hinr, ← sub_eq_add_neg, sub_eq_zero]
  have hinl : ∀ c : ChartRelationIndex g k → X.F, ∑ t, c (Sum.inl t) • chartRelationTerm e la la' G G' k (Sum.inl t) =
      aevalAeval (chartX (evalLinearTriple e la)) (chartY (evalLinearTriple e la)) (boundedPolynomialOfCoeffs _ _ fun t => c (Sum.inl t)) /
        aevalAeval (chartX (evalLinearTriple e la)) (chartY (evalLinearTriple e la)) (derivative G) ^ (k * (8 * g - 8)) :=
    fun c => by
      simp only [chartRelationTerm, Sum.elim_inl, aevalAeval_boundedPolynomialOfCoeffs, Finset.sum_div, smul_div_assoc]
  have hA : ∀ c, X.PluricanonicalNumerator (chartX (evalLinearTriple e la)) (chartY (evalLinearTriple e la)) G k (Φ c)
      (boundedPolynomialOfCoeffs _ _ fun t => c (Sum.inl t)) := fun c =>
    ⟨degree_boundedPolynomialOfCoeffs_lt _ _ _, totalDegreeLE_boundedPolynomialOfCoeffs _ _ _, by rw [hΦ, hinl]; field_simp⟩
  have hB : ∀ c, ∑ i, c i • chartRelationTerm e la la' G G' k i = 0 →
      X.PluricanonicalNumerator (chartX (evalLinearTriple e la')) (chartY (evalLinearTriple e la')) G' k (Φ c)
        (boundedPolynomialOfCoeffs _ _ fun t => c (Sum.inr t)) := fun c hc =>
    ⟨degree_boundedPolynomialOfCoeffs_lt _ _ _, totalDegreeLE_boundedPolynomialOfCoeffs _ _ _, by
      rw [hΦ, (hrel c).1 hc, aevalAeval_boundedPolynomialOfCoeffs]
      simp only [div_pow]
      field_simp⟩
  have hSpan : Submodule.span X.F (Set.range fun a => (∑ t, z a (Sum.inl t) • chartRelationTerm e la la' G G' k (Sum.inl t)) *
      derivativeWrt X.F X.x (chartX (evalLinearTriple e la)) ^ k) = (Submodule.span X.F (Set.range z)).map Φ := by
    rw [Submodule.map_span, ← Set.range_comp]
    congr 2
    funext a
    exact (hΦ (z a)).symm
  rw [hSpan]
  refine le_antisymm ?_ fun s hs => ?_
  · rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    exact mem_of_covering_chart_numerators h h' hcov (hA (z a)) (hB (z a) ((hz _).2 (Submodule.subset_span ⟨a, rfl⟩)))
  obtain ⟨N, hN⟩ := h.exists_pluricanonical_numerator hg hk hs
  obtain ⟨N', hN'⟩ := h'.exists_pluricanonical_numerator hg hk hs
  let c : ChartRelationIndex g k → X.F := Sum.elim (fun t => (N.coeff t.2).coeff t.1) fun t => (N'.coeff t.2).coeff t.1
  have e1 : aevalAeval (chartX (evalLinearTriple e la)) (chartY (evalLinearTriple e la)) (boundedPolynomialOfCoeffs _ _ fun t => c (Sum.inl t)) =
      aevalAeval (chartX (evalLinearTriple e la)) (chartY (evalLinearTriple e la)) N := by
    rw [eq_boundedPolynomialOfCoeffs (q := N) hN.degree_lt hN.total_degree_le]
    rfl
  have e2 : ∑ t, c (Sum.inr t) • boundedMonomialValue _ _ (chartX (evalLinearTriple e la')) (chartY (evalLinearTriple e la')) t =
      aevalAeval (chartX (evalLinearTriple e la')) (chartY (evalLinearTriple e la')) N' := by
    rw [eq_boundedPolynomialOfCoeffs (q := N') hN'.degree_lt hN'.total_degree_le, aevalAeval_boundedPolynomialOfCoeffs]
    rfl
  have n1 := eq_div_of_mul_eq (pow_ne_zero _ hD) hN.eq
  have hFirstBound4 := eq_div_of_mul_eq (pow_ne_zero _ hD') hN'.eq
  refine ⟨c, (hz c).1 ((hrel c).2 ?_), ?_⟩
  · rw [hinl, e1, e2, n1, hFirstBound4]
    simp only [div_pow]
    field_simp
  · rw [hΦ, hinl, e1, n1]
    field_simp

end Datum3

namespace rationalFamilyRing

variable {Ω : Type} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)] {H : Ω → ℝ}
  {K : Ω → Type} [∀ o, Field (K o)] [∀ o, Algebra (F o) (K o)] {x y : ∀ o, K o}

theorem sum_smul_mem_rationalFamilyRing {ι : Type} [Fintype ι] (c : ι → heightControlledRing F H) {w : ι → ∀ o, K o}
    (hw : ∀ i, w i ∈ rationalFamilyRing F H x y) :
    (fun o => ∑ i, (c i).1 o • w i o) ∈ rationalFamilyRing F H x y := by
  convert sum_mem fun i (_ : i ∈ Finset.univ) => smul_mem3 (c i) (hw i) using 1
  funext o
  simp [Finset.sum_apply]

end rationalFamilyRing

end ArithmeticCore.FrobeniusProjectiveFiltration
