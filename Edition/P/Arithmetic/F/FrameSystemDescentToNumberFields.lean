/- Reading edition
Encodes frame polynomial systems as coefficient equations with bounded norms and degrees,
then uses an algebraic common zero to descend complex solutions to a number field with
height control.
-/

import P.Arithmetic.U.UniformQuadrupleHeightReduction

noncomputable section

namespace ArithmeticCore.DiophantineExamples.Field

open Classical MvPolynomial ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth
    ArithmeticCore.DiophantineExamples.ExplicitInequalities2 IntermediateField NumberField Height Module
open IsDedekindDomain GaussNorm

namespace frame_descends_to_number_field

abbrev frameIndex := Fin 3 ⊕ (Fin 4 × Fin 7 × Fin 7)

abbrev FrameUnknownIndex (n : ℕ) := frameIndex ⊕ (frameIndex × Fin n) ⊕ Fin 3

abbrev FrameCoeffIndex := frameIndex ⊕ Fin 3 ⊕ (Fin 4 × Fin 7 × Fin 3)

def isUnivariateSlot {n : ℕ} : FrameUnknownIndex n → Prop :=
  Sum.elim (fun _ => False) (Sum.elim (fun _ => True) (fun t => t = 2))

def toUnivariate2 {k : Type} [CommRing k] (P : MvPolynomial (Fin 2) k) : Polynomial k :=
  aeval ![Polynomial.X, 0] P

def frameEquation (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (k : Type) [CommRing k]
    (P : FrameUnknownIndex n → MvPolynomial (Fin 2) k) (e : FrameCoeffIndex) : MvPolynomial (Fin 2) k :=
  let F : MvPolynomial (Fin 2) k := Polynomial.aeval (X 0) f
  let φ := F ^ (2 * n ^ 2)
  let π := P (.inl (.inl 0))
  let g := P (.inl (.inl 1))
  let h := P (.inl (.inl 2))
  let E := fun i a j => P (.inl (.inr (i, a, j)))
  let A := P (.inr (.inr 0))
  let U := P (.inr (.inr 1))
  let R := P (.inr (.inr 2))
  Sum.elim (fun w => P (.inl w) ^ n +
      ∑ j : Fin n, P (.inr (.inl (w, j))) * P (.inl w) ^ (j : ℕ) * φ ^ (n - (j : ℕ)))
    (Sum.elim (fun t => ![U * A - R, π ^ n - F * g * φ ^ (n - 1), ∑ i, ∑ a, E i a 0 - φ - F * h] t)
      (fun x => ![if x.2.1 = 0 then 0 else
          E x.1 x.2.1 0 * ratio_scalar_descends c 1 (X 0) (X 1) x.1 * φ - π * E x.1 x.2.1 1 - F * E x.1 x.2.1 2 * φ,
        if x.2.1 = 0 then 0 else
          E x.1 x.2.1 0 * π ^ (x.2.1 : ℕ) -
            (ratio_scalar_descends c 1 (X 0) (X 1) x.1 * E x.1 x.2.1 3 + F ^ 7 * E x.1 x.2.1 4) * φ ^ (x.2.1 : ℕ),
        (E x.1 x.2.1 0 * A - F ^ quadraticDegreeBound n * E x.1 x.2.1 6) * φ ^ (quadraticDegreeBound n / branchExponent x.2.1) -
          π ^ (quadraticDegreeBound n / branchExponent x.2.1) * E x.1 x.2.1 5] x.2.2)) e

abbrev StructuralData (n r : ℕ) := (Fin r × (FrameUnknownIndex n ⊕ FrameCoeffIndex)) ⊕ Fin r

abbrev monicSlot {n r : ℕ} (j : Fin r) : StructuralData n r := .inl (j, .inl (.inr (.inr 2)))

def isFrameSolution (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (k : Type) [Field k]
    (D : MvPolynomial (Fin 2) k) (Q : k → Prop) (P : FrameUnknownIndex n → MvPolynomial (Fin 2) k) : Prop :=
  (∀ s, withinBounds n k Q (P s)) ∧ (∀ s, isUnivariateSlot s → ∀ m ∈ (P s).support, m 1 = 0) ∧
    (toUnivariate2 (P (.inr (.inr 2)))).Monic ∧
    (P (.inr (.inr 0))).totalDegree + 2 * quadraticDegreeBound n < quadraticDegreeBound n * f.natDegree ∧
    ∀ e, D ∣ frameEquation n c f k P e

abbrev CoordIndex {τ K0 : Type} [CommRing K0] (polyQbar : τ → MvPolynomial (Fin 2) K0) := Σ t : τ, (polyQbar t).support

def genericPoly2 {τ K0 : Type} [CommRing K0] (polyQbar : τ → MvPolynomial (Fin 2) K0) (t : τ) :
    MvPolynomial (Fin 2) (MvPolynomial (CoordIndex polyQbar) ℤ) :=
  ∑ m : (polyQbar t).support, monomial (m : Fin 2 →₀ ℕ) (X ⟨t, m⟩)

def coeffVector3 {τ : Type} (polyQbar : τ → MvPolynomial (Fin 2) ℂ) : CoordIndex polyQbar → ℂ :=
  fun v => (polyQbar v.1).coeff v.2

def coefficientEquations (n r : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ)
    (polyQbar : StructuralData n r → MvPolynomial (Fin 2) ℂ) : Set (MvPolynomial (CoordIndex polyQbar) ℤ) :=
  {p | ∃ (j : Fin r) (e : FrameCoeffIndex) (m : Fin 2 →₀ ℕ), p =
      (frameEquation n c f _ (fun s => genericPoly2 polyQbar (.inl (j, .inl s))) e -
        genericPoly2 polyQbar (.inr j) * genericPoly2 polyQbar (.inl (j, .inr e))).coeff m} ∪
  {p | ∃ (j : Fin r) (m : (polyQbar (monicSlot j)).support),
      (m : Fin 2 →₀ ℕ) = Finsupp.single 0 (toUnivariate2 (polyQbar (monicSlot j))).natDegree ∧ p = X ⟨monicSlot j, m⟩ - 1} ∪
  {p | ∃ m : Fin 2 →₀ ℕ, p =
      (∏ j, genericPoly2 polyQbar (.inr j) - map (Int.castRingHom (MvPolynomial (CoordIndex polyQbar) ℤ)) Ψ).coeff m}

def norm2 {σ : Type} (Q : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) : ℕ :=
  ∑ m ∈ Q.support, ∑ a ∈ (Q.coeff m).support, ((Q.coeff m).coeff a).natAbs

def coeffDegree {σ : Type} (Q : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) : ℕ :=
  Q.support.sup fun m => (Q.coeff m).totalDegree

def frameDegreeBound (n : ℕ) : ℕ := 3 * quadraticDegreeBound n * auxDegreeBound3 n

def yCell (n M : ℕ) : ℕ := 4 * M * 2 ^ n * (6 * n ^ 2 + 1) * (coeffHeightBound2 n + 1)

theorem one_le_of_frame {n : ℕ} {Ψ : MvPolynomial (Fin 2) ℤ} {c : Fin 4 → Fin 3 → ℤ} {k : Type}
    [Field k] {s : Fin 4 → k} {b x y : k} (h : ArithmeticCore.DiophantineExamples.Field.Frame n Ψ c s b x y) : 1 ≤ n := by
  by_contra hn
  have h0 : Ψ.totalDegree = 0 := by have := h.size.1.1; omega
  have hirr := h.exists_torsion_mul_eval_ne_zero
  rw [totalDegree_eq_zero_iff_eq_C] at h0
  rw [h0, map_C] at hirr
  rcases eq_or_ne ((Int.castRingHom ℚ) (Ψ.coeff 0)) 0 with hq | hq
  · rw [hq, C_0] at hirr; exact not_irreducible_zero hirr
  · exact hirr.not_isUnit ((isUnit_iff_ne_zero.mpr hq).map C)

theorem card_support_le_totalDegree_succ_sq {k : Type} [CommSemiring k] (P : MvPolynomial (Fin 2) k) :
    P.support.card ≤ (P.totalDegree + 1) ^ 2 := by
  have hsub : P.support ⊆
      ((Finset.range (P.totalDegree + 1)) ×ˢ (Finset.range (P.totalDegree + 1))).image
      (fun x => Finsupp.single 0 x.1 + Finsupp.single 1 x.2) := by
    intro m hm
    have hd := le_totalDegree hm
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hd
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range]
    refine ⟨(m 0, m 1), ⟨by omega, by omega⟩, ?_⟩
    ext i; fin_cases i <;> simp
  calc P.support.card ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_image_le
    _ = _ := by rw [Finset.card_product, Finset.card_range]; ring

theorem exists_cofactor_totalDegree_le {k : Type} [Field k] (Ψ P : MvPolynomial (Fin 2) k) (h : Ψ ∣ P) :
    ∃ C, P = Ψ * C ∧ C.totalDegree ≤ P.totalDegree := by
  obtain ⟨C, rfl⟩ := h
  by_cases hΨ : Ψ = 0
  · exact ⟨0, by simp [hΨ], by simp⟩
  by_cases hC : C = 0
  · exact ⟨0, by simp [hC], by simp⟩
  exact ⟨C, rfl, by rw [totalDegree_mul_of_isDomain hΨ hC]; omega⟩

theorem isFrameSolution_mono {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ}
    {k : Type} [Field k] {D : MvPolynomial (Fin 2) k} {Q Q' : k → Prop}
    {P : FrameUnknownIndex n → MvPolynomial (Fin 2) k}
    (h : isFrameSolution n c f k D Q P) (hQ : ∀ q, Q q → Q' q) : isFrameSolution n c f k D Q' P :=
  ⟨fun s => ⟨(h.1 s).1, fun m => hQ _ ((h.1 s).2 m)⟩, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

theorem map_frame_equation (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (k k' : Type) [CommRing k]
    [CommRing k'] (φ : k →+* k') (P : FrameUnknownIndex n → MvPolynomial (Fin 2) k) (e : FrameCoeffIndex) :
    map φ (frameEquation n c f k P e) = frameEquation n c f k' (fun s => map φ (P s)) e := by
  have hF : map φ (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) k) f) =
      Polynomial.aeval (X 0 : MvPolynomial (Fin 2) k') f := by
    rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, map_sum]
    simp [zsmul_eq_mul]
  rcases e with w | t | ⟨i, a, t⟩
  · simp [frameEquation, hF, map_sum]
  · fin_cases t <;> simp [frameEquation, hF, map_sum]
  · fin_cases t <;> simp [frameEquation, hF, ratio_scalar_descends] <;> split_ifs <;> simp [hF]


theorem aeval_X_zero_support_no_y {k : Type} [CommRing k] (p : Polynomial k) :
    ∀ m ∈ (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) k) p).support, m 1 = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    intro m hm
    rw [map_add] at hm
    rcases Finset.mem_union.mp (support_add hm) with h | h
    · exact hp m h
    · exact hq m h
  | monomial i a =>
    intro m hm
    rw [Polynomial.aeval_monomial, algebraMap_eq, X_pow_eq_monomial, C_mul_monomial,
      mul_one] at hm
    have := support_monomial_subset hm
    rw [Finset.mem_singleton] at this
    simp [this]

theorem to_univariate_aeval_X_zero {k : Type} [CommRing k] (p : Polynomial k) :
    toUnivariate2 (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) k) p) = p := by
  unfold toUnivariate2
  rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
  simp

theorem exists_frame_solution (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ)
    (k : Type) [Field k] (D : MvPolynomial (Fin 2) k) (Q : k → Prop)
    (h : ArithmeticCore.DiophantineExamples.Field.ExistsIntegralCertificate n c f D Q) : ∃ P, isFrameSolution n c f k D Q P := by
  obtain ⟨π, g, h, A, U, r, E, hW, hE, hA, hU, hdeg, hr, hCond4, h1, h2, h3, h4⟩ := h
  let W : frameIndex → MvPolynomial (Fin 2) k := Sum.elim ![π, g, h] (fun x => E x.1 x.2.1 x.2.2)
  have hEqAux2 : ∀ w, ArithmeticCore.DiophantineExamples.Field.IntegralWithBoundedCoeffs n f D Q (W w) := by
    rintro (t | ⟨i, a, j⟩)
    · fin_cases t
      · exact hW π (by simp)
      · exact hW g (by simp)
      · exact hW h (by simp)
    · exact hE i a j
  have hWW' : ∀ w, ∃ r : Fin n → Polynomial k,
      (∀ j, withinBounds n k Q (Polynomial.aeval (X 0) (r j))) ∧ D ∣
        W w ^ n + ∑ j, Polynomial.aeval (X 0) (r j) * W w ^ (j : ℕ) *
          (up f k ^ (2 * n ^ 2)) ^ (n - j) := fun w => (hEqAux2 w).2
  choose rr hPair5 hAll8 using hWW'
  let P : FrameUnknownIndex n → MvPolynomial (Fin 2) k := Sum.elim W
    (Sum.elim (fun x => Polynomial.aeval (X 0) (rr x.1 x.2)) ![A, U, Polynomial.aeval (X 0) r])
  refine ⟨P, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (w | x | t)
    · exact (hEqAux2 w).1
    · exact hPair5 x.1 x.2
    · fin_cases t
      · exact hA
      · exact hU
      · exact hCond4
  · rintro (w | x | t) hs m hm
    · exact hs.elim
    · exact aeval_X_zero_support_no_y _ m hm
    · have ht : t = 2 := hs
      subst ht
      exact aeval_X_zero_support_no_y r m hm
  · show (toUnivariate2 (Polynomial.aeval (X 0) r)).Monic
    rw [to_univariate_aeval_X_zero]
    exact hr
  · exact hdeg
  · rintro (w | t | ⟨i, a, t⟩)
    · exact hAll8 w
    · fin_cases t
      · exact h1
      · exact h2
      · exact h3
    · fin_cases t
      · by_cases ha : a = 0
        · simp [frameEquation, ha]
        · simpa [frameEquation, ha, P, W, up] using ((h4 i a).1 ha).1
      · by_cases ha : a = 0
        · simp [frameEquation, ha]
        · simpa [frameEquation, ha, P, W, up] using ((h4 i a).1 ha).2
      · exact (h4 i a).2

theorem aeval_to_univariate_of_no_y {k : Type} [CommRing k] (P : MvPolynomial (Fin 2) k)
    (hP : ∀ m ∈ P.support, m 1 = 0) : Polynomial.aeval (X 0) (toUnivariate2 P) = P := by
  have hc : (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) k)).comp
      (aeval ![Polynomial.X, 0] : MvPolynomial (Fin 2) k →ₐ[k] Polynomial k) =
      aeval ![X 0, 0] := by
    rw [MvPolynomial.comp_aeval]
    congr 1
    funext i
    fin_cases i <;> simp
  have h1 : Polynomial.aeval (X 0) (toUnivariate2 P) = aeval ![(X 0 : MvPolynomial (Fin 2) k), 0] P := by
    rw [toUnivariate2, ← hc]; rfl
  rw [h1]
  calc aeval ![(X 0 : MvPolynomial (Fin 2) k), 0] P
        = aeval ![X 0, 0] (∑ m ∈ P.support, monomial m (P.coeff m)) := by
        rw [← P.as_sum]
    _ = ∑ m ∈ P.support, monomial m (P.coeff m) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [aeval_monomial, monomial_eq, Finsupp.prod_fintype _ _ (by simp),
          Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, Fin.prod_univ_two, hP m hm]
        simp [algebraMap_eq]
    _ = P := P.as_sum.symm

theorem params_of_frame_solution (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ)
    (k : Type) [Field k] (D : MvPolynomial (Fin 2) k) (Q : k → Prop)
    (P : FrameUnknownIndex n → MvPolynomial (Fin 2) k)
    (h : isFrameSolution n c f k D Q P) : ArithmeticCore.DiophantineExamples.Field.ExistsIntegralCertificate n c f D Q := by
  obtain ⟨hWithin2, hGroundAll, hCoeffAux7, hScoreBound, hDataZ⟩ := h
  have hLocLeft : ∀ w j, Polynomial.aeval (X 0) (toUnivariate2 (P (.inr (.inl (w, j))))) =
      P (.inr (.inl (w, j))) := fun w j => aeval_to_univariate_of_no_y _ (hGroundAll _ (by simp [isUnivariateSlot]))
  have hLift22 : Polynomial.aeval (X 0) (toUnivariate2 (P (.inr (.inr 2)))) = P (.inr (.inr 2)) :=
    aeval_to_univariate_of_no_y _ (hGroundAll _ (by simp [isUnivariateSlot]))
  have hW : ∀ w : frameIndex, ArithmeticCore.DiophantineExamples.Field.IntegralWithBoundedCoeffs n f D Q (P (.inl w)) := by
    intro w
    refine ⟨hWithin2 _, fun j => toUnivariate2 (P (.inr (.inl (w, j)))), fun j => ?_, ?_⟩
    · rw [hLocLeft]; exact hWithin2 _
    · have := hDataZ (.inl w)
      simp only [frameEquation, Sum.elim_inl] at this
      simp only [hLocLeft, up]
      exact this
  refine ⟨P (.inl (.inl 0)), P (.inl (.inl 1)), P (.inl (.inl 2)), P (.inr (.inr 0)),
    P (.inr (.inr 1)), toUnivariate2 (P (.inr (.inr 2))), fun i a j => P (.inl (.inr (i, a, j))), ?_⟩
  dsimp only
  refine ⟨?_, fun i a j => hW _, hWithin2 _, hWithin2 _, hScoreBound, hCoeffAux7, ?_, ?_, ?_, ?_, ?_⟩
  · intro weightAt hPp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hPp
    rcases hPp with rfl | rfl | rfl <;> exact hW _
  · rw [hLift22]; exact hWithin2 _
  · have := hDataZ (.inr (.inl 0)); simpa [frameEquation, hLift22, up] using this
  · have := hDataZ (.inr (.inl 1)); simpa [frameEquation, up] using this
  · have := hDataZ (.inr (.inl 2)); simpa [frameEquation, up] using this
  · intro i a
    refine ⟨fun ha => ⟨?_, ?_⟩, ?_⟩
    · have := hDataZ (.inr (.inr (i, a, 0))); simpa [frameEquation, ha, up] using this
    · have := hDataZ (.inr (.inr (i, a, 1))); simpa [frameEquation, ha, up] using this
    · have := hDataZ (.inr (.inr (i, a, 2))); simpa [frameEquation, up] using this

theorem total_degree_add_le_of_le {k : Type} [CommRing k] {p q : MvPolynomial (Fin 2) k} {a : ℕ}
    (hp : p.totalDegree ≤ a) (hq : q.totalDegree ≤ a) : (p + q).totalDegree ≤ a :=
  (totalDegree_add p q).trans (max_le hp hq)

theorem total_degree_sub_le_of_le {k : Type} [CommRing k] {p q : MvPolynomial (Fin 2) k} {a : ℕ}
    (hp : p.totalDegree ≤ a) (hq : q.totalDegree ≤ a) : (p - q).totalDegree ≤ a :=
  (totalDegree_sub p q).trans (max_le hp hq)

theorem total_degree_mul_le_add {k : Type} [CommRing k] {p q : MvPolynomial (Fin 2) k} {a b : ℕ}
    (hp : p.totalDegree ≤ a) (hq : q.totalDegree ≤ b) : (p * q).totalDegree ≤ a + b :=
  (totalDegree_mul p q).trans (Nat.add_le_add hp hq)

theorem total_degree_pow_le_mul {k : Type} [CommRing k] {p : MvPolynomial (Fin 2) k} {a : ℕ}
    (hp : p.totalDegree ≤ a) (m : ℕ) : (p ^ m).totalDegree ≤ m * a :=
  (totalDegree_pow p m).trans (Nat.mul_le_mul_left m hp)

theorem total_degree_X_le_one {k : Type} [CommRing k] (s : Fin 2) :
    (X s : MvPolynomial (Fin 2) k).totalDegree ≤ 1 := by
  show (monomial (Finsupp.single s 1) (1 : k)).totalDegree ≤ 1
  exact (totalDegree_monomial_le _ _).trans (by simp)

theorem total_degree_int_cast {k : Type} [CommRing k] (z : ℤ) :
    ((z : MvPolynomial (Fin 2) k)).totalDegree = 0 := by
  rw [← map_intCast (C : k →+* MvPolynomial (Fin 2) k) z, totalDegree_C]

theorem total_degree_aeval_X_le {k : Type} [CommRing k] (f : Polynomial ℤ) :
    (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) k) f).totalDegree ≤ f.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  rw [zsmul_eq_mul]
  refine (total_degree_mul_le_add (total_degree_int_cast (k := k) (f.coeff i)).le
    (total_degree_pow_le_mul (total_degree_X_le_one (k := k) 0) i)).trans ?_
  have := Finset.mem_range.mp hi
  omega

theorem total_degree_ratio_scalar_le_one {k : Type} [CommRing k] (c : Fin 4 → Fin 3 → ℤ) (i : Fin 4) :
    (ratio_scalar_descends c 1 (X 0) (X 1) i : MvPolynomial (Fin 2) k).totalDegree ≤ 1 := by
  unfold ratio_scalar_descends
  refine total_degree_add_le_of_le (total_degree_add_le_of_le ?_ ?_) ?_
  · rw [mul_one, total_degree_int_cast]; omega
  · exact (total_degree_mul_le_add (total_degree_int_cast (k := k) _).le (total_degree_X_le_one 0)).trans (by omega)
  · exact (total_degree_mul_le_add (total_degree_int_cast (k := k) _).le (total_degree_X_le_one 1)).trans (by omega)

theorem total_degree_frame_equation_le (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (k : Type) [CommRing k]
    (P : FrameUnknownIndex n → MvPolynomial (Fin 2) k) (hP : ∀ s, (P s).totalDegree ≤ auxDegreeBound3 n)
    (hf : f.natDegree ≤ 6 * n ^ 2) (hn : 1 ≤ n) (e : FrameCoeffIndex) :
    (frameEquation n c f k P e).totalDegree ≤ frameDegreeBound n := by
  have h4 : 12 * n ^ 4 ≤ auxDegreeBound3 n := by
    have hNatBound : n ^ 4 ≤ n ^ 7 := Nat.pow_le_pow_right hn (by norm_num)
    have hPowLe31 : (9 : ℕ) ^ 2 ≤ 9 ^ 7 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    unfold auxDegreeBound3
    rw [mul_pow]
    nlinarith
  have hN : n + 14 ≤ quadraticDegreeBound n := by unfold quadraticDegreeBound; nlinarith
  have hn2 : n ^ 2 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  unfold frameDegreeBound
  set d := auxDegreeBound3 n
  have hBasicBound : 1 ≤ d := by nlinarith [Nat.one_le_pow 4 n hn]
  have hF : (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) k) f).totalDegree ≤ d :=
    (total_degree_aeval_X_le f).trans (by nlinarith)
  have hφ : ((Polynomial.aeval (X 0 : MvPolynomial (Fin 2) k) f) ^ (2 * n ^ 2)).totalDegree ≤ d :=
    (totalDegree_pow _ _).trans (by
      have := total_degree_aeval_X_le (k := k) f
      calc 2 * n ^ 2 * _ ≤ 2 * n ^ 2 * (6 * n ^ 2) := Nat.mul_le_mul_left _ (this.trans hf)
        _ = 12 * n ^ 4 := by ring
        _ ≤ d := h4)
  have hl : ∀ i, (ratio_scalar_descends c 1 (X 0) (X 1) i : MvPolynomial (Fin 2) k).totalDegree ≤ d :=
    fun i => (total_degree_ratio_scalar_le_one c i).trans hBasicBound
  have hNBound2 : quadraticDegreeBound n * d ≤ 3 * quadraticDegreeBound n * d := by nlinarith
  rcases e with w | t | ⟨i, a, t⟩
  · simp only [frameEquation, Sum.elim_inl]
    refine total_degree_add_le_of_le ((total_degree_pow_le_mul (hP _) n).trans (by nlinarith)) ?_
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
    refine (total_degree_mul_le_add (total_degree_mul_le_add (hP _) (total_degree_pow_le_mul (hP _) _))
      (total_degree_pow_le_mul hφ _)).trans ?_
    have hj : (j : ℕ) + (n - (j : ℕ)) = n := by have := j.2; omega
    calc d + (j : ℕ) * d + (n - (j : ℕ)) * d = d + ((j : ℕ) + (n - (j : ℕ))) * d := by ring
      _ = d + n * d := by rw [hj]
      _ ≤ 3 * quadraticDegreeBound n * d := by nlinarith
  · fin_cases t <;> simp only [frameEquation, Sum.elim_inr, Sum.elim_inl] <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    · exact (total_degree_sub_le_of_le (total_degree_mul_le_add (hP _) (hP _)) ((hP _).trans (by omega))).trans
        (by nlinarith)
    · have h1 := total_degree_mul_le_add (total_degree_mul_le_add hF (hP (.inl (.inl 1))))
        (total_degree_pow_le_mul hφ (n - 1))
      have h2 : (n - 1) * d + d = n * d := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hn]
      refine (total_degree_sub_le_of_le ((total_degree_pow_le_mul (hP _) n).trans (Nat.le_add_right _ d))
        (h1.trans (by omega))).trans (by nlinarith)
    · refine total_degree_sub_le_of_le (total_degree_sub_le_of_le ?_ (hφ.trans (by nlinarith)))
        ((total_degree_mul_le_add hF (hP _)).trans (by nlinarith))
      exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ =>
        (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a _ => (hP _).trans (by nlinarith)))
  · have hm : quadraticDegreeBound n / branchExponent a ≤ quadraticDegreeBound n := Nat.div_le_self _ _
    have hm' : quadraticDegreeBound n / branchExponent a * d ≤ quadraticDegreeBound n * d := Nat.mul_le_mul_right _ hm
    have ha : (a : ℕ) ≤ 6 := by have := a.2; omega
    have ha' : (a : ℕ) * d ≤ 6 * d := Nat.mul_le_mul_right _ ha
    fin_cases t <;> simp only [frameEquation, Sum.elim_inr] <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
      try split_ifs
    · rw [totalDegree_zero]; omega
    · refine total_degree_sub_le_of_le (total_degree_sub_le_of_le ?_ ?_) ?_
      · exact (total_degree_mul_le_add (total_degree_mul_le_add (hP _) (hl _)) hφ).trans (by nlinarith)
      · exact (total_degree_mul_le_add (hP _) (hP _)).trans (by nlinarith)
      · exact (total_degree_mul_le_add (total_degree_mul_le_add hF (hP _)) hφ).trans (by nlinarith)
    · rw [totalDegree_zero]; omega
    · refine total_degree_sub_le_of_le ?_ ?_
      · exact (total_degree_mul_le_add (hP _) (total_degree_pow_le_mul (hP _) _)).trans (by nlinarith)
      · refine (total_degree_mul_le_add (total_degree_add_le_of_le (a := 8 * d) ?_ ?_) (total_degree_pow_le_mul hφ _)).trans
          (by nlinarith)
        · exact (total_degree_mul_le_add (hl _) (hP _)).trans (by omega)
        · exact (total_degree_mul_le_add (total_degree_pow_le_mul hF 7) (hP _)).trans (by omega)
    · refine total_degree_sub_le_of_le ?_ ?_
      · refine (total_degree_mul_le_add (total_degree_sub_le_of_le (a := quadraticDegreeBound n * d + d) ?_ ?_)
          (total_degree_pow_le_mul hφ _)).trans (by nlinarith)
        · exact (total_degree_mul_le_add (hP _) (hP _)).trans (by nlinarith)
        · exact total_degree_mul_le_add (total_degree_pow_le_mul hF _) (hP _)
      · exact (total_degree_mul_le_add (total_degree_pow_le_mul (hP _) _) (hP _)).trans (by nlinarith)

theorem coeff_sum_eq_of_support_subset2 {τ R : Type} [CommRing R] (N : R → ℕ) (hNBound : N 0 = 0)
    (p : MvPolynomial τ R) (s : Finset (τ →₀ ℕ)) (hs : p.support ⊆ s) :
    ∑ m ∈ p.support, N (p.coeff m) = ∑ m ∈ s, N (p.coeff m) := by
  apply Finset.sum_subset hs
  intro m _ hm
  rw [notMem_support_iff.mp hm, hNBound]

theorem coeff_sum_add_le3 {τ R : Type} [CommRing R] (N : R → ℕ) (hNBound : N 0 = 0)
    (hAdd2 : ∀ a b, N (a + b) ≤ N a + N b) (p q : MvPolynomial τ R) :
    ∑ m ∈ (p + q).support, N ((p + q).coeff m) ≤
      ∑ m ∈ p.support, N (p.coeff m) + ∑ m ∈ q.support, N (q.coeff m) := by
  rw [coeff_sum_eq_of_support_subset2 N hNBound (p + q) _ support_add,
    coeff_sum_eq_of_support_subset2 N hNBound p (p.support ∪ q.support) Finset.subset_union_left,
    coeff_sum_eq_of_support_subset2 N hNBound q (p.support ∪ q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by rw [MvPolynomial.coeff_add]; exact hAdd2 _ _

theorem coeff_sum_neg {τ R : Type} [CommRing R] (N : R → ℕ) (hneg : ∀ a, N (-a) = N a)
    (p : MvPolynomial τ R) :
    ∑ m ∈ (-p).support, N ((-p).coeff m) = ∑ m ∈ p.support, N (p.coeff m) := by
  rw [support_neg]
  exact Finset.sum_congr rfl fun m _ => by rw [coeff_neg, hneg]

theorem coeff_sum_monomial_mul_le {τ R : Type} [CommRing R] (N : R → ℕ) (hNBound : N 0 = 0)
    (hmul : ∀ a b, N (a * b) ≤ N a * N b) (i : τ →₀ ℕ) (c : R) (q : MvPolynomial τ R) :
    ∑ m ∈ (monomial i c * q).support, N ((monomial i c * q).coeff m) ≤
      N c * ∑ m ∈ q.support, N (q.coeff m) := by
  have hs : (monomial i c * q).support ⊆ q.support.image (fun j => i + j) := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, coeff_monomial_mul'] at hm
    split_ifs at hm with h
    · rw [Finset.mem_image]
      refine ⟨m - i, ?_, add_tsub_cancel_of_le h⟩
      rw [MvPolynomial.mem_support_iff]
      intro h0
      rw [h0, mul_zero] at hm
      exact hm rfl
    · exact absurd rfl hm
  rw [coeff_sum_eq_of_support_subset2 N hNBound _ _ hs,
    Finset.sum_image (fun a _ b _ h => add_left_cancel h), Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => by rw [coeff_monomial_mul]; exact hmul _ _

theorem coeff_sum_mul_le2 {τ R : Type} [CommRing R] (N : R → ℕ) (hNBound : N 0 = 0)
    (hAdd2 : ∀ a b, N (a + b) ≤ N a + N b) (hmul : ∀ a b, N (a * b) ≤ N a * N b)
    (p q : MvPolynomial τ R) :
    ∑ m ∈ (p * q).support, N ((p * q).coeff m) ≤
      (∑ m ∈ p.support, N (p.coeff m)) * ∑ m ∈ q.support, N (q.coeff m) := by
  have hsum := Finset.le_sum_of_subadditive (fun r : MvPolynomial τ R =>
      ∑ m ∈ r.support, N (r.coeff m)) (by simp) (coeff_sum_add_le3 N hNBound hAdd2) p.support
    (fun i => monomial i (p.coeff i) * q)
  have hp : p * q = ∑ i ∈ p.support, monomial i (p.coeff i) * q := by
    conv_lhs => rw [as_sum p]
    rw [Finset.sum_mul]
  rw [hp]
  refine hsum.trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => coeff_sum_monomial_mul_le N hNBound hmul i _ q

theorem coeff_degree_le {σ : Type} (P : MvPolynomial (Fin 2) (MvPolynomial σ ℤ))
    (m : Fin 2 →₀ ℕ) : (P.coeff m).totalDegree ≤ coeffDegree P := by
  by_cases hm : m ∈ P.support
  · exact Finset.le_sup (f := fun m => (P.coeff m).totalDegree) hm
  · rw [notMem_support_iff.mp hm, totalDegree_zero]
    exact Nat.zero_le _

theorem coeff_norm_degree_add_mul_neg {σ : Type} (P Q : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) :
    norm2 (P + Q) ≤ norm2 P + norm2 Q ∧ norm2 (P * Q) ≤ norm2 P * norm2 Q ∧ norm2 (-P) = norm2 P ∧
      coeffDegree (P + Q) ≤ max (coeffDegree P) (coeffDegree Q) ∧ coeffDegree (P * Q) ≤ coeffDegree P + coeffDegree Q ∧
        coeffDegree (-P) = coeffDegree P := by
  have ha : ∀ r s : MvPolynomial σ ℤ, ∑ a ∈ (r + s).support, ((r + s).coeff a).natAbs ≤
      ∑ a ∈ r.support, (r.coeff a).natAbs + ∑ a ∈ s.support, (s.coeff a).natAbs :=
    coeff_sum_add_le3 Int.natAbs Int.natAbs_zero Int.natAbs_add_le
  have hm : ∀ r s : MvPolynomial σ ℤ, ∑ a ∈ (r * s).support, ((r * s).coeff a).natAbs ≤
      (∑ a ∈ r.support, (r.coeff a).natAbs) * ∑ a ∈ s.support, (s.coeff a).natAbs :=
    coeff_sum_mul_le2 Int.natAbs Int.natAbs_zero Int.natAbs_add_le
      (fun a b => (Int.natAbs_mul a b).le)
  have h0 : ∑ a ∈ (0 : MvPolynomial σ ℤ).support,
      ((0 : MvPolynomial σ ℤ).coeff a).natAbs = 0 := by
    simp
  refine ⟨coeff_sum_add_le3 (fun r : MvPolynomial σ ℤ => ∑ a ∈ r.support, (r.coeff a).natAbs)
      h0 ha P Q,
    coeff_sum_mul_le2 (fun r : MvPolynomial σ ℤ => ∑ a ∈ r.support, (r.coeff a).natAbs) h0 ha hm P Q,
    coeff_sum_neg (fun r : MvPolynomial σ ℤ => ∑ a ∈ r.support, (r.coeff a).natAbs)
      (fun r => coeff_sum_neg Int.natAbs Int.natAbs_neg r) P, ?_, ?_, ?_⟩
  · refine Finset.sup_le fun m _ => ?_
    rw [MvPolynomial.coeff_add]
    exact (totalDegree_add _ _).trans
      (max_le_max (coeff_degree_le P m) (coeff_degree_le Q m))
  · refine Finset.sup_le fun m _ => ?_
    rw [coeff_mul]
    exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ => (totalDegree_mul _ _).trans
      (add_le_add (coeff_degree_le P x.1) (coeff_degree_le Q x.2)))
  · unfold coeffDegree
    rw [support_neg]
    simp only [coeff_neg, totalDegree_neg]

theorem coeff_norm_monomial_const {σ : Type} (m : Fin 2 →₀ ℕ) (z : ℤ) :
    norm2 (monomial m (C z) : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) ≤ z.natAbs ∧
      coeffDegree (monomial m (C z) : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) = 0 := by
  by_cases hz : z = 0
  · subst hz
    simp [norm2, coeffDegree]
  · have hzAux4 : (C z : MvPolynomial σ ℤ) ≠ 0 := by simpa using hz
    refine ⟨le_of_eq ?_, ?_⟩
    · simp only [norm2, support_monomial, hzAux4, Finset.sum_singleton, coeff_monomial, ↓reduceIte]
      simp only [C_apply, support_monomial, hz, Finset.sum_singleton, coeff_monomial, ↓reduceIte]
    · simp only [coeffDegree, support_monomial, hzAux4, Finset.sup_singleton, coeff_monomial, ↓reduceIte,
        totalDegree_C]

theorem int_mul_monomial_one {σ : Type} (m : Fin 2 →₀ ℕ) (z : ℤ) :
    ((z : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) * monomial m 1) = monomial m (C z) := by
  rw [← map_intCast (C : MvPolynomial σ ℤ →+* MvPolynomial (Fin 2) (MvPolynomial σ ℤ)),
    ← map_intCast (C : ℤ →+* MvPolynomial σ ℤ), Int.cast_id, C_mul_monomial, mul_one]

theorem coeff_norm_sum_of_degree_zero {σ ι : Type} (s : Finset ι)
    (g : ι → MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) (hg : ∀ i ∈ s, coeffDegree (g i) = 0) :
    norm2 (∑ i ∈ s, g i) ≤ ∑ i ∈ s, norm2 (g i) ∧ coeffDegree (∑ i ∈ s, g i) = 0 := by
  induction s using Finset.induction_on with
  | empty => simp [norm2, coeffDegree]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ih' := ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    have hD := coeff_norm_degree_add_mul_neg (g a) (∑ i ∈ s, g i)
    have hga := hg a (Finset.mem_insert_self a s)
    refine ⟨hD.1.trans (Nat.add_le_add_left ih'.1 _), Nat.le_zero.mp ?_⟩
    calc coeffDegree (g a + ∑ i ∈ s, g i) ≤ max (coeffDegree (g a)) (coeffDegree (∑ i ∈ s, g i)) := hD.2.2.2.1
      _ = 0 := by rw [hga, ih'.2]; rfl

theorem frame_ingredient_norm_bounds (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (σ : Type)
    (hc : ∀ i j, (c i j).natAbs ≤ 2 ^ n) (hf1 : f.natDegree ≤ 6 * n ^ 2)
    (hf2 : ∀ i, |f.coeff i| ≤ (coeffHeightBound2 n : ℤ)) :
    norm2 (Polynomial.aeval (X 0) f : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) ≤
            (6 * n ^ 2 + 1) * coeffHeightBound2 n ∧
      coeffDegree (Polynomial.aeval (X 0) f : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) = 0 ∧
      (∀ i, norm2 (ratio_scalar_descends c 1 (X 0) (X 1) i : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) ≤ 3 * 2 ^ n ∧
        coeffDegree (ratio_scalar_descends c 1 (X 0) (X 1) i : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) = 0) ∧
      ∀ (P : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) (k : ℕ),
        norm2 (P ^ k) ≤ norm2 P ^ k ∧ coeffDegree (P ^ k) ≤ k * coeffDegree P := by
  have hPowBound8 : ∀ (P : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) (k : ℕ),
      norm2 (P ^ k) ≤ norm2 P ^ k ∧ coeffDegree (P ^ k) ≤ k * coeffDegree P := by
    intro P k
    induction k with
    | zero =>
      have h1 := coeff_norm_monomial_const (σ := σ) 0 1
      rw [← C_apply, map_one] at h1
      simp only [pow_zero, zero_mul]
      exact ⟨by simpa using h1.1, h1.2.le⟩
    | succ k ih =>
      have hD := coeff_norm_degree_add_mul_neg (P ^ k) P
      rw [pow_succ, pow_succ]
      refine ⟨hD.2.1.trans (Nat.mul_le_mul_right _ ih.1), hD.2.2.2.2.1.trans ?_⟩
      rw [Nat.succ_mul]
      exact Nat.add_le_add_right ih.2 _
  have hPointwise : ∀ (z : ℤ) (m : Fin 2 →₀ ℕ),
      norm2 ((z : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) * monomial m 1) ≤ z.natAbs ∧
        coeffDegree ((z : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) * monomial m 1) = 0 := by
    intro z m
    rw [int_mul_monomial_one]
    exact coeff_norm_monomial_const m z
  refine ⟨?_, ?_, ?_, hPowBound8⟩
  · rw [Polynomial.aeval_eq_sum_range]
    simp only [zsmul_eq_mul, X_pow_eq_monomial]
    have hs := coeff_norm_sum_of_degree_zero (Finset.range (f.natDegree + 1))
      (fun i => ((f.coeff i : ℤ) : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) *
        monomial (Finsupp.single 0 i) 1) (fun i _ => (hPointwise _ _).2)
    refine hs.1.trans ?_
    calc ∑ i ∈ Finset.range (f.natDegree + 1), norm2 (((f.coeff i : ℤ) :
          MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) * monomial (Finsupp.single 0 i) 1)
        ≤ ∑ _i ∈ Finset.range (f.natDegree + 1), coeffHeightBound2 n := by
          refine Finset.sum_le_sum fun i _ => (hPointwise _ _).1.trans ?_
          have h3 : ((f.coeff i).natAbs : ℤ) ≤ (coeffHeightBound2 n : ℤ) := by
            rw [Int.natCast_natAbs]; exact hf2 i
          exact_mod_cast h3
      _ = (f.natDegree + 1) * coeffHeightBound2 n := by simp
      _ ≤ (6 * n ^ 2 + 1) * coeffHeightBound2 n := Nat.mul_le_mul_right _ (by omega)
  · rw [Polynomial.aeval_eq_sum_range]
    simp only [zsmul_eq_mul, X_pow_eq_monomial]
    exact (coeff_norm_sum_of_degree_zero _ _ (fun i _ => (hPointwise _ _).2)).2
  · intro i
    have e : (ratio_scalar_descends c 1 (X 0) (X 1) i : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) =
        ∑ j : Fin 3, ((c i j : ℤ) : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) *
          monomial (![0, Finsupp.single 0 1, Finsupp.single 1 1] j) 1 := by
      simp [ratio_scalar_descends, Fin.sum_univ_three, X, ← C_apply]
    rw [e]
    have hs := coeff_norm_sum_of_degree_zero (Finset.univ : Finset (Fin 3))
      (fun j => ((c i j : ℤ) : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) *
        monomial (![0, Finsupp.single 0 1, Finsupp.single 1 1] j) 1) (fun j _ => (hPointwise _ _).2)
    refine ⟨hs.1.trans ?_, hs.2⟩
    calc ∑ j : Fin 3, norm2 (((c i j : ℤ) : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) *
          monomial (![0, Finsupp.single 0 1, Finsupp.single 1 1] j) 1)
        ≤ ∑ _j : Fin 3, 2 ^ n := Finset.sum_le_sum fun j _ => (hPointwise _ _).1.trans (hc i j)
      _ = 3 * 2 ^ n := by simp

theorem norm_degree_mul_pow_bound {σ : Type} {Y j j' d d' : ℕ} {P Q : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)}
    (hP : norm2 P ≤ Y ^ j ∧ coeffDegree P ≤ d) (hQ : norm2 Q ≤ Y ^ j' ∧ coeffDegree Q ≤ d') :
    norm2 (P * Q) ≤ Y ^ (j + j') ∧ coeffDegree (P * Q) ≤ d + d' := by
  obtain ⟨-, h2, -, -, h5, -⟩ := coeff_norm_degree_add_mul_neg P Q
  refine ⟨h2.trans ?_, h5.trans (Nat.add_le_add hP.2 hQ.2)⟩
  rw [pow_add]
  exact Nat.mul_le_mul hP.1 hQ.1

theorem norm_degree_pow_bound {σ : Type} {Y j d : ℕ} {P : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)} (k : ℕ)
    (hPowBound8 : norm2 (P ^ k) ≤ norm2 P ^ k ∧ coeffDegree (P ^ k) ≤ k * coeffDegree P)
    (hP : norm2 P ≤ Y ^ j ∧ coeffDegree P ≤ d) : norm2 (P ^ k) ≤ Y ^ (k * j) ∧ coeffDegree (P ^ k) ≤ k * d := by
  refine ⟨hPowBound8.1.trans ?_, hPowBound8.2.trans (Nat.mul_le_mul_left k hP.2)⟩
  rw [Nat.mul_comm k j, pow_mul]
  exact Nat.pow_le_pow_left hP.1 k

theorem norm_degree_weaken {σ : Type} {Y j d D V : ℕ} {P : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)}
    (hY : 1 ≤ Y) (hP : norm2 P ≤ Y ^ j ∧ coeffDegree P ≤ d) (hj : j ≤ D) (hd : d ≤ V) :
    norm2 P ≤ 1 * Y ^ D ∧ coeffDegree P ≤ V :=
  ⟨by rw [one_mul]; exact hP.1.trans (Nat.pow_le_pow_right hY hj), hP.2.trans hd⟩

theorem norm_degree_add_bound {σ : Type} {Z V a b : ℕ} {P Q : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)}
    (hP : norm2 P ≤ a * Z ∧ coeffDegree P ≤ V) (hQ : norm2 Q ≤ b * Z ∧ coeffDegree Q ≤ V) :
    norm2 (P + Q) ≤ (a + b) * Z ∧ coeffDegree (P + Q) ≤ V := by
  obtain ⟨h1, -, -, h4, -, -⟩ := coeff_norm_degree_add_mul_neg P Q
  refine ⟨h1.trans ?_, h4.trans (max_le hP.2 hQ.2)⟩
  rw [add_mul]
  exact Nat.add_le_add hP.1 hQ.1

theorem norm_degree_sub_bound {σ : Type} {Z V a b : ℕ} {P Q : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)}
    (hP : norm2 P ≤ a * Z ∧ coeffDegree P ≤ V) (hQ : norm2 Q ≤ b * Z ∧ coeffDegree Q ≤ V) :
    norm2 (P - Q) ≤ (a + b) * Z ∧ coeffDegree (P - Q) ≤ V := by
  obtain ⟨-, -, h3, -, -, h6⟩ := coeff_norm_degree_add_mul_neg Q Q
  rw [sub_eq_add_neg]
  exact norm_degree_add_bound hP ⟨by rw [h3]; exact hQ.1, by rw [h6]; exact hQ.2⟩

theorem norm_degree_sum_bound {σ ι : Type} {Z V a : ℕ} (s : Finset ι)
    (g : ι → MvPolynomial (Fin 2) (MvPolynomial σ ℤ))
    (h : ∀ i ∈ s, norm2 (g i) ≤ a * Z ∧ coeffDegree (g i) ≤ V) :
    norm2 (∑ i ∈ s, g i) ≤ (s.card * a) * Z ∧ coeffDegree (∑ i ∈ s, g i) ≤ V := by
  induction s using Finset.induction_on with
  | empty => simp [norm2, coeffDegree]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.add_mul, Nat.add_comm,
      Nat.one_mul]
    exact norm_degree_add_bound (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem norm_degree_mono_factor {σ : Type} {Z V a b : ℕ} {P : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)}
    (hP : norm2 P ≤ a * Z ∧ coeffDegree P ≤ V) (hab : a ≤ b) : norm2 P ≤ b * Z ∧ coeffDegree P ≤ V :=
  ⟨hP.1.trans (Nat.mul_le_mul_right Z hab), hP.2⟩

theorem lie_dimension_aux_le (n : ℕ) (hn : 1 ≤ n) : quadraticDegreeBound n + 2 + quadraticDegreeBound n * (2 *
    n ^ 2) ≤ auxDegreeBound3 n := by
  have h1 : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ hn
  have h2 : n ≤ n ^ 2 := by nlinarith
  have h3 : n ^ 4 ≤ n ^ 7 := Nat.pow_le_pow_right hn (by norm_num)
  have h4 : 1 ≤ n ^ 4 := Nat.one_le_pow _ _ hn
  have h5 : n ^ 2 * n ^ 2 = n ^ 4 := by ring
  have h6 : auxDegreeBound3 n = 4782969 * n ^ 7 := by unfold auxDegreeBound3; ring
  have h7 : quadraticDegreeBound n ≤ 252 * n ^ 2 := by unfold quadraticDegreeBound; nlinarith
  have hAuxBound : quadraticDegreeBound n * (2 * n ^ 2 + 1) ≤ 252 * n ^ 2 * (3 * n ^ 2) :=
    Nat.mul_le_mul h7 (by omega)
  rw [h6]
  nlinarith

theorem frame_equation_norm_degree_bound (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) {σ : Type}
    (T : FrameUnknownIndex n → MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) (M : ℕ) (hM : 1 ≤ M)
    (hT : ∀ s, norm2 (T s) ≤ M ∧ coeffDegree (T s) ≤ 1) (hn : 1 ≤ n) (hc : ∀ i j, (c i j).natAbs ≤ 2 ^ n)
    (hf1 : f.natDegree ≤ 6 * n ^ 2) (hf2 : ∀ i, |f.coeff i| ≤ (coeffHeightBound2 n : ℤ)) (e : FrameCoeffIndex) :
    norm2 (frameEquation n c f _ T e) ≤ (n + 90) * yCell n M ^ auxDegreeBound3 n ∧
        coeffDegree (frameEquation n c f _ T e) ≤ quadraticDegreeBound n + 1 := by
  obtain ⟨hF, hF0, hLin2, hPowBound8⟩ := frame_ingredient_norm_bounds n c f σ hc hf1 hf2
  have hYDef : yCell n M = 4 * M * 2 ^ n * (6 * n ^ 2 + 1) * (coeffHeightBound2 n + 1) := rfl
  have h2n : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hYComparison : M ≤ yCell n M := by
    rw [hYDef, show 4 * M * 2 ^ n * (6 * n ^ 2 + 1) * (coeffHeightBound2 n + 1) =
      M * (4 * 2 ^ n * (6 * n ^ 2 + 1) * (coeffHeightBound2 n + 1)) by ring]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have hYBound : 1 ≤ yCell n M := hM.trans hYComparison
  have hYCast : (6 * n ^ 2 + 1) * coeffHeightBound2 n ≤ yCell n M := by
    rw [hYDef, show 4 * M * 2 ^ n * (6 * n ^ 2 + 1) * (coeffHeightBound2 n + 1) =
      (6 * n ^ 2 + 1) * (coeffHeightBound2 n + 1) * (4 * M * 2 ^ n) by ring]
    calc (6 * n ^ 2 + 1) * coeffHeightBound2 n ≤ (6 * n ^ 2 + 1) * (coeffHeightBound2 n + 1) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by positivity)
  have hFamily2 : 3 * 2 ^ n ≤ yCell n M := by
    rw [hYDef, show 4 * M * 2 ^ n * (6 * n ^ 2 + 1) * (coeffHeightBound2 n + 1) =
      4 * 2 ^ n * (M * (6 * n ^ 2 + 1) * (coeffHeightBound2 n + 1)) by ring]
    calc 3 * 2 ^ n ≤ 4 * 2 ^ n := by omega
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by positivity)
  have hN1 : n ≤ quadraticDegreeBound n := by unfold quadraticDegreeBound; nlinarith
  have hPowAux : 7 ≤ quadraticDegreeBound n := by unfold quadraticDegreeBound; nlinarith
  have hND := lie_dimension_aux_le n hn
  set F : MvPolynomial (Fin 2) (MvPolynomial σ ℤ) := Polynomial.aeval (X 0) f with hFDef
  have b_le_T2 : ∀ s, norm2 (T s) ≤ yCell n M ^ 1 ∧ coeffDegree (T s) ≤ 1 :=
    fun s => ⟨by rw [pow_one]; exact (hT s).1.trans hYComparison, (hT s).2⟩
  have badSet : norm2 F ≤ yCell n M ^ 1 ∧ coeffDegree F ≤ 0 := ⟨by rw [pow_one]; exact hF.trans hYCast, hF0.le⟩
  have bL : ∀ i, norm2 (ratio_scalar_descends c 1 (X 0) (X 1) i : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) ≤
      yCell n M ^ 1 ∧ coeffDegree (ratio_scalar_descends c 1 (X 0) (X 1) i : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) ≤ 0 :=
    fun i => ⟨by rw [pow_one]; exact (hLin2 i).1.trans hFamily2, (hLin2 i).2.le⟩
  have hPowBounds2 : ∀ k ≤ quadraticDegreeBound n, norm2 ((F ^ (2 * n ^ 2)) ^ k) ≤ yCell n M ^ (quadraticDegreeBound n * (2 * n ^ 2)) ∧
      coeffDegree ((F ^ (2 * n ^ 2)) ^ k) ≤ 0 := by
    intro k hk
    have h := norm_degree_pow_bound k (hPowBound8 _ _) (norm_degree_pow_bound (2 * n ^ 2) (hPowBound8 _ _) badSet)
    refine ⟨h.1.trans (Nat.pow_le_pow_right hYBound ?_), by simpa using h.2⟩
    rw [Nat.mul_one]
    exact Nat.mul_le_mul_right _ hk
  have hFPowBound : norm2 (F ^ (2 * n ^ 2)) ≤ yCell n M ^ (quadraticDegreeBound n * (2 * n ^ 2)) ∧
      coeffDegree (F ^ (2 * n ^ 2)) ≤ 0 := by
    simpa using hPowBounds2 1 (by omega)
  generalize quadraticDegreeBound n * (2 * n ^ 2) = C at hPowBounds2 hFPowBound hND
  rcases e with w | t | ⟨i, a, t⟩
  · simp only [frameEquation, Sum.elim_inl]
    refine norm_degree_mono_factor (norm_degree_add_bound
      (norm_degree_weaken hYBound (norm_degree_pow_bound n (hPowBound8 _ _) (b_le_T2 _)) (by omega) (by omega))
      (norm_degree_sum_bound _ _ fun j _ => norm_degree_weaken hYBound (norm_degree_mul_pow_bound (norm_degree_mul_pow_bound (b_le_T2 _)
        (norm_degree_pow_bound j (hPowBound8 _ _) (b_le_T2 _))) (hPowBounds2 (n - j) (by omega))) ?_ ?_)) ?_
    · have := j.isLt; omega
    · have := j.isLt; omega
    · simp; omega
  · have hS : ∀ {P : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)} {b : ℕ},
        norm2 P ≤ b * yCell n M ^ auxDegreeBound3 n ∧ coeffDegree P ≤ quadraticDegreeBound n + 1 → b ≤ n + 90 →
        norm2 P ≤ (n + 90) * yCell n M ^ auxDegreeBound3 n ∧ coeffDegree P ≤ quadraticDegreeBound n + 1 :=
            fun h hb => norm_degree_mono_factor h hb
    fin_cases t <;>
      simp only [frameEquation, Sum.elim_inl, Sum.elim_inr, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
    · exact hS (norm_degree_sub_bound (norm_degree_weaken hYBound (norm_degree_mul_pow_bound (b_le_T2 _) (b_le_T2 _)) (by omega)
        (by omega)) (norm_degree_weaken hYBound (b_le_T2 _) (by omega) (by omega))) (by omega)
    · exact hS (norm_degree_sub_bound
        (norm_degree_weaken hYBound (norm_degree_pow_bound n (hPowBound8 _ _) (b_le_T2 _)) (by omega) (by omega))
        (norm_degree_weaken hYBound (norm_degree_mul_pow_bound (norm_degree_mul_pow_bound badSet (b_le_T2 _))
            (hPowBounds2 (n - 1) (by omega)))
          (by omega) (by omega))) (by omega)
    · refine hS (norm_degree_sub_bound (norm_degree_sub_bound
        (norm_degree_sum_bound _ _ fun i _ => norm_degree_sum_bound _ _ fun a _ =>
          norm_degree_weaken hYBound (b_le_T2 _) (by omega) (by omega))
        (norm_degree_weaken hYBound hFPowBound (by omega) (by omega)))
        (norm_degree_weaken hYBound (norm_degree_mul_pow_bound badSet (b_le_T2 _)) (by omega) (by omega))) ?_
      simp only [Finset.card_univ, Fintype.card_fin]
      omega
  · have hS : ∀ {P : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)} {b : ℕ},
        norm2 P ≤ b * yCell n M ^ auxDegreeBound3 n ∧ coeffDegree P ≤ quadraticDegreeBound n + 1 → b ≤ n + 90 →
        norm2 P ≤ (n + 90) * yCell n M ^ auxDegreeBound3 n ∧ coeffDegree P ≤ quadraticDegreeBound n + 1 :=
            fun h hb => norm_degree_mono_factor h hb
    have h0 : norm2 (0 : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) = 0 ∧
        coeffDegree (0 : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) = 0 := by simp [norm2, coeffDegree]
    have ha := a.isLt
    have hq := Nat.div_le_self (quadraticDegreeBound n) (branchExponent a)
    fin_cases t <;>
      simp only [frameEquation, Sum.elim_inr, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
    · split_ifs
      · rw [h0.1, h0.2]; omega
      · exact hS (norm_degree_sub_bound (norm_degree_sub_bound
          (norm_degree_weaken hYBound (norm_degree_mul_pow_bound (norm_degree_mul_pow_bound (b_le_T2 _) (bL _)) hFPowBound) (by omega)
            (by omega))
          (norm_degree_weaken hYBound (norm_degree_mul_pow_bound (b_le_T2 _) (b_le_T2 _)) (by omega) (by omega)))
          (norm_degree_weaken hYBound (norm_degree_mul_pow_bound (norm_degree_mul_pow_bound badSet (b_le_T2 _)) hFPowBound) (by omega)
            (by omega))) (by omega)
    · split_ifs
      · rw [h0.1, h0.2]; omega
      · rw [add_mul]
        exact hS (norm_degree_sub_bound
          (norm_degree_weaken hYBound (norm_degree_mul_pow_bound (b_le_T2 _) (norm_degree_pow_bound _ (hPowBound8 _ _) (b_le_T2 _)))
            (by omega) (by omega))
          (norm_degree_add_bound
            (norm_degree_weaken hYBound (norm_degree_mul_pow_bound (norm_degree_mul_pow_bound (bL _) (b_le_T2 _))
                (hPowBounds2 _ (by omega)))
              (by omega) (by omega))
            (norm_degree_weaken hYBound (norm_degree_mul_pow_bound (norm_degree_mul_pow_bound (norm_degree_pow_bound 7
                (hPowBound8 _ _) badSet)
              (b_le_T2 _)) (hPowBounds2 _ (by omega))) (by omega) (by omega)))) (by omega)
    · rw [sub_mul]
      generalize quadraticDegreeBound n / branchExponent a = q at hq ⊢
      exact hS (norm_degree_sub_bound (norm_degree_sub_bound
        (norm_degree_weaken hYBound (norm_degree_mul_pow_bound (norm_degree_mul_pow_bound (b_le_T2 _) (b_le_T2 _))
            (hPowBounds2 q hq)) (by omega)
          (by omega))
        (norm_degree_weaken hYBound (norm_degree_mul_pow_bound (norm_degree_mul_pow_bound (norm_degree_pow_bound _
            (hPowBound8 _ _) badSet)
          (b_le_T2 _)) (hPowBounds2 q hq)) (by omega) (by omega)))
        (norm_degree_weaken hYBound (norm_degree_mul_pow_bound (norm_degree_pow_bound q (hPowBound8 _ _)
            (b_le_T2 _)) (b_le_T2 _)) (by omega)
          (by omega))) (by omega)

theorem nine_mul_le_sixteen_pow (n : ℕ) : 9 * n ≤ 16 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : 1 ≤ 16 ^ k := Nat.one_le_pow _ _ (by norm_num)
    rw [pow_succ]
    omega

theorem frame_degree_bound_le_pow (n : ℕ) (hn : 1 ≤ n) : frameDegreeBound n + 1 ≤ (9 * n) ^ 11 := by
  have h7 : 1 ≤ (9 * n) ^ 7 := Nat.one_le_pow _ _ (by omega)
  have h4 : 3 * quadraticDegreeBound n + 1 ≤ (9 * n) ^ 4 := by
    unfold quadraticDegreeBound
    have a : n ≤ n ^ 2 := by nlinarith
    have b : n ^ 2 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
    have c : 1 ≤ n ^ 2 := by nlinarith
    rw [mul_pow]
    norm_num
    omega
  calc frameDegreeBound n + 1 ≤ (3 * quadraticDegreeBound n + 1) * (9 * n) ^ 7 := by
        unfold frameDegreeBound auxDegreeBound3
        rw [add_mul, one_mul]
        omega
    _ ≤ (9 * n) ^ 4 * (9 * n) ^ 7 := Nat.mul_le_mul_right _ h4
    _ = (9 * n) ^ 11 := by rw [← pow_add]

theorem frame_degree_sq_le_two_pow (n : ℕ) (hn : 1 ≤ n) : (frameDegreeBound n + 1) ^ 2 ≤ 2 ^ (88 * n) := by
  calc (frameDegreeBound n + 1) ^ 2 ≤ ((9 * n) ^ 11) ^ 2 :=
        Nat.pow_le_pow_left (frame_degree_bound_le_pow n hn) 2
    _ ≤ ((16 ^ n) ^ 11) ^ 2 := Nat.pow_le_pow_left (Nat.pow_le_pow_left (nine_mul_le_sixteen_pow n) 11) 2
    _ = 2 ^ (88 * n) := by
        rw [← pow_mul, ← pow_mul, show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul]
        congr 1
        ring

theorem coeff_norm_base_le_two_pow (n : ℕ) (hn : 1 ≤ n) : yCell n ((frameDegreeBound n + 1) ^ 2) ≤ 2 ^ (200 * n ^ 2) := by
  have h6 : 6 * n ^ 2 + 1 ≤ 2 ^ (8 * n) := by
    calc 6 * n ^ 2 + 1 ≤ (9 * n) ^ 2 := by nlinarith
      _ ≤ (16 ^ n) ^ 2 := Nat.pow_le_pow_left (nine_mul_le_sixteen_pow n) 2
      _ = 2 ^ (8 * n) := by
          rw [← pow_mul, show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul]
          congr 1
          ring
  have hH : coeffHeightBound2 n + 1 ≤ 2 ^ ((5 * n + 5) ^ 2 + 1) := by
    unfold coeffHeightBound2
    have : 1 ≤ 2 ^ (5 * n + 5) ^ 2 := Nat.one_le_two_pow
    rw [pow_succ (2 : ℕ) ((5 * n + 5) ^ 2)]
    omega
  have hE : 2 + 88 * n + n + 8 * n + ((5 * n + 5) ^ 2 + 1) ≤ 200 * n ^ 2 := by nlinarith
  calc yCell n ((frameDegreeBound n + 1) ^ 2)
        ≤ 2 ^ 2 * 2 ^ (88 * n) * 2 ^ n * 2 ^ (8 * n) * 2 ^ ((5 * n + 5) ^ 2 + 1) := by
          unfold yCell
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (by norm_num) (frame_degree_sq_le_two_pow n hn)) le_rfl) h6) hH
    _ = 2 ^ (2 + 88 * n + n + 8 * n + ((5 * n + 5) ^ 2 + 1)) := by simp only [pow_add]
    _ ≤ 2 ^ (200 * n ^ 2) := Nat.pow_le_pow_right (by norm_num) hE

theorem aux_poly_bound_le_pow_four (n : ℕ) (hn : 1 ≤ n) : n + 91 + 200 * n ^ 2 * auxDegreeBound3 n ≤ auxDegreeBound3 n ^ 4 := by
  have hq : 1 ≤ auxDegreeBound3 n := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ (by omega)
  have a : n ≤ n ^ 2 := by nlinarith
  have b : n ^ 2 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  have hEightyOneLe : 292 * n ^ 2 ≤ auxDegreeBound3 n := by
    unfold auxDegreeBound3
    calc 292 * n ^ 2 ≤ 9 ^ 7 * n ^ 2 := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ 9 ^ 7 * n ^ 7 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (by norm_num))
      _ = (9 * n) ^ 7 := by rw [mul_pow]
  have hq3 : 1 ≤ auxDegreeBound3 n ^ 2 := Nat.one_le_pow _ _ (by omega)
  calc n + 91 + 200 * n ^ 2 * auxDegreeBound3 n ≤ 292 * n ^ 2 * auxDegreeBound3 n := by nlinarith
    _ ≤ auxDegreeBound3 n * auxDegreeBound3 n := Nat.mul_le_mul_right _ hEightyOneLe
    _ ≤ auxDegreeBound3 n * auxDegreeBound3 n * auxDegreeBound3 n ^ 2 := Nat.le_mul_of_pos_right _ (by omega)
    _ = auxDegreeBound3 n ^ 4 := by ring

theorem frame_norm_le_two_pow (n : ℕ) (hn : 1 ≤ n) :
    (n + 91) * yCell n ((frameDegreeBound n + 1) ^ 2) ^ auxDegreeBound3 n ≤ 2 ^ (auxDegreeBound3 n ^ 4) := by
  calc (n + 91) * yCell n ((frameDegreeBound n + 1) ^ 2) ^ auxDegreeBound3 n ≤ 2 ^ (n + 91) * (2 ^ (200 * n ^ 2)) ^ auxDegreeBound3 n :=
        Nat.mul_le_mul (Nat.lt_two_pow_self).le (Nat.pow_le_pow_left (coeff_norm_base_le_two_pow n hn) _)
    _ = 2 ^ (n + 91 + 200 * n ^ 2 * auxDegreeBound3 n) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ (auxDegreeBound3 n ^ 4) := Nat.pow_le_pow_right (by norm_num) (aux_poly_bound_le_pow_four n hn)

theorem frame_norm_le_exp (n : ℕ) (hn : 1 ≤ n) :
    (((n + 91) * yCell n ((frameDegreeBound n + 1) ^ 2) ^ auxDegreeBound3 n : ℕ) : ℝ) ≤ Real.exp ((auxDegreeBound3 n ^ 4 : ℕ) : ℝ) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  calc (((n + 91) * yCell n ((frameDegreeBound n + 1) ^ 2) ^ auxDegreeBound3 n : ℕ) : ℝ)
        ≤ ((2 ^ (auxDegreeBound3 n ^ 4) : ℕ) : ℝ) := Nat.cast_le.mpr (frame_norm_le_two_pow n hn)
    _ = (2 : ℝ) ^ (auxDegreeBound3 n ^ 4) := by rw [Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ Real.exp 1 ^ (auxDegreeBound3 n ^ 4) := pow_le_pow_left₀ (by norm_num) h2 _
    _ = Real.exp ((auxDegreeBound3 n ^ 4 : ℕ) : ℝ) := Real.exp_one_pow _

theorem coeff_norm_monomial_var {σ : Type} (m : Fin 2 →₀ ℕ) (v : σ) :
    norm2 (monomial m (X v : MvPolynomial σ ℤ)) ≤ 1 ∧
      coeffDegree (monomial m (X v : MvPolynomial σ ℤ)) ≤ 1 := by
  have hX : (X v : MvPolynomial σ ℤ) ≠ 0 := X_ne_zero v
  refine ⟨?_, ?_⟩
  · simp [norm2, support_monomial, hX, support_X, coeff_X]
  · simp [coeffDegree, support_monomial, hX, totalDegree_X]

theorem generic_poly_norm_degree {τ K0 : Type} [CommRing K0] (polyQbar : τ → MvPolynomial (Fin 2) K0) (t : τ) :
    norm2 (genericPoly2 polyQbar t) ≤ (polyQbar t).support.card ∧ coeffDegree (genericPoly2 polyQbar t) ≤ 1 := by
  have h0 : norm2 (0 : MvPolynomial (Fin 2) (MvPolynomial (CoordIndex polyQbar) ℤ)) ≤ 0 := by simp [norm2]
  unfold genericPoly2
  refine ⟨?_, ?_⟩
  · calc _ ≤ ∑ m : (polyQbar t).support,
            norm2 (monomial (m : Fin 2 →₀ ℕ) (X ⟨t, m⟩ : MvPolynomial (CoordIndex polyQbar) ℤ)) :=
          Finset.le_sum_of_subadditive norm2 h0 (fun P Q => (coeff_norm_degree_add_mul_neg P Q).1) _ _
      _ ≤ ∑ _m : (polyQbar t).support, 1 := Finset.sum_le_sum fun m _ => (coeff_norm_monomial_var _ _).1
      _ = (polyQbar t).support.card := by simp
  · exact Finset.sum_induction _ (fun Q => coeffDegree Q ≤ 1)
      (fun P Q hP hQ => ((coeff_norm_degree_add_mul_neg P Q).2.2.2.1).trans (max_le hP hQ)) (by simp [coeffDegree])
      (fun m _ => (coeff_norm_monomial_var _ _).2)

theorem coeff_norm_map_int {σ : Type} (Ψ : MvPolynomial (Fin 2) ℤ) :
    norm2 (map (Int.castRingHom (MvPolynomial σ ℤ)) Ψ) ≤ ∑ a ∈ Ψ.support, (Ψ.coeff a).natAbs ∧
      coeffDegree (map (Int.castRingHom (MvPolynomial σ ℤ)) Ψ) = 0 := by
  have hc : ∀ m, (map (Int.castRingHom (MvPolynomial σ ℤ)) Ψ).coeff m = C (Ψ.coeff m) := by
    intro m
    rw [coeff_map]
    exact DFunLike.congr_fun (RingHom.ext_int _ _) _
  have hBounds2 : ∀ z : ℤ, ∑ a ∈ (C z : MvPolynomial σ ℤ).support,
      ((C z : MvPolynomial σ ℤ).coeff a).natAbs = z.natAbs := by
    intro z
    by_cases hz : z = 0
    · simp [hz]
    · rw [support_C, if_neg hz, Finset.sum_singleton, coeff_C, if_pos rfl]
  refine ⟨?_, ?_⟩
  · unfold norm2
    calc _ = ∑ m ∈ (map (Int.castRingHom (MvPolynomial σ ℤ)) Ψ).support, (Ψ.coeff m).natAbs :=
          Finset.sum_congr rfl fun m _ => by rw [hc, hBounds2]
      _ ≤ _ := Finset.sum_le_sum_of_subset (support_map_subset _ _)
  · unfold coeffDegree
    exact le_antisymm (Finset.sup_le fun m _ => by rw [hc, totalDegree_C]) (Nat.zero_le _)

theorem abs_coeff_sum_le_norm {σ : Type} (Q : MvPolynomial (Fin 2) (MvPolynomial σ ℤ))
    (m : Fin 2 →₀ ℕ) :
    (∑ a ∈ (Q.coeff m).support, |((Q.coeff m).coeff a : ℝ)|) ≤ norm2 Q ∧
      (Q.coeff m).totalDegree ≤ coeffDegree Q := by
  by_cases hm : m ∈ Q.support
  · refine ⟨?_, Finset.le_sup (f := fun m => (Q.coeff m).totalDegree) hm⟩
    have h1 : (∑ a ∈ (Q.coeff m).support, |((Q.coeff m).coeff a : ℝ)|) =
        ((∑ a ∈ (Q.coeff m).support, ((Q.coeff m).coeff a).natAbs : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [Nat.cast_natAbs, Int.cast_abs]
    rw [h1]
    exact_mod_cast Finset.single_le_sum
      (f := fun m => ∑ a ∈ (Q.coeff m).support, ((Q.coeff m).coeff a).natAbs)
      (fun _ _ => Nat.zero_le _) hm
  · rw [MvPolynomial.notMem_support_iff] at hm
    simp [hm]

theorem lie_dimension_succ_le (n : ℕ) (hn : 1 ≤ n) : quadraticDegreeBound n + 1 ≤ auxDegreeBound3 n ^ 4 := by
  have h2 : n ≤ n ^ 2 := by nlinarith
  have h3 : n ^ 2 ≤ n ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h1 : quadraticDegreeBound n + 1 ≤ (9 * n) ^ 3 := by
    unfold quadraticDegreeBound
    nlinarith
  calc quadraticDegreeBound n + 1 ≤ (9 * n) ^ 3 := h1
    _ ≤ (9 * n) ^ 28 := Nat.pow_le_pow_right (by omega) (by norm_num)
    _ = auxDegreeBound3 n ^ 4 := by unfold auxDegreeBound3; ring


theorem coeff_norm_prod_bound {σ ι : Type} (s : Finset ι) (P : ι → MvPolynomial (Fin 2) (MvPolynomial σ ℤ))
    (M : ℕ) (hP : ∀ i, norm2 (P i) ≤ M ∧ coeffDegree (P i) ≤ 1) :
    norm2 (∏ i ∈ s, P i) ≤ M ^ s.card ∧ coeffDegree (∏ i ∈ s, P i) ≤ s.card := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨?_, ?_⟩
    · simp [norm2]
    · simp [coeffDegree]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    refine ⟨((coeff_norm_degree_add_mul_neg _ _).2.1).trans ?_, ((coeff_norm_degree_add_mul_neg _ _).2.2.2.2.1).trans ?_⟩
    · rw [pow_succ]
      calc norm2 (P a) * norm2 (∏ i ∈ s, P i) ≤ M * M ^ s.card := Nat.mul_le_mul (hP a).1 ih.1
        _ = M ^ s.card * M := by ring
    · have := (hP a).2; have := ih.2; omega

theorem coefficient_equations_bounded (n r : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ)
    (f : Polynomial ℤ) (polyQbar : StructuralData n r → MvPolynomial (Fin 2) ℂ)
    (hdeg : ∀ t, (polyQbar t).totalDegree ≤ frameDegreeBound n)
    (hn : 1 ≤ n) (hr : r ≤ n) (hΨ : Bounded2 n Ψ) (hc : ∀ i j, (c i j).natAbs ≤ 2 ^ n)
    (hf1 : f.natDegree ≤ 6 * n ^ 2) (hf2 : ∀ i, |f.coeff i| ≤ (coeffHeightBound2 n : ℤ)) :
    ∀ p ∈ coefficientEquations n r Ψ c f polyQbar, DegreeHeightBounded (auxDegreeBound3 n ^ 4) ((auxDegreeBound3 n ^ 4 : ℕ) : ℝ) p := by
  intro p hp
  have hM1 : 1 ≤ (frameDegreeBound n + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hTm : ∀ t, norm2 (genericPoly2 polyQbar t) ≤ (frameDegreeBound n + 1) ^ 2 ∧ coeffDegree (genericPoly2 polyQbar t) ≤ 1 := fun t =>
    ⟨(generic_poly_norm_degree polyQbar t).1.trans ((card_support_le_totalDegree_succ_sq _).trans
      (Nat.pow_le_pow_left (Nat.succ_le_succ (hdeg t)) 2)), (generic_poly_norm_degree polyQbar t).2⟩
  have hPowLe16 : 1 ≤ auxDegreeBound3 n ^ 4 := by have := lie_dimension_succ_le n hn; omega
  have hTwoLe14 : 2 ≤ auxDegreeBound3 n := by
    unfold auxDegreeBound3
    calc 2 ≤ 9 * n := by omega
      _ ≤ (9 * n) ^ 7 := Nat.le_self_pow (by norm_num) _
  have hLeErr : n ≤ auxDegreeBound3 n := by
    unfold auxDegreeBound3
    calc n ≤ 9 * n := by omega
      _ ≤ (9 * n) ^ 7 := Nat.le_self_pow (by norm_num) _
  set M := (frameDegreeBound n + 1) ^ 2 with hMDef
  set Y := yCell n M with hYDef
  have hYComparison : M ≤ Y := by
    have hAction2 : Y = M * (4 * 2 ^ n * (6 * n ^ 2 + 1) * (coeffHeightBound2 n + 1)) := by
      rw [hYDef]; unfold yCell; ring
    rw [hAction2]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have hYBound : 1 ≤ Y := hM1.trans hYComparison
  have hOneLeTwoY : 2 ^ n ≤ Y := by
    have hAction2 : Y = 2 ^ n * (4 * M * (6 * n ^ 2 + 1) * (coeffHeightBound2 n + 1)) := by
      rw [hYDef]; unfold yCell; ring
    rw [hAction2]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have hBoxLeft : Y ≤ Y ^ auxDegreeBound3 n := Nat.le_self_pow (by omega) _
  have hMSq : M * M ≤ Y ^ auxDegreeBound3 n := by
    calc M * M ≤ Y * Y := Nat.mul_le_mul hYComparison hYComparison
      _ = Y ^ 2 := by ring
      _ ≤ Y ^ auxDegreeBound3 n := Nat.pow_le_pow_right hYBound hTwoLe14
  have hfin : ∀ Q : MvPolynomial (Fin 2) (MvPolynomial (CoordIndex polyQbar) ℤ),
      norm2 Q ≤ (n + 91) * Y ^ auxDegreeBound3 n → coeffDegree Q ≤ quadraticDegreeBound n + 1 → ∀ m,
        DegreeHeightBounded (auxDegreeBound3 n ^ 4) ((auxDegreeBound3 n ^ 4 : ℕ) : ℝ) (Q.coeff m) := by
    intro Q hQLower hQBound m
    obtain ⟨hc1, hcBound3⟩ := abs_coeff_sum_le_norm Q m
    refine ⟨hcBound3.trans (hQBound.trans (lie_dimension_succ_le n hn)), hc1.trans ?_⟩
    calc (norm2 Q : ℝ) ≤ (((n + 91) * Y ^ auxDegreeBound3 n : ℕ) : ℝ) := by exact_mod_cast hQLower
      _ ≤ _ := frame_norm_le_exp n hn
  rcases hp with (⟨j, e, m, rfl⟩ | ⟨j, m, -, rfl⟩) | ⟨m, rfl⟩
  · obtain ⟨hS1, hS2⟩ := frame_equation_norm_degree_bound n c f (fun s => genericPoly2 polyQbar (.inl (j, .inl s))) _ hM1
      (fun s => hTm _) hn hc hf1 hf2 e
    have hR1 : norm2 (genericPoly2 polyQbar (.inr j) * genericPoly2 polyQbar (.inl (j, .inr e))) ≤ M * M :=
      ((coeff_norm_degree_add_mul_neg _ _).2.1).trans (Nat.mul_le_mul (hTm _).1 (hTm _).1)
    have hSqBound : coeffDegree (genericPoly2 polyQbar (.inr j) * genericPoly2 polyQbar (.inl (j, .inr e))) ≤ 2 :=
      ((coeff_norm_degree_add_mul_neg _ _).2.2.2.2.1).trans
        (by have := (hTm (.inr j)).2; have := (hTm (.inl (j, .inr e))).2; omega)
    generalize genericPoly2 polyQbar (.inr j) * genericPoly2 polyQbar (.inl (j, .inr e)) = R at hR1 hSqBound ⊢
    generalize frameEquation n c f _ (fun s => genericPoly2 polyQbar (.inl (j, .inl s))) e = S at hS1 hS2 ⊢
    refine hfin _ ?_ ?_ m
    · rw [sub_eq_add_neg]
      have h1 := (coeff_norm_degree_add_mul_neg S (-R)).1
      rw [(coeff_norm_degree_add_mul_neg R R).2.2.1] at h1
      nlinarith
    · rw [sub_eq_add_neg]
      refine ((coeff_norm_degree_add_mul_neg S (-R)).2.2.2.1).trans (max_le hS2 ?_)
      rw [(coeff_norm_degree_add_mul_neg R R).2.2.2.2.2]
      have : 1 ≤ quadraticDegreeBound n := by unfold quadraticDegreeBound; omega
      omega
  · refine ⟨(totalDegree_sub _ _).trans ?_, ?_⟩
    · rw [totalDegree_X, totalDegree_one]; omega
    · have hNonzero : (Finsupp.single (⟨monicSlot j, m⟩ : CoordIndex polyQbar) 1) ≠ 0 :=
        Finsupp.single_ne_zero.mpr one_ne_zero
      have hsub : (X ⟨monicSlot j, m⟩ - 1 : MvPolynomial (CoordIndex polyQbar) ℤ).support ⊆
          {Finsupp.single ⟨monicSlot j, m⟩ 1, 0} := by
        intro a ha
        rw [MvPolynomial.mem_support_iff, coeff_sub, coeff_X, coeff_one] at ha
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra h
        push_neg at h
        rw [if_neg (Ne.symm h.1), if_neg (Ne.symm h.2)] at ha
        simp at ha
      calc _ ≤ ∑ a ∈ ({Finsupp.single ⟨monicSlot j, m⟩ 1, 0} : Finset (CoordIndex polyQbar →₀ ℕ)),
            |((X ⟨monicSlot j, m⟩ - 1 : MvPolynomial (CoordIndex polyQbar) ℤ).coeff a : ℝ)| :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
        _ = 2 := by
            rw [Finset.sum_pair hNonzero]
            simp [coeff_X, coeff_one, hNonzero, hNonzero.symm]
            norm_num
        _ ≤ _ := by
            have := Real.add_one_le_exp ((auxDegreeBound3 n ^ 4 : ℕ) : ℝ)
            have h1 : (1 : ℝ) ≤ ((auxDegreeBound3 n ^ 4 : ℕ) : ℝ) := by exact_mod_cast hPowLe16
            linarith
  · obtain ⟨hP1, hP2⟩ := coeff_norm_prod_bound Finset.univ (fun j => genericPoly2 polyQbar (.inr j)) M (fun j => hTm _)
    obtain ⟨hQLower, hQBound⟩ := coeff_norm_map_int (σ := CoordIndex polyQbar) Ψ
    rw [Finset.card_univ, Fintype.card_fin] at hP1 hP2
    generalize ∏ j, genericPoly2 polyQbar (.inr j) = R at hP1 hP2 ⊢
    generalize map (Int.castRingHom (MvPolynomial (CoordIndex polyQbar) ℤ)) Ψ = T at hQLower hQBound ⊢
    have hMr : M ^ r ≤ Y ^ auxDegreeBound3 n :=
      (Nat.pow_le_pow_left hYComparison r).trans (Nat.pow_le_pow_right hYBound (hr.trans hLeErr))
    have hT : norm2 T ≤ Y ^ auxDegreeBound3 n := (hQLower.trans hΨ.2).trans (hOneLeTwoY.trans hBoxLeft)
    refine hfin _ ?_ ?_ m
    · rw [sub_eq_add_neg]
      have h1 := (coeff_norm_degree_add_mul_neg R (-T)).1
      rw [(coeff_norm_degree_add_mul_neg T T).2.2.1] at h1
      nlinarith
    · rw [sub_eq_add_neg]
      refine ((coeff_norm_degree_add_mul_neg R (-T)).2.2.2.1).trans (max_le ?_ ?_)
      · have : r ≤ quadraticDegreeBound n := by unfold quadraticDegreeBound; nlinarith
        omega
      · rw [(coeff_norm_degree_add_mul_neg T T).2.2.2.2.2]
        omega

theorem card_coeff_index_le (n r : ℕ) (polyQbar : StructuralData n r → MvPolynomial (Fin 2) ℂ)
    (hdeg : ∀ t, (polyQbar t).totalDegree ≤ frameDegreeBound n) (hn : 1 ≤ n) (hr : r ≤ n) :
    Fintype.card (CoordIndex polyQbar) ≤ auxDegreeBound3 n ^ 4 := by
  have hcard : Fintype.card (CoordIndex polyQbar) = ∑ t, (polyQbar t).support.card := by
    simp [CoordIndex, Fintype.card_sigma, Fintype.card_coe]
  have hS : Fintype.card (StructuralData n r) = r * (199 * n + 489) := by
    simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring
  have hm : 1 ≤ 9 * n := by omega
  have h4 : 252 * (n ^ 2 + n + 1) + 1 ≤ (9 * n) ^ 4 := by
    have h1 : n ≤ n ^ 2 := by nlinarith
    have h2 : n ^ 2 ≤ n ^ 4 := by nlinarith
    have : (9 * n) ^ 4 = 6561 * n ^ 4 := by ring
    omega
  have hD : frameDegreeBound n + 1 ≤ (9 * n) ^ 11 := by
    unfold frameDegreeBound quadraticDegreeBound auxDegreeBound3
    calc 3 * (84 * (n ^ 2 + n + 1)) * (9 * n) ^ 7 + 1
        ≤ (252 * (n ^ 2 + n + 1) + 1) * (9 * n) ^ 7 := by
          have : 1 ≤ (9 * n) ^ 7 := Nat.one_le_pow _ _ hm
          nlinarith
      _ ≤ (9 * n) ^ 4 * (9 * n) ^ 7 := Nat.mul_le_mul_right _ h4
      _ = (9 * n) ^ 11 := by ring
  have h3 : r * (199 * n + 489) ≤ (9 * n) ^ 4 := by
    have h1 : n ≤ n ^ 2 := by nlinarith
    have h2 : n ^ 2 ≤ n ^ 4 := by nlinarith
    have h5 : r * (199 * n + 489) ≤ n * (199 * n + 489) := Nat.mul_le_mul_right _ hr
    have : (9 * n) ^ 4 = 6561 * n ^ 4 := by ring
    nlinarith
  rw [hcard]
  calc ∑ t, (polyQbar t).support.card ≤ ∑ _t : StructuralData n r, (frameDegreeBound n + 1) ^ 2 := by
        refine Finset.sum_le_sum fun t _ => (card_support_le_totalDegree_succ_sq _).trans ?_
        exact Nat.pow_le_pow_left (by have := hdeg t; omega) 2
    _ = r * (199 * n + 489) * (frameDegreeBound n + 1) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, hS, smul_eq_mul]
    _ ≤ (9 * n) ^ 4 * ((9 * n) ^ 11) ^ 2 :=
        Nat.mul_le_mul h3 (Nat.pow_le_pow_left hD 2)
    _ = (9 * n) ^ 26 := by ring
    _ ≤ (9 * n) ^ 28 := Nat.pow_le_pow_right hm (by norm_num)
    _ = auxDegreeBound3 n ^ 4 := by unfold auxDegreeBound3; ring

theorem coeff_single_eq_univariate {k : Type} [CommRing k] (P : MvPolynomial (Fin 2) k)
    (h : ∀ m ∈ P.support, m 1 = 0) (d : ℕ) :
    P.coeff (Finsupp.single 0 d) = (toUnivariate2 P).coeff d := by
  rw [toUnivariate2, aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single (Finsupp.single 0 d)]
  · simp [Fin.prod_univ_two, Polynomial.coeff_C_mul]
  · intro m hm hNonzero
    have h1 := h m hm
    simp only [Fin.prod_univ_two, h1, pow_zero, mul_one, Matrix.cons_val_zero]
    rw [Polynomial.algebraMap_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs with hd
    · exact absurd (by ext i; fin_cases i <;> simp [hd, h1]) hNonzero
    · simp
  · intro hnot
    rw [MvPolynomial.notMem_support_iff] at hnot
    simp [hnot]

theorem map_generic_poly_specialise {τ K0 : Type} [CommRing K0] (polyQbar : τ → MvPolynomial (Fin 2) K0)
    (φ : MvPolynomial (CoordIndex polyQbar) ℤ →+* K0) (hφ : ∀ v : CoordIndex polyQbar, φ (X v) = (polyQbar v.1).coeff v.2)
    (t : τ) : map φ (genericPoly2 polyQbar t) = polyQbar t := by
  rw [genericPoly2, map_sum]
  conv_rhs => rw [(polyQbar t).as_sum, ← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_monomial, hφ]

theorem coefficients_common_zero (n r : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ)
    (f : Polynomial ℤ) (polyQbar : StructuralData n r → MvPolynomial (Fin 2) ℂ)
    (hP : ∀ j, isFrameSolution n c f ℂ (polyQbar (.inr j)) (fun _ => True) (fun s => polyQbar (.inl (j, .inl s))))
    (hC : ∀ j e, frameEquation n c f ℂ (fun s => polyQbar (.inl (j, .inl s))) e =
      polyQbar (.inr j) * polyQbar (.inl (j, .inr e)))
    (hProdBound : ∏ j, polyQbar (.inr j) = map (Int.castRingHom ℂ) Ψ) :
    VanishesOnSet (coefficientEquations n r Ψ c f polyQbar) (coeffVector3 polyQbar) := by
  have hφ : ∀ v : CoordIndex polyQbar, (aeval (R := ℤ) (coeffVector3 polyQbar)).toRingHom (X v) = (polyQbar v.1).coeff v.2 :=
    fun v => by simp [coeffVector3]
  have hT := map_generic_poly_specialise polyQbar _ hφ
  have hint : ((aeval (R := ℤ) (coeffVector3 polyQbar)).toRingHom).comp
      (Int.castRingHom (MvPolynomial (CoordIndex polyQbar) ℤ)) = Int.castRingHom ℂ := RingHom.ext_int _ _
  intro p hp
  rcases hp with (⟨j, e, m, rfl⟩ | ⟨j, m, hm, rfl⟩) | ⟨m, rfl⟩
  · change (aeval (R := ℤ) (coeffVector3 polyQbar)).toRingHom _ = 0
    rw [← coeff_map, map_sub, map_mul, map_frame_equation]
    simp only [hT]
    rw [hC, sub_self]
    simp
  · have hMon : (toUnivariate2 (polyQbar (monicSlot j))).Monic := (hP j).2.2.1
    have hsupp : ∀ m ∈ (polyQbar (monicSlot j)).support, m 1 = 0 :=
      (hP j).2.1 (.inr (.inr 2)) (by simp [isUnivariateSlot])
    have key : (polyQbar (monicSlot j)).coeff (Finsupp.single 0 (toUnivariate2 (polyQbar (monicSlot j))).natDegree) = 1 := by
      rw [coeff_single_eq_univariate _ hsupp]; exact hMon.coeff_natDegree
    simp only [map_sub, aeval_X, map_one, coeffVector3]
    rw [hm, key, sub_self]
  · change (aeval (R := ℤ) (coeffVector3 polyQbar)).toRingHom _ = 0
    rw [← coeff_map, map_sub, map_prod]
    simp only [hT]
    rw [MvPolynomial.map_map, hint, hProdBound, sub_self]
    simp

theorem coeff_map_generic_poly {τ K0 : Type} [CommRing K0] (polyQbar : τ → MvPolynomial (Fin 2) K0) (t : τ)
    {F : Type} [Field F]
    (u : CoordIndex polyQbar → F) (m : Fin 2 →₀ ℕ) :
    (map (aeval u).toRingHom (genericPoly2 polyQbar t)).coeff m =
      if h : m ∈ (polyQbar t).support then u ⟨t, ⟨m, h⟩⟩ else 0 := by
  rw [coeff_map, genericPoly2, coeff_sum, map_sum]
  simp only [coeff_monomial]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨m, h⟩]
    · simp
    · intro b _ hb
      rw [if_neg (fun hSizeEq2 => hb (Subtype.ext hSizeEq2)), map_zero]
    · simp
  · refine Finset.sum_eq_zero fun b _ => ?_
    rw [if_neg (show ¬ ((b : Fin 2 →₀ ℕ) = m) from fun hSizeEq2 => h (hSizeEq2 ▸ b.2)), map_zero]

theorem support_map_generic_poly {τ K0 : Type} [CommRing K0] (polyQbar : τ → MvPolynomial (Fin 2) K0) (t : τ)
    {F : Type} [Field F]
    (u : CoordIndex polyQbar → F) : (map (aeval u).toRingHom (genericPoly2 polyQbar t)).support ⊆ (polyQbar t).support := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, coeff_map_generic_poly] at hm
  by_contra h
  rw [dif_neg h] at hm
  exact hm rfl

theorem univariate_coeff_eq {k : Type} [CommRing k] (P : MvPolynomial (Fin 2) k)
    (hP : ∀ m ∈ P.support, m 1 = 0) (i : ℕ) :
    (toUnivariate2 P).coeff i = P.coeff (Finsupp.single 0 i) := by
  have hm : ∀ m ∈ P.support, m = Finsupp.single 0 (m 0) := by
    intro m hm'
    ext j
    fin_cases j <;> simp [hP m hm']
  have hPointwise : ∀ m ∈ P.support, (aeval ![Polynomial.X, 0] (monomial m (P.coeff m))).coeff i =
      if m = Finsupp.single 0 i then P.coeff m else 0 := by
    intro m hm'
    rw [hm m hm', aeval_monomial, Finsupp.prod_single_index (by simp)]
    simp only [Matrix.cons_val_zero, Polynomial.algebraMap_eq]
    rw [Polynomial.coeff_C_mul_X_pow]
    by_cases hi : i = m 0
    · subst hi; simp
    · rw [if_neg hi, if_neg]
      intro he
      exact hi (by simpa using (congrArg (fun x => x 0) he).symm)
  conv_lhs => rw [toUnivariate2, P.as_sum, map_sum]
  rw [Polynomial.finsetSum_coeff, Finset.sum_congr rfl hPointwise, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (MvPolynomial.notMem_support_iff.mp h).symm

theorem total_degree_map_generic_poly {τ K0 : Type} [CommRing K0] (polyQbar : τ → MvPolynomial (Fin 2) K0) (t : τ)
    {F : Type} [Field F]
    (u : CoordIndex polyQbar → F) : (map (aeval u).toRingHom (genericPoly2 polyQbar t)).totalDegree ≤ (polyQbar t).totalDegree :=
  Finset.sup_mono (support_map_generic_poly polyQbar t u)


theorem specialised_frame_solution (n r : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ)
    (f : Polynomial ℤ) (polyQbar : StructuralData n r → MvPolynomial (Fin 2) ℂ)
    (hP : ∀ j, isFrameSolution n c f ℂ (polyQbar (.inr j)) (fun _ => True) (fun s => polyQbar (.inl (j, .inl s))))
    (F : Type) [Field F] (u : CoordIndex polyQbar → F) (hu : VanishesOnSet (coefficientEquations n r Ψ c f polyQbar) u) :
    ∏ j, map (aeval u).toRingHom (genericPoly2 polyQbar (.inr j)) = map (Int.castRingHom F) Ψ ∧
    ∀ j, isFrameSolution n c f F (map (aeval u).toRingHom (genericPoly2 polyQbar (.inr j)))
      (fun q => q = 0 ∨ ∃ v, q = u v)
      (fun s => map (aeval u).toRingHom (genericPoly2 polyQbar (.inl (j, .inl s)))) := by
  have hint : ((aeval (R := ℤ) u).toRingHom).comp
      (Int.castRingHom (MvPolynomial (CoordIndex polyQbar) ℤ)) = Int.castRingHom F := RingHom.ext_int _ _
  refine ⟨?_, fun j => ?_⟩
  · have hZeroTerm : map (aeval u).toRingHom
        (∏ j, genericPoly2 polyQbar (.inr j) - map (Int.castRingHom (MvPolynomial (CoordIndex polyQbar) ℤ)) Ψ) = 0 := by
      ext m
      rw [coeff_map]
      refine (hu _ (Or.inr ⟨m, rfl⟩)).trans ?_
      simp
    rw [map_sub, sub_eq_zero, map_prod, MvPolynomial.map_map, hint] at hZeroTerm
    exact hZeroTerm
  refine ⟨fun s => ?_, fun s hs m hm => ?_, ?_, ?_, fun e => ?_⟩
  · refine ⟨(total_degree_map_generic_poly polyQbar _ u).trans ((hP j).1 s).1, fun m => ?_⟩
    rw [coeff_map_generic_poly]
    split_ifs
    · exact Or.inr ⟨_, rfl⟩
    · exact Or.inl rfl
  · exact (hP j).2.1 s hs m (support_map_generic_poly polyQbar _ u hm)
  · have huni : ∀ m ∈ (polyQbar (monicSlot j)).support, m 1 = 0 := (hP j).2.1 (.inr (.inr 2)) rfl
    have hMon : (toUnivariate2 (polyQbar (monicSlot j))).Monic := (hP j).2.2.1
    have hBasicBound : (polyQbar (monicSlot j)).coeff (Finsupp.single 0 (toUnivariate2 (polyQbar (monicSlot j))).natDegree) = 1 := by
      rw [← univariate_coeff_eq _ huni]
      exact hMon.coeff_natDegree
    have hmem : Finsupp.single 0 (toUnivariate2 (polyQbar (monicSlot j))).natDegree ∈ (polyQbar (monicSlot j)).support := by
      rw [MvPolynomial.mem_support_iff, hBasicBound]
      exact one_ne_zero
    have hu1 : u ⟨monicSlot j, ⟨_, hmem⟩⟩ = 1 := by
      have := hu _ (Or.inl (Or.inr ⟨j, ⟨_, hmem⟩, rfl, rfl⟩))
      simpa [sub_eq_zero] using this
    have hSupportZero4 : ∀ m ∈ (map (aeval u).toRingHom (genericPoly2 polyQbar (monicSlot j))).support, m 1 = 0 :=
      fun m hm => huni m (support_map_generic_poly polyQbar _ u hm)
    apply Polynomial.monic_of_natDegree_le_of_coeff_eq_one (toUnivariate2 (polyQbar (monicSlot j))).natDegree
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro i hi
      change (toUnivariate2 (map (aeval u).toRingHom (genericPoly2 polyQbar (monicSlot j)))).coeff i = 0
      rw [univariate_coeff_eq _ hSupportZero4, coeff_map_generic_poly, dif_neg]
      intro hmi
      have h0 : (toUnivariate2 (polyQbar (monicSlot j))).coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hi
      rw [univariate_coeff_eq _ huni] at h0
      exact (MvPolynomial.mem_support_iff.mp hmi) h0
    · change (toUnivariate2 (map (aeval u).toRingHom (genericPoly2 polyQbar (monicSlot j)))).coeff _ = 1
      rw [univariate_coeff_eq _ hSupportZero4, coeff_map_generic_poly, dif_pos hmem]
      exact hu1
  · have hle : (map (aeval u).toRingHom (genericPoly2 polyQbar (.inl (j, .inl (.inr (.inr 0)))))).totalDegree ≤
        (polyQbar (.inl (j, .inl (.inr (.inr 0))))).totalDegree :=
      total_degree_map_generic_poly polyQbar _ u
    have hlt := (hP j).2.2.2.1
    simp only at hlt ⊢
    omega
  · have hZeroTerm : map (aeval u).toRingHom
        (frameEquation n c f (MvPolynomial (CoordIndex polyQbar) ℤ) (fun s => genericPoly2 polyQbar (.inl (j, .inl s))) e -
          genericPoly2 polyQbar (.inr j) * genericPoly2 polyQbar (.inl (j, .inr e))) = 0 := by
      ext m
      rw [coeff_map]
      refine (hu _ (Or.inl (Or.inl ⟨j, e, m, rfl⟩))).trans ?_
      simp
    rw [map_sub, sub_eq_zero, map_frame_equation, map_mul] at hZeroTerm
    rw [hZeroTerm]
    exact dvd_mul_right _ _


theorem algebraic_common_zero_of_complex {σ : Type} [Fintype σ] (I : Set (MvPolynomial σ ℤ)) (u : σ → ℂ)
    (hu : VanishesOnSet I u) : ∃ w : σ → AlgebraicClosure ℚ, VanishesOnSet I w := by
  let J : Ideal (MvPolynomial σ ℚ) := Ideal.span (map (algebraMap ℤ ℚ) '' I)
  have hIndexJ : J ≠ ⊤ := by
    intro hIndexJ
    have hle : J ≤ RingHom.ker (aeval (R := ℚ) u).toRingHom := by
      rw [Ideal.span_le]
      rintro _ ⟨p, hp, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        aeval_map_algebraMap]
      exact hu p hp
    have h1 : (1 : MvPolynomial σ ℚ) ∈ RingHom.ker (aeval (R := ℚ) u).toRingHom :=
      hle (hIndexJ ▸ Submodule.mem_top)
    rw [RingHom.mem_ker, map_one] at h1
    exact one_ne_zero h1
  obtain ⟨M, hM, hMAjorant⟩ := Ideal.exists_le_maximal J hIndexJ
  obtain ⟨x, hx⟩ := eq_vanishingIdeal_singleton_of_isMaximal (AlgebraicClosure ℚ) hM
  refine ⟨x, fun p hp => ?_⟩
  have hProjAux : map (algebraMap ℤ ℚ) p ∈ M := hMAjorant (Ideal.subset_span ⟨p, hp, rfl⟩)
  rw [hx] at hProjAux
  have h2 := hProjAux x rfl
  rwa [aeval_map_algebraMap] at h2

theorem total_degree_le_of_dvd2 {k : Type} [Field k] {a b : MvPolynomial (Fin 2) k} (h : a ∣ b) (hb : b ≠ 0) :
    a.totalDegree ≤ b.totalDegree := by
  obtain ⟨c, rfl⟩ := h
  have ha : a ≠ 0 := left_ne_zero_of_mul hb
  have hc : c ≠ 0 := right_ne_zero_of_mul hb
  rw [totalDegree_mul_of_isDomain ha hc]; omega

theorem exists_factored_frame_solution (n r : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ)
    (hn : 1 ≤ n) (hr : r ≤ n) (hΨ : Bounded2 n Ψ) (hc : ∀ i j, (c i j).natAbs ≤ 2 ^ n)
    (hAtZero2 : Ψ ≠ 0) (hf1 : f.natDegree ≤ 6 * n ^ 2) (hf2 : ∀ i, |f.coeff i| ≤ (coeffHeightBound2 n : ℤ))
    (Φ : Fin r → MvPolynomial (Fin 2) ℂ) (hProdBound : ∏ j, Φ j = map (Int.castRingHom ℂ) Ψ)
    (P : Fin r → FrameUnknownIndex n → MvPolynomial (Fin 2) ℂ)
    (hP : ∀ j, isFrameSolution n c f ℂ (Φ j) (fun _ => True) (P j)) :
    ∃ (σ : Type) (_ : Fintype σ) (I : Set (MvPolynomial σ ℤ)), Fintype.card σ ≤ auxDegreeBound3 n ^ 4 ∧
      (∀ p ∈ I, DegreeHeightBounded (auxDegreeBound3 n ^ 4) ((auxDegreeBound3 n ^ 4 : ℕ) : ℝ) p) ∧
      (∃ u : σ → AlgebraicClosure ℚ, VanishesOnSet I u) ∧
      ∀ (F : Type) [Field F] (u : σ → F), VanishesOnSet I u →
        ∃ (Φ' : Fin r → MvPolynomial (Fin 2) F) (P' : Fin r → FrameUnknownIndex n → MvPolynomial (Fin 2) F),
          ∏ j, Φ' j = map (Int.castRingHom F) Ψ ∧
          ∀ j, isFrameSolution n c f F (Φ' j) (fun q => q = 0 ∨ ∃ v, q = u v) (P' j) := by
  have hD : auxDegreeBound3 n ≤ frameDegreeBound n := by
    have h1 : 1 ≤ quadraticDegreeBound n := by unfold quadraticDegreeBound; omega
    unfold frameDegreeBound; nlinarith
  have hNormComparison : n ≤ auxDegreeBound3 n := by
    unfold auxDegreeBound3
    calc n ≤ 9 * n := by omega
      _ ≤ (9 * n) ^ 7 := Nat.le_self_pow (by norm_num) _
  have hPsiMap : map (Int.castRingHom ℂ) Ψ ≠ 0 := by
    intro h0
    apply hAtZero2
    apply map_injective (Int.castRingHom ℂ) Int.cast_injective
    rw [h0, map_zero]
  have hDegLe17 : ∀ j, (Φ j).totalDegree ≤ frameDegreeBound n := by
    intro j
    have h1 : Φ j ∣ map (Int.castRingHom ℂ) Ψ :=
      hProdBound ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    have h2 := total_degree_le_of_dvd2 h1 hPsiMap
    have h3 : (map (Int.castRingHom ℂ) Ψ).totalDegree ≤ Ψ.totalDegree :=
      Finset.sup_mono (support_map_subset _ _)
    have h4 := hΨ.1
    omega
  have hKappaBound : ∀ j e, ∃ C, frameEquation n c f ℂ (P j) e = Φ j * C ∧ C.totalDegree ≤ frameDegreeBound n := by
    intro j e
    obtain ⟨C, h1, h2⟩ := exists_cofactor_totalDegree_le _ _ ((hP j).2.2.2.2 e)
    exact ⟨C, h1, h2.trans (total_degree_frame_equation_le n c f ℂ (P j) (fun s => ((hP j).1 s).1) hf1 hn e)⟩
  choose C hOneLe2 hCTwoLe using hKappaBound
  let polyQbar : StructuralData n r → MvPolynomial (Fin 2) ℂ :=
    Sum.elim (fun x => Sum.elim (P x.1) (C x.1) x.2) Φ
  have hdeg : ∀ t, (polyQbar t).totalDegree ≤ frameDegreeBound n := by
    rintro (⟨j, s | e⟩ | j)
    · exact (((hP j).1 s).1).trans hD
    · exact hCTwoLe j e
    · exact hDegLe17 j
  refine ⟨CoordIndex polyQbar, inferInstance, coefficientEquations n r Ψ c f polyQbar, card_coeff_index_le n r polyQbar hdeg hn hr,
    coefficient_equations_bounded n r Ψ c f polyQbar hdeg hn hr hΨ hc hf1 hf2,
    algebraic_common_zero_of_complex _ (coeffVector3 polyQbar) (coefficients_common_zero n r Ψ c f polyQbar
        hP hOneLe2 hProdBound), fun F _ u hu => ?_⟩
  obtain ⟨h1, h2⟩ := specialised_frame_solution n r Ψ c f polyQbar hP F u hu
  exact ⟨_, _, h1, h2⟩


end frame_descends_to_number_field


theorem frame_descends_to_number_field : BoundedGrowthParameterDescent := by
  intro F _ _ n Ψ c s b x y hF G f hG hf hSmoothHeight
  have hn := frame_descends_to_number_field.one_le_of_frame hF
  have hAtZero2 : Ψ ≠ 0 := by
    intro h0
    have hirr := hF.exists_torsion_mul_eval_ne_zero
    rw [h0, map_zero] at hirr
    exact not_irreducible_zero hirr
  obtain ⟨r, hr, Φ, hProdBound, hSmooth⟩ := hSmoothHeight
  have hA : ∀ j, ∃ P, frame_descends_to_number_field.isFrameSolution n c f ℂ (Φ j) (fun _ => True) P :=
    fun j => frame_descends_to_number_field.exists_frame_solution n c f ℂ (Φ j) _ (hSmooth j)
  choose P hP using hA
  obtain ⟨σ, hσ, I, hcard, hAtomCount2, hz, hInvSmul⟩ :=
    frame_descends_to_number_field.exists_factored_frame_solution n r Ψ c f hn hr hF.size.1 hF.size.2 hAtZero2
        hf.2.1 hf.2.2 Φ hProdBound P hP
  obtain ⟨E, hEBound, hTwoLeE, u, ⟨hdeg, hdisc⟩, hu, hh⟩ :=
    hG (auxDegreeBound3 n ^ 4) ((auxDegreeBound3 n ^ 4 : ℕ) : ℝ) σ I hcard (by positivity) hAtomCount2 hz
  obtain ⟨Φ', P', hProdAux10, hP'⟩ := hInvSmul E u hu
  refine ⟨E, hEBound, hTwoLeE, ⟨?_, ?_⟩, r, hr, Φ', hProdAux10, fun j =>
    frame_descends_to_number_field.params_of_frame_solution n c f E (Φ' j) _ (P' j)
        (frame_descends_to_number_field.isFrameSolution_mono (hP' j) ?_)⟩
  · unfold scaledGrowthBound; exact hdeg.trans (Nat.le_mul_of_pos_right _ (by omega))
  · refine hdisc.trans (le_of_eq ?_); unfold scaledGrowthBound; push_cast; ring
  · rintro q (rfl | ⟨v, rfl⟩)
    · rw [logHeight₁_zero]; positivity
    · exact (hh v).trans (le_of_eq (by unfold scaledGrowthBound; push_cast; ring))


end ArithmeticCore.DiophantineExamples.Field
