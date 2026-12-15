/- Reading edition
Bounds polynomial sizes under arithmetic and renaming, counts coefficient incidences, and
derives an explicit size bound for the enlarged logarithmic form data.
-/

module
public import P.Consequences.L.LiftedLogFormsStructure
public import P.Consequences.C.CoefficientAbsorbingEquations
public import P.Consequences.R.RestrictLogFormsToAdditionalEquations
public import P.Consequences.U.UniformHeightBoundPredicates
public import P.Vojta.B.BoundedIntegerPolynomialClosure

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.heightBoundTransfer
open NumberField MvPolynomial SpecialisationClosureToGroupBound

section Sized
variable {k : Type} [Field k] {n : ℕ} {θ : k}

private theorem sized_mono {a b : ℕ} {p : MvPolynomial (Fin (n + 1)) k} (h : Sized2 a θ p) (hab : a ≤ b) :
    Sized2 b θ p := by
  obtain ⟨q, hq, rfl⟩ := h
  exact ⟨q, (ArithmeticCore.V.Vojta.polynomial_bound_properties2 (Option (Fin (n + 1))) (Option (Fin (n + 1))) a b q q).1 hab hq, rfl⟩

private theorem sized_X (θ : k) (j : Fin (n + 1)) : Sized2 1 θ (X j : MvPolynomial (Fin (n + 1)) k) := by
  obtain ⟨-, -, hX, -⟩ := ArithmeticCore.V.Vojta.polynomial_bound_properties2 (Option (Fin (n + 1))) (Option (Fin (n + 1))) 1 1 0 0
  exact ⟨X (some j), hX _, by simp [GeneratedCotangent2.specialise2]⟩

private theorem sized_zero (a : ℕ) : Sized2 a θ (0 : MvPolynomial (Fin (n + 1)) k) := by
  obtain ⟨-, h0, -⟩ := ArithmeticCore.V.Vojta.polynomial_bound_properties2 (Option (Fin (n + 1))) (Option (Fin (n + 1))) a a 0 0
  exact ⟨0, h0, by simp [GeneratedCotangent2.specialise2]⟩

private theorem sized_mul {a b : ℕ} {p p' : MvPolynomial (Fin (n + 1)) k} (h : Sized2 a θ p) (h' : Sized2 b θ p') :
    Sized2 (a + b) θ (p * p') := by
  obtain ⟨q, hq, rfl⟩ := h
  obtain ⟨q', hq', rfl⟩ := h'
  obtain ⟨-, -, -, -, -, -, hm, -⟩ := ArithmeticCore.V.Vojta.polynomial_bound_properties2 _ (Option (Fin (n + 1))) a b q q'
  exact ⟨q * q', hm hq hq', by simp [GeneratedCotangent2.specialise2]⟩

private theorem sized_pow {a : ℕ} {p : MvPolynomial (Fin (n + 1)) k} (h : Sized2 a θ p) (e : ℕ) :
    Sized2 (e * a) θ (p ^ e) := by
  obtain ⟨q, hq, rfl⟩ := h
  obtain ⟨-, -, -, -, -, -, -, hp, -⟩ := ArithmeticCore.V.Vojta.polynomial_bound_properties2 _ (Option (Fin (n + 1))) a a q q
  exact ⟨q ^ e, hp hq e, by simp [GeneratedCotangent2.specialise2]⟩

private theorem sized_neg {a : ℕ} {p : MvPolynomial (Fin (n + 1)) k} (h : Sized2 a θ p) : Sized2 a θ (-p) := by
  obtain ⟨q, hq, rfl⟩ := h
  obtain ⟨-, -, -, -, hn, -⟩ := ArithmeticCore.V.Vojta.polynomial_bound_properties2 _ (Option (Fin (n + 1))) a a q q
  exact ⟨-q, hn hq, by simp [GeneratedCotangent2.specialise2]⟩

private theorem sized_add {a : ℕ} {p p' : MvPolynomial (Fin (n + 1)) k} (h : Sized2 a θ p) (h' : Sized2 a θ p') :
    Sized2 (a + 1) θ (p + p') := by
  obtain ⟨q, hq, rfl⟩ := h
  obtain ⟨q', hq', rfl⟩ := h'
  obtain ⟨-, -, -, -, -, ha, -⟩ := ArithmeticCore.V.Vojta.polynomial_bound_properties2 _ (Option (Fin (n + 1))) a a q q'
  exact ⟨q + q', ha hq hq', by simp [GeneratedCotangent2.specialise2]⟩

private theorem sized_sub {a : ℕ} {p p' : MvPolynomial (Fin (n + 1)) k} (h : Sized2 a θ p) (h' : Sized2 a θ p') :
    Sized2 (a + 1) θ (p - p') := by
  rw [sub_eq_add_neg]
  exact sized_add h (sized_neg h')

private theorem sized_sum {a : ℕ} {β : Type} [Fintype β] {f : β → MvPolynomial (Fin (n + 1)) k}
    (h : ∀ i, Sized2 a θ (f i)) : Sized2 (a + Fintype.card β) θ (∑ i, f i) := by
  choose q hq hqs using h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hs, -⟩ :=
    ArithmeticCore.V.Vojta.polynomial_bound_properties2 (Option (Fin (n + 1))) β a a 0 0
  refine ⟨∑ i, q i, (hs Finset.univ q fun i _ => hq i).1, ?_⟩
  simp only [GeneratedCotangent2.specialise2] at hqs ⊢
  simp [hqs]

private theorem sized_prod {a : ℕ} {β : Type} [Fintype β] {f : β → MvPolynomial (Fin (n + 1)) k}
    (h : ∀ i, Sized2 a θ (f i)) : Sized2 (Fintype.card β * a) θ (∏ i, f i) := by
  choose q hq hqs using h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hs, -⟩ :=
    ArithmeticCore.V.Vojta.polynomial_bound_properties2 (Option (Fin (n + 1))) β a a 0 0
  refine ⟨∏ i, q i, (hs Finset.univ q fun i _ => hq i).2, ?_⟩
  simp only [GeneratedCotangent2.specialise2] at hqs ⊢
  simp [hqs]

private theorem specialise_rename {m : ℕ} (f : Fin (n + 1) → Fin (m + 1)) (q : MvPolynomial (Option (Fin (n + 1))) ℤ) :
    GeneratedCotangent2.specialise2 θ (rename (Option.map f) q) = rename f (GeneratedCotangent2.specialise2 θ q) := by
  simp only [GeneratedCotangent2.specialise2]
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p o hp => rcases o with _ | j <;> simp [hp]

private theorem sized_rename {m a : ℕ} (f : Fin (n + 1) → Fin (m + 1)) {p : MvPolynomial (Fin (n + 1)) k}
    (h : Sized2 a θ p) : Sized2 a θ (rename f p) := by
  obtain ⟨q, hq, rfl⟩ := h
  obtain ⟨-, -, -, -, -, -, -, -, -, hr, -⟩ :=
    ArithmeticCore.V.Vojta.polynomial_bound_properties2 (Option (Fin (n + 1))) (Option (Fin (m + 1))) a a q q
  exact ⟨rename (Option.map f) q, hr hq _, specialise_rename f q⟩

end Sized

private theorem exponent_le_of_total_degree_le2 {r g : ℕ} {F : Type} [CommSemiring F] {p : MvPolynomial (Fin (r + 1)) F}
    (hp : p.totalDegree ≤ g) {α : Fin (r + 1) →₀ ℕ} (hα : α ∈ p.support) (m : Fin (r + 1)) : α m ≤ g := by
  refine le_trans ?_ ((le_totalDegree hα).trans hp)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  exact Finset.single_le_sum (f := fun i => α i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ m)

private theorem card_support_le_of_total_degree_le {r g : ℕ} {F : Type} [CommSemiring F] (p : MvPolynomial (Fin (r + 1)) F)
    (hp : p.totalDegree ≤ g) : p.support.card ≤ (g + 1) ^ (r + 1) := by
  classical
  have hle : ∀ α ∈ p.support, ∀ m, α m ≤ g := fun α hα m => exponent_le_of_total_degree_le2 hp hα m
  calc p.support.card ≤ (Finset.univ : Finset (Fin (r + 1) → Fin (g + 1))).card := by
        refine Finset.card_le_card_of_injOn (fun α m => ⟨min (α m) g, Nat.lt_succ_of_le (min_le_right _ _)⟩)
          (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
        intro a ha b hb hab
        ext m
        have := congrFun hab m
        simp only [Fin.mk.injEq, min_eq_left (hle a ha m), min_eq_left (hle b hb m)] at this
        exact this
    _ = (g + 1) ^ (r + 1) := by simp

variable {r : ℕ} {k : Type} [Field k] {ι ι' : Type} [Fintype ι'] [DecidableEq ι'] {ρ : ι → MvPolynomial (Fin (r + 1)) k}
  {F : Type} [Field F] [DecidableEq F]

private theorem card_incidence_le_of_degree {g : ℕ} {σ : ι' → MvPolynomial (Fin (r + 1)) F} (hcard : Fintype.card ι' ≤ g)
    (hr : r + 1 ≤ g) (hIndexWeightEq : ∀ i, (σ i).totalDegree ≤ g) : Fintype.card (NonunitCoeffIndex σ) ≤ g * (g + 1) ^ g := by
  rw [Fintype.card_sigma]
  calc ∑ i, Fintype.card ((σ i).support.filter fun α => (σ i).coeff α ≠ 1)
      ≤ ∑ _i : ι', (g + 1) ^ g := Finset.sum_le_sum fun i _ => by
        rw [Fintype.card_coe]
        exact (Finset.card_filter_le _ _).trans ((card_support_le_of_total_degree_le _ (hIndexWeightEq i)).trans
          (Nat.pow_le_pow_right (Nat.succ_pos _) hr))
    _ ≤ g * (g + 1) ^ g := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        exact Nat.mul_le_mul_right _ hcard

private theorem exists_common_bound_le_excess_complexity {g T : ℕ} (hg : 1 ≤ g) (hT : T ≤ g * (g + 1) ^ g) :
    ∃ Q, g ≤ Q ∧ T ≤ Q ∧ (g + 1) ^ g ≤ Q ∧ 1 ≤ Q ∧ 34 * Q ^ 4 ≤ eliminationGrowthBound g := by
  have hP : (g + 1) ^ g ≤ (g + 2) ^ g := Nat.pow_le_pow_left (by omega) g
  have h1 : 1 ≤ (g + 2) ^ g := Nat.one_le_pow _ _ (by omega)
  refine ⟨(g + 2) ^ (g + 1), ?_, ?_, ?_, ?_, ?_⟩
  · rw [pow_succ]; nlinarith
  · rw [pow_succ]; nlinarith
  · rw [pow_succ]; nlinarith
  · exact Nat.one_le_pow _ _ (by omega)
  · have hThreeLtFour : 34 ≤ (g + 2) ^ 12 := le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 2 ≤ g + 2) 12)
    have : eliminationGrowthBound g = (g + 2) ^ 12 * ((g + 2) ^ (g + 1)) ^ 4 := by
      unfold eliminationGrowthBound; rw [← pow_mul, ← pow_add]; ring_nf
    rw [this]
    exact Nat.mul_le_mul_right _ hThreeLtFour

theorem card_incidence_le_size_bound {g : ℕ} {σ : ι' → MvPolynomial (Fin (r + 1)) F} (hcard : Fintype.card ι' ≤ g) (hr : r + 1 ≤ g)
    (hIndexWeightEq : ∀ i, (σ i).totalDegree ≤ g) : Fintype.card (NonunitCoeffIndex σ) ≤ eliminationGrowthBound g := by
  obtain ⟨Q, -, hT, -, hQ, h⟩ := exists_common_bound_le_excess_complexity (by omega) (card_incidence_le_of_degree hcard hr hIndexWeightEq)
  nlinarith [Nat.one_le_pow 4 Q hQ, pow_le_pow_left₀ (Nat.zero_le _) hQ 3]

theorem data_of_size_incidence [NumberField k] {g : ℕ} {θ : k} [Fintype ι] {ω : importedLogForms ρ} (h : DataOfSize2 g θ ρ ω)
    {σ : ι' → MvPolynomial (Fin (r + 1)) F} (hcard : Fintype.card ι' ≤ g)
    (hIndexWeightEq : ∀ i, (σ i).totalDegree ≤ g) :
    DataOfSize2 (eliminationGrowthBound g) θ (Sum.elim (eqns ρ) (liftedEquation k σ)) (restrict2 (liftedForms
        (NonunitCoeffIndex σ) ω) (liftedEquation k σ)) := by
  obtain ⟨h1, ⟨μ, hμ, hSpan5, hRelBound4⟩, hι, hr, hM, hg, hρ, hc⟩ := h
  obtain ⟨Q, hUnitEval, hPowLeT, hPQ, hQLower, hQ⟩ := exists_common_bound_le_excess_complexity (by omega)
      (card_incidence_le_of_degree hcard hr hIndexWeightEq)
  have hQLe3 : Q ≤ Q * Q := Nat.le_mul_of_pos_right _ hQLower
  have hQFourth : Q * Q ≤ Q ^ 4 := by
    rw [show Q ^ 4 = Q * Q * (Q * Q) by ring]
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hQLower hQLower)
  have hExcessLower : 34 ≤ eliminationGrowthBound g := by linarith only [hQ, hQFourth, hQLe3, hQLower]
  have importedConstantH : g ≤ eliminationGrowthBound g := by linarith only [hQ, hQFourth, hQLe3, hUnitEval]
  have hN : (r + 1) * (Fintype.card (NonunitCoeffIndex σ) * 4 + 1) ≤ Q * (5 * Q) := Nat.mul_le_mul (by omega) (by omega)
  refine ⟨h1, ⟨μ, hμ, (ArithmeticCore.V.Vojta.polynomial_bound_properties2 Unit Unit g _ μ μ).1 importedConstantH hSpan5,
      hRelBound4⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
    have hNN := Nat.mul_le_mul hN hN
    have h2 : Fintype.card ι * (Fintype.card (NonunitCoeffIndex σ) * 4 + 1) ≤ Q * (5 * Q) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : (r + 1) * (Fintype.card (NonunitCoeffIndex σ) * 3) ≤ Q * (3 * Q) := Nat.mul_le_mul (by omega) (by omega)
    have h4 : (r + 1) * Fintype.card ι' ≤ Q * Q := Nat.mul_le_mul (by omega) (by omega)
    linarith only [hNN, h2, h3, h4, hQFourth, hQ]
  · rw [dim, Nat.sub_add_cancel Fintype.card_pos]
    simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
    linarith only [hN, hQFourth, hQ]
  · show ω.M + 1 ≤ eliminationGrowthBound g
    omega
  · show ω.g + Fintype.card (NonunitCoeffIndex σ × Fin 2) ≤ eliminationGrowthBound g
    rw [Fintype.card_prod, Fintype.card_fin]
    linarith only [hg, hUnitEval, hPowLeT, hQLe3, hQFourth, hQ]
  · rintro ((⟨p, q⟩ | ⟨i, κ⟩ | ⟨l, s, t⟩) | p)
    · exact sized_mono (sized_sub (sized_mul (sized_X θ _) (sized_X θ _)) (sized_mul (sized_X θ _) (sized_X θ _)))
        (by omega)
    · exact sized_mono (sized_rename _ (hρ i)) importedConstantH
    · refine sized_mono (?_ : Sized2 3 θ (inverseComplementRelation (k := k) l s t)) (by omega)
      fin_cases t
      · show Sized2 3 θ (Y (l, some (s, 0)) * Y (l, some (s, 1)) - Y (l, none) ^ 2 : MvPolynomial _ k)
        exact sized_sub (sized_mul (sized_X θ _) (sized_X θ _)) (sized_mono (sized_pow (sized_X θ _) 2) (by norm_num))
      · show Sized2 3 θ (Y (l, some (s, 2)) + Y (l, some (s, 0)) - Y (l, none) : MvPolynomial _ k)
        exact sized_sub (sized_add (sized_X θ _) (sized_X θ _)) (sized_mono (sized_X θ _) (by norm_num))
      · show Sized2 3 θ (Y (l, some (s, 2)) * Y (l, some (s, 3)) - Y (l, none) ^ 2 : MvPolynomial _ k)
        exact sized_sub (sized_mul (sized_X θ _) (sized_X θ _)) (sized_mono (sized_pow (sized_X θ _) 2) (by norm_num))
    · show Sized2 _ θ (liftedEquation k σ p)
      rw [liftedEquation, ← Finset.sum_coe_sort]
      refine sized_mono (sized_sum fun α => sized_mul (sized_X θ _)
        (sized_prod fun m => sized_mono (b := g) (sized_pow (sized_X θ _) _) ?_)) ?_
      · rw [mul_one]
        exact exponent_le_of_total_degree_le2 (hIndexWeightEq p.2) α.2 m
      · rw [Fintype.card_coe, Fintype.card_fin]
        have hs := card_support_le_of_total_degree_le (σ p.2) (hIndexWeightEq p.2)
        have hs' : (g + 1) ^ (r + 1) ≤ Q := (Nat.pow_le_pow_right (by omega) hr).trans hPQ
        have hLogEq : (r + 1) * g ≤ Q * Q := Nat.mul_le_mul (by omega) hUnitEval
        linarith only [hs, hs', hLogEq, hQLe3, hQFourth, hQ, hQLower]
  · intro a j j'
    show Sized2 _ θ (coeff (S := NonunitCoeffIndex σ) ω a j j')
    unfold coeff
    split
    · unfold liftedCoeff
      split_ifs
      · exact sized_mono (sized_mul (sized_X θ _) (sized_rename _ (hc _ _ _))) (by omega)
      · exact sized_zero _
    · unfold unitCoordCoeff
      split_ifs
      · exact sized_mono (sized_neg (sized_pow (sized_X θ _) _)) (by omega)
      · exact sized_mono (sized_mul (sized_pow (sized_X θ _) _) (sized_X θ _)) (by omega)
      · exact sized_mono (sized_pow (sized_X θ _) _) (by omega)
      · exact sized_zero _

end ArithmeticResults.LogCotangent2.heightBoundTransfer
