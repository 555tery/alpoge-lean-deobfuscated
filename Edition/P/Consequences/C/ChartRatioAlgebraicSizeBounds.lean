/- Reading edition
Bounds the algebraic sizes of coefficients, normalized chart coordinates and polynomial
evaluations over combined independent parameters using successive growth function
estimates.
-/

module
public import P.Consequences.E.EffectiveFrameAndLocalHeightStatements

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
namespace orthogonalCore
open MvPolynomial ArithmeticCore.V.Vojta

private theorem bounded_rename_of_injective3 {g : ℕ} {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {P : MvPolynomial σ ℤ}
    (h : Bounded2 g P) : Bounded2 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image fun _ _ _ _ h => Finsupp.mapDomain_injective hf h]
  simpa [coeff_rename_mapDomain f hf] using h.2

private theorem bounded_X {g : ℕ} {σ : Type} (i : σ) (hg : 1 ≤ g) : Bounded2 g (X i : MvPolynomial σ ℤ) :=
  ⟨by rw [totalDegree_X]; exact hg, by rw [support_X]; simp [Nat.one_le_two_pow]⟩

private theorem bounded_one {g : ℕ} {σ : Type} : Bounded2 g (1 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simp [Nat.one_le_two_pow]⟩

private theorem bounded_mono186 {g g' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem lt_growth_apply {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : b < G b :=
  lt_of_lt_of_le (by omega : b < b + 2) ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

private theorem add_le_growth_iterate4 {G : ℕ → ℕ} (hG : Good G) : ∀ n b, n + b ≤ G^[n] b
  | 0, b => by simp
  | n + 1, b => by
    rw [Function.iterate_succ_apply]
    have := add_le_growth_iterate4 hG n (G b)
    have := lt_growth_apply hG b
    omega

private theorem growth_iterate_mono_count2 {G : ℕ → ℕ} (hG : Good G) {n m : ℕ} (h : n ≤ m) (b : ℕ) : G^[n] b ≤ G^[m] b :=
  Function.monotone_iterate_of_id_le (fun x => (lt_growth_apply hG x).le) h b

private theorem iterate_le_lift_of_le_ninety_nine2 {G G' : ℕ → ℕ} (hIndexJ : IteratedLift 1 G G') {n : ℕ} (hn : n ≤ 99) (b : ℕ) :
    G^[n] b ≤ G' b := by
  have h := hIndexJ.2 b
  rw [Function.iterate_one] at h
  refine le_trans (growth_iterate_mono_count2 hIndexJ.1 ?_ b) h
  have := add_le_growth_iterate4 hIndexJ.1 99 b
  omega

private theorem aeval_after_substituting_constants {γ k K : Type} [Field k] [Field K] [Algebra k K] {c : γ → k} {r : ℕ}
    (x : Fin (r + 1) → K) (q : MvPolynomial (γ ⊕ Fin (r + 1)) ℤ) :
    aeval x (aeval (Sum.elim (fun j => C (c j)) X) q) = aeval (Sum.elim (fun j => algebraMap k K (c j)) x) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]

variable {g : ℕ} {γ k : Type} [Fintype γ] [Field k] [CharZero k] {c : γ → k} {r : ℕ} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : importedLogForms ρ} {K : Type} [Field K] [CharZero K] [Algebra k K]
  {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} {Φ : ω.GenericFrame o ξ} {U : Finset γ} {T : Finset (Fin (r + 1))}

theorem alg_of_size_mono2 {τ R : Type} [CommRing R] {y : τ → R} {x : R} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, h0, hb, he⟩ := hx
  exact ⟨H, h0, bounded_mono186 h hb, he⟩

def combinedParameterField (hΦ : Φ.DataAndLawsOfSize g c U T) : IndependentParameterField where
  K := K
  τ := U ⊕ T
  y := combinedParameters c U ξ T
  indep := hΦ.2.2.2.2.1

theorem alg_of_size_algebra_map_parameter (hΦ : Φ.DataAndLawsOfSize g c U T) (j : γ) :
    AlgOfSize2 g (combinedParameters c U ξ T) (algebraMap k K (c j)) := by
  obtain ⟨H, h0, hb, he⟩ := hΦ.2.2.2.2.2.1 j
  have hf : Function.Injective (Option.map (Sum.inl : U → U ⊕ T)) := Option.map_injective Sum.inl_injective
  refine ⟨rename (Option.map Sum.inl) H, fun h => h0 (rename_injective _ hf (by simpa using h)),
    bounded_rename_of_injective3 hf hb, ?_⟩
  have hc : (fun o : Option (U ⊕ T) => o.elim (algebraMap k K (c j)) (combinedParameters c U ξ T)) ∘ Option.map Sum.inl =
      algebraMap k K ∘ fun o : Option U => o.elim (c j) fun j : U => c j := by
    funext o; cases o <;> rfl
  rw [aeval_rename, hc, aeval_algebraMap_apply, he, map_zero]

theorem alg_of_size_coord_ratio2 {G : ℕ → ℕ} (hT : QuantitativeInputs G) (hΦ : Φ.DataAndLawsOfSize g c U T) {b :
    Fin (r + 1)} (hb : ξ b ≠ 0)
    (l : Fin (r + 1)) : AlgOfSize2 (G g) (combinedParameters c U ξ T) (ξ l / ξ b) := by
  have hg : 1 ≤ g := by have := hΦ.2.1; omega
  have hq : QuotOfSize2 g ξ (ξ l / ξ b) :=
    ⟨X l, X b, bounded_X l hg, bounded_X b hg, by rw [aeval_X]; exact hb, by rw [aeval_X, aeval_X, mul_div_cancel₀ _ hb]⟩
  exact (hT.1.2.1 (combinedParameterField hΦ) g (Fin (r + 1))).1 ξ (ξ l / ξ b) (fun l => (hΦ.2.2.2.2.2.2 l).1) hq

theorem alg_of_size_aeval_coord_ratios {G : ℕ → ℕ} (hT : QuantitativeInputs G) (hG : Good G) (hΦ :
    Φ.DataAndLawsOfSize g c U T) {b : Fin (r + 1)}
    (hb : ξ b ≠ 0) {p : MvPolynomial (Fin (r + 1)) k} (hp : PolynomialOfSize g c p) :
    AlgOfSize2 (G (G g)) (combinedParameters c U ξ T) (aeval (fun l => ξ l / ξ b) p) := by
  obtain ⟨q, hq, rfl⟩ := hp
  have hle : g ≤ G g := (lt_growth_apply hG g).le
  rw [aeval_after_substituting_constants]
  set w : γ ⊕ Fin (r + 1) → K := Sum.elim (fun j => algebraMap k K (c j)) fun l => ξ l / ξ b
  have hw : QuotOfSize2 (G g) w (aeval w q) :=
    ⟨q, 1, bounded_mono186 hle hq, bounded_one, by rw [map_one]; exact one_ne_zero, by rw [map_one, one_mul]⟩
  refine (hT.1.2.1 (combinedParameterField hΦ) (G g) (γ ⊕ Fin (r + 1))).1 w _ ?_ hw
  rintro (j | l)
  · exact alg_of_size_mono2 hle (alg_of_size_algebra_map_parameter hΦ j)
  · exact alg_of_size_coord_ratio2 hT hΦ hb l

theorem growth_comp_le_iterated_lift {G G' : ℕ → ℕ} (hIndexJ : IteratedLift 1 G G') (g : ℕ) : G (G g) ≤ G' g :=
  iterate_le_lift_of_le_ninety_nine2 hIndexJ (n := 2) (by omega) g

theorem iterate_growth_le_tower {G G' G'' : ℕ → ℕ} (hIndexJ : IteratedLift 1 G G') (hJ' : IteratedLift 1 G' G'') (g : ℕ) :
    G'^[9] g ≤ G'' g ∧ G (G'^[9] g) ≤ G'' g := by
  refine ⟨iterate_le_lift_of_le_ninety_nine2 hJ' (by omega) g, le_trans ?_ (iterate_le_lift_of_le_ninety_nine2 hJ' (n :=
      10) (by omega) g)⟩
  rw [Function.iterate_succ_apply']
  exact (iterate_le_lift_of_le_ninety_nine2 hIndexJ (n := 1) (by omega) _)

end orthogonalCore
end ArithmeticResults.LogCotangent2
