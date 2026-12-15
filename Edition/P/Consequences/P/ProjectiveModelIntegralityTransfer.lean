/- Reading edition
Relates integral chart representatives on a projective model to subgroup membership
through a coordinate-preserving equivalence and applies the correspondence to the given
model construction.
-/

module
public import P.Consequences.L.LogCotangentIntermediateStatements
public import P.Consequences.I.IntegralRepresentativesModuloTorus
public import P.Consequences.R.RecoveringIntegralTorusParameters

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open MvPolynomial

namespace projModelIntegralDivision
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : importedLogForms ρ}

theorem mem_valuation_subring_of_pow_mem {L : Type} [Field L] (O : ValuationSubring L) {a : L} {n : ℕ} (hn : n ≠ 0) (h : a ^ n ∈ O) :
    a ∈ O := by
  rw [← O.valuation_le_one_iff] at h ⊢
  rw [map_pow] at h
  exact (pow_le_one_iff hn).1 h

theorem mem_of_integral_chart_rep {T : ProjectiveGroupFunctor ρ} (hΛ : ∀ b, ω.Λ b = ∅ ↔ T.degreeBound30 b) {L : Type} [Field L] [Algebra k L]
    {O : ValuationSubring L} {G : ω.importedGroupLaw} (e : T.CoordinateFamily L ≃+ G.RationalPoint2 L) (he : ∀ P x, (e P).Has2 x ↔ T.Has2 P x)
    {H : AddSubgroup (G.RationalPoint2 L)} (hH : ∀ P x, P.Has2 x → (P ∈ H ↔ HasIntegralChartWithEmptyBoundary ω.Λ O x)) {Q : T.CoordinateFamily L}
    {j : Fin (r + 1)} {z : Fin (r + 1) → L} (hj : T.degreeBound30 j) (hz : T.FieldInequalityAt Q j z) (hO : ∀ l, z l ∈ O) :
    e Q ∈ H := by
  have h1 : z j = 1 := (T.pointLift hz).1
  have hHas4 : (e Q).Has2 z := (he Q z).2 ⟨j, by rw [h1]; exact one_ne_zero, by rwa [h1, inv_one, one_smul]⟩
  exact (hH _ _ hHas4).2 ⟨j, (hΛ j).2 hj, by rw [h1]; exact one_ne_zero, fun l => by rw [h1, div_one]; exact hO l⟩

theorem exists_integral_chart_rep_of_mem {T : ProjectiveGroupFunctor ρ} (hΛ : ∀ b, ω.Λ b = ∅ ↔ T.degreeBound30 b) {L : Type} [Field L]
    [Algebra k L] {O : ValuationSubring L} {G : ω.importedGroupLaw} (e : T.CoordinateFamily L ≃+ G.RationalPoint2 L)
    (he : ∀ P x, (e P).Has2 x ↔ T.Has2 P x) {H : AddSubgroup (G.RationalPoint2 L)}
    (hH : ∀ P x, P.Has2 x → (P ∈ H ↔ HasIntegralChartWithEmptyBoundary ω.Λ O x)) {Q : T.CoordinateFamily L} (hQ : e Q ∈ H) :
    ∃ o y, T.FieldInequalityAt Q o y ∧ ∀ l, y l ∈ O := by
  obtain ⟨w, hw⟩ : ∃ w, (e Q).Has2 w := ⟨(e Q).1.rep, (e Q).1.rep_nonzero, (e Q).1.mk_rep⟩
  obtain ⟨o, ho, hwo, hWMem3⟩ := (hH _ _ hw).1 hQ
  obtain ⟨j, hwj, hat⟩ := (he Q w).1 hw
  refine ⟨o, _, T.smul (u := w j / w o) ((hΛ o).1 ho) hat (by simp [field]), fun l => ?_⟩
  have : ((w j / w o) • (w j)⁻¹ • w) l = w l / w o := by
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
  rw [this]
  exact hWMem3 l

end projModelIntegralDivision

open projModelIntegralDivision in
theorem integrality_transfer_of_proj_model : projModelIntegralDivision := by
  intro k _ r ι ρ hρ T hT t X r' ι' ρ' hRhoBound2 T' φ hφ ω G hΛ he
  classical
  obtain ⟨T₁, h₁⟩ := integral_difference_transfer k r' ι' ρ' hRhoBound2 ω G
  obtain ⟨T₂, h₂⟩ := exists_integral_rep_mod_torus hT X T' φ hφ
  obtain ⟨T₃, h₃⟩ := integral_coords_of_torus_units X T' φ hφ
  obtain ⟨tFiltered, h₄⟩ := torus_units_of_integral_coords X T' φ hφ
  refine ⟨T₁ ∪ T₂ ∪ T₃ ∪ tFiltered, fun L _ _ O hO n P x y hn hx hy hny => ?_⟩
  obtain ⟨H, hH⟩ := h₁ L O fun c hc => hO c (by simp [hc])
  obtain ⟨e, he⟩ := he L
  obtain ⟨Q, u, hPQ, j, z, hj, hz, hEvalMem3⟩ := h₂ L O (fun c hc => hO c (by simp [hc])) ((φ L).symm (e.symm P))
  have hQ : e (φ L Q) ∈ H := mem_of_integral_chart_rep hΛ e he hH hj hz hEvalMem3
  have hsum : P = e (φ L Q) + e (φ L (X.torusElement (.ofMul u))) := by
    rw [← map_add, ← map_add, ← hPQ]
    simp
  have hUnit : e (φ L (X.torusElement (.ofMul (u ^ n)))) ∈ H := by
    have ht : e (φ L (X.torusElement (.ofMul u))) = P - e (φ L Q) := by
      rw [hsum, add_sub_cancel_left]
    rw [ofMul_pow, map_nsmul, map_nsmul, map_nsmul, ht, nsmul_sub]
    exact H.sub_mem ((hH _ _ hy).2 hny) (H.nsmul_mem hQ n)
  obtain ⟨o, y', hy', hMemO12⟩ := exists_integral_chart_rep_of_mem hΛ e he hH hUnit
  have hunit : ∀ i, (u i : L) ∈ O ∧ (u i : L)⁻¹ ∈ O := fun i => by
    obtain ⟨h1, h2⟩ := h₄ L O (fun c hc => hO c (by simp [hc])) (u ^ n) o y' hy' hMemO12 i
    simp only [Pi.pow_apply, Units.val_pow_eq_pow_val, ← inv_pow] at h1 h2
    exact ⟨mem_valuation_subring_of_pow_mem O hn h1, mem_valuation_subring_of_pow_mem O hn h2⟩
  obtain ⟨j', z', hj', hz', hzMem7⟩ := h₃ L O (fun c hc => hO c (by simp [hc])) u hunit
  have hP : P ∈ H := by
    rw [hsum]
    exact H.add_mem hQ (mem_of_integral_chart_rep hΛ e he hH hj' hz' hzMem7)
  exact (hH _ _ hx).1 hP

end ArithmeticResults.LogCotangent2
