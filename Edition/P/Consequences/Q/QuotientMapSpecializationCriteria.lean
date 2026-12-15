/- Reading edition
Establishes polynomial substitution identities, shows that dominated specializations
belong to the specified subgroup, and derives constant and coordinate pair membership from
evaluation hypotheses.
-/

module
public import P.Consequences.B.BoundedSpecializationAndFrameMonotonicity
public import P.Consequences.S.SpecialisationPointRelations

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.PolynomialQuotientMapStatement
open MvPolynomial

variable {S : ProductCompatibility} {K L : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

theorem aeval_smul_of_is_homogeneous4 {R T σ : Type} [CommSemiring R] [CommSemiring T] [Algebra R T]
    [Finite σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : T) (x : σ → T) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  have := Fintype.ofFinite σ
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  ring

theorem eval_bind1_of_homogeneous {w : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E} {x y : Fin (S.r + 1) → S.E}
    {u : S.E} (h : (fun l => eval x (w l)) = u • y) {F : MvPolynomial (Fin (S.r + 1)) S.E} {d : ℕ}
    (hF : F.IsHomogeneous d) : eval x (bind₁ w F) = u ^ d * eval y F := by
  change aeval x (bind₁ w F) = u ^ d * aeval y F
  have h' : (fun i => aeval x (w i)) = u • y := h
  rw [aeval_bind₁, h', aeval_smul_of_is_homogeneous4 hF]

omit [Algebra S.k K] [IsScalarTower S.k S.E K] in
theorem aeval_substitute_right_constants2 {κ : Type} (c : κ → S.E) (P : MvPolynomial (Fin (S.r + 1) ⊕ κ) ℤ)
    (u : Fin (S.r + 1) → K) :
    aeval u (aeval (Sum.elim X fun i => C (c i)) P : MvPolynomial (Fin (S.r + 1)) S.E) =
      aeval (Sum.elim u fun i => algebraMap S.E K (c i)) P := by
  rw [← AlgHom.restrictScalars_apply ℤ, ← AlgHom.comp_apply, comp_aeval]
  refine congrArg (fun f => aeval f P) (funext fun s => ?_)
  rcases s with i | i <;> simp

variable (S) in
theorem zariskiDominated_map (H : Set (S.G.RationalPoint2 S.E)) (f : K →ₐ[S.E] L) {X : S.G.RationalPoint2 K}
    (h : S.zariskiDominated H X) :
    S.zariskiDominated H (S.G.map S.homogeneous (f.restrictScalars S.k) X) := by
  intro q e hq hEvalZero
  have h1 := h q e hq hEvalZero
  obtain ⟨u, hu, hrep⟩ := importedLogForms.RationalPoint2.Has2.exists_finite_approx_smul
    (S.G.map_has_coords S.homogeneous (f.restrictScalars S.k) (importedLogForms.RationalPoint2.has_rep X))
    (importedLogForms.RationalPoint2.has_rep (S.G.map S.homogeneous (f.restrictScalars S.k) X))
  rw [hrep, aeval_smul_of_is_homogeneous4 hq]
  have h2 : aeval (fun l => (f.restrictScalars S.k) (X.1.rep l)) q = f (aeval X.1.rep q) := by
    rw [← AlgHom.comp_apply, comp_aeval]
    rfl
  rw [h2, h1, map_zero, mul_zero]

variable (S) in
theorem zariskiDominated_const (H : Set (S.G.RationalPoint2 S.E)) {s : S.G.RationalPoint2 S.E} (hs : s ∈ H) :
    S.zariskiDominated H (S.const K s) := by
  have h0 : S.zariskiDominated H s := fun q e hq hEvalZero => hEvalZero s hs
  have h1 := zariskiDominated_map S H (Algebra.ofId S.E K) h0
  have h2 : (Algebra.ofId S.E K).restrictScalars S.k = IsScalarTower.toAlgHom S.k S.E K := AlgHom.ext fun _ => rfl
  rwa [h2] at h1

omit [IsScalarTower S.k S.E K] in
theorem mem_subgroup_of_dominated_specializes {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M]
    {δ : S.G.RationalPoint2 M} {H : AddSubgroup (S.G.RationalPoint2 S.E)} (hH : S.specialisations δ = H) {X : S.G.RationalPoint2 K}
    (hX : S.zariskiDominated (H : Set (S.G.RationalPoint2 S.E)) X) {p : S.G.RationalPoint2 S.E} (hp : X.Specialises2 S.E p) : p ∈ H := by
  have h : S.zariskiDominated (S.specialisations δ) p := fun q e hq hEvalZero => hp q e hq (hX q e hq (by rwa [← hH]))
  have h' : p ∈ S.specialisations δ := (S.locus_vanishing_iff_specialises δ p).1 h
  rwa [hH] at h'

variable {x : Fin (S.r + 1) → S.E} {ζ : Fin (S.r + 1) → K} {J : AddSubgroup (S.G.RationalPoint2 K × S.G.RationalPoint2 S.E)}

theorem const_pair_mem
    (hIndexJ : ∀ (Q : S.G.RationalPoint2 K) (a : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E),
      Q.Has2 (fun l => aeval ζ (a l)) → ∀ b, S.ω.Λ b = ∅ → eval x (a b) ≠ 0 →
        ∃ q : S.G.RationalPoint2 S.E, q.Has2 (fun l => eval x (a l)) ∧ (Q, q) ∈ J) (c : S.G.RationalPoint2 S.E) :
    (S.const K c, c) ∈ J := by
  obtain ⟨b, hb, hcb⟩ := importedLogForms.RationalPoint2.Has2.has_open_chart (importedLogForms.RationalPoint2.has_rep c)
  have hc : (S.const K c).Has2 fun l => aeval ζ (C (c.1.rep l)) := by
    simp only [aeval_C]
    exact S.G.map_has_coords S.homogeneous (IsScalarTower.toAlgHom S.k S.E K) (importedLogForms.RationalPoint2.has_rep c)
  obtain ⟨q, hq, hSpanLe⟩ := hIndexJ _ _ hc b hb (by simpa using hcb)
  have hq' : q.Has2 c.1.rep := by simpa using hq
  rwa [importedLogForms.RationalPoint2.Has2.ext hq' (importedLogForms.RationalPoint2.has_rep c)] at hSpanLe

omit [IsScalarTower S.k S.E K] in
theorem pair_mem_of_closed
    (hIndexJ : ∀ (Q : S.G.RationalPoint2 K) (a : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E),
      Q.Has2 (fun l => aeval ζ (a l)) → ∀ b, S.ω.Λ b = ∅ → eval x (a b) ≠ 0 →
        ∃ q : S.G.RationalPoint2 S.E, q.Has2 (fun l => eval x (a l)) ∧ (Q, q) ∈ J)
    {Z : S.G.RationalPoint2 K} {p : S.G.RationalPoint2 S.E} (hDataZ : Z.Has2 ζ) (hp : p.Has2 x) {o : Fin (S.r + 1)} (hΛ : S.ω.Λ o = ∅)
    (hxo : x o = 1) : (Z, p) ∈ J := by
  obtain ⟨q, hq, hSpanLe⟩ := hIndexJ Z (fun l => X l) (by simpa using hDataZ) o hΛ (by simp [hxo])
  have hq' : q.Has2 x := by simpa using hq
  rwa [importedLogForms.RationalPoint2.Has2.ext hq' hp] at hSpanLe

end ArithmeticResults.LogCotangent2.PolynomialQuotientMapStatement
