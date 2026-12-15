/- Reading edition
Computes homogeneous polynomial evaluation after scaled substitution and derives
membership of constant and represented point pairs in a relation satisfying a polynomial
evaluation hypothesis.
-/

module
public import P.Consequences.S.StabilizersDifferentialsAndArithmeticDescent
public import P.Consequences.I.IntegralMultipleKilledByDerivations
public import P.Consequences.D.DerivationAnnihilationAndTranslation
public import P.Consequences.S.SpecialisationPointRelations

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open MvPolynomial

namespace PointRelationConstruction
variable (S : ProductCompatibility) {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]

private theorem aeval_smul_of_homogeneous {R T σ : Type} [CommSemiring R] [CommSemiring T] [Algebra R T]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : T) (x : σ → T) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  ring

private theorem eval_bind_of_eq_smul {w : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E} {x y : Fin (S.r + 1) → S.E}
    {u : S.E} (h : (fun l => eval x (w l)) = u • y) {F : MvPolynomial (Fin (S.r + 1)) S.E} {d : ℕ}
    (hF : F.IsHomogeneous d) : eval x (bind₁ w F) = u ^ d * eval y F := by
  change aeval x (bind₁ w F) = u ^ d * aeval y F
  have h' : (fun i => aeval x (w i)) = u • y := h
  rw [aeval_bind₁, h', aeval_smul_of_homogeneous hF]

variable {S}
variable {ζ : Fin (S.r + 1) → K₀} {x : Fin (S.r + 1) → S.E} {J : AddSubgroup (S.G.RationalPoint2 K₀ × S.G.RationalPoint2 S.E)}

private theorem const_pair_mem_of_eval
    (hIndexJ : ∀ (Q : S.G.RationalPoint2 K₀) (a : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E),
      Q.Has2 (fun l => aeval ζ (a l)) → ∀ b, S.ω.Λ b = ∅ → eval x (a b) ≠ 0 →
        ∃ q : S.G.RationalPoint2 S.E, q.Has2 (fun l => eval x (a l)) ∧ (Q, q) ∈ J) (c : S.G.RationalPoint2 S.E) :
    (S.const K₀ c, c) ∈ J := by
  obtain ⟨b, hb, hcb⟩ := importedLogForms.RationalPoint2.Has2.has_open_chart (importedLogForms.RationalPoint2.has_rep c)
  have hc : (S.const K₀ c).Has2 fun l => aeval ζ (C (c.1.rep l)) := by
    simp only [aeval_C]
    exact S.G.map_has_coords S.homogeneous (IsScalarTower.toAlgHom S.k S.E K₀) (importedLogForms.RationalPoint2.has_rep c)
  obtain ⟨q, hq, hSpanLe⟩ := hIndexJ _ _ hc b hb (by simpa using hcb)
  have hq' : q.Has2 c.1.rep := by simpa using hq
  rwa [importedLogForms.RationalPoint2.Has2.ext hq' (importedLogForms.RationalPoint2.has_rep c)] at hSpanLe

private theorem point_pair_mem_of_eval
    (hIndexJ : ∀ (Q : S.G.RationalPoint2 K₀) (a : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E),
      Q.Has2 (fun l => aeval ζ (a l)) → ∀ b, S.ω.Λ b = ∅ → eval x (a b) ≠ 0 →
        ∃ q : S.G.RationalPoint2 S.E, q.Has2 (fun l => eval x (a l)) ∧ (Q, q) ∈ J)
    {Z : S.G.RationalPoint2 K₀} {p : S.G.RationalPoint2 S.E} (hDataZ : Z.Has2 ζ) (hp : p.Has2 x) {o : Fin (S.r + 1)} (hΛ : S.ω.Λ o = ∅)
    (hxo : x o = 1) : (Z, p) ∈ J := by
  obtain ⟨q, hq, hSpanLe⟩ := hIndexJ Z (fun l => X l) (by simpa using hDataZ) o hΛ (by simp [hxo])
  have hq' : q.Has2 x := by simpa using hq
  rwa [importedLogForms.RationalPoint2.Has2.ext hq' hp] at hSpanLe

end PointRelationConstruction

open PointRelationConstruction in
theorem derive_point_relation : PointRelationConstruction := by
  intro _ _ SL ua_mem_univ AC S K _ _ _ _ P _ S₀ G₀ hSZero hG₀ o e he h0
  classical
  obtain ⟨ThetaSymmetry, _, _, _, _, Y, hY, hYSpec18⟩ := hSZero.2.2.2
  have hStabY : S.specialisationStabilizer Y = S₀ := stabilizer_eq_of_specialisations_eq S hYSpec18
  have hBoxLeft : S.UsesStepsOf Y Y := AC S ThetaSymmetry ThetaSymmetry Y Y hY (by
    rw [hStabY, ← hYSpec18]
    exact (S.locus_vanishing_iff_specialises Y Y).2 fun q d _ h => h)
  obtain ⟨K₀, _, _, _, _, Z, hDataZ, hStabZ⟩ := hG₀.2.2.2
  have hStabEq2 : S.specialisationStabilizer Z = G₀ := stabilizer_eq_of_specialisations_eq S hStabZ
  obtain ⟨m, hm, hMG⟩ := ProductCompatibility.isGenericDivisibleSubgroup.exists_smul_mem_of_finiteIndex S hG₀
  have hSubLe4 : S₀ ≤ G₀ := fun s hs => by
    obtain ⟨s', -, rfl⟩ := hSZero.2.2.1 m hm s hs
    exact hMG s' (AddSubgroup.mem_top s')
  have hSubStab : S₀ ≤ S.specialisationStabilizer Z := hStabEq2 ▸ hSubLe4
  have hloc : ∀ p, p ∈ G₀ → Z.Specialises2 S.E p := fun p hp => by
    have : p ∈ S.specialisations Z := by rw [hStabZ]; exact hp
    exact this
  have hZPos : Z.Specialises2 S.E (0 : S.G.RationalPoint2 S.E) := hloc 0 G₀.zero_mem
  have he1 : e o = 1 := he.2.1
  have hro : Z.1.rep o ≠ 0 := importedLogForms.RationalPoint2.Specialises2.ne_zero_of_ne_zero hZPos
      (importedLogForms.RationalPoint2.has_rep Z) h0
    (by rw [he1]; exact one_ne_zero)
  set ζ : Fin (S.r + 1) → K₀ := fun l => Z.1.rep l / Z.1.rep o with hZetaDef2
  have hζ : Z.Has2 ζ := by
    have := (importedLogForms.RationalPoint2.has_rep Z).smul (inv_ne_zero hro)
    convert this using 1
    funext l
    simp [hZetaDef2, div_eq_inv_mul]
  have hMkEq2 : ζ o = 1 := div_self hro
  have hgen : IntermediateField.adjoin S.E (Set.range ζ) = ⊤ := ProductCompatibility.Generates2.adjoin_eq_top2 S hDataZ hζ hMkEq2
  obtain ⟨n, Ψ, hn, hNPos10, hMemPsi, hPsiInt, hPsiFix, hPsiSpec13, hDivisor⟩ := exists_descended_point S SL Y hY hBoxLeft Z hDataZ
  have hInv : ∀ s ∈ S₀, ∀ f : K₀ ≃ₐ[S.E] K₀,
      S.G.map S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Z = Z + S.const K₀ s →
      S.G.map S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Ψ = Ψ :=
    fun s hs f hf => fixed_of_translation_and_annihilation S Y hY hBoxLeft S₀ hYSpec18 hSZero.2.2.1 Z hDataZ
        hSubStab Ψ hPsiFix hPsiSpec13 hDivisor hs f hf
  obtain ⟨d, a, ha, hPsi8⟩ := exists_homogeneous_coords_of_generated S hgen hMkEq2 Ψ
  obtain ⟨l₀, hl0Mem, hl₀⟩ := importedLogForms.RationalPoint2.Has2.has_open_chart hPsi8
  obtain ⟨g₀, hg₀, x₀, hx₀, -, hXZeroSpec2⟩ := exists_specialisation_nonvanishing S hζ hMkEq2 (ha l₀) hl₀
  have hg0Mem : g₀ ∈ G₀ := by rw [hStabZ] at hg₀; exact hg₀
  obtain ⟨τ, hτ⟩ := ProductCompatibility.Generates2.exists_stabilizer_galois_action S hDataZ
  set σ : K₀ ≃ₐ[S.E] K₀ := τ (.ofAdd ⟨g₀, by rw [hStabEq2]; exact hg0Mem⟩)
  have hSigmaZ : S.G.map S.homogeneous ((σ : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Z = Z + S.const K₀ g₀ := hτ _
  obtain ⟨J₀, hJRelation, hJLift2, hJSpec11⟩ := exists_specialisation_correspondence S hζ hMkEq2 h0 he1 hZPos
  obtain ⟨w, hEvalW2, hw0⟩ := exists_coords_translate_specialises S hζ hMkEq2 h0 he1 hZPos g₀
  have hSigma14 := map_has_coords_bind S hζ (σ : K₀ →ₐ[S.E] K₀) (by rw [hSigmaZ]; exact hEvalW2) ha hPsi8
  rw [zero_add] at hw0
  obtain ⟨u, hu, huSpec⟩ := importedLogForms.RationalPoint2.Has2.exists_finite_approx_smul hx₀ hw0
  have hNeZero : eval e (bind₁ w (a l₀)) ≠ 0 := by
    rw [eval_bind_of_eq_smul S huSpec (ha l₀)]
    exact mul_ne_zero (pow_ne_zero _ hu) hXZeroSpec2
  obtain ⟨hPsiOneZero, -, hDiffMem7⟩ := hJRelation _ _ hSigma14 l₀ hl0Mem hNeZero
  set Φ := S.G.map S.homogeneous ((σ : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Ψ - S.const K₀ hPsiOneZero with hPhiDef
  have hPhi : (Φ, (0 : S.G.RationalPoint2 S.E)) ∈ J₀ := by
    have := J₀.sub_mem hDiffMem7 (const_pair_mem_of_eval hJRelation hPsiOneZero)
    rwa [Prod.mk_sub_mk, sub_self] at this
  have hZMem4 : (Z, (0 : S.G.RationalPoint2 S.E)) ∈ J₀ := point_pair_mem_of_eval hJRelation hζ h0 he.1 he1
  obtain ⟨f', hfHas, hfEq3⟩ := hJLift2 _ _ hPhi
  obtain ⟨c, hc, hce⟩ := importedLogForms.RationalPoint2.Has2.exists_finite_approx_smul h0 hfEq3
  obtain ⟨N, hN⟩ : ∃ N, ∀ l, (f' l).totalDegree ≤ N :=
    ⟨Finset.univ.sup fun l => (f' l).totalDegree, fun l => Finset.le_sup (f := fun l => (f' l).totalDegree) (Finset.mem_univ l)⟩
  choose F hF hCoordEq18 using fun l => exists_homogeneous_chart_extension (f' l) o N (hN l)
  set f : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E := fun l => C c⁻¹ * F l with hF4
  have hfh : ∀ l, (f l).IsHomogeneous N := fun l => (hF l).C_mul _
  have hZetaEval : ∀ l, aeval ζ (f l) = algebraMap S.E K₀ c⁻¹ * aeval ζ (f' l) := fun l => by
    simp only [hF4, map_mul, aeval_C, hCoordEq18 l K₀ ζ hMkEq2]
  have hfe : ∀ l, eval e (f l) = e l := fun l => by
    have h1 := hCoordEq18 l S.E e he1
    have h2 := congrFun hce l
    change eval e (F l) = eval e (f' l) at h1
    simp only [Pi.smul_apply, smul_eq_mul] at h2
    simp only [hF4, eval_mul, eval_C, h1, h2, inv_mul_cancel_left₀ hc]
  have hLinAll : Φ.Has2 fun l => aeval ζ (f l) := by
    have := hfHas.smul (u := algebraMap S.E K₀ c⁻¹) (by simpa using hc)
    convert this using 1
    funext l
    simp [hZetaEval l]
  have hPhiDecomp : Φ - n • Z = S.G.map S.homogeneous ((σ : K₀ →ₐ[S.E] K₀).restrictScalars S.k) (Ψ - n • Z) +
      S.const K₀ (n • g₀) - S.const K₀ hPsiOneZero := by
    rw [hPhiDef, map_sub, map_nsmul, hSigmaZ, map_nsmul (S.const K₀), smul_add]
    abel
  have hPhiMem11 : S.UsesStepsOf Y (Φ - n • Z) := by
    rw [hPhiDecomp, uses_steps_iff_forall_derivations S]
    intro D
    have h1 := (uses_steps_iff_forall_derivations S).1 (uses_steps_map_aut S hNPos10 σ) D
    exact (h1.add (UsesStepsAt.const _)).sub2 (UsesStepsAt.const _)
  have hDeltaNonneg : (Φ - n • Z).Specialises2 S.E (0 : S.G.RationalPoint2 S.E) := by
    have := J₀.sub_mem hPhi (J₀.nsmul_mem hZMem4 n)
    rw [Prod.smul_mk, nsmul_zero, Prod.mk_sub_mk, sub_zero] at this
    exact hJSpec11 _ _ this
  have hSpecMem : ∀ q : S.G.RationalPoint2 S.E, (Φ - n • Z).Specialises2 S.E q → q ∈ S₀ := fun q hq => by
    have h := ua_mem_univ S ThetaSymmetry K₀ Y (Φ - n • Z) hY hPhiMem11 q hq 0 hDeltaNonneg
    rw [sub_zero, hStabY] at h
    exact h
  have hΦinv : ∀ s (hs : s ∈ S₀), S.G.map S.homogeneous
      (((τ (.ofAdd ⟨s, hSubStab hs⟩) : K₀ ≃ₐ[S.E] K₀) : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Φ = Φ := by
    intro s hs
    set autShift : K₀ ≃ₐ[S.E] K₀ := τ (.ofAdd ⟨s, hSubStab hs⟩)
    have hTauLe5 : S.G.map S.homogeneous ((autShift : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Z = Z + S.const K₀ s := hτ _
    have hMapZ3 : S.G.map S.homogeneous ((σ.symm : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Z = Z - S.const K₀ g₀ := by
      have h := map_symm_map_point S σ Z
      rw [hSigmaZ, map_add, map_aut_const] at h
      exact eq_sub_of_add_eq h
    have hconj : S.G.map S.homogeneous
        (((σ.trans (autShift.trans σ.symm) : K₀ ≃ₐ[S.E] K₀) : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Z =
        Z + S.const K₀ s := by
      simp only [map_aut_trans, hSigmaZ, map_add, hTauLe5, hMapZ3, map_sub, map_aut_const]
      abel
    have h := hInv s hs _ hconj
    simp only [map_aut_trans] at h
    have h' := congrArg (S.G.map S.homogeneous ((σ : K₀ →ₐ[S.E] K₀).restrictScalars S.k)) h
    rw [map_map_symm] at h'
    rw [hPhiDef, map_sub, h', map_aut_const]
  refine ⟨n, f, hn, hfe, fun p hp x hx hxo hxSpec8 => ?_⟩
  have hZAux := hloc p hp
  obtain ⟨J, hJ1, -, hJoint⟩ := exists_specialisation_correspondence S hζ hMkEq2 hx hxo hZAux
  obtain ⟨p', hp', hBaseMemJ⟩ := hJ1 Φ f hLinAll o he.1 hxSpec8
  refine ⟨p', hp', ?_, fun s hs y hy hyo hCoeffNe4 => ?_⟩
  · have hMemJ := point_pair_mem_of_eval hJ1 hζ hx he.1 hxo
    have := J.sub_mem hBaseMemJ (J.nsmul_mem hMemJ n)
    rw [Prod.smul_mk, Prod.mk_sub_mk] at this
    exact hSpecMem _ (hJoint _ _ this)
  · obtain ⟨w', hwMem6, hwEq2⟩ := exists_coords_translate_specialises S hζ hMkEq2 hx hxo hZAux s
    have hTauLe5 : S.G.map S.homogeneous
        (((τ (.ofAdd ⟨s, hSubStab hs⟩) : K₀ ≃ₐ[S.E] K₀) : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Z =
        Z + S.const K₀ s := hτ _
    have hConj6 := map_has_coords_bind S hζ _ (by rw [hTauLe5]; exact hwMem6) hfh hLinAll
    rw [hΦinv s hs] at hConj6
    obtain ⟨v, hWitness, hvy⟩ := importedLogForms.RationalPoint2.Has2.exists_finite_approx_smul hy hwEq2
    have hRealization : ∀ l, eval x (bind₁ w' (f l)) = v ^ N * eval y (f l) := fun l => eval_bind_of_eq_smul S hvy (hfh l)
    obtain ⟨q, hq, hSpanLe⟩ := hJ1 Φ _ hConj6 o he.1 (by rw [hRealization]; exact mul_ne_zero (pow_ne_zero _ hWitness) hCoeffNe4)
    have h0q := J.sub_mem hSpanLe hBaseMemJ
    rw [Prod.mk_sub_mk, sub_self] at h0q
    have hqp : q = p' := sub_eq_zero.1 (eq_zero_of_zero_specialises S (hJoint _ _ h0q))
    have hq' := hq.smul (inv_ne_zero (pow_ne_zero N hWitness))
    have hFun : (fun l => eval y (f l)) = (v ^ N)⁻¹ • fun l => eval x (bind₁ w' (f l)) := by
      funext l
      simp only [hRealization, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ (pow_ne_zero N hWitness)]
    rw [← hqp, hFun]
    exact hq'

end ArithmeticResults.LogCotangent2
