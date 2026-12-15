/- Reading edition
Lifts polynomial coefficients with separate degree and weight bounds and constructs
filtered chart trees by base change to transfer Witt reductions to weighted chart
reductions.
-/

module
public import P.Arithmetic.W.WittReductionCases

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.Approximation3.ReductionTransfer
open ArithmeticCore.UniformSelection.Approximation3
open MvPolynomial WittAuxiliary AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.UniformSelection.AuxVar
open scoped TensorProduct

section weights
variable {σ τ R : Type} [CommRing R]

theorem weight_map_domain8 (w : τ → ℕ) (f : σ → τ) (a : σ →₀ ℕ) :
    Finsupp.weight w (Finsupp.mapDomain f a) = Finsupp.weight (w ∘ f) a := by
  simp only [Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index (h := fun i c => c • w i) (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
  rfl

theorem weighted_degree_bound_monomial {w : σ → ℕ} {N : ℕ} {a : σ →₀ ℕ} (h : Finsupp.weight w a ≤ N) (c : R) :
    WeightedDegeneration w N (monomial a c) := fun b hb => by
  classical
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  exact h

theorem weighted_degree_bound_rename {w : τ → ℕ} (f : σ → τ) {N : ℕ} {P : MvPolynomial σ R} (h : WeightedDegeneration (w ∘ f) N P) :
    WeightedDegeneration w N (rename f P) := by
  rw [P.as_sum, map_sum]
  refine WeightedDegeneration.sum2 fun b hb => ?_
  rw [rename_monomial]
  exact weighted_degree_bound_monomial (by rw [weight_map_domain8]; exact h b hb) _

theorem weight_bound_zero_weights (P : MvPolynomial σ R) : WeightedDegeneration (0 : σ → ℕ) 0 P := fun a _ => by
  simp [Finsupp.weight_apply]

theorem unit_weight_bound_of_total_degree_le {D : ℕ} {P : MvPolynomial σ R} (h : P.totalDegree ≤ D) :
    WeightedDegeneration (1 : σ → ℕ) D P := fun b hb => by
  have := (le_totalDegree hb).trans h
  simpa [Finsupp.weight_apply] using this
theorem total_degree_map_le19 {S : Type} [CommRing S] (f : R →+* S) (P : MvPolynomial σ R) :
    (P.map f).totalDegree ≤ P.totalDegree := Finset.sup_mono (support_map_subset f P)

end weights

section lift
variable {K : Type} [Field K] {R G τ : Type} [CommRing R] [Algebra K R]

theorem exists_lift_with_separate_bounds (gen : G → R) (D κ : ℕ) (w : τ → ℕ) (poly10 : MvPolynomial τ R)
    (hc : ∀ a, poly10.coeff a ∈ (restrictTotalDegree G K D).map (aeval gen).toLinearMap) (hw : WeightedDegeneration w κ poly10) :
    ∃ R' : MvPolynomial (G ⊕ τ) K, WeightedDegeneration (Sum.elim 1 0) D R' ∧ WeightedDegeneration (Sum.elim 0 w) κ R' ∧
      ∀ (A : Type) [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (y : τ → A),
        aeval (Sum.elim (fun x => f (gen x)) y) R' = eval₂ f.toRingHom y poly10 := by
  choose L hL hMain3 using fun a => Submodule.mem_map.1 (hc a)
  refine ⟨∑ a ∈ poly10.support, rename Sum.inl (L a) * rename Sum.inr (monomial a 1), ?_, ?_, ?_⟩
  · refine WeightedDegeneration.sum2 fun a _ => ?_
    have h1 : WeightedDegeneration (Sum.elim (1 : G → ℕ) (0 : τ → ℕ) ∘ Sum.inl) D (L a) := by
      rw [Sum.elim_comp_inl]
      exact unit_weight_bound_of_total_degree_le ((mem_restrictTotalDegree _ _ _).1 (hL a))
    have h2 : WeightedDegeneration (Sum.elim (1 : G → ℕ) (0 : τ → ℕ) ∘ Sum.inr) 0 (monomial a (1 : K)) := by
      rw [Sum.elim_comp_inr]
      exact weight_bound_zero_weights _
    simpa using (weighted_degree_bound_rename Sum.inl h1).mul (weighted_degree_bound_rename Sum.inr h2)
  · refine WeightedDegeneration.sum2 fun a ha => ?_
    have h1 : WeightedDegeneration (Sum.elim (0 : G → ℕ) w ∘ Sum.inl) 0 (L a) := by
      rw [Sum.elim_comp_inl]
      exact weight_bound_zero_weights _
    have h2 : WeightedDegeneration (Sum.elim (0 : G → ℕ) w ∘ Sum.inr) κ (monomial a (1 : K)) := by
      rw [Sum.elim_comp_inr]
      exact weighted_degree_bound_monomial (hw a ha) _
    simpa using (weighted_degree_bound_rename Sum.inl h1).mul (weighted_degree_bound_rename Sum.inr h2)
  · intro A _ _ f y
    rw [eval₂_eq, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, aeval_rename, aeval_rename, Sum.elim_comp_inl, Sum.elim_comp_inr, aeval_monomial, map_one,
      one_mul, ← comp_aeval_apply, ← hMain3 a]
    rfl
end lift

section level
variable {p : ℕ} [Fact p.Prime]

theorem truncate_out_eq {S : Type} [CommRing S] {n : ℕ} (x : TruncatedWittVector p n S) :
    WittVector.truncate n x.out = x :=
  TruncatedWittVector.truncateFun_out x

theorem out_coeff_zero {S : Type} [CommRing S] {m : ℕ} (x : TruncatedWittVector p (m + 1) S) :
    x.out.coeff 0 = x.coeff 0 := by
  simpa using TruncatedWittVector.coeff_out x 0

theorem truncate_coeff_zero {S : Type} [CommRing S] {m : ℕ} (x : WittVector p S) :
    (WittVector.truncate (m + 1) x).coeff 0 = x.coeff 0 := by
  rw [WittVector.coeff_truncate]
  rfl

variable (p) in
def truncatedWittCoeffZeroHom (S : Type) [CommRing S] (m : ℕ) : TruncatedWittVector p (m + 1) S →+* S where
  toFun x := x.coeff 0
  map_one' := by
    rw [← map_one (WittVector.truncate (p := p) (R := S) (m + 1)), truncate_coeff_zero, WittVector.one_coeff_zero]
  map_mul' x y := by
    obtain ⟨a, rfl⟩ := WittVector.truncate_surjective (p := p) (R := S) (m + 1) x
    obtain ⟨b, rfl⟩ := WittVector.truncate_surjective (p := p) (R := S) (m + 1) y
    rw [← map_mul, truncate_coeff_zero, truncate_coeff_zero, truncate_coeff_zero, WittVector.mul_coeff_zero]
  map_zero' := TruncatedWittVector.coeff_zero p (m + 1) S 0
  map_add' x y := by
    obtain ⟨a, rfl⟩ := WittVector.truncate_surjective (p := p) (R := S) (m + 1) x
    obtain ⟨b, rfl⟩ := WittVector.truncate_surjective (p := p) (R := S) (m + 1) y
    rw [← map_add, truncate_coeff_zero, truncate_coeff_zero, truncate_coeff_zero, WittVector.add_coeff_zero]
end level

section frames
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
variable {Λ 𝒜 G B : Type} [CommRing Λ] [CommRing 𝒜] [Algebra Λ 𝒜] [Algebra Λ K] {s g ρ : ℕ}

variable (K) in
abbrev baseChangeInclusion2 : 𝒜 →ₐ[Λ] K ⊗[Λ] 𝒜 := Algebra.TensorProduct.includeRight

theorem eval_map_eq_include_right_aeval {ν : Type} (y : ν → 𝒜) (P : MvPolynomial ν Λ) :
    eval₂ ((algebraMap K (K ⊗[Λ] 𝒜)).comp (algebraMap Λ K)) (fun i => baseChangeInclusion2 (Λ := Λ) K (y i)) P = baseChangeInclusion2 K (aeval y P) := by
  rw [comp_aeval_apply, aeval_def]
  congr 1

theorem aeval_map_eq_include_right_aeval {ν : Type} (y : ν → 𝒜) (P : MvPolynomial ν Λ) :
    aeval (fun i => baseChangeInclusion2 (Λ := Λ) K (y i)) (P.map (algebraMap Λ K)) = baseChangeInclusion2 K (aeval y P) := by
  rw [aeval_def, eval₂_map, eval_map_eq_include_right_aeval]

theorem witt_eval_map_eq_include_right_aeval (σ : Λ →+* WittVector p K) (hσ : ∀ c, algebraMap Λ K c = (σ c).coeff 0) {ν : Type}
    (y : ν → 𝒜) (P : MvPolynomial ν Λ) :
    evalConstantCoeff2 p K (fun i => baseChangeInclusion2 (Λ := Λ) K (y i)) (P.map σ) = baseChangeInclusion2 K (aeval y P) := by
  rw [evalConstantCoeff2, eval₂_map, ← eval_map_eq_include_right_aeval]
  congr 1
  exact RingHom.ext fun c => by
    show algebraMap K (K ⊗[Λ] 𝒜) ((σ c).coeff 0) = algebraMap K (K ⊗[Λ] 𝒜) (algebraMap Λ K c)
    rw [hσ]

theorem chart_inputs_eq_include_right (M : ChartTree Λ 𝒜 s g ρ G B) (β : B) :
    (fun o : Option (Fin s) => o.elim (baseChangeInclusion2 (Λ := Λ) K (M.gen (M.fr (M.par β) (M.pos β))))
      fun i => baseChangeInclusion2 (Λ := Λ) K (M.gen (M.fr β i))) =
      fun o => baseChangeInclusion2 (Λ := Λ) K (M.gen (o.elim (M.fr (M.par β) (M.pos β)) (M.fr β))) := by
  funext o
  cases o <;> rfl

def baseChangedChartTree (M : ChartTree Λ 𝒜 s g ρ G B) (σ : Λ →+* WittVector p K) (hσ : ∀ c, algebraMap Λ K c = (σ c).coeff 0)
    {H : ℕ} (Φ : filtrationScore K (K ⊗[Λ] 𝒜) s H) (hgen : ∀ x, baseChangeInclusion2 K (M.gen x) ∈ Φ.F 1) : FilteredChartTree p K Φ g B where
  ξ β i := baseChangeInclusion2 K (M.gen (M.fr β i))
  compositeMap β i := baseChangeInclusion2 K (M.gen (M.fr' β i))
  inv β i := ⟨by rw [← map_mul, M.inv, map_one], hgen _, hgen _⟩
  root := M.root
  par := M.par
  rk := M.rk
  rank_le_s := M.rank_le_s
  base_eq := M.base_eq
  pos := M.pos
  E β h :=
    { i₀ := M.pos β
      P := (M.P β).map σ
      u := baseChangeInclusion2 K (M.gen (M.u β))
      u' := baseChangeInclusion2 K (M.gen (M.u' β))
      deg := (total_degree_map_le19 _ _).trans_lt (M.deg β)
      mem := ⟨hgen _, fun _ => hgen _, hgen _, hgen _⟩
      zero := by rw [chart_inputs_eq_include_right, witt_eval_map_eq_include_right_aeval σ hσ, (M.rel β h).1, map_zero]
      hu := by rw [chart_inputs_eq_include_right, pderiv_map, witt_eval_map_eq_include_right_aeval σ hσ, ← map_mul, (M.rel β h).2.1, map_one]
      hu' := by rw [chart_inputs_eq_include_right, pderiv_map, witt_eval_map_eq_include_right_aeval σ hσ, ← map_mul, (M.rel β h).2.2, map_one] }
  step β h := ⟨(M.step β h).1, rfl, fun i hi => by simp only [(M.step β h).2 i hi]⟩
  jac β := baseChangeInclusion2 K (M.jac β)
  hJacRoot := by rw [M.hJacRoot, map_one]
  jacStep β h := by
    have key : M.jac β = M.jac (M.par β) * -(M.gen (M.u β) *
        aeval (fun o : Option (Fin s) => M.gen (o.elim (M.fr (M.par β) (M.pos β)) (M.fr β)))
          (pderiv (some (M.pos β)) (M.P β))) := by
      linear_combination (-M.jac β) * (M.rel β h).2.2 +
        aeval (fun o : Option (Fin s) => M.gen (o.elim (M.fr (M.par β) (M.pos β)) (M.fr β)))
          (pderiv (some (M.pos β)) (M.P β)) * M.jacStep β h
    show baseChangeInclusion2 K (M.jac β) = baseChangeInclusion2 K (M.jac (M.par β)) * -(baseChangeInclusion2 K (M.gen (M.u β)) *
      evalConstantCoeff2 p K (fun o : Option (Fin s) => o.elim (baseChangeInclusion2 K (M.gen (M.fr (M.par β) (M.pos β))))
        fun i => baseChangeInclusion2 K (M.gen (M.fr β i))) (pderiv (some (M.pos β)) ((M.P β).map σ)))
    rw [chart_inputs_eq_include_right, pderiv_map, witt_eval_map_eq_include_right_aeval σ hσ, key, map_mul, map_neg, map_mul]

theorem lift_equiv_include_right (S : Type) [CommRing S] [Algebra K S] [Algebra Λ S] [IsScalarTower Λ K S]
    (φ : 𝒜 →ₐ[Λ] S) (a : 𝒜) : AlgHom.liftEquiv Λ K 𝒜 S φ (baseChangeInclusion2 K a) = φ a := by
  show AlgHom.liftEquiv Λ K 𝒜 S φ ((1 : K) ⊗ₜ[Λ] a) = φ a
  rw [AlgHom.liftEquiv_tmul, one_smul]

def constantCoeffAlgHom (σ : Λ →+* WittVector p K) (hσ : ∀ c, algebraMap Λ K c = (σ c).coeff 0) (S : Type)
    [CommRing S] [Algebra K S] [Algebra Λ S] [IsScalarTower Λ K S] (m : ℕ)
    (χ : 𝒜 →+* TruncatedWittVector p (m + 1) S)
    (hχ : ∀ c, χ (algebraMap Λ 𝒜 c) = WittVector.truncate (m + 1) (WittVector.map (algebraMap K S) (σ c))) :
    𝒜 →ₐ[Λ] S :=
  { (truncatedWittCoeffZeroHom p S m).comp χ with
    commutes' := fun c => by
      show truncatedWittCoeffZeroHom p S m (χ (algebraMap Λ 𝒜 c)) = algebraMap Λ S c
      rw [hχ, IsScalarTower.algebraMap_apply Λ K S, hσ]
      exact (truncate_coeff_zero _).trans (WittVector.map_coeff _ _ _) }

def chartReductionTransfer (M : ChartTree Λ 𝒜 s g ρ G B) (σ : Λ →+* WittVector p K) (hσ : ∀ c, algebraMap Λ K c = (σ c).coeff 0)
    {H : ℕ} (Φ : filtrationScore K (K ⊗[Λ] 𝒜) s H) (hgen : ∀ x, baseChangeInclusion2 K (M.gen x) ∈ Φ.F 1) (m : ℕ) (S : Type) [CommRing S]
    [Algebra K S] [Algebra Λ S] [IsScalarTower Λ K S] (χ : 𝒜 →+* TruncatedWittVector p (m + 1) S)
    (hχ : ∀ c, χ (algebraMap Λ 𝒜 c) = WittVector.truncate (m + 1) (WittVector.map (algebraMap K S) (σ c))) :
    (baseChangedChartTree M σ hσ Φ hgen).CoordinateFamily p K m S where
  f := AlgHom.liftEquiv Λ K 𝒜 S (constantCoeffAlgHom σ hσ S m χ hχ)
  x β i := (χ (M.gen (M.fr β i))).out
  level2 β i := by
    rw [out_coeff_zero]
    exact (lift_equiv_include_right (K := K) S (constantCoeffAlgHom σ hσ S m χ hχ) (M.gen (M.fr β i))).symm
  target_matches β hβ i hi j _ := by
    show (χ (M.gen (M.fr (M.par β) i))).out.coeff j = (χ (M.gen (M.fr β i))).out.coeff j
    rw [(M.step β hβ).2 i hi]
  rel β h j hj := by
    have h2 : (⇑(WittVector.truncate (m + 1)) ∘ fun o : Option (Fin s) =>
        o.elim ((χ (M.gen (M.fr (M.par β) (M.pos β)))).out) fun i => (χ (M.gen (M.fr β i))).out) =
        ⇑χ ∘ fun o => M.gen (o.elim (M.fr (M.par β) (M.pos β)) (M.fr β)) := by
      funext o
      cases o <;> exact truncate_out_eq _
    have h1 : (WittVector.truncate (m + 1)).comp ((WittAuxiliary.constantLift p K S).comp σ) = χ.comp (algebraMap Λ 𝒜) :=
      RingHom.ext fun c => (hχ c).symm
    have ht : WittVector.truncate (m + 1) (evalWittPolynomial2 p K (fun o : Option (Fin s) =>
        o.elim ((χ (M.gen (M.fr (M.par β) (M.pos β)))).out) fun i => (χ (M.gen (M.fr β i))).out)
        ((M.P β).map σ)) = 0 := by
      rw [evalWittPolynomial2, eval₂_map, eval₂_comp_left, h1, h2, ← eval₂_comp_left, ← aeval_def, (M.rel β h).1, map_zero]
    have := congrArg (TruncatedWittVector.coeff ⟨j, Nat.lt_succ_of_le hj⟩) ht
    rw [WittVector.coeff_truncate, TruncatedWittVector.coeff_zero] at this
    exact this

theorem weighted_reduction_of_witt_reduction (M : ChartTree Λ 𝒜 s g ρ G B) (σ : Λ →+* WittVector p K)
    (hσ : ∀ c, algebraMap Λ K c = (σ c).coeff 0) {H : ℕ} (Φ : filtrationScore K (K ⊗[Λ] 𝒜) s H)
    (hΦ : ∀ D, Φ.F D = (restrictTotalDegree G K D).map (aeval fun x => baseChangeInclusion2 K (M.gen x)).toLinearMap)
    (hgen : ∀ x, baseChangeInclusion2 K (M.gen x) ∈ Φ.F 1) {l m D κ κ' : ℕ} (Q : CoordPolynomial K fun _ : Fin s => m + 1)
    (q : ChartPolynomial (K ⊗[Λ] 𝒜) s m) (β : B) {e : Fin s → ℤ} {ε N : ℕ}
    (hQ : ∀ (A : Type) [CommRing A] [Algebra K A] (z : (baseChangedChartTree M σ hσ Φ hgen).CoordinateFamily p K m A),
      AuxiliaryTheory.CoordinateModels.WittPolynomials.ev K _ (z.x (baseChangedChartTree M σ hσ Φ hgen).root) Q =
        z.f ((baseChangedChartTree M σ hσ Φ hgen).jac β * ∏ i, (baseChangedChartTree M σ hσ Φ hgen).ξ β i) ^ (l * p ^ m) *
          eval₂ z.f.toRingHom (fun v => (z.x β v.1).coeff (v.2 + 1) *
            z.f ((baseChangedChartTree M σ hσ Φ hgen).compositeMap β v.1) ^ p ^ (v.2 + 1 : ℕ)) q)
    (hCF : HasWittReduction p K (Φ.F D) κ q e ε N) (hκ : κ ≤ κ') : M.HasWeightedReduction p K σ l m D κ' Q β e ε N := by
  obtain ⟨poly10, hWeighted2, hRAux5, hCF4⟩ := hCF
  obtain ⟨R', hRMem5, hRBound13, hRSpec2⟩ := exists_lift_with_separate_bounds (fun x => baseChangeInclusion2 K (M.gen x)) D κ (wittReductionWeight p) poly10
    (fun a => hΦ D ▸ hWeighted2 a) hRAux5
  refine ⟨R', hRMem5, hRBound13.mono hκ, ?_⟩
  intro S _ _ χ u u' t hχ hu ht hx
  letI : Algebra Λ S := ((algebraMap K S).comp (algebraMap Λ K)).toAlgebra
  haveI : IsScalarTower Λ K S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let z := chartReductionTransfer M σ hσ Φ hgen m S χ hχ
  have hf : ∀ a, z.f (baseChangeInclusion2 K a) = (χ a).coeff 0 := fun a =>
    lift_equiv_include_right (K := K) S (constantCoeffAlgHom σ hσ S m χ hχ) a
  have hinv : ∀ i, ((χ (M.gen (M.fr β i))).out).coeff 0 * z.f (baseChangeInclusion2 K (M.gen (M.fr' β i))) = 1 := fun i => by
    rw [out_coeff_zero, hf]
    show truncatedWittCoeffZeroHom p S m (χ _) * truncatedWittCoeffZeroHom p S m (χ _) = 1
    rw [← map_mul, ← map_mul, M.inv, map_one, map_one]
  have hxj : ∀ i, ∀ j ≤ m, ((χ (M.gen (M.fr β i))).out * u ^ (-e i).toNat).coeff j =
      (u ^ (e i).toNat * u' i).coeff j := fun i j hj => by
    have h := congrArg (TruncatedWittVector.coeff ⟨j, Nat.lt_succ_of_le hj⟩)
      (show WittVector.truncate (m + 1) ((χ (M.gen (M.fr β i))).out * u ^ (-e i).toNat) =
        WittVector.truncate (m + 1) (u ^ (e i).toNat * u' i) by rw [map_mul, map_pow, truncate_out_eq, hx i])
    rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at h
  have hRecover := hCF4 S z.f (fun i => (χ (M.gen (M.fr β i))).out) u' u
    (fun i => z.f (baseChangeInclusion2 K (M.gen (M.fr' β i)))) t hinv hu ht hxj
  have hNormMul : z.f ((baseChangedChartTree M σ hσ Φ hgen).jac β * ∏ i, (baseChangedChartTree M σ hσ Φ hgen).ξ β i) = (χ (M.squareInterp β)).coeff 0 := by
    rw [← hf]
    show z.f (baseChangeInclusion2 K (M.jac β) * ∏ i, baseChangeInclusion2 K (M.gen (M.fr β i))) = z.f (baseChangeInclusion2 K (M.jac β * ∏ i, M.gen (M.fr β i)))
    rw [map_mul (baseChangeInclusion2 K), map_prod]
  have hZero2 : AuxiliaryTheory.CoordinateModels.WittPolynomials.ev K _ (fun i => (χ (M.gen (M.fr M.root i))).out) Q =
      (χ (M.squareInterp β)).coeff 0 ^ (l * p ^ m) * eval₂ z.f.toRingHom (fun v => ((χ (M.gen (M.fr β v.1))).out).coeff (v.2 + 1) *
        z.f (baseChangeInclusion2 K (M.gen (M.fr' β v.1))) ^ p ^ (v.2 + 1 : ℕ)) q := by
    rw [← hNormMul]
    exact hQ S z
  have hG : (fun a => (χ (M.gen a)).coeff 0) = fun a => z.f (baseChangeInclusion2 K (M.gen a)) := funext fun a => (hf _).symm
  rw [hZero2, hG, hRSpec2 S z.f (wittVarEval p u u' t), ← hRecover]
  ring

end frames

theorem _root_.ArithmeticCore.UniformSelection.Approximation3.auxiliary_from_reductions : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], ChartReductionOfAuxiliaryBounds p K := by
  intro p _ K _ _ hAuxiliaryPolynomials hInitialColumn hFEstimate hConstruction2 hExistsPhi2 Λ 𝒜 G B _ _ _ _ _ s g ρ l c' M σ hs hl hc'
  letI : Algebra Λ K := ((WittVector.constantCoeff (p := p) (R := K)).comp σ).toAlgebra
  have hσ : ∀ c, algebraMap Λ K c = (σ c).coeff 0 := fun _ => rfl
  have hg : 0 < g := Nat.lt_of_le_of_lt (Nat.zero_le _) (M.deg M.root)
  obtain ⟨Φ, hΦ⟩ := hExistsPhi2 s g ρ (K ⊗[Λ] 𝒜) G (fun i => baseChangeInclusion2 K (M.gen (M.fr M.root i))) (fun x => baseChangeInclusion2 K (M.gen x))
    (M.δ.map (algebraMap Λ K)) (fun a => baseChangeInclusion2 K (M.ω a)) (by rw [M.atZero, map_one])
    (by rw [aeval_map_eq_include_right_aeval]; exact M.bounds8.1.map _)
    ((total_degree_map_le19 _ _).trans M.bounds8.2) hg (fun x a => by
      obtain ⟨μ, hμ, heq⟩ := M.table x a
      refine ⟨fun b => (μ b).map (algebraMap Λ K),
        fun b => (total_degree_map_le19 _ _).trans (hμ b), ?_⟩
      simp only [aeval_map_eq_include_right_aeval]
      rw [← map_mul, ← map_mul, heq, map_sum]
      simp only [map_mul])
  have hgen : ∀ x, baseChangeInclusion2 K (M.gen x) ∈ Φ.F 1 := fun x => by
    rw [hΦ]
    exact ⟨X x, (mem_restrictTotalDegree _ _ _).2 (by rw [totalDegree_X]), by simp⟩
  obtain ⟨Q, q, hQNonneg, hDegBound2, hq, hRealization⟩ := hAuxiliaryPolynomials s g ((ρ + 1) * g ^ s) l c' B (K ⊗[Λ] 𝒜) Φ (baseChangedChartTree M σ hσ Φ hgen) hs hg
    (by positivity) hl hc'
  refine ⟨Q, hQNonneg, hDegBound2, fun β => ?_⟩
  obtain ⟨hqc, hqW, hHeightLe2_2⟩ := hq β
  have hDerivAux5 := fun (A : Type) [CommRing A] [Algebra K A] (z : (baseChangedChartTree M σ hσ Φ hgen).CoordinateFamily p K (2 ^ l) A) => hRealization A z β
  refine ⟨weighted_reduction_of_witt_reduction M σ hσ Φ hΦ hgen Q (q β) β hDerivAux5 (hInitialColumn _ s _ _ _ (q β) hqc hqW) ?_,
    fun e he => ?_, fun e => weighted_reduction_of_witt_reduction M σ hσ Φ hΦ hgen Q (q β) β hDerivAux5
      (hConstruction2 _ s _ _ _ (q β) hqc hqW e) ?_⟩
  · nlinarith [Nat.zero_le ((2 ^ l * s * (l + 4 * c') + 4 * c') * p ^ 2 ^ l)]
  · obtain ⟨i₀, hi₀⟩ := he
    have h := hFEstimate _ s _ _ _ (q β) hqc hqW e i₀ _ hi₀ (hHeightLe2_2 e i₀)
    have hMin2 : ∀ a b c : ℕ, min (a * c) (b * c) = min a b * c := fun a b c => by
      rcases le_total a b with hab | hab
      · rw [min_eq_left hab, min_eq_left (Nat.mul_le_mul_right c hab)]
      · rw [min_eq_right hab, min_eq_right (Nat.mul_le_mul_right c hab)]
    rw [hMin2] at h
    exact weighted_reduction_of_witt_reduction M σ hσ Φ hΦ hgen Q (q β) β hDerivAux5 h (le_of_eq (by ring))
  · nlinarith [Nat.zero_le ((2 ^ l * s * (l + 4 * c') + 4 * c') * p ^ 2 ^ l)]

end ArithmeticCore.UniformSelection.Approximation3.ReductionTransfer
