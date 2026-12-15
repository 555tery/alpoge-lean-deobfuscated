/- Reading edition
Establishes triangle, lattice-operation, and coprime-sum gap inequalities for log-weighted
prime-factor relative sums in terms of prime-reduction defects, then passes them to
normalized ultralimits along sequences of submodules.
-/

module

public import P.Auxiliary.C.ComparableStepsAndDegreeSupermodularity
import P.Auxiliary.C.ConeLimitPairingBasics
import P.Auxiliary.P.PrimeLocalShiftedRelationBounds

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm
open MetricCone ValuedLattice

namespace FinitePlace2
variable {R : GrowthScale} {S : FinitePlace2 R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.SubmoduleSequence}
variable {u : ℕ → ℕ} {g : ℝ}

section Index
variable {m : ℕ} {φ : ℝ} {U U' targetSteps : S.A.M.Sub Unit}

private theorem log_mul_eq_sum_primeFactors (m : ℕ) (φ r : ℝ) :
    Real.log m * φ * r = ∑ ℓ ∈ supportFunction m, Real.log ℓ * (φ * m.factorization ℓ * r) := by
  have e := Finset.sum_subtype_of_mem (s := m.primeFactors) (fun p : ℕ => Real.log p * (φ * m.factorization p * r))
    (p := Nat.Prime) fun p hp => Nat.prime_of_mem_primeFactors hp
  refine Eq.trans ?_ e.symm
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ => by ring

private theorem sum_log_mul_le_sum_log_mul {s : Finset Nat.Primes} {f f' : Nat.Primes → ℝ} (h : ∀ ℓ, f ℓ ≤ f' ℓ) :
    ∑ ℓ ∈ s, Real.log ℓ * f ℓ ≤ ∑ ℓ ∈ s, Real.log ℓ * f' ℓ :=
  Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (h ℓ) (Real.log_natCast_nonneg _)

private theorem mul_factorization_nonneg (hφ : 0 ≤ φ) (ℓ : Nat.Primes) : 0 ≤ φ * m.factorization ℓ :=
  mul_nonneg hφ (Nat.cast_nonneg _)

theorem localRelSum_nonneg : 0 ≤ S.weightedShiftedRelation m φ U U' :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg

theorem localRelSum_le_log_mul_rel (hφ : 0 ≤ φ) : S.weightedShiftedRelation m φ U U' ≤ Real.log m * φ * rel U U' := by
  rw [log_mul_eq_sum_primeFactors]
  exact sum_log_mul_le_sum_log_mul fun ℓ => LocalRelations.localShiftedRel_le_mul_rel ℓ (mul_factorization_nonneg hφ ℓ) U U'

theorem localRelSum_triangle (hφ : 0 ≤ φ) : S.weightedShiftedRelation m φ U targetSteps ≤
    S.weightedShiftedRelation m φ U U' + S.weightedShiftedRelation m φ U' targetSteps := by
  simp only [weightedShiftedRelation, ← Finset.sum_add_distrib, ← mul_add]
  exact sum_log_mul_le_sum_log_mul fun ℓ => LocalRelations.localShiftedRel_triangle ℓ (mul_factorization_nonneg hφ ℓ) U U' targetSteps

theorem localRelSum_sup_left_le (hφ : 0 ≤ φ) (h : S.A.Generated U) (h' : S.A.Generated U') :
    S.weightedShiftedRelation m φ (U ⊔ U') targetSteps ≤
    S.weightedShiftedRelation m φ U targetSteps + S.weightedShiftedRelation m φ U' targetSteps + ∑ ℓ ∈ supportFunction m,
        Real.log ℓ * S.A.localJoinDefect ℓ U U' := by
  simp only [weightedShiftedRelation, ← Finset.sum_add_distrib, ← mul_add]
  exact sum_log_mul_le_sum_log_mul fun ℓ => LocalRelations.localShiftedRel_sup_le ℓ S.d (mul_factorization_nonneg hφ ℓ) h h' targetSteps

theorem localRelSum_inf_right_le (hφ : 0 ≤ φ) (h : S.A.Generated U) (h' : S.A.Generated U') :
    S.weightedShiftedRelation m φ targetSteps (U ⊓ U') ≤
    S.weightedShiftedRelation m φ targetSteps U + S.weightedShiftedRelation m φ targetSteps U' + ∑ ℓ ∈ supportFunction m,
        Real.log ℓ * S.A.localJoinDefect ℓ U U' := by
  simp only [weightedShiftedRelation, ← Finset.sum_add_distrib, ← mul_add]
  exact sum_log_mul_le_sum_log_mul fun ℓ => LocalRelations.localShiftedRel_inf_right_le ℓ S.d
      (mul_factorization_nonneg hφ ℓ) h h' targetSteps

theorem log_mul_rel_sub_localRelSum_le (hφ : 0 ≤ φ) (h : S.A.Generated U) (h' : S.A.Generated U') :
    Real.log m * φ * rel U U' - S.weightedShiftedRelation m φ U U' ≤ ∑ ℓ ∈ supportFunction m,
        Real.log ℓ * S.A.localJoinDefect ℓ U U' := by
  rw [sub_le_iff_le_add', log_mul_eq_sum_primeFactors]
  simp only [weightedShiftedRelation, ← Finset.sum_add_distrib, ← mul_add]
  exact sum_log_mul_le_sum_log_mul fun ℓ => LocalRelations.mul_rel_le_localShiftedRel_add_defect ℓ S.d
      (mul_factorization_nonneg hφ ℓ) h h'

private theorem log_mul_defect_nonneg (ℓ : Nat.Primes) : 0 ≤ Real.log ℓ * S.A.localJoinDefect ℓ U U' :=
  mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg

theorem sum_log_mul_defect_le_tsum (h : S.A.Generated U) (h' : S.A.Generated U') (s : Finset Nat.Primes) :
    ∑ ℓ ∈ s, Real.log ℓ * S.A.localJoinDefect ℓ U U' ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * S.A.localJoinDefect ℓ U U' :=
  (LocalRelations.summable_log_mul_join_defect S.d h h').sum_le_tsum s fun ℓ _ => log_mul_defect_nonneg ℓ

private theorem sum_coprime_gap_le_tsum_defect (h : S.A.Generated U) (h' : S.A.Generated U') {ι : Type}
    [Fintype ι] {m : ι → ℕ} {φ : ι → ℝ}
    (hφ : ∀ f, 0 ≤ φ f) (hm : Pairwise fun f f' => Nat.Coprime (m f) (m f')) :
    ∑ f, (Real.log (m f) * φ f * rel U U' - S.weightedShiftedRelation (m f) (φ f) U U') ≤
      ∑' ℓ : Nat.Primes, Real.log ℓ * S.A.localJoinDefect ℓ U U' := by
  classical
  have hDisjoint : Set.PairwiseDisjoint (↑(Finset.univ : Finset ι)) fun f => supportFunction (m f) := fun f _ f' _ ne =>
    Finset.disjoint_left.2 fun ℓ hℓ hlInSecond => Finset.disjoint_left.1 (hm ne).disjoint_primeFactors
      (Finset.mem_subtype.1 hℓ) (Finset.mem_subtype.1 hlInSecond)
  refine (Finset.sum_le_sum fun f _ => log_mul_rel_sub_localRelSum_le (hφ f) h h').trans ?_
  rw [← Finset.sum_biUnion hDisjoint]
  exact sum_log_mul_defect_le_tsum h h' _

end Index

private theorem eventually_lam_mul_J_pos : ∀ᶠ i in (R.U : Filter ℕ), 0 < (S.lam i : ℝ) * R.J i :=
  S.eventually_one_le_lam_and_J.mono fun _ h => mul_pos (zero_lt_one.trans_le h.1) (zero_lt_one.trans_le h.2)

private theorem mul_lam_nonneg (hg : 0 ≤ g) (i : ℕ) : 0 ≤ g * S.lam i := mul_nonneg hg (Nat.cast_nonneg _)

private theorem le_of_tendsto_div_lam_J {f f' : ℕ → ℝ} {a a' : ℝ}
    (h : Tendsto (fun i => f i / (S.lam i * R.J i)) (R.U : Filter ℕ) (𝓝 a))
    (h' : Tendsto (fun i => f' i / (S.lam i * R.J i)) (R.U : Filter ℕ) (𝓝 a'))
    (le : ∀ᶠ i in (R.U : Filter ℕ), f i ≤ f' i) : a ≤ a' :=
  le_of_tendsto_of_tendsto h h' <| by
    filter_upwards [le, S.eventually_lam_mul_J_pos] with i hi pos using div_le_div_of_nonneg_right hi pos.le

private theorem tendsto_log_mul_rel_div (hu : (Place2.fin u).withinBounds R) (g : ℝ) (T T' : S.SubmoduleSequence) :
    Tendsto (fun i => Real.log (u i) * (g * S.lam i) * rel (T i) (T' i) / (S.lam i * R.J i)) (R.U : Filter ℕ)
      (𝓝 ((Place2.fin u).depth R * g * rel (S.weightLevelSet T) (S.weightLevelSet T'))) := by
  refine ((hu.tendsto_log_div_J.mul_const g).mul (S.latticeUltralimit.tendsto_rel T T')).congr' ?_
  filter_upwards [S.eventually_one_le_lam_and_J] with i ⟨h₁, h₂⟩
  simp only [Place2.u]
  field_simp

theorem tendsto_localRelSum_div (hu : (Place2.fin u).withinBounds R) (hg : 0 ≤ g) (T T' : S.SubmoduleSequence) : Tendsto
    (fun i => S.weightedShiftedRelation (u i) (g * S.lam i) (T i) (T' i) / (S.lam i * R.J i)) (R.U : Filter ℕ)
        (𝓝 (S.residueCount u g T T')) := by
  refine tendsto_ultrafilterLimit_of_bounded R.U (C := (Place2.fin u).depth R * g * rel (S.weightLevelSet T) (S.weightLevelSet T') + 1) ?_
  filter_upwards [(tendsto_log_mul_rel_div hu g T T').eventually_le_const (lt_add_one _), S.eventually_lam_mul_J_pos] with i hi pos
  rw [abs_of_nonneg (div_nonneg localRelSum_nonneg pos.le)]
  exact (div_le_div_of_nonneg_right (localRelSum_le_log_mul_rel (mul_lam_nonneg hg i)) pos.le).trans hi

theorem stage_sequence_length_le (hu : (Place2.fin u).withinBounds R) (hg : 0 ≤ g) (T T' : S.SubmoduleSequence) :
    S.residueCount u g T T' ≤ (Place2.fin u).depth R * g * rel (S.weightLevelSet T) (S.weightLevelSet T') :=
  le_of_tendsto_div_lam_J (tendsto_localRelSum_div hu hg T T') (tendsto_log_mul_rel_div hu g T T') (.of_forall fun i =>
      localRelSum_le_log_mul_rel (mul_lam_nonneg hg i))

theorem limLocalRel_triangle (hu : (Place2.fin u).withinBounds R) (hg : 0 ≤ g) (T T' T'' : S.SubmoduleSequence) :
    S.residueCount u g T T'' ≤ S.residueCount u g T T' + S.residueCount u g T' T'' :=
  le_of_tendsto_div_lam_J (tendsto_localRelSum_div hu hg T T'')
    (((tendsto_localRelSum_div hu hg T T').add (tendsto_localRelSum_div hu hg T' T'')).congr fun _ => (add_div _ _ _).symm)
    (.of_forall fun i => localRelSum_triangle (mul_lam_nonneg hg i))

theorem limLocalRel_congr (hu : (Place2.fin u).withinBounds R) (hg : 0 ≤ g) {V V' : S.SubmoduleSequence} (e :
    S.weightLevelSet T = S.weightLevelSet V) (e' : S.weightLevelSet T' = S.weightLevelSet V') :
    S.residueCount u g T T' = S.residueCount u g V V' := by
  have key : ∀ {T T' V V' : S.SubmoduleSequence}, S.weightLevelSet T = S.weightLevelSet V → S.weightLevelSet T' =
      S.weightLevelSet V' → S.residueCount u g T T' ≤ S.residueCount u g V V' :=
    fun {T T' V V'} e e' => by
      have h₁ := stage_sequence_length_le hu hg T V
      have h₂ := stage_sequence_length_le hu hg V' T'
      rw [rel_eq_zero_of_le e.le, mul_zero] at h₁
      rw [rel_eq_zero_of_le e'.ge, mul_zero] at h₂
      linarith [limLocalRel_triangle hu hg T V T', limLocalRel_triangle hu hg V V' T']
  exact (key e e').antisymm (key e.symm e'.symm)

theorem AdmissibleSubspaceSequence.limLocalRel_sup_left_le (h : S.AdmissibleSubspaceSequence T) (h' :
    S.AdmissibleSubspaceSequence T') (hu : (Place2.fin u).withinBounds R) (hg : 0 ≤ g) (V : S.SubmoduleSequence) :
    S.residueCount u g (T ⊔ T') V ≤ S.residueCount u g T V + S.residueCount u g T' V + S.joinDefect T T' :=
  le_of_tendsto_div_lam_J (tendsto_localRelSum_div hu hg (T ⊔ T') V)
    ((((tendsto_localRelSum_div hu hg T V).add (tendsto_localRelSum_div hu hg T' V)).add
        (h.tendsto_normalized_join_defect h')).congr fun _ => by
      rw [← add_div, ← add_div])
    (.of_forall fun i => (localRelSum_sup_left_le (mul_lam_nonneg hg i) (h.word i) (h'.word i)).trans
      (add_le_add le_rfl (sum_log_mul_defect_le_tsum (h.word i) (h'.word i) _)))

theorem AdmissibleSubspaceSequence.limLocalRel_inf_right_le (h : S.AdmissibleSubspaceSequence T) (h' :
    S.AdmissibleSubspaceSequence T') (hu : (Place2.fin u).withinBounds R) (hg : 0 ≤ g) (V : S.SubmoduleSequence) :
    S.residueCount u g V (T ⊓ T') ≤ S.residueCount u g V T + S.residueCount u g V T' + S.joinDefect T T' :=
  le_of_tendsto_div_lam_J (tendsto_localRelSum_div hu hg V (T ⊓ T'))
    ((((tendsto_localRelSum_div hu hg V T).add (tendsto_localRelSum_div hu hg V T')).add
        (h.tendsto_normalized_join_defect h')).congr fun _ => by
      rw [← add_div, ← add_div])
    (.of_forall fun i => (localRelSum_inf_right_le (mul_lam_nonneg hg i) (h.word i) (h'.word i)).trans
      (add_le_add le_rfl (sum_log_mul_defect_le_tsum (h.word i) (h'.word i) _)))

theorem AdmissibleSubspaceSequence.sum_disjoint_limLocalRel_gap_le (h : S.AdmissibleSubspaceSequence T) (h' :
    S.AdmissibleSubspaceSequence T') {ι : Type} [Fintype ι] {u : ι → ℕ → ℕ} {g : ι → ℝ}
    (hu : ∀ f, (Place2.fin (u f)).withinBounds R ∧ 0 ≤ g f) (hd : Pairwise fun f f' => (Place2.fin (u f)).IsCoprime2 R (.fin (u f'))) :
    ∑ f, ((Place2.fin (u f)).depth R * g f * rel (S.weightLevelSet T) (S.weightLevelSet T') - S.residueCount (u f)
        (g f) T T') ≤ S.joinDefect T T' := by
  have coprime : ∀ᶠ i in (R.U : Filter ℕ), Pairwise fun f f' => Nat.Coprime (u f i) (u f' i) :=
    eventually_all.2 fun f => eventually_all.2 fun f' => eventually_all.2 fun ne => hd ne
  have lim := tendsto_finsetSum Finset.univ fun f _ =>
    (tendsto_log_mul_rel_div (hu f).1 (g f) T T').sub (tendsto_localRelSum_div (hu f).1 (hu f).2 T T')
  simp only [← sub_div, ← Finset.sum_div] at lim
  exact le_of_tendsto_div_lam_J lim (h.tendsto_normalized_join_defect h') (coprime.mono fun i hi =>
    sum_coprime_gap_le_tsum_defect (h.word i) (h'.word i) (fun f => mul_lam_nonneg (hu f).2 i) hi)

end FinitePlace2
end AuxiliaryTheory.EffectiveMixedShimuraModelForm
