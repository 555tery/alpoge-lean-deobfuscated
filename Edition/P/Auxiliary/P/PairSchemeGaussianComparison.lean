/- Reading edition
Combines disjoint copies, Gaussian hinge formulas and integral comparisons to establish
equality of the two scheme functionals on adapted pairs at nonnegative shifts.
-/

module

public import P.Auxiliary.F.FullLimitConstructionConditions
public import P.Auxiliary.G.GaussianTailsAndIntegralComparison
import P.Auxiliary.G.GaussianPairQuadrantMeasures

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.SchemeComparison
open MetricCone CompleteCATZeroSpace
set_option warn.classDefReducibility false

section AdmissiblePathPair
variable {N : Type} [SizedIndex N] {Q : PartitionPath N → Prop} {f : Functional N} {x x' : PartitionPath N}

theorem isStandard_pair (hx : Q x) (hx' : Q x') (ϑ : ℝ) : (Scheme2.pair2 x x' ϑ).IsStandard Q :=
  ⟨fun b => by cases b; exacts [hx, hx'], fun _ => ⟨true, fun _ => rfl⟩⟩

theorem pair_swap_neg_shift (h : BoxEstimates Q f) (hx : Q x) (hx' : Q x') (ϑ : ℝ) :
    f (Scheme2.pair2 x x' ϑ) = ϑ + f (Scheme2.pair2 x' x (-ϑ)) := by
  have le : ∀ {x x' : PartitionPath N}, Q x → Q x' → ∀ ϑ, f (Scheme2.pair2 x x' ϑ) ≤ ϑ + f (Scheme2.pair2 x' x (-ϑ)) :=
    fun {x x'} hx hx' ϑ => by
      have hRaise := isStandard_pair hx' hx (-ϑ)
      have raise := h.raise _ ϑ hRaise
      rw [Fintype.card_unit, Nat.cast_one, one_mul, add_comm] at raise
      rw [← raise]
      refine h.mono _ _ 1 1 (Matrix.of fun b b' => if b = b' then 0 else 1) ⟨hRaise.1, hRaise.2⟩ (isStandard_pair hx hx' ϑ)
        (Matrix.one_mul 1) (Matrix.one_mul 1) ?_ ?_
      · ext _ b
        rw [Matrix.one_mul, Matrix.mul_apply]
        cases b <;> simp [Scheme2.pair2, Scheme2.withShifts]
      · rintro (_ | _) (_ | _) <;> simp [Scheme2.pair2, Scheme2.withShifts]
  have back := le hx' hx (-ϑ)
  rw [neg_neg] at back
  linarith [le hx hx' ϑ]

variable (f x x') in
def importedHeightGapProof (ϑ : ℝ) : ℝ := (f (Scheme2.pair2 x x' ϑ) - ϑ) + (f (Scheme2.pair2 x' x ϑ) - ϑ)

theorem tailDiff_comm : importedHeightGapProof f x x' = importedHeightGapProof f x' x := funext fun _ => add_comm _ _

theorem tailDiff_move (h : BoxEstimates Q f) (hx : Q x) (hx' : Q x') {g : Equiv.Perm (Config N)} (hg : IsLocalRenaming g) :
    importedHeightGapProof f (x.move g) (x'.move g) = importedHeightGapProof f x x' := by
  have e : ∀ {x x' : PartitionPath N}, Q x → Q x' → ∀ ϑ, f (Scheme2.pair2 (x.move g) (x'.move g) ϑ) = f (Scheme2.pair2 x x' ϑ) :=
    fun hx hx' ϑ => by
      rw [← h.move _ g (isStandard_pair hx hx' ϑ) hg]
      simp only [Scheme2.pair2, Scheme2.mapPaths, apply_ite (PartitionPath.move g)]
  funext ϑ
  rw [importedHeightGapProof, e hx hx', e hx' hx, importedHeightGapProof]

theorem tail_diff_add (h : BoxEstimates Q f) (hx : Q x) (hx' : Q x') {I I' : Finset N} (hI : x.Adapted2 I) (hI' : x'.Adapted2 I)
    {w : PartitionPath N} (hw : Q w) (hw' : w.Adapted2 I') (hd : Disjoint I I') : importedHeightGapProof f (x.add w)
        (x'.add w) = importedHeightGapProof f x x' := by
  have e : ∀ {x x' : PartitionPath N}, Q x → Q x' → x.Adapted2 I → x'.Adapted2 I → ∀ ϑ,
      f (Scheme2.pair2 (x.add w) (x'.add w) ϑ) = f (Scheme2.pair2 x x' ϑ) := fun hx hx' hI hI' ϑ => by
    rw [← h.context _ I I' w (isStandard_pair hx hx' ϑ) (fun b => by cases b; exacts [hI, hI']) hw hw' hd]
    simp only [Scheme2.pair2, Scheme2.mapPaths, apply_ite fun y : PartitionPath N => y.add w]
  funext ϑ
  rw [importedHeightGapProof, e hx hx' hI hI', e hx' hx hI' hI, importedHeightGapProof]

variable [DecidableEq N]

theorem pairing_eq_of_comparable (R : Realization Q f) (h : BoxEstimates Q f) (hx : Q x) (hx' : Q x') {n n' : R.T.X} (hn : n.pt.1 = R.U x)
    (hn' : n'.pt.1 = R.U x') (ϑ : ℝ) : ImportedChain.shiftOverlap n n' ϑ = f (Scheme2.pair2 x x' ϑ) - ϑ := by
  have shift : (ShiftValuedLattice.shift ϑ n'.pt).1 = R.T.scale2 (-ϑ) n'.pt.1 := by
    rw [R.T.tensorPowEqShift, neg_neg]
    rfl
  have idx := Closed2.stepIndex_eq_volume_sub n.pt.2 (n.pt ⊓ ShiftValuedLattice.shift ϑ n'.pt).2
  rw [Closed2.stepIndex, Sublattice.coe_inf, R.T.rel_refl, R.T.rel_eq_zero_of_le inf_le_left, ENNReal.toReal_zero, sub_zero] at idx
  rw [← R.rel_U_level hx hx' h, ← hn, ← hn', ← shift, idx]
  rfl

theorem tailDiff_eq_add_shiftOverlap (R : Realization Q f) (h : BoxEstimates Q f) (hx : Q x) (hx' : Q x') {n n' :
    R.T.X} (hn : n.pt.1 = R.U x)
    (hn' : n'.pt.1 = R.U x') : importedHeightGapProof f x x' = fun ϑ => ImportedChain.shiftOverlap n n' ϑ +
        ImportedChain.shiftOverlap n' n ϑ :=
  funext fun ϑ => by rw [pairing_eq_of_comparable R h hx hx' hn hn', pairing_eq_of_comparable R h hx' hx hn' hn, importedHeightGapProof]
end AdmissiblePathPair

section AuxiliaryProperties
variable {L : Type*} [Lattice L] [ShiftValuedLattice L] (F G : ImportedChain L)
theorem shiftOverlap_nonneg (r : ℝ) : 0 ≤ ImportedChain.shiftOverlap F G r := ValuedLattice.rel_nonneg _ _
theorem shiftOverlap_antitone : Antitone (ImportedChain.shiftOverlap F G) := fun _ _ h =>
    ValuedLattice.rel_anti_right _ (G.monotone_shift_pt h)
theorem dist_sq_eq_integral_shiftOverlap2 : dist F G ^ 2 = 2 * ∫ r in Ioi (0 : ℝ), (ImportedChain.shiftOverlap F G r +
    ImportedChain.shiftOverlap G F r) :=
  Real.sq_sqrt (mul_nonneg zero_le_two (integral_nonneg fun r => add_nonneg (shiftOverlap_nonneg F G r) (shiftOverlap_nonneg G F r)))
end AuxiliaryProperties

section Cube
variable {q : ℕ} {I : Finset CoordSlot} {x : Bool → PartitionPath CoordSlot}

variable (x) in
def ResidueVector (A : Finset (Fin q)) (s : Fin q → Bool) : PartitionPath CoordSlot := PartitionPath.sum2 A fun i =>
    (x (s i)).copyFiltration i

variable (I) in
def flattenFinEquiv (A : Finset (Fin q)) : Finset CoordSlot := A.biUnion fun i => I.image (CoordSlot.copyIndex i)

private theorem disjoint_copyIndex_images {i j : Fin q} (h : i ≠ j) : Disjoint (I.image (CoordSlot.copyIndex i))
    (I.image (CoordSlot.copyIndex j)) := by
  simp only [Finset.disjoint_left, Finset.mem_image]
  rintro _ ⟨n, -, rfl⟩ ⟨n', -, e⟩
  exact h (Fin.ext (CoordSlot.copyIndex_inj e).1).symm

theorem disjoint_copyIndex_image_copyUnion {A : Finset (Fin q)} {i : Fin q} (h : i ∉ A) :
    Disjoint (I.image (CoordSlot.copyIndex i)) (flattenFinEquiv I A) :=
  (Finset.disjoint_biUnion_right _ _ _).2 fun _ hj => disjoint_copyIndex_images fun e => h (e ▸ hj)

theorem copySum_insert (A : Finset (Fin q)) (i : Fin q) (s : Fin q → Bool) :
    ResidueVector x (insert i A) s = ((x (s i)).copyFiltration i).add (ResidueVector x A s) := PartitionPath.sum_insert2 A i _

theorem copySum_update_of_notMem {A : Finset (Fin q)} {i : Fin q} (h : i ∉ A) (s : Fin q → Bool) (b : Bool) :
    ResidueVector x A (Function.update s i b) = ResidueVector x A s := by
  have e : ∀ t, ∀ j ∈ A, (x (Function.update s i b j)).copyFiltration j t = (x (s j)).copyFiltration j t := fun t j hj => by
    rw [Function.update_of_ne (ne_of_mem_of_not_mem hj h)]
  funext t
  simp only [ResidueVector, PartitionPath.sum2, Finset.sup_congr rfl (e t), Finset.inf_congr rfl (e t)]

variable (hx : ∀ b, (x b).Adapted2 I)
include hx

theorem copySum_adapted (A : Finset (Fin q)) (s : Fin q → Bool) : (ResidueVector x A s).Adapted2 (flattenFinEquiv I A) :=
  PartitionPath.supported_sum_of_pairwise_disjoint A _ _ (fun _ _ => (hx _).copyFiltration _) fun _ _ _ _ => disjoint_copyIndex_images

variable {f : Functional CoordSlot} (h : BoxEstimates PartitionPath.IsAdapted2 f)
include h

theorem tailDiff_copyFiltration (c : ℕ) (b : Bool) : importedHeightGapProof f ((x b).copyFiltration c)
    ((x !b).copyFiltration c) = importedHeightGapProof f (x true) (x false) := by
  obtain ⟨g, -, -, hg⟩ := exists_renaming_realizing_copy c I
  rw [hg _ (hx _), hg _ (hx _), tailDiff_move h ⟨I, hx _⟩ ⟨I, hx _⟩ g.2]
  cases b
  exacts [tailDiff_comm, rfl]

theorem tailDiff_copySum_flip (s : Fin q → Bool) (i : Fin q) :
    importedHeightGapProof f (ResidueVector x Finset.univ s) (ResidueVector x Finset.univ (Function.update s i !s i)) =
        importedHeightGapProof f (x true) (x false) := by
  have out := Finset.notMem_erase i Finset.univ
  rw [← Finset.insert_erase (Finset.mem_univ i), copySum_insert, copySum_insert, copySum_update_of_notMem out, Function.update_self,
    tail_diff_add h ⟨_, (hx _).copyFiltration _⟩ ⟨_, (hx _).copyFiltration _⟩ ((hx _).copyFiltration _)
        ((hx _).copyFiltration _) ⟨_, copySum_adapted hx _ s⟩
      (copySum_adapted hx _ s) (disjoint_copyIndex_image_copyUnion out), tailDiff_copyFiltration hx h]
end Cube

section Zero
variable (Z : Full2) {x x' : PartitionPath CoordSlot}

theorem J_pair_eq_add_gaussianHinge (hx : x.IsAdapted2) (hx' : x'.IsAdapted2) (ϑ : ℝ) :
    Z.J (Scheme2.pair2 x x' ϑ) = ϑ + gaussianHinge (dist (Z.F x) (Z.F x')) ϑ := by
  obtain ⟨p, q, r, h⟩ := Z.normal x x' hx hx'
  have law : Filtration2.jointMeasure (Z.F x) (Z.F x') = gaussianPair p q r :=
    Filtration2.jointMeasure_unique _ _ fun a b => (gaussianPair_quadrant p q r a b).trans (h a b).symm
  rw [Z.rep.tower_value_eq_hinge finite_support_chain_closure Z.model hx hx', law, integral_hinge_gaussianPair]
  rw [Filtration2.dist_sq_eq_integral_shiftOverlap, law, integral_sq_sub_gaussianPair]

theorem tailDiff_J_eq_two_mul_gaussianHinge (hx : x.IsAdapted2) (hx' : x'.IsAdapted2) :
    importedHeightGapProof Z.J x x' = fun ϑ => 2 * gaussianHinge (dist (Z.F x) (Z.F x')) ϑ := by
  funext ϑ
  rw [importedHeightGapProof, J_pair_eq_add_gaussianHinge Z hx hx', J_pair_eq_add_gaussianHinge Z hx' hx, dist_comm (Z.F x')]
  ring

theorem dist_add_sq_of_disjoint {I I' : Finset CoordSlot} {y y' : PartitionPath CoordSlot} (hx : x.Adapted2 I)
    (hx' : x'.Adapted2 I) (hy : y.Adapted2 I')
    (hy' : y'.Adapted2 I') (hd : Disjoint I I') : dist (Z.F (x.add y)) (Z.F (x'.add y')) ^ 2 =
      dist (Z.F x) (Z.F x') ^ 2 + dist (Z.F y) (Z.F y') ^ 2 := by
  have step : ∀ {A : Finset CoordSlot} {z : PartitionPath CoordSlot}, z.Adapted2 A → ∀ a,
      SubmoduleModel.Generated (supportedSteps PartitionPath.IsAdapted2 Z.F A) Unit ((Z.F z).step a) :=
          fun hz a => .gen ⟨_, a, ⟨_, hz⟩, hz, rfl⟩
  rw [Z.add _ _ _ _ hx hy hd, Z.add _ _ _ _ hx' hy' hd]
  exact FiniteRankModel.Indep.dist_sum_sq_eq_add (Z.prod.linear_independent_of_cover hd)
      (SubmoduleModel.closed_generated _) (SubmoduleModel.closed_generated _) Z.rep.mass (step hx) (step hy)
    (step hx') (step hy') ((Z.rep.state_comparison_of_same_subset finite_support_chain_closure Z.model ⟨I, hx⟩).1.trans
      (Z.rep.state_comparison_of_same_subset finite_support_chain_closure Z.model ⟨I, hx'⟩).1.symm)

theorem integrable_tailDiff_J_and_dist_sq (hx : x.IsAdapted2) (hx' : x'.IsAdapted2) :
    IntegrableOn (importedHeightGapProof Z.J x x') (Ioi 0) ∧
    dist (Z.F x) (Z.F x') ^ 2 = 2 * ∫ ϑ in Ioi 0, importedHeightGapProof Z.J x x' ϑ :=
        Z.rep.dist_sq_eq_norm_sq_sub_inner finite_support_chain_closure Z.model hx hx'

theorem dist_sq_copySum_complement {q : ℕ} {I : Finset CoordSlot} {x : Bool → PartitionPath CoordSlot} (hx : ∀ b,
    (x b).Adapted2 I) (A : Finset (Fin q))
    (s : Fin q → Bool) : dist (Z.F (ResidueVector x A s)) (Z.F (ResidueVector x A fun i => !s i)) ^ 2 =
      A.card * dist (Z.F (x true)) (Z.F (x false)) ^ 2 := by
  induction A using Finset.induction_on with
  | empty => simp [ResidueVector, PartitionPath.sum_empty2]
  | insert i A hi ih =>
    rw [copySum_insert, copySum_insert, dist_add_sq_of_disjoint Z ((hx _).copyFiltration _) ((hx _).copyFiltration _)
        (copySum_adapted hx _ _) (copySum_adapted hx _ _)
      (disjoint_copyIndex_image_copyUnion hi), ih, (integrable_tailDiff_J_and_dist_sq Z ⟨_, (hx _).copyFiltration _⟩ ⟨_,
          (hx _).copyFiltration _⟩).2,
      tailDiff_copyFiltration hx Z.model.additionLawsExistIff, ← (integrable_tailDiff_J_and_dist_sq Z ⟨_,
          hx _⟩ ⟨_, hx _⟩).2, Finset.card_insert_of_notMem hi]
    push_cast
    ring
end Zero

section Prime
variable (Z : Full2) {ℓ : ℕ} (hℓ : ℓ.Prime) {x x' : PartitionPath CoordSlot}
include hℓ

theorem log_mul_J_sub_delta_le_of_entropy {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : Scheme2 CoordSlot ρ κ}
    (hs : s.IsStandard PartitionPath.IsAdapted2) {C : ℝ} (hC : ∀ sh w, IsTransport s.v sh w → transportEntropy s.v w ≤ C) :
    Real.log ℓ * (Z.J s - Z.Δ ℓ s) ≤ C := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨sh, w, -, hw, le⟩ := Z.model.transfer_prime_family_laws.star s hs {ℓ} (by simpa using hℓ) ε hε
  rw [Finset.sum_singleton] at le
  exact le.trans (add_le_add (hC sh w hw) le_rfl)

theorem tailDiff_J_sub_two_le_delta (hx : x.IsAdapted2) (hx' : x'.IsAdapted2) (ϑ : ℝ) :
    importedHeightGapProof Z.J x x' ϑ - 2 ≤ importedHeightGapProof (Z.Δ ℓ) x x' ϑ := by
  have one : ∀ {x x' : PartitionPath CoordSlot}, x.IsAdapted2 → x'.IsAdapted2 → Z.J (Scheme2.pair2 x x' ϑ) -
      Z.Δ ℓ (Scheme2.pair2 x x' ϑ) ≤ 1 :=
    fun hx hx' => by
      have two : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ.two_le
      refine le_of_mul_le_mul_left ?_ (Real.log_pos (one_lt_two.trans_le two))
      rw [mul_one]
      exact (log_mul_J_sub_delta_le_of_entropy Z hℓ (isStandard_pair hx hx' ϑ) fun _ _ =>
          unit_bool_value_le_log_two).trans (Real.log_le_log two_pos two)
  rw [importedHeightGapProof, importedHeightGapProof]
  linarith [one hx hx', one hx' hx]

variable (R : Realization PartitionPath.IsAdapted2 (Z.Δ ℓ))
include R

theorem exists_delta_tailDiff_realization : ∃ n : {x : PartitionPath CoordSlot // x.IsAdapted2} → R.T.X, ∀ x x',
    IntegrableOn (importedHeightGapProof (Z.Δ ℓ) x.1 x'.1) (Ioi 0) ∧
    Antitone (importedHeightGapProof (Z.Δ ℓ) x.1 x'.1) ∧ (∀ ϑ, 0 ≤ importedHeightGapProof (Z.Δ ℓ) x.1 x'.1 ϑ) ∧
      dist (n x) (n x') ^ 2 = 2 * ∫ ϑ in Ioi 0, importedHeightGapProof (Z.Δ ℓ) x.1 x'.1 ϑ := by
  have hf := Z.model.nestedBound_at_prime hℓ
  choose n hn _ using fun x : {x : PartitionPath CoordSlot // x.IsAdapted2} =>
      R.exists_point_of_nested_bound finite_support_chain_closure Z.model hf x.2
  refine ⟨n, fun x x' => ?_⟩
  rw [tailDiff_eq_add_shiftOverlap R hf.additionLawsExistIff x.2 x'.2 (hn x) (hn x')]
  exact ⟨(ImportedChain.integrableOn_pair _ _).add (ImportedChain.integrableOn_pair _ _),
      (shiftOverlap_antitone _ _).add (shiftOverlap_antitone _ _),
    fun _ => add_nonneg (shiftOverlap_nonneg _ _ _) (shiftOverlap_nonneg _ _ _), dist_sq_eq_integral_shiftOverlap2 _ _⟩

theorem integral_tailDiff_J_le_delta {I : Finset CoordSlot} {x : Bool → PartitionPath CoordSlot} (hx : ∀ b, (x b).Adapted2 I) :
    ∫ ϑ in Ioi 0, importedHeightGapProof Z.J (x true) (x false) ϑ ≤ ∫ ϑ in Ioi 0, importedHeightGapProof (Z.Δ ℓ)
        (x true) (x false) ϑ := by
  obtain ⟨n, hn⟩ := exists_delta_tailDiff_realization Z hℓ R
  have plus : ∀ b, (x b).IsAdapted2 := fun b => ⟨I, hx b⟩
  refine integral_Ioi_le_of_scaled_bounds (integrable_tailDiff_J_and_dist_sq Z (plus _) (plus _)).1 fun k hk ξ hξ => ?_
  have pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  let y : (Fin (k ^ 2) → Bool) → {x : PartitionPath CoordSlot // x.IsAdapted2} :=
    fun s => ⟨ResidueVector x Finset.univ s, _, copySum_adapted hx _ s⟩
  have diag : ∀ s, 2 * ((k : ℝ) ^ 2 * (∫ t in (0 : ℝ)..ξ, importedHeightGapProof Z.J (x true) (x false) t) - 2 * k * ξ) ≤
      dist (n (y s)) (n (y fun i => !s i)) ^ 2 := fun s => by
    obtain ⟨int, -, nonneg, e⟩ := hn (y s) (y fun i => !s i)
    have dist : dist (Z.F (y s)) (Z.F (y fun i => !s i)) = k * dist (Z.F (x true)) (Z.F (x false)) := by
      rw [← sq_eq_sq₀ dist_nonneg (by positivity), dist_sq_copySum_complement Z hx, mul_pow]
      simp
    rw [e]
    refine mul_le_mul_of_nonneg_left (scaled_integral_sub_le_integral_Ioi ?_ int nonneg pos hξ fun t => ?_) zero_le_two
    · exact tailDiff_J_eq_two_mul_gaussianHinge Z (plus _) (plus _) ▸ (continuous_gaussianHinge _).const_mul 2
    · refine le_of_eq_of_le ?_ (tailDiff_J_sub_two_le_delta Z hℓ (y s).2 (y _).2 _)
      simp only [tailDiff_J_eq_two_mul_gaussianHinge Z (plus _) (plus _), tailDiff_J_eq_two_mul_gaussianHinge Z
          (y _).2 (y _).2, dist, gaussianHinge_scale pos.le]
      ring
  have edge : ∀ s i, dist (n (y s)) (n (y (Function.update s i !s i))) ^ 2 =
      2 * ∫ ϑ in Ioi 0, importedHeightGapProof (Z.Δ ℓ) (x true) (x false) ϑ := fun s i => by
    rw [(hn _ _).2.2.2, tailDiff_copySum_flip hx (Z.model.transfer_prime_family_laws.additionLawsExistIff ℓ hℓ)]
  have ResidueVector := (Finset.sum_le_sum fun s _ => diag s).trans (cube_diagonal_sum_le_edges (k ^ 2) fun s => n (y s))
  simp only [edge, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow] at ResidueVector
  linarith [le_of_mul_le_mul_left ResidueVector (Nat.cast_pos.2 Fintype.card_pos)]

theorem delta_pair_eq_J_of_nonneg (hx : x.IsAdapted2) (hx' : x'.IsAdapted2) {ϑ : ℝ} (hTheta13 : 0 ≤ ϑ) :
    Z.Δ ℓ (Scheme2.pair2 x x' ϑ) = Z.J (Scheme2.pair2 x x' ϑ) := by
  have le : ∀ {x x' : PartitionPath CoordSlot}, x.IsAdapted2 → x'.IsAdapted2 → ∀ ϑ, Z.Δ ℓ (Scheme2.pair2 x x' ϑ) ≤
      Z.J (Scheme2.pair2 x x' ϑ) :=
    fun hx hx' ϑ => Z.model.transfer_prime_family_laws.le ℓ hℓ _ (isStandard_pair hx hx' ϑ)
  obtain ⟨I, hI⟩ := PartitionPath.exists_common_support (fun b => bif b then x else x') fun b => by cases b; exacts [hx', hx]
  obtain ⟨n, hn⟩ := exists_delta_tailDiff_realization Z hℓ R
  obtain ⟨int, anti, -⟩ := hn ⟨x, hx⟩ ⟨x', hx'⟩
  have e := eq_of_le_of_integral_ge_on_Ioi int (integrable_tailDiff_J_and_dist_sq Z hx hx').1
    (fun t => add_le_add (sub_le_sub_right (le hx hx' t) t) (sub_le_sub_right (le hx' hx t) t))
    (integral_tailDiff_J_le_delta Z hℓ R hI) anti (tailDiff_J_eq_two_mul_gaussianHinge Z hx hx' ▸
        (continuous_gaussianHinge _).const_mul 2) hTheta13
  rw [importedHeightGapProof, importedHeightGapProof] at e
  linarith [le hx hx' ϑ, le hx' hx ϑ]
end Prime

end AuxiliaryTheory.SchemeComparison
