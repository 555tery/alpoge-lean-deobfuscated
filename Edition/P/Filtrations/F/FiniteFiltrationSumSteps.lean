/- Reading edition
Constructs finite breakpoint lists for finite-range filtrations, derives an exact formula
for sum steps, and proves sublattice closure and commutativity.
-/

module

public import P.Auxiliary.L.LatticeFiltrationOperations

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.Filtration2.Pairing2
variable {L : Type*} [CompleteValuedLattice L]

theorem iInf_sup_le_of_antitone {ι : Type*} [LinearOrder ι] [Nonempty ι] {u v : ι → L} (hu : Antitone u)
    (hWitness : Antitone v) : ⨅ c, u c ⊔ v c ≤ (⨅ c, u c) ⊔ ⨅ c, v c := by
  rw [CompleteValuedLattice.sup_iInf_directed hWitness.directed_ge]
  refine le_iInf fun c => ?_
  rw [sup_comm, CompleteValuedLattice.sup_iInf_directed hu.directed_ge]
  refine le_iInf fun d => iInf_le_of_le (max c d) ?_
  rw [sup_comm]
  exact sup_le_sup (hWitness (le_max_left c d)) (hu (le_max_right c d))

theorem iInf_finset_sup_le_of_antitone {ι κ : Type*} [LinearOrder ι] [Nonempty ι] {u : κ → ι → L}
    (hu : ∀ k, Antitone (u k)) (s : Finset κ) : ⨅ c, s.sup (u · c) ≤ s.sup fun k => ⨅ c, u k c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s _ ih =>
    simp only [Finset.sup_insert]
    refine (iInf_sup_le_of_antitone (hu k) fun c d h => ?_).trans (sup_le_sup_left ih _)
    exact Finset.sup_mono_fun fun j _ => hu j h

structure OrderedLevels (x : Filtration2 L) {n : ℕ} (β : Fin (n + 1) → ℝ) : Prop where
  strict : StrictMono β
  top : x.step (β 0) = ⊤
  next : ∀ a, x.step a = ⊥ ∨ ∃ i, a ≤ β i ∧ x.step a = x.step (β i)
  high : ∀ a, β (Fin.last n) < a → x.step a = ⊥

theorem exists_lp_isometry_of_opposite_pairs {x : Filtration2 L} (hx : (range x.step).Finite) : ∃ (n : ℕ) (β :
    Fin (n + 1) → ℝ), OrderedLevels x β := by
  obtain ⟨n, β, strict, top, step⟩ := exists_finite_step_representation hx
  have none : ∀ a, (∀ i, ¬ a ≤ β i) → x.step a = ⊥ := fun a h => by
    rw [step a]
    simp [h]
  refine ⟨n, β, strict, top, fun a => ?_, fun a ha => none a fun i hi => ?_⟩
  · by_cases h : ∃ i, a ≤ β i
    · obtain ⟨i, hi, least⟩ := exists_minimal_of_wellFoundedLT (fun i => a ≤ β i) h
      refine .inr ⟨i, hi, le_antisymm ?_ (x.anti hi)⟩
      rw [step a]
      refine iSup₂_le fun j hj => x.anti (strict.monotone ?_)
      rcases le_total i j with h | h
      exacts [h, least hj h]
    · exact .inl (none a (not_exists.1 h))
  · exact ((strict.monotone (Fin.le_last i)).trans_lt ha).not_ge hi

theorem OrderedLevels.map_const_bot {x : Filtration2 L} {n : ℕ} {β : Fin (n + 1) → ℝ} (h : OrderedLevels x β) : ∃ a, x.step a = ⊥ :=
  ⟨_, h.high _ (lt_add_one _)⟩

theorem OrderedLevels.iSup_inf_step_eq_finset_sup {x : Filtration2 L} {n : ℕ} {β : Fin (n + 1) →
    ℝ} (h : OrderedLevels x β) (y : Filtration2 L) (c : ℝ) :
    ⨆ a, x.step a ⊓ y.step (c - a) = Finset.univ.sup fun i => x.step (β i) ⊓ y.step (c - β i) := by
  refine le_antisymm (iSup_le fun a => ?_) (Finset.sup_le fun i _ => le_iSup_of_le (β i) le_rfl)
  rcases h.next a with e | ⟨i, hi, e⟩
  · simp [e]
  · rw [e]
    exact (inf_le_inf_left _ (y.anti (sub_le_sub_left hi c))).trans
      (Finset.le_sup (f := fun i => x.step (β i) ⊓ y.step (c - β i)) (Finset.mem_univ i))

theorem iInf_step_sub_le (y : Filtration2 L) (c b : ℝ) : ⨅ c' : Iio c, y.step (c' - b) ≤ y.step (c - b) := by
  rw [y.left (c - b)]
  exact le_iInf₂ fun a ha => iInf_le_of_le ⟨a + b, lt_sub_iff_add_lt.1 ha⟩ (by simp)

theorem sum_step_of_finite_range {x : Filtration2 L} (hx : (range x.step).Finite) (y : Filtration2 L) (c : ℝ) :
    (sum2 x y).step c = ⨆ a, x.step a ⊓ y.step (c - a) := by
  obtain ⟨n, β, h⟩ := exists_lp_isometry_of_opposite_pairs hx
  rw [step_sum]
  refine le_antisymm ?_ (le_iInf₂ fun c' hc' => iSup_mono fun a =>
    inf_le_inf_left _ (y.anti (sub_le_sub_right (le_of_lt hc') a)))
  rw [iInf_subtype']
  simp only [h.iSup_inf_step_eq_finset_sup]
  have : Nonempty (Iio c) := nonempty_Iio.to_subtype
  refine (iInf_finset_sup_le_of_antitone (u := fun i (c' : Iio c) => x.step (β i) ⊓ y.step (c' - β i))
    (fun i c₁ c₂ l => inf_le_inf_left _ (y.anti (sub_le_sub_right (Subtype.coe_le_coe.2 l) _))) _).trans
    (Finset.sup_mono_fun fun i _ => ?_)
  rw [← inf_iInf]
  exact inf_le_inf_left _ (iInf_step_sub_le y c (β i))

theorem sum_step_mem_sublattice {S : Sublattice L} {x y : Filtration2 L} (hx : (range x.step).Finite) (hxS : ∀ a, x.step a ∈ S)
    (hyS : ∀ a, y.step a ∈ S) (c : ℝ) : (sum2 x y).step c ∈ S := by
  obtain ⟨n, β, h⟩ := exists_lp_isometry_of_opposite_pairs hx
  obtain ⟨a, ha⟩ := h.map_const_bot
  rw [sum_step_of_finite_range hx, h.iSup_inf_step_eq_finset_sup]
  exact Finset.sup_induction (ha ▸ hxS a) (fun _ h₁ _ h₂ => S.supClosed h₁ h₂)
    fun i _ => S.infClosed (hxS _) (hyS _)

theorem sum_comm2 (x y : Filtration2 L) : sum2 x y = sum2 y x := by
  have hSupInfSwapLe : ∀ (x y : Filtration2 L) (c : ℝ), ⨆ a, x.step a ⊓ y.step (c - a) ≤ ⨆ a, y.step a ⊓ x.step (c - a) :=
    fun x y c => iSup_le fun a => le_iSup_of_le (c - a) (by rw [sub_sub_cancel, inf_comm])
  ext c
  simp only [step_sum, (hSupInfSwapLe x y _).antisymm (hSupInfSwapLe y x _)]

end AuxiliaryTheory.Filtration2.Pairing2
