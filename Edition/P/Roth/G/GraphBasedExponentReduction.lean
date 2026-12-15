/- Reading edition
Uses connected components of equal bases to reduce exponents by common multiples of a
period while preserving blockwise differences and bounding the reduced exponents.
-/

module
public import P.Roth.E.ExponentialZeroSetsAndPrimePowerSystems

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2

variable {ι : Type*}

private def equalBaseGraph (p : ι → ℕ) (𝓑 : Finset (Finset ι)) : SimpleGraph ι :=
  SimpleGraph.fromRel fun i j => p i = p j ∧ ∃ I ∈ 𝓑, i ∈ I ∧ j ∈ I

private def reachesMixedBlock (p : ι → ℕ) (𝓑 : Finset (Finset ι)) (i : ι) : Prop :=
  ∃ j, (equalBaseGraph p 𝓑).Reachable i j ∧ ∃ I ∈ 𝓑, j ∈ I ∧ ∃ k ∈ I, p k ≠ p j

private def isReducibleComponent (p : ι → ℕ) (𝓑 : Finset (Finset ι)) (i : ι) : Prop :=
  p i ≠ 1 ∧ ¬reachesMixedBlock p 𝓑 i

private def componentMinExponent (p e : ι → ℕ) (𝓑 : Finset (Finset ι)) (i : ι) : ℕ :=
  sInf (e '' {j | (equalBaseGraph p 𝓑).Reachable i j})

open Classical in
private def componentExponentShift (p e : ι → ℕ) (𝓑 : Finset (Finset ι)) (m₀ P : ℕ) (i : ι) : ℕ :=
  if isReducibleComponent p 𝓑 i then P * ((componentMinExponent p e 𝓑 i - m₀) / P) else 0

variable {p e : ι → ℕ} {𝓑 : Finset (Finset ι)}

private theorem equal_base_adj_properties {i j : ι} (h : (equalBaseGraph p 𝓑).Adj i j) :
    p i = p j ∧ i ≠ j ∧ ∃ I ∈ 𝓑, i ∈ I ∧ j ∈ I := by
  rcases (SimpleGraph.fromRel_adj _ _ _).1 h with
    ⟨hNonzero, ⟨hp, I, hI, hi, hj⟩ | ⟨hp, I, hI, hj, hi⟩⟩
  · exact ⟨hp, hNonzero, I, hI, hi, hj⟩
  · exact ⟨hp.symm, hNonzero, I, hI, hi, hj⟩

private theorem base_eq_of_reachable {i j : ι} (h : (equalBaseGraph p 𝓑).Reachable i j) :
    p i = p j := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => rfl
  | cons hadj _ ih => exact (equal_base_adj_properties hadj).1.trans ih

private theorem reachable_of_same_block_same_base {I : Finset ι} (hI : I ∈ 𝓑) {i j : ι} (hi : i ∈ I) (hj : j ∈ I)
    (hp : p i = p j) : (equalBaseGraph p 𝓑).Reachable i j := by
  by_cases hij : i = j
  · exact hij ▸ SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).2
      ⟨hij, Or.inl ⟨hp, I, hI, hi, hj⟩⟩)

private theorem exponent_bound_along_walk {B : ℕ}
    (hB : ∀ I ∈ 𝓑, ∀ i ∈ I, ∀ j ∈ I, i ≠ j → p i ≠ 1 →
      (p i ≠ p j → e i < B) ∧ (p i = p j → e i < e j + B))
    {u v : ι} (w : (equalBaseGraph p 𝓑).Walk u v) : p u ≠ 1 → e u ≤ e v + w.length * B := by
  induction w with
  | nil => intro _; simp
  | cons hadj w ih =>
    intro hp
    obtain ⟨hpe, hNonzero, I, hI, ha, hb⟩ := equal_base_adj_properties hadj
    have h1 := (hB I hI _ ha _ hb hNonzero hp).2 hpe
    have h2 := ih fun h => hp (hpe.trans h)
    rw [SimpleGraph.Walk.length_cons, add_mul, one_mul]
    omega

private theorem exponent_bound_of_reachable [Fintype ι] {B : ℕ}
    (hB : ∀ I ∈ 𝓑, ∀ i ∈ I, ∀ j ∈ I, i ≠ j → p i ≠ 1 →
      (p i ≠ p j → e i < B) ∧ (p i = p j → e i < e j + B))
    {u v : ι} (h : (equalBaseGraph p 𝓑).Reachable u v) (hp : p u ≠ 1) :
    e u ≤ e v + (Fintype.card ι - 1) * B := by
  obtain ⟨w, hw⟩ := h.exists_isPath
  have hlen := hw.length_lt
  calc e u ≤ e v + w.length * B := exponent_bound_along_walk hB w hp
    _ ≤ e v + (Fintype.card ι - 1) * B := by
      gcongr
      omega

private theorem exponent_bound_of_reaches_mixed_block [Fintype ι] {B : ℕ}
    (hB : ∀ I ∈ 𝓑, ∀ i ∈ I, ∀ j ∈ I, i ≠ j → p i ≠ 1 →
      (p i ≠ p j → e i < B) ∧ (p i = p j → e i < e j + B))
    {i : ι} (hp : p i ≠ 1) (ha : reachesMixedBlock p 𝓑 i) : e i < Fintype.card ι * B := by
  obtain ⟨j, hij, I, hI, hj, k, hk, hpk⟩ := ha
  have hpj : p j ≠ 1 := (base_eq_of_reachable hij) ▸ hp
  have hjk : j ≠ k := fun h => hpk (h ▸ rfl)
  have h1 := (hB I hI j hj k hk hjk hpj).1 (Ne.symm hpk)
  have h2 := exponent_bound_of_reachable hB hij hp
  have hc : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨i⟩
  have h3 := Nat.succ_mul (Fintype.card ι - 1) B
  rw [Nat.succ_eq_add_one, Nat.sub_add_cancel hc] at h3
  omega

private theorem component_data_eq_of_reachable {i j : ι} (h : (equalBaseGraph p 𝓑).Reachable i j) :
    componentMinExponent p e 𝓑 i = componentMinExponent p e 𝓑 j ∧ (reachesMixedBlock p 𝓑 i ↔ reachesMixedBlock p 𝓑 j) := by
  refine ⟨?_, ⟨fun ⟨x, hx, hr⟩ => ⟨x, h.symm.trans hx, hr⟩,
    fun ⟨x, hx, hr⟩ => ⟨x, h.trans hx, hr⟩⟩⟩
  have hs : {x | (equalBaseGraph p 𝓑).Reachable i x} = {x | (equalBaseGraph p 𝓑).Reachable j x} :=
    Set.ext fun x => ⟨fun hx => h.symm.trans hx, fun hx => h.trans hx⟩
  simp only [componentMinExponent, hs]

private theorem shift_eq_of_reachable {m₀ P : ℕ} {i j : ι} (h : (equalBaseGraph p 𝓑).Reachable i j) :
    componentExponentShift p e 𝓑 m₀ P i = componentExponentShift p e 𝓑 m₀ P j := by
  obtain ⟨hMin2, hLocalAux16⟩ := component_data_eq_of_reachable (e := e) h
  have hl : isReducibleComponent p 𝓑 i ↔ isReducibleComponent p 𝓑 j := by
    rw [isReducibleComponent, isReducibleComponent, base_eq_of_reachable h, hLocalAux16]
  by_cases hi : isReducibleComponent p 𝓑 i
  · simp only [componentExponentShift, hi, hl.1 hi, ↓reduceIte, hMin2]
  · simp only [componentExponentShift, hi, mt hl.2 hi, ↓reduceIte]

private theorem component_min_exponent_spec (i : ι) :
    (∃ j, (equalBaseGraph p 𝓑).Reachable i j ∧ e j = componentMinExponent p e 𝓑 i) ∧
      ∀ j, (equalBaseGraph p 𝓑).Reachable i j → componentMinExponent p e 𝓑 i ≤ e j := by
  refine ⟨?_, fun j hj => Nat.sInf_le ⟨j, hj, rfl⟩⟩
  obtain ⟨j, hj, hjProp⟩ := Nat.sInf_mem (s := e '' {j | (equalBaseGraph p 𝓑).Reachable i j})
    ⟨e i, i, SimpleGraph.Reachable.refl _, rfl⟩
  exact ⟨j, hj, hjProp⟩

private theorem component_exponent_shift_spec {m₀ P : ℕ} (hP : 0 < P) (i : ι) :
    P ∣ componentExponentShift p e 𝓑 m₀ P i ∧ componentExponentShift p e 𝓑 m₀ P i ≤ componentMinExponent p e 𝓑 i - m₀ ∧
      (isReducibleComponent p 𝓑 i → componentMinExponent p e 𝓑 i - m₀ < componentExponentShift p e 𝓑 m₀ P i + P) ∧
      (¬isReducibleComponent p 𝓑 i → componentExponentShift p e 𝓑 m₀ P i = 0) := by
  by_cases hi : isReducibleComponent p 𝓑 i
  · have hWitness : componentExponentShift p e 𝓑 m₀ P i = P * ((componentMinExponent p e 𝓑 i - m₀) / P) := by
      simp only [componentExponentShift, hi, ↓reduceIte]
    rw [hWitness]
    have h1 := Nat.div_add_mod (componentMinExponent p e 𝓑 i - m₀) P
    have h2 := Nat.mod_lt (componentMinExponent p e 𝓑 i - m₀) hP
    exact ⟨Dvd.intro _ rfl, Nat.mul_div_le _ _, fun _ => by omega, fun h => absurd hi h⟩
  · have hWitness : componentExponentShift p e 𝓑 m₀ P i = 0 := by simp only [componentExponentShift, hi, ↓reduceIte]
    rw [hWitness]
    exact ⟨dvd_zero _, Nat.zero_le _, fun h => absurd h hi, fun _ => rfl⟩

private theorem same_component_of_reducible_block {I : Finset ι} (hI : I ∈ 𝓑) {i j : ι} (hi : i ∈ I) (hj : j ∈ I)
    (hl : isReducibleComponent p 𝓑 i) : p j = p i ∧ (equalBaseGraph p 𝓑).Reachable i j := by
  have hpj : p j = p i := by
    by_contra h
    exact hl.2 ⟨i, SimpleGraph.Reachable.refl _, I, hI, hi, j, hj, h⟩
  exact ⟨hpj, reachable_of_same_block_same_base hI hi hj hpj.symm⟩

public theorem bounded_blockwise_exponent_reduction : BlockwiseExponentReduction := by
  intro ι _ _ p e 𝓑 B m₀ P hP hB
  have hle : ∀ i, componentExponentShift p e 𝓑 m₀ P i ≤ e i := fun i =>
    (component_exponent_shift_spec (e := e) (m₀ := m₀) hP i).2.1.trans
      ((Nat.sub_le _ _).trans ((component_min_exponent_spec i).2 i (SimpleGraph.Reachable.refl _)))
  refine ⟨fun i => e i - componentExponentShift p e 𝓑 m₀ P i, fun i => ⟨Nat.sub_le _ _, ?_, fun hlt => ?_⟩,
    fun i hp => ?_, fun I hI => ?_⟩ <;> dsimp only at *
  · rw [Nat.sub_sub_self (hle i)]
    exact (component_exponent_shift_spec hP i).1
  · obtain ⟨-, h2, -, h4⟩ := component_exponent_shift_spec (e := e) (m₀ := m₀) hP i
    have hl : isReducibleComponent p 𝓑 i := by
      by_contra h
      have := h4 h
      omega
    have hMin2 := (component_min_exponent_spec (p := p) (e := e) (𝓑 := 𝓑) i).2 i (SimpleGraph.Reachable.refl _)
    exact ⟨by omega, hl.1⟩
  · by_cases ha : reachesMixedBlock p 𝓑 i
    · have h1 := exponent_bound_of_reaches_mixed_block hB hp ha
      have h2 := (component_exponent_shift_spec (e := e) (m₀ := m₀) hP i).2.2.2 fun h => h.2 ha
      omega
    · have hl : isReducibleComponent p 𝓑 i := ⟨hp, ha⟩
      obtain ⟨-, -, h3, -⟩ := component_exponent_shift_spec (e := e) (m₀ := m₀) hP i
      have h3 := h3 hl
      obtain ⟨j, hj, hjProp⟩ := (component_min_exponent_spec (e := e) i).1
      have h4 := exponent_bound_of_reachable hB hj hp
      have h5 : (Fintype.card ι - 1) * B ≤ Fintype.card ι * B :=
        Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      omega
  · by_cases hLow4 : ∃ i ∈ I, isReducibleComponent p 𝓑 i
    · obtain ⟨i₀, hi₀, hl₀⟩ := hLow4
      refine ⟨componentExponentShift p e 𝓑 m₀ P i₀, fun i hi => ⟨?_, fun _ j hj => ?_⟩⟩
      · rw [shift_eq_of_reachable (same_component_of_reducible_block hI hi₀ hi hl₀).2]
        have := hle i
        omega
      · rw [(same_component_of_reducible_block hI hi₀ hj hl₀).1, (same_component_of_reducible_block hI hi₀ hi hl₀).1]
    · refine ⟨0, fun i hi => ⟨?_, fun h => absurd h (lt_irrefl 0)⟩⟩
      rw [(component_exponent_shift_spec (e := e) (m₀ := m₀) hP i).2.2.2 fun hl => hLow4 ⟨i, hi, hl⟩]
      simp

end ArithmeticCore.Roth2.Subspace2
