/- Reading edition
Uses finite subgroup traces and additive separation to construct invariant majorants for
equivariant integer constraints under a locally finite group action.
-/

module

public import Mathlib
import P.Auxiliary.M.MaximalSubmonoidSeparation

@[expose] public section

namespace AuxiliaryTheory.AdditiveSeparation

variable {A B : Type*}

noncomputable def trivial_of_quartic_vanish (c : A → B →₀ ℤ) (n : A →₀ ℕ) : B →₀ ℤ := n.sum fun a k => k • c a

private noncomputable def weightSum (γ : A → ℝ) (n : A →₀ ℕ) : ℝ := n.sum fun a k => (k : ℝ) * γ a

private theorem trivial_add2 (c : A → B →₀ ℤ) (n n' : A →₀ ℕ) : trivial_of_quartic_vanish c (n + n') =
    trivial_of_quartic_vanish c n + trivial_of_quartic_vanish c n' :=
  Finsupp.sum_add_index' (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _

private theorem trivial_single (c : A → B →₀ ℤ) (a : A) (k : ℕ) : trivial_of_quartic_vanish c (Finsupp.single a k) = k • c a :=
  Finsupp.sum_single_index (zero_smul _ _)

private theorem weightedValueSum_add (γ : A → ℝ) (n n' : A →₀ ℕ) : weightSum γ (n + n') = weightSum γ n + weightSum γ n' :=
  Finsupp.sum_add_index' (by simp) (by simp [add_mul])

private theorem weightedValueSum_single (γ : A → ℝ) (a : A) (k : ℕ) : weightSum γ (Finsupp.single a k) = k * γ a :=
  Finsupp.sum_single_index (by simp)

private noncomputable def generatorSumHom (c : A → B →₀ ℤ) : (A →₀ ℕ) →+ (B →₀ ℤ) where
  toFun := trivial_of_quartic_vanish c
  map_zero' := Finsupp.sum_zero_index
  map_add' := trivial_add2 c

private noncomputable def valueSumHom (γ : A → ℝ) : (A →₀ ℕ) →+ ℝ where
  toFun := weightSum γ
  map_zero' := Finsupp.sum_zero_index
  map_add' := weightedValueSum_add γ

private theorem surjective_of_signed_basis {c : A → B →₀ ℤ} (pos : ∀ b, ∃ n, trivial_of_quartic_vanish c n = Finsupp.single b 1)
    (neg : ∀ b, ∃ n, trivial_of_quartic_vanish c n = -Finsupp.single b 1) (v : B →₀ ℤ) : ∃ n, trivial_of_quartic_vanish c n = v := by
  change v ∈ AddMonoidHom.mrange (generatorSumHom c)
  induction v using Finsupp.induction_linear with
  | zero => exact zero_mem _
  | add v w hWitness hw => exact add_mem hWitness hw
  | single b k =>
    obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
    · simpa using nsmul_mem (show _ ∈ AddMonoidHom.mrange (generatorSumHom c) from pos b) m
    · simpa using nsmul_mem (show _ ∈ AddMonoidHom.mrange (generatorSumHom c) from neg b) m

private theorem addHom_eq_sum_basis (F : (B →₀ ℤ) →+ ℝ) (v : B →₀ ℤ) :
    F v = v.sum fun b k => (k : ℝ) * F (Finsupp.single b 1) := by
  conv_lhs => rw [← v.sum_single, map_finsuppSum]
  refine Finsupp.sum_congr fun b _ => ?_
  rw [← zsmul_eq_mul, ← map_zsmul, Finsupp.smul_single, smul_eq_mul, mul_one]

section Symmetry

variable {G : Type*} [Group G]

private noncomputable def move {X R : Type*} [MulAction G X] [AddCommMonoid R] (g : G) : (X →₀ R) →+ (X →₀ R) :=
  Finsupp.mapDomain.addMonoidHom (g • ·)

private theorem move_single2 {X R : Type*} [MulAction G X] [AddCommMonoid R] (g : G) (x : X) (r : R) :
    move g (Finsupp.single x r) = Finsupp.single (g • x) r :=
  Finsupp.mapDomain_single

private noncomputable def trace {X R : Type*} [MulAction G X] [AddCommMonoid R] (H : Subgroup G) [Fintype H] :
    (X →₀ R) →+ (X →₀ R) :=
  ∑ h : H, move (h : G)

private theorem trace_apply2 {X R : Type*} [MulAction G X] [AddCommMonoid R] (H : Subgroup G) [Fintype H]
    (v : X →₀ R) : trace H v = ∑ h : H, move (h : G) v :=
  AddMonoidHom.finsetSum_apply _ _ _

variable [MulAction G B]

private noncomputable def orbitDifferences (B : Type*) [MulAction G B] (s : Set G) : AddSubgroup (B →₀ ℤ) :=
  AddSubgroup.closure {v | ∃ g ∈ s, ∃ b : B, v = Finsupp.single (g • b) 1 - Finsupp.single b 1}

private theorem orbitDifferences_mono {s t : Set G} (hst : s ⊆ t) : orbitDifferences B s ≤ orbitDifferences B t :=
  AddSubgroup.closure_mono fun _ ⟨g, hg, h⟩ => ⟨g, hst hg, h⟩

private theorem trace_eq_zero_of_mem_orbitDifferences {s : Set G} {H : Subgroup G} [Fintype H] (hs : s ⊆ H) {v : B →₀ ℤ}
    (hWitness : v ∈ orbitDifferences B s) : trace H v = 0 := by
  refine (AddSubgroup.closure_le (trace H).ker).2 ?_ hWitness
  rintro _ ⟨g, hg, b, rfl⟩
  have hshift : trace H (Finsupp.single (g • b) (1 : ℤ)) = trace H (Finsupp.single b 1) := by
    simp only [trace_apply2, move_single2]
    exact Fintype.sum_equiv (Equiv.mulRight (⟨g, hs hg⟩ : H)) _ _ fun h => by simp [mul_smul]
  simp [map_sub, hshift]

variable [MulAction G A]

private theorem move_generator {c : A → B →₀ ℤ} (hc : ∀ (g : G) a b, c (g • a) (g • b) = c a b) (g : G) (a : A) :
    move g (c a) = c (g • a) := by
  ext b
  obtain ⟨b, rfl⟩ := MulAction.surjective g b
  rw [hc]
  exact Finsupp.mapDomain_apply_of_injective (MulAction.injective g) _ _

private theorem generatorSum_move {c : A → B →₀ ℤ} (hc : ∀ (g : G) a b, c (g • a) (g • b) = c a b) (g : G)
    (n : A →₀ ℕ) : trivial_of_quartic_vanish c (move g n) = move g (trivial_of_quartic_vanish c n) := by
  induction n using Finsupp.induction_linear with
  | zero => simp [trivial_of_quartic_vanish]
  | add n n' hn hn' => simp only [map_add, trivial_add2, hn, hn']
  | single a k => rw [move_single2, trivial_single, trivial_single, map_nsmul, move_generator hc]

omit [MulAction G B] in
private theorem valueSum_move {γ : A → ℝ} (hγ : ∀ (g : G) a, γ (g • a) = γ a) (g : G) (n : A →₀ ℕ) :
    weightSum γ (move g n) = weightSum γ n := by
  induction n using Finsupp.induction_linear with
  | zero => simp
  | add n n' hn hn' => simp only [map_add, weightedValueSum_add, hn, hn']
  | single a k => rw [move_single2, weightedValueSum_single, weightedValueSum_single, hγ]

private theorem valueSum_nonpos_of_orbitDifferences {c : A → B →₀ ℤ} {γ : A → ℝ}
    (hc : ∀ (g : G) a b, c (g • a) (g • b) = c a b) (hγ : ∀ (g : G) a, γ (g • a) = γ a)
    (hWeightNonpos : ∀ n : A →₀ ℕ, trivial_of_quartic_vanish c n = 0 → weightSum γ n ≤ 0)
    {s : Set G} {H : Subgroup G} [Fintype H] (hs : s ⊆ H) {n : A →₀ ℕ} (hn : trivial_of_quartic_vanish c n ∈ orbitDifferences B s) :
    weightSum γ n ≤ 0 := by
  have hTraceValueZero : trivial_of_quartic_vanish c (trace H n) = 0 := by
    rw [← trace_eq_zero_of_mem_orbitDifferences hs hn, trace_apply2, trace_apply2]
    exact (map_sum (generatorSumHom c) _ _).trans (Finset.sum_congr rfl fun h _ => generatorSum_move hc h n)
  have hTrace4 : weightSum γ (trace H n) = Fintype.card H * weightSum γ n := by
    rw [trace_apply2, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact (map_sum (valueSumHom γ) _ _).trans (Finset.sum_congr rfl fun h _ => valueSum_move hγ h n)
  have hcard : (0 : ℝ) < Fintype.card H := Nat.cast_pos.2 Fintype.card_pos
  exact nonpos_of_mul_nonpos_right (hTrace4 ▸ hWeightNonpos _ hTraceValueZero) hcard

omit [MulAction G A] in
private noncomputable def reachableCone (G : Type*) [Group G] [MulAction G B] (c : A → B →₀ ℤ) (γ : A → ℝ) :
    AddSubmonoid ((B →₀ ℤ) × ℝ) where
  carrier := {x | ∃ (s : Finset G) (n : A →₀ ℕ), trivial_of_quartic_vanish c n - x.1 ∈ orbitDifferences B (s : Set G) ∧
      weightSum γ n = x.2}
  zero_mem' := ⟨∅, 0, by simp [trivial_of_quartic_vanish], by simp [weightSum]⟩
  add_mem' := by
    classical
    rintro x y ⟨s, n, hn, hn'⟩ ⟨t, m, hm, hm'⟩
    refine ⟨s ∪ t, n + m, ?_, by rw [weightedValueSum_add, hn', hm', Prod.snd_add]⟩
    rw [trivial_add2, Prod.fst_add, add_sub_add_comm, Finset.coe_union]
    exact add_mem (orbitDifferences_mono Set.subset_union_left hn) (orbitDifferences_mono Set.subset_union_right hm)

omit [MulAction G A] in
private theorem generator_pair_mem (c : A → B →₀ ℤ) (γ : A → ℝ) (n : A →₀ ℕ) :
    (trivial_of_quartic_vanish c n, weightSum γ n) ∈ reachableCone G c γ :=
  ⟨∅, n, by simp, rfl⟩

omit [MulAction G A] in
private theorem orbit_difference_pair_mem (c : A → B →₀ ℤ) (γ : A → ℝ) (g : G) (b : B) :
    (Finsupp.single b 1 - Finsupp.single (g • b) 1, (0 : ℝ)) ∈ reachableCone G c γ :=
  ⟨{g}, 0, AddSubgroup.subset_closure ⟨g, by simp, b, by simp [trivial_of_quartic_vanish]⟩, by simp [weightSum]⟩

end Symmetry

theorem exists_invariant_majorant {G : Type*} [Group G] [MulAction G A] [MulAction G B]
    (hG : ∀ s : Finset G, Finite (Subgroup.closure (s : Set G)))
    (c : A → B →₀ ℤ) (γ : A → ℝ)
    (hc : ∀ (g : G) a b, c (g • a) (g • b) = c a b) (hγ : ∀ (g : G) a, γ (g • a) = γ a)
    (hWeightNonpos : ∀ n : A →₀ ℕ, trivial_of_quartic_vanish c n = 0 → (n.sum fun a k => (k : ℝ) * γ a) ≤ 0)
    (pos : ∀ b, ∃ n, trivial_of_quartic_vanish c n = Finsupp.single b 1) (neg : ∀ b, ∃ n, trivial_of_quartic_vanish c n =
        -Finsupp.single b 1) :
    ∃ f : B → ℝ, (∀ a, γ a ≤ (c a).sum fun b k => (k : ℝ) * f b) ∧ ∀ (g : G) b, f (g • b) = f b := by
  have hTrace4 : NoPositiveVertical (reachableCone G c γ) := by
    rintro t ⟨s, n, hn, rfl⟩
    have := hG s
    have := Fintype.ofFinite (Subgroup.closure (s : Set G))
    exact valueSum_nonpos_of_orbitDifferences hc hγ hWeightNonpos Subgroup.subset_closure (by simpa using hn)
  have hExistsPair : ∀ v, ∃ t, (v, t) ∈ reachableCone G c γ := fun v => by
    obtain ⟨n, rfl⟩ := surjective_of_signed_basis pos neg v
    exact ⟨_, generator_pair_mem c γ n⟩
  obtain ⟨F, hF⟩ := hTrace4.exists_bound_addHom hExistsPair
  have hSmulSingleLe : ∀ (g : G) b, F (Finsupp.single (g • b) 1) ≤ F (Finsupp.single b 1) := fun g b => by
    simpa using hF _ _ (orbit_difference_pair_mem c γ g b)
  refine ⟨fun b => F (Finsupp.single b 1), fun a => ?_, fun g b => le_antisymm (hSmulSingleLe g b) ?_⟩
  · rw [← addHom_eq_sum_basis]
    simpa [trivial_single, weightedValueSum_single] using hF _ _ (generator_pair_mem c γ (Finsupp.single a 1))
  · simpa using hSmulSingleLe g⁻¹ (g • b)

end AuxiliaryTheory.AdditiveSeparation
