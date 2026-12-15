/- Reading edition
Constructs finite coset representatives and multiplicity layers, then transfers optimality
and component properties through subgroup orbits to bound the number of optimal sets.
-/

import P.SpecialPoints.O.OptimalityUnderFiniteIndexDescent

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.B.LayeredIndex
open Set Pointwise
variable {G A ι : Type} [Group G] {Λ Γ H : Subgroup G} {T T' : Finset G} {j j' δ m : ℕ}

theorem exists_coset_reps_card_eq_index (h : ∀ γ ∈ Λ, ∃ t ∈ T, t⁻¹ * γ ∈ Γ) : ∃ (Q : Type) (_ : Fintype Q) (o : Q → G), Fintype.card Q ≤ T.card ∧
    (Γ.subgroupOf Λ).index = Fintype.card Q ∧ (∀ q, o q ∈ Λ) ∧ (∀ μ ∈ Λ, ∃ q, (o q)⁻¹ * μ ∈ Γ) ∧ ∀ q q', (o q)⁻¹ * o q' ∈ Γ → q = q' := by
  have k : ∀ q q' : Λ ⧸ Γ.subgroupOf Λ, (q.out.1)⁻¹ * q'.out.1 ∈ Γ → q = q' := fun q q' e =>
    (QuotientGroup.out_eq' q).symm.trans ((QuotientGroup.eq.2 (by exact e)).trans (QuotientGroup.out_eq' q'))
  choose t t1 t2 using fun q : Λ ⧸ Γ.subgroupOf Λ => h _ q.out.2
  have i : Function.Injective fun q => (⟨t q, t1 q⟩ : T) := fun q q' e => k q q' (by
    have := mul_mem (inv_mem (t2 q)) (t2 q')
    rwa [← show t q = t q' from congrArg Subtype.val e, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at this)
  let _ := Fintype.ofInjective _ i
  exact ⟨_, inferInstance, fun q : Λ ⧸ Γ.subgroupOf Λ => q.out.1, (Fintype.card_le_of_injective _ i).trans_eq (Fintype.card_coe T),
    Nat.card_eq_fintype_card, fun q => q.out.2, fun μ u => ⟨QuotientGroup.mk ⟨μ, u⟩, (QuotientGroup.eq.1
      (QuotientGroup.out_eq' (QuotientGroup.mk ⟨μ, u⟩ : Λ ⧸ Γ.subgroupOf Λ)) :)⟩, k⟩
theorem exists_intermediate_subgroup_eq_product (a : Γ ≤ H) (b : Λ ≤ H) (n : ∀ γ ∈ H, ∀ β ∈ Λ, γ * β * γ⁻¹ ∈ Λ) :
    ∃ P, Γ ≤ P ∧ Λ ≤ P ∧ P ≤ H ∧ ∀ μ ∈ P, ∃ β ∈ Λ, ∃ γ ∈ Γ, μ = β * γ :=
  ⟨⟨⟨⟨{μ | ∃ β ∈ Λ, ∃ γ ∈ Γ, μ = β * γ}, by
      rintro _ _ ⟨β, u, γ, v, rfl⟩ ⟨β', u', γ', v', rfl⟩
      exact ⟨_, mul_mem u (n γ (a v) β' u'), _, mul_mem v v', by group⟩⟩, 1, one_mem _, 1, one_mem _, (one_mul 1).symm⟩, by
      rintro _ ⟨β, u, γ, v, rfl⟩
      exact ⟨_, n _ (a (inv_mem v)) _ (inv_mem u), _, inv_mem v, by group⟩⟩,
    fun γ v => ⟨1, one_mem _, γ, v, (one_mul γ).symm⟩, fun β u => ⟨β, u, 1, one_mem _, (mul_one β).symm⟩, by
      rintro _ ⟨β, u, γ, v, rfl⟩
      exact mul_mem (b u) (a v), fun _ => id⟩
def multiplicityLayer [Fintype ι] (f : ι → Set A) (m : ℕ) : Set A := ⋃ B ∈ (Finset.univ : Finset ι).powersetCard m, ⋂₀ (f '' (B : Set ι))
theorem mem_multiplicity_layer_iff [Fintype ι] {f : ι → Set A} {x : A} : x ∈ multiplicityLayer f m ↔ ∃ B : Finset ι, B.card = m ∧ ∀ i ∈ B, x ∈ f i := by simp [multiplicityLayer]
theorem mem_layer_of_injective_matching [Fintype ι] {f : ι → Set A} {x x' : A} (R : ι → ι → Prop) (a : ∀ i, x ∈ f i → ∃ i', R i i' ∧ x' ∈ f i')
    (b : ∀ i₁ i₂ i', R i₁ i' → R i₂ i' → i₁ = i₂) (h : x ∈ multiplicityLayer f m) : x' ∈ multiplicityLayer f m := by
  classical
  obtain ⟨B, rfl, k⟩ := mem_multiplicity_layer_iff.1 h
  choose! φ p q using a
  exact mem_multiplicity_layer_iff.2 ⟨B.image φ, Finset.card_image_of_injOn fun i u i' v e => b _ _ _ (p i (k i u)) (e ▸ p i' (k i' v)),
    Finset.forall_mem_image.2 fun i u => q i (k i u)⟩
variable [MulAction G A] {C C' C₁ S S' S₁ : Set A → Prop} {K K' K₁ : ℕ → Set A → Prop} {V W Y Z y : Set A}
theorem gamma_orbit_mono (l : Γ ≤ Λ) : hbMem Γ W ⊆ hbMem Λ W := fun _ ⟨γ, a, b⟩ => ⟨γ, l a, b⟩
namespace DescentData
variable (q : DescentData Λ T j C C' S S' K K')
include q
theorem closed_union_and_irreducible_subset (s : Finset ι) {f : ι → Set A} (h : ∀ i ∈ s, C (f i)) :
    C (⋃ i ∈ s, f i) ∧ ∀ W, ShiftedBaseIndex C W → W ⊆ ⋃ i ∈ s, f i → ∃ i ∈ s, W ⊆ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using q.emp, fun W w l => absurd (by simpa using l) w.2.1.ne_empty⟩
  | insert a s _ i =>
    obtain ⟨c, k⟩ := i fun i m => h i (Finset.mem_insert_of_mem m)
    have m := Finset.mem_insert_self a s
    rw [Finset.set_biUnion_insert]
    exact ⟨q.un _ _ (h a m) c, fun W w l => (w.2.2 _ _ (h a m) c l).elim (fun l => ⟨a, m, l⟩) fun l =>
      (k W w l).imp fun _ u => ⟨Finset.mem_insert_of_mem u.1, u.2⟩⟩
theorem exists_irreducible_lift_containing (w : ShiftedBaseIndex C y) (c : ShiftedBaseIndex C' Y) (l : y ⊆ Y) : ∃ u, ShiftedBaseIndex C u ∧ y ⊆ u ∧ hbMem Λ u = Y := by
  obtain ⟨u, a, rfl⟩ := q.composeLeft c
  obtain ⟨t, m, g⟩ := q.selectionMatrix w a.1 l
  exact ⟨_, q.irreducible_smul (q.t t m) a, g, gammaOrbit_smul (q.t t m)⟩
theorem translateWitt (w : ShiftedBaseIndex C y) (c : ShiftedBaseIndex C Y) (e : hbMem Λ y = hbMem Λ Y) : ∃ t ∈ T, y = t • Y := (q.selectionMatrix w c.1 (subset_gamma_orbit.trans_eq e)).imp fun t k =>
  ⟨k.1, k.2.antisymm (q.inj (q.irreducible_smul (q.t t k.1) c) w.1 k.2 ((gammaOrbit_smul (q.t t k.1)).trans e.symm).subset)⟩
theorem lift (v : C' V) (o : IsOptimal2 C' S' V W) : ∃ y, IsOptimal2 C S V y ∧ hbMem Λ y = W := by
  obtain ⟨y, a, rfl⟩ := q.composeLeft o.1
  exact ⟨y, ⟨a, subset_gamma_orbit.trans o.2.1, fun W' b c d => q.defect_gamma_orbit a ▸ q.defect_gamma_orbit b ▸ o.2.2 _ (q.sbo b) (q.lowerTail b a.1 c) ((gammaOrbit_mono d).trans (q.inv v))⟩, rfl⟩
theorem exists_local_minimal_denominator (w : ShiftedBaseIndex C y) (l : IsLeast {Y | S Y ∧ y ⊆ Y} Z) : IsLeast {Y | S' Y ∧ hbMem Λ y ⊆ Y} (hbMem Λ Z) :=
  ⟨⟨(q.sp _).2 ⟨_, l.1.1, rfl⟩, gammaOrbit_mono l.1.2⟩, fun Y ⟨a, b⟩ => by
    obtain ⟨Y₀, c, rfl⟩ := (q.sp _).1 a
    obtain ⟨t, h, g⟩ := q.selectionMatrix w (q.stable_spec c).1 (subset_gamma_orbit.trans b)
    exact (gammaOrbit_mono (l.2 ⟨(q.stable_spec c).2 t (q.t t h), g⟩)).trans_eq (gammaOrbit_smul (q.t t h))⟩
theorem bounded_sinter_finset_image {f : ι → Set A} (k : ∀ i, K δ (f i)) {B : Finset ι} (n : 0 < B.card) : K δ (⋂₀ (f '' (B : Set ι))) :=
  q.interMem ((Finset.card_pos.1 n).to_set.image _) (by rintro _ ⟨i, -, rfl⟩; exact k i)
theorem opt [Fintype ι] {f : ι → Set A} (k : ∀ i, K δ (f i)) (i₀ : ι) (o : IsOptimal2 C S (f i₀) y) (v : ∀ m, hbMem Λ (multiplicityLayer f m) ⊆ multiplicityLayer f m) :
    ∃ m, 0 < m ∧ m ≤ Fintype.card ι ∧ IsOptimal2 C' S' (multiplicityLayer f m) (hbMem Λ y) := by
  classical
  obtain ⟨B₀, b₀⟩ : ∃ B₀ : Finset ι, ∀ i, i ∈ B₀ ↔ y ⊆ f i := ⟨Finset.univ.filter (y ⊆ f ·), by simp⟩
  have n := Finset.card_pos.2 ⟨i₀, (b₀ _).2 o.2.1⟩
  refine ⟨B₀.card, n, B₀.card_le_univ, q.sbo o.1, (gammaOrbit_mono fun x h => mem_multiplicity_layer_iff.2 ⟨B₀, rfl, fun i m => (b₀ i).1 m h⟩).trans (v _),
    fun Y c d e => ?_⟩
  obtain ⟨u, u1, g, rfl⟩ := q.exists_irreducible_lift_containing o.1 c (subset_gamma_orbit.trans d.1)
  obtain ⟨B, b, l⟩ := (q.closed_union_and_irreducible_subset _ fun B b => q.c.hcAux7 (q.bounded_sinter_finset_image k (n.trans_eq (Finset.mem_powersetCard.1 b).2.symm))).2 _ u1 (subset_gamma_orbit.trans e)
  obtain rfl : B = B₀ := Finset.eq_of_subset_of_card_le (fun i h => (b₀ i).2 (g.trans (l.trans (sInter_subset_of_mem ⟨i, h, rfl⟩))))
    (Finset.mem_powersetCard.1 b).2.ge
  rw [q.defect_gamma_orbit o.1, q.defect_gamma_orbit u1]
  exact o.2.2 _ u1 ⟨g, fun z => d.2 (gammaOrbit_mono z)⟩ (l.trans (sInter_subset_of_mem ⟨i₀, (b₀ _).2 o.2.1, rfl⟩))
theorem comp (p : DescentData Γ T' j' C C₁ S S₁ K K₁) (w : ShiftedBaseIndex C y) (le : Γ ≤ Λ) (z : ∀ Y, C₁ Y → Y ⊆ Z → hbMem Λ Y ⊆ Z)
    (h : Maximal (fun Y => ShiftedBaseIndex C' Y ∧ Y ⊆ Z) (hbMem Λ y)) : Maximal (fun Y => ShiftedBaseIndex C₁ Y ∧ Y ⊆ Z) (hbMem Γ y) :=
  ⟨⟨p.sbo w, (gamma_orbit_mono le).trans h.1.2⟩, fun Y c d => by
    obtain ⟨u, u1, g, rfl⟩ := p.exists_irreducible_lift_containing w c.1 (subset_gamma_orbit.trans d)
    exact gammaOrbit_mono (q.inj u1 w.1 g (h.2 ⟨q.sbo u1, (gammaOrbit_mono subset_gamma_orbit).trans (z _ c.1.1 c.2)⟩ (gammaOrbit_mono g)))⟩
theorem left_independent_input_proof {𝒪 : Set (Set A)} {U : ℕ → Set A} {c ω : ℕ}
    (a : ∀ W ∈ 𝒪, ∃ y, ShiftedBaseIndex C y ∧ hbMem Γ y = W ∧ ∃ m ∈ Finset.Icc 1 c, IsOptimal2 C' S' (U m) (hbMem Λ y))
    (h : ∀ m ∈ Finset.Icc 1 c, {W | IsOptimal2 C' S' (U m) W}.Finite ∧ {W | IsOptimal2 C' S' (U m) W}.ncard ≤ ω) :
    𝒪.Finite ∧ 𝒪.ncard ≤ c * (T.card * ω) := by
  classical
  choose! f f1 f2 using fun W => q.composeLeft (W := W)
  choose! s hs using fun m l => (h m l).1.exists_finset_coe
  have l : 𝒪 ⊆ (Finset.Icc 1 c).biUnion fun m => T.image₂ (fun t W => hbMem Γ (t • f W)) (s m) := fun W o => by
    obtain ⟨y, w, rfl, m, b, e⟩ := a W o
    obtain ⟨t, u, g⟩ := q.translateWitt w (f1 _ e.1) (f2 _ e.1).symm
    exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨m, b, Finset.mem_image₂.2 ⟨t, u, _, (hs m b).ge e, congrArg _ g.symm⟩⟩)
  refine ⟨(Finset.finite_toSet _).subset l, ((ncard_le_ncard l).trans_eq (ncard_coe_finset _)).trans
    ((Finset.card_biUnion_le_card_mul _ _ (T.card * ω) fun m b => (Finset.card_image₂_le _ _ _).trans (Nat.mul_le_mul_left _ ?_)).trans_eq
      (by simp))⟩
  rw [← ncard_coe_finset, hs m b]
  exact (h m b).2
end DescentData
end PureShimuraBounds2.B.LayeredIndex
