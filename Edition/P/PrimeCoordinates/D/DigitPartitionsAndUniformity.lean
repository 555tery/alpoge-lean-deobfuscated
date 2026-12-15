/- Reading edition
Shows that invertible linear and digitwise transformations preserve partitions modulo each
power of p, and derives independence and uniformity results for coordinate families.
-/

module

public import P.PrimeCoordinates.D.DigitLinearFormsAndProjectiveSteps
public import P.Auxiliary.F.FiniteSumsInFlatMetricSubcones

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace

section ExtendedIndex
variable {τ Γ Δ Θ : Type} [Fintype τ] [DecidableEq τ] [Fintype Γ] {e : τ → SampleDomain → Γ}

omit [Fintype τ] [DecidableEq τ] in
theorem Uniform2.surjective {Z : SampleDomain → Γ} (h : Uniform2 Z) : Function.Surjective Z := fun c => by
  by_contra hc
  have : Nonempty Γ := ⟨c⟩
  have e := h.2 c
  rw [prob, Set.eq_empty_of_forall_notMem (s := {ω | Z ω = c}) fun ω hω => hc ⟨ω, hω⟩, measureReal_empty] at e
  exact (one_div_pos.2 (Nat.cast_pos.2 Fintype.card_pos)).ne e

omit [Fintype τ] [DecidableEq τ] in
theorem Uniform2.of_same_fibers {Z Z' : SampleDomain → Γ} (h : Uniform2 Z) (e : ∀ ω ω', Z ω = Z ω' ↔ Z' ω = Z' ω') : Uniform2 Z' := by
  obtain ⟨r, hr⟩ := h.surjective.hasRightInverse
  have inj : Function.Injective (Z' ∘ r) := fun a b hab => by rw [← hr a, ← hr b]; exact (e _ _).2 hab
  have : Z' = Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj) ∘ Z :=
    funext fun ω => (e _ _).1 (hr (Z ω)).symm
  rw [this]
  exact h.comp (uniform_fibers_equiv _)

theorem nondegenerate_split_family (he : Uniform2 fun ω a => e a ω) (P : τ → Prop) [DecidablePred P] :
    Uniform2 (pair2 (fun ω (a : {a // P a}) => e a ω) fun ω (a : {a // ¬P a}) => e a ω) :=
  he.comp (uniform_fibers_equiv (Equiv.piEquivPiSubtypeProd P fun _ => Γ))

theorem indep_of_complementary_coordinates (he : Uniform2 fun ω a => e a ω) (P : τ → Prop) {Z : SampleDomain → Δ} {Z' : SampleDomain → Θ}
    (hDataZ : ∀ ω ω', (∀ a, P a → e a ω = e a ω') → Z ω = Z ω')
    (hZ' : ∀ ω ω', (∀ a, ¬P a → e a ω = e a ω') → Z' ω = Z' ω') : Indep Z Z' := by
  classical
  exact (nondegenerate_pair_iff.1 (nondegenerate_split_family he P)).2.2.mono (fun ω ω' h => hDataZ ω ω' fun a ha => congrFun h ⟨a, ha⟩)
    fun ω ω' h => hZ' ω ω' fun a ha => congrFun h ⟨a, ha⟩

omit [Fintype τ] [DecidableEq τ] in
theorem nondegenerate_fin_two_iff_pair {E₁ E₂ : SampleDomain → Γ} : (Uniform2 fun ω α => ![E₁, E₂] α ω) ↔ Uniform2 (pair2 E₁ E₂) := by
  refine ⟨fun h => h.comp (uniform_fibers_equiv (finTwoArrowEquiv Γ)), fun h => ?_⟩
  convert h.comp (uniform_fibers_equiv (finTwoArrowEquiv Γ).symm) using 1
  funext ω α
  fin_cases α <;> rfl

variable {K : Type} [Field K] {W : EquivariantModel K} [W.IsDense]
theorem partitionElement_eq_boxSum (he : Uniform2 fun ω a => e a ω) (s : Finset τ) {Z : SampleDomain → Δ}
    (hDataZ : ∀ ω ω', Z ω = Z ω' ↔ ∀ a ∈ s, e a ω = e a ω') : partitionValue W Z = coneSum s fun a => partitionValue W (e a) := by
  obtain ⟨exists_uniform_multiplier_of_lifts, ind⟩ := nondegenerate_family_iff.1 he
  obtain ⟨𝒦, flat, mem, -⟩ := exists_flatSubcone_of_indep (W := W) ind fun a =>
      ⟨polar_partitionElement (exists_uniform_multiplier_of_lifts a).1, partitionElement_fixedByStabilizer
      (exists_uniform_multiplier_of_lifts a).1⟩
  have key : partitionValue W (fun ω (a : s) => e a ω) = coneSum s fun a => partitionValue W (e a) := by
    clear hDataZ
    induction s using Finset.induction_on with
    | empty =>
      rw [finsetBoxSum_empty, ← partitionElement_const (W := W) ()]
      exact partitionElement_eq_of_refines (fun _ _ _ => Subsingleton.elim _ _) fun _ _ _ => rfl
    | insert a s ha ih =>
      rw [finset_box_sum_insert_of_flat flat ha fun b _ => mem b, ← ih, ← (partitionElement_pair_of_indep
          (indep_of_complementary_coordinates he (· = a) (fun _ _ h => h a rfl)
        fun _ _ h => funext fun b : s => h b fun hb => ha (hb ▸ b.2))).1]
      refine partitionElement_eq_of_refines (fun ω ω' h => funext fun b => ?_) fun ω ω' h => Prod.ext
        (congrFun h ⟨a, Finset.mem_insert_self a s⟩) (funext fun b => congrFun h ⟨b, Finset.mem_insert_of_mem b.2⟩)
      rcases Finset.mem_insert.1 b.2 with hb | hb
      · rw [hb]; exact congrArg Prod.fst h
      · exact congrFun (congrArg Prod.snd h) ⟨b, hb⟩
  rw [← key]
  exact partitionElement_eq_of_refines (fun ω ω' h => (hDataZ ω ω').2 fun a ha => congrFun h ⟨a, ha⟩)
    fun ω ω' h => funext fun a => (hDataZ ω ω').1 h a a.2

omit [Fintype τ] [DecidableEq τ] [Fintype Γ] in
theorem gram_pair_of_indep_fixed {Z : SampleDomain → Δ} {Z' : SampleDomain → Θ} (h : Indep Z Z') {y : W.M.F} (hy : Invariant2 Z y) :
    pairing2 y (partitionValue W (pair2 Z Z')) = pairing2 y (partitionValue W Z) ∧ pairing2 y (partitionValue W Z') = 0 := by
  have zero : InFixedPolar (0 : W.M.F) := fun u _ => (inner_zero_left2 u).le
  have prod := (indep_product_formulas h.symm (polar_partitionElement h.2.1) zero
      (by simpa using polar_partitionElement h.2.1) (partitionElement_fixedByStabilizer h.2.1)
    (stabilizer_fixed_closed_subcone Z').1.zero (partitionElement_fixedByStabilizer h.1) hy).2.1
  refine ⟨?_, by rw [inner_comm, gram_eq_zero_of_indep h.symm (polar_partitionElement h.2.1)
      (partitionElement_fixedByStabilizer h.2.1) hy]⟩
  rw [(partitionElement_pair_of_indep h).1, box_comm, inner_comm, inner_comm y]
  simpa using prod
end ExtendedIndex

section Frames
variable {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] {n : ℕ}

theorem residue_eq_iff_digits_eq {i : ℕ} (hi : i ≤ n) (x y : ZMod (p ^ n)) :
    reduce2 p i x = reduce2 p i y ↔ ∀ k < i, slotCompression p k x = slotCompression p k y := by
  refine ⟨fun h k hk => by rw [← digit_reduce hk hi, h, digit_reduce hk hi], fun h => (digits_bijective i).1 ?_⟩
  funext k
  simp only [digit_reduce k.2 hi, h k k.2]

def digitwiseLinearCombination (a : σ → ZMod (p ^ n)) (E : σ → SampleDomain → ZMod (p ^ n)) : SampleDomain → ZMod (p ^ n) := fun ω =>
  (Equiv.ofBijective _ (digits_bijective n)).symm fun i : Fin n => digitLinearCombination i a E ω
theorem digit_digitwiseLinearCombination (a : σ → ZMod (p ^ n)) (E : σ → SampleDomain → ZMod (p ^ n)) {i : ℕ} (hi : i < n) :
    slotCompression p i ∘ digitwiseLinearCombination a E = digitLinearCombination i a E := funext fun ω =>
  congrFun ((Equiv.ofBijective _ (digits_bijective n)).apply_symm_apply fun i : Fin n => digitLinearCombination i a E ω) ⟨i, hi⟩

def SameResiduePartitions (E L : σ → SampleDomain → ZMod (p ^ n)) : Prop := ∀ i ≤ n, ∀ ω ω',
  (∀ α, reduce2 p i (E α ω) = reduce2 p i (E α ω')) ↔ ∀ α, reduce2 p i (L α ω) = reduce2 p i (L α ω')

variable [DecidableEq σ] {E L : σ → SampleDomain → ZMod (p ^ n)}
omit [Fintype σ] [DecidableEq σ] in
theorem SameResiduePartitions.nsmul_eq_zero_of_mem_kernel (h : SameResiduePartitions E L) (ω ω' : SampleDomain) :
    (fun α => E α ω) = (fun α => E α ω') ↔ (fun α => L α ω) = fun α => L α ω' := by
  simpa only [reduce_self, funext_iff] using h n le_rfl ω ω'
theorem SameResiduePartitions.exists_uniform_multiplier_of_lifts (h : SameResiduePartitions E L) (hE : Uniform2 fun ω α =>
    E α ω) : Uniform2 fun ω α => L α ω := hE.of_same_fibers h.nsmul_eq_zero_of_mem_kernel

private theorem eq_iff_unit_matrix_sums_eq {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {g : Matrix σ σ R} (hg : IsUnit g)
    (x y : σ → S) : (∀ α, x α = y α) ↔ ∀ α, ∑ β, φ (g α β) * x β = ∑ β, φ (g α β) * y β :=
  ⟨fun h α => by simp only [h], fun h => congrFun
    (Matrix.mulVec_injective_of_isUnit (hg.map φ.mapMatrix) (funext h))⟩

theorem same_residue_partitions_linear (E : σ → SampleDomain → ZMod (p ^ n)) {g : Matrix σ σ (ZMod (p ^ n))} (hg : IsUnit g) :
    SameResiduePartitions E fun α => ratio_scalar_descends (g α) E := fun i hi ω ω' => by
  simpa only [reduce_eq_castHom hi, ratio_scalar_descends, map_sum, map_mul] using eq_iff_unit_matrix_sums_eq
      (ZMod.castHom (pow_dvd_pow p hi) _) hg _ _

theorem digit_zero_eq_castHom (x : ZMod (p ^ (n + 1))) :
    slotCompression p 0 x = ZMod.castHom (dvd_pow_self p n.succ_ne_zero) (ZMod p) x := by
  simp [slotCompression]

theorem same_residue_partitions_digitwise (E : σ → SampleDomain → ZMod (p ^ (n + 1))) {g : Matrix σ σ (ZMod (p ^ (n +
    1)))} (hg : IsUnit g) :
    SameResiduePartitions E fun α => digitwiseLinearCombination (g α) E := fun i hi ω ω' => by
  simp only [residue_eq_iff_digits_eq hi]
  rw [forall_comm, forall_comm (α := σ)]
  refine forall_congr' fun k => ?_
  rw [forall_comm, forall_comm (α := σ)]
  refine forall_congr' fun hk => ?_
  have dg := fun α ω => congrFun (digit_digitwiseLinearCombination (g α) E (hk.trans_le hi)) ω
  simp only [Function.comp_apply] at dg
  simpa only [dg, digitLinearCombination, ratio_scalar_descends, digit_zero_eq_castHom,
      Function.comp_apply] using eq_iff_unit_matrix_sums_eq _ hg _ _

theorem nondegenerate_digit_family (hE : Uniform2 fun ω α => E α ω) :
    Uniform2 fun ω (a : σ × Fin n) => (slotCompression p a.2 ∘ E a.1) ω :=
  hE.comp (uniform_fibers_equiv ((Equiv.arrowCongr (Equiv.refl σ) (Equiv.ofBijective _ (digits_bijective n))).trans
    (Equiv.curry σ (Fin n) (ZMod p)).symm))
end Frames

end AuxiliaryTheory.PrimeCoordinates
