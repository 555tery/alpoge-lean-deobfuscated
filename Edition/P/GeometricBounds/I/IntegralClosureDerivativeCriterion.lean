/- Reading edition
Characterizes when a standard filtration ring over an algebraically closed field is
integrally closed by the nonvanishing at every character of the second partial derivative
of a monic pair relation for some perturbed generator pair.
-/

import P.GeometricBounds.F.FiltrationTheoremDependencies
import P.GeometricBounds.L.LaurentFiltrationBaseChangeAndDescent
import P.GeometricBounds.S.StandardFiltrationRing
import P.GeometricBounds.P.PerturbedPoleGenerators
import P.GeometricBounds.G.GridAvoidanceForAffineForms

noncomputable section

open scoped LaurentSeries


namespace ArithmeticCore.MilnorWood2.Genus2.IntegralClosureDerivativeCriterion

open LaurentFiltrations PerturbedPoleGenerators BoundedSpecialisation2

variable {L : Type} [Field L] {g : ℕ}

def ringGenerator (C : SaturatedFiltration L g) (j : ℕ) : C.ring := ⟨C.f j, Algebra.subset_adjoin ⟨j, rfl⟩⟩

theorem perturbedPoleOdd_mk_eq (C : SaturatedFiltration L g) {N : ℕ} (t : Fin (4 * g + 1) → Fin (N + 1)) :
    (⟨perturbedPoleOdd C t, perturbedPoleOdd_mem_ring t⟩ : C.ring) = ringGenerator C (4 * g + 1) + ∑ j, ((t j : ℕ) : L) • ringGenerator C j := by
  apply Subtype.ext
  simp only [perturbedPoleOdd, ringGenerator, Subalgebra.coe_add]
  congr 1
  rw [AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Genus2.smul_eq_algebraMap_mul]
  exact (Algebra.smul_def _ _).symm

theorem perturbedPoleEven_mk_eq (C : SaturatedFiltration L g) {N : ℕ} (u : Fin (4 * g) → Fin (N + 1)) :
    (⟨perturbedPoleEven C u, perturbedPoleEven_mem_ring u⟩ : C.ring) = ringGenerator C (4 * g) + ∑ j, ((u j : ℕ) : L) • ringGenerator C j := by
  apply Subtype.ext
  simp only [perturbedPoleEven, ringGenerator, Subalgebra.coe_add]
  congr 1
  rw [AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Genus2.smul_eq_algebraMap_mul]
  exact (Algebra.smul_def _ _).symm

theorem sub_algHom_mem_span_gens {C : SaturatedFiltration L g} (hC : C.IsStandard) (χ : C.ring →ₐ[L] L) (x : C.ring) :
    x - algebraMap L C.ring (χ x) ∈ Ideal.span (Set.range fun j : Fin (4 * g + 2) =>
      ringGenerator C j - algebraMap L C.ring (χ (ringGenerator C j))) := by
  obtain ⟨x, hx⟩ := x
  have hx' : x ∈ Algebra.adjoin L (C.f '' Set.Iic (4 * g + 1)) := StandardFiltrationRing.ring_eq_adjoin_initial_segment hC ▸ hx
  induction hx' using Algebra.adjoin_induction with
  | mem x h =>
    obtain ⟨j, hj, rfl⟩ := h
    refine Ideal.subset_span ⟨⟨j, by simp at hj; omega⟩, rfl⟩
  | algebraMap r =>
    have : (⟨algebraMap L L⸨X⸩ r, hx⟩ : C.ring) = algebraMap L C.ring r := rfl
    rw [this, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
    exact Ideal.zero_mem _
  | add x y hx1 hy1 ihx ihy =>
    have hxr : x ∈ C.ring := StandardFiltrationRing.ring_eq_adjoin_initial_segment hC ▸ hx1
    have hyr : y ∈ C.ring := StandardFiltrationRing.ring_eq_adjoin_initial_segment hC ▸ hy1
    have e : (⟨x + y, hx⟩ : C.ring) = ⟨x, hxr⟩ + ⟨y, hyr⟩ := rfl
    rw [e, map_add, map_add, add_sub_add_comm]
    exact Ideal.add_mem _ (ihx hxr) (ihy hyr)
  | mul x y hx1 hy1 ihx ihy =>
    have hxr : x ∈ C.ring := StandardFiltrationRing.ring_eq_adjoin_initial_segment hC ▸ hx1
    have hyr : y ∈ C.ring := StandardFiltrationRing.ring_eq_adjoin_initial_segment hC ▸ hy1
    have e : (⟨x * y, hx⟩ : C.ring) = ⟨x, hxr⟩ * ⟨y, hyr⟩ := rfl
    have key : (⟨x, hxr⟩ : C.ring) * ⟨y, hyr⟩ - algebraMap L C.ring (χ (⟨x, hxr⟩ * ⟨y, hyr⟩)) =
        (⟨x, hxr⟩ - algebraMap L C.ring (χ ⟨x, hxr⟩)) * ⟨y, hyr⟩ +
          algebraMap L C.ring (χ ⟨x, hxr⟩) * (⟨y, hyr⟩ - algebraMap L C.ring (χ ⟨y, hyr⟩)) := by
      rw [map_mul, map_mul]; ring
    rw [e, key]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (ihx hxr)) (Ideal.mul_mem_left _ _ (ihy hyr))

theorem algHom_eq_of_eq_on_gens {C : SaturatedFiltration L g} (hC : C.IsStandard) {χ χ' : C.ring →ₐ[L] L}
    (h : ∀ j ≤ 4 * g + 1, χ' (ringGenerator C j) = χ (ringGenerator C j)) : χ' = χ := by
  ext x
  have hx := sub_algHom_mem_span_gens hC χ x
  have hKernelEq : Ideal.span (Set.range fun j : Fin (4 * g + 2) =>
      ringGenerator C j - algebraMap L C.ring (χ (ringGenerator C j))) ≤ RingHom.ker χ' := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    simp [RingHom.mem_ker, h j (by omega)]
  have := hKernelEq hx
  rw [RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero] at this
  exact this

theorem ker_algHom_le_span_gens {C : SaturatedFiltration L g} (hC : C.IsStandard) (χ : C.ring →ₐ[L] L) :
    RingHom.ker χ ≤ Ideal.span (Set.range fun j : Fin (4 * g + 2) =>
      ringGenerator C j - algebraMap L C.ring (χ (ringGenerator C j))) := by
  intro x hx
  have := sub_algHom_mem_span_gens hC χ x
  rwa [RingHom.mem_ker.1 hx, map_zero, sub_zero] at this

theorem exists_cotangent_scalar {A : Type} [CommRing A] [Algebra L A] (χ : A →ₐ[L] L) {y₀ : A}
    (hy₀ : y₀ ∈ RingHom.ker χ) (h : RingHom.ker χ ≤ Ideal.span {y₀} ⊔ RingHom.ker χ ^ 2) {x : A}
    (hx : x ∈ RingHom.ker χ) : ∃ c : L, x - algebraMap L A c * y₀ ∈ RingHom.ker χ ^ 2 := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (h hx)
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 ha
  refine ⟨χ r, ?_⟩
  have hr : r - algebraMap L A (χ r) ∈ RingHom.ker χ := by simp [RingHom.mem_ker]
  have e : r * y₀ + b - algebraMap L A (χ r) * y₀ = (r - algebraMap L A (χ r)) * y₀ + b := by ring
  rw [e]
  refine Ideal.add_mem _ ?_ hb
  rw [pow_two]
  exact Ideal.mul_mem_mul hr hy₀

theorem cotangent_gen_of_nonzero_mul {A : Type} [CommRing A] [Algebra L A] (χ : A →ₐ[L] L) {y₀ w : A}
    (hy₀ : y₀ ∈ RingHom.ker χ) (h : RingHom.ker χ ≤ Ideal.span {y₀} ⊔ RingHom.ker χ ^ 2) {k : L}
    (hk : k ≠ 0) (hw : w - algebraMap L A k * y₀ ∈ RingHom.ker χ ^ 2) :
    RingHom.ker χ ≤ Ideal.span {w} ⊔ RingHom.ker χ ^ 2 := by
  intro x hx
  obtain ⟨c, hc⟩ := exists_cotangent_scalar χ hy₀ h hx
  refine Submodule.mem_sup.2 ⟨algebraMap L A (c / k) * w,
    Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self w), x - algebraMap L A (c / k) * w, ?_, by ring⟩
  have e : x - algebraMap L A (c / k) * w =
      (x - algebraMap L A c * y₀) - algebraMap L A (c / k) * (w - algebraMap L A k * y₀) := by
    rw [mul_sub, ← mul_assoc, ← map_mul, div_mul_cancel₀ c hk]
    ring
  rw [e]
  exact Ideal.sub_mem _ hc (Ideal.mul_mem_left _ _ hw)

theorem isMonicPole_sub_const {a : ℕ} (ha : 0 < a) {y : L⸨X⸩} (hy : IsMonicPole a y) (r : L) :
    IsMonicPole a (y - algebraMap L L⸨X⸩ r) := by
  rw [Genus2.algebraMap_eq_single_zero]
  refine ⟨?_, fun n hn => ?_⟩
  · rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_of_ne (by omega), sub_zero, hy.1]
  · rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_of_ne (by omega), sub_zero, hy.2 n hn]

theorem ne_zero_and_order_of_isMonicPole2 {a : ℕ} {y : L⸨X⸩} (hy : IsMonicPole a y) :
    y ≠ 0 ∧ y.order = -(a : ℤ) := by
  have hNonzero : y ≠ 0 := fun h => by
    have h1 := hy.1
    rw [h, HahnSeries.coeff_zero] at h1
    exact zero_ne_one h1
  refine ⟨hNonzero, le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (by rw [hy.1]; exact one_ne_zero)) ?_⟩
  by_contra hlt
  push Not at hlt
  exact hNonzero (HahnSeries.coeff_order_eq_zero.1 (hy.2 _ hlt))

theorem isIntegrallyClosed_iff_pderiv_ne_zero [IsAlgClosed L] (hSR : SmoothPointCriterion)
    (hCAux7 : IntegralClosureAndPointCriteria) {C : SaturatedFiltration L g} (hC : C.IsStandard) (hg : 0 < g) {N : ℕ}
    (hN : ∀ i j : Fin (N + 1), ((i : ℕ) : L) = ((j : ℕ) : L) → i = j) (hgEq2 : 4 * g + 1 ≤ N)
    (F : (Fin (4 * g + 1) → Fin (N + 1)) → (Fin (4 * g) → Fin (N + 1)) → MvPolynomial (Fin 2) L)
    (hF : ∀ t u, IsMonicPairRelation (4 * g + 1) (4 * g) (perturbedPoleOdd C t) (perturbedPoleEven C u) (F t u)) :
    IsIntegrallyClosed C.ring ↔ ∀ χ : C.ring →ₐ[L] L, ∃ t u,
      MvPolynomial.eval ![χ ⟨perturbedPoleOdd C t, perturbedPoleOdd_mem_ring t⟩, χ ⟨perturbedPoleEven C u, perturbedPoleEven_mem_ring u⟩]
        (MvPolynomial.pderiv 1 (F t u)) ≠ 0 := by
  classical
  obtain ⟨h1, h2, h3⟩ := (hCAux7 g).1 L C hC
  have hcop : (4 * g + 1).Coprime (4 * g) := by simp
  have hSR' := fun t u => hSR L g (4 * g + 1) (4 * g) C ⟨perturbedPoleOdd C t, perturbedPoleOdd_mem_ring t⟩ ⟨perturbedPoleEven C u, perturbedPoleEven_mem_ring u⟩
    (F t u) hC (by omega) (by omega) hcop (perturbedPoleOdd_isMonicPole hC t) (perturbedPoleEven_isMonicPole hC u) (hF t u)
  constructor
  swap
  · intro h
    refine h1.2 fun χ => ?_
    obtain ⟨t, u, htu⟩ := h χ
    obtain ⟨-, hk⟩ := ((hSR' t u).2 χ).1 htu
    exact ⟨_, by simp [RingHom.mem_ker], hk⟩
  intro hComponentAux χ
  obtain ⟨y₀, hy₀, hKernelEq⟩ := h1.1 hComponentAux χ
  set e : ℕ → C.ring := fun j => ringGenerator C j - algebraMap L C.ring (χ (ringGenerator C j)) with heDef2
  have he : ∀ j, e j ∈ RingHom.ker χ := fun j => by simp [e, RingHom.mem_ker]
  choose c hc using fun j => exists_cotangent_scalar χ hy₀ hKernelEq (he j)
  have hc0 : ∃ j ≤ 4 * g + 1, c j ≠ 0 := by
    by_contra! imported_bound_spec
    apply h2 χ
    refine (ker_algHom_le_span_gens hC χ).trans ?_
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    have := hc j
    rw [imported_bound_spec j (by omega), map_zero, zero_mul, sub_zero] at this
    exact this
  obtain ⟨t, ht⟩ := exists_grid_point_nonvanishing (ι := Unit) hN {()} (by rw [Finset.card_singleton]; omega) (fun _ => c (4 * g + 1))
    (fun _ j => c j) (by
      intro _ _
      by_cases h : c (4 * g + 1) = 0
      · right
        obtain ⟨j, hj, hcj⟩ := hc0
        have hj' : j < 4 * g + 1 := lt_of_le_of_ne hj (by rintro rfl; exact hcj h)
        intro hWitness
        exact hcj (congrFun hWitness ⟨j, hj'⟩)
      · exact Or.inl h)
  have hk := ht () (Finset.mem_singleton_self _)
  set k := c (4 * g + 1) + ∑ j : Fin (4 * g + 1), c j * ((t j : ℕ) : L) with hkDef
  set y : C.ring := ⟨perturbedPoleOdd C t, perturbedPoleOdd_mem_ring t⟩ with hyDef
  set w := y - algebraMap L C.ring (χ y) with hwInv
  have hVal2 : ∀ χ' : C.ring →ₐ[L] L, χ' y = χ' (ringGenerator C (4 * g + 1)) +
      ∑ j : Fin (4 * g + 1), ((t j : ℕ) : L) * χ' (ringGenerator C j) := by
    intro χ'
    rw [hyDef, perturbedPoleOdd_mk_eq, map_add, map_sum]
    simp only [map_smul, smul_eq_mul]
  have hwe : w - algebraMap L C.ring k * y₀ = (e (4 * g + 1) - algebraMap L C.ring (c (4 * g + 1)) * y₀) +
      ∑ j : Fin (4 * g + 1), algebraMap L C.ring ((t j : ℕ) : L) * (e j - algebraMap L C.ring (c j) * y₀) := by
    have hsum : ∑ j : Fin (4 * g + 1), algebraMap L C.ring ((t j : ℕ) : L) * (e j - algebraMap L C.ring (c j) * y₀) =
        ∑ j : Fin (4 * g + 1), algebraMap L C.ring ((t j : ℕ) : L) * e j -
          (∑ j : Fin (4 * g + 1), algebraMap L C.ring (c j * ((t j : ℕ) : L))) * y₀ := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [map_mul]; ring
    have hwy : w = e (4 * g + 1) + ∑ j : Fin (4 * g + 1), algebraMap L C.ring ((t j : ℕ) : L) * e j := by
      rw [hwInv, hVal2 χ, hyDef, perturbedPoleOdd_mk_eq]
      simp only [e, Algebra.smul_def, map_add, map_sum, map_mul, mul_sub, Finset.sum_sub_distrib]
      ring
    rw [hsum, hwy, hkDef, map_add, map_sum]
    ring
  have hw : w - algebraMap L C.ring k * y₀ ∈ RingHom.ker χ ^ 2 := by
    rw [hwe]
    exact Ideal.add_mem _ (hc _) (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hc j))
  have hApply10 := cotangent_gen_of_nonzero_mul χ hy₀ hKernelEq hk hw
  obtain ⟨hw1, hWeightAux4⟩ := ne_zero_and_order_of_isMonicPole2
    (isMonicPole_sub_const (by omega) (perturbedPoleOdd_isMonicPole hC t) (χ y))
  have hWNeZero2 : w ≠ 0 := fun h => hw1 (congrArg Subtype.val h)
  have hQ := h3 (4 * g + 1) w hWNeZero2 hWeightAux4
  have hZeroFinite : {χ' : C.ring →ₐ[L] L | χ' w = 0}.Finite := Set.finite_of_encard_le_coe hQ
  set s := hZeroFinite.toFinset.erase χ with hsDef2
  have hs : s.card ≤ N := by
    have h4 : hZeroFinite.toFinset.card ≤ 4 * g + 1 := by
      rw [hZeroFinite.encard_eq_coe_toFinset_card] at hQ
      exact_mod_cast hQ
    calc s.card ≤ hZeroFinite.toFinset.card := Finset.card_erase_le
      _ ≤ N := by omega
  have hSizeImage : ∀ χ' : C.ring →ₐ[L] L, χ' w = χ' y - χ y := by
    intro χ'
    rw [hwInv, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
  have hValAgree : ∀ (u : Fin (4 * g) → Fin (N + 1)) (χ' : C.ring →ₐ[L] L),
      χ' ⟨perturbedPoleEven C u, perturbedPoleEven_mem_ring u⟩ = χ' (ringGenerator C (4 * g)) +
        ∑ j : Fin (4 * g), ((u j : ℕ) : L) * χ' (ringGenerator C j) := by
    intro u χ'
    rw [perturbedPoleEven_mk_eq, map_add, map_sum]
    simp only [map_smul, smul_eq_mul]
  set d : (C.ring →ₐ[L] L) → ℕ → L := fun χ' j => χ' (ringGenerator C j) - χ (ringGenerator C j) with hdDef
  obtain ⟨u, hu⟩ := exists_grid_point_nonvanishing hN s hs (fun χ' => d χ' (4 * g)) (fun χ' j => d χ' j) (by
    intro χ' hχ'
    by_contra! hZeroTerm
    obtain ⟨h4, hWitness⟩ := hZeroTerm
    obtain ⟨hNonzero, hmem⟩ := Finset.mem_erase.1 hχ'
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, hSizeImage, sub_eq_zero] at hmem
    apply hNonzero
    have hLow4 : ∀ j ≤ 4 * g, χ' (ringGenerator C j) = χ (ringGenerator C j) := by
      intro j hj
      rcases lt_or_eq_of_le hj with hj | rfl
      · have := congrFun hWitness ⟨j, hj⟩
        simpa [d, sub_eq_zero] using this
      · simpa [d, sub_eq_zero] using h4
    apply algHom_eq_of_eq_on_gens hC
    intro j hj
    rcases lt_or_eq_of_le hj with hj | rfl
    · exact hLow4 j (by omega)
    · rw [hVal2 χ', hVal2 χ] at hmem
      have hsum : ∑ j : Fin (4 * g + 1), ((t j : ℕ) : L) * χ' (ringGenerator C j) =
          ∑ j : Fin (4 * g + 1), ((t j : ℕ) : L) * χ (ringGenerator C j) :=
        Finset.sum_congr rfl fun j _ => by rw [hLow4 j (by omega)]
      rw [hsum] at hmem
      exact add_right_cancel hmem)
  have huniq : ∀ χ' : C.ring →ₐ[L] L, χ' y = χ y →
      χ' ⟨perturbedPoleEven C u, perturbedPoleEven_mem_ring u⟩ = χ ⟨perturbedPoleEven C u, perturbedPoleEven_mem_ring u⟩ → χ' = χ := by
    intro χ' hy' hz'
    by_contra hNonzero
    have hmem : χ' ∈ s := Finset.mem_erase.2 ⟨hNonzero, by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, hSizeImage, hy', sub_self]⟩
    apply hu χ' hmem
    rw [hValAgree u χ', hValAgree u χ] at hz'
    have hsum : ∑ j : Fin (4 * g), (χ' (ringGenerator C j) - χ (ringGenerator C j)) * ((u j : ℕ) : L) =
        ∑ j : Fin (4 * g), ((u j : ℕ) : L) * χ' (ringGenerator C j) -
          ∑ j : Fin (4 * g), ((u j : ℕ) : L) * χ (ringGenerator C j) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    show χ' (ringGenerator C (4 * g)) - χ (ringGenerator C (4 * g)) +
      ∑ j : Fin (4 * g), (χ' (ringGenerator C j) - χ (ringGenerator C j)) * ((u j : ℕ) : L) = 0
    rw [hsum]
    linear_combination hz'
  exact ⟨t, u, ((hSR' t u).2 χ).2 ⟨huniq, hApply10⟩⟩

end ArithmeticCore.MilnorWood2.Genus2.IntegralClosureDerivativeCriterion
