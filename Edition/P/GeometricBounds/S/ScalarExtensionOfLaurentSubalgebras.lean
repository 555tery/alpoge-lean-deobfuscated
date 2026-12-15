/- Reading edition
Builds normalized monic elements of each pole order in a Laurent subalgebra, proves they
form a basis, and shows the tensor product with a larger field embeds injectively onto the
extended subalgebra.
-/

import P.GeometricBounds.G.GenusDiskHeightProofSkeleton
import P.GeometricBounds.L.LaurentFiltrationBaseChangeAndDescent

noncomputable section

open scoped LaurentSeries TensorProduct

namespace ArithmeticCore.MilnorWood2.Approximation3.ScalarExtension2
open Genus2 Genus2.BaseChange

variable {F : Type} [Field F]

theorem order_and_leadingCoeff_of_first_nonzero {K : Type} [Field K] {x : K⸨X⸩} {n : ℤ} (hn : x.coeff n ≠ 0)
    (hlt : ∀ m < n, x.coeff m = 0) : x.order = n ∧ x.leadingCoeff = x.coeff n := by
  have hx : x ≠ 0 := by rintro rfl; exact hn (by simp)
  have h1 : x.order ≤ n := HahnSeries.order_le_of_coeff_ne_zero hn
  have h2 : x.order = n := by
    by_contra h
    have h3 := HahnSeries.leadingCoeff_ne_zero.2 hx
    rw [HahnSeries.leadingCoeff_eq] at h3
    exact h3 (hlt _ (lt_of_le_of_ne h1 h))
  exact ⟨h2, by rw [HahnSeries.leadingCoeff_eq, h2]⟩

theorem ne_zero_and_order_of_isMonicPole {K : Type} [Field K] {k : ℕ} {y : K⸨X⸩} (h : IsMonicPole k y) :
    y ≠ 0 ∧ y.order = -k := by
  have h1 : y.coeff (-(k : ℤ)) ≠ 0 := by rw [h.1]; exact one_ne_zero
  exact ⟨fun h0 => h1 (by simp [h0]), (order_and_leadingCoeff_of_first_nonzero h1 h.2).1⟩

theorem isMonicPole_map (E : Type) [Field E] [Algebra F E] {k : ℕ} {y : F⸨X⸩} (h : IsMonicPole k y) :
    IsMonicPole k (y.map (algebraMap F E)) :=
  ⟨by simp [h.1], fun n hn => by simp [h.2 n hn]⟩

theorem order_linearCombination_distinct_orders {K : Type} [Field K] (b : ℕ → K⸨X⸩) (l : ℕ →₀ K)
    (hb : ∀ k ∈ l.support, b k ≠ 0 ∧ (b k).order = -k) {k₀ : ℕ} (hk₀ : k₀ ∈ l.support)
    (hmax : ∀ k ∈ l.support, k ≤ k₀) :
    (Finsupp.linearCombination K b l).order = -k₀ ∧
      (Finsupp.linearCombination K b l).leadingCoeff = l k₀ * (b k₀).leadingCoeff := by
  classical
  have hcoeff : ∀ n, (Finsupp.linearCombination K b l).coeff n = ∑ k ∈ l.support, l k * (b k).coeff n := by
    intro n
    rw [Finsupp.linearCombination_apply, Finsupp.sum, HahnSeries.coeff_sum]
    simp [HahnSeries.coeff_smul]
  have hz : ∀ k ∈ l.support, ∀ n : ℤ, n < -(k : ℤ) → (b k).coeff n = 0 := fun k hk n hn =>
    HahnSeries.coeff_eq_zero_of_lt_order (by rw [(hb k hk).2]; exact hn)
  have htop : (Finsupp.linearCombination K b l).coeff (-(k₀ : ℤ)) = l k₀ * (b k₀).leadingCoeff := by
    rw [hcoeff, Finset.sum_eq_single k₀]
    · rw [HahnSeries.leadingCoeff_eq, (hb k₀ hk₀).2]
    · intro k hk hNonzero
      have := hmax k hk
      rw [hz k hk _ (by omega), mul_zero]
    · intro h
      exact absurd hk₀ h
  have hLow4 : ∀ m < -(k₀ : ℤ), (Finsupp.linearCombination K b l).coeff m = 0 := by
    intro m hm
    rw [hcoeff]
    refine Finset.sum_eq_zero fun k hk => ?_
    have := hmax k hk
    rw [hz k hk m (by omega), mul_zero]
  have hNonzero : l k₀ * (b k₀).leadingCoeff ≠ 0 :=
    mul_ne_zero (Finsupp.mem_support_iff.1 hk₀) (HahnSeries.leadingCoeff_ne_zero.2 (hb k₀ hk₀).1)
  obtain ⟨h1, h2⟩ := order_and_leadingCoeff_of_first_nonzero (htop ▸ hNonzero) hLow4
  exact ⟨h1, h2.trans htop⟩

theorem linearIndepOn_of_distinct_orders {K : Type} [Field K] (b : ℕ → K⸨X⸩) (P : Set ℕ)
    (hb : ∀ k ∈ P, b k ≠ 0 ∧ (b k).order = -k) : LinearIndepOn K b P := by
  rw [linearIndepOn_iff]
  intro l hl h0
  by_contra hNonzero
  have hs : l.support.Nonempty := Finsupp.support_nonempty_iff.2 hNonzero
  have hb' : ∀ k ∈ l.support, b k ≠ 0 ∧ (b k).order = -k := fun k hk => hb k (hl hk)
  have h := (order_linearCombination_distinct_orders b l hb' (l.support.max'_mem hs) (fun k hk => l.support.le_max' k hk)).2
  rw [h0, HahnSeries.leadingCoeff_zero] at h
  exact mul_ne_zero (Finsupp.mem_support_iff.1 (l.support.max'_mem hs))
    (HahnSeries.leadingCoeff_ne_zero.2 (hb' _ (l.support.max'_mem hs)).1) h.symm

theorem algebraMap_mul_eq_smul3 {K L : Type} [Field K] [Field L] [Algebra K L] (c : K) (y : L⸨X⸩) :
    algebraMap K L⸨X⸩ c * y = algebraMap K L c • y := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
    HahnSeries.C_mul_eq_smul]

theorem algebraMap_eq_smul_one2 {K L : Type} [Field K] [Field L] [Algebra K L] (c : K) :
    algebraMap K L⸨X⸩ c = algebraMap K L c • (1 : L⸨X⸩) := by
  rw [← algebraMap_mul_eq_smul3, mul_one]

theorem smul_eq_algebraMap_mul {K : Type} [Field K] (c : K) (y : K⸨X⸩) : c • y = algebraMap K K⸨X⸩ c * y := by
  rw [algebraMap_mul_eq_smul3, Algebra.algebraMap_self, RingHom.id_apply]

theorem smul_mem_subalgebra {A : Subalgebra F F⸨X⸩} (c : F) {a : F⸨X⸩} (ha : a ∈ A) : c • a ∈ A := by
  have := A.mul_mem (A.algebraMap_mem c) ha
  rwa [algebraMap_mul_eq_smul3, Algebra.algebraMap_self, RingHom.id_apply] at this

def HasPoleOfOrder (A : Subalgebra F F⸨X⸩) (k : ℕ) : Prop := ∃ a ∈ A, a ≠ 0 ∧ a.order = -k

open Classical in
def normalizedPoleElement (A : Subalgebra F F⸨X⸩) (k : ℕ) : F⸨X⸩ :=
  if h : HasPoleOfOrder A k then (h.choose.leadingCoeff)⁻¹ • h.choose else 0

theorem normalizedPoleElement_mem (A : Subalgebra F F⸨X⸩) (k : ℕ) : normalizedPoleElement A k ∈ A := by
  unfold normalizedPoleElement
  split_ifs with h
  · exact smul_mem_subalgebra _ h.choose_spec.1
  · exact zero_mem _

theorem normalizedPoleElement_isMonicPole {A : Subalgebra F F⸨X⸩} {k : ℕ} (h : HasPoleOfOrder A k) :
    IsMonicPole k (normalizedPoleElement A k) := by
  obtain ⟨-, hNonzero, hValEq⟩ := h.choose_spec
  have hlc : h.choose.coeff (-(k : ℤ)) = h.choose.leadingCoeff := by rw [HahnSeries.leadingCoeff_eq, hValEq]
  have hCoeffAux2 : h.choose.leadingCoeff ≠ 0 := HahnSeries.leadingCoeff_ne_zero.2 hNonzero
  simp only [normalizedPoleElement, h, ↓reduceDIte]
  refine ⟨?_, fun n hn => ?_⟩
  · rw [HahnSeries.coeff_smul, hlc, smul_eq_mul, inv_mul_cancel₀ hCoeffAux2]
  · rw [HahnSeries.coeff_smul, HahnSeries.coeff_eq_zero_of_lt_order (by rw [hValEq]; exact hn), smul_zero]

theorem mem_span_normalizedPoleElements {A : Subalgebra F F⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0) {x : F⸨X⸩} (hx : x ∈ A) :
    x ∈ Submodule.span F (normalizedPoleElement A '' {k | HasPoleOfOrder A k}) := by
  suffices h : ∀ N : ℕ, ∀ x ∈ A, (-x.order).toNat = N →
      x ∈ Submodule.span F (normalizedPoleElement A '' {k | HasPoleOfOrder A k}) from h _ x hx rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro x hx hN
  by_cases hx0 : x = 0
  · rw [hx0]
    exact zero_mem _
  have hxo := hA x hx
  have hValEq : x.order = -N := by omega
  have hP : HasPoleOfOrder A N := ⟨x, hx, hx0, hValEq⟩
  obtain ⟨hm1, hHalfBound⟩ := normalizedPoleElement_isMonicPole hP
  have hy : x - x.leadingCoeff • normalizedPoleElement A N ∈ A :=
    sub_mem hx (smul_mem_subalgebra _ (normalizedPoleElement_mem A N))
  have hmem : x.leadingCoeff • normalizedPoleElement A N ∈ Submodule.span F (normalizedPoleElement A '' {k | HasPoleOfOrder A k}) :=
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨N, hP, rfl⟩)
  suffices hBoundE2 : x - x.leadingCoeff • normalizedPoleElement A N ∈
      Submodule.span F (normalizedPoleElement A '' {k | HasPoleOfOrder A k}) by
    simpa using add_mem hBoundE2 hmem
  set y := x - x.leadingCoeff • normalizedPoleElement A N with hyDef2
  by_cases hy0 : y = 0
  · rw [hy0]
    exact zero_mem _
  have hCoeffBound : ∀ n ≤ -(N : ℤ), y.coeff n = 0 := by
    intro n hn
    rw [hyDef2, HahnSeries.coeff_sub, HahnSeries.coeff_smul, smul_eq_mul]
    rcases hn.lt_or_eq with h | rfl
    · rw [HahnSeries.coeff_eq_zero_of_lt_order (hValEq ▸ h), hHalfBound n h, mul_zero, sub_zero]
    · rw [hm1, mul_one, HahnSeries.leadingCoeff_eq, hValEq, sub_self]
  have hlt : -(N : ℤ) < y.order := by
    by_contra h
    push Not at h
    have h3 := HahnSeries.leadingCoeff_ne_zero.2 hy0
    rw [HahnSeries.leadingCoeff_eq] at h3
    exact h3 (hCoeffBound _ h)
  have hyo := hA y hy
  exact ih _ (by omega) y hy rfl

theorem map_mem_extend (E : Type) [Field E] [Algebra F E] {A : Subalgebra F F⸨X⸩} {a : F⸨X⸩} (ha : a ∈ A) :
    a.map (algebraMap F E) ∈ extend2 A E :=
  Algebra.subset_adjoin ⟨a, ha, rfl⟩

theorem mem_span_map_of_mem_extend (E : Type) [Field E] [Algebra F E] {A : Subalgebra F F⸨X⸩} {f : E⸨X⸩}
    (hf : f ∈ extend2 A E) :
    f ∈ Submodule.span E ((fun a : F⸨X⸩ => a.map (algebraMap F E)) '' (A : Set F⸨X⸩)) := by
  set S := Submodule.span E ((fun a : F⸨X⸩ => a.map (algebraMap F E)) '' (A : Set F⸨X⸩))
  have hgen : ∀ a ∈ A, a.map (algebraMap F E) ∈ S := fun a ha => Submodule.subset_span ⟨a, ha, rfl⟩
  have hmul : ∀ x ∈ S, ∀ a ∈ A, x * a.map (algebraMap F E) ∈ S := by
    intro x hx a ha
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b, hb, rfl⟩ := hy
      show b.map (algebraMap F E) * a.map (algebraMap F E) ∈ S
      rw [← laurent_base_change_apply, ← laurent_base_change_apply, ← map_mul]
      exact hgen _ (A.mul_mem hb ha)
    | zero => rw [zero_mul]; exact zero_mem _
    | add y z _ _ hy hz => rw [add_mul]; exact add_mem hy hz
    | smul c y _ hy =>
      rw [smul_eq_algebraMap_mul, mul_assoc, ← smul_eq_algebraMap_mul]
      exact Submodule.smul_mem _ c hy
  have hMulLe38 : ∀ y ∈ S, ∀ x ∈ S, x * y ∈ S := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a, ha, rfl⟩ := hz
      exact fun x hx => hmul x hx a ha
    | zero => intro x _; rw [mul_zero]; exact zero_mem _
    | add y z _ _ hy hz => intro x hx; rw [mul_add]; exact add_mem (hy x hx) (hz x hx)
    | smul c y _ hy =>
      intro x hx
      rw [smul_eq_algebraMap_mul, mul_left_comm, ← smul_eq_algebraMap_mul]
      exact Submodule.smul_mem _ c (hy x hx)
  induction hf using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨a, ha, rfl⟩ := hy
    exact hgen a ha
  | algebraMap c =>
    rw [algebraMap_eq_smul_one2, Algebra.algebraMap_self, RingHom.id_apply]
    refine Submodule.smul_mem _ c ?_
    have := hgen 1 A.one_mem
    rwa [← laurent_base_change_apply, map_one] at this
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact hMulLe38 y hy x hx

theorem mem_span_mapped_basis (E : Type) [Field E] [Algebra F E] {A : Subalgebra F F⸨X⸩}
    (hA : ∀ f ∈ A, f.order ≤ 0) {f : E⸨X⸩} (hf : f ∈ extend2 A E) :
    f ∈ Submodule.span E ((fun k => (normalizedPoleElement A k).map (algebraMap F E)) '' {k | HasPoleOfOrder A k}) := by
  refine Submodule.span_le.2 (fun y hy => ?_) (mem_span_map_of_mem_extend E hf)
  obtain ⟨a, ha, rfl⟩ := hy
  have := map_mem_span_image (algebraMap F E) (mem_span_normalizedPoleElements hA ha)
  rwa [Set.image_image] at this

theorem exists_mem_order_eq_of_mem_extend2 (E : Type) [Field E] [Algebra F E] {A : Subalgebra F F⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0)
    {f : E⸨X⸩} (hf : f ∈ extend2 A E) (hfNeZero2 : f ≠ 0) : ∃ a ∈ A, a ≠ 0 ∧ a.order = f.order := by
  obtain ⟨l, hl, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination E).1 (mem_span_mapped_basis E hA hf)
  have hNonzero : l ≠ 0 := by rintro rfl; exact hfNeZero2 (by simp)
  have hs : l.support.Nonempty := Finsupp.support_nonempty_iff.2 hNonzero
  have hb : ∀ k ∈ l.support, (normalizedPoleElement A k).map (algebraMap F E) ≠ 0 ∧
      ((normalizedPoleElement A k).map (algebraMap F E)).order = -k := fun k hk =>
    ne_zero_and_order_of_isMonicPole (isMonicPole_map E (normalizedPoleElement_isMonicPole (hl hk)))
  have h := (order_linearCombination_distinct_orders _ l hb (l.support.max'_mem hs) (fun k hk => l.support.le_max' k hk)).1
  have hm := ne_zero_and_order_of_isMonicPole (normalizedPoleElement_isMonicPole (hl (l.support.max'_mem hs)))
  exact ⟨_, normalizedPoleElement_mem A _, hm.1, hm.2.trans h.symm⟩

theorem exists_monicPole_spanning_set (E : Type) [Field E] [Algebra F E] {A : Subalgebra F F⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0) :
    ∃ (P : Set ℕ) (e : ℕ → F⸨X⸩), (∀ k ∈ P, e k ∈ A ∧ IsMonicPole k (e k)) ∧
      ∀ f ∈ extend2 A E, f ∈ Submodule.span E ((fun k => (e k).map (algebraMap F E)) '' P) :=
  ⟨{k | HasPoleOfOrder A k}, normalizedPoleElement A, fun k hk => ⟨normalizedPoleElement_mem A k, normalizedPoleElement_isMonicPole hk⟩,
    fun _ hf => mem_span_mapped_basis E hA hf⟩

def laurentBaseChangeAlgHom (L : Type) [Field L] [Algebra F L] : F⸨X⸩ →ₐ[F] L⸨X⸩ :=
  { mapRingHom3 (algebraMap F L) with
    commutes' := fun c => by
      change (algebraMap F F⸨X⸩ c).map (algebraMap F L) = _
      rw [algebraMap_eq_smul_one2, algebraMap_eq_smul_one2, map_smul7, Algebra.algebraMap_self,
        RingHom.id_apply, ← laurent_base_change_apply, map_one] }

theorem isScalarTower_laurent (E L : Type) [Field E] [Field L] [Algebra F E] [Algebra F L] [Algebra E L]
    [IsScalarTower F E L] :
    @IsScalarTower F E L⸨X⸩ Algebra.toSMul (Algebra.toSMul (R := E)) (Algebra.toSMul (R := F)) :=
  IsScalarTower.of_algebraMap_eq (R := F) (S := E) (A := L⸨X⸩) fun c : F => by
    rw [algebraMap_eq_smul_one2 (L := L) c, algebraMap_eq_smul_one2 (L := L) (algebraMap F E c),
      ← IsScalarTower.algebraMap_apply]

def tensorToLaurent (A : Subalgebra F F⸨X⸩) (E : Type) [Field E] [Algebra F E] : E ⊗[F] A →ₐ[E] E⸨X⸩ :=
  haveI := isScalarTower_laurent (F := F) E E
  Algebra.TensorProduct.lift (Algebra.ofId E E⸨X⸩) ((laurentBaseChangeAlgHom E).comp A.val) fun _ _ => Commute.all _ _

theorem tensorToLaurent_tmul (A : Subalgebra F F⸨X⸩) (E : Type) [Field E] [Algebra F E] (c : E) (a : A) :
    tensorToLaurent A E (c ⊗ₜ a) = c • a.1.map (algebraMap F E) := by
  have := isScalarTower_laurent (F := F) E E
  rw [tensorToLaurent, Algebra.TensorProduct.lift_tmul]
  change algebraMap E E⸨X⸩ c * (a.1.map (algebraMap F E)) = _
  rw [algebraMap_mul_eq_smul3, Algebra.algebraMap_self, RingHom.id_apply]

theorem tensorToField_range (A : Subalgebra F F⸨X⸩) (E : Type) [Field E] [Algebra F E] :
    (tensorToLaurent A E).range = extend2 A E := by
  refine le_antisymm ?_ (Algebra.adjoin_le ?_)
  · rintro _ ⟨x, rfl⟩
    change tensorToLaurent A E x ∈ extend2 A E
    induction x with
    | tmul c a =>
      rw [tensorToLaurent_tmul, smul_eq_algebraMap_mul]
      exact mul_mem (Subalgebra.algebraMap_mem _ c) (map_mem_extend E a.2)
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨1 ⊗ₜ ⟨a, ha⟩, by change tensorToLaurent A E _ = _; rw [tensorToLaurent_tmul, one_smul]⟩

theorem coe_smul_subalgebra2 {A : Subalgebra F F⸨X⸩} (c : F) (a : A) : ((c • a : A) : F⸨X⸩) = c • (a : F⸨X⸩) := by
  rw [Subalgebra.coe_smul, Algebra.smul_def, algebraMap_mul_eq_smul3, Algebra.algebraMap_self, RingHom.id_apply]

def poleBasis (A : Subalgebra F F⸨X⸩) : {k // HasPoleOfOrder A k} → A :=
  fun k => ⟨normalizedPoleElement A k, normalizedPoleElement_mem A k⟩

theorem poleBasis_linearIndependent (A : Subalgebra F F⸨X⸩) : LinearIndependent F (poleBasis A) := by
  have hli : LinearIndepOn F (normalizedPoleElement A) {k | HasPoleOfOrder A k} :=
    linearIndepOn_of_distinct_orders _ _ fun k hk => ne_zero_and_order_of_isMonicPole (normalizedPoleElement_isMonicPole hk)
  intro l l' h
  apply hli
  have hVal2 : ∀ m : {k // HasPoleOfOrder A k} →₀ F, ((Finsupp.linearCombination F (poleBasis A) m : A) : F⸨X⸩) =
      Finsupp.linearCombination F (fun k : {k // HasPoleOfOrder A k} => normalizedPoleElement A k) m := by
    intro m
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum,
      AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [coe_smul_subalgebra2]
    rfl
  exact (hVal2 l).symm.trans ((congrArg Subtype.val h).trans (hVal2 l'))

theorem poleBasis_spans {A : Subalgebra F F⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0) :
    ⊤ ≤ Submodule.span F (Set.range (poleBasis A)) := by
  rintro ⟨x, hx⟩ -
  have key : ∀ y ∈ Submodule.span F (normalizedPoleElement A '' {k | HasPoleOfOrder A k}),
      ∃ hy : y ∈ A, (⟨y, hy⟩ : A) ∈ Submodule.span F (Set.range (poleBasis A)) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨k, hk, rfl⟩ := hz
      exact ⟨normalizedPoleElement_mem A k, Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩⟩
    | zero => exact ⟨zero_mem _, zero_mem _⟩
    | add y z _ _ hy hz =>
      obtain ⟨hy1, hy2⟩ := hy
      obtain ⟨hLt, hz2⟩ := hz
      exact ⟨add_mem hy1 hLt, add_mem hy2 hz2⟩
    | smul c y _ hy =>
      obtain ⟨hy1, hy2⟩ := hy
      refine ⟨smul_mem_subalgebra c hy1, ?_⟩
      have h := Submodule.smul_mem _ c hy2
      convert h using 1
      exact Subtype.ext (coe_smul_subalgebra2 c ⟨y, hy1⟩).symm
  exact (key x (mem_span_normalizedPoleElements hA hx)).2

theorem tensorToLaurent_injective {A : Subalgebra F F⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0) (E : Type) [Field E]
    [Algebra F E] : Function.Injective (tensorToLaurent A E) := by
  set lower_bound_ack_iterate := Module.Basis.mk (poleBasis_linearIndependent A) (poleBasis_spans hA)
  set BoxColumn := Algebra.TensorProduct.basis E lower_bound_ack_iterate
  set w : {k // HasPoleOfOrder A k} → E⸨X⸩ := fun k => (normalizedPoleElement A k).map (algebraMap F E)
  have hli : LinearIndependent E w :=
    linearIndepOn_of_distinct_orders (fun k => (normalizedPoleElement A k).map (algebraMap F E)) {k | HasPoleOfOrder A k}
      fun k hk => ne_zero_and_order_of_isMonicPole (isMonicPole_map E (normalizedPoleElement_isMonicPole hk))
  have hφ : ∀ x, tensorToLaurent A E x = Finsupp.linearCombination E w (BoxColumn.repr x) := by
    intro x
    conv_lhs => rw [← BoxColumn.linearCombination_repr x]
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Algebra.TensorProduct.basis_apply, Module.Basis.mk_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
      tensorToLaurent_tmul]
    rfl
  intro x y h
  apply BoxColumn.repr.injective
  apply hli
  rw [← hφ, ← hφ, h]

theorem exists_extend_lift {A : Subalgebra F F⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0) {E L : Type} [Field E] [Field L]
    [Algebra F E] [Algebra F L] [Algebra E L] [IsScalarTower F E L] (ι : A →ₐ[F] L⸨X⸩) :
    ∃ ι' : extend2 A E →ₐ[E] L⸨X⸩, ∀ a : A, ι' ⟨a.1.map (algebraMap F E), map_mem_extend E a.2⟩ = ι a := by
  have := isScalarTower_laurent (F := F) E L
  set ψ : E ⊗[F] A →ₐ[E] L⸨X⸩ := Algebra.TensorProduct.lift (Algebra.ofId E L⸨X⸩) ι fun _ _ => Commute.all _ _
  set e := AlgEquiv.ofInjective (tensorToLaurent A E) (tensorToLaurent_injective hA E)
  refine ⟨(ψ.comp e.symm.toAlgHom).comp
    (Subalgebra.equivOfEq _ _ (tensorToField_range A E).symm).toAlgHom, fun a => ?_⟩
  have he : (Subalgebra.equivOfEq _ _ (tensorToField_range A E).symm ⟨a.1.map (algebraMap F E), map_mem_extend E a.2⟩) =
      e (1 ⊗ₜ a) := by
    apply Subtype.ext
    change a.1.map (algebraMap F E) = tensorToLaurent A E (1 ⊗ₜ a)
    rw [tensorToLaurent_tmul, one_smul]
  change ψ (e.symm (Subalgebra.equivOfEq _ _ (tensorToField_range A E).symm _)) = _
  rw [he, e.symm_apply_apply]
  change Algebra.TensorProduct.lift (Algebra.ofId E L⸨X⸩) ι (fun _ _ => Commute.all _ _) (1 ⊗ₜ a) = ι a
  rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]

end ArithmeticCore.MilnorWood2.Approximation3.ScalarExtension2
