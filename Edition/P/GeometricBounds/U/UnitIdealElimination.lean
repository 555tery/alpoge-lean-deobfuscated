/- Reading edition
Develops pole-order bounds and remainder division in a standard filtration ring to produce
finitely many determinant witnesses characterizing when a specialized family with a monic
pole generates the unit ideal over any field.
-/

import P.GeometricBounds.F.FiltrationTheoremDependencies
import P.GeometricBounds.L.LaurentFiltrationBaseChangeAndDescent
import P.GeometricBounds.S.StandardFiltrationRing

noncomputable section

open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Genus2.PolynomialElimination

open SaturatedFiltration

def PoleOrderLe3 {A : Type} [CommRing A] (p : ℕ) (x : A⸨X⸩) : Prop := ∀ n < -(p : ℤ), x.coeff n = 0

section MinpolyCoeffs

variable {A : Type} [CommRing A] {p q : ℕ} {x y : A⸨X⸩}

theorem PoleOrderLe3.mono (h : PoleOrderLe3 p x) (hpq : p ≤ q) : PoleOrderLe3 q x :=
  fun n hn => h n (by omega)

theorem PoleOrderLe3.add (hx : PoleOrderLe3 p x) (hy : PoleOrderLe3 p y) : PoleOrderLe3 p (x + y) :=
  fun n hn => by rw [HahnSeries.coeff_add, hx n hn, hy n hn, add_zero]

theorem PoleOrderLe3.sub2 (hx : PoleOrderLe3 p x) (hy : PoleOrderLe3 p y) : PoleOrderLe3 p (x - y) :=
  fun n hn => by rw [HahnSeries.coeff_sub, hx n hn, hy n hn, sub_zero]

theorem PoleOrderLe3.sum2 {α : Type} (s : Finset α) (f : α → A⸨X⸩) (h : ∀ i ∈ s, PoleOrderLe3 p (f i)) :
    PoleOrderLe3 p (∑ i ∈ s, f i) :=
  fun n hn => by rw [HahnSeries.coeff_sum]; exact Finset.sum_eq_zero fun i hi => h i hi n hn

theorem PoleOrderLe3.mul (hx : PoleOrderLe3 p x) (hy : PoleOrderLe3 q y) : PoleOrderLe3 (p + q) (x * y) := by
  intro n hn
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ij hij => ?_
  rw [Finset.mem_antidiagonal] at hij
  by_cases h : ij.1 < -(p : ℤ)
  · rw [hx _ h, zero_mul]
  · rw [hy _ (by push_cast at hn; omega), mul_zero]

theorem exists_poleOrderLe (x : A⸨X⸩) : ∃ p, PoleOrderLe3 p x :=
  ⟨(-x.order).toNat, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by omega)⟩

theorem PoleOrderLe3.map {B : Type} [CommRing B] (ρ : A →+* B) (h : PoleOrderLe3 p x) : PoleOrderLe3 p (x.map ρ) :=
  fun n hn => by rw [HahnSeries.map_coeff, h n hn, map_zero]

theorem poleOrderLe_of_monic_mul [Nontrivial A] {m : ℕ} {E : A⸨X⸩} (hE : IsMonicPole m E)
    (h : PoleOrderLe3 (m + q) (E * y)) : PoleOrderLe3 q y := by
  intro n hn
  by_contra hNonzero
  have hy0 : y ≠ 0 := fun h0 => hNonzero (by rw [h0, HahnSeries.coeff_zero])
  have hENonneg : E ≠ 0 := fun h0 => by
    have := hE.1
    rw [h0, HahnSeries.coeff_zero] at this
    exact zero_ne_one this
  have hAddOrder3 : E.order = -(m : ℤ) := by
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (by rw [hE.1]; exact one_ne_zero)) ?_
    by_contra hlt
    exact (HahnSeries.coeff_order_eq_zero.not.mpr hENonneg) (hE.2 _ (lt_of_not_ge hlt))
  have hlead : E.leadingCoeff = 1 := by rw [HahnSeries.leadingCoeff_eq, hAddOrder3, hE.1]
  have hOrderAux4 : y.order ≤ n := HahnSeries.order_le_of_coeff_ne_zero hNonzero
  have key := HahnSeries.coeff_mul_order_add_order E y
  rw [hlead, one_mul, h _ (by rw [hAddOrder3]; push_cast; omega)] at key
  exact HahnSeries.leadingCoeff_ne_zero.mpr hy0 key.symm

end MinpolyCoeffs

section SaturatedFiltration

variable {A : Type} [CommRing A] {g : ℕ} {C : SaturatedFiltration A g}

theorem basis_poleOrderLe (hC : C.IsStandard) (k : ℕ) : PoleOrderLe3 (max k (2 * g)) (C.f k) := by
  intro n hn
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = -(i : ℤ) := ⟨(-n).toNat, by omega⟩
  rw [StandardFiltrationRing.basis_coeff_neg_nongap hC (StandardFiltrationRing.not_mem_gaps_of_two_genus_le hC (by omega))]
  split_ifs with h
  · omega
  · rfl

theorem eq_sum_basis_of_poleOrderLe (hC : C.IsStandard) {p : ℕ} {x : A⸨X⸩} (hx : x ∈ C.ring) (hp : PoleOrderLe3 p x) :
    x = ∑ l ∈ Finset.range (p + 1), x.coeff (-(l : ℤ)) • C.f l := by
  conv_lhs => rw [(StandardFiltrationRing.mem_ring_iff_eq_finsum_coeff_smul hC x).1 hx]
  refine finsum_eq_sum_of_support_subset _ fun l hl => ?_
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra h
  rw [Function.mem_support] at hl
  exact hl (by rw [hp _ (by omega), zero_smul])

theorem eq_zero_of_non_gap_coeffs_eq_zero (hC : C.IsStandard) {p : ℕ} {x : A⸨X⸩} (hx : x ∈ C.ring) (hp : PoleOrderLe3 p x)
    (h0 : ∀ l ≤ p, l ∉ C.order_nonpos_and_gap_encard_eq → x.coeff (-(l : ℤ)) = 0) : x = 0 := by
  rw [eq_sum_basis_of_poleOrderLe hC hx hp]
  refine Finset.sum_eq_zero fun l hl => ?_
  by_cases hg : l ∈ C.order_nonpos_and_gap_encard_eq
  · rw [hC.zero l hg, smul_zero]
  · rw [h0 l (by simp at hl; omega) hg, zero_smul]

theorem exists_div_rem_poleOrderLe (hC : C.IsStandard) {m : ℕ} {E : A⸨X⸩} (hE : E ∈ C.ring) (hm : IsMonicPole m E)
    {h : A⸨X⸩} (hh : h ∈ C.ring) : ∃ q ∈ C.ring, PoleOrderLe3 (m + 2 * g) (h - E * q) := by
  obtain ⟨p, hp⟩ := exists_poleOrderLe h
  induction p generalizing h with
  | zero => exact ⟨0, C.ring.zero_mem, by rw [mul_zero, sub_zero]; exact hp.mono (Nat.zero_le _)⟩
  | succ p ih =>
    by_cases hle : p + 1 ≤ m + 2 * g
    · exact ⟨0, C.ring.zero_mem, by rw [mul_zero, sub_zero]; exact hp.mono hle⟩
    set j := p + 1 - m
    have hEMatrix : IsMonicPole (p + 1) (E * C.f j) := by
      have := StandardFiltrationRing.is_monic_pole_mul5 hm (StandardFiltrationRing.is_monic_pole_f_of_two_mul_genus_le2 hC (j := j) (by omega))
      rwa [show m + j = p + 1 by omega] at this
    set c := h.coeff (-((p + 1 : ℕ) : ℤ))
    have hmem : h - c • (E * C.f j) ∈ C.ring :=
      C.ring.sub_mem hh (smul_mem_laurent_subalgebra C.ring c (C.ring.mul_mem hE (Algebra.subset_adjoin ⟨j, rfl⟩)))
    have hUpperEstimate : PoleOrderLe3 p (h - c • (E * C.f j)) := by
      intro n hn
      rw [HahnSeries.coeff_sub, HahnSeries.coeff_smul, smul_eq_mul]
      rcases lt_or_eq_of_le (show n ≤ -((p + 1 : ℕ) : ℤ) by push_cast; omega) with hlt | heq
      · rw [hp n hlt, hEMatrix.2 n hlt, mul_zero, sub_zero]
      · rw [heq, hEMatrix.1, mul_one, sub_self]
    obtain ⟨q, hq, hq'⟩ := ih hmem hUpperEstimate
    refine ⟨q + c • C.f j, C.ring.add_mem hq (smul_mem_laurent_subalgebra C.ring c (Algebra.subset_adjoin ⟨j, rfl⟩)), ?_⟩
    have : h - E * (q + c • C.f j) = h - c • (E * C.f j) - E * q := by
      rw [smul_eq_algebraMap_mul, smul_eq_algebraMap_mul]; ring
    rw [this]; exact hq'

end SaturatedFiltration


section LinearAlgebra

theorem span_eq_top_iff_exists_det_ne_zero {K J σ : Type} [Field K] [Fintype J] [DecidableEq J] [Finite σ]
    (v : σ → J → K) :
    Submodule.span K (Set.range v) = ⊤ ↔ ∃ e : J → σ, (Matrix.of fun i j => v (e j) i).det ≠ 0 := by
  constructor
  · intro htop
    obtain ⟨κ, a, ha, hSpan, hli⟩ := exists_linearIndependent' K v
    have : Finite κ := Finite.of_injective a ha
    let _ : Fintype κ := Fintype.ofFinite κ
    rw [htop] at hSpan
    let b := Module.Basis.mk hli hSpan.ge
    have hcard : Fintype.card J = Fintype.card κ := by
      rw [← Module.finrank_fintype_fun_eq_card K, Module.finrank_eq_card_basis b]
    let eqv := Fintype.equivOfCardEq hcard
    refine ⟨a ∘ eqv, ?_⟩
    have hLinIndep : LinearIndependent K (Matrix.of fun i j => v ((a ∘ eqv) j) i).col := by
      have : (Matrix.of fun i j => v ((a ∘ eqv) j) i).col = (v ∘ a) ∘ eqv := by
        funext j i; simp [Matrix.col_apply]
      rw [this]; exact hli.comp eqv eqv.injective
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_cols_iff_isUnit.mp hLinIndep)).ne_zero
  · rintro ⟨e, he⟩
    have hli : LinearIndependent K (v ∘ e) := by
      have h := Matrix.linearIndependent_cols_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr he))
      have : (Matrix.of fun i j => v (e j) i).col = v ∘ e := by funext j i; simp [Matrix.col_apply]
      rwa [this] at h
    have htop := hli.span_eq_top_of_card_eq_finrank' (by rw [Module.finrank_fintype_fun_eq_card])
    exact eq_top_iff.mpr (htop ▸ Submodule.span_mono (Set.range_comp_subset_range e v))

end LinearAlgebra

section Products

variable {A : Type} [CommRing A] {ι : Type}

def productFamily (D : ι → A⸨X⸩) (f : ℕ → A⸨X⸩) (l₀ : ι) (a b : ℕ) : Fin (a + 1) ⊕ (ι × Fin (b + 1)) → A⸨X⸩ :=
  Sum.elim (fun j => D l₀ * f j) fun p => D p.1 * f p.2

def nonGapCoeffs (S : Finset ℕ) (P : ℕ) (x : A⸨X⸩) : {i : Fin (P + 1) // (i : ℕ) ∉ S} → A :=
  fun i => x.coeff (-((i : ℕ) : ℤ))

theorem map_product_family {B : Type} [CommRing B] (ρ : A →+* B) (D : ι → A⸨X⸩) (f : ℕ → A⸨X⸩) (l₀ : ι)
    (a b : ℕ) (s : Fin (a + 1) ⊕ (ι × Fin (b + 1))) :
    (productFamily D f l₀ a b s).map ρ = productFamily (fun l => (D l).map ρ) (fun j => (f j).map ρ) l₀ a b s := by
  rcases s with j | ⟨l, k⟩ <;> exact map_mul (BaseChange.mapRingHom3 ρ) _ _

def restrictCoordsLinearMap (K : Type) [Field K] (S : Finset ℕ) (P : ℕ) :
    K⸨X⸩ →ₗ[K] ({i : Fin (P + 1) // (i : ℕ) ∉ S} → K) where
  toFun := nonGapCoeffs S P
  map_add' x y := by funext i; simp [nonGapCoeffs]
  map_smul' c x := by funext i; simp [nonGapCoeffs]

end Products

theorem span_restrictCoords_iff_ideal_eq_top {K : Type} [Field K] {g : ℕ} {C : SaturatedFiltration K g} (hC : C.IsStandard) {ι : Type}
    [Fintype ι] (D : ι → K⸨X⸩) (hD : ∀ l, D l ∈ C.ring) (l₀ : ι) {m d : ℕ} (hm : IsMonicPole m (D l₀))
    (hd : ∀ l, PoleOrderLe3 d (D l)) :
    Submodule.span K (Set.range fun s =>
      nonGapCoeffs C.order_nonpos_and_gap_encard_eq (m + (d + (m + 2 * g))) (productFamily D C.f l₀ (d + (m + 2 * g)) (m + 2 * g) s)) = ⊤ ↔
    Ideal.span (Set.range fun l => (⟨D l, hD l⟩ : C.ring)) = ⊤ := by
  classical
  set PrimeFieldClosure := m + 2 * g with hKBound5
  set shiftedDeg := d + PrimeFieldClosure with hThree
  set P := m + shiftedDeg with hP
  have hfMem4 : ∀ j, C.f j ∈ C.ring := fun j => Algebra.subset_adjoin ⟨j, rfl⟩
  have hProductMemRing : ∀ s, productFamily D C.f l₀ shiftedDeg PrimeFieldClosure s ∈ C.ring := by
    rintro (j | ⟨l, k⟩)
    · exact C.ring.mul_mem (hD l₀) (hfMem4 _)
    · exact C.ring.mul_mem (hD l) (hfMem4 _)
  have hProductBound21 : ∀ s, PoleOrderLe3 P (productFamily D C.f l₀ shiftedDeg PrimeFieldClosure s) := by
    rintro (j | ⟨l, k⟩)
    · refine ((show PoleOrderLe3 m (D l₀) from hm.2).mul (basis_poleOrderLe hC j)).mono ?_
      have := j.2
      have : max (j : ℕ) (2 * g) ≤ shiftedDeg := max_le (by omega) (by omega)
      omega
    · refine ((hd l).mul (basis_poleOrderLe hC k)).mono ?_
      have := k.2
      have : max (k : ℕ) (2 * g) ≤ PrimeFieldClosure := max_le (by omega) (by omega)
      omega
  constructor
  · intro htop
    have h1 : restrictCoordsLinearMap K C.order_nonpos_and_gap_encard_eq P 1 ∈ Submodule.span K
        (Set.range fun s => nonGapCoeffs C.order_nonpos_and_gap_encard_eq P (productFamily D C.f l₀ shiftedDeg PrimeFieldClosure s)) := by
      rw [htop]; exact Submodule.mem_top
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 h1
    have hy0 : (1 : K⸨X⸩) - ∑ s, a s • productFamily D C.f l₀ shiftedDeg PrimeFieldClosure s = 0 := by
      refine eq_zero_of_non_gap_coeffs_eq_zero hC (p := P) ?_ ?_ ?_
      · exact C.ring.sub_mem C.ring.one_mem
          (C.ring.sum_mem fun s _ => smul_mem_laurent_subalgebra C.ring _ (hProductMemRing s))
      · refine PoleOrderLe3.sub2 (fun n hn => ?_) (PoleOrderLe3.sum2 _ _ fun s _ n hn => ?_)
        · have h : n ≠ 0 := by omega
          simp [HahnSeries.coeff_one, h]
        · rw [HahnSeries.coeff_smul, hProductBound21 s n hn, smul_zero]
      · intro l hl hg
        have := congrFun ha ⟨⟨l, by omega⟩, hg⟩
        simp only [Finset.sum_apply, Pi.smul_apply, restrictCoordsLinearMap, LinearMap.coe_mk, AddHom.coe_mk, nonGapCoeffs,
          smul_eq_mul] at this
        rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum]
        simp only [HahnSeries.coeff_smul, smul_eq_mul]
        rw [this, sub_self]
    have hBase4 : (1 : C.ring) = ∑ s, algebraMap K C.ring (a s) * ⟨_, hProductMemRing s⟩ := by
      apply Subtype.ext
      rw [Subalgebra.coe_one, AddSubmonoidClass.coe_finsetSum]
      refine (sub_eq_zero.mp hy0).trans (Finset.sum_congr rfl fun s _ => ?_)
      rw [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, smul_eq_algebraMap_mul]
    rw [Ideal.eq_top_iff_one, hBase4]
    refine Ideal.sum_mem _ fun s _ => Ideal.mul_mem_left _ _ ?_
    rcases s with j | ⟨l, k⟩
    · have : (⟨productFamily D C.f l₀ shiftedDeg PrimeFieldClosure (Sum.inl j), hProductMemRing _⟩ : C.ring) =
          ⟨D l₀, hD l₀⟩ * ⟨C.f j, hfMem4 j⟩ := Subtype.ext rfl
      rw [this]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨l₀, rfl⟩)
    · have : (⟨productFamily D C.f l₀ shiftedDeg PrimeFieldClosure (Sum.inr (l, k)), hProductMemRing _⟩ : C.ring) =
          ⟨D l, hD l⟩ * ⟨C.f k, hfMem4 k⟩ := Subtype.ext rfl
      rw [this]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨l, rfl⟩)
  · intro htop
    have hSpan : ∀ x ∈ C.ring, PoleOrderLe3 P x →
        x ∈ Submodule.span K (Set.range (productFamily D C.f l₀ shiftedDeg PrimeFieldClosure)) := by
      intro x hx hxp
      have hxI : (⟨x, hx⟩ : C.ring) ∈ Ideal.span (Set.range fun l => (⟨D l, hD l⟩ : C.ring)) :=
        by rw [htop]; exact Submodule.mem_top
      obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 hxI
      have hc' : x = ∑ l, (c l : K⸨X⸩) * D l := by
        have := congrArg Subtype.val hc
        rw [AddSubmonoidClass.coe_finsetSum] at this
        exact this.symm
      choose q hq hqp using fun l => exists_div_rem_poleOrderLe hC (hD l₀) hm (c l).2
      set Q := ∑ l, q l * D l with hQDef
      have hRewrite5 : x = D l₀ * Q + ∑ l, ((c l : K⸨X⸩) - D l₀ * q l) * D l := by
        rw [hc', hQDef, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun l _ => by ring
      have hMemR2 : ∑ l, ((c l : K⸨X⸩) - D l₀ * q l) * D l ∈
          Submodule.span K (Set.range (productFamily D C.f l₀ shiftedDeg PrimeFieldClosure)) := by
        refine Submodule.sum_mem _ fun l _ => ?_
        have hr := eq_sum_basis_of_poleOrderLe hC (C.ring.sub_mem (c l).2 (C.ring.mul_mem (hD l₀) (hq l))) (hqp l)
        rw [hr, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
        refine Submodule.sum_mem _ fun k _ => ?_
        have : ((c l : K⸨X⸩) - D l₀ * q l).coeff (-((k : ℕ) : ℤ)) • C.f k * D l =
            ((c l : K⸨X⸩) - D l₀ * q l).coeff (-((k : ℕ) : ℤ)) • productFamily D C.f l₀ shiftedDeg PrimeFieldClosure (Sum.inr (l, k)) := by
          simp only [productFamily, Sum.elim_inr]
          rw [smul_eq_algebraMap_mul, smul_eq_algebraMap_mul]; ring
        rw [this]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
      have hLinearSumBound : PoleOrderLe3 (d + PrimeFieldClosure) (∑ l, ((c l : K⸨X⸩) - D l₀ * q l) * D l) :=
        PoleOrderLe3.sum2 _ _ fun l _ => ((hqp l).mul (hd l)).mono (by omega)
      have hMemQ : Q ∈ C.ring := C.ring.sum_mem fun l _ => C.ring.mul_mem (hq l) (hD l)
      have hQBound22 : PoleOrderLe3 shiftedDeg Q := by
        refine poleOrderLe_of_monic_mul hm ?_
        have : D l₀ * Q = x - ∑ l, ((c l : K⸨X⸩) - D l₀ * q l) * D l := by
          rw [hRewrite5]; ring
        rw [this]
        exact hxp.sub2 (hLinearSumBound.mono (by omega))
      rw [hRewrite5]
      refine Submodule.add_mem _ ?_ hMemR2
      rw [eq_sum_basis_of_poleOrderLe hC hMemQ hQBound22, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
      refine Submodule.sum_mem _ fun j _ => ?_
      have : D l₀ * (Q.coeff (-((j : ℕ) : ℤ)) • C.f j) =
          Q.coeff (-((j : ℕ) : ℤ)) • productFamily D C.f l₀ shiftedDeg PrimeFieldClosure (Sum.inl j) := by
        simp only [productFamily, Sum.elim_inl]
        rw [smul_eq_algebraMap_mul, smul_eq_algebraMap_mul]; ring
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    rw [eq_top_iff, ← (Pi.basisFun K _).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hfi := Submodule.apply_mem_span_image_of_mem_span (restrictCoordsLinearMap K C.order_nonpos_and_gap_encard_eq P)
      (hSpan (C.f i) (hfMem4 _) ((basis_poleOrderLe hC i).mono (max_le (by have := i.1.2; omega) (by omega))))
    rw [← Set.range_comp] at hfi
    have hSelection : restrictCoordsLinearMap K C.order_nonpos_and_gap_encard_eq P (C.f i) = Pi.basisFun K _ i := by
      funext i'
      simp only [Pi.basisFun_apply, restrictCoordsLinearMap, LinearMap.coe_mk, AddHom.coe_mk, nonGapCoeffs]
      rw [StandardFiltrationRing.basis_coeff_neg_nongap hC i'.2, Pi.single_apply]
      congr 1
      exact propext ⟨fun h => Subtype.ext (Fin.ext h), fun h => by rw [h]⟩
    rw [← hSelection]
    exact hfi

theorem exists_unit_ideal_witnesses {R : Type} [CommRing R] {g : ℕ} {C : SaturatedFiltration R g} (hC : C.IsStandard) {ι : Type}
    [Fintype ι] (D : ι → R⸨X⸩) (hD : ∀ l, D l ∈ C.ring) (l₀ : ι) {m : ℕ} (hm : IsMonicPole m (D l₀)) :
    ∃ (r : ℕ) (δ : Fin r → R), ∀ (L : Type) [Field L] (ρ : R →+* L), (∃ k, ρ (δ k) ≠ 0) ↔
      Ideal.span (Set.range fun l =>
        (⟨(D l).map ρ, BaseChange.map_mem_filtration_ring ρ (hD l)⟩ : (C.map ρ).ring)) = ⊤ := by
  classical
  choose p hp using fun l => exists_poleOrderLe (D l)
  set d := ∑ l, p l
  have hd : ∀ l, PoleOrderLe3 d (D l) := fun l =>
    (hp l).mono (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))
  set PrimeFieldClosure := m + 2 * g
  set shiftedDeg := d + PrimeFieldClosure
  set P := m + shiftedDeg
  let M : ({i : Fin (P + 1) // (i : ℕ) ∉ C.order_nonpos_and_gap_encard_eq} → Fin (shiftedDeg + 1) ⊕ (ι × Fin (PrimeFieldClosure + 1))) →
      Matrix {i : Fin (P + 1) // (i : ℕ) ∉ C.order_nonpos_and_gap_encard_eq} {i : Fin (P + 1) // (i : ℕ) ∉ C.order_nonpos_and_gap_encard_eq} R :=
    fun e => Matrix.of fun i j => nonGapCoeffs C.order_nonpos_and_gap_encard_eq P (productFamily D C.f l₀ shiftedDeg PrimeFieldClosure (e j)) i
  refine ⟨Fintype.card _, fun k => (M ((Fintype.equivFin _).symm k)).det, fun L _ ρ => ?_⟩
  have hLogQLe : IsMonicPole m ((D l₀).map ρ) :=
    ⟨by rw [HahnSeries.map_coeff, hm.1, map_one], fun n hn => by rw [HahnSeries.map_coeff, hm.2 n hn, map_zero]⟩
  rw [← span_restrictCoords_iff_ideal_eq_top (BaseChange.isStandard_map2 ρ hC) (fun l => (D l).map ρ) _ l₀ hLogQLe
    (fun l => (hd l).map ρ)]
  change (∃ k, _) ↔ Submodule.span L (Set.range fun s => nonGapCoeffs C.order_nonpos_and_gap_encard_eq P
    (productFamily (fun l => (D l).map ρ) (fun j => (C.f j).map ρ) l₀ shiftedDeg PrimeFieldClosure s)) = ⊤
  rw [span_eq_top_iff_exists_det_ne_zero]
  have key : ∀ e, ρ (M e).det = (Matrix.of fun i j => nonGapCoeffs C.order_nonpos_and_gap_encard_eq P
      (productFamily (fun l => (D l).map ρ) (fun j => (C.f j).map ρ) l₀ shiftedDeg PrimeFieldClosure (e j)) i).det := by
    intro e
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, M, nonGapCoeffs]
    rw [← HahnSeries.map_coeff, map_product_family]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨_, (key _) ▸ hk⟩
  · rintro ⟨e, he⟩
    refine ⟨Fintype.equivFin _ e, ?_⟩
    show ρ (M ((Fintype.equivFin _).symm (Fintype.equivFin _ e))).det ≠ 0
    rw [Equiv.symm_apply_apply, key]
    exact he

end ArithmeticCore.MilnorWood2.Genus2.PolynomialElimination
