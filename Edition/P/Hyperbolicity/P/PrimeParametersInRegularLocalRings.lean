/- Reading edition
Uses dimension reduction by a parameter to prove that regular local rings are domains and
that distinct regular parameters are prime and do not divide one another.
-/

import P.Hyperbolicity.M.ModelChartCoversAndStalkEvaluation

namespace ArithmeticCore.Hyperbolic2.Log2.LocalMonomialGenerators

open IsLocalRing

theorem exists_nat_of_nonneg_le_nat {b : WithBot ℕ∞} {a : ℕ} (h0 : 0 ≤ b) (h : b ≤ a) :
    ∃ e : ℕ, b = e ∧ e ≤ a := by
  induction b using WithBot.recBotCoe with
  | bot => exact absurd h0 (by simp)
  | coe b =>
    induction b using ENat.recTopCoe with
    | top => exact absurd h (by rw [← WithBot.coe_natCast, WithBot.coe_le_coe]; simp)
    | coe e => exact ⟨e, by simp, by exact_mod_cast h⟩

theorem spanFinrank_range_le {S : Type*} [CommRing S] {d : ℕ} (w : Fin d → S) :
    (Ideal.span (Set.range w)).spanFinrank ≤ d := by
  refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range w)).trans ?_
  rw [← Set.image_univ]
  refine (Set.ncard_image_le Set.finite_univ).trans ?_
  simp [Set.ncard_univ]

theorem range_eq_insert_succAbove {α : Type*} {k : ℕ} (z : Fin (k + 1) → α)
    (i : Fin (k + 1)) : Set.range z = insert (z i) (Set.range (z ∘ i.succAbove)) := by
  ext y
  constructor
  · rintro ⟨j, rfl⟩
    rcases eq_or_ne j i with rfl | hji
    · exact Set.mem_insert _ _
    · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hji
      exact Set.mem_insert_of_mem _ ⟨l, rfl⟩
  · rintro (rfl | ⟨l, rfl⟩)
    · exact ⟨i, rfl⟩
    · exact ⟨_, rfl⟩

theorem isLocalRing_quotient_of_mem_maximal {R : Type*} [CommRing R] [IsLocalRing R] {x : R}
    (hx : x ∈ maximalIdeal R) : IsLocalRing (R ⧸ Ideal.span {x}) := by
  have : Nontrivial (R ⧸ Ideal.span {x}) := Ideal.Quotient.nontrivial_iff.mpr (by
    rw [Ne, Ideal.span_singleton_eq_top]
    exact (mem_maximalIdeal x).mp hx)
  exact .of_surjective' _ Ideal.Quotient.mk_surjective

theorem parameter_ne_zero {S : Type*} [CommRing S] [IsLocalRing S]
    [IsNoetherianRing S] {n : ℕ} {z : Fin n → S}
    (hz : SchemeGeometry.isRegularSystemOfParameters S n z) (i : Fin n) : z i ≠ 0 := by
  intro h0
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := i.pos; omega⟩
  have hSpanEq29 : Ideal.span (Set.range (z ∘ i.succAbove)) = maximalIdeal S := by
    rw [← hz.1, range_eq_insert_succAbove z i, h0, Ideal.span_insert_zero]
  have h1 := ringKrullDim_le_spanFinrank_maximalIdeal S
  rw [← hz.2, ← hSpanEq29] at h1
  have h2 := spanFinrank_range_le (z ∘ i.succAbove)
  have : k + 1 ≤ k := le_trans (by exact_mod_cast h1) h2
  omega

theorem extend_to_maximalIdeal_generators {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {d : ℕ} (hd : (maximalIdeal R).spanFinrank = d + 1) {x : R}
    (hx : x ∈ maximalIdeal R) (hx2 : x ∉ maximalIdeal R ^ 2) :
    ∃ w : Fin d → R, Ideal.span (insert x (Set.range w)) = maximalIdeal R := by
  classical
  have hfin : Module.finrank (ResidueField R) (CotangentSpace R) = d + 1 := by
    rw [← spanFinrank_maximalIdeal_eq_finrank_cotangentSpace]
    exact hd
  let x' : maximalIdeal R := ⟨x, hx⟩
  let v : CotangentSpace R := (maximalIdeal R).toCotangent x'
  have hWitness : v ≠ 0 := fun h ↦ hx2 ((Ideal.toCotangent_eq_zero _ _).mp h)
  let P : Submodule (ResidueField R) (CotangentSpace R) := Submodule.span (ResidueField R) {v}
  have hP : Module.finrank (ResidueField R) (CotangentSpace R ⧸ P) = d := by
    have h1 := Submodule.finrank_quotient_add_finrank P
    rw [finrank_span_singleton hWitness, hfin] at h1
    omega
  let b := Module.finBasisOfFinrankEq (ResidueField R) (CotangentSpace R ⧸ P) hP
  choose u hu using fun j ↦ Submodule.Quotient.mk_surjective P (b j)
  choose y hy using fun j ↦ Ideal.toCotangent_surjective (maximalIdeal R) (u j)
  refine ⟨fun j ↦ (y j : R), ?_⟩
  have key : Submodule.span (ResidueField R)
      ((maximalIdeal R).toCotangent '' (insert x' (Set.range y))) = ⊤ := by
    set S := Submodule.span (ResidueField R)
      ((maximalIdeal R).toCotangent '' (insert x' (Set.range y)))
    have hPIn : P ≤ S := by
      rw [Submodule.span_le, Set.singleton_subset_iff]
      exact Submodule.subset_span ⟨x', Set.mem_insert _ _, rfl⟩
    have hMapEq12 : S.map P.mkQ = ⊤ := by
      rw [eq_top_iff, ← b.span_eq, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact ⟨u j, Submodule.subset_span ⟨y j, Set.mem_insert_of_mem _ ⟨j, rfl⟩, hy j⟩, hu j⟩
    rw [Submodule.map_mkQ_eq_top, sup_eq_right.mpr hPIn] at hMapEq12
    exact hMapEq12
  rw [CotangentSpace.span_image_eq_top_iff] at key
  have h := congrArg (Submodule.map (maximalIdeal R).subtype) key
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype] at h
  convert h using 2
  rw [Set.image_insert_eq, ← Set.range_comp]
  rfl

theorem regular_quotient_by_parameter {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {d : ℕ} (hdim : ringKrullDim R = (d + 1 : ℕ)) {x : R} {w : Fin d → R}
    (hw : Ideal.span (insert x (Set.range w)) = maximalIdeal R)
    [IsLocalRing (R ⧸ Ideal.span {x})] :
    IsRegularLocalRing (R ⧸ Ideal.span {x}) ∧ ringKrullDim (R ⧸ Ideal.span {x}) = d ∧
      Ideal.span (Set.range (Ideal.Quotient.mk (Ideal.span {x}) ∘ w)) =
        maximalIdeal (R ⧸ Ideal.span {x}) := by
  have hxm : x ∈ maximalIdeal R := hw ▸ Ideal.subset_span (Set.mem_insert x _)
  have hIm : Ideal.span {x} ≤ maximalIdeal R := (Ideal.span_singleton_le_iff_mem _).mpr hxm
  have hx0 : Ideal.Quotient.mk (Ideal.span {x}) x = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self x)
  have hMapEq12 : (maximalIdeal R).map (Ideal.Quotient.mk (Ideal.span {x})) =
      maximalIdeal (R ⧸ Ideal.span {x}) := by
    rcases Ideal.map_eq_top_or_isMaximal_of_surjective (Ideal.Quotient.mk (Ideal.span {x}))
      Ideal.Quotient.mk_surjective (maximalIdeal.isMaximal R) with h | h
    · exfalso
      have h' := congrArg (Ideal.comap (Ideal.Quotient.mk (Ideal.span {x}))) h
      rw [Ideal.comap_map_of_surjective (Ideal.Quotient.mk (Ideal.span {x}))
          Ideal.Quotient.mk_surjective, Ideal.comap_top,
        ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hIm] at h'
      exact (maximalIdeal.isMaximal R).ne_top h'
    · exact eq_maximalIdeal h
  have hSpanEq29 : Ideal.span (Set.range (Ideal.Quotient.mk (Ideal.span {x}) ∘ w)) =
      maximalIdeal (R ⧸ Ideal.span {x}) := by
    rw [← hMapEq12, ← hw, Ideal.map_span, Set.image_insert_eq, hx0, Ideal.span_insert_zero,
      Set.range_comp]
  have hSpanRank : (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank ≤ d :=
    hSpanEq29 ▸ spanFinrank_range_le _
  have hLeOne2 := ringKrullDim_le_spanFinrank_maximalIdeal (R ⧸ Ideal.span {x})
  have hMapLe : ringKrullDim R ≤ ringKrullDim (R ⧸ Ideal.span {x}) + 1 := by
    rw [← maximalIdeal_height_eq_ringKrullDim]
    exact Ideal.height_le_ringKrullDim_quotient_add_one hxm
  obtain ⟨e, he, -⟩ := exists_nat_of_nonneg_le_nat ringKrullDim_nonneg_of_nontrivial
    (hLeOne2.trans (by exact_mod_cast hSpanRank))
  rw [hdim, he] at hMapLe
  rw [he] at hLeOne2
  have hde : d ≤ e := by
    have : d + 1 ≤ e + 1 := by exact_mod_cast hMapLe
    omega
  have exists_integer_log_deriv_relation : e ≤ (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank := by exact_mod_cast hLeOne2
  have hed : e = d := by omega
  refine ⟨IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ ?_, by rw [he, hed], hSpanEq29⟩
  rw [he, hed]
  exact_mod_cast hSpanRank

theorem regular_local_domain_of_dim (d : ℕ) :
    ∀ (R : Type) [CommRing R] [IsRegularLocalRing R], ringKrullDim R = d → IsDomain R := by
  induction d with
  | zero =>
    intro R _ _ hd
    have h0 : (maximalIdeal R).spanFinrank = 0 := by
      have := IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)
      rw [hd] at this
      exact_mod_cast this
    rw [Submodule.spanFinrank_eq_zero_iff_eq_bot (maximalIdeal R).fg_of_isNoetherianRing,
      ← isField_iff_maximalIdeal_eq] at h0
    exact h0.isDomain
  | succ e ih =>
    intro R _ _ hd
    classical
    have hSpanRank : (maximalIdeal R).spanFinrank = e + 1 := by
      have := IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)
      rw [hd] at this
      exact_mod_cast this
    have hfin := minimalPrimes.finite_of_isNoetherianRing R
    obtain ⟨x, hxm, hx2, hxp⟩ : ∃ x ∈ maximalIdeal R,
        x ∉ maximalIdeal R ^ 2 ∧ ∀ p ∈ minimalPrimes R, x ∉ p := by
      by_contra! H
      have hsub : ((maximalIdeal R : Ideal R) : Set R) ⊆
          ⋃ i ∈ (↑(insert (maximalIdeal R ^ 2) hfin.toFinset) : Set (Ideal R)),
            ((fun i : Ideal R ↦ i) i : Set R) := by
        intro y hy
        simp only [Set.mem_iUnion]
        by_cases hy2 : y ∈ maximalIdeal R ^ 2
        · exact ⟨_, by simp, hy2⟩
        · obtain ⟨p, hp, hyp⟩ := H y hy hy2
          exact ⟨p, by simp [hp], hyp⟩
      obtain ⟨i, hi, hmi⟩ := (Ideal.subset_union_prime (f := fun i : Ideal R ↦ i)
        (maximalIdeal R ^ 2) (maximalIdeal R ^ 2) (fun i hi h1 _ ↦ by
          rw [Finset.mem_insert, Set.Finite.mem_toFinset] at hi
          exact (hi.resolve_left h1).1.1)).mp hsub
      rw [Finset.mem_insert, Set.Finite.mem_toFinset] at hi
      rcases hi with rfl | hi
      · have hbot : maximalIdeal R = ⊥ :=
          Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R) (maximalIdeal R)
            (maximalIdeal R).fg_of_isNoetherianRing (by rwa [Ideal.smul_eq_mul, ← pow_two])
            (jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge
        rw [← Submodule.spanFinrank_eq_zero_iff_eq_bot
          (maximalIdeal R).fg_of_isNoetherianRing] at hbot
        omega
      · have hip : i.IsPrime := hi.1.1
        have heq : maximalIdeal R = i := (maximalIdeal.isMaximal R).eq_of_le hip.ne_top hmi
        subst heq
        have h0 := Ideal.height_eq_zero_iff.mpr hi
        have := maximalIdeal_height_eq_ringKrullDim (R := R)
        rw [h0, hd] at this
        exact absurd this (by norm_cast)
    obtain ⟨w, hw⟩ := extend_to_maximalIdeal_generators hSpanRank hxm hx2
    have := isLocalRing_quotient_of_mem_maximal hxm
    obtain ⟨hreg, hDimBound, -⟩ := regular_quotient_by_parameter hd hw
    have := hreg
    have hprime : (Ideal.span {x}).IsPrime :=
      (Ideal.Quotient.isDomain_iff_prime _).mp (ih (R ⧸ Ideal.span {x}) hDimBound)
    obtain ⟨p, hp, hpx⟩ := Ideal.exists_minimalPrimes_le (I := ⊥) (J := Ideal.span {x}) bot_le
    have hpp : p.IsPrime := hp.1.1
    have hle : p ≤ Ideal.span {x} • p := by
      intro a ha
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp (hpx ha)
      have hc : c ∈ p := (hpp.mem_or_mem ha).resolve_right (hxp p hp)
      rw [Ideal.smul_eq_mul, mul_comm c x]
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self x) hc
    have hbot : p = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (Ideal.span {x}) p
      p.fg_of_isNoetherianRing hle
      (le_trans ((Ideal.span_singleton_le_iff_mem _).mpr hxm)
        (jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge)
    rw [hbot] at hpp
    have : NoZeroDivisors R := ⟨fun {a b} h ↦ by
      have := hpp.mem_or_mem (show a * b ∈ (⊥ : Ideal R) by simp [h])
      simpa using this⟩
    exact NoZeroDivisors.to_isDomain R

theorem regular_local_isDomain (R : Type) [CommRing R] [IsRegularLocalRing R] :
    IsDomain R := by
  obtain ⟨d, hd, -⟩ := exists_nat_of_nonneg_le_nat ringKrullDim_nonneg_of_nontrivial
    (ringKrullDim_le_spanFinrank_maximalIdeal R)
  exact regular_local_domain_of_dim d R hd

theorem regular_parameter_prime {R : Type} [CommRing R] [IsRegularLocalRing R]
    {n : ℕ} {z : Fin n → R} (hz : SchemeGeometry.isRegularSystemOfParameters R n z) (i : Fin n) :
    Prime (z i) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := i.pos; omega⟩
  have hxm : z i ∈ maximalIdeal R := hz.1 ▸ Ideal.subset_span ⟨i, rfl⟩
  have hw : Ideal.span (insert (z i) (Set.range (z ∘ i.succAbove))) = maximalIdeal R := by
    rw [← range_eq_insert_succAbove, hz.1]
  have := isLocalRing_quotient_of_mem_maximal hxm
  obtain ⟨hreg, -, -⟩ := regular_quotient_by_parameter hz.2.symm hw
  have := hreg
  exact (Ideal.span_singleton_prime (parameter_ne_zero hz i)).mp
    ((Ideal.Quotient.isDomain_iff_prime _).mp
      (regular_local_isDomain (R ⧸ Ideal.span {z i})))

theorem distinct_parameters_not_dvd {R : Type} [CommRing R] [IsRegularLocalRing R]
    {n : ℕ} {z : Fin n → R} (hz : SchemeGeometry.isRegularSystemOfParameters R n z) {i j : Fin n}
    (hij : i ≠ j) : ¬ z i ∣ z j := by
  intro hdvd
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := i.pos; omega⟩
  have hxm : z i ∈ maximalIdeal R := hz.1 ▸ Ideal.subset_span ⟨i, rfl⟩
  have hw : Ideal.span (insert (z i) (Set.range (z ∘ i.succAbove))) = maximalIdeal R := by
    rw [← range_eq_insert_succAbove, hz.1]
  have := isLocalRing_quotient_of_mem_maximal hxm
  obtain ⟨hreg, hdim, hSpanEq29⟩ := regular_quotient_by_parameter hz.2.symm hw
  have := hreg
  have hQuotientGeometry : SchemeGeometry.isRegularSystemOfParameters (R ⧸ Ideal.span {z i}) k
      (Ideal.Quotient.mk (Ideal.span {z i}) ∘ z ∘ i.succAbove) := ⟨hSpanEq29, hdim.symm⟩
  obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq hij.symm
  apply parameter_ne_zero hQuotientGeometry l
  simp only [Function.comp_apply, hl]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hdvd)

end ArithmeticCore.Hyperbolic2.Log2.LocalMonomialGenerators
