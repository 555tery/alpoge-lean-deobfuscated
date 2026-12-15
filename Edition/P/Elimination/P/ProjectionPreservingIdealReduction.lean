/- Reading edition
Uses algebraic dependence to reduce subspace dimension while preserving a linear image,
then transfers the resulting power inclusions to polynomial ideals.
-/

import P.Elimination.W.WeightedPolynomialEliminationPrinciplesPart2

section

open MvPolynomial Finsupp
noncomputable section
namespace ArithmeticCore.PolynomialElimination

theorem polynomialDependence : PolynomialTranscendenceBound := by
  intro L σ _ _ v hWitness
  have h := hWitness.cardinalMk_le_trdeg
  rw [← (MvPolynomial.optionEquivLeft L σ).trdeg_eq, MvPolynomial.trdeg_of_isDomain] at h
  simp [Cardinal.mk_fintype] at h

end ArithmeticCore.PolynomialElimination

end

end

section

open MvPolynomial Finsupp Submodule Module
noncomputable section
namespace ArithmeticCore.PolynomialElimination

section BasicProperties

variable {L A : Type*} [Field L] [CommRing A] [Algebra L A]

private lemma sup_pow_succ_le (X Y : Submodule L A) (n : ℕ) :
    (X ⊔ Y) ^ (n + 1) ≤ X * (X ⊔ Y) ^ n ⊔ Y ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc (X ⊔ Y) ^ (n + 1 + 1) = X * (X ⊔ Y) ^ (n + 1) ⊔ Y * (X ⊔ Y) ^ (n + 1) := by
          rw [pow_succ' _ (n + 1), Submodule.sup_mul]
      _ ≤ X * (X ⊔ Y) ^ (n + 1) ⊔ (X * (Y * (X ⊔ Y) ^ n) ⊔ Y ^ (n + 1 + 1)) := by
          refine sup_le_sup_left ?_ _
          calc Y * (X ⊔ Y) ^ (n + 1) ≤ Y * (X * (X ⊔ Y) ^ n ⊔ Y ^ (n + 1)) := mul_le_mul' le_rfl ih
            _ = X * (Y * (X ⊔ Y) ^ n) ⊔ Y ^ (n + 1 + 1) := by
              rw [Submodule.mul_sup, pow_succ' Y (n + 1), mul_left_comm]
      _ ≤ X * (X ⊔ Y) ^ (n + 1) ⊔ Y ^ (n + 1 + 1) := by
          refine sup_le le_sup_left (sup_le (le_sup_of_le_left ?_) le_sup_right)
          rw [pow_succ' _ n]
          exact mul_le_mul' le_rfl (mul_le_mul' le_sup_right le_rfl)

private lemma one_sup_pow_le_sup_powers (W : Submodule L A) (n : ℕ) : (1 ⊔ W) ^ n ≤ ⨆ j ≤ n, W ^ j := by
  induction n with
  | zero => exact le_iSup₂_of_le 0 le_rfl (by rw [pow_zero, pow_zero])
  | succ n ih =>
    rw [pow_succ, Submodule.mul_sup, mul_one]
    refine sup_le (ih.trans (iSup₂_mono' fun j hj => ⟨j, hj.trans n.le_succ, le_rfl⟩)) ?_
    refine (mul_le_mul' ih le_rfl).trans ?_
    rw [Submodule.iSup_mul]
    refine iSup_le fun j => ?_
    rw [Submodule.iSup_mul]
    refine iSup_le fun hj => le_iSup₂_of_le (j + 1) (by omega) ?_
    rw [pow_succ]

private lemma remove_one_from_power_reduction {W W' : Submodule L A} (h' : W' ≤ W) (s : ℕ)
    (h : (1 ⊔ W) ^ (s + 1) ≤ (1 ⊔ W') * (1 ⊔ W) ^ s) :
    W ^ (s + 1) ≤ W' * W ^ s ⊔ ⨆ j ≤ s, W ^ j := by
  refine (pow_le_pow_left' le_sup_right _).trans (h.trans ?_)
  rw [Submodule.sup_mul, one_mul]
  refine sup_le ((one_sup_pow_le_sup_powers W s).trans le_sup_right)
      ((mul_le_mul' le_rfl (one_sup_pow_le_sup_powers W s)).trans ?_)
  rw [Submodule.mul_iSup]
  refine iSup_le fun j => ?_
  rw [Submodule.mul_iSup]
  refine iSup_le fun hj => ?_
  rcases hj.lt_or_eq with hj | rfl
  · refine le_sup_of_le_right (le_iSup₂_of_le (j + 1) hj ?_)
    rw [pow_succ']
    exact mul_le_mul' h' le_rfl
  · exact le_sup_left

private lemma iterate_power_reduction {E E₁ : Submodule L A} (a : ℕ)
    (h : E ^ (a + 1) ≤ E₁ * E ^ a) (j : ℕ) :
    E ^ (a + j) ≤ E₁ ^ j * E ^ a := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc E ^ (a + (j + 1)) = E ^ (a + j) * E := by rw [← add_assoc, pow_succ]
      _ ≤ E₁ ^ j * E ^ a * E := mul_le_mul' ih le_rfl
      _ = E₁ ^ j * E ^ (a + 1) := by rw [mul_assoc, pow_succ]
      _ ≤ E₁ ^ j * (E₁ * E ^ a) := mul_le_mul' le_rfl h
      _ = E₁ ^ (j + 1) * E ^ a := by rw [pow_succ, mul_assoc]

private lemma compose_power_reductions {E E₁ E₂ : Submodule L A} (h₁ : E₁ ≤ E) (a b : ℕ)
    (ha : E ^ (a + 1) ≤ E₁ * E ^ a) (hb : E₁ ^ (b + 1) ≤ E₂ * E₁ ^ b) :
    E ^ (a + b + 1) ≤ E₂ * E ^ (a + b) :=
  calc E ^ (a + b + 1) = E ^ (a + (b + 1)) := by rw [add_assoc]
    _ ≤ E₁ ^ (b + 1) * E ^ a := iterate_power_reduction           a ha (b + 1)
    _ ≤ E₂ * E₁ ^ b * E ^ a := mul_le_mul' hb le_rfl
    _ ≤ E₂ * E ^ b * E ^ a := mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' h₁ b)) le_rfl
    _ = E₂ * E ^ (a + b) := by rw [mul_assoc, ← pow_add, add_comm b]

end BasicProperties

section Auxiliary21

variable {σ L A : Type*} [Field L] [CommRing A] [Algebra L A]

private lemma finsupp_prod_eq_multiset_prod {M : Type*} [CommMonoid M] (d : σ →₀ ℕ) (f : σ → M) :
    (d.prod fun i k => f i ^ k) = ((toMultiset d).map f).prod := by
  simp [toMultiset_map, prod_toMultiset, prod_mapDomain_index, pow_add]

private lemma multiset_prod_mem_pow {W : Submodule L A} {v : σ → A} (hWitness : ∀ i, v i ∈ W)
    (S : Multiset σ) :
    (S.map v).prod ∈ W ^ Multiset.card S := by
  induction S using Multiset.induction_on with
  | empty =>
    rw [Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero, pow_zero]
    exact one_le.mp le_rfl
  | cons i S ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
    exact mul_mem_mul (hWitness i) ih

private lemma prod_sub_smul_pow_mem {W W₁ : Submodule L A} {v : σ → A} {ξ : σ → L} {u : A} (hu : u ∈ W)
    (hWitness : ∀ i, v i ∈ W) (hv₁ : ∀ i, v i - ξ i • u ∈ W₁) (S : Multiset σ) :
    (S.map v).prod - (S.map ξ).prod • u ^ Multiset.card S ∈ W₁ * W ^ (Multiset.card S - 1) := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons i S ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, Nat.add_sub_cancel]
    have key : v i * (S.map v).prod - (ξ i * (S.map ξ).prod) • u ^ (Multiset.card S + 1) =
        v i * ((S.map v).prod - (S.map ξ).prod • u ^ Multiset.card S) +
          (v i - ξ i • u) * ((S.map ξ).prod • u ^ Multiset.card S) := by
      simp only [Algebra.smul_def, map_mul]
      ring
    rw [key]
    refine add_mem ?_ (mul_mem_mul (hv₁ i) (smul_mem _ _ (pow_mem_pow _ hu _)))
    rcases Nat.eq_zero_or_pos (Multiset.card S) with h0 | hpos
    · rw [Multiset.card_eq_zero.mp h0]
      simp
    · have e : W₁ * W ^ Multiset.card S = W * (W₁ * W ^ (Multiset.card S - 1)) := by
        rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel hpos]
      rw [e]
      exact mul_mem_mul (hWitness i) ih

private lemma aeval_sub_top_component_mem {W W₁ : Submodule L A} {v : σ → A} {ξ : σ → L} {u : A} (hu : u ∈ W)
    (hWitness : ∀ i, v i ∈ W) (hv₁ : ∀ i, v i - ξ i • u ∈ W₁) (n : ℕ) (Q : MvPolynomial σ L)
    (hQ : Q.totalDegree ≤ n + 1) :
    aeval v Q - eval ξ (homogeneousComponent (n + 1) Q) • u ^ (n + 1) ∈ (1 ⊔ W₁) * (1 ⊔ W) ^ n := by
  let Φ : MvPolynomial σ L →ₗ[L] A := (aeval v).toLinearMap -
    LinearMap.smulRight ((aeval ξ).toLinearMap ∘ₗ homogeneousComponent (n + 1)) (u ^ (n + 1))
  change Φ Q ∈ _
  rw [Q.as_sum, map_sum]
  refine sum_mem fun d hd => ?_
  have hd' : d.degree ≤ n + 1 := (le_totalDegree hd).trans hQ
  have hcard : Multiset.card (toMultiset d) = d.degree := by
    rw [card_toMultiset, degree_apply]
    rfl
  have hMonomialEqSmul : monomial d (Q.coeff d) = Q.coeff d • monomial d 1 := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hMonomialEqSmul, map_smul]
  refine smul_mem _ _ ?_
  simp only [Φ, LinearMap.sub_apply, AlgHom.toLinearMap_apply, LinearMap.smulRight_apply,
    LinearMap.coe_comp, Function.comp_apply, aeval_monomial, map_one, one_mul,
    homogeneousComponent_of_mem (isHomogeneous_monomial (1 : L) rfl), finsupp_prod_eq_multiset_prod]
  split_ifs with h
  · rw [aeval_monomial, map_one, one_mul, finsupp_prod_eq_multiset_prod]
    have hk : Multiset.card (toMultiset d) - 1 = n := by omega
    have hmem := prod_sub_smul_pow_mem hu hWitness hv₁ (toMultiset d)
    rw [hk, hcard, ← h] at hmem
    have hle : W₁ * W ^ n ≤ (1 ⊔ W₁) * (1 ⊔ W) ^ n :=
        mul_le_mul' le_sup_right (pow_le_pow_left' le_sup_right _)
    exact hle hmem
  · rw [map_zero, zero_smul, sub_zero]
    have hle : (1 ⊔ W) ^ Multiset.card (toMultiset d) ≤ (1 ⊔ W) ^ n :=
        pow_le_pow_right₀ le_sup_left (by omega)
    have hmem : ((toMultiset d).map v).prod ∈ (1 ⊔ W) ^ n :=
      hle ((pow_le_pow_left' (le_sup_right : W ≤ 1 ⊔ W) _) (multiset_prod_mem_pow hWitness _))
    refine mul_le_mul' (le_sup_left : (1 : Submodule L A) ≤ 1 ⊔ W₁) le_rfl ?_
    rwa [one_mul]

end Auxiliary21

section Step

variable {K L A Y : Type} [Field K] [Infinite K] [Field L] [Algebra K L] [CommRing A] [Nontrivial A]
  [Algebra L A] [Algebra K A] [IsScalarTower K L A] [AddCommGroup Y] [Module K Y]

private lemma exists_smaller_submodule_map_eq_pow_le (t : ℕ) (V : Submodule K A) (π : A →ₗ[K] Y) (hTransBound2 : HasTranscendenceBound L A t)
    [FiniteDimensional K V] (hV : t < finrank K V) (hπ : finrank K (V.map π) ≤ t) :
    ∃ V₁ : Submodule K A, V₁ ≤ V ∧ finrank K V₁ < finrank K V ∧ V₁.map π = V.map π ∧ ∃ n : ℕ,
      (1 ⊔ span L (V : Set A)) ^ (n + 1) ≤
          (1 ⊔ span L (V₁ : Set A)) * (1 ⊔ span L (V : Set A)) ^ n := by
  set N := finrank K V
  let b := finBasis K V
  let v : Fin N → A := fun i => (b i : A)
  obtain ⟨G, hAevalGZero, hGNeZero⟩ : ∃ G : MvPolynomial (Fin N) L, aeval v G = 0 ∧ G ≠ 0 := by
    have hnot : ¬ AlgebraicIndependent L v := fun h =>
      hTransBound2 (v ∘ Fin.castLE hV) (h.comp _ (Fin.castLE_injective hV))
    rw [algebraicIndependent_iff] at hnot
    obtain ⟨G, hG⟩ := not_forall.1 hnot
    exact ⟨G, not_imp.1 hG⟩
  obtain ⟨n, hn⟩ : ∃ n, G.totalDegree = n + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => hGNeZero ?_
    rw [totalDegree_eq_zero_iff_eq_C] at h0
    rw [h0, aeval_C] at hAevalGZero
    rw [h0, (algebraMap L A).injective (hAevalGZero.trans (map_zero _).symm), C_0]
  have hF : homogeneousComponent (n + 1) G ≠ 0 := by
    obtain ⟨d, hd, hdeg⟩ := Finset.exists_mem_eq_sup G.support (support_nonempty.2 hGNeZero) fun d =>
        d.degree
    intro hF0
    have hc : (homogeneousComponent (n + 1) G).coeff d = 0 := by
      rw [hF0]
      simp
    rw [coeff_homogeneousComponent] at hc
    split_ifs at hc with h
    · exact (MvPolynomial.mem_support_iff.1 hd) hc
    · exact h (by rw [← hdeg, ← hn, totalDegree]; rfl)
  set F := homogeneousComponent (n + 1) G
  obtain ⟨u, hPiUZero, hu0⟩ : ∃ u : V, π u = 0 ∧ u ≠ 0 := by
    by_contra! hcon
    have hinj : Function.Injective (π ∘ₗ V.subtype) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      exact fun x hx => hcon x hx
    have := LinearMap.finrank_range_of_inj hinj
    rw [LinearMap.range_comp, range_subtype] at this
    omega
  set c := b.equivFun u
  set lin : MvPolynomial (Fin N) L := ∑ i, C (algebraMap K L (c i)) * X i
  have hLinNeZero : lin ≠ 0 := by
    obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
      by_contra! h0
      exact hu0 (b.equivFun.injective (by rw [map_zero]; exact funext h0))
    intro h0
    have := congrArg (eval (Pi.single i 1)) h0
    simp [lin, Pi.single_apply, hi] at this
  have hInfiniteRange : ∀ _ : Fin N, (Set.range (algebraMap K L)).Infinite := fun _ =>
    Set.infinite_range_of_injective (algebraMap K L).injective
  obtain ⟨x, hx, hxH⟩ : ∃ x ∈ Set.pi Set.univ fun _ => Set.range (algebraMap K L),
      eval x (F * lin) ≠ 0 := by
    by_contra! hcon
    exact mul_ne_zero hF hLinNeZero (funext_set _ hInfiniteRange (by simpa using hcon))
  choose ξ hξ using fun i => hx i (Set.mem_univ i)
  have hx' : x = fun i => algebraMap K L (ξ i) := funext fun i => (hξ i).symm
  rw [eval_mul] at hxH
  let ℓ : V →ₗ[K] K := b.constr K ξ
  have hEllUNeZero : ℓ u ≠ 0 := by
    intro h0
    apply right_ne_zero_of_mul hxH
    have e : eval x lin = algebraMap K L (ℓ u) := by
      rw [hx', Module.Basis.constr_apply_fintype]
      simp [lin, c, map_sum]
    rw [e, h0, map_zero]
  set u₀ : V := (ℓ u)⁻¹ • u
  have hEllUZeroEqOne : ℓ u₀ = 1 := by
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hEllUNeZero]
  have hPiUZeroEqZero : π u₀ = 0 := by
    simp [u₀, hPiUZero]
  set V₁ := (LinearMap.ker ℓ).map V.subtype
  have hmem : ∀ y : V, ((y - ℓ y • u₀ : V) : A) ∈ V₁ := fun y =>
    ⟨y - ℓ y • u₀, by simp [LinearMap.mem_ker, hEllUZeroEqOne], rfl⟩
  have hV₁ : V₁ ≤ V := map_subtype_le _ _
  refine ⟨V₁, hV₁, ?_, ?_, ?_⟩
  · rw [finrank_map_subtype_eq]
    refine Submodule.finrank_lt fun htop => ?_
    have : u₀ ∈ LinearMap.ker ℓ := htop ▸ Submodule.mem_top
    rw [LinearMap.mem_ker, hEllUZeroEqOne] at this
    exact one_ne_zero this
  · refine le_antisymm (map_mono hV₁) ?_
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨_, hmem ⟨y, hy⟩, ?_⟩
    simp [hPiUZeroEqZero]
  set W := span L (V : Set A)
  set W₁ := span L (V₁ : Set A)
  have hUZeroMemW : (u₀ : A) ∈ W := subset_span u₀.2
  have hVMemW : ∀ i, v i ∈ W := fun i => subset_span (b i).2
  have hv₁ : ∀ i, v i - (fun i => algebraMap K L (ξ i)) i • (u₀ : A) ∈ W₁ := fun i => by
    have := hmem (b i)
    rw [show ℓ (b i) = ξ i from Module.Basis.constr_basis _ _ _ _] at this
    simp only [algebraMap_smul]
    exact subset_span (by simpa using this)
  have hWLeSupSpan : W ≤ W₁ ⊔ span L {(u₀ : A)} := by
    refine span_le.2 fun y hy => ?_
    have e : y = ((⟨y, hy⟩ - ℓ ⟨y, hy⟩ • u₀ : V) : A) + ℓ ⟨y, hy⟩ • (u₀ : A) := by simp
    rw [e]
    exact add_mem_sup (subset_span (hmem _)) (smul_of_tower_mem _ _ (mem_span_singleton_self _))
  have hW₁ : 1 ⊔ W₁ ≤ 1 ⊔ W := sup_le_sup_left (span_mono hV₁) _
  have hrel := aeval_sub_top_component_mem hUZeroMemW hVMemW hv₁ n G hn.le
  rw [hAevalGZero, zero_sub, neg_mem_iff, ← hx', smul_mem_iff _ (left_ne_zero_of_mul hxH)] at hrel
  refine ⟨n, ?_⟩
  calc (1 ⊔ W) ^ (n + 1) ≤ ((1 ⊔ W₁) ⊔ span L {(u₀ : A)}) ^ (n + 1) := by
        refine pow_le_pow_left' (sup_le (le_sup_of_le_left le_sup_left) (hWLeSupSpan.trans ?_)) _
        exact sup_le_sup_right le_sup_right _
    _ ≤ (1 ⊔ W₁) * ((1 ⊔ W₁) ⊔ span L {(u₀ : A)}) ^ n ⊔ span L {(u₀ : A)} ^ (n + 1) :=
        sup_pow_succ_le _ _ n
    _ ≤ (1 ⊔ W₁) * (1 ⊔ W) ^ n := by
        refine sup_le (mul_le_mul' le_rfl (pow_le_pow_left' (sup_le hW₁ ?_) n)) ?_
        · exact (span_le.2 (Set.singleton_subset_iff.2 hUZeroMemW)).trans le_sup_right
        · rw [span_pow, Set.singleton_pow, span_le, Set.singleton_subset_iff]
          exact hrel

private lemma exists_normalization_by_finrank (t : ℕ) (π : A →ₗ[K] Y) (hTransBound2 : HasTranscendenceBound L A t) (m : ℕ) :
    ∀ (V : Submodule K A) [FiniteDimensional K V], finrank K V ≤ m → finrank K (V.map π) ≤ t →
      ∃ V' : Submodule K A, V' ≤ V ∧ finrank K V' ≤ t ∧ V'.map π = V.map π ∧ ∃ s : ℕ,
        (1 ⊔ span L (V : Set A)) ^ (s + 1) ≤
            (1 ⊔ span L (V' : Set A)) * (1 ⊔ span L (V : Set A)) ^ s := by
  induction m with
  | zero => exact fun V _ hV _ => ⟨V, le_rfl, by omega, rfl, 0, by simp⟩
  | succ m ih =>
    intro V _ hV hπ
    by_cases ht : finrank K V ≤ t
    · exact ⟨V, le_rfl, ht, rfl, 0, by simp⟩
    obtain ⟨V₁, h₁, hlt, hπ₁, a, ha⟩ := exists_smaller_submodule_map_eq_pow_le t V π hTransBound2 (not_le.1 ht) hπ
    have : FiniteDimensional K V₁ := Submodule.finiteDimensional_of_le h₁
    obtain ⟨V', h', ht', hπ', c, hc⟩ := ih V₁ (by omega) (hπ₁ ▸ hπ)
    exact ⟨V', h'.trans h₁, ht', hπ'.trans hπ₁, a + c,
      compose_power_reductions (sup_le_sup_left (span_mono h₁) _) a c ha hc⟩

end Step

theorem reduceSubspacePreservingImage : ProjectionPreservingNormalization := by
  intro K L A Y _ _ _ _ _ _ _ _ _ _ _ t V π hTransBound2 hV hπ
  have : FiniteDimensional K V := Module.Finite.iff_fg.2 hV
  obtain ⟨V', h', ht', hπ', s, hs⟩ := exists_normalization_by_finrank t π hTransBound2 _ V le_rfl hπ
  exact ⟨V', s, h', ht', hπ', remove_one_from_power_reduction (span_mono h') s hs⟩

end ArithmeticCore.PolynomialElimination

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace ArithmeticCore.PolynomialElimination

section Graded

variable (K : Type) {O : Type} [Field K] [CommRing O] [Algebra K O]

private def monomialLinearMap (k : ℕ) : O →ₗ[K] Polynomial O :=
  (Polynomial.monomial k).restrictScalars K

private lemma monomial_linear_map_apply (k : ℕ) (u : O) :
    monomialLinearMap K k u = Polynomial.monomial k u := rfl

variable {K}

private lemma monomial_linear_map_mul (a b : ℕ) (x y : O) :
    monomialLinearMap K (a + b) (x * y) = monomialLinearMap K a x * monomialLinearMap K b y := by
  simp [monomial_linear_map_apply, Polynomial.monomial_mul_monomial]

private lemma map_mul_monomial_linear_map (a b : ℕ) (P Q : Submodule K O) :
    (P * Q).map (monomialLinearMap K (a + b)) = P.map (monomialLinearMap K a) * Q.map (monomialLinearMap K b) := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap, Submodule.mul_le]
    intro x hx y hy
    rw [Submodule.mem_comap, monomial_linear_map_mul]
    exact Submodule.mul_mem_mul (Submodule.mem_map_of_mem hx) (Submodule.mem_map_of_mem hy)
  · rw [Submodule.mul_le]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [← monomial_linear_map_mul]
    exact Submodule.mem_map_of_mem (Submodule.mul_mem_mul hx hy)

private lemma map_monomial_one_pow (U : Submodule K O) (k : ℕ) :
    U.map (monomialLinearMap K 1) ^ k = (U ^ k).map (monomialLinearMap K k) := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, Submodule.one_eq_span, Submodule.one_eq_span, Submodule.map_span,
      Set.image_singleton]
    simp [monomial_linear_map_apply]
  | succ k ih => rw [pow_succ, pow_succ, ih, map_mul_monomial_linear_map]

private lemma coeff_succ_eq_zero_of_mem_lower_pows (U : Submodule K O) (s : ℕ) {z : Polynomial O}
    (hz : z ∈ ⨆ j ≤ s, U.map (monomialLinearMap K 1) ^ j) : z.coeff (s + 1) = 0 := by
  have hle : (⨆ j ≤ s, U.map (monomialLinearMap K 1) ^ j) ≤
      LinearMap.ker ((Polynomial.lcoeff O (s + 1)).restrictScalars K) := by
    refine iSup₂_le fun j hj => ?_
    rw [map_monomial_one_pow, Submodule.map_le_iff_le_comap]
    intro x _
    simp only [Submodule.mem_comap, LinearMap.mem_ker, LinearMap.restrictScalars_apply,
      Polynomial.lcoeff_apply, monomial_linear_map_apply, Polynomial.coeff_monomial]
    simp [show j ≠ s + 1 by omega]
  simpa using hle hz

end Graded

theorem reduceIdealPowers : NormalizationToIdealReduction := by
  intro hP hN σ K _ _ _ J
  classical
  obtain ⟨S, hS⟩ := (IsNoetherian.noetherian J : J.FG)
  let U : Submodule K (MvPolynomial σ K) := Submodule.span K (S : Set (MvPolynomial σ K))
  let V : Submodule K (Polynomial (MvPolynomial σ K)) := U.map (monomialLinearMap K 1)
  have hVFG : V.FG := (Submodule.fg_span S.finite_toSet).map _
  obtain ⟨V', s, hVSub, hNormControl, -, hRadPowGeOne⟩ := hN K K (Polynomial (MvPolynomial σ K))
    (Polynomial (MvPolynomial σ K)) (Fintype.card σ + 1) V 0 (hP K σ) hVFG
        (by rw [Submodule.map_zero]; simp)
  simp only [Submodule.span_eq] at hRadPowGeOne
  have hinj : Function.Injective (monomialLinearMap K 1 : MvPolynomial σ K →
      Polynomial (MvPolynomial σ K)) :=
    Polynomial.monomial_injective 1
  set U' := V'.comap (monomialLinearMap K 1)
  have hMapComapEq : U'.map (monomialLinearMap K 1) = V' :=
    Submodule.map_comap_eq_of_le (hVSub.trans (LinearMap.map_le_range (f := monomialLinearMap K 1)))
  have hSubLeU : U' ≤ U := by
    intro x hx
    obtain ⟨y, hy, hyx⟩ := hVSub (Submodule.mem_comap.mp hx)
    rwa [← hinj hyx]
  have hrank : Module.finrank K U' ≤ Fintype.card σ + 1 := by
    rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj U'), hMapComapEq]
    exact hNormControl
  have key : U ^ (s + 1) ≤ U' * U ^ s := by
    intro u hu
    have h1 : monomialLinearMap K (s + 1) u ∈ V ^ (s + 1) := by
      rw [map_monomial_one_pow]; exact Submodule.mem_map_of_mem hu
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp (hRadPowGeOne h1)
    rw [← hMapComapEq, map_monomial_one_pow, ← map_mul_monomial_linear_map] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    have hUSpec := coeff_succ_eq_zero_of_mem_lower_pows U s hz
    have hc : w = u := by
      have := congrArg (fun q : Polynomial (MvPolynomial σ K) => q.coeff (s + 1)) hyz
      simpa [monomial_linear_map_apply, Polynomial.coeff_monomial, hUSpec, add_comm 1 s] using this
    rw [← hc]
    exact hw
  have hPowShiftLe : ∀ j, U ^ (s + j) ≤ U' ^ j * U ^ s := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      calc U ^ (s + (j + 1)) = U ^ (s + j) * U := by rw [← add_assoc, pow_succ]
        _ ≤ U' ^ j * U ^ s * U := mul_le_mul' ih le_rfl
        _ = U' ^ j * U ^ (s + 1) := by rw [mul_assoc, pow_succ]
        _ ≤ U' ^ j * (U' * U ^ s) := mul_le_mul' le_rfl key
        _ = U' ^ (j + 1) * U ^ s := by rw [pow_succ, mul_assoc]
  have : FiniteDimensional K U := FiniteDimensional.span_finset K S
  have : FiniteDimensional K U' := Submodule.finiteDimensional_of_le hSubLeU
  let b := Module.finBasis K U'
  let g : Fin (Fintype.card σ + 1) → MvPolynomial σ K := fun i =>
    if h : (i : ℕ) < Module.finrank K U' then (b ⟨i, h⟩ : MvPolynomial σ K) else 0
  have hg : ∀ i, g i ∈ U' := by
    intro i
    simp only [g]
    split_ifs
    · exact (b _).2
    · exact zero_mem _
  set I := Ideal.span (Set.range g)
  have hSubLeIdeal : U' ≤ I.restrictScalars K := by
    intro x hx
    have hx' : x = ∑ i, b.repr ⟨x, hx⟩ i • (b i : MvPolynomial σ K) := by
      have := congrArg U'.subtype (b.sum_repr ⟨x, hx⟩)
      rw [map_sum] at this
      simpa using this.symm
    rw [hx']
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    refine Ideal.subset_span ⟨⟨i, lt_of_lt_of_le i.2 hrank⟩, ?_⟩
    simp [g, i.2]
  have hPowLeIdealPow : ∀ j, U' ^ j ≤ (I ^ j).restrictScalars K := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, pow_succ]
      exact Submodule.mul_le.mpr fun x hx y hy => Ideal.mul_mem_mul (ih hx) (hSubLeIdeal hy)
  have hULeJ : U ≤ J.restrictScalars K :=
    Submodule.span_le.mpr fun x hx => hS ▸ Ideal.subset_span hx
  have hJLeSpan : J ≤ Ideal.span (↑U : Set (MvPolynomial σ K)) := by
    rw [← hS]
    exact Ideal.span_mono (Submodule.subset_span : (S : Set (MvPolynomial σ K)) ⊆ U)
  have hJPowLeSpan : ∀ n, J ^ n ≤ Ideal.span (↑(U ^ n) : Set (MvPolynomial σ K)) := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, Ideal.one_eq_top, top_le_iff, Ideal.eq_top_iff_one]
      exact Ideal.subset_span (Submodule.one_le.mp le_rfl)
    | succ n ih =>
      rw [pow_succ]
      refine (Ideal.mul_mono ih hJLeSpan).trans ?_
      rw [Ideal.span_mul_span, pow_succ]
      exact Ideal.span_mono (Submodule.mul_subset_mul _ _)
  refine ⟨g, s, fun i => hULeJ (hSubLeU (hg i)), fun j => (hJPowLeSpan (s + j)).trans (Ideal.span_le.mpr ?_)⟩
  intro x hx
  have hfin : U' ^ j * U ^ s ≤ (I ^ j).restrictScalars K :=
    Submodule.mul_le.mpr fun y hy z _ => Ideal.mul_mem_right z _ (hPowLeIdealPow j hy)
  exact hfin (hPowShiftLe j hx)

end ArithmeticCore.PolynomialElimination

end

end
