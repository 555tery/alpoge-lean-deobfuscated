import RationalAbc.Elimination.PolynomialDependence
import Mathlib.Algebra.Algebra.Operations
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.Ring

/-!
# Reducing a finite subspace while preserving its image

Project 11, P.M20280. Original mathematics: Alpöge–Anonymous–Claude.

If the image of a finite-dimensional K-subspace under π has dimension at
most t, and families of t+1 elements are algebraically dependent over L,
reduce the subspace to dimension at most t while preserving the image
and controlling powers of its L-span. K is an infinite subfield of L.
The relation's leading homogeneous component selects a functional
nonzero on a kernel vector. Its kernel cuts the dimension by one.
The power estimates make it possible to iterate this reduction.

The original proof is retained with descriptive names and shared
DependenceBound from P.M90124. No original proof imports are required.
-/

open MvPolynomial Finsupp Submodule Module

noncomputable section
namespace RationalAbcReading.Elimination

-- Project 11 · P.M90124 · lines 20–26
def SubspaceReduction : Prop :=
  ∀ (K L A Y : Type) [Field K] [Infinite K] [Field L] [Algebra K L] [CommRing A] [Nontrivial A] [Algebra L A]
    [Algebra K A] [IsScalarTower K L A] [AddCommGroup Y] [Module K Y] (t : ℕ) (V : Submodule K A) (π : A →ₗ[K] Y),
    DependenceBound L A t → V.FG → Module.finrank K (V.map π) ≤ t →
    ∃ (V' : Submodule K A) (s : ℕ), V' ≤ V ∧ Module.finrank K V' ≤ t ∧ V'.map π = V.map π ∧
      Submodule.span L (V : Set A) ^ (s + 1) ≤
        Submodule.span L (V' : Set A) * Submodule.span L (V : Set A) ^ s ⊔ ⨆ j ≤ s, Submodule.span L (V : Set A) ^ j

section SubmodulePowers

variable {L A : Type*} [Field L] [CommRing A] [Algebra L A]

-- Project 11 · P.M20280 · lines 11–26
private lemma sup_pow_le (X Y : Submodule L A) (n : ℕ) :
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

-- Project 11 · P.M20280 · lines 28–39
private lemma one_sup_pow_le (W : Submodule L A) (n : ℕ) : (1 ⊔ W) ^ n ≤ ⨆ j ≤ n, W ^ j := by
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

-- Project 11 · P.M20280 · lines 41–55
private lemma remove_unit_from_reduction {W W' : Submodule L A} (h' : W' ≤ W) (s : ℕ)
    (h : (1 ⊔ W) ^ (s + 1) ≤ (1 ⊔ W') * (1 ⊔ W) ^ s) :
    W ^ (s + 1) ≤ W' * W ^ s ⊔ ⨆ j ≤ s, W ^ j := by
  refine (pow_le_pow_left' le_sup_right _).trans (h.trans ?_)
  rw [Submodule.sup_mul, one_mul]
  refine sup_le ((one_sup_pow_le W s).trans le_sup_right) ((mul_le_mul' le_rfl (one_sup_pow_le W s)).trans ?_)
  rw [Submodule.mul_iSup]
  refine iSup_le fun j => ?_
  rw [Submodule.mul_iSup]
  refine iSup_le fun hj => ?_
  rcases hj.lt_or_eq with hj | rfl
  · refine le_sup_of_le_right (le_iSup₂_of_le (j + 1) hj ?_)
    rw [pow_succ']
    exact mul_le_mul' h' le_rfl
  · exact le_sup_left

-- Project 11 · P.M20280 · lines 57–66
private lemma power_reduction_iterate {E E₁ : Submodule L A} (a : ℕ) (h : E ^ (a + 1) ≤ E₁ * E ^ a) (j : ℕ) :
    E ^ (a + j) ≤ E₁ ^ j * E ^ a := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc E ^ (a + (j + 1)) = E ^ (a + j) * E := by rw [← add_assoc, pow_succ]
      _ ≤ E₁ ^ j * E ^ a * E := mul_le_mul' ih le_rfl
      _ = E₁ ^ j * E ^ (a + 1) := by rw [mul_assoc, pow_succ]
      _ ≤ E₁ ^ j * (E₁ * E ^ a) := mul_le_mul' le_rfl h
      _ = E₁ ^ (j + 1) * E ^ a := by rw [pow_succ, mul_assoc]

-- Project 11 · P.M20280 · lines 68–75
private lemma compose_power_reductions {E E₁ E₂ : Submodule L A} (h₁ : E₁ ≤ E) (a b : ℕ)
    (ha : E ^ (a + 1) ≤ E₁ * E ^ a) (hb : E₁ ^ (b + 1) ≤ E₂ * E₁ ^ b) :
    E ^ (a + b + 1) ≤ E₂ * E ^ (a + b) :=
  calc E ^ (a + b + 1) = E ^ (a + (b + 1)) := by rw [add_assoc]
    _ ≤ E₁ ^ (b + 1) * E ^ a := power_reduction_iterate           a ha (b + 1)
    _ ≤ E₂ * E₁ ^ b * E ^ a := mul_le_mul' hb le_rfl
    _ ≤ E₂ * E ^ b * E ^ a := mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' h₁ b)) le_rfl
    _ = E₂ * E ^ (a + b) := by rw [mul_assoc, ← pow_add, add_comm b]

end SubmodulePowers

section PolynomialEvaluation

variable {σ L A : Type*} [Field L] [CommRing A] [Algebra L A]

-- Project 11 · P.M20280 · lines 83–85
private lemma prod_eq_multiset_prod {M : Type*} [CommMonoid M] (d : σ →₀ ℕ) (f : σ → M) :
    (d.prod fun i k => f i ^ k) = ((toMultiset d).map f).prod := by
  simp [toMultiset_map, prod_toMultiset, prod_mapDomain_index, pow_add]

-- Project 11 · P.M20280 · lines 87–95
private lemma multiset_product_mem_pow {W : Submodule L A} {v : σ → A} (hv : ∀ i, v i ∈ W) (S : Multiset σ) :
    (S.map v).prod ∈ W ^ Multiset.card S := by
  induction S using Multiset.induction_on with
  | empty =>
    rw [Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero, pow_zero]
    exact one_le.mp le_rfl
  | cons i S ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
    exact mul_mem_mul (hv i) ih

-- Project 11 · P.M20280 · lines 97–117
private lemma product_difference_mem {W W₁ : Submodule L A} {v : σ → A} {ξ : σ → L} {u : A} (hu : u ∈ W)
    (hv : ∀ i, v i ∈ W) (hv₁ : ∀ i, v i - ξ i • u ∈ W₁) (S : Multiset σ) :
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
      exact mul_mem_mul (hv i) ih

-- Project 11 · P.M20280 · lines 119–151
private lemma evaluation_difference_mem {W W₁ : Submodule L A} {v : σ → A} {ξ : σ → L} {u : A} (hu : u ∈ W)
    (hv : ∀ i, v i ∈ W) (hv₁ : ∀ i, v i - ξ i • u ∈ W₁) (n : ℕ) (Q : MvPolynomial σ L)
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
  have hMonomial : monomial d (Q.coeff d) = Q.coeff d • monomial d 1 := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hMonomial, map_smul]
  refine smul_mem _ _ ?_
  simp only [Φ, LinearMap.sub_apply, AlgHom.toLinearMap_apply, LinearMap.smulRight_apply,
    LinearMap.coe_comp, Function.comp_apply, aeval_monomial, map_one, one_mul,
    homogeneousComponent_of_mem (isHomogeneous_monomial (1 : L) rfl), prod_eq_multiset_prod]
  split_ifs with h
  · rw [aeval_monomial, map_one, one_mul, prod_eq_multiset_prod]
    have hk : Multiset.card (toMultiset d) - 1 = n := by omega
    have hmem := product_difference_mem hu hv hv₁ (toMultiset d)
    rw [hk, hcard, ← h] at hmem
    have hle : W₁ * W ^ n ≤ (1 ⊔ W₁) * (1 ⊔ W) ^ n := mul_le_mul' le_sup_right (pow_le_pow_left' le_sup_right _)
    exact hle hmem
  · rw [map_zero, zero_smul, sub_zero]
    have hle : (1 ⊔ W) ^ Multiset.card (toMultiset d) ≤ (1 ⊔ W) ^ n := pow_le_pow_right₀ le_sup_left (by omega)
    have hmem : ((toMultiset d).map v).prod ∈ (1 ⊔ W) ^ n :=
      hle ((pow_le_pow_left' (le_sup_right : W ≤ 1 ⊔ W) _) (multiset_product_mem_pow hv _))
    refine mul_le_mul' (le_sup_left : (1 : Submodule L A) ≤ 1 ⊔ W₁) le_rfl ?_
    rwa [one_mul]

end PolynomialEvaluation

section Step

variable {K L A Y : Type} [Field K] [Infinite K] [Field L] [Algebra K L] [CommRing A] [Nontrivial A]
  [Algebra L A] [Algebra K A] [IsScalarTower K L A] [AddCommGroup Y] [Module K Y]

-- Project 11 · P.M20280 · lines 160–268
private lemma reduce_dimension_once (t : ℕ) (V : Submodule K A) (π : A →ₗ[K] Y) (hDependence : DependenceBound L A t)
    [FiniteDimensional K V] (hV : t < finrank K V) (hπ : finrank K (V.map π) ≤ t) :
    ∃ V₁ : Submodule K A, V₁ ≤ V ∧ finrank K V₁ < finrank K V ∧ V₁.map π = V.map π ∧ ∃ n : ℕ,
      (1 ⊔ span L (V : Set A)) ^ (n + 1) ≤ (1 ⊔ span L (V₁ : Set A)) * (1 ⊔ span L (V : Set A)) ^ n := by
  set N := finrank K V
  let b := finBasis K V
  let v : Fin N → A := fun i => (b i : A)
  obtain ⟨G, hRelation, hGne⟩ : ∃ G : MvPolynomial (Fin N) L, aeval v G = 0 ∧ G ≠ 0 := by
    have hnot : ¬ AlgebraicIndependent L v := fun h =>
      hDependence (v ∘ Fin.castLE hV) (h.comp _ (Fin.castLE_injective hV))
    rw [algebraicIndependent_iff] at hnot
    obtain ⟨G, hG⟩ := not_forall.1 hnot
    exact ⟨G, not_imp.1 hG⟩
  obtain ⟨n, hn⟩ : ∃ n, G.totalDegree = n + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => hGne ?_
    rw [totalDegree_eq_zero_iff_eq_C] at h0
    rw [h0, aeval_C] at hRelation
    rw [h0, (algebraMap L A).injective (hRelation.trans (map_zero _).symm), C_0]
  have hF : homogeneousComponent (n + 1) G ≠ 0 := by
    obtain ⟨d, hd, hMaxDegree⟩ := Finset.exists_mem_eq_sup G.support (support_nonempty.2 hGne) fun d => d.degree
    intro hF0
    have hc : (homogeneousComponent (n + 1) G).coeff d = 0 := by
      rw [hF0]
      simp
    rw [coeff_homogeneousComponent] at hc
    split_ifs at hc with h
    · exact (MvPolynomial.mem_support_iff.1 hd) hc
    · exact h (by rw [← hMaxDegree, ← hn, totalDegree]; rfl)
  set F := homogeneousComponent (n + 1) G
  obtain ⟨u, hKernel, hu0⟩ : ∃ u : V, π u = 0 ∧ u ≠ 0 := by
    by_contra! hcon
    have hinj : Function.Injective (π ∘ₗ V.subtype) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      exact fun x hx => hcon x hx
    have := LinearMap.finrank_range_of_inj hinj
    rw [LinearMap.range_comp, range_subtype] at this
    omega
  set c := b.equivFun u
  set lin : MvPolynomial (Fin N) L := ∑ i, C (algebraMap K L (c i)) * X i
  have hLin : lin ≠ 0 := by
    obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
      by_contra! h0
      exact hu0 (b.equivFun.injective (by rw [map_zero]; exact funext h0))
    intro h0
    have := congrArg (eval (Pi.single i 1)) h0
    simp [lin, Pi.single_apply, hi] at this
  have hInfinite : ∀ _ : Fin N, (Set.range (algebraMap K L)).Infinite := fun _ =>
    Set.infinite_range_of_injective (algebraMap K L).injective
  obtain ⟨x, hx, hxH⟩ : ∃ x ∈ Set.pi Set.univ fun _ => Set.range (algebraMap K L), eval x (F * lin) ≠ 0 := by
    by_contra! hcon
    exact mul_ne_zero hF hLin (funext_set _ hInfinite (by simpa using hcon))
  choose ξ hξ using fun i => hx i (Set.mem_univ i)
  have hx' : x = fun i => algebraMap K L (ξ i) := funext fun i => (hξ i).symm
  rw [eval_mul] at hxH
  let ℓ : V →ₗ[K] K := b.constr K ξ
  have hFunctional : ℓ u ≠ 0 := by
    intro h0
    apply right_ne_zero_of_mul hxH
    have e : eval x lin = algebraMap K L (ℓ u) := by
      rw [hx', Module.Basis.constr_apply_fintype]
      simp [lin, c, map_sum]
    rw [e, h0, map_zero]
  set u₀ : V := (ℓ u)⁻¹ • u
  have hNormalized : ℓ u₀ = 1 := by
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hFunctional]
  have hKernelNormalized : π u₀ = 0 := by
    simp [u₀, hKernel]
  set V₁ := (LinearMap.ker ℓ).map V.subtype
  have hmem : ∀ y : V, ((y - ℓ y • u₀ : V) : A) ∈ V₁ := fun y =>
    ⟨y - ℓ y • u₀, by simp [LinearMap.mem_ker, hNormalized], rfl⟩
  have hV₁ : V₁ ≤ V := map_subtype_le _ _
  refine ⟨V₁, hV₁, ?_, ?_, ?_⟩
  · rw [finrank_map_subtype_eq]
    refine Submodule.finrank_lt fun htop => ?_
    have : u₀ ∈ LinearMap.ker ℓ := htop ▸ Submodule.mem_top
    rw [LinearMap.mem_ker, hNormalized] at this
    exact one_ne_zero this
  · refine le_antisymm (map_mono hV₁) ?_
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨_, hmem ⟨y, hy⟩, ?_⟩
    simp [hKernelNormalized]
  set W := span L (V : Set A)
  set W₁ := span L (V₁ : Set A)
  have huMem : (u₀ : A) ∈ W := subset_span u₀.2
  have hvMem : ∀ i, v i ∈ W := fun i => subset_span (b i).2
  have hv₁ : ∀ i, v i - (fun i => algebraMap K L (ξ i)) i • (u₀ : A) ∈ W₁ := fun i => by
    have := hmem (b i)
    rw [show ℓ (b i) = ξ i from Module.Basis.constr_basis _ _ _ _] at this
    simp only [algebraMap_smul]
    exact subset_span (by simpa using this)
  have hSpan : W ≤ W₁ ⊔ span L {(u₀ : A)} := by
    refine span_le.2 fun y hy => ?_
    have e : y = ((⟨y, hy⟩ - ℓ ⟨y, hy⟩ • u₀ : V) : A) + ℓ ⟨y, hy⟩ • (u₀ : A) := by simp
    rw [e]
    exact add_mem_sup (subset_span (hmem _)) (smul_of_tower_mem _ _ (mem_span_singleton_self _))
  have hW₁ : 1 ⊔ W₁ ≤ 1 ⊔ W := sup_le_sup_left (span_mono hV₁) _
  have hrel := evaluation_difference_mem huMem hvMem hv₁ n G hn.le
  rw [hRelation, zero_sub, neg_mem_iff, ← hx', smul_mem_iff _ (left_ne_zero_of_mul hxH)] at hrel
  refine ⟨n, ?_⟩
  calc (1 ⊔ W) ^ (n + 1) ≤ ((1 ⊔ W₁) ⊔ span L {(u₀ : A)}) ^ (n + 1) := by
        refine pow_le_pow_left' (sup_le (le_sup_of_le_left le_sup_left) (hSpan.trans ?_)) _
        exact sup_le_sup_right le_sup_right _
    _ ≤ (1 ⊔ W₁) * ((1 ⊔ W₁) ⊔ span L {(u₀ : A)}) ^ n ⊔ span L {(u₀ : A)} ^ (n + 1) :=
        sup_pow_le _ _ n
    _ ≤ (1 ⊔ W₁) * (1 ⊔ W) ^ n := by
        refine sup_le (mul_le_mul' le_rfl (pow_le_pow_left' (sup_le hW₁ ?_) n)) ?_
        · exact (span_le.2 (Set.singleton_subset_iff.2 huMem)).trans le_sup_right
        · rw [span_pow, Set.singleton_pow, span_le, Set.singleton_subset_iff]
          exact hrel

-- Project 11 · P.M20280 · lines 270–284
private lemma reduce_dimension_iterate (t : ℕ) (π : A →ₗ[K] Y) (hDependence : DependenceBound L A t) (m : ℕ) :
    ∀ (V : Submodule K A) [FiniteDimensional K V], finrank K V ≤ m → finrank K (V.map π) ≤ t →
      ∃ V' : Submodule K A, V' ≤ V ∧ finrank K V' ≤ t ∧ V'.map π = V.map π ∧ ∃ s : ℕ,
        (1 ⊔ span L (V : Set A)) ^ (s + 1) ≤ (1 ⊔ span L (V' : Set A)) * (1 ⊔ span L (V : Set A)) ^ s := by
  induction m with
  | zero => exact fun V _ hV _ => ⟨V, le_rfl, by omega, rfl, 0, by simp⟩
  | succ m ih =>
    intro V _ hV hπ
    by_cases ht : finrank K V ≤ t
    · exact ⟨V, le_rfl, ht, rfl, 0, by simp⟩
    obtain ⟨V₁, h₁, hlt, hπ₁, a, ha⟩ := reduce_dimension_once t V π hDependence (not_le.1 ht) hπ
    have : FiniteDimensional K V₁ := Submodule.finiteDimensional_of_le h₁
    obtain ⟨V', h', ht', hπ', c, hc⟩ := ih V₁ (by omega) (hπ₁ ▸ hπ)
    exact ⟨V', h'.trans h₁, ht', hπ'.trans hπ₁, a + c,
      compose_power_reductions (sup_le_sup_left (span_mono h₁) _) a c ha hc⟩

end Step

-- Project 11 · P.M20280 · lines 288–292
theorem reduce_subspace_preserving_image : SubspaceReduction := by
  intro K L A Y _ _ _ _ _ _ _ _ _ _ _ t V π hDependence hV hπ
  have : FiniteDimensional K V := Module.Finite.iff_fg.2 hV
  obtain ⟨V', h', ht', hπ', s, hs⟩ := reduce_dimension_iterate t π hDependence _ V le_rfl hπ
  exact ⟨V', s, h', ht', hπ', remove_unit_from_reduction (span_mono h') s hs⟩

end RationalAbcReading.Elimination
