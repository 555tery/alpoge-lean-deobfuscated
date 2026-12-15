/- Reading edition
Reduces transitivity of a field property across towers to finitely generated extensions of
the algebraic closure of ℚ, using finite generation, transcendence degree and descent
axioms on the property.
-/

import Mathlib

set_option autoImplicit false
namespace UniformBounds2.TowerTransitivityReduction
open IntermediateField Set

section
variable {k F K L κ : Type} [Field k] [Field F] [Field K] [Field L]

theorem isAlgebraic_of_eq_top2 [Algebra F L] {B : IntermediateField F L} (h : B = ⊤) : Algebra.IsAlgebraic B L :=
  ⟨fun x => isAlgebraic_algebraMap (⟨x, h.symm ▸ mem_top⟩ : B)⟩

theorem fg_top_adjoin_finite [Algebra F L] {S : Set L} (h : S.Finite) : (⊤ : IntermediateField F (adjoin F S)).FG :=
  fg_top_iff.2 (essFiniteType_iff.2 (fg_adjoin_of_finite h))

theorem isTranscendenceBasis_of_comp_algHom [Algebra k K] [Algebra k L] (f : K →ₐ[k] L) (y : κ → K) (i : AlgebraicIndependent k (f ∘ y))
    (h : ∀ x, IsAlgebraic (Algebra.adjoin k (range (f ∘ y))) (f x)) : IsTranscendenceBasis k y := by
  refine (AlgebraicIndependent.of_comp f i).isTranscendenceBasis_iff_isAlgebraic.2 ⟨fun x => ?_⟩
  have e : (Algebra.adjoin k (range y)).map f = Algebra.adjoin k (range (f ∘ y)) := by
    rw [range_comp, Algebra.adjoin_image]
  let g : Algebra.adjoin k (range y) →+* Algebra.adjoin k (range (f ∘ y)) :=
    RingHom.codRestrict ((f : K →+* L).comp (algebraMap (Algebra.adjoin k (range y)) K)) _ fun a => e.le ⟨a.1, a.2, rfl⟩
  refine IsAlgebraic.of_ringHom_of_comp_eq g (f : K →+* L) (h x) (fun b => ?_) f.toRingHom.injective rfl
  obtain ⟨a, m, haEq⟩ := e.ge b.2
  exact ⟨⟨a, m⟩, Subtype.ext haEq⟩

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem finite_algebraicClosure_of_fg [Algebra F L] (h : (⊤ : IntermediateField F L).FG) : Module.Finite F (algebraicClosure F L) := by
  have := fg_top_iff.1 h
  obtain ⟨τ, y, hy⟩ := exists_isTranscendenceBasis' F L
  have := hy.isAlgebraic_field
  have := Algebra.EssFiniteType.of_comp F (adjoin F (range y)) L
  have : Module.Finite (adjoin F (range y)) L := Algebra.finite_of_essFiniteType_of_isAlgebraic
  let b := Module.Free.chooseBasis F (algebraicClosure F L)
  have li : LinearIndependent (Algebra.adjoin F (range y)) fun i => (b i : L) := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    choose P hP using fun i => (Algebra.adjoin_range_eq_range_aeval F y).le (g i).2
    have hP' : ∀ i, MvPolynomial.aeval y (P i) = (g i : L) := hP
    have z := hy.1.algebraicClosure.eq_zero_of_aeval_eq_zero
      (∑ i ∈ s, MvPolynomial.C (b i) * MvPolynomial.map (algebraMap F (algebraicClosure F L)) (P i)) (by
        rw [map_sum, ← hg]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_map_algebraMap, hP', mul_comm]
        rfl)
    have p0 : P i = 0 := MvPolynomial.ext _ _ fun m => by
      have hCoeffEq := (MvPolynomial.ext_iff.1 z) m
      rw [MvPolynomial.coeff_sum] at hCoeffEq
      refine linearIndependent_iff'.1 b.linearIndependent s (fun i => (P i).coeff m) (Eq.trans ?_ hCoeffEq) i hi
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, Algebra.smul_def, mul_comm]
    exact Subtype.ext ((hP' i).symm.trans (by rw [p0, map_zero]; rfl))
  have := ((LinearIndependent.iff_fractionRing _ (adjoin F (range y))).1 li).finite
  exact Module.Finite.of_basis b

theorem exists_finite_coeffs_of_mem_adjoin2 [Algebra F L] {S : Set L} {c : L} (h : c ∈ Algebra.adjoin F S) :
    ∃ s : Set F, s.Finite ∧ ∀ T : Subring L, (∀ a ∈ s, algebraMap F L a ∈ T) → S ⊆ T → c ∈ T := by
  induction h using Algebra.adjoin_induction with
  | mem x m => exact ⟨∅, finite_empty, fun _ _ h => h m⟩
  | algebraMap a => exact ⟨{a}, finite_singleton a, fun _ h _ => h a rfl⟩
  | add x y _ _ p q =>
    obtain ⟨s, fs, p⟩ := p
    obtain ⟨t, hFinite43, q⟩ := q
    exact ⟨s ∪ t, fs.union hFinite43, fun T h h' => add_mem (p T (fun a m => h a (.inl m)) h') (q T (fun a m => h a (.inr m)) h')⟩
  | mul x y _ _ p q =>
    obtain ⟨s, fs, p⟩ := p
    obtain ⟨t, hFinite43, q⟩ := q
    exact ⟨s ∪ t, fs.union hFinite43, fun T h h' => mul_mem (p T (fun a m => h a (.inl m)) h') (q T (fun a m => h a (.inr m)) h')⟩

theorem exists_finite_subring_isAlgebraic [Algebra F L] {S : Set L} {x : L} (h : IsAlgebraic (Algebra.adjoin F S) x) :
    ∃ s : Set F, s.Finite ∧ ∀ T : Subring L, (∀ a ∈ s, algebraMap F L a ∈ T) → S ⊆ T → IsAlgebraic T x := by
  obtain ⟨p, p0, hp⟩ := h
  choose s fs hs using fun n => exists_finite_coeffs_of_mem_adjoin2 (p.coeff n).2
  refine ⟨⋃ n ∈ p.support, s n, p.support.finite_toSet.biUnion fun n _ => fs n, fun T h h' => ?_⟩
  obtain ⟨q, e⟩ := (Polynomial.mem_lifts _).1 ((Polynomial.lifts_iff_coeff_lifts (f := algebraMap T L)
    (p.map (algebraMap _ L))).2 fun n => by
      rw [Polynomial.coeff_map]
      by_cases c : n ∈ p.support
      · exact ⟨⟨_, hs n T (fun a m => h a (mem_biUnion c m)) h'⟩, rfl⟩
      · rw [Polynomial.notMem_support_iff.1 c, map_zero]
        exact ⟨0, map_zero _⟩)
  refine ⟨q, fun z => p0 ?_, ?_⟩
  · rw [z, Polynomial.map_zero] at e
    exact (Polynomial.map_eq_zero_iff Subtype.val_injective).1 e.symm
  · rw [← Polynomial.eval_map_algebraMap, e, Polynomial.eval_map_algebraMap, hp]

theorem exists_finite_descent_trdeg_eq [Algebra F L] (h : (⊤ : IntermediateField F L).FG) {A : Set L} (hA : A.Finite) : ∃ (s : Set F) (g : Set L),
    s.Finite ∧ g.Finite ∧ A ⊆ g ∧ adjoin F g = ⊤ ∧ ∀ (k : Type) [Field k] [Algebra k F] [Algebra k L] [IsScalarTower k F L],
      s ⊆ range (algebraMap k F) → Algebra.trdeg F L = Algebra.trdeg k (adjoin k g) := by
  obtain ⟨G, hG⟩ := h
  have := isAlgebraic_adjoin_iff_top.1 (isAlgebraic_of_eq_top2 hG)
  obtain ⟨t, ht, b⟩ := exists_isTranscendenceBasis_subset (R := F) (G : Set L)
  choose s fs hs using fun x => exists_finite_subring_isAlgebraic (b.isAlgebraic.isAlgebraic x)
  have fg : ((G : Set L) ∪ A).Finite := G.finite_toSet.union hA
  refine ⟨⋃ x ∈ (G : Set L) ∪ A, s x, G ∪ A, fg.biUnion fun x _ => fs x, fg, subset_union_right,
    top_le_iff.1 (hG.ge.trans (adjoin.mono F _ _ subset_union_left)), fun k _ _ _ _ hk => ?_⟩
  let y : t → adjoin k ((G : Set L) ∪ A) := fun i => ⟨i.1, subset_adjoin k _ (.inl (ht i.2))⟩
  have l : adjoin k ((G : Set L) ∪ A) ≤ (algebraicClosure (adjoin k (range (Subtype.val : t → L))) L).restrictScalars k :=
    adjoin_le_iff.2 fun x m => mem_algebraicClosure_iff.2 (isAlgebraic_adjoin_iff.2
      (hs x (Algebra.adjoin k (range (Subtype.val : t → L))).toSubring (fun a haMem => by
        obtain ⟨c, rfl⟩ := hk (mem_biUnion m haMem)
        rw [← IsScalarTower.algebraMap_apply]
        exact Subalgebra.algebraMap_mem _ c) Algebra.subset_adjoin))
  have tb : IsTranscendenceBasis k y := isTranscendenceBasis_of_comp_algHom (adjoin k ((G : Set L) ∪ A)).val y
    (b.1.restrictScalars (algebraMap k F).injective) fun x => isAlgebraic_adjoin_iff.1 (mem_algebraicClosure_iff.1 (l x.2))
  exact b.cardinalMk_eq_trdeg.symm.trans tb.cardinalMk_eq_trdeg

variable [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L]

theorem fg_top_trans3 (a : (⊤ : IntermediateField k F).FG) (b : (⊤ : IntermediateField F L).FG) : (⊤ : IntermediateField k L).FG :=
  have := fg_top_iff.1 a
  have := fg_top_iff.1 b
  fg_top_iff.2 (Algebra.EssFiniteType.comp k F L)

theorem eq_top_of_tower_generators {B : IntermediateField k L} {ω : Set F} {ρ : Set L} (a : adjoin k ω = ⊤) (b : adjoin F ρ = ⊤)
    (h : ∀ c ∈ ω, algebraMap F L c ∈ B) (h' : ρ ⊆ B) : B = ⊤ := by
  have l : adjoin k ω ≤ B.comap (IsScalarTower.toAlgHom k F L) := adjoin_le_iff.2 h
  have l' : adjoin F ρ ≤ B.toSubfield.toIntermediateField fun c => l (a.ge mem_top) := adjoin_le_iff.2 h'
  exact top_le_iff.1 fun x _ => l' (b.ge mem_top)

variable (F) in
theorem exists_algHom_into_adjoin_range [Algebra k K] (f : K →ₐ[k] L) (h : (⊤ : IntermediateField k K).FG) : ∃ j : K →ₐ[k] adjoin F (range f),
    (∀ a, (j a : L) = f a) ∧ adjoin F (range j) = ⊤ ∧ (⊤ : IntermediateField F (adjoin F (range f))).FG := by
  let j : K →ₐ[k] adjoin F (range f) := { (f : K →+* L).codRestrict (adjoin F (range f)) fun a => subset_adjoin F _ ⟨a, rfl⟩ with
    commutes' := fun c => Subtype.ext (f.commutes c) }
  refine ⟨j, fun _ => rfl, lift_injective _ (by rw [lift_adjoin, lift_top, ← range_comp]; rfl), ?_⟩
  obtain ⟨G, hG⟩ := h
  have l : adjoin k (G : Set K) ≤ ((adjoin F (f '' G)).restrictScalars k).comap f :=
    adjoin_le_iff.2 fun g m => subset_adjoin F _ (mem_image_of_mem f m)
  have e : adjoin F (range f) = adjoin F (f '' G) := le_antisymm
    (adjoin_le_iff.2 (range_subset_iff.2 fun a => l (hG.ge mem_top))) (adjoin.mono F _ _ (image_subset_range _ _))
  refine fg_top_iff.2 (essFiniteType_iff.2 ?_)
  rw [e]
  exact fg_adjoin_of_finite (G.finite_toSet.image f)

end

variable (P : ∀ (k K : Type) [Field k] [Field K] [Algebra k K], Prop)

structure Main2 : Prop where
  fg : ∀ (k K : Type) [Field k] [Field K] [Algebra k K], P k K → (⊤ : IntermediateField k K).FG
  up : ∀ (k F L : Type) [Field k] [CharZero k] [Field F] [Field L] [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L]
    (K : Type) [Field K] [Algebra k K] (j : K →ₐ[k] L), P k K → (⊤ : IntermediateField F L).FG →
      Algebra.IsAlgebraic (adjoin F (range j)) L → P F L
  down : ∀ (k F L : Type) [Field k] [CharZero k] [Field F] [Field L] [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L]
    (K : Type) [Field K] [Algebra k K] (j : K →ₐ[k] L), (⊤ : IntermediateField k K).FG →
      adjoin F (range j) = ⊤ ∧ Algebra.trdeg F L = Algebra.trdeg k K → P F L → P k K

def TransitiveOver (k : Type) [Field k] : Prop := ∀ (Ω R : Type) [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R]
  [IsScalarTower k Ω R], P k Ω → P Ω R → P k R

variable {P}

theorem transitiveOver_of_algClosed_steps (h : Main2 P) (k : Type) [Field k] [CharZero k] (g : ∀ (Ω R : Type) [Field Ω] [Field R] [Algebra k Ω]
    [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R], (∀ a : R, IsAlgebraic Ω a → a ∈ (⊥ : IntermediateField Ω R)) →
      P k Ω → P Ω R → P k R) : TransitiveOver P k := by
  intro Ω R _ _ _ _ _ _ a b
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have := finite_algebraicClosure_of_fg (h.fg Ω R b)
  have : IsScalarTower k (algebraicClosure Ω R) R := .of_algebraMap_eq fun _ => rfl
  refine g (algebraicClosure Ω R) R (fun x m => ?_) (h.up k k _ Ω (IsScalarTower.toAlgHom k Ω _) a
    (fg_top_trans3 (h.fg k Ω a) (fg_top_iff.2 inferInstance)) ⟨fun x => ?_⟩) (h.up Ω _ R R (AlgHom.id Ω R) b ?_ (isAlgebraic_of_eq_top2 ?_))
  · rw [← algebraicClosure.algebraicClosure_eq_bot]
    exact mem_algebraicClosure_iff.2 m
  · let ψ : Ω →+* adjoin k (range (IsScalarTower.toAlgHom k Ω (algebraicClosure Ω R))) :=
      (algebraMap Ω (algebraicClosure Ω R)).codRestrict _ fun c => subset_adjoin k _ ⟨c, rfl⟩
    exact (Algebra.IsAlgebraic.isAlgebraic (R := Ω) x).ringHom_of_comp_eq ψ (RingHom.id _) ψ.injective rfl
  · have := fg_top_iff.1 (h.fg Ω R b)
    exact fg_top_iff.2 (Algebra.EssFiniteType.of_comp Ω _ R)
  · exact top_le_iff.1 fun x _ => subset_adjoin _ _ ⟨x, rfl⟩

theorem transitiveOver_of_fg_extensions (h : Main2 P) (Q : Type) [Field Q] (g : ∀ (F : Type) [Field F] [Algebra Q F],
    (⊤ : IntermediateField Q F).FG → TransitiveOver P F) (k : Type) [Field k] [CharZero k] [Algebra Q k] : TransitiveOver P k := by
  intro Ω R _ _ _ _ _ _ a b
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  obtain ⟨s', ρ, hQuadLower, hRho, -, hShiftRho, hLineDeriv⟩ := exists_finite_descent_trdeg_eq (h.fg Ω R b) finite_empty
  obtain ⟨s, ω, fs, hfsMem, hsCard, hfsEval, dω⟩ := exists_finite_descent_trdeg_eq (h.fg k Ω a) hQuadLower
  have a0 := h.down (adjoin Q s) k Ω (adjoin (adjoin Q s) ω) (adjoin (adjoin Q s) ω).val (fg_top_adjoin_finite hfsMem)
    ⟨top_le_iff.1 (hfsEval.ge.trans (adjoin.mono k _ _ fun x m => ⟨⟨x, subset_adjoin _ _ m⟩, rfl⟩)),
      dω _ fun x m => ⟨⟨x, subset_adjoin _ _ m⟩, rfl⟩⟩ a
  have hDown := h.down (adjoin (adjoin Q s) ω) Ω R (adjoin (adjoin (adjoin Q s) ω) ρ) (adjoin (adjoin (adjoin Q s) ω) ρ).val (fg_top_adjoin_finite hRho)
    ⟨top_le_iff.1 (hShiftRho.ge.trans (adjoin.mono Ω _ _ fun x m => ⟨⟨x, subset_adjoin _ _ m⟩, rfl⟩)),
      hLineDeriv _ fun x m => ⟨⟨x, subset_adjoin _ _ (hsCard m)⟩, rfl⟩⟩ b
  refine h.up (adjoin Q s) k R _ ((adjoin (adjoin (adjoin Q s) ω) ρ).val.restrictScalars (adjoin Q s))
    (g (adjoin Q s) (fg_top_adjoin_finite fs) _ _ a0 hDown) (fg_top_trans3 (h.fg k Ω a) (h.fg Ω R b)) (isAlgebraic_of_eq_top2 (eq_top_of_tower_generators hfsEval hShiftRho ?_ ?_))
  · exact fun c m => subset_adjoin k _ ⟨algebraMap (adjoin (adjoin Q s) ω) _ ⟨c, subset_adjoin _ _ m⟩, rfl⟩
  · exact fun x m => subset_adjoin k _ ⟨⟨x, subset_adjoin _ _ m⟩, rfl⟩

theorem property_trans_of_algebraic_extensions (h : Main2 P) {k F Ω R E : Type} [Field k] [CharZero k] [Field F] [Field Ω] [Field R] [Field E] [Algebra k Ω]
    [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R] [Algebra k F] [Algebra F E] [Algebra k E] [IsScalarTower k F E]
    [Algebra R E] [Algebra Ω E] [IsScalarTower k R E] [IsScalarTower k Ω E] [IsScalarTower Ω R E] [Algebra.IsAlgebraic k F]
    [Algebra.IsAlgebraic R E] (g : TransitiveOver P F) (a : P k Ω) (b : P Ω R) : P k R := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  obtain ⟨i, hiSpec, hiAux, hBoundsPull⟩ := exists_algHom_into_adjoin_range F (IsScalarTower.toAlgHom k Ω E) (h.fg k Ω a)
  have a' := h.up k F _ Ω i a hBoundsPull (isAlgebraic_of_eq_top2 hiAux)
  generalize adjoin F (range (IsScalarTower.toAlgHom k Ω E)) = Ω' at i hiSpec hiAux hBoundsPull a'
  let _ : Algebra Ω Ω' := (i : Ω →+* Ω').toAlgebra
  have : IsScalarTower Ω Ω' E := .of_algebraMap_eq fun c => (hiSpec c).symm
  obtain ⟨j, hjSpec, hjAux, fj⟩ := exists_algHom_into_adjoin_range Ω' (IsScalarTower.toAlgHom Ω R E) (h.fg Ω R b)
  have b' := h.up Ω Ω' _ R j b fj (isAlgebraic_of_eq_top2 hjAux)
  generalize adjoin Ω' (range (IsScalarTower.toAlgHom Ω R E)) = R' at j hjSpec hjAux fj b'
  let _ : Algebra k R' := ((algebraMap F R').comp (algebraMap k F)).toAlgebra
  have : IsScalarTower k F R' := .of_algebraMap_eq fun _ => rfl
  let j' : R →ₐ[k] R' := { (j : R →+* R') with
    commutes' := fun c => Subtype.ext ((hjSpec _).trans ((IsScalarTower.algebraMap_apply k R E c).symm.trans
      (IsScalarTower.algebraMap_apply k F E c))) }
  obtain ⟨τ, y, hy⟩ := exists_isTranscendenceBasis' k R
  have hTransBasis : IsTranscendenceBasis F (algebraMap R E ∘ y) :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_iff k F).1 hy.algebraMap_comp
  have e : (R'.val.restrictScalars F) ∘ (j' ∘ y) = algebraMap R E ∘ y := funext fun t => hjSpec (y t)
  have tb : IsTranscendenceBasis F (j' ∘ y) := isTranscendenceBasis_of_comp_algHom (R'.val.restrictScalars F) _ (by rw [e]; exact hTransBasis.1)
    fun x => by rw [e]; exact hTransBasis.isAlgebraic.isAlgebraic _
  refine h.down k F R' R j' (fg_top_trans3 (h.fg k Ω a) (h.fg Ω R b)) ⟨eq_top_of_tower_generators hiAux hjAux ?_ (subset_adjoin F _),
    tb.cardinalMk_eq_trdeg.symm.trans hy.cardinalMk_eq_trdeg⟩ (g Ω' R' a' b')
  rintro _ ⟨c, rfl⟩
  exact subset_adjoin F _ ⟨algebraMap Ω R c, Subtype.ext ((hjSpec _).trans
    ((IsScalarTower.algebraMap_apply Ω R E c).symm.trans (hiSpec c).symm))⟩

theorem of_finitelyGenerated (h : Main2 P) (g : ∀ (F : Type) [Field F] [Algebra (AlgebraicClosure ℚ) F],
    (⊤ : IntermediateField (AlgebraicClosure ℚ) F).FG → TransitiveOver P F) (k : Type) [Field k] [CharZero k] : TransitiveOver P k := by
  intro Ω R _ _ _ _ _ _ a b
  let F := algebraicClosure k (AlgebraicClosure R)
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgebraic ℚ
  let _ : Algebra (AlgebraicClosure ℚ) F := (IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] F).toRingHom.toAlgebra
  exact property_trans_of_algebraic_extensions (E := AlgebraicClosure R) h (transitiveOver_of_fg_extensions h _ g F) a b

end UniformBounds2.TowerTransitivityReduction
