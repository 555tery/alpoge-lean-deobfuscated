/- Reading edition
Constructs compatible maps from successive equivariant systems into a common target,
preserving eventually constant Gram values, and obtains compatible extensions of
admissible defects.
-/

module

public import P.PrimeCoordinates.E.EquivariantDimensionUltraproducts

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.EquivariantLimits
open MetricCone CompleteCATZeroSpace
variable {K : Type} [Field K] {G : Type} [Group G]

theorem ici_mem_nat_hyperfilter (n : ℕ) : Set.Ici n ∈ hyperfilter ℕ := Nat.hyperfilter_le_atTop (mem_atTop n)

section DimensionPreservingMap
variable {O : ℕ → AdmissibleData K G} (d : ∀ n, EquivariantDimensionMap (O n).a (O (n + 1)).a)
def ultrafilterProd {n m : ℕ} (h : n ≤ m) : EquivariantDimensionMap (O n).a (O m).a :=
  Nat.leRec (motive := fun m _ => EquivariantDimensionMap (O n).a (O m).a) (EquivariantEmbedding.refl2 _).pushforward2
      (fun k _ D => D.trans (d k)) h
theorem transitionMap_refl_apply (n : ℕ) (x) : (ultrafilterProd d (le_refl n)).toFiltration3 x = x := by
  rw [ultrafilterProd, Nat.leRec_self]; rfl
theorem transitionMap_succ_right_apply {n m : ℕ} (h : n ≤ m) (x) :
    (ultrafilterProd d (h.trans m.le_succ)).toFiltration3 x = (d m).toFiltration3 ((ultrafilterProd d h).toFiltration3 x) := by
  rw [ultrafilterProd, Nat.leRec_succ (h1 := h)]; rfl
theorem compatible_seq_eq_transitionMap {n : ℕ} {x : ∀ m, (O m).M.F} (hx : ∀ m ≥ n, x (m + 1) =
    (d m).toFiltration3 (x m)) {m : ℕ} (h : n ≤ m) :
    x m = (ultrafilterProd d h).toFiltration3 (x n) := by
  induction m, h using Nat.le_induction with
  | base => rw [transitionMap_refl_apply]
  | succ m h ih => rw [transitionMap_succ_right_apply d h, ← ih, hx m h]
theorem transitionMap_succ_left_apply {n m : ℕ} (h : n + 1 ≤ m) (x) :
    (ultrafilterProd d (n.le_succ.trans h)).toFiltration3 x = (ultrafilterProd d h).toFiltration3 ((d n).toFiltration3 x) := by
  induction m, h using Nat.le_induction with
  | base => rw [transitionMap_refl_apply, transitionMap_succ_right_apply d (le_refl n), transitionMap_refl_apply]
  | succ m h ih => rw [transitionMap_succ_right_apply d h, ← ih, transitionMap_succ_right_apply d (n.le_succ.trans h)]
end DimensionPreservingMap

theorem exists_maximizing_filtration (O : ℕ → AdmissibleData K G) (d : ∀ n, EquivariantDimensionMap (O n).a (O (n + 1)).a) :
    ∃ (Ω : AdmissibleData K G) (l : ∀ n, EquivariantDimensionMap (O n).a Ω.a), (∀ n x,
        (l (n + 1)).toFiltration3 ((d n).toFiltration3 x) = (l n).toFiltration3 x) ∧
      ∀ (n : ℕ) (x y : ∀ m, (O m).M.F) (t : ℝ),
        (∀ m ≥ n, x (m + 1) = (d m).toFiltration3 (x m) ∧ y (m + 1) = (d m).toFiltration3 (y m) ∧ pairing2 (x m) (y m) = t) →
        pairing2 ((l n).toFiltration3 (x n)) ((l n).toFiltration3 (y n)) = t := by
  obtain ⟨Ω, ⟨U⟩⟩ := exists_equivariant_ultraproduct (hyperfilter ℕ) O
  choose l hl using fun n => U.exists_equivariant_dimension_map (ici_mem_nat_hyperfilter n) fun m (h : n ≤ m) => ultrafilterProd d h
  refine ⟨Ω, l, fun n x => ?_, fun n x y t h => ?_⟩
  · obtain ⟨y, hy⟩ := reduction_baseChange (α := fun m => (O m).M.F) (Set.Ici n) fun m h => (ultrafilterProd d h).toFiltration3 x
    rw [(hl n x y hy).2]
    exact (hl (n + 1) _ y fun m h => (hy m (n.le_succ.trans h)).trans (transitionMap_succ_left_apply d h x)).2
  · obtain ⟨tx, ex⟩ := hl n (x n) x fun m => compatible_seq_eq_transitionMap d fun k hk => (h k hk).1
    obtain ⟨ty, hYLiftEq⟩ := hl n (y n) y fun m => compatible_seq_eq_transitionMap d fun k hk => (h k hk).2.1
    rw [ex, hYLiftEq]
    refine tendsto_nhds_unique (U.toDimensionUltraproduct.tendsto_scaled_inner (fun m => (O m).one) tx ty) (tendsto_const_nhds.congr' ?_)
    filter_upwards [ici_mem_nat_hyperfilter n] with m hm using (h m hm).2.2.symm

section Ext
variable {S : ℕ → admissibleDefect K G} (E : ∀ n, Ext (S n) (S (n + 1)))
def iteratedExt {n m : ℕ} (h : n ≤ m) : Ext (S n) (S m) :=
  Nat.leRec (motive := fun m _ => Ext (S n) (S m)) (Ext.refl2 _) (fun k _ D => D.trans (E k)) h
theorem iteratedExt_refl (n : ℕ) : iteratedExt E (le_refl n) = Ext.refl2 _ := Nat.leRec_self _ _
theorem iteratedExt_succ_right {n m : ℕ} (h : n ≤ m) : iteratedExt E (h.trans m.le_succ) = (iteratedExt E h).trans (E m) :=
  Nat.leRec_succ _ _ h
theorem iteratedExt_succ_left {n m : ℕ} (h : n + 1 ≤ m) : iteratedExt E (n.le_succ.trans h) = (E n).trans (iteratedExt E h) := by
  induction m, h using Nat.le_induction with
  | base => rw [iteratedExt_refl, iteratedExt_succ_right E (le_refl n), iteratedExt_refl]; rfl
  | succ m h ih => rw [iteratedExt_succ_right E h, iteratedExt_succ_right E (n.le_succ.trans h), ih]; rfl
end Ext

theorem exists_colimit_ext (S : ℕ → admissibleDefect K G) (E : ∀ n, Ext (S n) (S (n + 1))) :
    ∃ (T : admissibleDefect K G) (l : ∀ n, Ext (S n) T), ∀ n,
      (∀ ι [Fintype ι] A, (l (n + 1)).i.hom.app ι ((E n).i.hom.app ι A) = (l n).i.hom.app ι A) ∧
      ∀ ι [Fintype ι] A, (l (n + 1)).i'.hom.app ι ((E n).i'.hom.app ι A) = (l n).i'.hom.app ι A := by
  obtain ⟨P, ⟨U⟩⟩ := exists_equivariant_ultraproduct (hyperfilter ℕ) fun m => (S m).src
  obtain ⟨P', ⟨U'⟩⟩ := exists_equivariant_ultraproduct (hyperfilter ℕ) fun m => (S m).tgt
  obtain ⟨D, inducedMap, toFiltration3⟩ := U.toDimensionUltraproduct.exists_induced_dimension_map (fun m =>
      (S m).src.one) U'.toDimensionUltraproduct fun m => (S m).d.toDimensionPreservingMap
  have hEquivariant : ∀ g ι [Fintype ι] A, D.inducedMap ι ((P.a.hom g).app ι A) = (P'.a.hom g).app ι (D.inducedMap ι A) :=
      fun g ι _ A => by
    obtain ⟨A, rfl⟩ := U.surj ι A
    simp only [U.act, U'.act, inducedMap, EquivariantDimensionMap.hEquivariant]
  choose j app lim using fun n => U.exists_equivariant_embedding (ici_mem_nat_hyperfilter n) fun m (h : n ≤ m) => (iteratedExt E h).i
  choose j' app' lim' using fun n => U'.exists_equivariant_embedding (ici_mem_nat_hyperfilter n) fun m (h : n ≤ m) => (iteratedExt E h).i'
  have comm : ∀ n x, D.toFiltration3 ((j n).toFiltration3 x) = (j' n).toFiltration3 ((S n).d.toFiltration3 x) := fun n x => by
    obtain ⟨y, hy⟩ := reduction_baseChange (α := fun m => (S m).src.M.F) (Set.Ici n) fun m h => (iteratedExt E h).i.toFiltration3 x
    obtain ⟨liftIndex, e⟩ := lim n x y hy
    rw [e, toFiltration3 y liftIndex]
    exact (lim' n _ _ fun m h => by rw [hy m h]; exact (iteratedExt E h).comm x).2.symm
  refine ⟨⟨P, P', ⟨D, hEquivariant⟩⟩, fun n => ⟨j n, j' n, comm n⟩, fun n => ⟨fun ι _ A => ?_, fun ι _ A => ?_⟩⟩
  · obtain ⟨T, hT⟩ := reduction_baseChange (α := fun m => (S m).src.M.Sub ι) (Set.Ici n)
      fun m h => (iteratedExt E h).i.hom.app ι A
    exact (app (n + 1) ι _ T fun m h => by rw [hT m (n.le_succ.trans h), iteratedExt_succ_left E h]; rfl).trans
      (app n ι A T hT).symm
  · obtain ⟨T, hT⟩ := reduction_baseChange (α := fun m => (S m).tgt.M.Sub ι) (Set.Ici n)
      fun m h => (iteratedExt E h).i'.hom.app ι A
    exact (app' (n + 1) ι _ T fun m h => by rw [hT m (n.le_succ.trans h), iteratedExt_succ_left E h]; rfl).trans
      (app' n ι A T hT).symm

end AuxiliaryTheory.PrimeCoordinates.EquivariantLimits
