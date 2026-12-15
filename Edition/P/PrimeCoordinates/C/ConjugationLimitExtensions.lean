/- Reading edition
Builds extensions of labeled graded families along eventual approximations of a
conjugating group automorphism, and constructs direct limits and compatible extensions
preserving Gram values, opposite pairs and cell splittings.
-/

module

public import P.PrimeCoordinates.D.DimensionUltraproductsAndExtensions
public import P.PrimeCoordinates.E.EquivariantFiltrationPairOperations
import P.PrimeCoordinates.S.SequentialEquivariantExtensions
import P.PrimeCoordinates.A.AsymptoticCompatibilityByApproximation

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace

variable {K : Type} [Field K] {G : Type} [Group G] {p : ℕ} [Fact p.Prime]
def approx (p : ℕ) [Fact p.Prime] (ι : ℕ ↪ ℕ) : ℕ → finitaryGL p := (exists_eventually_reindex_sequence ι).choose
structure ConjugationLimitExt (ι : ℕ ↪ ℕ) (S T : admissibleDefect K (finitaryGL p)) where
  E : Ext S T
  E' : Ext S (T.upper_companion (reindexHom p ι))
  src_gram_eq_of_eventually : ∀ x y t, (∀ᶠ n in atTop, pairing2 (S.src.a.toFiltration3 (approx p ι n) x) y = t) →
      pairing2 (E'.i.toFiltration3 x) (E.i.toFiltration3 y) = t
  tgt_gram_eq_of_eventually : ∀ x y t, (∀ᶠ n in atTop, pairing2 (S.tgt.a.toFiltration3 (approx p ι n) x) y = t) →
      pairing2 (E'.i'.toFiltration3 x) (E.i'.toFiltration3 y) = t
private theorem approx_eventually_apply (ι : ℕ ↪ ℕ) (v) : ∀ᶠ n in atTop, (approx p ι n).1 v = embedVector ι v :=
  (exists_eventually_reindex_sequence ι).choose_spec.1 v
private theorem approx_eventually_dual (ι : ℕ ↪ ℕ) {φ} (h : IsAdmissibleForm p φ) : ∀ᶠ n in atTop,
    dualAction (approx p ι n) φ = embedForm ι φ :=
  (exists_eventually_reindex_sequence ι).choose_spec.2.1 φ h
private theorem approx_eventually_conj (ι : ℕ ↪ ℕ) (g) :
    ∀ᶠ n in atTop, approx p ι n * g * (approx p ι n)⁻¹ = reindexHom p ι g := (exists_eventually_reindex_sequence ι).choose_spec.2.2.1 g
theorem exists_shift_weighted_dist_le (ι : ℕ ↪ ℕ) (S : admissibleDefect K (finitaryGL p)) : ∃ T,
    Nonempty (ConjugationLimitExt ι S T) := by
  obtain ⟨T, ⟨E⟩⟩ := exists_ultrapower_extension (hyperfilter ℕ) S
  have conj := fun g => Nat.hyperfilter_le_atTop (approx_eventually_conj (p := p) ι g)
  obtain ⟨j, hj⟩ := EquivariantLimits.exists_flat_map_of_eventually_conjugate ⟨E.U, E.act⟩ (approx p ι) (reindexHom p ι) conj
  obtain ⟨j', hj'⟩ := EquivariantLimits.exists_flat_map_of_eventually_conjugate ⟨E.U', E.act'⟩ (approx p ι) (reindexHom p ι) conj
  have comm : ∀ x, T.d.toFiltration3 (j.toFiltration3 x) = j'.toFiltration3 (S.d.toFiltration3 x) := fun x => by
    rw [(hj x).2, (hj' _).2, E.dimension_map_lim (hj x).1]
    exact congrArg _ (funext fun n => S.d.toFiltration_equivariant _ x)
  refine ⟨T, ⟨E.toExt, ⟨j, j', comm⟩, fun x y t h => ?_, fun x y t h => ?_⟩⟩
  · rw [(hj x).2, E.source_embedding_eq_lim_const]
    exact tendsto_nhds_unique (E.U.tendsto_scaled_inner (fun _ => S.src.one) (hj x).1 (IsFlatAt.const y))
      (tendsto_const_nhds.congr' (Nat.hyperfilter_le_atTop (h.mono fun _ e => e.symm)))
  · rw [(hj' x).2, E.target_embedding_eq_lim_const]
    exact tendsto_nhds_unique (E.U'.tendsto_scaled_inner (fun _ => S.tgt.one) (hj' x).1 (IsFlatAt.const y))
      (tendsto_const_nhds.congr' (Nat.hyperfilter_le_atTop (h.mono fun _ e => e.symm)))
section Embeddings2
variable {ι : ℕ ↪ ℕ} {O P : AdmissibleData K (finitaryGL p)} (i : EquivariantEmbedding O.a P.a) (j :
    EquivariantEmbedding O.a (P.a.comp (reindexHom p ι)))
  (h : ∀ x y t, (∀ᶠ n in atTop, pairing2 (O.a.toFiltration3 (approx p ι n) x) y = t) →
      pairing2 (j.toFiltration3 x) (i.toFiltration3 y) = t)
include h
private theorem map_eq_of_eventually {x y} (e : ∀ᶠ n in atTop, O.a.toFiltration3 (approx p ι n) x =
    y) : j.toFiltration3 x = i.toFiltration3 y := by
  have prod := h x y (norm2 y ^ 2) (e.mono fun n hn => by rw [hn, inner_self])
  obtain ⟨n, hn⟩ := e.exists
  have norm : norm2 x = norm2 y := hn ▸ (norm_mapFiltration _ _ x).symm
  have sq := dist_sq_eq_norm_sq_sub_inner (j.toFiltration3 x) (i.toFiltration3 y)
  rw [prod, EquivariantEmbedding.toFiltration3, EquivariantEmbedding.toFiltration3, norm_mapFiltration, norm_mapFiltration, norm] at sq
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (sq.trans (by ring)))
private theorem transport_eqv_twist (X : EquivariantFiltrationPair O.a) : (X.transfer3 j).Eqv ((X.transfer3 i).upper_companion ι) := by
  constructor
  · refine map_eq_of_eventually i j h ((approx_eventually_apply ι (e p 0)).mono fun n hn => ?_)
    rw [X.F_equivariant _ _ (e_ne_zero2 0), hn]
  · refine map_eq_of_eventually i j h ((approx_eventually_dual ι (admissible_coordForm (p := p) 0)).mono fun n hn => ?_)
    exact (X.G_equivariant _ _ (admissible_coordForm 0)).trans (congrArg X.H hn)
end Embeddings2
private theorem gram_action_inv {M : FiniteRankModel.{0} K} (a : GroupAction2 G M) (g : G) (x y : M.F) :
    pairing2 (a.toFiltration3 g x) y = pairing2 x (a.toFiltration3 g⁻¹ y) := by
  conv_lhs => rw [← GroupAction2.act_one (a := a) y, ← mul_inv_cancel g, GroupAction2.act_mul]
  exact gram_mapFiltration _ _ _ _
namespace ConjugationLimitExt
variable {ι : ℕ ↪ ℕ} {S T : admissibleDefect K (finitaryGL p)} (σ : ConjugationLimitExt ι S T)
theorem torsion_eq_iff_mod_eq (X : EquivariantFiltrationPair S.src.a) : (X.transfer3 σ.E'.i).Eqv
    ((X.transfer3 σ.E.i).upper_companion ι) :=
  transport_eqv_twist σ.E.i σ.E'.i σ.src_gram_eq_of_eventually X
theorem tgt_transport_eqv (X : EquivariantFiltrationPair S.tgt.a) : (X.transfer3 σ.E'.i').Eqv ((X.transfer3 σ.E.i').upper_companion ι) :=
  transport_eqv_twist σ.E.i' σ.E'.i' σ.tgt_gram_eq_of_eventually X
theorem cellSplit_transport (X : EquivariantFiltrationPair S.src.a) (n : ℕ) (A : S.src.M.Sub Unit)
    (h : ∀ v ψ, coordForm2 p n v = 0 → IsAdmissibleForm p ψ → ψ v ≠ 0 → Filtration2.IsCellSplit (X.F v) (X.H ψ) A) (v ψ)
    (hWitness : coordForm2 p (ι n) v = 0) (hψ : IsAdmissibleForm p ψ) (h' : ψ v ≠ 0) :
    Filtration2.IsCellSplit ((X.transfer3 σ.E.i).F v) ((X.transfer3 σ.E.i).H ψ) (σ.E'.i.hom.app Unit A) := by
  have ne : v ≠ 0 := fun e => h' (by rw [e, map_zero])
  have zero : ∀ᶠ m in atTop, pairing2 (S.src.a.toFiltration3 (approx p ι m) (Filtration2.indicator2 A)) (X.F v) = 0 ∧
      pairing2 (S.src.a.toFiltration3 (approx p ι m) (Filtration2.indicator2 A)) (X.H ψ) = 0 := by
    filter_upwards [approx_eventually_dual ι (admissible_coordForm (p := p) n)] with m hm
    rw [gram_action_inv, gram_action_inv, X.F_equivariant _ _ ne, X.G_equivariant _ _ hψ]
    refine X.gram_indicator_zero_of_cellSplit (.inr (admissible_coordForm n)) h ?_ (hψ.dualAction _) ?_
    · rw [← embedForm_coordForm, ← hm] at hWitness
      exact hWitness
    · exact fun e => h' ((congrArg ψ (LinearEquiv.symm_apply_apply _ v)).symm.trans e)
  rw [Filtration2.IsCellSplit, ← mapFiltration_indicator _ (σ.E'.i.size2 Unit), EquivariantFiltrationPair.transfer_F,
      EquivariantFiltrationPair.transfer_H]
  exact (congrArg₂ (· + ·) (σ.src_gram_eq_of_eventually _ _ 0 (zero.mono fun _ e => e.1))
    (σ.src_gram_eq_of_eventually _ _ 0 (zero.mono fun _ e => e.2))).trans (add_zero 0)
end ConjugationLimitExt
def EquivariantEmbedding.twistTransfer {M N : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} {b :
    GroupAction2 (finitaryGL p) N} (i : EquivariantEmbedding (a.comp (tau2 p)) b) :
    EquivariantEmbedding a (b.comp (tau2 p)) where
  hom := i.hom
  size2 := i.size2
  hEquivariant g ι _ S := by
    have h := i.hEquivariant (tau2 p g) ι S
    simp only [GroupAction2.comp, tau_tau] at h
    exact h
def Ext.twistTransfer {S T : admissibleDefect K (finitaryGL p)} (E : Ext (S.upper_companion (tau2 p)) T) :
    Ext S (T.upper_companion (tau2 p)) :=
  ⟨E.i.twistTransfer, E.i'.twistTransfer, E.comm⟩
theorem exists_fixed_asymptotic_ext (O : AdmissibleData K G) (V : O.M.F) (hV : ∀ g, O.a.toFiltration3 g V = V) :
    ∃ (O' : AdmissibleData K G) (c : EquivariantDimensionMap O.a O'.a) (V' : O'.M.F),
      FiniteRankModel.AsymptoticCompatibility c.toDimensionPreservingMap V V' ∧ ∀ g, O'.a.toFiltration3 g V' =
          V' := OppositeApproximation.exists_fixed_asymptotic_ext O V hV
theorem opposite_cancels_map {M N : FiniteRankModel.{0} K} {c : FiniteRankModel.DimensionPreservingMap M N}
    {V V'} (h : FiniteRankModel.AsymptoticCompatibility c V V') {x x' : M.F}
    (ho : Filtration2.IsOpposite x x') (hk : Filtration2.CancelsOnSteps x x' V) : Filtration2.IsOpposite
        (c.toFiltration3 x) (c.toFiltration3 x') ∧
      Filtration2.CancelsOnSteps (c.toFiltration3 x) (c.toFiltration3 x') (c.toFiltration3 V) ∧
          Filtration2.CancelsOnSteps (c.toFiltration3 x) (c.toFiltration3 x') V' :=
          OppositeApproximation.opposite_cancels_map h ho hk
theorem exists_ext_compat_pair (S : admissibleDefect K G) (b b' : S.src.M.F) (h : Filtration2.IsOpposite
    (S.d.toFiltration3 b) (S.d.toFiltration3 b'))
    (hb : ∀ g, S.src.a.toFiltration3 g b = b) (hb' : ∀ g, S.src.a.toFiltration3 g b' = b') :
    ∃ (T : admissibleDefect K G) (E : Ext S T) (c : EquivariantDimensionMap S.src.a T.src.a),
        FiniteRankModel.AsymptoticCompatibility c.toDimensionPreservingMap b (E.i.toFiltration3 b') ∧
      (∀ x, Filtration2.CancelsOnSteps b b' x → c.toFiltration3 x = E.i.toFiltration3 x) ∧
      ∀ x, pairing2 (S.d.toFiltration3 x) (S.d.toFiltration3 b) ≤ pairing2 x b →
          Filtration2.CancelsOnSteps (S.d.toFiltration3 b) (S.d.toFiltration3 b') (S.d.toFiltration3 x) →
        T.d.toFiltration3 (c.toFiltration3 x) = E.i'.toFiltration3 (S.d.toFiltration3 x) :=
            OppositeApproximation.exists_ext_compat_pair S b b' h hb hb'
theorem exists_maximizing_filtration (O : ℕ → AdmissibleData K G) (d : ∀ n, EquivariantDimensionMap (O n).a (O (n + 1)).a) :
    ∃ (Ω : AdmissibleData K G) (l : ∀ n, EquivariantDimensionMap (O n).a Ω.a), (∀ n x,
        (l (n + 1)).toFiltration3 ((d n).toFiltration3 x) = (l n).toFiltration3 x) ∧
      ∀ (n : ℕ) (x y : ∀ m, (O m).M.F) (t : ℝ),
        (∀ m ≥ n, x (m + 1) = (d m).toFiltration3 (x m) ∧ y (m + 1) = (d m).toFiltration3 (y m) ∧ pairing2 (x m) (y m) = t) →
        pairing2 ((l n).toFiltration3 (x n)) ((l n).toFiltration3 (y n)) = t := EquivariantLimits.exists_maximizing_filtration O d
theorem exists_colimit_ext (S : ℕ → admissibleDefect K G) (E : ∀ n, Ext (S n) (S (n + 1))) :
    ∃ (T : admissibleDefect K G) (l : ∀ n, Ext (S n) T), ∀ n,
      (∀ ι [Fintype ι] A, (l (n + 1)).i.hom.app ι ((E n).i.hom.app ι A) = (l n).i.hom.app ι A) ∧
      ∀ ι [Fintype ι] A, (l (n + 1)).i'.hom.app ι ((E n).i'.hom.app ι A) = (l n).i'.hom.app ι A :=
  EquivariantLimits.exists_colimit_ext S E

end AuxiliaryTheory.PrimeCoordinates
