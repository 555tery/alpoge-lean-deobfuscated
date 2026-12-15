/- Reading edition
Derives eventual prime filtration bounds for lines with zeroth coordinate one and applies
them to reductions of sheared coordinate forms.
-/

import P.NumberFields.C.CrossLevelFiltrationEstimatesPart2
import P.NumberFields.B.BasisLineRepresentationSupportPart2
import P.NumberFields.F.FreshFixedCoordinateExistsPart2
import P.NumberFields.C.CoordinateHyperplaneRepresentationPart2

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel WeightedSupportSystem Core)

namespace LowerGradingFiltrationBound
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {U : Set ℝ}
  {lam : ℝ≥0}

theorem smul_extended_rep_linear_combo3 (ok : withinBounds p (indicatorWeight U) lam) {m : ℕ} (ι : ℕ ↪ ℕ) (g : PrimeCoordinates.RenamingGroup) {a : LevelVector p m}
    (ha : IsPrimitive2 a) {i : ℕ} (hi : i ≤ m + 1) :
    g • S.extendedRep (indicatorWeight U) lam ι (linearCombo a i) = S.G (indicatorWeight U) (m + 1) i (PrimeCoordinates.rename2 g (coordForm ι a)) := by
  rw [S.extendedRep_of_fg (linePoint_fg a i), S.finiteBlockFiltration_linePoint ok.pf ha hi, (S.up_symmetric ok.pf hi).eqv g _ (nondegenerate_of_primitive ha)]

theorem prime_filtration_of_coord_zero_eq_one (hU : IsOpen U) (hI : U ⊆ admissibleWindow p) (ok : withinBounds p (indicatorWeight U) lam) {o : ℕ} (ι : ℕ ↪ ℕ) {a : LevelVector p o}
    (ha : a 0 = 1) (N' : GradingRep W.M) (hu : N'.up = S.extendedRep (indicatorWeight U) lam ι (toFamily2 (basisVector 0 : LevelVector p o)))
    (hd : N'.down2 = S.extendedRep (indicatorWeight U) lam ι (hyp (1 : LinearGroup p o) 0)) :
    ∃ c : ℝ, ∀ᶠ D in atTop, N'.PrimeFiltrationFamily p D c (S.extendedRep (indicatorWeight U) lam ι (toFamily2 a)) := by
  obtain ⟨Ω, X, φ, hφ, e⟩ := S.exists_equivariant_realization hU hI ok o ι
  have hN : N' = (X.coordGrading 0).map hφ := GradingRep.ext
    (by rw [hu, ← e _ (.inl (Submodule.fg_span_singleton _)), ← X.coordGrading_up]; rfl)
    (by rw [hd, ← e _ (.inr (cofinite_hyp _ _)), ← X.coordGrading_down]; rfl)
  obtain ⟨c, hc⟩ := X.single_weight_line_of_coord_eq_one ha
  refine ⟨c, hc.mono fun D hD => ?_⟩
  rw [hN, ← e _ (.inl (Submodule.fg_span_singleton _))]
  exact (GradingRep.PrimeFiltrationFamily.map_iff2 hφ).2 (hD ())

end LowerGradingFiltrationBound

open LowerGradingFiltrationBound in
theorem sheared_coordinate_prime_filtration : LowerGradingFiltrationBound := by
  intro p _ _ W _ Dg S U lam m hU hI ok o ho ι c hC N' _ hReductionBound _ hDivMulLe hNPrimeAux
  have hle : o + 1 ≤ m + 1 := ho
  set I := ({pairIndex p o ι 1, pairIndex p m ι 1} : Finset _)
  have hCoordFormSpec : PrimeCoordinates.Uniform2 fun ω => PrimeCoordinates.reduce2 p (o + 1) (coordForm ι (basisVector 1 : LevelVector p m) ω) := by
    have := (nondegenerate_basis (ι := ι) (l := 1) (m := m)).comp
      (PrimeCoordinates.uniform_fibers_surjective_add_hom (ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ (o + 1)))).toAddMonoidHom
        (ZMod.castHom_surjective (pow_dvd_pow p hle)))
    simp only [PrimeCoordinates.reduce_eq_castHom hle]
    exact this
  obtain ⟨g, hg, hConjEq⟩ := PrimeCoordinates.conj (Z := coordForm ι (basisVector 1 : LevelVector p o))
    (Z' := fun ω => PrimeCoordinates.reduce2 p (o + 1) (coordForm ι (basisVector 1 : LevelVector p m) ω)) (I := I)
    (basis_form_dependsOn_of_mem (by simp [I]))
    (fun _ _ h => congrArg (PrimeCoordinates.reduce2 p (o + 1)) (basis_form_dependsOn_of_mem (by simp [I]) h))
    (PrimeCoordinates.Locality.same_law_of_nondegenerate nondegenerate_basis hCoordFormSpec)
  have hd : Disjoint {pairIndex p o ι 0} I := Finset.disjoint_singleton_left.2 (by
    simp only [I, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun e => zero_ne_one (ι.injective (congrArg Prod.snd e)),
      fun e => zero_ne_one (ι.injective (congrArg Prod.snd e))⟩)
  have hFixesZeroCoord : PrimeCoordinates.rename2 g (coordForm ι (basisVector 0 : LevelVector p o)) = coordForm ι (basisVector 0) :=
    ProjectiveLineIndex.FreshCoordinateFixedByRenaming.rename_eq_self_of_disjoint hg hd (basis_form_dependsOn_of_mem (Finset.mem_singleton_self _))
  set a : LevelVector p o := basisVector 0 + (p : ZMod (p ^ (o + 1))) ^ c • basisVector 1
  have ha : a 0 = 1 := by simp [a]
  have hy : S.G (indicatorWeight U) (o + 1) (o + 1) (fun ω => PrimeCoordinates.reduce2 p (o + 1) (hC ω + (p : ZMod (p ^ (m + 1))) ^ c *
      coordForm ι (basisVector 1 : LevelVector p m) ω)) = g • S.extendedRep (indicatorWeight U) lam ι (toFamily2 a) := by
    rw [show toFamily2 a = linearCombo a (o + 1) from (linePoint_full a).symm, smul_extended_rep_linear_combo3 S ok ι g (basis_image_of_coord_eq_one ha) le_rfl]
    congr 1
    funext ω
    have e0 := congrFun hFixesZeroCoord ω
    have e1 := congrFun hConjEq ω
    have hReductionAtOmega := congrFun hReductionBound ω
    simp only [PrimeCoordinates.rename2, Function.comp_apply] at e0 e1 hReductionAtOmega ⊢
    simp only [a, coordForm, PrimeCoordinates.linear_form_add, PrimeCoordinates.linear_form_smul] at e0 e1 ⊢
    have hp : PrimeCoordinates.reduce2 p (o + 1) ((p : ZMod (p ^ (m + 1))) ^ c) = (p : ZMod (p ^ (o + 1))) ^ c := by
      rw [PrimeCoordinates.reduce_eq_castHom hle, map_pow, map_natCast]
    rw [PrimeCoordinates.reduce_add hle, PrimeCoordinates.reduce_mul hle, hReductionAtOmega, e0, e1, hp]
  have up := (ProjectiveLineIndex.basis_lines_supported p W Dg S U lam o hU hI ok ι 0 (o + 1) le_rfl).2 g I hg hd
  have down2 := (coordinate_filtration_renaming p W Dg S U lam o ι 0 hU hI ok).2 g I hg hd
  have hfix : N'.map (W.hActDim g) = N' := GradingRep.ext (by show g • N'.up = N'.up; rw [hDivMulLe]; exact up)
    (by show g • N'.down2 = N'.down2; rw [hNPrimeAux]; exact down2)
  obtain ⟨c', hc'⟩ := prime_filtration_of_coord_zero_eq_one S hU hI ok ι ha N' hDivMulLe hNPrimeAux
  refine ⟨c', hc'.mono fun D hD => ?_⟩
  have key := (GradingRep.PrimeFiltrationFamily.map_iff2 (W.hActDim g)).2 hD
  rw [hfix] at key
  rw [hy]
  exact key

end ArithmeticCore.NumberFields.AuxiliaryEstimates
