/- Reading edition
Associates to each block its restricted coordinate random variables, characterizes when
two samples agree via kernels and digit decompositions, and derives nondegeneracy,
determination and conditional independence for intersecting finitely generated blocks.
-/

module
public import P.CoordinateModels.D.DiagonalBlockCoverInduction
import P.CoordinateModels.C.ConditionalIndependenceFromKernelJoins
import P.CoordinateModels.Z.ZModLinearFunctionalExtension

@[expose] public section
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone PrimeCoordinates
variable {p m : ℕ} (ι : ℕ ↪ ℕ)

abbrev coordForm (a : LevelVector p m) : SampleDomain → ZMod (p ^ (m + 1)) := tripleForm _ ι a
def restrictedCoords (N : Condition p m) : SampleDomain → N → ZMod (p ^ (m + 1)) := fun ω a => coordForm ι a.1 ω

private def evalForm (ω : SampleDomain) : LevelVector p m →ₗ[ZMod (p ^ (m + 1))] ZMod (p ^ (m + 1)) where
  toFun a := coordForm ι a ω
  map_add' a b := congrFun (linear_form_add ι a b) ω
  map_smul' c a := congrFun (linear_form_smul ι c a) ω

private def coordinateLinearForm {d : ℕ} (x : Fin d → ZMod (p ^ (m + 1))) : LevelVector p m →ₗ[ZMod (p ^ (m + 1))] ZMod (p ^ (m + 1)) :=
  ∑ l : Fin d, x l • Finsupp.lapply (l : ℕ)

private def coefficientHom (N : Condition p m) (d : ℕ) : (Fin d → ZMod (p ^ (m + 1))) →+ N → ZMod (p ^ (m + 1)) :=
  .mk' (fun x a => coordinateLinearForm x a.1) fun x y => funext fun a => by simp [coordinateLinearForm, add_mul, Finset.sum_add_distrib]

variable {ι} [Fact p.Prime] {N N' : Condition p m} {g : LinearGroup p m} {d : ℕ} {j : Fin d → ℕ}

private theorem two_le_prime_pow_succ : 2 ≤ p ^ (m + 1) := (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow m.succ_ne_zero p)

private theorem restrictedCoords_eq_iff {ω ω' : SampleDomain} : restrictedCoords ι N ω = restrictedCoords ι N ω' ↔
    N ≤ (evalForm ι ω).eqLocus (evalForm ι ω') :=
  ⟨fun h a ha => congrFun h ⟨a, ha⟩, fun h => funext fun a => h a.2⟩

private theorem differential_basis_eq (ψ : LevelVector p m →ₗ[ZMod (p ^ (m + 1))] ZMod (p ^ (m + 1))) {a :
    LevelVector p m} (ha : a ∈ low p m d) :
    coordinateLinearForm (fun l : Fin d => ψ (basisVector l)) a = ψ a := by
  rw [low, Finsupp.supported_eq_span_single] at ha
  refine LinearMap.eqOn_span' ?_ ha
  rintro _ ⟨l, hl, rfl⟩
  obtain ⟨l, rfl⟩ : ∃ l' : Fin d, (l' : ℕ) = l := ⟨⟨l, hl⟩, rfl⟩
  simp [coordinateLinearForm, Finsupp.single_apply, Fin.val_inj]

private theorem mem_ker_coefficientHom {x : Fin d → ZMod (p ^ (m + 1))} : x ∈ (coefficientHom N d).ker ↔
    ∀ a ∈ N, coordinateLinearForm x a = 0 :=
  ⟨fun h a ha => congrFun h ⟨a, ha⟩, fun h => funext fun a => h a a.2⟩

private theorem restrictedCoords_eq_comp (h : N ≤ low p m d) :
    restrictedCoords ι N = coefficientHom N d ∘ fun ω (l : Fin d) => coord2 (p ^ (m + 1)) (ι l) ω := by
  funext ω a
  simp only [← linear_form_single_one]
  exact (differential_basis_eq (evalForm ι ω) (h a.2)).symm

private theorem ker_inf_eq_sup (h : N ≤ low p m d) (h' : N' ≤ low p m d) :
    (coefficientHom (N ⊓ N') d).ker = (coefficientHom N d).ker ⊔ (coefficientHom N' d).ker := by
  refine le_antisymm (fun x hx => ?_) (sup_le (fun x hx => ?_) fun x hx => ?_)
  · obtain ⟨ψ, hChart3, hNumerator⟩ := ModularIndependence.exists_homogeneous_chart_numerator (coordinateLinearForm x)
      (mem_ker_coefficientHom.1 hx)
    refine AddSubgroup.mem_sup.2 ⟨x - fun l : Fin d => ψ (basisVector l), ?_, fun l => ψ (basisVector l), ?_, sub_add_cancel _ _⟩
    · exact (coefficientHom N d).sub_mem_ker_iff.2 (funext fun a => ((differential_basis_eq ψ (h a.2)).trans (hChart3 a a.2)).symm)
    · exact mem_ker_coefficientHom.2 fun a ha => (differential_basis_eq ψ (h' ha)).trans (hNumerator a ha)
  · exact mem_ker_coefficientHom.2 fun a ha => mem_ker_coefficientHom.1 hx a ha.1
  · exact mem_ker_coefficientHom.2 fun a ha => mem_ker_coefficientHom.1 hx a ha.2

private theorem pow_mul_eq_iff_decomp {i : ℕ} (hi : i ≤ m + 1) (x y : ZMod (p ^ (m + 1))) :
    (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) * x = (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) * y ↔
      reduce2 p i x = reduce2 p i y := by
  have split : p ^ (m + 1) = p ^ (m + 1 - i) * p ^ i := by rw [← pow_add, Nat.sub_add_cancel hi]
  have cast : ∀ z : ZMod (p ^ (m + 1)),
      (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) * z = (p ^ (m + 1 - i) * z.val : ℕ) := fun z => by simp
  rw [cast, cast, reduce2, reduce2, ZMod.natCast_eq_natCast_iff, ZMod.natCast_eq_natCast_iff]
  nth_rw 1 [split]
  exact Nat.ModEq.mul_left_cancel_iff' (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)

private theorem diagonal_coords_eq_iff (hj : ∀ l, j l ≤ m + 1) {ω ω' : SampleDomain} : restrictedCoords ι
    (diagonal2 g j) ω = restrictedCoords ι (diagonal2 g j) ω' ↔
    ∀ l, reduce2 p (j l) (coordForm ι (PrimeCoordinates.survives g l) ω) = reduce2 p (j l) (coordForm ι
        (PrimeCoordinates.survives g l) ω') := by
  rw [restrictedCoords_eq_iff, diagonal2, iSup_le_iff]
  refine forall_congr' fun l => ?_
  rw [linearCombo, Submodule.span_singleton_le_iff_mem, LinearMap.mem_eqLocus, LinearMap.map_smul, LinearMap.map_smul]
  exact pow_mul_eq_iff_decomp (hj l) _ _

theorem coord_forms_nondegenerate (g : LinearGroup p m) (d : ℕ) : Uniform2 fun ω (l : Fin d) =>
    coordForm ι (PrimeCoordinates.survives g l) ω := by
  convert (nondegenerate_coord_family (two_le_prime_pow_succ (p := p) (m := m)) (Fin.valEmbedding.trans ι)).rename2 (rho2 _ ι g) using 1
  funext ω l
  rw [coordForm, PrimeCoordinates.survives, ← rho_apply_linear_form ι two_le_prime_pow_succ, linear_form_single_one]
  rfl
theorem nondegenerate_of_primitive {a : LevelVector p m} (h : IsPrimitive2 a) : Uniform2 (coordForm ι a) := by
  obtain ⟨g, rfl⟩ := h
  exact (nondegenerate_family_iff.1 (coord_forms_nondegenerate g 1)).1 0
theorem dependsOn_initial (h : N ≤ low p m d) : DependsOn (restrictedCoords ι N) (initialCoordSet (p ^ (m + 1)) ι d : Set CoordSlot) :=
  fun _ _ agree => funext fun a => linear_form_dependsOn_initial ι (fun _ hl => Finset.mem_range.2 (h a.2 hl)) agree
theorem determinedBy_of_le (h : N ≤ N') : determinedBy (restrictedCoords ι N) (restrictedCoords ι N') :=
  fun _ _ e => restrictedCoords_eq_iff.2 (h.trans (restrictedCoords_eq_iff.1 e))
theorem diagonal_determinedBy_iff (hj : ∀ l, j l ≤ m + 1) :
    determinedBy (restrictedCoords ι (diagonal2 g j)) (fun ω (l : Fin d) => reduce2 p (j l) (coordForm ι
        (PrimeCoordinates.survives g l) ω)) ∧
    determinedBy (fun ω (l : Fin d) => reduce2 p (j l) (coordForm ι (PrimeCoordinates.survives g l) ω))
        (restrictedCoords ι (diagonal2 g j)) :=
  ⟨fun _ _ e => (diagonal_coords_eq_iff hj).2 (congrFun e), fun _ _ e => funext ((diagonal_coords_eq_iff hj).1 e)⟩
theorem rename_coordForm (g : LinearGroup p m) (a : LevelVector p m) : rename2 (rho2 _ ι g) (coordForm ι a) =
    coordForm ι (g.1 a) := rho_apply_linear_form ι two_le_prime_pow_succ g a
theorem condIndep_inf (h : N.FG) (h' : N'.FG) : condIndep (restrictedCoords ι N) (restrictedCoords ι N')
    (restrictedCoords ι (N ⊓ N')) := by
  obtain ⟨d, hd⟩ := fg_iff_le_low.1 (h.sup h')
  obtain ⟨hLeftLe, hRightLe⟩ := sup_le_iff.1 hd
  rw [restrictedCoords_eq_comp hLeftLe, restrictedCoords_eq_comp hRightLe, restrictedCoords_eq_comp (inf_le_left.trans hLeftLe)]
  exact ModularIndependence.condIndep_of_ker_eq_sup (nondegenerate_coord_family two_le_prime_pow_succ
      (Fin.valEmbedding.trans ι)) _ _ _ (ker_inf_eq_sup hLeftLe hRightLe)

end AuxiliaryTheory.CoordinateModels
