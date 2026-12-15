/- Reading edition
Constructs a continuous map realizing least upper bounds for finite step ranges, packages
it as a place, and obtains cone inputs from full or imported models.
-/

module

public import P.Auxiliary.P.PairIndexModelFromBinary
public import P.Auxiliary.L.LimitConstructionFullData
public import P.Auxiliary.T.TransportEntropyBound
public import P.Auxiliary.L.LocalFrobeniusPointReduction

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
set_option warn.classDefReducibility false
universe u

theorem PlaceEmbedding.exists_continuous_lub_map {M : FiniteRankModel.{0} ℚ} {T : Closed2} (b : PlaceEmbedding M T) (hm : M.mass2 = 1) :
    ∃ lubMap : M.F → T.X, Continuous lubMap ∧ ∀ y : M.F, (Set.range y.step).Finite →
      IsLUB (Set.range fun β : ℝ => T.scale2 (-β) (b.placeImage (y.step β))) (lubMap y).pt.1 :=
  T.exists_continuous_lub_map (𝔏 := M.Sub Unit) hm b.placeImage (fun S => (b.pure S).1) fun S => (b.pure S).2

def PlaceEmbedding.stageFactor {M : FiniteRankModel.{0} ℚ} {T : Closed2} (b : PlaceEmbedding M T) (hm : M.mass2 =
    1) : IndexSet (M.Sub Unit) where
  T := T
  mass_eq_one := hm
  placeImage := b.placeImage
  pure S := (b.pure S).1
  valFrobenius S := (b.pure S).2
  B := Set.univ
  closed_convex_nonempty := ⟨isClosed_univ, fun _ _ _ _ _ _ => trivial, ⟨ImportedChain.o, trivial⟩⟩
  lubMap := (b.exists_continuous_lub_map hm).choose
  lifted_point_mem_C _ := trivial
  lubContinuous := (b.exists_continuous_lub_map hm).choose_spec.1
  lubMapSpec := (b.exists_continuous_lub_map hm).choose_spec.2

theorem Full2.nonempty_cone_input (Z : Full2) : Nonempty ArithmeticModel := by
  have D : ∀ ℓ : Nat.Primes, Z.Local2 ℓ := fun ℓ => (Z.nonempty_local_of_prime ℓ.2).some
  have r : ∀ P : Nat.Primes, FrobeniusPointReduction Z.toEquivariantModel2 (D P).placeEmbedding (algClosureZMod P) :=
    fun P => ((D P).frobeniusPointReduction_nonempty P).some
  exact ⟨{
    toEquivariantModel := Z.toEquivariantModel2
    prod := Z.prod
    dense := fun ι _ S => (Z.gen ι).ge (Set.mem_univ S)
    pl := fun ℓ => (D ℓ).placeEmbedding.stageFactor Z.rep.mass
    shiftEq := fun _ => rfl
    shiftOverlap := fun ℓ => (D ℓ).place_tree_compatible ℓ.2
    placeImage := fun ℓ => (D ℓ).placeEmbedding.placeImage
    embeddingEq := fun _ _ => rfl
    pure2 := fun ℓ => (D ℓ).placeEmbedding.pure
    blockSum3 := fun ℓ => (D ℓ).placeEmbedding.blockSum
    frobeniusLift_comap := fun ℓ => (D ℓ).placeEmbedding.comap
    map_frobenius_lift2 := fun ℓ => (D ℓ).placeEmbedding.map
    localAction := fun ℓ => (D ℓ).act
    actionCompat := fun ℓ g _ _ S => (D ℓ).act_frobeniusLift_comm ℓ.2 g S
    matrixCondition := Z.exists_transport_entropy_bound D
    res := fun P => (r P).res
    red := fun P => (r P).red
    dim_red := fun P => (r P).dim_red
    redStep := fun P => (r P).redStep
    map_renaming_eq_action := fun P => (r P).map_renaming_eq_action
    red_add := fun P => (r P).red_add
    red_shift_bounds := fun P => (r P).red_shift_bounds }⟩

theorem cone_input_of_imported_model (m : ImportedModel) : Nonempty ArithmeticModel :=
  let ⟨m'⟩ := m.toPointModel2.nonempty_pairIndex_of_binary
  let ⟨P⟩ := m'.limitConstruction_nonempty
  let ⟨Z⟩ := P.limitConstruction_full_nonempty
  Z.nonempty_cone_input

end AuxiliaryTheory
