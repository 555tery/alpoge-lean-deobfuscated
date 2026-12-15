/- Reading edition
Uses projection and addition maps on iterated dual numbers to prove that infinitesimal
coordinates at the identity add under the group law.
-/

module
public import P.Consequences.D.DualNumberMapsAndChartSubtraction

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.InfinitesimalFormExistence
open MvPolynomial TrivSqZeroExt
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (T : ProjectiveGroupFunctor ρ)

def outerDualProjection (R : Type) [CommRing R] [Algebra k R] : DualNumber (DualNumber R) →ₐ[k] DualNumber R :=
  dualNumberHom ((fstHom k R R).comp (fstHom k (DualNumber R) (DualNumber R))) (fun s => s.snd.fst)
    (fun a b => by simp) (fun a b => by simp; ring) (fun c => by simp [algebraMap_eq_inl'])

theorem outer_dual_projection_apply (R : Type) [CommRing R] [Algebra k R] (s : DualNumber (DualNumber R)) :
    outerDualProjection (k := k) R s = inl s.fst.fst + inr s.snd.fst := rfl

def mergeDualNumbers (R : Type) [CommRing R] [Algebra k R] : DualNumber (DualNumber R) →ₐ[k] DualNumber R :=
  dualNumberHom ((fstHom k R R).comp (fstHom k (DualNumber R) (DualNumber R))) (fun s => s.fst.snd + s.snd.fst)
    (fun a b => by simp; ring) (fun a b => by simp; ring) (fun c => by simp [algebraMap_eq_inl'])

theorem add_infinitesimals_apply (R : Type) [CommRing R] [Algebra k R] (s : DualNumber (DualNumber R)) :
    mergeDualNumbers (k := k) R s = inl s.fst.fst + inr (s.fst.snd + s.snd.fst) := rfl

theorem eq_zero_of_constant_identity_coords {o : Fin (r + 1)} {e : Fin (r + 1) → k} (h0 : T.FieldInequalityAt (0 : T.CoordinateFamily k) o e) {R : Type} [CommRing R]
    [Algebra k R] {P : T.CoordinateFamily (DualNumber R)} (h : T.FieldInequalityAt P o fun a => inl (algebraMap k R (e a))) : P = 0 :=
  eq_of_chart_coords_eq T h (zero_chart_base_change T h0 _) (by funext a; simp [algebraMap_eq_inl'])

theorem additive_at_identity_of_zero_chart {o : Fin (r + 1)} {e : Fin (r + 1) → k} (h0 : T.FieldInequalityAt (0 : T.CoordinateFamily k) o e) : T.AdditiveAtIdentity o e := by
  intro R _ _ m m' P Q hP hQ
  set Z := T.map (outerDualNumberHom R) P + T.map (inlAlgHom k (DualNumber R) (DualNumber R)) Q
  have hZPos : T.map (fstHom k (DualNumber R) (DualNumber R)) Z = Q := by
    rw [map_add, map_map_of_comp_eq T (inlAlgHom k (DualNumber R) (DualNumber R)) _ (AlgHom.id k _) (fun u => rfl), T.map_id,
      map_map_of_comp_eq T (outerDualNumberHom R) _ ((inlAlgHom k R R).comp (fstHom k R R)) (fun u => by ext <;> simp [outer_dual_inclusion_apply])]
    rw [eq_zero_of_constant_identity_coords T h0 (chart_coords_congr T (T.mapsTo3 _ hP) (by funext a; simp [algebraMap_eq_inl'])), zero_add]
  obtain ⟨z, hz⟩ := exists_chart_lift_of_nil_kernel T (fstHom k (DualNumber R) (DualNumber R)) (fun u => ⟨inl u, rfl⟩)
    (fun s hs => is_nilpotent_of_fst_eq_zero hs) Z ⟨_, hZPos ▸ hQ⟩
  have h1 := chart_coords_unique T (hZPos ▸ T.mapsTo3 _ hz) hQ
  have hOneLeZ : T.map (outerDualProjection R) Z = P := by
    rw [map_add, map_map_of_comp_eq T _ _ (AlgHom.id k _) (fun u => by ext <;> simp [outer_dual_inclusion_apply, outer_dual_projection_apply]),
      T.map_id, map_map_of_comp_eq T _ _ ((inlAlgHom k R R).comp (fstHom k R R)) (fun u => by ext <;> simp [outer_dual_projection_apply])]
    rw [eq_zero_of_constant_identity_coords T h0 (chart_coords_congr T (T.mapsTo3 _ hQ) (by funext a; simp [algebraMap_eq_inl'])), add_zero]
  have h2 := chart_coords_unique T (hOneLeZ ▸ T.mapsTo3 _ hz) hP
  have hZ2 : T.map (mergeDualNumbers R) Z = P + Q := by
    rw [map_add, map_map_of_comp_eq T _ _ (AlgHom.id k _) (fun u => by ext <;> simp [outer_dual_inclusion_apply, add_infinitesimals_apply]),
      map_map_of_comp_eq T _ _ (AlgHom.id k _) (fun u => by ext <;> simp [add_infinitesimals_apply]), T.map_id, T.map_id]
  refine chart_coords_congr T (hZ2 ▸ T.mapsTo3 _ hz) (funext fun a => ?_)
  have e1 := congrFun h1 a
  have e2 := congrFun h2 a
  have hAtZero3 : (z a).fst.fst = algebraMap k R (e a) := by
    simpa [outer_dual_projection_apply] using congrArg TrivSqZeroExt.fst e2
  have f1 : (z a).fst.snd = m' a := by simpa using congrArg TrivSqZeroExt.snd e1
  have f2 : (z a).snd.fst = m a := by simpa [outer_dual_projection_apply] using congrArg TrivSqZeroExt.snd e2
  ext
  · simp [add_infinitesimals_apply, hAtZero3]
  · simp [add_infinitesimals_apply, f1, f2, add_comm]

end ArithmeticResults.LogCotangent2.InfinitesimalFormExistence
