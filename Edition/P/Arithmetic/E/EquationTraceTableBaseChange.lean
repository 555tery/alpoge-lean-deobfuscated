/- Reading edition
Proves that generator conditions and equation and trace compatibility survive ring
homomorphisms, and that tables descend to subrings containing their constraint
coefficients.
-/

module
public import P.Arithmetic.G.GeneratorChangeEquationTraceTables

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {κ : Type} {N n m : ℕ} {R S : Type} [CommRing R] [CommRing S] {L : PlaneCoordinateData κ R} {t : EquationTraceTable κ N R}

theorem PlaneCoordinateData.coordinateSubstitution_map (L : PlaneCoordinateData κ R) (f : R →+* S) :
    (L.filtrationRingMap f).coordPoly3 = L.coordPoly3.map f := by
  simp [PlaneCoordinateData.coordPoly3, PlaneCoordinateData.filtrationRingMap, Polynomial.map_mul, Polynomial.map_sub]

theorem PlaneCoordinateData.GeneratorChangeConditions.map (h : L.GeneratorChangeConditions n m) (f : R →+* S) :
    (L.filtrationRingMap f).GeneratorChangeConditions n m := by
  refine ⟨h.hGSpec13.map (mapRingHom f), h.hPiSpec5.map f, ?_⟩
  simp only [PlaneCoordinateData.filtrationRingMap]
  rw [← map_mul, h.unit, map_one]

theorem EquationTraceTable.map_map2 {T : Type} [CommRing T] (t : EquationTraceTable κ N R) (f : R →+* S) (g : S →+* T) :
    (t.filtrationRingMap f).filtrationRingMap g = t.filtrationRingMap (g.comp f) := by
  simp only [EquationTraceTable.filtrationRingMap, Polynomial.map_map, mapRingHom_comp]

theorem EquationTraceTable.constraintCoeffs_finite [Finite κ] (t : EquationTraceTable κ N R) : t.constraintCoeffs.Finite := by
  exact (Set.finite_iUnion fun c => bivariate_coeff_set_finite (t.χ c)).union
    (Set.finite_iUnion fun γ => coeff_set_finite (t.τ γ))

theorem EquationTraceTable.constraintCoeffs_map2 (t : EquationTraceTable κ N R) (f : R →+* S) :
    (t.filtrationRingMap f).constraintCoeffs = f '' t.constraintCoeffs := by
  simp only [EquationTraceTable.constraintCoeffs, EquationTraceTable.filtrationRingMap, bivariate_coeff_set_map,
      coeff_set_map, Set.image_union, Set.image_iUnion]

theorem EquationTraceTable.exists_lift_of_coeffs_subset2 {A : Subring R} (h : t.constraintCoeffs ⊆ A) :
    ∃ t' : EquationTraceTable κ N A, t'.filtrationRingMap A.subtype = t := by
  choose χ' hχ' using fun c => exists_bivariate_lift_of_coeff_subset (A := A) (q := t.χ c) fun x hx =>
    h (Set.mem_union_left _ (Set.mem_iUnion.2 ⟨c, hx⟩))
  choose τ' hτ' using fun γ => ArithmeticCore.FrobeniusProjectiveFiltration.exists_lift_of_coeffs_subset2 (A :=
      A) (q := t.τ γ) fun x hx =>
    h (Set.mem_union_right _ (Set.mem_iUnion.2 ⟨γ, hx⟩))
  refine ⟨⟨χ', τ'⟩, ?_⟩
  cases t
  simp only [EquationTraceTable.filtrationRingMap, hχ', hτ']

private theorem map_cleared_equation_sum (t : EquationTraceTable κ N R) (L : PlaneCoordinateData κ R) (f : R →+* S) (c : κ) :
    (∑ j ∈ Finset.range (n * m + 1), C (((t.χ c).coeff j).comp L.coordPoly3) * L.num c ^ j *
      C (L.D.comp L.coordPoly3) ^ (L.wt c * (n * m - j))).map (mapRingHom f) =
    ∑ j ∈ Finset.range (n * m + 1), C ((((t.filtrationRingMap f).χ c).coeff j).comp (L.filtrationRingMap f).coordPoly3) *
      (L.filtrationRingMap f).num c ^ j *
        C ((L.filtrationRingMap f).D.comp (L.filtrationRingMap f).coordPoly3) ^ ((L.filtrationRingMap f).wt c * (n * m - j)) := by
  rw [PlaneCoordinateData.coordinateSubstitution_map]
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, map_C, coe_mapRingHom,
    Polynomial.map_comp, EquationTraceTable.filtrationRingMap, PlaneCoordinateData.filtrationRingMap, coeff_map]

private theorem map_trace_identity_sides [Fintype κ] (hm : 0 < m) (hL : L.GeneratorChangeConditions n m) (t : EquationTraceTable κ N R)
    (f : R →+* S) (γ : κ → Fin N) :
    (t.τ γ * L.D ^ (∑ c, L.wt c * γ c)).map f =
      (t.filtrationRingMap f).τ γ * (L.filtrationRingMap f).D ^ (∑ c, (L.filtrationRingMap f).wt c * γ c) ∧
    ((iteratedPolynomialTrace n m L.G L.π (∏ c, L.num c ^ (γ c : ℕ))).comp (C L.ρ * X + C L.b)).map f =
      (iteratedPolynomialTrace n m (L.filtrationRingMap f).G (L.filtrationRingMap f).π (∏ c,
          (L.filtrationRingMap f).num c ^ (γ c : ℕ))).comp
        (C (L.filtrationRingMap f).ρ * X + C (L.filtrationRingMap f).b) := by
  refine ⟨by simp only [Polynomial.map_mul, Polynomial.map_pow, EquationTraceTable.filtrationRingMap,
      PlaneCoordinateData.filtrationRingMap], ?_⟩
  have hP : (∏ c, (L.filtrationRingMap f).num c ^ (γ c : ℕ)) = (∏ c, L.num c ^ (γ c : ℕ)).map (mapRingHom f) := by
    simp only [Polynomial.map_prod, Polynomial.map_pow, PlaneCoordinateData.filtrationRingMap]
  rw [hP, show (L.filtrationRingMap f).G = L.G.map (mapRingHom f) from rfl, show (L.filtrationRingMap f).π = L.π.map f from rfl,
    iterated_polynomial_trace_map f hm hL.hGSpec13.monic3 hL.hPiSpec5, Polynomial.map_comp]
  simp [PlaneCoordinateData.filtrationRingMap]

variable [Fintype κ]

theorem EquationTraceTable.TableCompatibility.map (hm : 0 < m) (hL : L.GeneratorChangeConditions n m) (h :
    t.TableCompatibility L n m) (f : R →+* S) :
    (t.filtrationRingMap f).TableCompatibility (L.filtrationRingMap f) n m := by
  refine ⟨fun c => (h.monic c).map (mapRingHom f), fun c => ?_, fun γ => ?_⟩
  · rw [← map_cleared_equation_sum]
    exact Polynomial.map_dvd _ (h.eqn c)
  · obtain ⟨h1, h2⟩ := map_trace_identity_sides hm hL t f γ
    rw [← h1, ← h2, h.trace γ]

theorem EquationTraceTable.TableCompatibility.of_jointly_injective_maps {Ω : Type*} {T : Ω → Type} [∀ o,
    CommRing (T o)] {f : ∀ o, R →+* T o}
    (hf : JointlyDetectsZero f) (hm : 0 < m) (hL : L.GeneratorChangeConditions n m)
    (h : ∀ o, (t.filtrationRingMap (f o)).TableCompatibility (L.filtrationRingMap (f o)) n m) : t.TableCompatibility L n m := by
  refine ⟨fun c => hf.polynomial.monicOfDegree_map fun o => (h o).monic c, fun c => ?_, fun γ => ?_⟩
  · refine hf.polynomial.dvd_of_monic hL.hGSpec13.monic3 fun o => ?_
    rw [map_cleared_equation_sum]
    exact (h o).eqn c
  · refine hf.polynomial.eq fun o => ?_
    obtain ⟨h1, h2⟩ := map_trace_identity_sides hm hL t (f o) γ
    simp only [coe_mapRingHom]
    rw [h1, h2]
    exact (h o).trace γ

end ArithmeticCore.FrobeniusProjectiveFiltration
