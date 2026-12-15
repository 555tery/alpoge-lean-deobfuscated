/- Reading edition
Defines an infinitesimal decomposition, establishes nonvanishing of the required diagonal
coordinates, and expresses tangent evaluations using coordinate ratios and differences of
logarithmic derivatives.
-/

module
public import P.Consequences.T.TorusExtensionLogFormCoefficients
public import P.Consequences.I.InvariantDifferentialsFromDualNumbers

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open Module MvPolynomial TrivSqZeroExt
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace TorusExtension
variable {T : ProjectiveGroupFunctor ρ} {t : ℕ} {E : TorusExtension T t}

namespace ChartData
variable (D : E.ChartData) {n : ℕ} {ρ' : Fin n → MvPolynomial (Fin (ambientDimension r t + 1)) k}

def HasInfinitesimalDecomposition (c' : Fin (ambientDimension r t + 1) → Fin (ambientDimension r t + 1) → Fin (ambientDimension r t + 1) →
      MvPolynomial (Fin (ambientDimension r t + 1)) k) (a : Fin (ambientDimension r t + 1)) (l : Fin (r + 1))
    (P : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) (κ : Fin t → k) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra k R] (ξ compositeMap : Fin (r + 1) → R) (U : Fin t → (DualNumber R)ˣ),
    ξ l = 1 → compositeMap l = 0 → (∀ i, aeval (fun m => inl (ξ m) + inr (compositeMap m) : Fin (r + 1) → DualNumber R) (ρ i) = 0) →
    ∑ m, aeval (fun m => (D.liftedCoords3 l (fun m => inl (ξ m) + inr (compositeMap m)) U m).fst)
        (c' a ((index r t).symm (l, l, none)) m) * (D.liftedCoords3 l (fun m => inl (ξ m) + inr (compositeMap m)) U m).snd =
      ∑ m, aeval ξ (P m) * compositeMap m +
        ∑ j, algebraMap k R (κ j) * ((U j : DualNumber R).snd * (((U j)⁻¹ : (DualNumber R)ˣ) : DualNumber R).fst)

theorem diagonal_weight_coord_ne_zero (hT : ∀ j, T.degreeBound30 j) (hHomog25 : Homogeneous2 ρ') (hC : D.LiftSurjective ρ') {L : Type} [Field L]
    [Algebra k L] {x : Fin (ambientDimension r t + 1) → L} (hx : ∀ i, aeval x (ρ' i) = 0) {b₀ : Fin (r + 1)}
    (hb₀ : x (coord2 r t b₀ b₀ none) ≠ 0) {c : Fin (ambientDimension r t + 1)} (hc : x c ≠ 0)
    (ε : Option (Fin t × Bool)) : x (coord2 r t (index r t c).2.1 (index r t c).2.1 ε) ≠ 0 := by
  obtain ⟨ξ, u, h1, hRhoPos, hxs⟩ := D.exists_coordinate_realization hHomog25 hC hx hb₀
  have key : ∀ m, x m ≠ 0 ↔ D.liftedCoords3 b₀ ξ u m ≠ 0 := fun m => by
    rw [← congrFun hxs m, Pi.smul_apply, smul_eq_mul, mul_ne_zero_iff, and_iff_right (inv_ne_zero hb₀)]
  have hc' : x (coord2 r t (index r t c).1 (index r t c).2.1 (index r t c).2.2) ≠ 0 := by
    rwa [show coord2 r t (index r t c).1 (index r t c).2.1 (index r t c).2.2 = c from
      (index r t).symm_apply_apply c]
  rw [key, D.restrict_coordinates_ne_zero_iff hT u h1 hRhoPos] at hc' ⊢
  exact ⟨hc'.2, hc'.2⟩

theorem tangent_value_of_decomposition (hT : ∀ j, T.degreeBound30 j) (hHomog25 : Homogeneous2 ρ') (hC : D.LiftSurjective ρ') {M : ℕ}
    {c' : Fin (ambientDimension r t + 1) → Fin (ambientDimension r t + 1) → Fin (ambientDimension r t + 1) →
      MvPolynomial (Fin (ambientDimension r t + 1)) k} (hhom : ∀ a b l, (c' a b l).IsHomogeneous M)
    (hRelation47 : ∀ a b, ∑ l, c' a b l * X l = 0) {a : Fin (ambientDimension r t + 1)} {l : Fin (r + 1)}
    {P : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k} {κ : Fin t → k} (hValLt4 : D.HasInfinitesimalDecomposition c' a l P κ) {L : Type}
    [Field L] [Algebra k L] {x y : Fin (ambientDimension r t + 1) → L} (hxy : ArithmeticCore.Specialization16.IsTangentData ρ' x y)
    (hl : x (coord2 r t l l none) ≠ 0) {b : Fin (r + 1)} {ε : Option (Fin t × Bool)} (hc : x (coord2 r t b l ε) ≠ 0) :
    logValue2 M (c' a (coord2 r t l l none)) ∅ (coord2 r t l l none) x y =
      ∑ m, aeval (fun m => x (coord2 r t b m ε) / x (coord2 r t b l ε)) (P m) *
          ((x (coord2 r t b l ε) * y (coord2 r t b m ε) - x (coord2 r t b m ε) * y (coord2 r t b l ε)) /
            x (coord2 r t b l ε) ^ 2) +
        ∑ j, algebraMap k L (κ j) * (y (coord2 r t l l (some (j, true))) / x (coord2 r t l l (some (j, true))) -
          y (coord2 r t l l none) / x (coord2 r t l l none)) := by
  classical
  obtain ⟨-, hxySpec⟩ := hxy
  let Z : Fin (ambientDimension r t + 1) → DualNumber L := fun n => inl (x n) + inr (y n)
  have hDataZ : ∀ i, aeval Z (ρ' i) = 0 := fun i => by
    rw [CotangentRealizationReduction.aeval_dual_number_eq_sum, (hxySpec i).1, (hxySpec i).2]
    simp
  let s : DualNumber L := inl (x (coord2 r t l l none))⁻¹ + inr (-y (coord2 r t l l none) / x (coord2 r t l l none) ^ 2)
  let W : Fin (ambientDimension r t + 1) → DualNumber L := s • Z
  have hW : ∀ m, W m = inl ((x (coord2 r t l l none))⁻¹ * x m) +
      inr ((y m * x (coord2 r t l l none) - x m * y (coord2 r t l l none)) / x (coord2 r t l l none) ^ 2) := fun m => by
    ext
    · simp [W, s, Z]
    · simp only [W, s, Z, Pi.smul_apply, smul_eq_mul, snd_mul, fst_add, snd_add, fst_inl, snd_inl, fst_inr, snd_inr,
        op_smul_eq_mul]
      field_simp
      ring
  have hAux6 : W (coord2 r t l l none) = 1 := by
    rw [hW]
    ext
    · simp [hl]
    · simp only [snd_add, snd_inl, snd_inr, zero_add, snd_one]
      ring
  have hWRho : ∀ i, aeval W (ρ' i) = 0 := fun i => by
    obtain ⟨d, hd⟩ := hHomog25 i
    rw [CotangentRealizationReduction.aeval_smul_of_homogeneous hd, hDataZ, mul_zero]
  obtain ⟨Ξ, U, hXi10, hUnits, hValid3⟩ := hC (DualNumber L) l W hAux6 hWRho
  have hXiSpec : Ξ = fun m => inl (Ξ m).fst + inr (Ξ m).snd := funext fun m => by ext <;> simp
  obtain ⟨Q, hQ⟩ := T.exists_point_of_chart_solution (hT l) hXi10 hUnits
  have hWAux : ∀ m, W (coord2 r t b m ε) = Ξ m * W (coord2 r t b l ε) := fun m => by
    rw [hValid3, restrict_coordinates_coord, restrict_coordinates_coord, hXi10, one_mul]
    ring
  have hValueEq7 : ∀ j, W (coord2 r t l l (some (j, true))) = (U j : DualNumber L) := fun j => by
    rw [hValid3, restrict_coordinates_coord, hXi10, D.chartRestriction l _ Q Ξ hQ, one_mul, one_mul]
    rfl
  have key := hValLt4 L (fun m => (Ξ m).fst) (fun m => (Ξ m).snd) U (by simp [hXi10]) (by simp [hXi10])
    (by rw [← hXiSpec]; exact hUnits)
  beta_reduce at key
  rw [← hXiSpec, ← hValid3] at key
  simp only [hW, fst_add, fst_inl, fst_inr, add_zero, snd_add, snd_inl, snd_inr, zero_add] at key
  rw [← CotangentRealizationReduction.normalized_sum_eq_logValue (hhom a _) (hRelation47 a _) hl]
  refine key.trans ?_
  have hsu : IsUnit s := (Units.mkOfMulEqOne s (Z (coord2 r t l l none)) (by simpa [W] using hAux6)).isUnit
  have hSetAux3 : ∀ m, Z (coord2 r t b m ε) = Ξ m * Z (coord2 r t b l ε) := fun m => hsu.mul_left_cancel (by
    have h := hWAux m
    simp only [W, Pi.smul_apply, smul_eq_mul] at h
    rw [h]
    ring)
  have hf : ∀ m, x (coord2 r t b m ε) = (Ξ m).fst * x (coord2 r t b l ε) := fun m => by
    simpa [Z] using congrArg TrivSqZeroExt.fst (hSetAux3 m)
  have hs : ∀ m, y (coord2 r t b m ε) = (Ξ m).fst * y (coord2 r t b l ε) + (Ξ m).snd * x (coord2 r t b l ε) := fun m => by
    have h := congrArg TrivSqZeroExt.snd (hSetAux3 m)
    simp only [Z, snd_mul, fst_add, fst_inl, fst_inr, add_zero, snd_add, snd_inl, snd_inr, zero_add, smul_eq_mul,
      op_smul_eq_mul] at h
    rw [h]
  have hfst : ∀ m, (Ξ m).fst = x (coord2 r t b m ε) / x (coord2 r t b l ε) := fun m => by
    rw [eq_div_iff hc]
    linear_combination -(hf m)
  have hsnd : ∀ m, (Ξ m).snd = (x (coord2 r t b l ε) * y (coord2 r t b m ε) - x (coord2 r t b m ε) * y (coord2 r t b l ε)) / x (coord2 r t b l ε) ^ 2 := fun m => by
    rw [eq_div_iff (pow_ne_zero 2 hc)]
    linear_combination (-x (coord2 r t b l ε)) * hs m + y (coord2 r t b l ε) * hf m
  have hU : ∀ j, (U j : DualNumber L).snd * (((U j)⁻¹ : (DualNumber L)ˣ) : DualNumber L).fst =
      y (coord2 r t l l (some (j, true))) / x (coord2 r t l l (some (j, true))) - y (coord2 r t l l none) / x (coord2 r t l l none) := fun j => by
    have h1 := congrArg TrivSqZeroExt.fst (U j).inv_mul
    rw [fst_mul, ← hValueEq7 j, hW, fst_one] at h1
    simp only [fst_add, fst_inl, fst_inr, add_zero] at h1
    have hx : x (coord2 r t l l (some (j, true))) ≠ 0 := by
      rintro h
      rw [h, mul_zero, mul_zero] at h1
      exact zero_ne_one h1
    have hinv : (((U j)⁻¹ : (DualNumber L)ˣ) : DualNumber L).fst = x (coord2 r t l l none) / x (coord2 r t l l (some (j, true))) := by
      rw [eq_div_iff hx]
      apply mul_left_cancel₀ (inv_ne_zero hl)
      first | linear_combination h1 | linear_combination -h1 | (field_simp at h1 ⊢; linear_combination h1)
    rw [hinv, ← hValueEq7 j, hW]
    simp only [snd_add, snd_inl, snd_inr, zero_add]
    field_simp
  rw [show (fun m => (Ξ m).fst) = fun m => x (coord2 r t b m ε) / x (coord2 r t b l ε) from funext hfst]
  simp only [hsnd, hU]

end ChartData
end TorusExtension
end ArithmeticResults.LogCotangent2
