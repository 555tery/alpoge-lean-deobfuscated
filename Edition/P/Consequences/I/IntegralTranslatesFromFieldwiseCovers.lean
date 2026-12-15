/- Reading edition
Uses a cover valid over every extension field to choose one translate whose arithmetic
conjugates yield integral normalised coordinates and unit polynomial evaluations.
-/

module
public import P.Consequences.B.BoundedChartArithmetic

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open MvPolynomial ArithmeticCore.V.Vojta

namespace IntegralApproximationReduction

private theorem aeval_map_algHom {σ R A B : Type} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (x : σ → A) (p : MvPolynomial σ R) :
    aeval (fun l => f (x l)) p = f (aeval x p) := by
  rw [← AlgHom.comp_apply, comp_aeval]

private theorem aeval_int_map_ringHom {σ A B : Type} [CommRing A] [CommRing B] (g : A →+* B) (w : σ → A)
    (q : MvPolynomial σ ℤ) : aeval (fun l => g (w l)) q = g (aeval w q) :=
  aeval_map_algHom g.toIntAlgHom w q

theorem exists_integral_translate_of_cover (S : ProductCompatibility) {Ω : Type} [Field Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] (P : S.G.RationalPoint2 Ω) (ξ : Fin (S.r + 1) → Ω) (hP : P.Has2 ξ)
    (O : ValuationSubring Ω) (hE : ∀ c, algebraMap S.E Ω c ∈ O) (hξ : HasIntegralChartWithEmptyBoundary S.ω.Λ O ξ) {N : ℕ}
    (s : Fin N → S.G.RationalPoint2 S.E) (chartIndex4 : Fin (S.r + 1)) (q : MvPolynomial (Fin (S.r + 1)) ℤ)
    (hcov : ∀ (M : Type) [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] (X : S.G.RationalPoint2 M),
      ∃ j, ∀ τ, ∃ x, (X - S.const M (S.act2 τ (s j))).Has2 x ∧ x chartIndex4 = 1 ∧ aeval x q ≠ 0) :
    ∃ j, ∀ τ, ∃ x, (P - S.const Ω (S.act2 τ (s j))).Has2 x ∧ x chartIndex4 = 1 ∧ aeval x q ≠ 0 ∧ (∀ l, x l ∈ O) ∧
      (aeval x q)⁻¹ ∈ O := by
  classical
  let f : S.E →+* O := (algebraMap S.E Ω).codRestrict O hE
  let π : O →+* IsLocalRing.ResidueField O := IsLocalRing.residue O
  letI : Algebra S.k O := (f.comp (algebraMap S.k S.E)).toAlgebra
  letI : Algebra S.E (IsLocalRing.ResidueField O) := (π.comp f).toAlgebra
  letI : Algebra S.k (IsLocalRing.ResidueField O) := ((π.comp f).comp (algebraMap S.k S.E)).toAlgebra
  haveI : IsScalarTower S.k S.E (IsLocalRing.ResidueField O) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let i : O →ₐ[S.k] Ω :=
    { O.subtype with commutes' := fun c => (IsScalarTower.algebraMap_apply S.k S.E Ω c).symm }
  let φ : O →ₐ[S.k] IsLocalRing.ResidueField O := { π with commutes' := fun _ => rfl }
  obtain ⟨o, hLambdaEmpty, hXiBase, hXiBall⟩ := hξ
  let a : Fin (S.r + 1) → O := fun l => ⟨ξ l / ξ o, hXiBall l⟩
  have hPa : P.Has2 fun l => i (a l) := by
    have h := hP.smul (inv_ne_zero hXiBase)
    have he : (fun l => i (a l)) = (ξ o)⁻¹ • ξ := funext fun l => by
      show ξ l / ξ o = (ξ o)⁻¹ * ξ l
      rw [div_eq_inv_mul]
    rw [he]
    exact h
  have hao : a o = 1 := Subtype.ext (div_self hXiBase)
  obtain ⟨X, hX⟩ : ∃ X : S.G.RationalPoint2 (IsLocalRing.ResidueField O), X.Has2 fun l => φ (a l) := by
    refine importedLogForms.RationalPoint2.exists_point_of_equations S.homogeneous (fun t => ?_) ⟨o, hLambdaEmpty, by show φ (a o) ≠ 0; rw [hao, map_one]; exact one_ne_zero⟩
    have h0 := hPa.satisfies_equations S.homogeneous t
    rw [aeval_map_algHom i a] at h0
    rw [aeval_map_algHom φ a, (map_eq_zero_iff i Subtype.val_injective).1 h0, map_zero]
  obtain ⟨j, hj⟩ := hcov (IsLocalRing.ResidueField O) X
  refine ⟨j, fun τ => ?_⟩
  obtain ⟨x', hx', hXOne2, hMapScale⟩ := hj τ
  obtain ⟨o', y, -, hy⟩ := importedLogForms.RationalPoint2.exists_normalized_rep S.homogeneous (S.act2 τ (s j))
  have hyImage : (S.const Ω (S.act2 τ (s j))).Has2 fun l => i (f (y l)) :=
    S.G.map_has_coords S.homogeneous (IsScalarTower.toAlgHom S.k S.E Ω) hy
  have hyAux4 : (S.const (IsLocalRing.ResidueField O) (S.act2 τ (s j))).Has2 fun l => φ (f (y l)) :=
    S.G.map_has_coords S.homogeneous (IsScalarTower.toAlgHom S.k S.E (IsLocalRing.ResidueField O)) hy
  obtain ⟨z, hInDomain, hzM⟩ := S.G.exists_common_sub_coords i Subtype.val_injective φ a (fun l => f (y l)) hPa hyImage hX hyAux4
  obtain ⟨u, hu, hzu⟩ := hx'.exists_finite_approx_smul hzM
  have hz4 : ∀ l, π (z l) = u * x' l := fun l => congrFun hzu l
  have hzEq : π (z chartIndex4) = u := by rw [hz4, hXOne2, mul_one]
  obtain ⟨b, hb⟩ : ∃ b : O, z chartIndex4 * b = 1 :=
    ((IsLocalRing.residue_ne_zero_iff_isUnit _).1 (by rw [hzEq]; exact hu)).exists_right_inv
  have hbAux8 : (b : Ω) ≠ 0 := right_ne_zero_of_mul_eq_one (congrArg Subtype.val hb)
  have hπ : ∀ l, π (z l * b) = x' l := fun l => by
    have h1 : u * π b = 1 := by rw [← hzEq, ← map_mul, hb, map_one]
    rw [map_mul, hz4]
    linear_combination x' l * h1
  obtain ⟨c, hc⟩ : ∃ c : O, aeval (fun l => z l * b) q * c = 1 := by
    refine ((IsLocalRing.residue_ne_zero_iff_isUnit _).1 ?_).exists_right_inv
    rw [← aeval_int_map_ringHom π]
    simp only [hπ]
    exact hMapScale
  have hCAux8 : ((aeval (fun l => z l * b) q : O) : Ω) * (c : Ω) = 1 := congrArg Subtype.val hc
  have hx : aeval (fun l => i (z l * b)) q = ((aeval (fun l => z l * b) q : O) : Ω) :=
    aeval_int_map_ringHom (algebraMap O Ω) _ q
  refine ⟨fun l => i (z l * b), ?_, ?_, ?_, fun l => (z l * b).2, ?_⟩
  · have h := hInDomain.smul hbAux8
    have he : (fun l => i (z l * b)) = (b : Ω) • fun l => i (z l) := funext fun l => by
      show (z l : Ω) * b = (b : Ω) * z l
      ring
    rw [he]
    exact h
  · show ((z chartIndex4 * b : O) : Ω) = 1
    rw [hb]
    rfl
  · rw [hx]
    exact left_ne_zero_of_mul_eq_one hCAux8
  · rw [hx, inv_eq_of_mul_eq_one_right hCAux8]
    exact c.2

end IntegralApproximationReduction

end ArithmeticResults.LogCotangent2
