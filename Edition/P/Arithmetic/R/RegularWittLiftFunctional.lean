/- Reading edition
Packages regular local Witt lifts and defines a linear functional whose values on
pluricanonical sections are independent of the lifts and admit a parameter change formula.
-/

module
public import P.Arithmetic.R.RegularWittLiftComparisonBounds
public import P.Arithmetic.F.FrobeniusResiduePairingNonvanishing

@[expose] public section

noncomputable section
namespace ArithmeticCore.FrobeniusProjectiveFiltration
open coordinateData.V FunctionFields Polynomial WittTwo
open scoped WithZero Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {k K A α : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (WittTwo p k) A] [CharP K p] [IsAlgClosed k] [hasGraphSizeBound k K]

omit [CharP K p] [IsAlgClosed k] in
structure RegularLiftFamily (M : WittCurveModel p k K A) (E : α → A) where
  lift : Place2 k K → M.Lift
  isRegular : ∀ P, M.IsLocallyBoundedLift E P (lift P)
  liftMemLevel : (fun P => (lift P).secondCoordinate M.coord) ∈ adeleSpace k K

variable {M : WittCurveModel p k K A} {E : α → A}

omit [CharP K p] in
theorem nonempty_of_separating_chart_cover [Finite α] (h : ∀ P : Place2 k K, ∃ φ : M.Lift, M.IsLocallyBoundedLift E P φ) :
    Nonempty (RegularLiftFamily M E) := by
  classical
  obtain ⟨φ₀⟩ := M.liftExists3
  let L : Place2 k K → M.Lift := fun P => if M.IsLocallyBoundedLift E P φ₀ then φ₀ else (h P).choose
  have hL : ∀ P, M.IsLocallyBoundedLift E P (L P) := fun P => by
    by_cases hP : M.IsLocallyBoundedLift E P φ₀
    · simp [L, hP]
    · simpa only [L, hP, ite_false] using (h P).choose_spec
  have hfin : {P : Place2 k K | ¬P.1 ((L P).secondCoordinate M.coord - φ₀.secondCoordinate M.coord) ≤ 1}.Finite := by
    refine (WittCurveModel.finite_nonregular_places (M := M) (E := E) φ₀).subset fun P hP hreg => hP ?_
    simp [L, hreg]
  refine ⟨⟨L, hL, ?_⟩⟩
  convert add_mem (adeles_mem_of_finite_bad hfin) (constant_mem_adeles (φ₀.secondCoordinate M.coord)) using 1
  funext P
  simp

namespace RegularLiftFamily
variable (F : RegularLiftFamily M E)

def liftCoord : Place2 k K → K := fun P => (F.lift P).secondCoordinate M.coord

omit [CharP K p] in
theorem coordinate_values_mem : F.liftCoord ∈ adeleSpace k K := F.liftMemLevel

def liftFunctional (h : K) : k := residueSum k M.base_proof (h • F.liftCoord)

variable (hx : IsSeparatingElement k M.base_proof)
include hx

omit [CharP K p] in
theorem lift_functional_add (h h' : K) : F.liftFunctional (h + h') = F.liftFunctional h + F.liftFunctional h' := by
  unfold liftFunctional
  rw [add_smul, residueSum_add hx (Submodule.smul_mem _ h F.coordinate_values_mem) (Submodule.smul_mem _ h' F.coordinate_values_mem)]

omit [CharP K p] in
theorem lift_functional_smul (c : k) (h : K) : F.liftFunctional (c • h) = c * F.liftFunctional h := by
  unfold liftFunctional
  rw [smul_assoc, residueSum_smul hx (Submodule.smul_mem _ h F.coordinate_values_mem)]

variable (hc : ∀ P : Place2 k K, M.HasLocalDifferentialWitness E P)
include hc

theorem coordinate_values_differential_bound : isFrobeniusCorrection k p M.base_proof F.liftCoord :=
  ⟨F.liftMemLevel, fun P => WittCurveModel.IsLocallyBoundedLift.valuation_differential_expression_le hx (hc P) (F.isRegular P)⟩

theorem lift_functional_independent (F' : RegularLiftFamily M E) {h : K} (hh : h ∈ pluricanonicalSpace k M.base_proof (p + 1)) :
    F.liftFunctional h = F'.liftFunctional h := by
  have hmem : h • F.liftCoord - h • F'.liftCoord ∈ boundedAdeleSpace (differentialDivisor k M.base_proof) := fun P => by
    have h1 : P.1 h ≤ WithZero.exp ((((p + 1 : ℕ) : ℤ) • differentialDivisor k M.base_proof) P) := mem_riemann_roch_iff_valuation_le.1 hh P
    have h2 := WittCurveModel.IsLocallyBoundedLift.scheme_sub_le_sum_pair hx (hc P) (F.isRegular P) (F'.isRegular P)
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← mul_sub, map_mul]
    rw [Valuation.map_sub_swap]
    calc _ ≤ WithZero.exp ((((p + 1 : ℕ) : ℤ) • differentialDivisor k M.base_proof) P) *
          WithZero.exp (-(p * differentialDivisor k M.base_proof P)) := mul_le_mul' h1 h2
      _ = _ := by
        rw [← WithZero.exp_add]
        congr 1
        simp only [Finsupp.smul_apply, smul_eq_mul]
        push_cast
        ring
  unfold liftFunctional
  rw [← sub_eq_zero,
    ← residueSum_sub hx (Submodule.smul_mem _ h F.coordinate_values_mem) (Submodule.smul_mem _ h F'.coordinate_values_mem),
    residueSum_of_mem_divisorSpace hx hmem]

theorem lift_functional_change_parameter {h : K} (hh : h ∈ pluricanonicalSpace k M.base_proof (p + 1)) {u : A} (hu : IsSeparatingElement k (M.red u))
    {ψ : Place2 k K → M.Lift} (hψ : ∀ P, M.IsLocallyBoundedLift E P (ψ P)) (hfin : {P | (ψ P).secondCoordinate u ≠ 0}.Finite) :
    F.liftFunctional h =
      residueSum k (M.red u) ((h / derivativeWrt k M.base_proof (M.red u) ^ (p + 1)) • fun P => (ψ P).secondCoordinate u) := by
  have hu' : derivativeWrt k M.base_proof (M.red u) ≠ 0 := (isSeparating_iff_derivative_ne_zero hx).1 hu
  have hd : derivativeWrt k M.base_proof M.base_proof = 1 := derivative_self hx
  obtain ⟨evalHom2, hKer4⟩ := M.exists_lift_second_coord_zero hu'
  have key : ∀ P, (ψ P).secondCoordinate u =
      derivativeWrt k M.base_proof (M.red u) ^ p * ((ψ P).secondCoordinate M.coord - evalHom2.secondCoordinate M.coord) := fun P => by
    have := M.second_coord_sub_eq_coord_factor hd evalHom2 (ψ P) u
    rwa [hKer4, sub_zero] at this
  have hFinite : {P : Place2 k K | ¬P.1 ((ψ P).secondCoordinate M.coord - evalHom2.secondCoordinate M.coord) ≤ 1}.Finite := by
    refine hfin.subset fun P hP h0 => hP ?_
    rw [key P, mul_eq_zero] at h0
    simp [h0.resolve_left (pow_ne_zero _ hu')]
  let G : RegularLiftFamily M E := ⟨ψ, hψ, by
    convert add_mem (adeles_mem_of_finite_bad hFinite) (constant_mem_adeles (evalHom2.secondCoordinate M.coord)) using 1
    funext P
    simp⟩
  rw [F.lift_functional_independent hx hc G hh, residueSum_change_parameter hx hu]
  have hFun : derivativeWrt k M.base_proof (M.red u) • (h / derivativeWrt k M.base_proof (M.red u) ^ (p + 1)) •
      (fun P => (ψ P).secondCoordinate u) = h • G.liftCoord - fun _ => h * evalHom2.secondCoordinate M.coord := by
    funext P
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, key P, liftCoord, G]
    field_simp
    ring
  rw [hFun, residueSum_sub hx (Submodule.smul_mem _ h G.coordinate_values_mem) (constant_mem_adeles _), residueSum_const hx, sub_zero]
  rfl

end RegularLiftFamily
end ArithmeticCore.FrobeniusProjectiveFiltration
