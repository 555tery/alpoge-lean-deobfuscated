/- Reading edition
Defines differential data with poles and charts, derivative vectors of regular functions,
morphisms pushing forms forward, gradings, form data with determinant minors, and Jacobian
coordinate systems.
-/

module
public import P.AbelianHeights.T.TwistedPDerivations

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.SlotRelation

structure DifferentialReductionData (g n n' : ℕ) (ι B S R K : Type) [CommRing B] [CommRing S] [CommRing R]
    [CommRing K] [Algebra B S] [Algebra R K] where
  base : B →+* R
  red : S →+* K
  hCompat37 : ∀ b, red (algebraMap B S b) = algebraMap R K (base b)
  injective : Function.Injective (algebraMap R K)
  adjoinEqTop : Algebra.adjoin R (Set.range red) = ⊤
  lt : n < n'
  baseAlg : ι → Subalgebra B S
  chart2 : ι → Subalgebra R K
  overlap : ι → ι → Subalgebra R K
  pole : ι → K
  origin : ι
  hPoleMem : ∀ c, pole c ∈ chart2 c
  origin_eq : pole origin = 1
  good_of_mem : ∀ c, ∀ v ∈ baseAlg c, red v ∈ chart2 c
  chart_le_overlap_left : ∀ c c', chart2 c ≤ overlap c c'
  chart_le_overlap_right : ∀ c c', chart2 c' ≤ overlap c c'
  exists_unit : ∀ c v, ∃ τ ∈ baseAlg c, IsUnit τ ∧ τ * v ∈ baseAlg c
  exists_overlap_multiplier : ∀ c c', ∀ v ∈ baseAlg c, ∃ τ ∈ baseAlg c', τ * v ∈ baseAlg c' ∧
    ∃ θ ∈ overlap c c', θ * red τ = 1
  smooth : ∀ c, Algebra.FormallySmooth B (baseAlg c)
  baseDeriv : Fin g → Derivation B S S
  field : Fin g → Derivation R K K
  field_red : ∀ a v, field a (red v) = red (baseDeriv a v)
  field_mem_chart : ∀ a c, ∀ z ∈ chart2 c, field a z ∈ chart2 c
  coframe : Fin g → Ω[S⁄B]
  expand : ∀ v, KaehlerDifferential.D B S v = ∑ a, baseDeriv a v • coframe a
  dual : ∀ c a, ∃ (m : ℕ) (u v : Fin m → S), (∀ i, u i ∈ baseAlg c ∧ v i ∈ baseAlg c) ∧
    ∀ b, ∑ i, u i * baseDeriv b (v i) = if a = b then 1 else 0
  cech : ∀ h : ι → K, (∀ c c', h c - h c' ∈ overlap c c') →
    ∃ z : K, ∀ c, pole c ^ n * (h c - z) ∈ chart2 c

namespace DifferentialReductionData

variable {g n n' : ℕ} {ι B S R K B' S' R' K' : Type} [CommRing B] [CommRing S] [CommRing R]
  [CommRing K] [Algebra B S] [Algebra R K] [CommRing B'] [CommRing S'] [CommRing R']
  [CommRing K'] [Algebra B' S'] [Algebra R' K']

def poleBoundedSubmodule2 (𝒟 : DifferentialReductionData g n n' ι B S R K) (m : ℕ) : Submodule R K where
  carrier := {z | ∀ c, 𝒟.pole c ^ m * z ∈ 𝒟.chart2 c}
  add_mem' ha hb c := by rw [mul_add]; exact add_mem (ha c) (hb c)
  zero_mem' c := by rw [mul_zero]; exact zero_mem _
  smul_mem' r z hz c := by rw [mul_smul_comm]; exact (𝒟.chart2 c).smul_mem (hz c) r

def forms2 (𝒟 : DifferentialReductionData g n n' ι B S R K) : Submodule R (Fin g → K) :=
  Submodule.pi Set.univ fun _ => 𝒟.poleBoundedSubmodule2 n'

theorem pole_mul_field_mem (𝒟 : DifferentialReductionData g n n' ι B S R K) (a : Fin g) (c : ι) {z : K}
    (hz : 𝒟.pole c ^ n * z ∈ 𝒟.chart2 c) : 𝒟.pole c ^ n' * 𝒟.field a z ∈ 𝒟.chart2 c := by
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt 𝒟.lt
  have key : 𝒟.pole c ^ n' * 𝒟.field a z = 𝒟.pole c ^ j * (𝒟.pole c * 𝒟.field a (𝒟.pole c ^ n * z)
      - n * (𝒟.pole c ^ n * z) * 𝒟.field a (𝒟.pole c)) := by
    subst hj
    rcases n with _ | n <;> simp [Derivation.leibniz_pow] <;> ring
  rw [key]
  exact mul_mem (pow_mem (𝒟.hPoleMem c) j) (sub_mem
    (mul_mem (𝒟.hPoleMem c) (𝒟.field_mem_chart a c _ hz))
    (mul_mem (mul_mem (natCast_mem _ n) hz) (𝒟.field_mem_chart a c _ (𝒟.hPoleMem c))))

def derivVector (𝒟 : DifferentialReductionData g n n' ι B S R K) : 𝒟.poleBoundedSubmodule2 n →ₗ[R] 𝒟.forms2 where
  toFun z := ⟨fun a => 𝒟.field a z, fun a _ c => 𝒟.pole_mul_field_mem a c (z.2 c)⟩
  map_add' z w := by ext a; simp
  map_smul' r z := by ext a; simp

structure IsCompatiblePDerivationLift (p : ℕ) (𝒟 : DifferentialReductionData g n n' ι B S R K) (ε : R) (δ : B → R) (δ' : S → K) :
    Prop where
  isLift : IsPDerivation p 𝒟.red (algebraMap R K ε) δ'
  map_algebraMap : ∀ b, δ' (algebraMap B S b) = algebraMap R K (δ b)
  poleBound : ∀ c, ∀ v ∈ 𝒟.baseAlg c, 𝒟.pole c ^ n * δ' v ∈ 𝒟.chart2 c

def FrobeniusFrameCondition (p : ℕ) (𝒟 : DifferentialReductionData g n n' ι B S R K) (ε : R) (δ : B → R) (ϖ : Fin g → 𝒟.forms2) :
    Prop :=
  ∃ δ' : S → K, 𝒟.IsCompatiblePDerivationLift p ε δ δ' ∧ ∀ v b,
    algebraMap R K ε * 𝒟.red v ^ (p - 1) * 𝒟.field b (𝒟.red v) + 𝒟.field b (δ' v) =
      ∑ a, 𝒟.field a (𝒟.red v) ^ p * (ϖ a : Fin g → K) b

structure Morphism2 (𝒟 : DifferentialReductionData g n n' ι B S R K) (TargetDatum : DifferentialReductionData g n n' ι B' S' R' K') where
  onBase2 : R →+* R'
  onFun : K →+* K'
  matrix : Matrix (Fin g) (Fin g) R'
  mapAlgebraMap : ∀ r, onFun (algebraMap R K r) = algebraMap R' K' (onBase2 r)
  mapMem2 : ∀ c, ∀ z ∈ 𝒟.chart2 c, onFun z ∈ TargetDatum.chart2 c
  mapInv : ∀ c, onFun (𝒟.pole c) = TargetDatum.pole c
  mapScalar : ∀ b z, TargetDatum.field b (onFun z) = ∑ a, matrix b a • onFun (𝒟.field a z)

structure LiftedMorphism (𝒟 : DifferentialReductionData g n n' ι B S R K) (TargetDatum : DifferentialReductionData g n n' ι B' S' R' K')
    extends 𝒟.Morphism2 TargetDatum where
  onBase : B →+* B'
  onRing : S →+* S'
  onRingAlgebraMap : ∀ b, onRing (algebraMap B S b) = algebraMap B' S' (onBase b)
  redOnRing : ∀ v, TargetDatum.red (onRing v) = onFun (𝒟.red v)
  onRingMem : ∀ c, ∀ v ∈ 𝒟.baseAlg c, onRing v ∈ TargetDatum.baseAlg c

def Morphism2.refl2 (𝒟 : DifferentialReductionData g n n' ι B S R K) : 𝒟.Morphism2 𝒟 where
  onBase2 := .id _
  onFun := .id _
  matrix := 1
  mapAlgebraMap _ := rfl
  mapMem2 _ _ h := h
  mapInv _ := rfl
  mapScalar b z := by simp [Matrix.one_apply]

structure Grading3 (𝒟 : DifferentialReductionData g n n' ι B S R K) where
  baseDegree : ℤ → Set B
  degree : ℤ → Set S
  algebraMap_mem : ∀ d, ∀ b ∈ baseDegree d, algebraMap B S b ∈ degree d
  closure_eq_top : AddSubgroup.closure (⋃ d, baseDegree d) = ⊤
  span_eq_top2 : AddSubgroup.closure (⋃ d, degree d) = ⊤
  chartGenerated : ∀ c, ∀ v ∈ 𝒟.baseAlg c,
    v ∈ AddSubgroup.closure ((⋃ d, degree d) ∩ 𝒟.baseAlg c)
  twist : ∀ (V : Type) [CommRing V] (ξ : S →+* V) (τ : Vˣ),
    ∃ compositeMap : S →+* V, ∀ d, ∀ v ∈ degree d, compositeMap v = (τ ^ d : Vˣ) * ξ v

variable {𝒟 : DifferentialReductionData g n n' ι B S R K} {TargetDatum : DifferentialReductionData g n n' ι B' S' R' K'}

theorem Morphism2.onFun_mem_regularFunctions (φ : 𝒟.Morphism2 TargetDatum) {m : ℕ} {z : K}
    (hz : z ∈ 𝒟.poleBoundedSubmodule2 m) : φ.onFun z ∈ TargetDatum.poleBoundedSubmodule2 m := fun c => by
  rw [← φ.mapInv, ← map_pow, ← map_mul]; exact φ.mapMem2 c _ (hz c)

def Morphism2.push (φ : 𝒟.Morphism2 TargetDatum) (ω : 𝒟.forms2) : TargetDatum.forms2 :=
  ⟨fun b => ∑ a, φ.matrix b a • φ.onFun ((ω : Fin g → K) a), fun _ _ =>
    Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (φ.onFun_mem_regularFunctions (ω.2 a trivial))⟩

@[simp] theorem Morphism2.push_refl (ω : 𝒟.forms2) : (Morphism2.refl2 𝒟).push ω = ω := by
  ext b; simp [Morphism2.push, Morphism2.refl2, Matrix.one_apply]

theorem Morphism2.push_derivVector (φ : 𝒟.Morphism2 TargetDatum) (z : 𝒟.poleBoundedSubmodule2 n) :
    φ.push (𝒟.derivVector z) = TargetDatum.derivVector ⟨φ.onFun z, φ.onFun_mem_regularFunctions z.2⟩ := by
  ext b; exact (φ.mapScalar b z).symm

def Morphism2.FrobeniusFrameCondition (p : ℕ) (φ : 𝒟.Morphism2 TargetDatum) (ε' : R') (δ' : B → R')
    (basePoint10 : Fin g → TargetDatum.forms2) : Prop :=
  ∃ η : S → K', IsPDerivation p (φ.onFun.comp 𝒟.red) (algebraMap R' K' ε') η ∧
    (∀ b, η (algebraMap B S b) = algebraMap R' K' (δ' b)) ∧
    (∀ c, ∀ v ∈ 𝒟.baseAlg c, TargetDatum.pole c ^ n * η v ∈ TargetDatum.chart2 c) ∧
    ∀ v b, algebraMap R' K' ε' * φ.onFun (𝒟.red v) ^ (p - 1) * TargetDatum.field b (φ.onFun (𝒟.red v)) +
      TargetDatum.field b (η v) = ∑ a, TargetDatum.field a (φ.onFun (𝒟.red v)) ^ p * (basePoint10 a : Fin g → K') b

theorem FrobeniusFrameCondition.refl2 {p : ℕ} {ε : R} {δ : B → R} {ϖ : Fin g → 𝒟.forms2}
    (h : 𝒟.FrobeniusFrameCondition p ε δ ϖ) : (Morphism2.refl2 𝒟).FrobeniusFrameCondition p ε δ ϖ :=
  let ⟨η, hη, e⟩ := h
  ⟨η, hη.isLift, hη.map_algebraMap, hη.poleBound, e⟩

theorem FrobeniusFrameCondition.comap2 {p : ℕ} {ε' : R'} {δ' : B' → R'} {basePoint10 : Fin g → TargetDatum.forms2}
    (h : TargetDatum.FrobeniusFrameCondition p ε' δ' basePoint10) (φ : 𝒟.LiftedMorphism TargetDatum) :
    φ.toMorphism2.FrobeniusFrameCondition p ε' (fun b => δ' (φ.onBase b)) basePoint10 := by
  obtain ⟨η, hη, e⟩ := h
  refine ⟨fun v => η (φ.onRing v), ?_, fun b => ?_,
    fun c v hVMem => hη.poleBound c _ (φ.onRingMem c v hVMem), fun v b => ?_⟩
  · have := hη.isLift.comp φ.onRing
    rwa [show TargetDatum.red.comp φ.onRing = φ.onFun.comp 𝒟.red from RingHom.ext φ.redOnRing] at this
  · simp only [φ.onRingAlgebraMap, hη.map_algebraMap]
  · simpa only [φ.redOnRing] using e (φ.onRing v) b

theorem LiftedMorphism.base_onBase (φ : 𝒟.LiftedMorphism TargetDatum) (b : B) :
    TargetDatum.base (φ.onBase b) = φ.onBase2 (𝒟.base b) :=
  TargetDatum.injective <| by
    rw [← TargetDatum.hCompat37, ← φ.onRingAlgebraMap, φ.redOnRing, 𝒟.hCompat37,
      φ.mapAlgebraMap]

structure FormData (𝒟 : DifferentialReductionData g n n' ι B S R K) (J L : Type) where
  func : J → 𝒟.poleBoundedSubmodule2 n
  form : L → 𝒟.forms2 →ₗ[R] R

namespace FormData

variable {J L σ A : Type} [CommRing A] {r : ℕ} (μ : 𝒟.FormData J L)

def evalForm2 (y : R →+* A) (ω : 𝒟.forms2) : L → A := fun l => y (μ.form l ω)

def formDeterminant (y : R →+* A) (β : Fin r → J) (γ : Fin g ⊕ Fin r → L) (u : Fin g → L → A) : A :=
  (Matrix.of fun i j : Fin g ⊕ Fin r =>
    Sum.elim u (fun b => μ.evalForm2 y (𝒟.derivVector (μ.func (β b)))) j (γ i)).det

noncomputable def polynomial [Fintype σ] (β : Fin r → J) (γ : Fin g ⊕ Fin r → L)
    (basePoint9 : Fin g → 𝒟.forms2) (ϖ : σ → Fin g → 𝒟.forms2) : MvPolynomial σ R :=
  μ.formDeterminant MvPolynomial.C β γ fun a => μ.evalForm2 MvPolynomial.C (basePoint9 a) +
    ∑ s, (MvPolynomial.X s : MvPolynomial σ R) • μ.evalForm2 MvPolynomial.C (ϖ s a)

def HasDualBasis [Fintype L] : Prop := ∃ ω : L → 𝒟.forms2, ∀ η, η = ∑ l, μ.form l η • ω l

def FormsCompatible (μ' : TargetDatum.FormData J L) (φ : 𝒟.Morphism2 TargetDatum) (u v : R') : Prop :=
  (∀ j, φ.onFun (μ.func j) = u • (μ'.func j : K')) ∧
    ∀ l ω, φ.onBase2 (μ.form l ω) = v * μ'.form l (φ.push ω)

theorem map_coefficientMinor {A' : Type} [CommRing A'] (ψ : A →+* A') (y : R →+* A) (β : Fin r → J)
    (γ : Fin g ⊕ Fin r → L) (u : Fin g → L → A) :
    ψ (μ.formDeterminant y β γ u) = μ.formDeterminant (ψ.comp y) β γ fun a l => ψ (u a l) := by
  rw [formDeterminant, RingHom.map_det]
  congr 1
  ext i j
  cases j <;> rfl

theorem eval_polynomial [Fintype σ] (y : R →+* A) (t : σ → A) (β : Fin r → J)
    (γ : Fin g ⊕ Fin r → L) (basePoint9 : Fin g → 𝒟.forms2) (ϖ : σ → Fin g → 𝒟.forms2) :
    MvPolynomial.eval₂ y t (μ.polynomial β γ basePoint9 ϖ) =
      μ.formDeterminant y β γ fun a => μ.evalForm2 y (basePoint9 a) + ∑ s, t s • μ.evalForm2 y (ϖ s a) := by
  rw [← MvPolynomial.coe_eval₂Hom, polynomial, map_coefficientMinor, MvPolynomial.eval₂Hom_comp_C]
  congr 1
  ext a l
  simp [evalForm2]

end FormData

end DifferentialReductionData

structure JacobianCoordinates (O : Type) {B σ : Type} [CommRing O] [CommRing B] [Algebra O B] [Fintype σ]
    [DecidableEq σ] (f : σ → B) (W : B) where
  part : σ → Derivation O B B
  formCompDer : ∀ i j, part i (f j) = if i = j then W else 0
  expand : ∀ b, W • KaehlerDifferential.D O B b = ∑ i, part i b • KaehlerDifferential.D O B (f i)

namespace JacobianCoordinates

variable {O B R σ : Type} [CommRing O] [CommRing B] [CommRing R] [Algebra O B] [Fintype σ]
  [DecidableEq σ] {f : σ → B} {W : B}

def partialFrobenius (p : ℕ) (F : JacobianCoordinates O f W) (π : B →+* R) (i : σ) (b : B) : R := π (F.part i b) ^ p

def correctedDelta (p : ℕ) (F : JacobianCoordinates O f W) (π : B →+* R) (δ : B → R) (b : B) : R :=
  π W ^ p * δ b - ∑ i, δ (f i) * F.partialFrobenius p π i b

end JacobianCoordinates

def DifferentialReductionData.hasWittPair (p : ℕ) {g n n' : ℕ} {ι B S R K σ : Type} [CommRing B] [CommRing S]
    [CommRing R] [CommRing K] [Algebra B S] [Algebra R K] [Fintype σ] [DecidableEq σ]
    (𝒟 : DifferentialReductionData g n n' ι B S R K) {f : σ → B} {W : B} (F : JacobianCoordinates ℤ f W) (δ : B → R)
    (basePoint9 : Fin g → 𝒟.forms2) (ϖ : σ → Fin g → 𝒟.forms2) : Prop :=
  𝒟.FrobeniusFrameCondition p (𝒟.base W ^ p) (F.correctedDelta p 𝒟.base δ) basePoint9 ∧
    ∀ i, 𝒟.FrobeniusFrameCondition p 0 (F.partialFrobenius p 𝒟.base i) (ϖ i)

end ArithmeticCore.AbelianHeights2.SlotRelation
