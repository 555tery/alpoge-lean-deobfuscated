/- Reading edition
Compare the public definitions with their counterparts in the proof library for Vojta
Conjecture.
-/

import Statements.VojtaConjecture
import P.Arithmetic.E.EffectiveHeightInequalityAssembly

noncomputable section

set_option smartUnfolding false in
theorem VojtaStatementTransport.tower_eq : @VojtaConjecture.AbcStatement.tower = @StatementData.expTower := rfl

theorem VojtaStatementTransport.five_exponentials_eq_atlas_bound : @VojtaConjecture.Arithmetic.VojtaInequality.SharpForm.fiveExponentials = @ArithmeticCore.V.AtlasAssembly.atlasSmallPointTowerBound := by
  funext b
  unfold VojtaConjecture.Arithmetic.VojtaInequality.SharpForm.fiveExponentials ArithmeticCore.V.AtlasAssembly.atlasSmallPointTowerBound
  rw [VojtaStatementTransport.tower_eq]

theorem VojtaStatementTransport.three_fold_eq_atlas_place_bound : @VojtaConjecture.Arithmetic.VojtaInequality.SharpForm.threeFold = @ArithmeticCore.V.AtlasAssembly.atlasPlaceTowerBound := by
  funext b j
  unfold VojtaConjecture.Arithmetic.VojtaInequality.SharpForm.threeFold ArithmeticCore.V.AtlasAssembly.atlasPlaceTowerBound
  rw [VojtaStatementTransport.tower_eq]

set_option smartUnfolding false in
theorem VojtaStatementTransport.definitions_eq :
    @_root_.VojtaConjecture.Arithmetic.VojtaInequality.EffectiveForm.Bounded = @_root_.ArithmeticCore.V.Vojta.Bounded2 ∧
    @_root_.VojtaConjecture.Arithmetic.VojtaInequality.EffectiveForm.Exceptional = @_root_.ArithmeticCore.V.Vojta.Exceptional2 ∧
    @_root_.VojtaConjecture.Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize = @_root_.ArithmeticCore.V.Vojta.AlgOfSize2 ∧
    @_root_.VojtaConjecture.Arithmetic.VojtaInequality.EffectiveForm.generatedField = @_root_.ArithmeticCore.V.Vojta.gen ∧
    @_root_.VojtaConjecture.Arithmetic.VojtaInequality.SchemeSetting.IsRegularAt.{0} = @_root_.ArithmeticCore.V.SchemeSetting2.IsRegularAt2.{0} ∧
    @_root_.VojtaConjecture.Arithmetic.CompleteVarieties.Place = @_root_.ArithmeticCore.Complete2.IndexSet ∧
    @_root_.VojtaConjecture.Arithmetic.CompleteVarieties.Place.norm = @_root_.ArithmeticCore.Complete2.IndexSet.norm ∧
    @_root_.VojtaConjecture.Arithmetic.CompleteVarieties.Place.logNorm = @_root_.ArithmeticCore.Complete2.IndexSet.logNorm2 ∧
    @_root_.VojtaConjecture.Arithmetic.CompleteVarieties.Place.bound = @_root_.ArithmeticCore.Complete2.IndexSet.bound ∧
    @_root_.VojtaConjecture.Arithmetic.CompleteVarieties.Place.LiesOver = @_root_.ArithmeticCore.Complete2.IndexSet.IsCompatibleOver ∧
    @_root_.VojtaConjecture.Arithmetic.CompleteVarieties.IsPartOfParameters = @_root_.ArithmeticCore.Complete2.IsCotangentIndependent ∧
    @_root_.VojtaConjecture.Arithmetic.CompleteVarieties.HasNormalCrossings = @_root_.ArithmeticCore.Complete2.IsNormalCrossing ∧
    @_root_.VojtaConjecture.Arithmetic.CompleteVarieties.factorial = @_root_.ArithmeticCore.Complete2.factorialPNat ∧
    @_root_.VojtaConjecture.Arithmetic.TowerBounds.weilTerm = @_root_.ArithmeticCore.VarietyHeights.vojtaWeilErrorTerm ∧
    @_root_.VojtaConjecture.Arithmetic.TowerBounds.logRoot = @_root_.ArithmeticCore.VarietyHeights.logDiscPerDegree :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

namespace VojtaStatementTransport.Backward

variable {k : Type} [Field k]

@[reducible] def var (V : _root_.VojtaConjecture.Arithmetic.CompleteVarieties.Variety k) : _root_.ArithmeticCore.Complete2.Variety2 k :=
  @_root_.ArithmeticCore.Complete2.Variety2.mk k _ V.X V.toBase V.isIntegral V.isProper V.dim V.smooth V.algebra V.algebraMap_eq

variable {V : _root_.VojtaConjecture.Arithmetic.CompleteVarieties.Variety k}

def pt {F : Type} [Field F] [Algebra k F] (P : V.Point F) : (var V).RationalPoint2 F := ⟨P.pt, P.eval, P.isLocalHom, P.eval_const⟩

def restoreVojtaPoint {F : Type} [Field F] [Algebra k F] (P : (var V).RationalPoint2 F) : V.Point F := ⟨P.pt, P.eval, P.isLocalHom, P.eval_const⟩

def transportVojtaDivisor (D : V.Divisor) : (var V).Divisor2 := ⟨D.eqn, D.locally⟩

def transportVojtaLocalHeight (l : V.LocalHeight) : (var V).LocalHeight2 := fun F _ _ _ P w => l F (restoreVojtaPoint P) w

def transportVojtaAtlas [NumberField k] {q s : ℕ} (𝒜 : V.Atlas q s) : (var V).Atlas2 q s :=
  ⟨𝒜.U, 𝒜.t, 𝒜.base, 𝒜.covers, 𝒜.coordinates, 𝒜.ne_zero, 𝒜.generates, 𝒜.independent⟩

def lta [NumberField k] {q s : ℕ} (𝒜 : (var V).Atlas2 q s) : V.Atlas q s :=
  ⟨𝒜.U, 𝒜.t, 𝒜.base, 𝒜.covers, 𝒜.embedCoordVars, 𝒜.ne_zero, 𝒜.adjoinTop, 𝒜.independent⟩

def transportTowerData [NumberField k] {K D A : V.Divisor} {g : ℕ} (Δ : _root_.VojtaConjecture.Arithmetic.TowerBounds.Data K D A g) :
    _root_.ArithmeticCore.VarietyHeights.VojtaTowerData (transportVojtaDivisor K) (transportVojtaDivisor D) (transportVojtaDivisor A) g :=
  ⟨Δ.q, Δ.s, transportVojtaAtlas Δ.atlas, Δ.φ, Δ.κ, Δ.h, Δ.a, Δ.m, Δ.σ, Δ.nonempty, Δ.size, Δ.form, Δ.equations, Δ.sections⟩

def restoreTowerData [NumberField k] {K D A : V.Divisor} {g : ℕ} (Δ : _root_.ArithmeticCore.VarietyHeights.VojtaTowerData (transportVojtaDivisor K) (transportVojtaDivisor D) (transportVojtaDivisor A) g) :
    _root_.VojtaConjecture.Arithmetic.TowerBounds.Data K D A g :=
  ⟨Δ.q, Δ.s, lta Δ.atlas, Δ.φ, Δ.κ, Δ.h, Δ.a, Δ.m, Δ.σ, Δ.nonempty, Δ.size, Δ.form, Δ.equations, Δ.sections⟩

theorem transport_weil_function {D : V.Divisor} {l : V.LocalHeight} (h : D.IsWeilFunction l) : (transportVojtaDivisor D).IsWeilFunction2 (transportVojtaLocalHeight l) := by
  intro x
  obtain ⟨U, f, s, t, h1, h2, h3, h4⟩ := h x
  refine ⟨U, f, s, t, h1, h2, h3, fun N => ?_⟩
  obtain ⟨N', h5⟩ := h4 N
  exact ⟨N', fun F _ _ _ P w => h5 F (restoreVojtaPoint P) w⟩

theorem transport_modulus [NumberField k] {K D A : V.Divisor} {g : ℕ} {Δ : _root_.VojtaConjecture.Arithmetic.TowerBounds.Data K D A g} {e : ℕ} {ε : ℝ}
    {lK lD lA : V.LocalHeight} {N : ℕ+}
    (h : Δ.IsModulus e ε lK lD lA N) : (transportTowerData Δ).IsVojtaModulus e ε (transportVojtaLocalHeight lK) (transportVojtaLocalHeight lD) (transportVojtaLocalHeight lA) N :=
  ⟨fun F _ _ _ P w i => h.1 F (restoreVojtaPoint P) w i, fun F _ _ _ P w i => h.2.1 F (restoreVojtaPoint P) w i,
    fun F _ _ _ P w i => h.2.2.1 F (restoreVojtaPoint P) w i, fun he F _ _ _ P hP => h.2.2.2 he F (restoreVojtaPoint P) hP⟩

theorem modOf [NumberField k] {K D A : V.Divisor} {g : ℕ} {Δ : _root_.VojtaConjecture.Arithmetic.TowerBounds.Data K D A g} {e : ℕ} {ε : ℝ}
    {lK lD lA : V.LocalHeight} {N : ℕ+}
    (h : (transportTowerData Δ).IsVojtaModulus e ε (transportVojtaLocalHeight lK) (transportVojtaLocalHeight lD) (transportVojtaLocalHeight lA) N) : Δ.IsModulus e ε lK lD lA N :=
  ⟨fun F _ _ _ P w i => h.1 F (pt P) w i, fun F _ _ _ P w i => h.2.1 F (pt P) w i,
    fun F _ _ _ P w i => h.2.2.1 F (pt P) w i, fun he F _ _ _ P hP => h.2.2.2 he F (pt P) hP⟩

theorem transport_explicit_vojta {G : ℕ → ℕ} {T : ℕ → ℕ → ℕ} (H : _root_.ArithmeticCore.VarietyHeights.effectiveHeightStatement G T) :
    _root_.VojtaConjecture.Arithmetic.TowerBounds.VojtaExplicitWith G T := by
  intro k _ _ V K D A hK hD hA
  obtain ⟨⟨g₀, ⟨resultant4⟩⟩, h⟩ := H k (var V) (transportVojtaDivisor K) (transportVojtaDivisor D) (transportVojtaDivisor A) hK hD hA
  refine ⟨⟨g₀, ⟨restoreTowerData resultant4⟩⟩, fun g Δ => ⟨(h g (transportTowerData Δ)).1, fun ε hε lK lD lA => ?_⟩⟩
  obtain ⟨h1, h2⟩ := (h g (transportTowerData Δ)).2 ε hε (transportVojtaLocalHeight lK) (transportVojtaLocalHeight lD) (transportVojtaLocalHeight lA)
  refine ⟨fun a b c => ?_, fun N hN S F _ _ _ P B hP => h2 N (transport_modulus hN) S F (pt P) B hP⟩
  obtain ⟨N, hN⟩ := h1 (transport_weil_function a) (transport_weil_function b) (transport_weil_function c)
  exact ⟨N, modOf hN⟩

theorem both (H : _root_.ArithmeticCore.VarietyHeights.uniformHeightStatement) : _root_.VojtaConjecture.Arithmetic.TowerBounds.VojtaBothDegrees := by
  intro k _ _ V K D A hK hD hA ε hε
  obtain ⟨h1, Z, B, hOneLeZ2, topGram, h2⟩ := H k (var V) (transportVojtaDivisor K) (transportVojtaDivisor D) (transportVojtaDivisor A) hK hD hA ε hε
  refine ⟨fun r => ?_, Z, B, hOneLeZ2, topGram, fun S lK lD lA a b c => ?_⟩
  · obtain ⟨Y, one_le_y, y2, h3⟩ := h1 r
    refine ⟨Y, one_le_y, y2, fun S lK lD lA a b c => ?_⟩
    obtain ⟨C, h4⟩ := h3 S (transportVojtaLocalHeight lK) (transportVojtaLocalHeight lD) (transportVojtaLocalHeight lA) (transport_weil_function a) (transport_weil_function b) (transport_weil_function c)
    exact ⟨C, fun F _ _ _ hr P hP => h4 F hr (pt P) hP⟩
  · obtain ⟨C, h4⟩ := h2 S (transportVojtaLocalHeight lK) (transportVojtaLocalHeight lD) (transportVojtaLocalHeight lA) (transport_weil_function a) (transport_weil_function b) (transport_weil_function c)
    exact ⟨C, fun F _ _ _ P hP => h4 F (pt P) hP⟩

end VojtaStatementTransport.Backward

namespace VojtaStatementTransport.Forward

variable {k : Type} [Field k]

@[reducible] def var (V : _root_.ArithmeticCore.Complete2.Variety2 k) : _root_.VojtaConjecture.Arithmetic.CompleteVarieties.Variety k :=
  @_root_.VojtaConjecture.Arithmetic.CompleteVarieties.Variety.mk k _ V.X V.toBase V.isIntegral V.isProper V.dim V.smooth V.algebra V.algebraMap_eq

variable {V : _root_.ArithmeticCore.Complete2.Variety2 k}

def pt {F : Type} [Field F] [Algebra k F] (P : V.RationalPoint2 F) : (var V).Point F := ⟨P.pt, P.eval, P.isLocalHom, P.eval_const⟩

def restoreVojtaPoint {F : Type} [Field F] [Algebra k F] (P : (var V).Point F) : V.RationalPoint2 F := ⟨P.pt, P.eval, P.isLocalHom, P.eval_const⟩

def transportVojtaDivisor (D : V.Divisor2) : (var V).Divisor := ⟨D.eqn, D.locally⟩

def transportVojtaLocalHeight (l : V.LocalHeight2) : (var V).LocalHeight := fun F _ _ _ P w => l F (restoreVojtaPoint P) w

def transportVojtaAtlas [NumberField k] {q s : ℕ} (𝒜 : V.Atlas2 q s) : (var V).Atlas q s :=
  ⟨𝒜.U, 𝒜.t, 𝒜.base, 𝒜.covers, 𝒜.embedCoordVars, 𝒜.ne_zero, 𝒜.adjoinTop, 𝒜.independent⟩

def lta [NumberField k] {q s : ℕ} (𝒜 : (var V).Atlas q s) : V.Atlas2 q s :=
  ⟨𝒜.U, 𝒜.t, 𝒜.base, 𝒜.covers, 𝒜.coordinates, 𝒜.ne_zero, 𝒜.generates, 𝒜.independent⟩

def transportTowerData [NumberField k] {K D A : V.Divisor2} {g : ℕ} (Δ : _root_.ArithmeticCore.VarietyHeights.VojtaTowerData K D A g) :
    _root_.VojtaConjecture.Arithmetic.TowerBounds.Data (transportVojtaDivisor K) (transportVojtaDivisor D) (transportVojtaDivisor A) g :=
  ⟨Δ.q, Δ.s, transportVojtaAtlas Δ.atlas, Δ.φ, Δ.κ, Δ.h, Δ.a, Δ.m, Δ.σ, Δ.nonempty, Δ.size, Δ.form, Δ.equations, Δ.sections⟩

def restoreTowerData [NumberField k] {K D A : V.Divisor2} {g : ℕ} (Δ : _root_.VojtaConjecture.Arithmetic.TowerBounds.Data (transportVojtaDivisor K) (transportVojtaDivisor D) (transportVojtaDivisor A) g) :
    _root_.ArithmeticCore.VarietyHeights.VojtaTowerData K D A g :=
  ⟨Δ.q, Δ.s, lta Δ.atlas, Δ.φ, Δ.κ, Δ.h, Δ.a, Δ.m, Δ.σ, Δ.nonempty, Δ.size, Δ.form, Δ.equations, Δ.sections⟩

theorem transport_weil_function {D : V.Divisor2} {l : V.LocalHeight2} (h : D.IsWeilFunction2 l) : (transportVojtaDivisor D).IsWeilFunction (transportVojtaLocalHeight l) := by
  intro x
  obtain ⟨U, f, s, t, h1, h2, h3, h4⟩ := h x
  refine ⟨U, f, s, t, h1, h2, h3, fun N => ?_⟩
  obtain ⟨N', h5⟩ := h4 N
  exact ⟨N', fun F _ _ _ P w => h5 F (restoreVojtaPoint P) w⟩

theorem transport_modulus [NumberField k] {K D A : V.Divisor2} {g : ℕ} {Δ : _root_.ArithmeticCore.VarietyHeights.VojtaTowerData K D A g} {e : ℕ} {ε : ℝ}
    {lK lD lA : V.LocalHeight2} {N : ℕ+}
    (h : Δ.IsVojtaModulus e ε lK lD lA N) : (transportTowerData Δ).IsModulus e ε (transportVojtaLocalHeight lK) (transportVojtaLocalHeight lD) (transportVojtaLocalHeight lA) N :=
  ⟨fun F _ _ _ P w i => h.1 F (restoreVojtaPoint P) w i, fun F _ _ _ P w i => h.2.1 F (restoreVojtaPoint P) w i,
    fun F _ _ _ P w i => h.2.2.1 F (restoreVojtaPoint P) w i, fun he F _ _ _ P hP => h.2.2.2 he F (restoreVojtaPoint P) hP⟩

theorem modOf [NumberField k] {K D A : V.Divisor2} {g : ℕ} {Δ : _root_.ArithmeticCore.VarietyHeights.VojtaTowerData K D A g} {e : ℕ} {ε : ℝ}
    {lK lD lA : V.LocalHeight2} {N : ℕ+}
    (h : (transportTowerData Δ).IsModulus e ε (transportVojtaLocalHeight lK) (transportVojtaLocalHeight lD) (transportVojtaLocalHeight lA) N) : Δ.IsVojtaModulus e ε lK lD lA N :=
  ⟨fun F _ _ _ P w i => h.1 F (pt P) w i, fun F _ _ _ P w i => h.2.1 F (pt P) w i,
    fun F _ _ _ P w i => h.2.2.1 F (pt P) w i, fun he F _ _ _ P hP => h.2.2.2 he F (pt P) hP⟩

theorem transport_explicit_vojta {G : ℕ → ℕ} {T : ℕ → ℕ → ℕ} (H : _root_.VojtaConjecture.Arithmetic.TowerBounds.VojtaExplicitWith G T) :
    _root_.ArithmeticCore.VarietyHeights.effectiveHeightStatement G T := by
  intro k _ _ V K D A hK hD hA
  obtain ⟨⟨g₀, ⟨resultant4⟩⟩, h⟩ := H k (var V) (transportVojtaDivisor K) (transportVojtaDivisor D) (transportVojtaDivisor A) hK hD hA
  refine ⟨⟨g₀, ⟨restoreTowerData resultant4⟩⟩, fun g Δ => ⟨(h g (transportTowerData Δ)).1, fun ε hε lK lD lA => ?_⟩⟩
  obtain ⟨h1, h2⟩ := (h g (transportTowerData Δ)).2 ε hε (transportVojtaLocalHeight lK) (transportVojtaLocalHeight lD) (transportVojtaLocalHeight lA)
  refine ⟨fun a b c => ?_, fun N hN S F _ _ _ P B hP => h2 N (transport_modulus hN) S F (pt P) B hP⟩
  obtain ⟨N, hN⟩ := h1 (transport_weil_function a) (transport_weil_function b) (transport_weil_function c)
  exact ⟨N, modOf hN⟩

theorem both (H : _root_.VojtaConjecture.Arithmetic.TowerBounds.VojtaBothDegrees) : _root_.ArithmeticCore.VarietyHeights.uniformHeightStatement := by
  intro k _ _ V K D A hK hD hA ε hε
  obtain ⟨h1, Z, B, hOneLeZ2, topGram, h2⟩ := H k (var V) (transportVojtaDivisor K) (transportVojtaDivisor D) (transportVojtaDivisor A) hK hD hA ε hε
  refine ⟨fun r => ?_, Z, B, hOneLeZ2, topGram, fun S lK lD lA a b c => ?_⟩
  · obtain ⟨Y, one_le_y, y2, h3⟩ := h1 r
    refine ⟨Y, one_le_y, y2, fun S lK lD lA a b c => ?_⟩
    obtain ⟨C, h4⟩ := h3 S (transportVojtaLocalHeight lK) (transportVojtaLocalHeight lD) (transportVojtaLocalHeight lA) (transport_weil_function a) (transport_weil_function b) (transport_weil_function c)
    exact ⟨C, fun F _ _ _ hr P hP => h4 F hr (pt P) hP⟩
  · obtain ⟨C, h4⟩ := h2 S (transportVojtaLocalHeight lK) (transportVojtaLocalHeight lD) (transportVojtaLocalHeight lA) (transport_weil_function a) (transport_weil_function b) (transport_weil_function c)
    exact ⟨C, fun F _ _ _ P hP => h4 F (pt P) hP⟩

end VojtaStatementTransport.Forward

theorem VojtaStatementTransport.inverse {k : Type} [Field k] :
    (∀ V : _root_.VojtaConjecture.Arithmetic.CompleteVarieties.Variety k, VojtaStatementTransport.Forward.var (VojtaStatementTransport.Backward.var V) = V) ∧
    (∀ V : _root_.ArithmeticCore.Complete2.Variety2 k, VojtaStatementTransport.Backward.var (VojtaStatementTransport.Forward.var V) = V) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem VojtaStatementTransport.iff : VojtaConjecture.Statement ↔
    (type_of% @ArithmeticCore.VarietyHeights.importedVojtaExplicitProof) ∧ (type_of% @ArithmeticCore.VarietyHeights.importedVojtaBothDegreesProof) := by
  unfold VojtaConjecture.Statement VojtaConjecture.Arithmetic.TowerBounds.vojtaExplicit VojtaConjecture.Arithmetic.TowerBounds.vojtaBothDegrees
  rw [VojtaStatementTransport.five_exponentials_eq_atlas_bound, VojtaStatementTransport.three_fold_eq_atlas_place_bound]
  exact ⟨fun h => ⟨VojtaStatementTransport.Forward.transport_explicit_vojta h.1, VojtaStatementTransport.Forward.both h.2⟩,
    fun h => ⟨VojtaStatementTransport.Backward.transport_explicit_vojta h.1, VojtaStatementTransport.Backward.both h.2⟩⟩

end
