/- Reading edition
Defines separating transcendental elements and a derivation normalized to send x to one.
Uses them to give the valuation of dx at each place, its finitely supported divisor, and
the associated subspaces for multiples.
-/

module
public import P.AdditionalResults.R.RiemannRochViaAdeleDuality
public import P.AdditionalResults.C.CanonicalDivisorsFromDerivations
public import P.AdditionalResults.D.DegreeOneMorphismsAndFunctionFieldTowers

@[expose] public section

noncomputable section

open coordinateData.V IntermediateField
open scoped WithZero

namespace FunctionFields

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [hasGraphSizeBound k F]

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
variable (k) in
def IsSeparatingElement (x : F) : Prop := Transcendental k x ∧ Algebra.IsSeparable k⟮x⟯ F

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
variable (k) in
open Classical in
def derivativeWrt (x : F) : Derivation k F F :=
  if h : ∃ d : Derivation k F F, d x = 1 then h.choose else 0

variable (k) in
def differentialOrder (x : F) (P : Place2 k F) : ℤ := P.ord2 (derivativeWrt k P.u x)

variable (k) in
open Classical in
def differentialDivisor (x : F) : Divisor3 k F :=
  if h : (Function.support fun P : Place2 k F => differentialOrder k x P).Finite then Finsupp.ofSupportFinite _ h
  else 0

variable (k) in
def pluricanonicalSpace (x : F) (n : ℕ) : Submodule k F := combinedStageValue ((n : ℤ) • differentialDivisor k x)

end FunctionFields
