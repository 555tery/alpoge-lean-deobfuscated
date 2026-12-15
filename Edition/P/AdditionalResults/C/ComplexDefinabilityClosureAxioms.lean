/- Reading edition
Defines a logic of definable predicates on complex sequences closed under arithmetic,
primitive recursion, bounded quantification and computable search, plus the closure
properties that definable predicates, terms, sections and polynomials should satisfy.
-/

import P.AdditionalResults.F.FieldFormulaBoundPrinciples

set_option autoImplicit false
noncomputable section
namespace Complexes.FirstOrder3
open MvPolynomial
class NatCoded (T : Type) where
  cd : T → ℕ
  inj : Function.Injective cd
open NatCoded
instance : NatCoded Unit := ⟨fun _ => 0, fun _ _ _ => rfl⟩
instance : NatCoded ℕ := ⟨id, fun _ _ h => h⟩
instance : NatCoded ℤ := ⟨Encodable.encode, Encodable.encode_injective⟩
instance (n : ℕ) : NatCoded (Fin n) := ⟨Fin.val, Fin.val_injective⟩
instance (T : Type) [NatCoded T] : NatCoded (Option T) := ⟨fun o => Encodable.encode (o.map cd), Encodable.encode_injective.comp (Option.map_injective inj)⟩
instance (S T : Type) [NatCoded S] [NatCoded T] : NatCoded (S × T) := ⟨fun p => Encodable.encode (p.map cd cd), Encodable.encode_injective.comp (inj.prodMap inj)⟩
instance (S T : Type) [NatCoded S] [NatCoded T] : NatCoded (S ⊕ T) := ⟨fun p => Encodable.encode (p.map cd cd), Encodable.encode_injective.comp (inj.sumMap inj)⟩
instance (n : ℕ) (T : Type) [NatCoded T] : NatCoded (Fin n → T) := ⟨fun x => Encodable.encode (List.ofFn (cd ∘ x)), fun _ _ h => inj.comp_left (List.ofFn_injective (Encodable.encode_injective h))⟩
def interleave (t u : ℕ → ℂ) (n : ℕ) : ℂ := if n % 2 = 0 then t (n / 2) else u (n / 2)
structure DefinabilityLogic where
  G : (ℕ → (ℕ → ℂ) → Prop) → Prop
  add : G fun _ t => t 0 = t 1 + t 2
  mul : G fun _ t => t 0 = t 1 * t 2
  nat : ∀ p, PrimrecPred p → G fun k _ => p k
  not : ∀ P, G P → G fun k t => ¬ P k t
  and : ∀ P Q, G P → G Q → G fun k t => P k t ∧ Q k t
  reindex2 : ∀ P (g : ℕ → ℕ) (v : ℕ → ℕ → ℕ), G P → Primrec g → Primrec₂ v → G fun k t => P (g k) (t ∘ v k)
  pow_bound_le_counting_bound : ∀ P (b : ℕ → ℕ), G P → Primrec b → G fun k t => ∀ n < b k, P (k.pair n) t
  all : ∀ P (b : ℕ → ℕ), G P → Primrec b → G fun k t => ∀ u : ℕ → ℂ, (∀ n, b k ≤ n → u n = 0) → P k (interleave t u)
  search : ∀ P, G P → (∀ k t, ∃ N, P (Nat.pair k N) t) → ∃ g : ℕ → ℕ, Computable g ∧ ∀ k t, ∃ N ≤ g k, P (Nat.pair k N) t
def JacobianOrPowerRatioBasis : Prop := Nonempty DefinabilityLogic
def SearchImpliesLogic : Prop := Complexes.ComputableWitnessBound → JacobianOrPowerRatioBasis
structure EncodedContext where
  L : DefinabilityLogic
  α : Type
  enc : α → ℕ
  arr : α → ℕ → ℂ
abbrev top (L : DefinabilityLogic) : EncodedContext := ⟨L, ℕ × (ℕ → ℂ), Prod.fst, Prod.snd⟩
section
variable (Γ : EncodedContext) (ι : Γ.α → Type) [∀ a, NatCoded (ι a)]
abbrev EncodedContext.finiteIndex : EncodedContext := ⟨Γ.L, Σ a, ι a, fun z => (Γ.enc z.1).pair (cd z.2), fun z => Γ.arr z.1⟩
abbrev EncodedContext.flattenMatrix : EncodedContext := ⟨Γ.L, Σ a, ι a → ℂ, fun z => Γ.enc z.1, fun z => interleave (Γ.arr z.1) (Function.extend cd z.2 0)⟩
def IsFormula (P : Γ.α → Prop) : Prop := ∃ P', Γ.L.G P' ∧ ∀ a, P a ↔ P' (Γ.enc a) (Γ.arr a)
def AdmissibleSubspaceSequence (F : Γ.α → ℂ) : Prop := IsFormula (Γ.flattenMatrix fun _ => Unit) fun z => z.2 () = F z.1
def IsPrimrecBoundedIndex : Prop := ∃ (b : ℕ → ℕ) (m : ℕ → ℕ → Prop), Primrec b ∧ PrimrecRel m ∧ ∀ a, (∀ i : ι a, cd i < b (Γ.enc a)) ∧ ∀ n, m (Γ.enc a) n ↔ ∃ i : ι a, cd i = n
variable {ι}
def Datum2 (v : ∀ a, ι a) : Prop := ∃ g : ℕ → ℕ, Primrec g ∧ ∀ a, cd (v a) = g (Γ.enc a)
abbrev bigN (v : Γ.α → ℕ) : Prop := Datum2 Γ v
def IsPrimrecPredicate (p : Γ.α → Prop) : Prop := ∃ q : ℕ → Prop, PrimrecPred q ∧ ∀ a, p a ↔ q (Γ.enc a)
abbrev Vec2 (x : ∀ a, ι a → ℂ) : Prop := AdmissibleSubspaceSequence (Γ.finiteIndex ι) fun z => x z.1 z.2
abbrev DefinableSetFamily (S : ∀ a, Set (ι a → ℂ)) : Prop := IsFormula (Γ.flattenMatrix ι) fun z => z.2 ∈ S z.1
def IsDefinablePolynomialFamily (P : ∀ a, MvPolynomial (ι a) ℂ) : Prop := (∃ N, bigN Γ N ∧ ∀ a, (P a).totalDegree ≤ N a) ∧ AdmissibleSubspaceSequence (Γ.flattenMatrix ι) fun z => eval z.2 (P z.1)
def HomogeneousSelfMap (Δ : EncodedContext) (σ : Δ.α → Γ.α) : Prop := Δ.L = Γ.L ∧ bigN Δ (Γ.enc ∘ σ) ∧ ∃ v, Primrec₂ v ∧ ∀ b, Γ.arr (σ b) = Δ.arr b ∘ v (Δ.enc b)
end
def polyOfCoeffs9 {ι : Type} [Fintype ι] {N : ℕ} (c : (Fin N → Option ι) → ℂ) : MvPolynomial ι ℂ := ∑ w, C (c w) * ∏ j, (w j).elim 1 X
def hDist7 {ι : Type} [NatCoded ι] (A : ℕ) (i : ι) : ℤ := (Denumerable.ofNat (List ℤ) A).getD (cd i) 0
def ForAllIndexedContexts (Φ : ∀ (Γ : EncodedContext) (ι : Γ.α → Type) [∀ a, NatCoded (ι a)], Prop) : Prop := ∀ (Γ : EncodedContext) (ι : Γ.α → Type) [∀ a, NatCoded (ι a)], Φ Γ ι
def ForBoundedPolynomialFamilies (Φ : ∀ (Γ : EncodedContext) (ι : Γ.α → Type) [∀ a, NatCoded (ι a)] [∀ a, Fintype (ι a)], Prop) : Prop :=
  ∀ (Γ : EncodedContext) (ι : Γ.α → Type) [∀ a, NatCoded (ι a)] [∀ a, Fintype (ι a)], IsPrimrecBoundedIndex Γ ι → Φ Γ ι

def MorphismClosure : Prop := ForAllIndexedContexts fun Γ ι => HomogeneousSelfMap Γ Γ id ∧ HomogeneousSelfMap Γ (Γ.finiteIndex ι) Sigma.fst ∧ HomogeneousSelfMap Γ (Γ.flattenMatrix ι) Sigma.fst ∧ (Datum2 (Γ.finiteIndex ι) fun z => z.2) ∧ (Vec2 (Γ.flattenMatrix ι) fun z => z.2) ∧
  ∀ Δ σ, HomogeneousSelfMap Γ Δ σ → (∀ Θ τ, HomogeneousSelfMap Δ Θ τ → HomogeneousSelfMap Γ Θ (σ ∘ τ)) ∧ (∀ v : ∀ b, ι (σ b), Datum2 Δ v → HomogeneousSelfMap (Γ.finiteIndex ι) Δ fun b => ⟨σ b, v b⟩) ∧
    (HomogeneousSelfMap (Γ.flattenMatrix ι) (Δ.flattenMatrix fun b => ι (σ b)) fun z => ⟨σ z.1, z.2⟩) ∧ (∀ P, IsFormula Γ P → IsFormula Δ fun b => P (σ b)) ∧ (∀ F, AdmissibleSubspaceSequence Γ F → AdmissibleSubspaceSequence Δ fun b => F (σ b)) ∧ (∀ p, IsPrimrecPredicate Γ p → IsPrimrecPredicate Δ fun b => p (σ b)) ∧
    (IsPrimrecBoundedIndex Γ ι → IsPrimrecBoundedIndex Δ fun b => ι (σ b)) ∧ (∀ v : ∀ a, ι a, Datum2 Γ v → Datum2 Δ fun b => v (σ b)) ∧ ∀ P : ∀ a, MvPolynomial (ι a) ℂ, IsDefinablePolynomialFamily Γ P → IsDefinablePolynomialFamily Δ fun b => P (σ b)
def FormulaClosure2 : Prop := (∀ Γ P Q, IsFormula Γ P → (IsFormula Γ fun a => ¬ P a) ∧ (IsFormula Γ Q → IsFormula Γ fun a => P a ∧ Q a)) ∧ (∀ Γ p, IsPrimrecPredicate Γ p → IsFormula Γ p) ∧ ForBoundedPolynomialFamilies fun Γ ι =>
  (∀ P : ∀ a, ι a → Prop, (IsFormula (Γ.finiteIndex ι) fun z => P z.1 z.2) → IsFormula Γ fun a => ∀ i, P a i) ∧ ∀ P : ∀ a, (ι a → ℂ) → Prop, (IsFormula (Γ.flattenMatrix ι) fun z => P z.1 z.2) →
    (IsFormula Γ fun a => ∀ x, P a x) ∧ ∀ x, Vec2 Γ x → IsFormula Γ fun a => P a (x a)
def IndexTypeClosure : Prop := ForAllIndexedContexts fun Γ ι => ∀ (κ : Γ.α → Type) [∀ a, NatCoded (κ a)] (n : Γ.α → ℕ), IsPrimrecBoundedIndex Γ (fun _ => Unit) ∧ (bigN Γ n → IsPrimrecBoundedIndex Γ fun a => Fin (n a)) ∧
  (IsPrimrecBoundedIndex Γ ι → (IsPrimrecBoundedIndex Γ fun a => Option (ι a)) ∧ (bigN Γ n → IsPrimrecBoundedIndex Γ fun a => Fin (n a) → ι a) ∧ (IsPrimrecBoundedIndex Γ κ → (IsPrimrecBoundedIndex Γ fun a => ι a × κ a) ∧ IsPrimrecBoundedIndex Γ fun a => ι a ⊕ κ a)) ∧
  (∀ v : ∀ a, Fin (n a), Datum2 Γ v ↔ bigN Γ fun a => (v a).1) ∧ (∀ v : ∀ a, ι a × κ a, Datum2 Γ v ↔ (Datum2 Γ fun a => (v a).1) ∧ Datum2 Γ fun a => (v a).2) ∧
  (∀ (w : ∀ a, Fin (n a) → ι a) i, Datum2 Γ w → Datum2 Γ i → Datum2 Γ fun a => w a (i a)) ∧ (∀ v : ∀ a, ι a, Datum2 Γ v → (Datum2 Γ fun a => some (v a)) ∧ (Datum2 Γ fun a => (.inl (v a) : ι a ⊕ κ a)) ∧ (Datum2 Γ fun a => (.inr (v a) : κ a ⊕ ι a)) ∧ (∀ v', Datum2 Γ v' → IsPrimrecPredicate Γ fun a => v a = v' a) ∧
    ∀ A, bigN Γ A → Datum2 Γ fun a => hDist7 (A a) (v a)) ∧ Datum2 Γ fun a => (none : Option (ι a))
def PrimrecClosureProperties : Prop := (∀ (Γ : EncodedContext) u v, bigN Γ u → bigN Γ v → (∀ g : ℕ → ℕ → ℕ, Primrec₂ g → bigN Γ fun a => g (u a) (v a)) ∧ (bigN Γ fun a => u a ^ v a) ∧ (Datum2 Γ fun a => (u a : ℤ)) ∧
    ∀ p, PrimrecRel p → IsPrimrecPredicate Γ fun a => p (u a) (v a)) ∧ (∀ (Γ : EncodedContext) (z : Γ.α → ℤ), Datum2 Γ z → bigN Γ fun a => (z a).natAbs) ∧
  (∀ Γ p q, IsPrimrecPredicate Γ p → (IsPrimrecPredicate Γ fun a => ¬ p a) ∧ (IsPrimrecPredicate Γ q → IsPrimrecPredicate Γ fun a => p a ∧ q a) ∧ ∀ [DecidablePred p], bigN Γ fun a => if p a then 1 else 0) ∧ (∀ Γ, bigN Γ Γ.enc) ∧ ForBoundedPolynomialFamilies fun Γ ι =>
    (∀ g : ∀ a, ι a → ℕ, (bigN (Γ.finiteIndex ι) fun z => g z.1 z.2) → bigN Γ fun a => ∑ i, g a i) ∧ ∀ p : ∀ a, ι a → Prop, (IsPrimrecPredicate (Γ.finiteIndex ι) fun z => p z.1 z.2) → IsPrimrecPredicate Γ fun a => ∀ i, p a i
def TermClosure : Prop := (∀ Γ F G, AdmissibleSubspaceSequence Γ F → AdmissibleSubspaceSequence Γ G → (IsFormula Γ fun a => F a = G a) ∧ (AdmissibleSubspaceSequence Γ fun a => F a + G a) ∧ (AdmissibleSubspaceSequence Γ fun a => F a * G a) ∧ (AdmissibleSubspaceSequence Γ fun a => F a - G a) ∧
    (∀ n, bigN Γ n → AdmissibleSubspaceSequence Γ fun a => F a ^ n a) ∧ ∀ p [DecidablePred p], IsFormula Γ p → AdmissibleSubspaceSequence Γ fun a => if p a then F a else G a) ∧ (∀ (Γ : EncodedContext) (z : Γ.α → ℤ), Datum2 Γ z → AdmissibleSubspaceSequence Γ fun a => z a) ∧
  (∀ (Γ : EncodedContext) n, bigN Γ n → AdmissibleSubspaceSequence Γ fun a => Γ.arr a (n a)) ∧ ForBoundedPolynomialFamilies fun Γ ι => ∀ x : ∀ a, ι a → ℂ, Vec2 Γ x → (AdmissibleSubspaceSequence Γ fun a => ∑ i, x a i) ∧ (AdmissibleSubspaceSequence Γ fun a => ∏ i, x a i) ∧ (Vec2 Γ fun a (o : Option (ι a)) => o.elim 1 (x a)) ∧
    (∀ (κ : Γ.α → Type) [∀ a, NatCoded (κ a)] (y : ∀ a, κ a → ℂ), Vec2 Γ y → Vec2 Γ fun a => Sum.elim (x a) (y a)) ∧
    (∀ F : ∀ a, (ι a → ℂ) → ℂ, (AdmissibleSubspaceSequence (Γ.flattenMatrix ι) fun z => F z.1 z.2) → AdmissibleSubspaceSequence Γ fun a => F a (x a)) ∧
      ∀ (φ : ∀ a, (ι a → ℂ) → ι a → ℂ) n, (Vec2 (Γ.flattenMatrix ι) fun z => φ z.1 z.2) → bigN Γ n → Vec2 Γ fun a => (φ a)^[n a] (x a)
def BoundedSearchClosure : Prop := ForBoundedPolynomialFamilies fun Γ ι => ∀ N, bigN Γ N → (∀ P : Γ.α → ℕ → Prop, (IsFormula (Γ.finiteIndex fun _ => ℕ) fun z => P z.1 z.2) → IsFormula Γ fun a => ∃ n ≤ N a, P a n) ∧
  ∀ P : ∀ a, (ι a → ℤ) → Prop, (IsFormula (Γ.finiteIndex fun _ => ℕ) fun z => P z.1 (hDist7 z.2)) → IsFormula Γ fun a => ∃ c : ι a → ℤ, (∀ i, (c i).natAbs ≤ N a) ∧ P a c
def polynomialClosureProperties : Prop := ForBoundedPolynomialFamilies fun Γ ι => (∀ N, bigN Γ N → (∀ a (R : MvPolynomial (ι a) ℂ), R.totalDegree ≤ N a ↔ ∃ c : (Fin (N a) → _) → ℂ, R = polyOfCoeffs9 c) ∧
    (∀ c : ∀ a, (Fin (N a) → Option (ι a)) → ℂ, Vec2 Γ c → IsDefinablePolynomialFamily Γ fun a => polyOfCoeffs9 (c a)) ∧ ∀ a (T : Set (MvPolynomial (ι a) ℂ)), (∀ A ∈ T, A.totalDegree ≤ N a) →
      ∃ c : (Fin (N a) → Option (ι a)) × (Fin (N a) → Option (ι a)) → ℂ, ∀ x, (∀ A ∈ T, eval x A = 0) ↔ ∀ w, eval x (polyOfCoeffs9 fun w' => c (w, w')) = 0) ∧
  ∀ P : ∀ a, MvPolynomial (ι a) ℂ, IsDefinablePolynomialFamily Γ P → (∀ i, Datum2 Γ i → IsDefinablePolynomialFamily Γ fun a => pderiv (i a) (P a)) ∧ (DefinableSetFamily Γ fun a => {u : Unit → ℂ | ∃ m, (P a).coeff m = u ()}) ∧ IsFormula Γ fun a => Irreducible (P a)
def UniformComputableBound : Prop := ∀ (L : DefinabilityLogic) (P : ℕ × (ℕ → ℂ) → ℕ → Prop) (b : ℕ → ℕ), Primrec b → (IsFormula ((top L).finiteIndex fun _ => ℕ) fun z => P z.1 z.2) → (∀ a, Monotone (P a) ∧ ∃ N, P a N) →
  ∃ G : ℕ → ℕ, Computable G ∧ ∀ k a, a.1 ≤ b k → P a (G k)

structure GaloisBasis : Prop where
  mor : MorphismClosure
  formula_closure_rules : FormulaClosure2
  sort_closure_properties : IndexTypeClosure
  num : PrimrecClosureProperties
  termClosure_of_core : TermClosure
  bdd : BoundedSearchClosure
  right_base_of_compatible_forms : polynomialClosureProperties

end Complexes.FirstOrder3
