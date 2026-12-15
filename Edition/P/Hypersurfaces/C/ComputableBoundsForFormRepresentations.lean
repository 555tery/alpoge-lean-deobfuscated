/- Reading edition
Encodes complex coefficient arrays by natural indices and applies a uniform computable
bound principle to formulas expressing the existence of bounded form representations.
-/

import P.Hypersurfaces.F.FormulaClosureAndEffectiveFormResults
set_option autoImplicit false

noncomputable section
open Complexes.FirstOrder3
namespace SmoothHypersurfaces2.Vojta
namespace FormRepresentationCompactness
def decodeFormCertificate (n d N : ℕ) (t : ℕ → ℂ) (i : FormCertificateIndex n d N) : ℂ := t (NatCoded.cd i)
def Q (E : ℕ → ℕ) (n d N : ℕ) (t : ℕ → ℂ) (b : ℕ) : Prop := 3 ≤ d → HasJacobianPowerIdentity (decodeFormCertificate n d N t) → HasBoundedFormRepresentation (E b) b (formOfCoefficients (decodeFormCertificate n d N t)) (decodeFormCertificate n d N t)
theorem hNormHeight2 {Γ : EncodedContext} {k : Γ.α → ℕ} {g : ℕ → ℕ} (hg : Primrec g) (h : bigN Γ k) : bigN Γ fun a => g (k a) := h.elim fun f h => ⟨fun e => g (f e), hg.comp h.1, fun a => congrArg g (h.2 a)⟩
theorem pm {a b a' b' : ℕ} (h : a ≤ a') (k : b ≤ b') : a.pair b ≤ a'.pair b' :=
  (h.eq_or_lt.elim (fun e => (congrArg (Nat.pair · b) e).le) fun l => (Nat.pair_lt_pair_left b l).le).trans (k.eq_or_lt.elim (fun e => (congrArg a'.pair e).le) fun l => (Nat.pair_lt_pair_right a' l).le)
theorem is_formula_q (K : GaloisBasis) (m : FormulaClosureProperties) (jacobianFormulas : JacobianEncodingFormulas) (formRepFormulas : BoundedFormRepresentationFormulas) {E : ℕ → ℕ} (hE : Primrec E) (Γ : EncodedContext) {n d N b : Γ.α → ℕ} (hn : bigN Γ n) (hd : bigN Γ d) (hN : bigN Γ N) (hb : bigN Γ b) :
    IsFormula Γ fun a => Q E (n a) (d a) (N a) (Γ.arr a) (b a) := by
  have i := (K.mor Γ fun a => FormCertificateIndex (n a) (d a) (N a)).2.2.2.1
  have v := K.termClosure_of_core.2.2.1 (Γ.finiteIndex fun a => FormCertificateIndex (n a) (d a) (N a)) (fun z => NatCoded.cd z.2) i
  obtain ⟨t, p, u⟩ := jacobianFormulas Γ n d N (fun a => decodeFormCertificate (n a) (d a) (N a) (Γ.arr a)) hn hd hN v
  have f := formRepFormulas Γ (fun a => FormCertificateIndex (n a) (d a) (N a)) t (fun a => E (b a)) b n (fun a => decodeFormCertificate (n a) (d a) (N a) (Γ.arr a)) _ (hNormHeight2 hE hb) hb hn v p
  have l := K.formula_closure_rules.2.1 Γ _ ((K.num.1 Γ (fun _ => 3) d (hNormHeight2 (Primrec.const 3) hd) hd).2.2.2 _ Primrec.nat_le)
  exact (m.1 Γ _ _ l (m.1 Γ _ _ u f).2).2
end FormRepresentationCompactness
open FormRepresentationCompactness in
theorem computable_form_representation_bound : JacobianOrPowerRatioBasis → GaloisBasis → UniformComputableBound → FormulaClosureProperties → JacobianEncodingFormulas → BoundedFormRepresentationFormulas → HasEventualBound → ComputableFormRepresentationBound := by
  rintro ⟨L⟩ K s m jacobianFormulas formRepFormulas co E hE
  have u1 : Primrec fun e : ℕ => e.unpair.1 := Primrec.fst.comp Primrec.unpair
  have hLeMul3 : Primrec fun e : ℕ => e.unpair.2 := Primrec.snd.comp Primrec.unpair
  have k : bigN (((top L).finiteIndex fun _ => ℕ).finiteIndex fun _ => ℕ) fun w => w.1.1.1 := ⟨fun e => e.unpair.1.unpair.1, u1.comp u1, fun w => by simp only [Nat.unpair_pair]; rfl⟩
  have f := is_formula_q K m jacobianFormulas formRepFormulas hE _ (hNormHeight2 u1 k) (hNormHeight2 u1 (hNormHeight2 hLeMul3 k)) (hNormHeight2 hLeMul3 (hNormHeight2 hLeMul3 k)) (K.mor ((top L).finiteIndex fun _ => ℕ) fun _ => ℕ).2.2.2.1
  have g := (K.bdd ((top L).finiteIndex fun _ => ℕ) (fun _ => Unit) (K.sort_closure_properties _ (fun _ => Unit) (fun _ => Unit) 0).1 (fun z => z.2) (K.mor (top L) fun _ => ℕ).2.2.2.1).1
    (fun z b => Q E z.1.1.unpair.1 z.1.1.unpair.2.unpair.1 z.1.1.unpair.2.unpair.2 z.1.2 b) f
  obtain ⟨G, c, h⟩ := s L (fun a M => ∃ b ≤ M, Q E a.1.unpair.1 a.1.unpair.2.unpair.1 a.1.unpair.2.unpair.2 a.2 b) (fun k => k.pair (k.pair k))
    (Primrec₂.natPair.comp Primrec.id (Primrec₂.natPair.comp Primrec.id Primrec.id)) g fun a => ⟨fun _ _ l ⟨b, x, y⟩ => ⟨b, x.trans l, y⟩, by
      by_contra z
      exact z ⟨0, 0, le_rfl, fun d3 nu => (z ((co _ _ _ _ d3 nu).exists.imp fun b q => ⟨b, le_rfl, fun _ _ => q _⟩)).elim⟩⟩
  refine ⟨G, c, fun σ n l1 d hdBound N hNBound y d3 nu => ?_⟩
  obtain ⟨b, l, q⟩ := h σ (n.pair (d.pair N), Function.extend NatCoded.cd y 0) (pm l1 (pm hdBound hNBound))
  simp only [Nat.unpair_pair] at q
  rw [Q, show decodeFormCertificate n d N (Function.extend NatCoded.cd y 0) = y from funext fun i => NatCoded.inj.extend_apply y 0 i] at q
  exact ⟨b, l, q d3 nu⟩
end SmoothHypersurfaces2.Vojta
