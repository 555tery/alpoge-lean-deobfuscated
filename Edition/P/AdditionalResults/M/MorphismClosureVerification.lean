/- Reading edition
Verifies the morphism closure properties of definable contexts by checking that
interleaved sequences decode correctly and that formulas, terms and primitive recursive
sections pull back along morphisms.
-/

import P.AdditionalResults.C.ComplexDefinabilityClosureAxioms

set_option autoImplicit false
noncomputable section
namespace Complexes.MorphismLemmas
open Complexes.FirstOrder3 Complexes.FirstOrder3.NatCoded Primrec
theorem mixRows_two_mul2 (t u : ℕ → ℂ) (n : ℕ) : interleave t u (2 * n) = t n := by rw [interleave, if_pos (by omega), Nat.mul_div_cancel_left n two_pos]
theorem mixRows_two_mul_add_one (t u : ℕ → ℂ) (n : ℕ) : interleave t u (2 * n + 1) = u n := by rw [interleave, if_neg (by omega), show (2 * n + 1) / 2 = n by omega]
theorem primrec_two_mul : Primrec fun n : ℕ => 2 * n := nat_mul.comp (const 2) .id
theorem coordinate_eq_of_primrec (L : DefinabilityLogic) {p q : ℕ → ℕ} (hp : Primrec p) (hq : Primrec q) : L.G fun k t => t (p k) = t (q k) := by
  have := L.all _ (fun _ => 0) (L.reindex2 _ id (fun k n => if n = 0 then 2 * p k else if n = 1 then 2 * q k else 2 * 0 + 1) L.add .id
    (Primrec.ite (Primrec.eq.comp snd (const 0)) (primrec_two_mul.comp (hp.comp fst)) (Primrec.ite (Primrec.eq.comp snd (const 1)) (primrec_two_mul.comp (hq.comp fst)) (const _))).to₂) (const 0)
  refine (show _ = _ from funext₂ fun k t => propext ?_).subst (motive := L.G) this
  show (∀ u : ℕ → ℂ, _ → interleave t u (2 * p k) = interleave t u (2 * q k) + interleave t u (2 * 0 + 1)) ↔ _
  simp only [mixRows_two_mul2, mixRows_two_mul_add_one]
  exact ⟨fun h => (h 0 fun _ _ => rfl).trans (add_zero _), fun h u z => by rw [z 0 le_rfl, add_zero, h]⟩
section
variable {Γ Δ : EncodedContext} {σ : Δ.α → Γ.α} (h : HomogeneousSelfMap Γ Δ σ) (ι : Γ.α → Type) [∀ a, NatCoded (ι a)]
include h
theorem morphism_vectorExtension : HomogeneousSelfMap (Γ.flattenMatrix ι) (Δ.flattenMatrix fun b => ι (σ b)) fun z => ⟨σ z.1, z.2⟩ := by
  obtain ⟨e, ⟨g, hComputable13, hg⟩, v, hPrimrec, hWitness⟩ := h
  refine ⟨e, ⟨g, hComputable13, fun z => hg z.1⟩, fun k n => if n % 2 = 0 then 2 * v k (n / 2) else n, (Primrec.ite (Primrec.eq.comp (nat_mod.comp snd (const 2)) (const 0))
    (primrec_two_mul.comp (hPrimrec.comp fst (nat_div.comp snd (const 2)))) snd).to₂, fun z => funext fun n => ?_⟩
  show interleave (Γ.arr (σ z.1)) _ n = interleave (Δ.arr z.1) _ (if n % 2 = 0 then 2 * v (Δ.enc z.1) (n / 2) else n)
  by_cases c : n % 2 = 0
  · rw [if_pos c, mixRows_two_mul2, interleave, if_pos c, hWitness]
    rfl
  · rw [if_neg c, interleave, interleave, if_neg c, if_neg c]
theorem isFormula_comp3 {P : Γ.α → Prop} (p : IsFormula Γ P) : IsFormula Δ fun b => P (σ b) := by
  obtain ⟨e, ⟨g, hComputable13, hg⟩, v, hPrimrec, hWitness⟩ := h
  obtain ⟨P', a, b⟩ := p
  exact ⟨_, Δ.L.reindex2 P' g v (e.symm.subst (motive := fun L : DefinabilityLogic => L.G P') a) hComputable13 hPrimrec, fun x => (b _).trans (congrArg₂ P' (hg x) (hWitness x)).to_iff⟩
theorem isTerm_comp {F : Γ.α → ℂ} (p : AdmissibleSubspaceSequence Γ F) : AdmissibleSubspaceSequence Δ fun b => F (σ b) := isFormula_comp3 (morphism_vectorExtension h fun _ => Unit) p
theorem isPrimrecSection_comp {v : ∀ a, ι a} (p : Datum2 Γ v) : Datum2 Δ fun b => v (σ b) :=
  let ⟨_, ⟨g, hComputable13, hg⟩, _⟩ := h
  let ⟨f, pf, hf⟩ := p
  ⟨fun n => f (g n), pf.comp hComputable13, fun b => (hf _).trans (congrArg f (hg b))⟩
end
theorem context_morphism_properties : MorphismClosure := by
  intro Γ ι _
  refine ⟨⟨rfl, ⟨id, .id, fun _ => rfl⟩, fun _ n => n, Primrec₂.right, fun _ => rfl⟩,
    ⟨rfl, ⟨fun n => n.unpair.1, fst.comp unpair, fun z => (congrArg Prod.fst (Nat.unpair_pair _ _)).symm⟩, fun _ n => n, Primrec₂.right, fun _ => rfl⟩,
    ⟨rfl, ⟨id, .id, fun _ => rfl⟩, fun _ n => 2 * n, (primrec_two_mul.comp snd).to₂, fun z => funext fun n => (mixRows_two_mul2 _ _ n).symm⟩,
    ⟨fun n => n.unpair.2, snd.comp unpair, fun z => (congrArg Prod.snd (Nat.unpair_pair _ _)).symm⟩,
    ⟨_, coordinate_eq_of_primrec Γ.L (p := fun _ => 2 * 0 + 1) (q := fun k => 2 * (2 * k.unpair.2 + 1)) (const _) (primrec_two_mul.comp (succ.comp (primrec_two_mul.comp (snd.comp unpair)))), fun z => ?_⟩,
    fun Δ σ h => ⟨fun Θ τ h' => ⟨h'.1.trans h.1, isPrimrecSection_comp h' _ h.2.1, ?_⟩, fun v p => ⟨h.1, ?_, h.2.2⟩, morphism_vectorExtension h ι, fun P => isFormula_comp3 h, fun F => isTerm_comp h, ?_, ?_,
      fun v => isPrimrecSection_comp h ι, fun P ⟨⟨N, a, b⟩, c⟩ => ⟨⟨_, isPrimrecSection_comp h _ a, fun x => b _⟩, isTerm_comp (morphism_vectorExtension h ι) c⟩⟩⟩
  · simp only [mixRows_two_mul2, mixRows_two_mul_add_one, Nat.unpair_pair]
    exact Eq.congr (inj.extend_apply z.2 0 ()).symm (inj.extend_apply z.1.1.2 0 z.1.2).symm
  · obtain ⟨v, hPrimrec, hWitness⟩ := h.2.2
    obtain ⟨-, ⟨g, hComputable13, hg⟩, w, scale2, hw⟩ := h'
    exact ⟨fun k n => w k (v (g k) n), (scale2.comp fst (hPrimrec.comp (hComputable13.comp fst) snd)).to₂, fun b => (hWitness _).trans (congrArg₂ (fun s k => s ∘ v k) (hw b) (hg b))⟩
  · obtain ⟨g, hComputable13, hg⟩ := h.2.1
    obtain ⟨f, pf, hf⟩ := p
    exact ⟨fun n => (g n).pair (f n), Primrec₂.natPair.comp hComputable13 pf, fun b => congrArg₂ Nat.pair (hg b) (hf b)⟩
  · obtain ⟨g, hComputable13, hg⟩ := h.2.1
    exact fun p ⟨q, a, b⟩ => ⟨fun n => q (g n), a.comp hComputable13, fun x => (b _).trans (congrArg q (hg x)).to_iff⟩
  · obtain ⟨g, hComputable13, hg⟩ := h.2.1
    exact fun ⟨b, m, pb, pm, e⟩ => ⟨fun n => b (g n), fun k n => m (g k) n, pb.comp hComputable13, pm.comp₂ (hComputable13.comp fst).to₂ Primrec₂.right, fun x =>
      (hg x).subst (motive := fun k => (∀ i : ι (σ x), cd i < b k) ∧ ∀ n, m k n ↔ ∃ i : ι (σ x), cd i = n) (e _)⟩
end Complexes.MorphismLemmas
