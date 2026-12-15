/- Reading edition
Extends subrings of a product with injective first projection to maximal such subrings and
derives a polynomial relation criterion for their domains.
-/

import P.Arithmetic.H.HypothesisBundleChainFirstHalf

noncomputable section
namespace ArithmeticCore.Pipeline.ValuationExtension
open Polynomial

variable {K Ω : Type} [Field K] [Field Ω]

def IsSingleValued (G : Subring (K × Ω)) : Prop := ∀ b : Ω, ((0 : K), b) ∈ G → b = 0

theorem exists_maximal_single_valued_extension (Γ : Subring (K × Ω)) (hΓ : IsSingleValued Γ) :
    ∃ M, Γ ≤ M ∧ IsSingleValued M ∧ ∀ G, M ≤ G → IsSingleValued G → G = M := by
  obtain ⟨M, hMAdmissible, hM⟩ := zorn_le_nonempty₀ {G : Subring (K × Ω) | IsSingleValued G}
    (fun c hc ch y hy => ⟨sSup c, fun b hb => by
      obtain ⟨G, hG, h⟩ := (Subring.mem_sSup_of_directedOn ⟨y, hy⟩ ch.directedOn).1 hb
      exact hc hG b h, fun G hG => le_sSup hG⟩) Γ hΓ
  exact ⟨M, hMAdmissible, hM.prop, fun G h hG => (hM.eq_of_le hG h).symm⟩

def prob (M : Subring (K × Ω)) : M →+* K := (RingHom.fst K Ω).comp M.subtype

theorem fst_injective_of_single_valued {M : Subring (K × Ω)} (hM : IsSingleValued M) : Function.Injective (prob M) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have h1 : a.1.1 = 0 := ha
  have m : ((0 : K), a.1.2) ∈ M := by
    have := a.2
    rwa [show a.1 = (0, a.1.2) from Prod.ext h1 rfl] at this
  exact Subtype.ext (Prod.ext h1 (hM _ m))

def graphDomain (M : Subring (K × Ω)) : Subring K := (prob M).range

def graphEquivDomain {M : Subring (K × Ω)} (hM : IsSingleValued M) : M ≃+* graphDomain M :=
  RingEquiv.ofBijective (prob M).rangeRestrict ⟨fun _ _ h => fst_injective_of_single_valued hM (congrArg Subtype.val h),
    (prob M).rangeRestrict_surjective⟩

def graphHom {M : Subring (K × Ω)} (hM : IsSingleValued M) : graphDomain M →+* Ω :=
  ((RingHom.snd K Ω).comp M.subtype).comp (graphEquivDomain hM).symm.toRingHom

theorem fst_mem_graph_domain {M : Subring (K × Ω)} {m : K × Ω} (hm : m ∈ M) : m.1 ∈ graphDomain M := ⟨⟨m, hm⟩, rfl⟩

theorem graph_hom_apply_fst {M : Subring (K × Ω)} (hM : IsSingleValued M) {m : K × Ω} (hm : m ∈ M) :
    graphHom hM ⟨m.1, fst_mem_graph_domain hm⟩ = m.2 := by
  have : (⟨m.1, fst_mem_graph_domain hm⟩ : graphDomain M) = graphEquivDomain hM ⟨m, hm⟩ := rfl
  simp only [graphHom, this, RingEquiv.toRingHom_eq_coe, RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply,
    RingEquiv.symm_apply_apply]
  rfl

def IsMaximalPartialHom (B : Subring K) (g : B →+* Ω) : Prop :=
  ∀ (y : K) (ω : Ω), (∀ p : B[X], eval₂ B.subtype y p = 0 → eval₂ g ω p = 0) → y ∈ B

theorem maximal_partial_hom_of_maximal_graph {M : Subring (K × Ω)} (hM : IsSingleValued M) (hmax : ∀ G, M ≤ G → IsSingleValued G → G = M) :
    IsMaximalPartialHom (graphDomain M) (graphHom hM) := fun y ω h => by
  let Φ : (graphDomain M)[X] →+* K × Ω := RingHom.prod (eval₂RingHom (graphDomain M).subtype y) (eval₂RingHom (graphHom hM) ω)
  have hle : M ≤ Φ.range := fun m hm => ⟨C ⟨m.1, fst_mem_graph_domain hm⟩, by
    simp only [Φ, RingHom.prod_apply, coe_eval₂RingHom, eval₂_C, graph_hom_apply_fst hM hm]; rfl⟩
  have hf : IsSingleValued Φ.range := by
    rintro b ⟨p, hp⟩
    have h1 : eval₂ (graphDomain M).subtype y p = 0 := congrArg Prod.fst hp
    have h2 : eval₂ (graphHom hM) ω p = b := congrArg Prod.snd hp
    rw [← h2]
    exact h p h1
  have e := hmax _ hle hf
  have hX : (y, ω) ∈ M := e ▸ ⟨X, by simp [Φ]⟩
  exact fst_mem_graph_domain hX

end ArithmeticCore.Pipeline.ValuationExtension
