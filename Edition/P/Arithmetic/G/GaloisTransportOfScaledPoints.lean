/- Reading edition
Transports finite levels and scaled valuations along automorphisms of Ω over L(t), showing
comparability, degrees and scale parameters are preserved, then assembles a measurable
representation and Galois invariance result.
-/

import P.Arithmetic.A.AdelicGeometryStatementsOverScaledPoints
import P.Arithmetic.N.NegLogAndOrthonormalSpanLemmas

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields

open IntermediateField Module
open scoped NNReal

namespace GaloisTransport

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem scaleParameter_eq_of_comparable3 {N : FiniteIntermediateField L t} {b b' : NormalizedPlace L t} (h : NormalizedPlace.MutuallyComparable N b b') :
    b.positiveOrderInf N = b'.positiveOrderInf N := by
  unfold NormalizedPlace.positiveOrderInf
  congr 1
  ext s
  constructor
  · rintro ⟨hs, w, hw, hl⟩
    exact ⟨hs, w, hw, by rw [← h w hw]; exact hl⟩
  · rintro ⟨hs, w, hw, hl⟩
    exact ⟨hs, w, hw, by rw [h w hw]; exact hl⟩

def transportLevel (γ : Ω ≃ₐ[L⟮t⟯] Ω) (N : FiniteIntermediateField L t) : FiniteIntermediateField L t :=
  ⟨N.1.map (γ : Ω →ₐ[L⟮t⟯] Ω), by
    have := N.2
    exact LinearEquiv.finiteDimensional (N.1.equivMap (γ : Ω →ₐ[L⟮t⟯] Ω)).toLinearEquiv⟩

theorem mem_transportLevel_iff {γ : Ω ≃ₐ[L⟮t⟯] Ω} {N : FiniteIntermediateField L t} {a : Ω} :
    a ∈ (transportLevel γ N).1 ↔ ∃ x ∈ N.1, γ x = a := by
  simp [transportLevel, IntermediateField.mem_map]

theorem finrank_transportLevel (γ : Ω ≃ₐ[L⟮t⟯] Ω) (N : FiniteIntermediateField L t) :
    finrank L⟮t⟯ (transportLevel γ N).1 = finrank L⟮t⟯ N.1 :=
  ((N.1.equivMap (γ : Ω →ₐ[L⟮t⟯] Ω)).toLinearEquiv.finrank_eq).symm

theorem comparable_transport_iff {γ : Ω ≃ₐ[L⟮t⟯] Ω} {N : FiniteIntermediateField L t} {c c' b b' : NormalizedPlace L t}
    (hc : c.IsPullbackBy γ b) (hc' : c'.IsPullbackBy γ b') :
    NormalizedPlace.MutuallyComparable (transportLevel γ N) c c' ↔ NormalizedPlace.MutuallyComparable N b b' := by
  constructor
  · intro h x hx
    rw [hc x, hc' x]
    exact h _ (mem_transportLevel_iff.mpr ⟨x, hx, rfl⟩)
  · intro h a ha
    obtain ⟨x, hx, rfl⟩ := mem_transportLevel_iff.mp ha
    rw [← hc x, ← hc' x]
    exact h x hx

theorem scaleParameter_transport {γ : Ω ≃ₐ[L⟮t⟯] Ω} {N : FiniteIntermediateField L t} {c b : NormalizedPlace L t} (hc : c.IsPullbackBy γ b) :
    c.positiveOrderInf (transportLevel γ N) = b.positiveOrderInf N := by
  unfold NormalizedPlace.positiveOrderInf
  congr 1
  ext s
  constructor
  · rintro ⟨hs, w, hw, hl⟩
    obtain ⟨x, hx, rfl⟩ := mem_transportLevel_iff.mp hw
    exact ⟨hs, x, hx, by rw [hc x]; exact hl⟩
  · rintro ⟨hs, x, hx, hl⟩
    exact ⟨hs, γ x, mem_transportLevel_iff.mpr ⟨x, hx, rfl⟩, by rw [← hc x]; exact hl⟩

theorem exists_finsupp_scaled_representation {N : FiniteIntermediateField L t} {π : NormalizedPlace L t → Place5 L N.1} (hπ : IsPlaceProjection N π)
    (hpos : ∀ b : NormalizedPlace L t, 0 < b.positiveOrderInf N)
    (hfin : ∀ p : NormalizedPlace L t → Prop, AlmostEverywhereOnPlaces p →
      ∃ s : Finset (NormalizedPlace L t), ∀ b, p b ∨ ∃ b' ∈ s, NormalizedPlace.MutuallyComparable N b b')
    {φ : NormalizedPlace L t → ℝ} (hN : ∀ b b', NormalizedPlace.MutuallyComparable N b b' → φ b = φ b')
    (h0 : AlmostEverywhereOnPlaces fun b => φ b = 0) :
    ∃ Φ : Place5 L N.1 →₀ ℝ, ∀ b, φ b = Φ (π b) * b.positiveOrderInf N := by
  classical
  obtain ⟨hsurj, hAgreement, -⟩ := hπ
  have hσ : ∀ P, π (Function.surjInv hsurj P) = P := Function.surjInv_eq hsurj
  obtain ⟨s, hs⟩ := hfin _ h0
  let f : Place5 L N.1 → ℝ := fun P =>
    φ (Function.surjInv hsurj P) / (Function.surjInv hsurj P).positiveOrderInf N
  have hf : (Function.support f).Finite := by
    refine (s.image π).finite_toSet.subset fun P hP => ?_
    rcases hs (Function.surjInv hsurj P) with h | ⟨b', hb', hS⟩
    · exact (Function.mem_support.mp hP (by simp [f, h])).elim
    · rw [Finset.mem_coe, Finset.mem_image]
      exact ⟨b', hb', ((hσ P).symm.trans ((hAgreement _ _).mpr hS)).symm⟩
  refine ⟨Finsupp.ofSupportFinite f hf, fun b => ?_⟩
  have hS : NormalizedPlace.MutuallyComparable N (Function.surjInv hsurj (π b)) b := (hAgreement _ _).mp (hσ _)
  rw [Finsupp.ofSupportFinite_coe]
  simp only [f]
  rw [hN _ _ hS, scaleParameter_eq_of_comparable3 hS, div_mul_cancel₀ _ (hpos b).ne']

end GaloisTransport

theorem galois_transport_invariance : GaloisInvarianceStep := by
  intro _ _ hR hU hDistBound9 _ truncatedSupportFiber _ hSumAux L Ω _ _ _ t hb γ φ ψ hφ hψ
  classical
  obtain ⟨⟨N, hN⟩, h0⟩ := hφ
  obtain ⟨-, π, hπ⟩ := hR L Ω t hb N
  obtain ⟨-, π', hπ'⟩ := hR L Ω t hb (GaloisTransport.transportLevel γ N)
  obtain ⟨Φ, hΦ⟩ := GaloisTransport.exists_finsupp_scaled_representation hπ (fun b => (hU L Ω t hb N b).1) (truncatedSupportFiber L Ω t hb N) hN h0
  have hsurj := hπ.1
  have hAgreement := hπ.2.1
  have hInvSmul : ∀ b : NormalizedPlace L t, ∃ c : NormalizedPlace L t, c.IsPullbackBy γ b := by
    intro b
    obtain ⟨c, hc⟩ := hDistBound9 L Ω t hb γ.symm b
    exact ⟨c, fun a => by rw [hc (γ a), AlgEquiv.symm_apply_apply]⟩
  choose back hbAux3 using hInvSmul
  let τ : Place5 L N.1 → Place5 L (GaloisTransport.transportLevel γ N).1 := fun P =>
    π' (back (Function.surjInv hsurj P))
  have hτ : ∀ c b, c.IsPullbackBy γ b → π' c = τ (π b) := by
    intro c b hc
    apply (hπ'.2.1 _ _).mpr
    rw [GaloisTransport.comparable_transport_iff hc (hbAux3 _)]
    exact (hAgreement _ _).mp (Function.surjInv_eq hsurj _).symm
  have hτi : Function.Injective τ := by
    intro P Q h
    have h' := (GaloisTransport.comparable_transport_iff (N := N) (hbAux3 _) (hbAux3 _)).mp ((hπ'.2.1 _ _).mp h)
    calc P = π (Function.surjInv hsurj P) := (Function.surjInv_eq hsurj P).symm
      _ = π (Function.surjInv hsurj Q) := (hAgreement _ _).mpr h'
      _ = Q := Function.surjInv_eq hsurj Q
  have hPsiEq8 : ψ = fun c => (Φ.mapDomain τ) (π' c) * c.positiveOrderInf (GaloisTransport.transportLevel γ N) := by
    funext c
    obtain ⟨b, hc⟩ := hDistBound9 L Ω t hb γ c
    rw [hψ c b hc, hΦ b, hτ c b hc, Finsupp.mapDomain_apply_of_injective hτi, GaloisTransport.scaleParameter_transport hc]
  have hPhiEq12 : φ = fun b => Φ (π b) * b.positiveOrderInf N := funext hΦ
  obtain ⟨hs1, hm1⟩ := hSumAux L Ω t hb _ π' hπ' (Φ.mapDomain τ)
  obtain ⟨-, hHalfBound⟩ := hSumAux L Ω t hb N π hπ Φ
  refine ⟨by rw [hPsiEq8]; exact hs1, ?_⟩
  rw [hPsiEq8, hm1, hPhiEq12, hHalfBound, GaloisTransport.finrank_transportLevel,
    Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]

end ArithmeticCore.ValuedFunctionFields
