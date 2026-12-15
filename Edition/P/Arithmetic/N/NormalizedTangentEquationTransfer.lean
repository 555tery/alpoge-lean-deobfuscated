/- Reading edition
Uses bounded polynomial identities in extended box coordinates to transfer tangent
equations, coordinate normalization and invertibility of the selected determinant.
-/

module
public import P.Arithmetic.A.AdmissibleNamedPointTransfer
public import P.Vojta.I.IntegerPolynomialBoundProperties

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.TransferCertificate
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses ArithmeticCore.One ArithmeticCore.V.Vojta.PolynomialBoundProperties
open Fintype (card)

namespace TangentAndSpanTransfer

variable {σ Φ ψ Ξ : Type} {s r r' : ℕ} {𝓛 : RationalPolynomialData σ r}
  {𝒩 : EncodesPermutation σ s 𝓛.s r r' Φ ψ} {nm : Ξ → Φ}

abbrev TangentVariable (𝓛 : RationalPolynomialData σ r) (s r' : ℕ) (Ξ : Type) : Type := 𝓛.γ ⊕ (Incidence (σ ⊕ Fin r) s 𝓛.s r' ⊕ Ξ)

def tangentVariableValues (𝓛 : RationalPolynomialData σ r) {S : Type} (d : 𝓛.γ → S) (w : GaussianRayData (σ ⊕ Fin r) s 𝓛.s r' S) (t : Ξ → S) :
    TangentVariable 𝓛 s r' Ξ → S :=
  Sum.elim d (Sum.elim (boxCoord w) t)

open Classical in
def namedBoxCoordPoly2 (𝒩 : EncodesPermutation σ s 𝓛.s r r' Φ ψ) (nm : Ξ → Φ) (k : Incidence (σ ⊕ Fin r) s 𝓛.s r') :
    MvPolynomial (𝓛.γ ⊕ Ξ) ℤ :=
  (boxCoord 𝒩.name k).elim 0 fun φ => if h : φ ∈ Set.range nm then X (.inr h.choose) else 0

def namedTangentSubst (𝒩 : EncodesPermutation σ s 𝓛.s r r' Φ ψ) (nm : Ξ → Φ) : TangentVariable 𝓛 s r' Ξ → MvPolynomial (𝓛.γ ⊕ Ξ) ℤ :=
  Sum.elim (X ∘ .inl) (Sum.elim (namedBoxCoordPoly2 𝒩 nm) (X ∘ .inr))

theorem box_coord_map {ι S S' : Type} {s s' r' : ℕ} (f : S → S') (z : GaussianRayData ι s s' r' S) (k : Incidence ι s s' r') :
    boxCoord (z.map f) k = f (boxCoord z k) := by
  rcases k with l | ⟨l, a⟩ | ⟨l, a⟩ | ⟨l, a⟩ <;> rfl

theorem bounded_named_box_coord_poly2 (k : Incidence (σ ⊕ Fin r) s 𝓛.s r') : Bounded2 1 (namedBoxCoordPoly2 𝒩 nm k) := by
  unfold namedBoxCoordPoly2
  cases boxCoord 𝒩.name k with
  | none => exact bounded_zero 1
  | some φ =>
    dsimp only [Option.elim]
    split_ifs
    exacts [bounded_X _, bounded_zero 1]

theorem aeval_named_box_coord_poly (hn : ∀ k φ, boxCoord 𝒩.name k = some φ → φ ∈ Set.range nm) {S : Type} [CommRing S]
    (d : 𝓛.γ → S) (w : Φ → S) (k : Incidence (σ ⊕ Fin r) s 𝓛.s r') :
    aeval (Sum.elim d (w ∘ nm)) (namedBoxCoordPoly2 𝒩 nm k) = boxCoord (𝒩.name.map fun o => o.elim 0 w) k := by
  rw [box_coord_map]
  unfold namedBoxCoordPoly2
  cases hk : boxCoord 𝒩.name k with
  | none => simp
  | some φ =>
    have hφ := hn k φ hk
    simp only [Option.elim, hφ, ↓reduceDIte, aeval_X, Sum.elim_inr, Function.comp_apply, hφ.choose_spec]

theorem aeval_named_tangent_subst (hn : ∀ k φ, boxCoord 𝒩.name k = some φ → φ ∈ Set.range nm) {S : Type} [CommRing S]
    (d : 𝓛.γ → S) (w : Φ → S) (H : MvPolynomial (TangentVariable 𝓛 s r' Ξ) ℤ) :
    aeval (Sum.elim d (w ∘ nm)) (aeval (namedTangentSubst 𝒩 nm) H) =
      aeval (tangentVariableValues 𝓛 d (𝒩.name.map fun o => o.elim 0 w) (w ∘ nm)) H := by
  rw [aeval_eq_bind₁, aeval_bind₁]
  refine congrArg (fun f => aeval f H) (funext fun i => ?_)
  rcases i with k | k | p
  · simp [namedTangentSubst, tangentVariableValues]
  · simp [namedTangentSubst, tangentVariableValues, aeval_named_box_coord_poly hn]
  · simp [namedTangentSubst, tangentVariableValues]

theorem tangent_bounds_le_transfer_size_bound (g W D l' : ℕ) {N n : ℕ} (hn : n ≤ N) :
    2 * (2 + 1) ≤ transferPolynomialSizeBound N g W D l' ∧ 2 * (2 * g + (1 + 1) + n + 1) ≤ transferPolynomialSizeBound N g W D l' ∧
      2 * (n * (1 + n) + 1 + 1) ≤ transferPolynomialSizeBound N g W D l' := by
  unfold transferPolynomialSizeBound liftedSizeBound2
  have h1 : n * (1 + n) ≤ N * N + N := by nlinarith
  have h2 : 2 * g + N + 2 ≤ (N + 1) * (2 * g + N + 2) := by nlinarith
  refine ⟨?_, ?_, ?_⟩ <;> omega

variable [Fintype σ] [DecidableEq σ] {δ g W D l' : ℕ} {x : σ ⊕ Fin r → ℚ} {V : Matrix σ (σ ⊕ Fin r) ℚ} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ}
  {ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ} {q : Φ → ℚ} {S : Type} [CommRing S] {c : 𝓛.γ → S} {v : Φ → S}

theorem transfer (h : CoordinateTransferData 𝓛 𝒩 δ g W D l' x V A ν q nm)
    (hI : BoundedVanishingTransfer (transferPolynomialSizeBound (card σ + r) g W D l') (Sum.elim 𝓛.c (q ∘ nm)) (Sum.elim c (v ∘ nm)))
    {b : ℕ} {P Q : MvPolynomial (TangentVariable 𝓛 s r' Ξ) ℤ} (hP : Bounded2 b P) (hQ : Bounded2 b Q)
    (hb : 2 * (b + 1) ≤ transferPolynomialSizeBound (card σ + r) g W D l')
    (h0 : aeval (tangentVariableValues 𝓛 𝓛.c (normalizedColumnExchange 𝒩.ε x V A ν) (q ∘ nm)) P =
      aeval (tangentVariableValues 𝓛 𝓛.c (normalizedColumnExchange 𝒩.ε x V A ν) (q ∘ nm)) Q) :
    aeval (tangentVariableValues 𝓛 c (𝒩.name.map fun o => o.elim 0 v) (v ∘ nm)) P =
      aeval (tangentVariableValues 𝓛 c (𝒩.name.map fun o => o.elim 0 v) (v ∘ nm)) Q := by
  have hB : Bounded2 (b + 1) (P - Q) := sub_eq_add_neg P Q ▸ bounded_add2 hP (bounded_neg2 hQ)
  have hS := bounded_aeval hB (namedTangentSubst 𝒩 nm) fun i => by
    rcases i with k | k | p
    exacts [bounded_X _, bounded_named_box_coord_poly2 k, bounded_X _]
  have := hI _ (polynomial_bound_mono (by rw [mul_one]; omega) hS) (by
    rw [aeval_named_tangent_subst h.named, h.names, map_sub, h0, sub_self])
  rw [aeval_named_tangent_subst h.named, map_sub] at this
  exact sub_eq_zero.mp this

def embedCoordVars {κ : Type} (j : κ → σ ⊕ Fin r) : 𝓛.γ ⊕ κ → TangentVariable 𝓛 s r' Ξ :=
  Sum.map id fun l => .inl (.inl (j l))

omit [Fintype σ] [DecidableEq σ] in
theorem aeval_rename_include_point_variables {κ T : Type} [CommRing T] (j : κ → σ ⊕ Fin r) (d : 𝓛.γ → T)
    (w : GaussianRayData (σ ⊕ Fin r) s 𝓛.s r' T) (t : Ξ → T) (P : MvPolynomial (𝓛.γ ⊕ κ) ℤ) :
    aeval (tangentVariableValues 𝓛 d w t) (rename (embedCoordVars j) P) = evaluationHom2 d (w.x ∘ j) P := by
  rw [aeval_rename, aeval_def, algebraMap_int_eq]
  exact congrArg (fun f => eval₂ (Int.castRingHom T) f P) (funext fun i => by rcases i with k | l <;> rfl)

theorem dualValuation (h : CoordinateTransferData 𝓛 𝒩 δ g W D l' x V A ν q nm)
    (hI : BoundedVanishingTransfer (transferPolynomialSizeBound (card σ + r) g W D l') (Sum.elim 𝓛.c (q ∘ nm)) (Sum.elim c (v ∘ nm))) (a b : Fin s) :
    (𝒩.name.map fun o => o.elim 0 v).x (.inl (𝒩.ε b)) * (𝒩.name.map fun o => o.elim 0 v).V (.inl (𝒩.ε b)) a =
      if a = b then 1 else 0 := by
  have hC : Bounded2 2 (if a = b then 1 else 0 : MvPolynomial (TangentVariable 𝓛 s r' Ξ) ℤ) := by
    split_ifs
    exacts [by simpa using bounded_c_of_nat_abs_le (σ := TangentVariable 𝓛 s r' Ξ) (g := 2) (m := 1) (by norm_num), bounded_zero 2]
  have h1 := transfer h hI (P := X (.inr (.inl (.inl (.inl (𝒩.ε b))))) * X (.inr (.inl (.inr (.inl (.inl (𝒩.ε b), a))))))
    (bounded_mul44 (bounded_X _) (bounded_X _)) hC (tangent_bounds_le_transfer_size_bound g W D l' (Nat.zero_le _)).1 (by
      have := h.point.ne_zero (.inl (𝒩.ε b))
      split_ifs with hab
      · simp [tangentVariableValues, boxCoord, normalizedColumnExchange, h.point.dual, hab, this]
      · simp [tangentVariableValues, boxCoord, normalizedColumnExchange, h.point.dual, hab])
  split_ifs at h1 ⊢ <;> simpa [tangentVariableValues, boxCoord] using h1

theorem normalized_tangent_equation_transfer (h : CoordinateTransferData 𝓛 𝒩 δ g W D l' x V A ν q nm)
    (hI : BoundedVanishingTransfer (transferPolynomialSizeBound (card σ + r) g W D l') (Sum.elim 𝓛.c (q ∘ nm)) (Sum.elim c (v ∘ nm)))
    {κ : Type} [Fintype κ] (j : κ → σ ⊕ Fin r) (hκ : card κ ≤ card σ + r) (R : MvPolynomial (𝓛.γ ⊕ κ) ℤ)
    (hR : Bounded2 g R) (col : κ → Incidence (σ ⊕ Fin r) s 𝓛.s r') (u : κ → ℚ)
    (hu : ∑ l, evaluationHom2 𝓛.c (x ∘ j) (pderiv (.inr l) R) * u l = 0)
    (hcol : ∀ l, boxCoord (normalizedColumnExchange 𝒩.ε x V A ν) (col l) = u l / x (j l)) :
    ∑ l, evaluationHom2 c ((𝒩.name.map fun o => o.elim 0 v).x ∘ j) (pderiv (.inr l) R) *
      ((𝒩.name.map fun o => o.elim 0 v).x (j l) * boxCoord (𝒩.name.map fun o => o.elim 0 v) (col l)) = 0 := by
  have key : ∀ {T : Type} [CommRing T] (d : 𝓛.γ → T) (w : GaussianRayData (σ ⊕ Fin r) s 𝓛.s r' T) (t : Ξ → T),
      aeval (tangentVariableValues 𝓛 d w t) (∑ l, rename (embedCoordVars (s := s) (r' := r') (Ξ := Ξ) j) (pderiv (.inr l) R) *
        (X (.inr (.inl (.inl (j l)))) * X (.inr (.inl (col l))))) =
      ∑ l, evaluationHom2 d (w.x ∘ j) (pderiv (.inr l) R) * (w.x (j l) * boxCoord w (col l)) := by
    intro T _ d w t
    simp only [map_sum, map_mul, aeval_X, aeval_rename_include_point_variables]
    rfl
  have hB := bounded_sum14 Finset.univ _ fun l (_ : l ∈ Finset.univ) =>
    bounded_mul44 (bounded_rename25 (bounded_pderiv hR (.inr l)) (embedCoordVars (s := s) (r' := r') (Ξ := Ξ) j))
      (bounded_mul44 (bounded_X (.inr (.inl (.inl (j l))) : TangentVariable 𝓛 s r' Ξ)) (bounded_X (.inr (.inl (col l)) : TangentVariable 𝓛 s r' Ξ)))
  rw [Finset.card_univ] at hB
  have h1 := transfer h hI hB (bounded_zero _) (tangent_bounds_le_transfer_size_bound g W D l' hκ).2.1 (by
    rw [key, map_zero]
    refine (Finset.sum_congr rfl fun l _ => ?_).trans hu
    have := h.point.ne_zero (j l)
    rw [hcol]
    change _ * (x (j l) * (u l / x (j l))) = _
    congr 1
    field_simp)
  rwa [key, map_zero] at h1

theorem span_bounded_elements_eq_top (h : CoordinateTransferData 𝓛 𝒩 δ g W D l' x V A ν q nm)
    (hI : BoundedVanishingTransfer (transferPolynomialSizeBound (card σ + r) g W D l') (Sum.elim 𝓛.c (q ∘ nm)) (Sum.elim c (v ∘ nm)))
    (hWitness : ∀ φ, IsUnit (v φ)) :
    IsUnit (Matrix.of fun i j => Sum.elim ((𝒩.name.map fun o => o.elim 0 v).A (.inl i))
      ((𝒩.name.map fun o => o.elim 0 v).ν (.inl i)) (𝒩.span j)).det := by
  obtain ⟨p, hp⟩ := h.span
  let M : Matrix σ σ (MvPolynomial (TangentVariable 𝓛 s r' Ξ) ℤ) := Matrix.of fun i j =>
    X (.inr (.inl ((𝒩.span j).elim (fun a => .inr (.inr (.inl (.inl i, a)))) fun b => .inr (.inr (.inr (.inl i, b))))))
  have key : ∀ {T : Type} [CommRing T] (d : 𝓛.γ → T) (w : GaussianRayData (σ ⊕ Fin r) s 𝓛.s r' T) (t : Ξ → T),
      aeval (tangentVariableValues 𝓛 d w t) M.det = (Matrix.of fun i j => Sum.elim (w.A (.inl i)) (w.ν (.inl i)) (𝒩.span j)).det := by
    intro T _ d w t
    rw [AlgHom.map_det]
    congr 1
    ext i j
    simp only [M, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, aeval_X]
    cases 𝒩.span j <;> rfl
  have h1 := transfer h hI (P := X (.inr (.inr p))) (b := card σ * (1 + card σ) + 1)
    (polynomial_bound_mono (by omega) (bounded_X _)) (polynomial_bound_mono (by omega) (bounded_det M fun _ _ => bounded_X _))
    (tangent_bounds_le_transfer_size_bound g W D l' (Nat.le_add_right _ r)).2.2 (by rw [key, aeval_X]; exact hp)
  rw [key, aeval_X] at h1
  rw [← h1]
  exact hWitness (nm p)

end TangentAndSpanTransfer

theorem normalized_tangent_transfer : TangentAndSpanTransfer := by
  intro _ σ Φ ψ Ξ S _ _ _ s r r' δ g W D l' 𝓛 𝒩 x V A ν q nm c v h hI hWitness
  refine ⟨fun a b => TangentAndSpanTransfer.dualValuation h hI a b, fun a i => ?_, fun a i => ?_, fun a i => ?_, fun a i hi => ?_,
    TangentAndSpanTransfer.span_bounded_elements_eq_top h hI hWitness⟩
  · exact TangentAndSpanTransfer.normalized_tangent_equation_transfer h hI id (by simp) (𝓛.ρ i) (h.size.2.2 i) (fun l => .inr (.inl (l, a))) (V (𝒩.ε a))
      (h.point.tangent _ i) fun _ => rfl
  · exact TangentAndSpanTransfer.normalized_tangent_equation_transfer h hI id (by simp) (𝓛.ρ i) (h.size.2.2 i) (fun l => .inr (.inr (.inl (l, a)))) (A a)
      ((h.point.hSolutions2 a).1 i) fun _ => rfl
  · exact TangentAndSpanTransfer.normalized_tangent_equation_transfer h hI id (by simp) (𝓛.ρ i) (h.size.2.2 i) (fun l => .inr (.inr (.inr (l, a)))) (ν a)
      (h.normal a i) fun _ => rfl
  · exact TangentAndSpanTransfer.normalized_tangent_equation_transfer h hI Sum.inl (Nat.le_add_right _ r) (𝓛.R i) (h.size.2.1 i)
      (fun l => .inr (.inr (.inl (.inl l, a)))) (fun l => A a (.inl l)) ((h.point.hSolutions2 a).2 i hi) fun _ => rfl

end ArithmeticCore.ExtendedVars.PrimeDefects.TransferCertificate
