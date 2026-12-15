/- Reading edition
Shows that maximal partial ring maps have field image and derives a dichotomy between
compatible specialization and a polynomial obstruction over algebraically closed targets.
-/

import P.Arithmetic.M.MaximalGraphsOfPartialRingMaps

noncomputable section
namespace ArithmeticCore.Pipeline.ValuationExtension
open Polynomial

variable {K Ω : Type} [Field K] [Field Ω] {B : Subring K} {g : B →+* Ω}

theorem coe_ne_zero_of_map_ne_zero {s : B} (hs : g s ≠ 0) : (s : K) ≠ 0 := fun e =>
  hs (by rw [show s = 0 from Subtype.ext e, map_zero])

theorem compare_of_coordinate_dependence (hE : IsMaximalPartialHom B g) {s : B} (hs : g s ≠ 0) : (s : K)⁻¹ ∈ B := by
  have s0 := coe_ne_zero_of_map_ne_zero hs
  refine hE _ (g s)⁻¹ fun p hp => ?_
  let _ : Invertible ((s : K)⁻¹) := invertibleOfNonzero (inv_ne_zero s0)
  let _ : Invertible ((g s)⁻¹) := invertibleOfNonzero (inv_ne_zero hs)
  have e1 := eval₂_reflect_mul_pow B.subtype ((s : K)⁻¹) p.natDegree p le_rfl
  rw [hp, invOf_eq_inv, inv_inv] at e1
  have e2 : eval₂ B.subtype (B.subtype s) (reflect p.natDegree p) = 0 :=
    (mul_eq_zero.1 e1).resolve_right (pow_ne_zero _ (inv_ne_zero s0))
  rw [eval₂_at_apply] at e2
  have e3 : eval s (reflect p.natDegree p) = 0 := Subtype.ext e2
  have hEstimate12 := eval₂_reflect_mul_pow g ((g s)⁻¹) p.natDegree p le_rfl
  rw [invOf_eq_inv, inv_inv, eval₂_at_apply, e3, map_zero, zero_mul] at hEstimate12
  exact hEstimate12.symm

theorem map_inv_of_mem {s : B} (h : (s : K)⁻¹ ∈ B) (hs : g s ≠ 0) : g ⟨_, h⟩ = (g s)⁻¹ := by
  refine (eq_inv_of_mul_eq_one_right ?_)
  rw [← map_mul, show s * ⟨_, h⟩ = 1 from Subtype.ext (mul_inv_cancel₀ (coe_ne_zero_of_map_ne_zero hs)), map_one]

def rangeSubfield (hE : IsMaximalPartialHom B g) : Subfield Ω :=
  { g.range with
    inv_mem' := fun x ⟨s, hs⟩ => by
      by_cases h : g s = 0
      · rw [← hs, h, inv_zero]; exact ⟨0, map_zero g⟩
      · exact ⟨⟨_, compare_of_coordinate_dependence hE h⟩, by rw [map_inv_of_mem (compare_of_coordinate_dependence hE h) h, hs]⟩ }

theorem exists_common_root_or_kernel_eval_one [IsAlgClosed Ω] (hE : IsMaximalPartialHom B g) (y : K) :
    (∃ ω, ∀ p : B[X], eval₂ B.subtype y p = 0 → eval₂ g ω p = 0) ∨
      ∃ q : B[X], (∀ i, g (q.coeff i) = 0) ∧ eval₂ B.subtype y q = 1 := by
  set k' := rangeSubfield hE
  let g' : B →+* k' := g.codRestrict k' fun b => ⟨b, rfl⟩
  have exists_real_period_pair : Function.Surjective g' := fun ⟨_, b, rfl⟩ => ⟨b, rfl⟩
  have hg : ∀ b, (g' b : Ω) = g b := fun _ => rfl
  have mm : ∀ p : B[X], (p.map g').map k'.subtype = p.map g := fun p => by
    rw [Polynomial.map_map]; rfl
  set I := RingHom.ker (eval₂RingHom B.subtype y)
  by_cases hI : I.map (mapRingHom g') = ⊤
  · right
    obtain ⟨p, hp, e⟩ := (Ideal.mem_map_iff_of_surjective _ (map_surjective g' exists_real_period_pair)).1
      (hI ▸ Submodule.mem_top : (1 : k'[X]) ∈ I.map (mapRingHom g'))
    refine ⟨1 - p, fun i => ?_, ?_⟩
    · rw [← hg, ← coeff_map, Polynomial.map_sub, Polynomial.map_one, ← coe_mapRingHom, e, sub_self]
      rfl
    · have : eval₂ B.subtype y p = 0 := hp
      rw [eval₂_sub, eval₂_one, this, sub_zero]
  · left
    set f := Submodule.IsPrincipal.generator (I.map (mapRingHom g'))
    have hSpan : Ideal.span {f} = I.map (mapRingHom g') := Ideal.span_singleton_generator _
    have nu : ¬ IsUnit f := fun u => hI (by rw [← hSpan, Ideal.span_singleton_eq_top.2 u])
    obtain ⟨ω, hω⟩ : ∃ ω, (f.map k'.subtype).IsRoot ω := by
      by_cases hfNeZero3 : f = 0
      · exact ⟨0, by simp [hfNeZero3]⟩
      · refine IsAlgClosed.exists_root _ ?_
        rw [degree_map]
        exact (degree_pos_of_ne_zero_of_nonunit hfNeZero3 nu).ne'
    refine ⟨ω, fun p hp => ?_⟩
    have m : mapRingHom g' p ∈ Ideal.span {f} := hSpan ▸ Ideal.mem_map_of_mem _ hp
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 m
    have : p.map g = (c * f).map k'.subtype := by rw [hc, ← mm]; rfl
    rw [← eval_map, this, Polynomial.map_mul, eval_mul, hω.eq_zero, mul_zero]

end ArithmeticCore.Pipeline.ValuationExtension
