/- Reading edition
Relates p-torsion points from a complex uniformization to algebraic points on a curve over
algebraic numbers, identifying their coordinates with ℘ and ℘′ values and tracking Galois
conjugation.
-/

module
public import P.Consequences.U.UniformizationAndGaloisStatements
public import P.Consequences.T.TorsionPointInjectivityModLattice

@[expose] public section

namespace ArithmeticResults.EllipticTorsionTheory.AnalyticTorsion

open StatementData Matrix WeierstrassCurve

namespace TorsionCoordinateGalois

variable {n : ℕ} [NeZero n]

theorem int_comb_mem_lattice (Λ : PeriodPair) (m k : ℤ) : m • Λ.ω₁ + k • Λ.ω₂ ∈ Λ.lattice :=
  Submodule.mem_span_pair.2 ⟨m, k, rfl⟩

theorem int_div_sub_torsion_point_mem (Λ : PeriodPair) (c : Fin 2 → ℤ) :
    (c 0 * Λ.ω₁ + c 1 * Λ.ω₂) / n - torsionLift Λ (fun i => (c i : ZMod n)) ∈ Λ.lattice := by
  have hWitness : ∀ i, (((c i : ZMod n).val : ℕ) : ℂ) = c i - n * ((c i / n : ℤ) : ℂ) := by
    intro i
    have hz : (((c i : ZMod n).val : ℕ) : ℤ) = c i - n * (c i / n) := by
      rw [ZMod.val_intCast, Int.emod_def]
    have := congrArg (Int.cast : ℤ → ℂ) hz
    push_cast at this
    exact this
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have key : (c 0 * Λ.ω₁ + c 1 * Λ.ω₂) / n - torsionLift Λ (fun i => (c i : ZMod n)) =
      (c 0 / n : ℤ) • Λ.ω₁ + (c 1 / n : ℤ) • Λ.ω₂ := by
    simp only [torsionLift, hWitness, zsmul_eq_mul]
    field_simp
    ring
  rw [key]
  exact int_comb_mem_lattice Λ _ _

theorem torsion_lift_add_sub_mem_lattice (Λ : PeriodPair) (a b : Fin 2 → ZMod n) :
    torsionLift Λ a + torsionLift Λ b - torsionLift Λ (a + b) ∈ Λ.lattice := by
  have h := int_div_sub_torsion_point_mem (n := n) Λ (fun i => ((a i).val : ℤ) + (b i).val)
  have hc : (fun i => ((((a i).val : ℤ) + (b i).val : ℤ) : ZMod n)) = a + b := by
    funext i
    simp
  simp only [hc] at h
  convert h using 2
  simp only [torsionLift]
  push_cast
  ring

theorem nsmul_torsion_point_mem_lattice (Λ : PeriodPair) (a : Fin 2 → ZMod n) :
    n • torsionLift Λ a ∈ Λ.lattice := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have key : n • torsionLift Λ a = ((a 0).val : ℤ) • Λ.ω₁ + ((a 1).val : ℤ) • Λ.ω₂ := by
    simp only [torsionLift, nsmul_eq_mul, zsmul_eq_mul]
    push_cast
    field_simp
  rw [key]
  exact int_comb_mem_lattice Λ _ _

theorem exists_torsion_hom_of_kernel {G : Type*} [AddCommGroup G] (Λ : PeriodPair) (φ : ℂ →+ G)
    (hKer : ∀ z, φ z = 0 ↔ z ∈ Λ.lattice) (n : ℕ) [NeZero n] :
    ∃ ψ : (Fin 2 → ZMod n) →+ G, ∀ a, ψ a = φ (torsionLift Λ a) :=
  ⟨AddMonoidHom.mk' (fun a => φ (torsionLift Λ a)) fun a b => by
    have h := (hKer _).2 (torsion_lift_add_sub_mem_lattice Λ a b)
    rw [map_sub, map_add, sub_eq_zero] at h
    exact h.symm, fun _ => rfl⟩

noncomputable def complexPointMap (W : WeierstrassCurve AlgebraicNumbers2) :
    W.toAffine.Point →+ (W.map (algebraMap AlgebraicNumbers2 ℂ)).toAffine.Point :=
  WeierstrassCurve.Affine.Point.map (W' := W) (S := AlgebraicNumbers2) (Algebra.ofId AlgebraicNumbers2 ℂ)

theorem complex_embedding_injective (W : WeierstrassCurve AlgebraicNumbers2) : Function.Injective (complexPointMap W) :=
  WeierstrassCurve.Affine.Point.map_injective _

theorem prime_torsion_mem_range (hLeT : TorsionCoordsAlgebraic) {W : WeierstrassCurve AlgebraicNumbers2} (hΔ : W.Δ ≠ 0)
    {q : ℕ} (hq : q.Prime) (P : (W.map (algebraMap AlgebraicNumbers2 ℂ)).toAffine.Point) (hP : q • P = 0) :
    P ∈ (complexPointMap W).range := by
  rcases P with _ | ⟨x, y, h⟩
  · exact ⟨0, map_zero _⟩
  · obtain ⟨⟨x', rfl⟩, y', rfl⟩ := hLeT W q x y h hΔ hq hP
    exact ⟨.some x' y' ((WeierstrassCurve.Affine.baseChange_nonsingular (W :=
        W) (Algebra.ofId AlgebraicNumbers2 ℂ).injective x' y').mp h), rfl⟩

theorem exists_lift_of_mem_complex_point_range {G : Type*} [AddCommGroup G] {W : WeierstrassCurve AlgebraicNumbers2}
    (ψ : G →+ (W.map (algebraMap AlgebraicNumbers2 ℂ)).toAffine.Point) (hψ : ∀ g, ψ g ∈ (complexPointMap W).range) :
    ∃ e : G →+ W.toAffine.Point, ∀ g, complexPointMap W (e g) = ψ g := by
  let E := AddMonoidHom.ofInjective (complex_embedding_injective W)
  refine ⟨E.symm.toAddMonoidHom.comp (ψ.codRestrict _ hψ), fun g => ?_⟩
  have := congrArg Subtype.val (E.apply_symm_apply ⟨ψ g, hψ g⟩)
  simp only [E, AddMonoidHom.ofInjective_apply] at this
  exact this

noncomputable def shiftedXCoord2 {W : WeierstrassCurve AlgebraicNumbers2} : W.toAffine.Point → AlgebraicNumbers2
  | .zero => 0
  | .some x _ _ => x + W.b₂ / 12

noncomputable def weierstrassYCoord {W : WeierstrassCurve AlgebraicNumbers2} : W.toAffine.Point → AlgebraicNumbers2
  | .zero => 0
  | .some x y _ => 2 * y + W.a₁ * x + W.a₃


theorem coords_eq_weierstrass_values {W : WeierstrassCurve AlgebraicNumbers2} {Λ : PeriodPair}
    {φ : ℂ →+ (W.map (algebraMap AlgebraicNumbers2 ℂ)).toAffine.Point} (hKer : ∀ z, φ z = 0 ↔ z ∈ Λ.lattice)
    (hVal2 : ∀ z ∉ Λ.lattice, ∃ h, φ z = .some (Λ.weierstrassP z - (W.map (algebraMap AlgebraicNumbers2 ℂ)).b₂ / 12)
      ((Λ.derivWeierstrassP z - (W.map (algebraMap AlgebraicNumbers2 ℂ)).a₁ *
        (Λ.weierstrassP z - (W.map (algebraMap AlgebraicNumbers2 ℂ)).b₂ / 12) -
          (W.map (algebraMap AlgebraicNumbers2 ℂ)).a₃) / 2) h)
    {P : W.toAffine.Point} {z : ℂ} (hPz : complexPointMap W P = φ z) :
    (shiftedXCoord2 P : ℂ) = Λ.weierstrassP z ∧ (weierstrassYCoord P : ℂ) = Λ.derivWeierstrassP z := by
  by_cases hz : z ∈ Λ.lattice
  · have hP : P = 0 := complex_embedding_injective W (by rw [hPz, map_zero, (hKer z).2 hz])
    subst hP
    exact ⟨(Λ.weierstrassP_coe ⟨z, hz⟩).symm, (Λ.derivWeierstrassP_coe ⟨z, hz⟩).symm⟩
  · obtain ⟨h, hφ⟩ := hVal2 z hz
    rcases P with _ | ⟨x, y, hxy⟩
    · exact absurd ((hKer z).1 (hPz.symm.trans (map_zero _))) hz
    · rw [hφ] at hPz
      change WeierstrassCurve.Affine.Point.some (algebraMap AlgebraicNumbers2 ℂ x) (algebraMap AlgebraicNumbers2 ℂ y) _ = _
        at hPz
      obtain ⟨hx, hy⟩ := WeierstrassCurve.Affine.Point.some.inj hPz
      rw [map_b₂] at hx hy
      rw [map_a₁, map_a₃] at hy
      change algebraMap AlgebraicNumbers2 ℂ (x + W.b₂ / 12) = _ ∧
        algebraMap AlgebraicNumbers2 ℂ (2 * y + W.a₁ * x + W.a₃) = _
      simp only [map_add, map_mul, map_div₀, map_ofNat]
      constructor
      · linear_combination hx
      · linear_combination 2 * hy + algebraMap AlgebraicNumbers2 ℂ W.a₁ * hx

theorem galois_conj_coords {W : WeierstrassCurve AlgebraicNumbers2} {σ : AlgebraicNumbers2 ≃ₐ[ℚ] AlgebraicNumbers2}
    (hW : W.map (σ : AlgebraicNumbers2 →+* AlgebraicNumbers2) = W) {P Q : W.toAffine.Point} (hPQ : GaloisPointRelated σ P Q) :
    σ (shiftedXCoord2 P) = shiftedXCoord2 Q ∧ σ (weierstrassYCoord P) = weierstrassYCoord Q := by
  have hb : σ W.b₂ = W.b₂ := by simpa using congrArg WeierstrassCurve.b₂ hW
  have h1 : σ W.a₁ = W.a₁ := by simpa using congrArg WeierstrassCurve.a₁ hW
  have h3 : σ W.a₃ = W.a₃ := by simpa using congrArg WeierstrassCurve.a₃ hW
  rcases hPQ with ⟨rfl, rfl⟩ | ⟨x, y, h, h', rfl, rfl⟩
  · exact ⟨map_zero σ, map_zero σ⟩
  · simp only [shiftedXCoord2, weierstrassYCoord, map_add, map_mul, map_div₀, map_ofNat, hb, h1, h3]
    exact ⟨trivial, trivial⟩

end TorsionCoordinateGalois

open TorsionCoordinateGalois in
theorem torsion_galois_coords_holds : TorsionCoordinateGalois := by
  intro hUniformization6 hLeT hAdd W Λ p _ hΔ hp hL
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨φ, hsurj, hKer, hVal2⟩ := hUniformization6 _ Λ hL
  have hrange : ∀ (q : ℕ) [NeZero q], q.Prime → ∀ a : Fin 2 → ZMod q,
      φ (torsionLift Λ a) ∈ (complexPointMap W).range := fun q _ hq a =>
    prime_torsion_mem_range hLeT hΔ hq _ (by rw [← map_nsmul, (hKer _).2 (nsmul_torsion_point_mem_lattice Λ a)])
  obtain ⟨ψ, hψ⟩ := exists_torsion_hom_of_kernel Λ φ hKer p
  obtain ⟨χ, hχ⟩ := exists_torsion_hom_of_kernel Λ φ hKer 2
  obtain ⟨e, he⟩ := exists_lift_of_mem_complex_point_range ψ fun a => hψ a ▸ hrange p Fact.out a
  obtain ⟨T, hT⟩ := exists_lift_of_mem_complex_point_range χ fun h => hχ h ▸ hrange 2 Nat.prime_two h
  have hsum : ∀ h a, complexPointMap W (T h + e a) = φ (halfPeriodAddTorsionLift Λ h a) := by
    intro h a
    rw [map_add, hT, he, hχ, hψ, halfPeriodAddTorsionLift, map_add]
  refine ⟨e, fun h a => shiftedXCoord2 (T h + e a), fun h a => weierstrassYCoord (T h + e a), ?_, ?_,
    fun h a => coords_eq_weierstrass_values hKer hVal2 (hsum h a), ?_⟩
  · intro a b hab
    have hab' := congrArg (complexPointMap W) hab
    rw [he, he, hψ, hψ] at hab'
    exact torsion_point_injective p Λ a b ((hKer _).1 (by rw [map_sub, hab', sub_self]))
  · intro P hP
    obtain ⟨z, hz⟩ := hsurj (complexPointMap W P)
    have hpz : p • z ∈ Λ.lattice := by
      rw [← hKer, map_nsmul, hz, ← map_nsmul, hP, map_zero]
    obtain ⟨m, k, hAuxBound6⟩ := Submodule.mem_span_pair.1 hpz
    have hn : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne p)
    have hzeq : z = (m * Λ.ω₁ + k * Λ.ω₂) / p := by
      rw [zsmul_eq_mul, zsmul_eq_mul, nsmul_eq_mul] at hAuxBound6
      rw [eq_div_iff hn]
      linear_combination -hAuxBound6
    have hsub := int_div_sub_torsion_point_mem (n := p) Λ ![m, k]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hsub
    rw [← hzeq] at hsub
    refine ⟨fun i => ((![m, k] i : ℤ) : ZMod p), complex_embedding_injective W ?_⟩
    rw [he, hψ, ← hz]
    have h0 := (hKer _).2 hsub
    rw [map_sub, sub_eq_zero] at h0
    exact h0.symm
  · intro σ g hW hfix hsend h a
    have h2 : 2 • T h = 0 := complex_embedding_injective W (by
      rw [map_nsmul, hT, hχ, ← map_nsmul, (hKer _).2 (nsmul_torsion_point_mem_lattice Λ h), map_zero])
    have hFixedSmul2 : GaloisPointRelated σ (T h) (T h) := by
      rcases hTLeH : T h with _ | ⟨u, v, huv⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · rw [hTLeH] at h2
        obtain ⟨hu, hWitness⟩ := hfix u v huv h2
        exact Or.inr ⟨u, v, huv, by rw [hu, hWitness]; exact huv, rfl, by simp only [hu, hWitness]⟩
    exact galois_conj_coords hW (hAdd W σ hW _ _ _ _ hFixedSmul2 (hsend a))

end ArithmeticResults.EllipticTorsionTheory.AnalyticTorsion
