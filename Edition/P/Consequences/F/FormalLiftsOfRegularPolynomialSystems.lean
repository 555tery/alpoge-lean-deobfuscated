/- Reading edition
Constructs formal power series solutions at a regular point and proves that their fraction
field images specialize to the point with algebraically independent free coordinates.
-/

module
public import P.Vojta.E.EffectiveGrowthAndPolynomialPredicates
public import P.Consequences.F.FormalImplicitFunctionsByOrderFiltration

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2
open MvPolynomial

private theorem map_aeval_of_commutes3 {R A B σ : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (φ : A →+* B) (hφ : ∀ r, φ (algebraMap R A r) = algebraMap R B r)
    (g : σ → A) (P : MvPolynomial σ R) : φ (aeval g P) = aeval (fun s => φ (g s)) P := by
  rw [map_aeval, show φ.comp (algebraMap R A) = algebraMap R B from RingHom.ext hφ]
  rfl

private theorem aeval_X_eq_map_rat {F σ : Type*} [Field F] [CharZero F] (P : MvPolynomial σ ℚ) :
    aeval (X : σ → MvPolynomial σ F) P = map (algebraMap ℚ F) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [MvPolynomial.algebraMap_apply]
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P s hP => simp [hP]

theorem exists_formal_lift_of_regular_system {ι F : Type} [Fintype ι] [Field F] (T : Finset ι)
    (ρ : ι → MvPolynomial ι ℤ) (x : ι → F) (hx : ArithmeticCore.V.Vojta.IsRegularSystemAt T ρ x) :
    ∃ w : ι → MvPowerSeries T F, (∀ l, MvPowerSeries.constantCoeff (w l) = x l) ∧
      (∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t) ∧
      ∀ i ∉ T, aeval w (ρ i) = 0 := by
  classical
  obtain ⟨hZeroTerm, hinj⟩ := hx
  let eT : Fin T.card ≃ T := T.equivFin.symm
  let hCancel3 : Fin (Fintype.card {i // i ∉ T}) ≃ {i // i ∉ T} := (Fintype.equivFin _).symm
  let e : Fin T.card ⊕ Fin (Fintype.card {i // i ∉ T}) ≃ ι :=
    (Equiv.sumCongr eT hCancel3).trans (Equiv.sumCompl (· ∈ T))
  have hEOverT : ∀ s, e (Sum.inl s) = eT s := fun _ => rfl
  have heN : ∀ k, e (Sum.inr k) = hCancel3 k := fun _ => rfl
  have heSymmInl2 : ∀ t : T, e.symm t = Sum.inl (eT.symm t) := fun t =>
    e.symm_apply_eq.mpr (by rw [hEOverT, Equiv.apply_symm_apply])
  let z : Fin T.card ⊕ Fin (Fintype.card {i // i ∉ T}) → F := x ∘ e
  have hzE : z ∘ e.symm = x := funext fun l => by simp [z]
  let f : Fin (Fintype.card {i // i ∉ T}) →
      MvPolynomial (Fin T.card ⊕ Fin (Fintype.card {i // i ∉ T})) F :=
    fun j => rename e.symm (map (algebraMap ℤ F) (ρ (hCancel3 j)))
  have heval : ∀ g : MvPolynomial ι ℤ,
      eval z (rename e.symm (map (algebraMap ℤ F) g)) = aeval x g := by
    intro g
    rw [eval_rename, hzE, ← aeval_map_algebraMap F x g]
    rfl
  have hz : ∀ j, eval z (f j) = 0 := fun j => by rw [heval]; exact hZeroTerm _ (hCancel3 j).2
  have hentry : ∀ j k,
      eval z (pderiv (Sum.inr k) (f j)) = aeval x (pderiv (hCancel3 k : ι) (ρ (hCancel3 j))) := by
    intro j k
    have hk : (Sum.inr k : Fin T.card ⊕ Fin (Fintype.card {i // i ∉ T})) = e.symm (hCancel3 k) := by
      rw [← heN, Equiv.symm_apply_apply]
    simp only [f]
    rw [hk, pderiv_rename e.symm.injective, pderiv_map, heval]
  have hDetNeZero22 : (Matrix.of fun i j => eval z (pderiv (Sum.inr j) (f i))).det ≠ 0 := by
    intro hDetNeZero22
    obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hDetNeZero22
    let v : ι → F := fun l => if h : l ∈ T then 0 else u (hCancel3.symm ⟨l, h⟩)
    have hVZeroOnT : ∀ l ∈ T, v l = 0 := fun l hl => by simp [v, hl]
    have hvOnT : ∀ s, v (eT s) = 0 := fun s => hVZeroOnT _ (eT s).2
    have hvCancel : ∀ k, v (hCancel3 k) = u k := fun k => by simp [v, (hCancel3 k).2]
    have hsum : ∀ i ∉ T, ∑ l, v l * aeval x (pderiv l (ρ i)) = 0 := by
      intro i hi
      have h := congrFun hu (hCancel3.symm ⟨i, hi⟩)
      rw [← e.sum_comp, Fintype.sum_sum_type]
      simp only [hEOverT, heN, hvOnT, hvCancel, zero_mul, Finset.sum_const_zero, zero_add]
      simpa [Matrix.mulVec, dotProduct, hentry, mul_comm] using h
    exact hu0 (funext fun k => by rw [← hvCancel, hinj v hVZeroOnT hsum]; rfl)
  obtain ⟨φ, hPhiNonneg, hφ⟩ := exists_formal_implicit_series f z hz hDetNeZero22
  set a := Sum.elim
    (fun s => algebraMap F (MvPowerSeries (Fin T.card) F) (z (.inl s)) + MvPowerSeries.X s) φ
  have hconst : ∀ s, MvPowerSeries.constantCoeff (a s) = z s := by
    rintro (s | k)
    · simp [a, MvPowerSeries.algebraMap_apply]
    · simp [a, hPhiNonneg]
  let scaleFirstCoordEquiv := MvPowerSeries.renameEquiv F eT
  refine ⟨fun l => scaleFirstCoordEquiv (a (e.symm l)), fun l => ?_, fun t => ?_, fun i hi => ?_⟩
  · simp [scaleFirstCoordEquiv, MvPowerSeries.constantCoeff_rename, hconst, z]
  · change scaleFirstCoordEquiv (a (e.symm t)) = _
    rw [heSymmInl2]
    simp [scaleFirstCoordEquiv, a, z, hEOverT, MvPowerSeries.rename_X]
  · have h := hφ (hCancel3.symm ⟨i, hi⟩)
    simp only [f, Equiv.apply_symm_apply, aeval_rename, aeval_map_algebraMap F] at h
    have hAevalRho : aeval (fun l => scaleFirstCoordEquiv (a (e.symm l))) (ρ i) =
        scaleFirstCoordEquiv.toRingHom (aeval (a ∘ e.symm) (ρ i)) :=
      (map_aeval_of_commutes3 (R := ℤ) scaleFirstCoordEquiv.toRingHom (fun r => by simp) _ _).symm
    rw [hAevalRho]
    exact (congrArg scaleFirstCoordEquiv.toRingHom h).trans (map_zero _)

theorem formal_lift_specialises_and_independent {ι F : Type} [Field F] [CharZero F]
    (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ) (x : ι → F) (w : ι → MvPowerSeries T F)
    (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (hShiftEq16 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (ρ i) = 0) :
    ArithmeticCore.V.Vojta.Specialises2 (fun l => algebraMap _ (FractionRing (MvPowerSeries T F)) (w l)) x ∧
      (∀ i ∉ T,
        aeval (fun l => algebraMap _ (FractionRing (MvPowerSeries T F)) (w l)) (ρ i) = 0) ∧
      AlgebraicIndependent ℚ
        (fun t : T => algebraMap _ (FractionRing (MvPowerSeries T F)) (w t)) := by
  set K := FractionRing (MvPowerSeries T F)
  have hinj : Function.Injective (algebraMap (MvPowerSeries T F) K) :=
    IsFractionRing.injective _ _
  have hMapEq12 : ∀ P : MvPolynomial ι ℤ,
      aeval (fun l => algebraMap _ K (w l)) P = algebraMap _ K (aeval w P) := fun P =>
    (map_aeval_of_commutes3 (algebraMap _ K) (fun r => by simp) w P).symm
  refine ⟨fun P hP => ?_, fun i hi => by rw [hMapEq12, hw i hi, map_zero], ?_⟩
  ·
    have hP' : aeval (fun l => algebraMap _ K (w l)) P = 0 := by
      convert hP using 3 <;> exact Subsingleton.elim _ _
    rw [hMapEq12, map_eq_zero_iff _ hinj] at hP'
    have h := map_aeval_of_commutes3 (R := ℤ)
      (MvPowerSeries.constantCoeff : MvPowerSeries T F →+* F) (fun r => by simp) w P
    rw [hP', map_zero] at h
    rw [show (fun s => MvPowerSeries.constantCoeff (w s)) = x from funext hw0] at h
    convert h.symm using 3
  ·
    rw [algebraicIndependent_iff]
    intro P hP
    have hAevalP : aeval (fun t : T => algebraMap _ K (w t)) P =
        algebraMap _ K (aeval (fun t : T => w t) P) :=
      (map_aeval_of_commutes3 (algebraMap _ K) (fun r => RingHom.map_rat_algebraMap _ r) _ P).symm
    rw [hAevalP, map_eq_zero_iff _ hinj] at hP
    simp only [hShiftEq16] at hP
    set Q : MvPolynomial T F := aeval (fun t : T => C (x t) + X t) P with hQDef
    have hQ : MvPolynomial.coeToMvPowerSeries.ringHom Q =
        aeval (fun t : T => algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t) P := by
      rw [hQDef, map_aeval_of_commutes3 _ (fun r => RingHom.map_rat_algebraMap _ r)]
      refine congrArg (fun g => aeval g P) (funext fun t => ?_)
      simp [MvPowerSeries.algebraMap_apply]
    rw [hP, MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_eq_zero_iff] at hQ
    have hshift := map_aeval_of_commutes3 (R := ℚ)
      (aeval (fun t : T => (X t - C (x t) : MvPolynomial T F))).toRingHom
      (fun r => RingHom.map_rat_algebraMap _ r) (fun t : T => (C (x t) + X t : MvPolynomial T F)) P
    rw [← hQDef, hQ, map_zero] at hshift
    have hPMap2 : map (algebraMap ℚ F) P = 0 := by
      rw [← aeval_X_eq_map_rat]
      simpa [MvPolynomial.algebraMap_apply] using hshift.symm
    exact MvPolynomial.map_injective _ (algebraMap ℚ F).injective (hPMap2.trans (map_zero _).symm)

end ArithmeticResults.GeneratedCotangent2
