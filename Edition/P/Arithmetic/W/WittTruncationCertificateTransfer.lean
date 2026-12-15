/- Reading edition
Uses congruence of truncated Witt vectors, cancellation by units and specialization of
universal coordinates to transfer polynomial certificates to Witt vector families.
-/

module
public import P.Arithmetic.P.PowerSumFiltrationWittRepresentation

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.Loc
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.UniformSelection.Core

variable {p : ℕ} [Fact p.Prime]

section RingProperties
variable {S : Type} [CommRing S]

theorem witt_coeff_agreement_iff_truncate_eq {n : ℕ} {a b : WittVector p S} :
    WittCoeffAgreement n a b ↔ WittVector.truncate n a = WittVector.truncate n b := by
  constructor
  · intro h
    exact TruncatedWittVector.ext fun k => by
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
      exact h k k.isLt
  · intro h k hk
    have := congrArg (TruncatedWittVector.coeff ⟨k, hk⟩) h
    simpa only [WittVector.coeff_truncate] using this

omit [Fact p.Prime] [CommRing S] in
theorem congruent_symm2 {n : ℕ} {a b : WittVector p S} (h : WittCoeffAgreement n a b) : WittCoeffAgreement n b a :=
  fun k hk => (h k hk).symm

omit [Fact p.Prime] [CommRing S] in
theorem congruent_trans {n : ℕ} {a b c : WittVector p S} (h₁ : WittCoeffAgreement n a b) (h₂ : WittCoeffAgreement n b c) :
    WittCoeffAgreement n a c :=
  fun k hk => (h₁ k hk).trans (h₂ k hk)

theorem congruent_mul2 {n : ℕ} {a a' c c' : WittVector p S} (ha : WittCoeffAgreement n a a') (hc : WittCoeffAgreement n c c') :
    WittCoeffAgreement n (a * c) (a' * c') := by
  rw [witt_coeff_agreement_iff_truncate_eq] at ha hc ⊢
  rw [map_mul, map_mul, ha, hc]

theorem witt_coeff_agreement_map {S' : Type} [CommRing S'] (f : S →+* S') {n : ℕ} {a b : WittVector p S} (h : WittCoeffAgreement n a b) :
    WittCoeffAgreement n (WittVector.map f a) (WittVector.map f b) := fun k hk => by
  rw [WittVector.map_coeff, WittVector.map_coeff, h k hk]

theorem truncate_aeval {ι : Type} (n : ℕ) (x : ι → WittVector p S) (P : MvPolynomial ι ℤ) :
    WittVector.truncate n (aeval x P) = aeval (fun l => WittVector.truncate n (x l)) P :=
  MvPolynomial.comp_aeval_apply x (WittVector.truncate n).toIntAlgHom P

theorem congruent_aeval {ι : Type} {n : ℕ} {x x' : ι → WittVector p S} (h : ∀ l, WittCoeffAgreement n (x l) (x' l))
    (P : MvPolynomial ι ℤ) : WittCoeffAgreement n (aeval x P) (aeval x' P) := by
  have hf : (fun l => WittVector.truncate n (x l)) = fun l => WittVector.truncate n (x' l) :=
    funext fun l => witt_coeff_agreement_iff_truncate_eq.mp (h l)
  rw [witt_coeff_agreement_iff_truncate_eq, truncate_aeval, truncate_aeval, hf]

theorem isUnit_truncate_of_coeff_zero [CharP S p] (n : ℕ) {a : WittVector p S} (ha : IsUnit (a.coeff 0)) :
    IsUnit (WittVector.truncate n a) := by
  obtain ⟨u, hu⟩ := ha
  let t : WittVector p S := WittVector.teichmuller p (↑u⁻¹ : S)
  let m : WittVector p S := 1 - a * t
  have hm0 : m.coeff 0 = 0 := by
    show WittVector.constantCoeff m = 0
    have ha0 : WittVector.constantCoeff a = ↑u := hu.symm
    have hPos12 : WittVector.constantCoeff t = ↑u⁻¹ := WittVector.teichmuller_coeff_zero p _
    simp only [m, map_sub, map_one, map_mul, ha0, hPos12, Units.mul_inv, sub_self]
  have hm : ∀ k, WittAuxiliary.WittVanishing.Z k (m ^ k) := by
    intro k
    induction k with
    | zero => exact fun l hl => absurd hl (Nat.not_lt_zero l)
    | succ k ih =>
      rw [pow_succ]
      refine WittAuxiliary.WittVanishing.Z.mul ih fun l hl => ?_
      obtain rfl : l = 0 := by omega
      exact hm0
  have hnil : IsNilpotent (WittVector.truncate n m) := ⟨n, by
    rw [← map_pow]
    exact TruncatedWittVector.ext fun l => by
      rw [WittVector.coeff_truncate, hm n l l.isLt, TruncatedWittVector.coeff_zero]⟩
  have h1 := hnil.isUnit_one_sub
  have h2 : 1 - WittVector.truncate n m = WittVector.truncate n a * WittVector.truncate n t := by
    rw [← map_one (WittVector.truncate n), ← map_sub, ← map_mul]
    simp [m]
  rw [h2] at h1
  exact isUnit_of_mul_isUnit_left h1

theorem congruent_mul_left_cancel [CharP S p] {n : ℕ} {a c c' : WittVector p S} (ha : IsUnit (a.coeff 0))
    (h : WittCoeffAgreement n (a * c) (a * c')) : WittCoeffAgreement n c c' := by
  rw [witt_coeff_agreement_iff_truncate_eq, map_mul, map_mul] at h
  exact witt_coeff_agreement_iff_truncate_eq.mpr ((isUnit_truncate_of_coeff_zero n ha).mul_left_cancel h)

end RingProperties

section Evaluation
variable {K : Type} [CommRing K] {ι : Type}

omit [Fact p.Prime] in
theorem ev_eq_of_truncate_eq {dep : ι → ℕ} {S : Type} [CommRing S] [Algebra K S] {z z' : CoordinateFamily p ι S}
    (h : ∀ l, WittCoeffAgreement (dep l) (z l) (z' l)) (Q : CoordPolynomial K dep) : ev K dep z Q = ev K dep z' Q := by
  have hf : (fun v : CoordIndex dep => (z v.1.1).coeff v.1.2) = fun v => (z' v.1.1).coeff v.1.2 :=
    funext fun v => h v.1.1 v.1.2 v.2
  simp only [ev, hf]

theorem ev_map_witt_family3 {dep : ι → ℕ} {S S' : Type} [CommRing S] [CommRing S'] [Algebra K S] [Algebra K S']
    (f : S →ₐ[K] S') (z : CoordinateFamily p ι S) (Q : CoordPolynomial K dep) :
        ev K dep (CoordinateFamily.map f.toRingHom z) Q = f (ev K dep z Q) := by
  simp only [ev, CoordinateFamily.map, MvPolynomial.comp_aeval_apply, WittVector.map_coeff]
  rfl

theorem map_ev_wittVariables_congruent {dep : ι → ℕ} {S : Type} [CommRing S] [Algebra K S] (x : CoordinateFamily p ι S) (l : ι) :
    WittCoeffAgreement (dep l) (CoordinateFamily.map (ev K dep x).toRingHom (wittVariables p dep K) l) (x l) := by
  intro k hk
  show (WittVector.map _ (wittVariables p dep K l)).coeff k = _
  rw [WittVector.map_coeff]
  have hu : (wittVariables p dep K l).coeff k = X (⟨(l, k), hk⟩ : CoordIndex dep) := by
    show (if h : k < dep l then X (⟨(l, k), h⟩ : CoordIndex dep) else 0) = _
    simp only [hk, ↓reduceDIte]
  rw [hu]
  exact MvPolynomial.aeval_X _ _

theorem aeval_map_witt_family {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (z : CoordinateFamily p ι S)
    (P : MvPolynomial ι ℤ) : aeval (CoordinateFamily.map f z) P = WittVector.map f (aeval z P) :=
  (MvPolynomial.comp_aeval_apply z (WittVector.map f).toIntAlgHom P).symm

theorem aeval_coeff_eq_ev_universal_coeff {n : ℕ} {S : Type} [CommRing S] [Algebra K S] (x : CoordinateFamily p ι S)
    (P : MvPolynomial ι ℤ)
    {k : ℕ} (hk : k < n) :
    (aeval x P).coeff k = ev K (fun _ => n) x ((aeval (wittVariables p (fun _ : ι => n) K) P).coeff k) := by
  have h := congruent_aeval (fun l => map_ev_wittVariables_congruent (K := K) (dep := fun _ : ι => n) x l) P
  rw [← h k hk, aeval_map_witt_family, WittVector.map_coeff]
  rfl

end Evaluation

end ArithmeticCore.UniformSelection.Loc

open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.UniformSelection.Core
    AuxiliaryTheory.PrimeCoordinates in
theorem ArithmeticCore.UniformSelection.Loc.local_witt_coordinate_bound :
    ArithmeticCore.UniformSelection.Loc.universalWittCertificateTransfer := by
  intro p _ σ ν ζ n D b i Q₀ R Ω _ _ j y hn hj hCases
  set U := wittVariables p (fun _ : σ ⊕ ν => n) (PrimeFieldClosure p) with hU
  set d : CoordPolynomial (PrimeFieldClosure p) (fun _ : σ ⊕ ν => n) := (aeval U D).coeff 0 with hdDef
  have hx0 : ∀ (S : Type) [CommRing S] [Algebra (PrimeFieldClosure p) S] (x : CoordinateFamily p (σ ⊕ ν) S),
      (aeval x D).coeff 0 = ev (PrimeFieldClosure p) (fun _ : σ ⊕ ν => n) x d :=
    fun S _ _ x => aeval_coeff_eq_ev_universal_coeff x D hn
  have hjBound2 : j d = (aeval (CoordinateFamily.map j.toRingHom U) D).coeff 0 := by
    rw [aeval_map_witt_family, WittVector.map_coeff]
    rfl
  by_cases hdNonneg : (aeval (CoordinateFamily.map j.toRingHom U) D).coeff 0 = 0
  · have hd : d = 0 := hj (by rw [hjBound2, hdNonneg, map_zero])
    intro S _ _ x y' hunit _
    rw [hx0, hd, map_zero] at hunit
    have : Subsingleton S := subsingleton_of_zero_eq_one (isUnit_zero_iff.mp hunit)
    exact Subsingleton.elim _ _
  obtain ⟨hB, hC⟩ := hCases.resolve_left hdNonneg
  have hd : d ≠ 0 := fun h => hdNonneg (by rw [← hjBound2, h, map_zero])
  have hUnitD : IsUnit (j d) := IsUnit.mk0 _ (by rw [hjBound2]; exact hdNonneg)
  have hPowBound8 : ∀ s : Submonoid.powers d, IsUnit (j s) := by
    rintro ⟨s, hs⟩
    obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hs
    simpa only [map_pow] using hUnitD.pow k
  let j' : Localization.Away d →ₐ[PrimeFieldClosure p] Ω := IsLocalization.liftAlgHom (M := Submonoid.powers d) hPowBound8
  let iota_mem : CoordPolynomial (PrimeFieldClosure p) (fun _ : σ ⊕ ν => n) →ₐ[PrimeFieldClosure p] Localization.Away d :=
      IsScalarTower.toAlgHom (PrimeFieldClosure p) _ _
  have hLiftComp6 : ∀ a, j' (iota_mem a) = j a := fun a => by
    simp [j', iota_mem, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  have hIotaInj : Function.Injective (algebraMap (CoordPolynomial (PrimeFieldClosure p) (fun _ : σ ⊕ ν => n)) (Localization.Away d)) :=
    IsLocalization.injective (M := Submonoid.powers d) (S := Localization.Away d)
      (powers_le_nonZeroDivisors_of_noZeroDivisors hd)
  have hLiftInj : Function.Injective j' :=
    (IsLocalization.lift_injective_iff (M := Submonoid.powers d) (S := Localization.Away d)
      (g := j.toRingHom) hPowBound8).mpr fun a c => ⟨fun h => by rw [hIotaInj h], fun h => by rw [hj h]⟩
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap (PrimeFieldClosure p) Ω).injective p
  have : Nontrivial (Localization.Away d) := hIotaInj.nontrivial
  have : CharP (Localization.Away d) p :=
    charP_of_injective_algebraMap (algebraMap (PrimeFieldClosure p) (Localization.Away d)).injective p
  set LimitLattice : CoordinateFamily p (σ ⊕ ν) (Localization.Away d) := CoordinateFamily.map iota_mem.toRingHom U with hU5
  have hDL : IsUnit ((aeval LimitLattice D).coeff 0) := by
    rw [hU5, aeval_map_witt_family, WittVector.map_coeff]
    simpa [iota_mem] using IsLocalization.Away.algebraMap_isUnit (S := Localization.Away d) d
  have hY : ∀ w, ∃ baseConstraint : WittVector p (Localization.Away d), WittCoeffAgreement n (aeval LimitLattice D *
      baseConstraint) (aeval LimitLattice (b w)) := by
    intro w
    obtain ⟨baseConstraint, hYNe⟩ := WittVector.truncate_surjective (p := p) (n := n) (R := Localization.Away d)
      ((isUnit_truncate_of_coeff_zero n hDL).unit⁻¹ * WittVector.truncate n (aeval LimitLattice (b w)))
    refine ⟨baseConstraint, witt_coeff_agreement_iff_truncate_eq.mpr ?_⟩
    rw [map_mul, hYNe, ← mul_assoc, IsUnit.mul_val_inv, one_mul]
  choose Y hY using hY
  have hMapEq45 : CoordinateFamily.map j'.toRingHom LimitLattice = CoordinateFamily.map j.toRingHom U := by
    funext l
    refine WittVector.ext fun k => ?_
    simp only [hU5, CoordinateFamily.map, WittVector.map_coeff]
    exact hLiftComp6 _
  have hEst : IsUnit ((aeval (CoordinateFamily.map j.toRingHom U) D).coeff 0) := IsUnit.mk0 _ hdNonneg
  have hWittSpec2 : ∀ w, WittCoeffAgreement n (WittVector.map j'.toRingHom (Y w)) (y w) := by
    intro w
    refine congruent_mul_left_cancel hEst ?_
    have h1 := witt_coeff_agreement_map j'.toRingHom (hY w)
    rw [map_mul, ← aeval_map_witt_family, ← aeval_map_witt_family, hMapEq45] at h1
    rw [hB w]
    exact h1
  have E : iota_mem (ev (PrimeFieldClosure p) (fun _ : σ => n) (fun l => U (.inl l)) Q₀)
      = iota_mem ((U (.inr i)).coeff 0) ^ p ^ (n - 1) * ev (PrimeFieldClosure p) (fun _ : ζ => n) Y R := by
    apply hLiftInj
    have e1 : ev (PrimeFieldClosure p) (fun _ : σ => n) (fun l => CoordinateFamily.map j.toRingHom U (.inl l)) Q₀
        = j (ev (PrimeFieldClosure p) (fun _ : σ => n) (fun l => U (.inl l)) Q₀) :=
      ev_map_witt_family3 j (fun l => U (.inl l)) Q₀
    have e3 : ev (PrimeFieldClosure p) (fun _ : ζ => n) y R = j' (ev (PrimeFieldClosure p) (fun _ : ζ => n) Y R) := by
      rw [← ev_map_witt_family3]
      exact ev_eq_of_truncate_eq (fun w => congruent_symm2 (hWittSpec2 w)) R
    rw [map_mul, map_pow, hLiftComp6, hLiftComp6, ← e1, ← e3]
    simpa only [CoordinateFamily.map, WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using hC
  intro S _ _ x y' hunit heq
  rcases subsingleton_or_nontrivial S with hS | hS
  · exact Subsingleton.elim _ _
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (PrimeFieldClosure p) S).injective p
  set φ := ev (PrimeFieldClosure p) (fun _ : σ ⊕ ν => n) x with hφ
  have hDiff5 : IsUnit (φ d) := by
    rw [← hx0 S x]
    exact hunit
  have hUnitPow3 : ∀ s : Submonoid.powers d, IsUnit (φ s) := by
    rintro ⟨s, hs⟩
    obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hs
    simpa only [map_pow] using hDiff5.pow k
  let φ' : Localization.Away d →ₐ[PrimeFieldClosure p] S := IsLocalization.liftAlgHom (M := Submonoid.powers d) hUnitPow3
  have hPhiComp5 : ∀ a, φ' (iota_mem a) = φ a := fun a => by
    simp [φ', iota_mem, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  have hUx : ∀ l, WittCoeffAgreement n (CoordinateFamily.map φ.toRingHom U l) (x l) := fun l =>
    map_ev_wittVariables_congruent (K := PrimeFieldClosure p) (dep := fun _ : σ ⊕ ν => n) x l
  have hFamilyAux2 : ∀ l, WittCoeffAgreement n (CoordinateFamily.map φ'.toRingHom LimitLattice l) (x l) := by
    intro l
    have e : CoordinateFamily.map φ'.toRingHom LimitLattice l = CoordinateFamily.map φ.toRingHom U l := by
      refine WittVector.ext fun k => ?_
      simp only [hU5, CoordinateFamily.map, WittVector.map_coeff]
      exact hPhiComp5 _
    rw [e]
    exact hUx l
  have hYSpec18 : ∀ w, WittCoeffAgreement n (WittVector.map φ'.toRingHom (Y w)) (y' w) := by
    intro w
    refine congruent_mul_left_cancel hunit (congruent_trans ?_ (congruent_symm2 (heq w)))
    have h1 := witt_coeff_agreement_map φ'.toRingHom (hY w)
    rw [map_mul, ← aeval_map_witt_family, ← aeval_map_witt_family] at h1
    exact congruent_trans (congruent_mul2 (congruent_symm2 (congruent_aeval hFamilyAux2 D)) fun _ _ => rfl)
      (congruent_trans h1 (congruent_aeval hFamilyAux2 (b w)))
  have e1 : ev (PrimeFieldClosure p) (fun _ : σ => n) (fun l => x (.inl l)) Q₀
      = φ' (iota_mem (ev (PrimeFieldClosure p) (fun _ : σ => n) (fun l => U (.inl l)) Q₀)) := by
    rw [hPhiComp5, ← ev_map_witt_family3]
    exact ev_eq_of_truncate_eq (fun l => congruent_symm2 (hUx (.inl l))) Q₀
  have e2 : (x (.inr i)).coeff 0 = φ' (iota_mem ((U (.inr i)).coeff 0)) := by
    rw [hPhiComp5, ← (hUx (.inr i)) 0 hn]
    simp [CoordinateFamily.map, WittVector.map_coeff]
  have e3 : ev (PrimeFieldClosure p) (fun _ : ζ => n) y' R = φ' (ev (PrimeFieldClosure p) (fun _ : ζ => n) Y R) := by
    rw [← ev_map_witt_family3]
    exact ev_eq_of_truncate_eq (fun w => congruent_symm2 (hYSpec18 w)) R
  rw [e1, e2, e3, E, map_mul, map_pow]
