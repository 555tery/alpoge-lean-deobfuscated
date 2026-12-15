/- Reading edition
Factors dual number maps through the square-zero extension by Kähler differentials and
obtains polynomial coefficients expressing infinitesimal chart differences at the
identity.
-/

module
public import P.Consequences.D.DualNumberMapsAndChartSubtraction

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.InfinitesimalFormExistence
open MvPolynomial TrivSqZeroExt

section Thickening
variable {k : Type} [Field k] {A : Type} [CommRing A] [Algebra k A]

scoped instance : Module Aᵐᵒᵖ Ω[A⁄k] := Module.compHom _ (RingEquiv.toOpposite A).symm.toRingHom

scoped instance : IsCentralScalar A Ω[A⁄k] := ⟨fun _ _ => rfl⟩

scoped instance : SMulCommClass A Aᵐᵒᵖ Ω[A⁄k] := ⟨fun a b m => smul_comm a b.unop m⟩

scoped instance : IsScalarTower k Aᵐᵒᵖ Ω[A⁄k] := ⟨fun c a m => smul_assoc c a.unop m⟩

def universalDifferentialHom : A →ₐ[k] TrivSqZeroExt A Ω[A⁄k] where
  toFun t := inl t + inr (KaehlerDifferential.D k A t)
  map_one' := by ext <;> simp
  map_mul' a b := by ext <;> simp [add_comm]
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp [add_add_add_comm]
  commutes' c := by ext <;> simp [algebraMap_eq_inl']

theorem universal_differential_hom_apply (t : A) : universalDifferentialHom (k := k) t = inl t + inr (KaehlerDifferential.D k A t) := rfl

variable {R : Type} [CommRing R] [Algebra k R] (φ : A →ₐ[k] DualNumber R)

abbrev scalarPartAlgebra : Algebra A R := ((fstHom k R R).comp φ).toRingHom.toAlgebra

def infinitesimalDerivation : letI := scalarPartAlgebra φ; Derivation k A R :=
  letI := scalarPartAlgebra φ
  Derivation.mk' { toFun := fun t => (φ t).snd
                   map_add' := fun a b => by rw [map_add, snd_add]
                   map_smul' := fun c a => by rw [map_smul, snd_smul]; rfl }
    fun a b => by
      change (φ (a * b)).snd = (φ a).fst * (φ b).snd + (φ b).fst * (φ a).snd
      rw [map_mul, snd_mul]; simp [mul_comm]

def differentialEval : Ω[A⁄k] →+ R :=
  letI := scalarPartAlgebra φ
  haveI : IsScalarTower k A R := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap k R c = (φ (algebraMap k A c)).fst
    rw [AlgHom.commutes, algebraMap_eq_inl', fst_inl]
  (Derivation.liftKaehlerDifferential (infinitesimalDerivation φ)).toAddMonoidHom

theorem differential_eval_D (t : A) : differentialEval φ (KaehlerDifferential.D k A t) = (φ t).snd := by
  letI := scalarPartAlgebra φ
  haveI : IsScalarTower k A R := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap k R c = (φ (algebraMap k A c)).fst
    rw [AlgHom.commutes, algebraMap_eq_inl', fst_inl]
  exact Derivation.liftKaehlerDifferential_comp_D (infinitesimalDerivation φ) t

theorem differential_eval_smul (a : A) (w : Ω[A⁄k]) : differentialEval φ (a • w) = (φ a).fst * differentialEval φ w := by
  letI := scalarPartAlgebra φ
  haveI : IsScalarTower k A R := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap k R c = (φ (algebraMap k A c)).fst
    rw [AlgHom.commutes, algebraMap_eq_inl', fst_inl]
  exact (Derivation.liftKaehlerDifferential (infinitesimalDerivation φ)).map_smul a w

def differentialExtensionHom : TrivSqZeroExt A Ω[A⁄k] →ₐ[k] DualNumber R where
  toFun w := inl (φ w.fst).fst + inr (differentialEval φ w.snd)
  map_one' := by ext <;> simp
  map_mul' a b := by ext <;> simp [differential_eval_smul] <;> ring
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp [add_add_add_comm]
  commutes' c := by ext <;> simp [algebraMap_eq_inl']

theorem extension_hom_universal_apply (t : A) : differentialExtensionHom φ (universalDifferentialHom t) = φ t := by
  ext <;> simp [differentialExtensionHom, universal_differential_hom_apply, differential_eval_D]

theorem extension_hom_inl (t : A) : differentialExtensionHom φ (inl t) = inl (φ t).fst := by
  ext <;> simp [differentialExtensionHom]

theorem mem_span_differentials_of_generators {n : Type} (u : n → A) (hu : ∀ t, t ∈ Algebra.adjoin k (Set.range u)) (w : Ω[A⁄k]) :
    w ∈ Submodule.span A (Set.range fun l => KaehlerDifferential.D k A (u l)) := by
  have key : ∀ t : A, KaehlerDifferential.D k A t ∈
      Submodule.span A (Set.range fun l => KaehlerDifferential.D k A (u l)) := by
    intro t
    induction hu t using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨l, rfl⟩ := hx; exact Submodule.subset_span ⟨l, rfl⟩
    | algebraMap c => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy =>
      rw [Derivation.leibniz]; exact add_mem (Submodule.smul_mem _ _ hy) (Submodule.smul_mem _ _ hx)
  have h : Submodule.span A (Set.range (KaehlerDifferential.D k A)) ≤
      Submodule.span A (Set.range fun l => KaehlerDifferential.D k A (u l)) :=
    Submodule.span_le.2 (by rintro _ ⟨t, rfl⟩; exact key t)
  rw [KaehlerDifferential.span_range_derivation] at h
  exact h Submodule.mem_top

end Thickening

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (T : ProjectiveGroupFunctor ρ)

theorem exists_polynomial_infinitesimal_difference {o : Fin (r + 1)} {e : Fin (r + 1) → k} (h0 : T.FieldInequalityAt (0 : T.CoordinateFamily k) o e) {b : Fin (r + 1)}
    (hb : T.degreeBound30 b) :
    ∃ c : Fin (r + 1) → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k,
      ∀ (R : Type) [CommRing R] [Algebra k R] (x y : Fin (r + 1) → R) (P Q : T.CoordinateFamily (DualNumber R)),
        T.FieldInequalityAt P b (fun l => inl (x l) + inr (y l)) → T.FieldInequalityAt Q b (fun l => inl (x l)) →
        T.FieldInequalityAt (P - Q) o fun a => inl (algebraMap k R (e a)) + inr (∑ l, aeval x (c a l) * y l) := by
  classical
  let J : Ideal (MvPolynomial (Fin (r + 1)) k) := Ideal.span (insert (X b - 1) (Set.range ρ))
  let A := MvPolynomial (Fin (r + 1)) k ⧸ J
  let u : Fin (r + 1) → A := fun l => Ideal.Quotient.mk J (X l)
  have hAuxBound6 : ∀ p, aeval u p = Ideal.Quotient.mk J p := fun p => by
    have h := aeval_map_coords2 (Ideal.Quotient.mkₐ k J) X p
    rw [aeval_X_left_apply] at h
    exact h
  have hUpperBound7 : u b = 1 := by
    show Ideal.Quotient.mk J (X b) = 1
    rw [← map_one (Ideal.Quotient.mk J), Ideal.Quotient.eq]
    exact Ideal.subset_span (Set.mem_insert _ _)
  have huProp : ∀ i, aeval u (ρ i) = 0 := fun i => by
    rw [hAuxBound6, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  have hadj : ∀ t : A, t ∈ Algebra.adjoin k (Set.range u) := by
    intro t
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective t
    induction p using MvPolynomial.induction_on with
    | C c => exact Subalgebra.algebraMap_mem _ c
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp => rw [map_mul]; exact mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)
  obtain ⟨EmbeddingCompatibility, hPEq2⟩ := T.exists_point_of_chart_solution hb hUpperBound7 huProp
  let Z := T.map universalDifferentialHom EmbeddingCompatibility - T.map (inlAlgHom k A Ω[A⁄k]) EmbeddingCompatibility
  have hZPos : T.map (fstHom k A Ω[A⁄k]) Z = 0 := by
    rw [map_sub, map_map_of_comp_eq T _ _ (AlgHom.id k A) (fun t => by simp [universal_differential_hom_apply]),
      map_map_of_comp_eq T _ _ (AlgHom.id k A) (fun t => rfl), sub_self]
  obtain ⟨z, hz⟩ := exists_chart_lift_of_nil_kernel T (fstHom k A Ω[A⁄k]) (fun t => ⟨inl t, rfl⟩)
    (fun s hs => is_nilpotent_of_fst_eq_zero hs) Z ⟨_, by rw [hZPos]; exact zero_chart_base_change T h0 A⟩
  have hzFst : ∀ a, (z a).fst = algebraMap k A (e a) := fun a =>
    congrFun (chart_coords_unique T (T.mapsTo3 _ hz) (by rw [hZPos]; exact zero_chart_base_change T h0 A)) a
  choose c' hc' using fun a => (Submodule.mem_span_range_iff_exists_fun A).1 (mem_span_differentials_of_generators u hadj (z a).snd)
  choose c hc using fun a l => Ideal.Quotient.mk_surjective (c' a l)
  refine ⟨c, fun R _ _ x y P Q hP hQ => ?_⟩
  have hKer : J ≤ RingHom.ker (aeval fun l => inl (x l) + inr (y l) : MvPolynomial (Fin (r + 1)) k →ₐ[k] _) := by
    rw [Ideal.span_le]
    rintro p (rfl | ⟨i, rfl⟩)
    · have h1 := (T.pointLift hP).1
      simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, aeval_X, map_one] at h1 ⊢
      rw [h1, sub_self]
    · exact (T.pointLift hP).2 i
  let φ : A →ₐ[k] DualNumber R :=
    Ideal.Quotient.liftₐ J (aeval fun l => inl (x l) + inr (y l)) fun p hp => hKer hp
  have hφ : ∀ p, φ (Ideal.Quotient.mk J p) = aeval (fun l => inl (x l) + inr (y l)) p := fun p => rfl
  have hfst : ∀ p, (aeval (fun l => (inl (x l) + inr (y l) : DualNumber R)) p).fst = aeval x p := fun p => by
    have h := aeval_map_coords2 (fstHom k R R) (fun l => inl (x l) + inr (y l)) p
    have hx : (fun l => fstHom k R R (inl (x l) + inr (y l))) = x := funext fun l => by simp
    rw [hx] at h
    exact h.symm
  have hCompAux3 : T.map φ EmbeddingCompatibility = P :=
    eq_of_chart_coords_eq T (T.mapsTo3 φ hPEq2) hP (funext fun l => by show φ (Ideal.Quotient.mk J (X l)) = _; rw [hφ, aeval_X])
  have hMapProp : T.map ((inlAlgHom k R R).comp ((fstHom k R R).comp φ)) EmbeddingCompatibility = Q :=
    eq_of_chart_coords_eq T (T.mapsTo3 _ hPEq2) hQ (funext fun l => by
      show inl (φ (Ideal.Quotient.mk J (X l))).fst = _; rw [hφ, aeval_X]; simp)
  have hPQ : T.map (differentialExtensionHom φ) Z = P - Q := by
    rw [map_sub, map_map_of_comp_eq T _ _ φ (extension_hom_universal_apply φ),
      map_map_of_comp_eq T _ _ ((inlAlgHom k R R).comp ((fstHom k R R).comp φ)) (fun t => extension_hom_inl φ t),
      hCompAux3, hMapProp]
  refine hPQ ▸ chart_coords_congr T (T.mapsTo3 _ hz) (funext fun a => ?_)
  have hza : z a = inl (algebraMap k A (e a)) + inr (∑ l, c' a l • KaehlerDifferential.D k A (u l)) := by
    ext
    · simp [hzFst]
    · simp [hc']
  rw [hza]
  ext
  · simp [differentialExtensionHom, AlgHom.commutes, algebraMap_eq_inl']
  · simp only [differentialExtensionHom, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, snd_add, snd_inl,
      snd_inr, zero_add, map_sum, differential_eval_smul, differential_eval_D]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← hc a l, hφ, hfst]
    show _ * (φ (Ideal.Quotient.mk J (X l))).snd = _
    rw [hφ, aeval_X]
    simp

end ArithmeticResults.LogCotangent2.InfinitesimalFormExistence
