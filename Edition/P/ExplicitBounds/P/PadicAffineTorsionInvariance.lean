/- Reading edition
Uses uniform p-adic estimates for affine coordinates and a quadratic approximation to
division near the identity to establish prime-to-p torsion invariance for sufficiently
large primes.
-/

import Mathlib.Order.Filter.FilterProduct
import P.ExplicitBounds.A.AffineChartsAndArithmeticPoints
import P.ExplicitBounds.A.AbelianVarietyPointsAndUniformization
import P.ExplicitBounds.P.PlacesFromPadicEmbeddings

section
open ArithBounds.Embedding6
namespace ArithBounds.AbelianVariety2.Affine

open Filter Algebra.TensorProduct
open scoped TensorProduct

def EventuallyAtLargePrimes (Φ : ∀ (p : ℕ) [Fact p.Prime], (RationalAlgebraicClosure →+* PadicAlgCl p) → Prop) : Prop :=
  ∀ᶠ m in atTop, ∀ (p : ℕ) [Fact p.Prime], m < p → ∀ e, Φ p e

variable {Φ Ψ : ∀ (p : ℕ) [Fact p.Prime], (RationalAlgebraicClosure →+* PadicAlgCl p) → Prop}

theorem EventuallyAtLargePrimes.mono (h : EventuallyAtLargePrimes Φ) (k : ∀ p [Fact p.Prime] e, Φ p e → Ψ p e) :
    EventuallyAtLargePrimes Ψ :=
  Eventually.mono h fun _ h p _ hp e => k p e (h p hp e)

theorem EventuallyAtLargePrimes.and5 (h : EventuallyAtLargePrimes Φ) (k : EventuallyAtLargePrimes Ψ) :
    EventuallyAtLargePrimes fun p _ e => Φ p e ∧ Ψ p e :=
  (Eventually.and h k).mono fun _ h p _ hp e => ⟨h.1 p hp e, h.2 p hp e⟩

theorem EventuallyAtLargePrimes.of_forall2 (k : ∀ p [Fact p.Prime] e, Ψ p e) : EventuallyAtLargePrimes Ψ :=
  Filter.Eventually.of_forall fun _ p _ _ e => k p e

theorem EventuallyAtLargePrimes.forall_finite2 {J : Type} [Finite J] {Φ : J → ∀ (p : ℕ) [Fact p.Prime],
    (RationalAlgebraicClosure →+* PadicAlgCl p) → Prop}
    (h : ∀ j, EventuallyAtLargePrimes (Φ j)) : EventuallyAtLargePrimes fun p _ e => ∀ j, Φ j p e :=
  (eventually_all.2 h).mono fun _ h p _ hp e j => h j p hp e

variable {M : AlgebraicIntermediateField} [NumberField M]

theorem eventually_integral_base_element (z : M) :
    EventuallyAtLargePrimes fun _ _ e => ‖e (algebraMap M RationalAlgebraicClosure z)‖ ≤ 1 :=
  (eventually_padic_norm_le_one z).mono fun _ h p _ hp e =>
    h p hp (e.comp (algebraMap M RationalAlgebraicClosure))

variable {R : Type} [CommRing R] [Algebra M R] {n : ℕ} (x : Fin n → R)

structure PadicCoordinateClose {p : ℕ} [Fact p.Prime] (e : RationalAlgebraicClosure →+* PadicAlgCl p) (r : ℝ)
    (w w' : R →ₐ[M] RationalAlgebraicClosure) :
    Prop where
  left : ∀ l, ‖e (w (x l))‖ ≤ 1
  right : ∀ l, ‖e (w' (x l))‖ ≤ 1
  sub : ∀ l, ‖e (w (x l)) - e (w' (x l))‖ ≤ r

section
variable {x} {p : ℕ} [Fact p.Prime] {e : RationalAlgebraicClosure →+* PadicAlgCl p} {r : ℝ}
    {w w' w'' : R →ₐ[M] RationalAlgebraicClosure}

omit [NumberField M] in
theorem PadicCoordinateClose.symm (h : PadicCoordinateClose x e r w w') : PadicCoordinateClose x e r w' w :=
  ⟨h.right, h.left, fun l => (norm_sub_rev _ _).trans_le (h.sub l)⟩

omit [NumberField M] in
theorem PadicCoordinateClose.trans (h : PadicCoordinateClose x e r w w')
    (k : PadicCoordinateClose x e r w' w'') : PadicCoordinateClose x e r w w'' :=
  ⟨h.left, k.right, fun l => by simpa using IndexSet.norm_add_le5 (h.sub l) (k.sub l)⟩

omit [NumberField M] in
theorem PadicCoordinateClose.refl_left (h : PadicCoordinateClose x e r w w') (hr : 0 ≤ r) :
    PadicCoordinateClose x e r w w :=
  ⟨h.left, h.left, fun l => by simpa using hr⟩

theorem norm_mul_le_of_bounds {a b : PadicAlgCl p} {s t : ℝ} (h : ‖a‖ ≤ s) (k : ‖b‖ ≤ t) :
    ‖a * b‖ ≤ s * t :=
  (norm_mul _ _).trans_le (mul_le_mul h k (norm_nonneg _) ((norm_nonneg _).trans h))

theorem norm_mul_sub_mul_le2 {a a' b b' : PadicAlgCl p} (h1 : ‖a‖ ≤ 1) (h2 : ‖b'‖ ≤ 1)
    (h3 : ‖a - a'‖ ≤ r)
    (h4 : ‖b - b'‖ ≤ r) : ‖a * b - a' * b'‖ ≤ r := by
  rw [show a * b - a' * b' = a * (b - b') + (a - a') * b' by ring]
  exact IndexSet.norm_add_le5 (by simpa using norm_mul_le_of_bounds h1 h4) (by
    simpa using norm_mul_le_of_bounds h3 h2)

end

theorem eventually_affine_eval_bounds (hx : Algebra.adjoin M (Set.range x) = ⊤) (a : R) :
    EventuallyAtLargePrimes fun _ _ e =>
    ∀ r, 0 ≤ r → ∀ w w' : R →ₐ[M] RationalAlgebraicClosure, PadicCoordinateClose x e r w w' →
      ‖e (w a)‖ ≤ 1 ∧ ‖e (w a) - e (w' a)‖ ≤ r := by
  have ha : a ∈ Algebra.adjoin M (Set.range x) := hx ▸ trivial
  induction ha using Algebra.adjoin_induction with
  | mem _ h =>
    obtain ⟨l, rfl⟩ := h
    exact .of_forall2 fun _ _ _ _ _ _ _ h => ⟨h.left l, h.sub l⟩
  | algebraMap c =>
    exact (eventually_integral_base_element c).mono fun _ _ _ h r hr w w' _ => by simpa [hr] using h
  | add a b _ _ ha hb =>
    refine (ha.and5 hb).mono fun _ _ _ h r hr w w' k => ?_
    simp only [map_add]
    exact ⟨IndexSet.norm_add_le5 (h.1 r hr w w' k).1 (h.2 r hr w w' k).1, by
      rw [add_sub_add_comm]
      exact IndexSet.norm_add_le5 (h.1 r hr w w' k).2 (h.2 r hr w w' k).2⟩
  | mul a b _ _ ha hb =>
    refine (ha.and5 hb).mono fun _ _ _ h r hr w w' k => ?_
    simp only [map_mul]
    exact ⟨by simpa using norm_mul_le_of_bounds (h.1 r hr w w' k).1 (h.2 r hr w w' k).1,
      norm_mul_sub_mul_le2 (h.1 r hr w w' k).1 (h.2 r hr w' w k.symm).1 (h.1 r hr w w' k).2
        (h.2 r hr w w' k).2⟩

theorem eventually_tensor_eval_bounds (hx : Algebra.adjoin M (Set.range x) = ⊤)
    (s : R ⊗[M] R) : EventuallyAtLargePrimes fun _ _ e =>
    ∀ r, 0 ≤ r → ∀ u u' w w' : R →ₐ[M] RationalAlgebraicClosure, PadicCoordinateClose x e r u u' →
      PadicCoordinateClose x e r w w' →
      ‖e (productMap u w s)‖ ≤ 1 ∧ ‖e (productMap u w s) - e (productMap u' w' s)‖ ≤ r ∧
      ‖e (productMap u w s) - e (productMap u' w s) -
        (e (productMap u w' s) - e (productMap u' w' s))‖ ≤ r * r := by
  induction s using TensorProduct.induction_on with
  | zero => exact .of_forall2 fun _ _ _ r hr _ _ _ _ _ _ => by simp [hr, mul_nonneg]
  | tmul a b =>
    refine ((eventually_affine_eval_bounds x hx a).and5
      (eventually_affine_eval_bounds x hx b)).mono fun _ _ e h r hr u u' w w' k k' => ?_
    simp only [productMap_apply_tmul, map_mul]
    refine ⟨by simpa using norm_mul_le_of_bounds (h.1 r hr _ _ k).1 (h.2 r hr _ _ k').1,
      norm_mul_sub_mul_le2 (h.1 r hr _ _ k).1 (h.2 r hr _ _ k'.symm).1 (h.1 r hr _ _ k).2
        (h.2 r hr _ _ k').2, ?_⟩
    convert norm_mul_le_of_bounds (h.1 r hr _ _ k).2 (h.2 r hr _ _ k').2 using 2
    ring
  | add a b ha hb =>
    refine (ha.and5 hb).mono fun _ _ _ h r hr u u' w w' k k' => ?_
    obtain ⟨a1, a2, a3⟩ := h.1 r hr _ _ _ _ k k'
    obtain ⟨b1, b2, hFirstCardLe⟩ := h.2 r hr _ _ _ _ k k'
    simp only [map_add]
    refine ⟨IndexSet.norm_add_le5 a1 b1, ?_, ?_⟩
    · convert IndexSet.norm_add_le5 a2 b2 using 2
      ring
    · convert IndexSet.norm_add_le5 a3 hFirstCardLe using 2
      ring

end ArithBounds.AbelianVariety2.Affine

end

section
open ArithBounds.Embedding6
namespace ArithBounds.AbelianVariety2.Affine

open CategoryTheory AlgebraicGeometry MonObj Filter Algebra.TensorProduct
open scoped TensorProduct
variable {M : AlgebraicIntermediateField} {A : AbelianVariety4 M} (C : FiniteTypeAffineChart A.X.hom)

def RepresentsPoint3 (P : A.PointOver (algebraMap M RationalAlgebraicClosure)) (w : C.R →ₐ[M] RationalAlgebraicClosure) : Prop :=
  P.left = specMap5 (w : C.R →+* RationalAlgebraicClosure) ≫ C.ι

variable {C} {P P' : A.PointOver (algebraMap M RationalAlgebraicClosure)} {w w' : C.R →ₐ[M] RationalAlgebraicClosure}

theorem exists_alg_hom_of_chart_factor {z : C.R →+* RationalAlgebraicClosure} (h : P.left = specMap5 z ≫ C.ι) :
    ∃ w, RepresentsPoint3 C P w ∧ ∀ a, w a = z a := by
  have h1 : specMap5 (z.comp (algebraMap M C.R)) = specMap5 (algebraMap M RationalAlgebraicClosure) := by
    rw [spec_map_comp, ← C.comp, ← Category.assoc, ← h]
    exact Over.w P
  exact ⟨⟨z, RingHom.congr_fun (spec_map_injective h1)⟩, h, fun _ => rfl⟩

theorem RepresentsPoint3.unique2 (h : RepresentsPoint3 C P w) (h' : RepresentsPoint3 C P w') : w = w' :=
  AlgHom.coe_ringHom_injective (ring_hom_eq_of_chart_comp_eq C.ι (h.symm.trans h'))

theorem RepresentsPoint3.eq_of_coord_eq (h : RepresentsPoint3 C P w) (h' : RepresentsPoint3 C P' w') (e : ∀ l,
    w (C.x l) = w' (C.x l)) : P = P' := by
  obtain rfl : w = w' := AlgHom.ext_of_adjoin_eq_top C.gen (by rintro _ ⟨l, rfl⟩; exact e l)
  exact Over.OverMorphism.ext (h.trans h'.symm)

theorem RepresentsPoint3.exists_chart_eval_of_aut_action (h : RepresentsPoint3 C P w)
    (ψ : pointwiseFixingSubgroup (Set.range (algebraMap M RationalAlgebraicClosure))) :
    ∃ w', RepresentsPoint3 C (pointAutAction A ψ P) w' ∧ ∀ a, w' a = ψ.1 (w a) :=
  exists_alg_hom_of_chart_factor (P := pointAutAction A ψ P) (z := (ψ.1 : RationalAlgebraicClosure →+* RationalAlgebraicClosure).comp
    (w : C.R →+* RationalAlgebraicClosure)) (by
    rw [spec_map_comp, Category.assoc, ← show P.left = _ from h]
    rfl)

theorem exists_chart_at_identity {J : Type} (C : J → FiniteTypeAffineChart A.X.hom) (h : ∀ y, ∃ j,
    y ∈ Set.range (C j).ι) :
    ∃ (j : J) (ε : (C j).R →+* M), η[A.X].left = specMap5 ε ≫ (C j).ι := by
  obtain ⟨j, hj⟩ := h (η[A.X].left (IsLocalRing.closedPoint M))
  exact ⟨j, factor_of_closed_point_mem2 (C j).ι _ hj⟩

theorem division_chart_fraction_formula (C C₀ : FiniteTypeAffineChart A.X.hom) {ε : C₀.R →+* M}
    (hε : η[A.X].left = specMap5 ε ≫ C₀.ι) :
    ∃ (f : C.R ⊗[M] C.R) (g : C₀.R → C.R ⊗[M] C.R) (k : C₀.R → ℕ),
      (∀ w : C.R →ₐ[M] RationalAlgebraicClosure, productMap w w f = 1) ∧ ∀ P P' w w', RepresentsPoint3 C P w →
        RepresentsPoint3 C P' w' →
        productMap w w' f ≠ 0 → ∃ u, RepresentsPoint3 C₀ (P / P') u ∧
          ∀ a, u a * productMap w w' (f ^ k a) = productMap w w' (g a) := by
  let pt : ∀ {S : Type} [CommRing S] [Algebra M S], (C.R →ₐ[M] S) →
      (Over.mk (specMap5 (algebraMap M S)) ⟶ A.X) := fun φ =>
    Over.homMk (specMap5 φ.toRingHom ≫ C.ι) (by
      rw [Category.assoc, C.comp, ← spec_map_comp]
      exact congrArg specMap5 φ.comp_algebraMap)
  let tr : ∀ {S T : Type} [CommRing S] [Algebra M S] [CommRing T] [Algebra M T], (S →ₐ[M] T) →
      (Over.mk (specMap5 (algebraMap M T)) ⟶ Over.mk (specMap5 (algebraMap M S))) := fun φ =>
    Over.homMk (specMap5 φ.toRingHom) ((spec_map_comp _ _).symm.trans
      (congrArg specMap5 φ.comp_algebraMap))
  have e1 : ∀ {T : Type} [CommRing T] [Algebra M T] (φ : C.R ⊗[M] C.R →ₐ[M] T),
      specMap5 φ.toRingHom ≫ (pt (S := C.R ⊗[M] C.R) includeLeft / pt includeRight).left =
        (pt (φ.comp includeLeft) / pt (φ.comp includeRight)).left := fun φ => by
    have k : ∀ ρ : C.R →ₐ[M] C.R ⊗[M] C.R, tr φ ≫ pt ρ = pt (φ.comp ρ) := fun ρ =>
      Over.OverMorphism.ext ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ C.ι) (spec_map_comp ρ.toRingHom φ.toRingHom).symm))
    rw [← k, ← k, ← GrpObj.comp_div]
    rfl
  generalize (pt (S := C.R ⊗[M] C.R) includeLeft / pt includeRight).left = d at e1
  obtain ⟨f, h1, h2⟩ := exists_basic_open_of_surjection (T := C.R) («μ» :=
    (lmul' M (S := C.R)).toRingHom)
    (fun a => ⟨a ⊗ₜ 1, by simp⟩) (C₀.ι.isOpenEmbedding.isOpen_range.preimage d.continuous)
    fun q => by
      have := e1 (lmul' M)
      rw [lmul'_comp_includeLeft, lmul'_comp_includeRight, div_self', Hom.one_def, Over.comp_left,
        hε, ← Category.assoc] at this
      exact ⟨_, (congrArg (· q) this).symm⟩
  obtain ⟨g, k, h3⟩ := basic_open_fraction_coordinates C₀.ι d f h2
  refine ⟨f, g, k, fun w => ?_, fun P P' w w' hw hw' h0 => ?_⟩
  · have : productMap w w = w.comp (lmul' M) := by ext <;> simp
    rw [this]
    exact (congrArg w h1).trans (map_one w)
  · obtain ⟨z, h4, h5⟩ := h3 RationalAlgebraicClosure (productMap w w').toRingHom h0
    rw [e1, productMap_left, productMap_right, show pt w = P from Over.OverMorphism.ext hw.symm,
      show pt w' = P' from Over.OverMorphism.ext hw'.symm] at h4
    obtain ⟨u, h6, h7⟩ := exists_alg_hom_of_chart_factor h4
    exact ⟨u, h6, fun a => by rw [h7, map_pow]; exact h5 a⟩

theorem exists_identity_chart_eval {C₀ : FiniteTypeAffineChart A.X.hom} {ε : C₀.R →+* M}
    (hε : η[A.X].left = specMap5 ε ≫ C₀.ι) :
    ∃ o, RepresentsPoint3 C₀ 1 o ∧ ∀ a, o a = algebraMap M RationalAlgebraicClosure (ε a) :=
  exists_alg_hom_of_chart_factor (P := 1) (C := C₀) (z := (algebraMap M RationalAlgebraicClosure).comp ε) (by
    rw [spec_map_comp, Category.assoc, ← hε]
    rfl)

variable [NumberField M]

theorem eventually_exists_integral_chart2 {J : Type} [Finite J] (C : J → FiniteTypeAffineChart A.X.hom)
    (h : ∀ y, ∃ j, y ∈ Set.range (C j).ι) :
      EventuallyAtLargePrimes fun _ _ e => ∀ P : A.PointOver (algebraMap M RationalAlgebraicClosure),
      ∃ j w, RepresentsPoint3 (C j) P w ∧ ∀ l, ‖e (w ((C j).x l))‖ ≤ 1 := by
  by_contra H
  simp only [EventuallyAtLargePrimes, eventually_atTop, not_exists, not_forall] at H
  choose m hm p hp hmp e P hP using H
  choose i hi using fun n => h ((P n).left (IsLocalRing.closedPoint RationalAlgebraicClosure))
  obtain ⟨i₀, h0⟩ : ∃ i₀, ∀ᶠ n in hyperfilter ℕ, i n = i₀ := by
    simpa [Filter.Eventually] using (Ultrafilter.finite_biUnion_mem_iff (f := hyperfilter ℕ)
      (is := Set.univ)
      (s := fun j => {n | i n = j}) Set.finite_univ).1 (univ_mem' fun n => by simp)
  obtain ⟨n₀, hn₀⟩ := h0.exists
  have h1 : ∀ n, ∃ w : (C i₀).R →ₐ[M] RationalAlgebraicClosure, i n = i₀ → RepresentsPoint3 (C i₀) (P n) w :=
    fun n => by
    by_cases k : i n = i₀
    · obtain ⟨z, hz⟩ := factor_of_closed_point_mem2 (C i₀).ι (P n).left (k ▸ hi n)
      exact (exists_alg_hom_of_chart_factor hz).imp fun w hw _ => hw.1
    · obtain ⟨z, hz⟩ := factor_of_closed_point_mem2 (C i₀).ι (P n₀).left (hn₀ ▸ hi n₀)
      exact (exists_alg_hom_of_chart_factor hz).imp fun w _ k' => (k k').elim
  choose w hw using h1
  let z : (C i₀).R →+* Germ (hyperfilter ℕ : Filter ℕ) RationalAlgebraicClosure :=
    (Germ.coeRingHom _).comp (RingHom.pi fun n => (w n : (C i₀).R →+* RationalAlgebraicClosure))
  have hz : ∀ a, z a = ((fun n => w n a : ℕ → RationalAlgebraicClosure) : Germ _ RationalAlgebraicClosure) := fun _ => rfl
  let O : ValuationSubring (Germ (hyperfilter ℕ : Filter ℕ) RationalAlgebraicClosure) :=
    { carrier := {y | ∃ v : ℕ → RationalAlgebraicClosure, (v : Germ _ RationalAlgebraicClosure) = y ∧ ∀ᶠ n in hyperfilter ℕ,
      ‖e n (v n)‖ ≤ 1}
      one_mem' := ⟨1, rfl, .of_forall fun n => by simp⟩
      zero_mem' := ⟨0, rfl, .of_forall fun n => by simp⟩
      mul_mem' := by
        rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
        exact ⟨a * b, rfl, (ha.and hb).mono fun n k => by simpa using norm_mul_le_of_bounds k.1 k.2⟩
      add_mem' := by
        rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
        exact ⟨a + b, rfl, (ha.and hb).mono fun n k => by
          simpa using IndexSet.norm_add_le5 k.1 k.2⟩
      neg_mem' := by
        rintro _ ⟨a, rfl, ha⟩
        exact ⟨-a, rfl, ha.mono fun n k => by simpa using k⟩
      mem_or_inv_mem' := fun y => by
        induction y using Germ.inductionOn with | h a => ?_
        refine (Ultrafilter.em (hyperfilter ℕ) fun n => ‖e n (a n)‖ ≤ 1).imp
          (fun k => ⟨a, rfl, k⟩) fun k => ⟨a⁻¹, rfl, k.mono fun n k => ?_⟩
        simpa using inv_le_one_of_one_le₀ (not_le.1 k).le }
  have h2 : ∀ c : M, (z.comp (algebraMap M _)) c ∈ O := fun c => by
    refine ⟨_, (hz _).symm, ?_⟩
    obtain ⟨b, hb⟩ := eventually_atTop.1 (eventually_integral_base_element c)
    refine ((eventually_ge_atTop b).filter_mono Nat.hyperfilter_le_atTop).mono fun n hn => ?_
    rw [AlgHom.commutes]
    exact hb _ (hn.trans (hm n)) _ (hmp n) _
  obtain ⟨Q, hQ⟩ :=
    extend_point_to_valuation_subring A.X.hom O ((z.comp (algebraMap M _)).codRestrict O h2)
    (specMap5 z ≫ (C i₀).ι) (by rw [Category.assoc, (C i₀).comp, ← spec_map_comp]; rfl)
  obtain ⟨j, hj⟩ := h (Q (IsLocalRing.closedPoint O))
  obtain ⟨v, hWitness⟩ := factor_of_closed_point_mem2 (C j).ι Q hj
  rw [hWitness, ← Category.assoc, ← spec_map_comp] at hQ
  obtain ⟨f, h3, h4⟩ := exists_basic_open_neighborhood
    ((C j).ι.isOpenEmbedding.isOpen_range.preimage (C i₀).ι.continuous)
    (q := PrimeSpectrum.comap z (IsLocalRing.closedPoint _))
    ⟨_, (congrArg (· (IsLocalRing.closedPoint _)) hQ).symm⟩
  obtain ⟨g, k, h5⟩ := basic_open_fraction_coordinates (C j).ι (C i₀).ι f h4
  have h6 : z f ≠ 0 := fun k => h3 (by
    change z f ∈ IsLocalRing.maximalIdeal _
    rw [k]
    exact zero_mem _)
  obtain ⟨v', h7, hBound104⟩ := h5 _ z h6
  obtain rfl := ring_hom_eq_of_chart_comp_eq _ (hQ.symm.trans h7)
  choose y one_le_y y2 using fun l => (v ((C j).x l)).2
  have hGrowth : ∀ l, ∀ᶠ n in hyperfilter ℕ, y l n * w n f ^ k ((C j).x l) = w n (g ((C j).x l)) :=
    fun l => Germ.coe_eq.1 ((congrArg (· * z f ^ k ((C j).x l)) (one_le_y l)).trans (hBound104 ((C j).x l)))
  have hEventNeZero : ∀ᶠ n in hyperfilter ℕ, w n f ≠ 0 :=
    Ultrafilter.eventually_not.2 fun k => h6 (Germ.coe_eq.2 k)
  obtain ⟨n, ⟨k1_2, k2⟩, hLower8, hFirstTerm⟩ :=
    ((h0.and hEventNeZero).and ((eventually_all.2 hGrowth).and (eventually_all.2 y2))).exists
  obtain ⟨u, hMulLe18, hLeMulL⟩ := h5 RationalAlgebraicClosure (w n : (C i₀).R →+* RationalAlgebraicClosure) k2
  obtain ⟨u', hMulLe19, hMulBound7⟩ := exists_alg_hom_of_chart_factor ((hw n k1_2).trans hMulLe18)
  refine hP n j u' ⟨hMulLe19, fun l => ?_⟩
  rw [hMulBound7, mul_right_cancel₀ (pow_ne_zero _ k2) ((hLeMulL _).trans (hLower8 l).symm)]
  exact hFirstTerm l

end ArithBounds.AbelianVariety2.Affine

end

section
open ArithBounds.Embedding6
namespace ArithBounds.AbelianVariety2.Affine

open CategoryTheory AlgebraicGeometry MonObj Filter Algebra.TensorProduct
open scoped TensorProduct
variable {M : AlgebraicIntermediateField} [NumberField M] {A : AbelianVariety4 M} (C : FiniteTypeAffineChart A.X.hom)
    {C₀ : FiniteTypeAffineChart A.X.hom} {ε : C₀.R →+* M}
  (hε : η[A.X].left = specMap5 ε ≫ C₀.ι) {o : C₀.R →ₐ[M] RationalAlgebraicClosure} (h1 : RepresentsPoint3 C₀ 1 o)
  (h2 : ∀ a, o a = algebraMap M RationalAlgebraicClosure (ε a))
include hε h2

theorem eventually_division_error_formula :
    ∃ F H : Fin C₀.n → C.R ⊗[M] C.R, EventuallyAtLargePrimes fun _ _ e => ∀ r, 0 ≤ r → r < 1 →
    ∀ P P' w w', RepresentsPoint3 C P w → RepresentsPoint3 C P' w' → PadicCoordinateClose C.x e r w w' → ∃ u,
      RepresentsPoint3 C₀ (P / P') u ∧ ∀ l,
      ‖e (productMap w w' (F l)) - 1‖ ≤ r ∧ (e (u (C₀.x l)) - e (o (C₀.x l))) *
        e (productMap w w' (F l)) = e (productMap w w' (H l)) := by
  obtain ⟨f, g, k, h3, h4⟩ := division_chart_fraction_formula C C₀ hε
  refine ⟨fun l => f ^ k (C₀.x l),
    fun l => g (C₀.x l) - algebraMap M _ (ε (C₀.x l)) * f ^ k (C₀.x l),
    ((eventually_tensor_eval_bounds C.x C.gen f).and5
      (EventuallyAtLargePrimes.forall_finite2 fun l =>
      eventually_tensor_eval_bounds C.x C.gen (f ^ k (C₀.x l)))).mono
      fun p _ e h r hrZeroCond r1 P P' w w' k1_2 k2 hLower8 => ?_⟩
  have h5 := (h.1 r hrZeroCond _ _ _ _ (hLower8.refl_left hrZeroCond) hLower8.symm).2.1
  obtain ⟨u, h6, h7⟩ := h4 P P' w w' k1_2 k2 fun h0 => by
    rw [h0, h3, map_zero, map_one, zero_sub, norm_neg, norm_one] at h5
    exact h5.not_gt r1
  refine ⟨u, h6, fun l => ⟨?_, ?_⟩⟩
  · have := (h.2 l r hrZeroCond _ _ _ _ (hLower8.refl_left hrZeroCond) hLower8.symm).2.1
    rwa [map_pow (productMap w w), h3, one_pow, map_one] at this
  · rw [map_sub, map_mul, AlgHom.commutes, ← h2, ← h7, ← map_sub, ← map_mul, sub_mul]

include h1

theorem eventually_div_close_to_identity : EventuallyAtLargePrimes fun _ _ e => ∀ r, 0 ≤ r → r < 1 →
    ∀ P P' w w', RepresentsPoint3 C P w → RepresentsPoint3 C P' w' →
    PadicCoordinateClose C.x e r w w' → ∃ u, RepresentsPoint3 C₀ (P / P') u ∧
      PadicCoordinateClose C₀.x e r u o := by
  obtain ⟨F, H, h3⟩ := eventually_division_error_formula C hε h2
  refine (h3.and5 ((EventuallyAtLargePrimes.forall_finite2 fun l =>
    eventually_tensor_eval_bounds C.x C.gen (H l)).and5
    (EventuallyAtLargePrimes.forall_finite2 fun l =>
      eventually_integral_base_element (ε (C₀.x l))))).mono fun p _ e h r hrZeroCond r1 P P' w w' k1_2 k2 hLower8 =>
        ?_
  obtain ⟨u, h4, h5⟩ := h.1 r hrZeroCond r1 P P' w w' k1_2 k2 hLower8
  obtain ⟨u', h6, h7⟩ := h.1 r hrZeroCond r1 P P w w k1_2 k1_2 (hLower8.refl_left hrZeroCond)
  obtain rfl := h1.unique2 (div_self' P ▸ h6)
  have hBound104 : ∀ l, ‖e (u (C₀.x l)) - e (o (C₀.x l))‖ ≤ r := fun l => by
    have hFirstTerm := (h.2.1 l r hrZeroCond _ _ _ _ (hLower8.refl_left hrZeroCond) hLower8.symm).2.1
    have hMulLe18 : ‖e (productMap w w' (F l))‖ = 1 := by
      rw [IndexSet.norm_eq_of_sub_lt (a := (1 : PadicAlgCl p))
        (by rw [norm_sub_rev, norm_one]; exact (h5 l).1.trans_lt r1), norm_one]
    rwa [← (h7 l).2, sub_self, zero_mul, sub_zero, ← (h5 l).2, norm_mul, hMulLe18,
      _root_.mul_one] at hFirstTerm
  have hGrowth : ∀ l, ‖e (o (C₀.x l))‖ ≤ 1 := fun l => (h2 _).symm ▸ h.2.2 l
  exact ⟨u, h4, fun l => by
    simpa using IndexSet.norm_add_le5 ((hBound104 l).trans r1.le) (hGrowth l), hGrowth, hBound104⟩

omit C in
theorem eventually_div_quadratic_error2 : EventuallyAtLargePrimes fun _ _ e => ∀ r, 0 ≤ r → r < 1 →
    ∀ P P' w w' u, RepresentsPoint3 C₀ P w →
    RepresentsPoint3 C₀ P' w' → RepresentsPoint3 C₀ (P / P') u → PadicCoordinateClose C₀.x e r w o →
      PadicCoordinateClose C₀.x e r w' o →
    PadicCoordinateClose C₀.x e r u o → ∀ l, ‖e (u (C₀.x l)) - e (o (C₀.x l)) -
      (e (w (C₀.x l)) - e (w' (C₀.x l)))‖ ≤ r * r := by
  obtain ⟨F, H, h3⟩ := eventually_division_error_formula C₀ hε h2
  refine (h3.and5 (EventuallyAtLargePrimes.forall_finite2 fun l =>
    eventually_tensor_eval_bounds C₀.x C₀.gen (H l))).mono
    fun p _ e h r hrZeroCond r1 P P' w w' u k1_2 k2 hLower8 hFirstTerm hMulLe18 hLeMulL l => ?_
  obtain ⟨_, a1, a2⟩ := h.1 r hrZeroCond r1 P P' w w' k1_2 k2 (hFirstTerm.trans hMulLe18.symm)
  obtain ⟨_, b1, b2⟩ := h.1 r hrZeroCond r1 P 1 w o k1_2 h1 hFirstTerm
  obtain ⟨_, c1, c2⟩ := h.1 r hrZeroCond r1 P' 1 w' o k2 h1 hMulLe18
  obtain ⟨_, d1, d2⟩ := h.1 r hrZeroCond r1 P' P' w' w' k2 k2 (hMulLe18.refl_left hrZeroCond)
  obtain rfl := hLower8.unique2 a1
  obtain rfl := k1_2.unique2 (div_one P ▸ b1)
  obtain rfl := k2.unique2 (div_one P' ▸ c1)
  obtain rfl := h1.unique2 (div_self' P' ▸ d1)
  have s1 := (h.2 l r hrZeroCond _ _ _ _ hFirstTerm hMulLe18).2.2
  have s2 := (h.2 l r hrZeroCond _ _ _ _ hMulLe18 hMulLe18).2.2
  convert IndexSet.norm_sub_le2 (IndexSet.norm_add_le5 (IndexSet.norm_sub_le2
    (IndexSet.norm_sub_le2 s1 s2) (norm_mul_le_of_bounds (hLeMulL.sub l) (a2 l).1))
    (norm_mul_le_of_bounds (hFirstTerm.sub l) (b2 l).1)) (norm_mul_le_of_bounds (hMulLe18.sub l) (c2 l).1) using 2
  linear_combination (a2 l).2 - (b2 l).2 + (c2 l).2 - (d2 l).2

omit C in
theorem eventually_nearby_torsion_eq_one :
    EventuallyAtLargePrimes fun p _ e => ∀ Q u, RepresentsPoint3 C₀ Q u → ∀ r < 1,
    PadicCoordinateClose C₀.x e r u o →
    ∀ N : ℕ, N.Coprime p → Q ^ N = 1 → Q = 1 := by
  refine ((eventually_div_close_to_identity C₀ hε h1 h2).and5
    (eventually_div_quadratic_error2 hε h1 h2)).mono
    fun p hp e h Q u k1_2 r₀ r1 k2 N hN hQ => ?_
  obtain ⟨r, hr⟩ : ∃ r, r = ‖fun l => e (u (C₀.x l)) - e (o (C₀.x l))‖ := ⟨_, rfl⟩
  have hrZeroCond : 0 ≤ r := hr ▸ norm_nonneg _
  have r2 : r < 1 := hr ▸ (pi_norm_lt_iff one_pos).2 fun l => (k2.sub l).trans_lt r1
  have hLower8 : PadicCoordinateClose C₀.x e r u o := ⟨k2.left, k2.right, fun l => hr ▸ norm_le_pi_norm
    (fun l => e (u (C₀.x l)) - e (o (C₀.x l))) l⟩
  have key : ∀ n : ℕ, ∃ v, RepresentsPoint3 C₀ (Q⁻¹ ^ n) v ∧ PadicCoordinateClose C₀.x e r v o ∧ ∀ l,
      ‖e (v (C₀.x l)) - e (o (C₀.x l)) + n * (e (u (C₀.x l)) - e (o (C₀.x l)))‖ ≤ r * r := by
    intro n
    induction n with
    | zero => exact ⟨o, h1, hLower8.symm.refl_left hrZeroCond, fun l => by simpa using mul_nonneg hrZeroCond hrZeroCond⟩
    | succ n ih =>
      obtain ⟨v, a1, a2, a3⟩ := ih
      obtain ⟨v', b1, b2⟩ := h.1 r hrZeroCond r2 _ _ _ _ a1 k1_2 (a2.trans hLower8.symm)
      refine ⟨v', by rwa [pow_succ, ← div_eq_mul_inv], b2, fun l => ?_⟩
      convert IndexSet.norm_add_le5 (h.2 r hrZeroCond r2 _ _ _ _ _ a1 k1_2 b1 a2 hLower8 b2 l) (a3 l) using 2
      push_cast
      ring
  obtain ⟨v, a1, -, a3⟩ := key N
  rw [inv_pow, hQ, inv_one] at a1
  obtain rfl := h1.unique2 a1
  have hN' : ‖(N : PadicAlgCl p)‖ = 1 := (IsUltrametricDist.norm_natCast_le_one _ _).antisymm
    (not_lt.1 fun k =>
      hp.out.coprime_iff_not_dvd.1 hN.symm (torsionInput.norm_natCast_lt_one_iff_dvd.1 k))
  have h3 : r ≤ r * r := hr.trans_le ((pi_norm_le_iff_of_nonneg (mul_nonneg hrZeroCond hrZeroCond)).2 fun l => by
    simpa [hN'] using a3 l)
  have h4 : r = 0 := by nlinarith
  exact k1_2.eq_of_coord_eq h1 fun l => e.injective (sub_eq_zero.1 (norm_le_zero_iff.1 (h4 ▸ hLower8.sub l)))

omit C hε h1 h2 in
theorem eventual_prime_to_p_torsion_invariance : EventualPrimeToPTorsionUnramified := by
  intro M _ A
  obtain ⟨J, _, C, hC⟩ := exists_finite_affine_chart_cover2 A.X.hom
  obtain ⟨j₀, ε, hε⟩ := exists_chart_at_identity C hC
  obtain ⟨o, h1, h2⟩ := exists_identity_chart_eval hε
  obtain ⟨m, hm⟩ :=
    ((eventually_exists_integral_chart2 C hC).and5 ((EventuallyAtLargePrimes.forall_finite2 fun j =>
    eventually_div_close_to_identity (C j) hε h1 h2).and5
    (eventually_nearby_torsion_eq_one hε h1 h2))).exists
  refine ⟨m, fun p _ e hp N hN ψ hψ hI P hP => ?_⟩
  obtain ⟨k1_2, k2, hLower8⟩ := hm p hp e
  obtain ⟨j, w, a1, a2⟩ := k1_2 P
  obtain ⟨w', b1, b2⟩ := a1.exists_chart_eval_of_aut_action ⟨ψ, hψ⟩
  have c1 : ∀ l, ‖e (w' ((C j).x l)) - e (w ((C j).x l))‖ < 1 := fun l => by
    simpa [b2] using hI _ (a2 l)
  have c2 := (pi_norm_lt_iff one_pos).2 c1
  obtain ⟨u, d1, d2⟩ := k2 j _ (norm_nonneg _) c2 _ _ _ _ b1 a1
    ⟨fun l => by simpa using IndexSet.norm_add_le5 (c1 l).le (a2 l), a2, norm_le_pi_norm
      fun l => e (w' ((C j).x l)) - e (w ((C j).x l))⟩
  exact (affine_compatible_iff_point_action ⟨ψ, hψ⟩).2 (div_eq_one.1 (hLower8 _ u d1 _ c2 d2 N hN
    (by rw [div_pow, ← map_pow, hP, map_one, div_one])))

end ArithBounds.AbelianVariety2.Affine

end
