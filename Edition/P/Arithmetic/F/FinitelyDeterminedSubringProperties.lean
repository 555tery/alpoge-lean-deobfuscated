/- Reading edition
Develops closure properties of subring predicates witnessed by finitely many elements,
covering constants, conjunctions, existentials, finite universal statements, generated
subrings, integral closures and unit conditions.
-/

import P.Arithmetic.H.HypothesisBundleChainFirstHalf

namespace ArithmeticCore.Pipeline.BoundedFibers
open coordinateData.V Polynomial
open scoped Classical Polynomial.Bivariate
variable {K L : Type} [Field K] [Field L] [Algebra K L] {P P' : Subring K → Prop}

theorem finitely_determined_const (p : Prop) : IsFinitelyDetermined fun _ : Subring K => p := fun _ h => ⟨∅, by simp, fun _ _ => h⟩

theorem finitely_determined_mem (a : K) : IsFinitelyDetermined fun R : Subring K => a ∈ R :=
  fun _ h => ⟨{a}, by simpa, fun _ h => by simpa using h⟩

theorem finitely_determined_congr (h : IsFinitelyDetermined P) (e : ∀ R, P' R ↔ P R) : IsFinitelyDetermined P' := by
  rwa [show P' = P from funext fun R => propext (e R)]

theorem finitely_determined_and (h : IsFinitelyDetermined P) (h' : IsFinitelyDetermined P') : IsFinitelyDetermined fun R => P R ∧ P' R := fun R ⟨a, a'⟩ => by
  obtain ⟨s, hs, f⟩ := h R a
  obtain ⟨s', hs', f'⟩ := h' R a'
  refine ⟨s ∪ s', by simp [hs, hs'], fun R' e => ?_⟩
  rw [Finset.coe_union, Set.union_subset_iff] at e
  exact ⟨f _ e.1, f' _ e.2⟩

theorem finitely_determined_exists {ι : Sort*} {P : ι → Subring K → Prop} (h : ∀ i, IsFinitelyDetermined (P i)) : IsFinitelyDetermined fun R => ∃ i, P i R :=
  fun R ⟨i, a⟩ => by
    obtain ⟨s, hs, f⟩ := h i R a
    exact ⟨s, hs, fun R' e => ⟨i, f _ e⟩⟩

theorem finitely_determined_imp {p : Prop} (h : p → IsFinitelyDetermined P) : IsFinitelyDetermined fun R => p → P R := by
  by_cases e : p
  · exact finitely_determined_congr (h e) (by simp [e])
  · exact finitely_determined_congr (finitely_determined_const True) (by simp [e])

theorem finitely_determined_forall_finset {ι : Type} (T : Finset ι) {P : ι → Subring K → Prop} (h : ∀ i, IsFinitelyDetermined (P i)) :
    IsFinitelyDetermined fun R => ∀ i ∈ T, P i R := by
  induction T using Finset.induction_on with
  | empty => exact finitely_determined_congr (finitely_determined_const True) (by simp)
  | insert i T _ ih => exact finitely_determined_congr (finitely_determined_and (h i) ih) (by simp)

theorem finitely_determined_forall_of_finset {ι : Type} (T : Finset ι) {P : ι → Subring K → Prop} (h : ∀ i, IsFinitelyDetermined (P i))
    (h' : ∀ i ∉ T, ∀ R, P i R) : IsFinitelyDetermined fun R => ∀ i, P i R :=
  finitely_determined_congr (finitely_determined_forall_finset T h) fun R => ⟨fun a i _ => a i, fun a i => if e : i ∈ T then a i e else h' i e R⟩

theorem finitely_determined_forall_fintype {ι : Type} [Fintype ι] {P : ι → Subring K → Prop} (h : ∀ i, IsFinitelyDetermined (P i)) :
    IsFinitelyDetermined fun R => ∀ i, P i R := finitely_determined_forall_of_finset Finset.univ h (by simp)

theorem finitely_determined_mem_gen (s : Set L) (y : L) : IsFinitelyDetermined fun R : Subring K => y ∈ gen R s := fun R h => by
  have two : ∀ {x y z : L}, (∀ C : Subring L, x ∈ C → y ∈ C → z ∈ C) →
      (∃ t : Finset K, ↑t ⊆ (R : Set K) ∧ ∀ R' : Subring K, ↑t ⊆ (R' : Set K) → x ∈ gen R' s) →
      (∃ t : Finset K, ↑t ⊆ (R : Set K) ∧ ∀ R' : Subring K, ↑t ⊆ (R' : Set K) → y ∈ gen R' s) →
      ∃ t : Finset K, ↑t ⊆ (R : Set K) ∧ ∀ R' : Subring K, ↑t ⊆ (R' : Set K) → z ∈ gen R' s := by
    rintro x y z H ⟨t, ht, f⟩ ⟨t', ht', f'⟩
    refine ⟨t ∪ t', by simp [ht, ht'], fun R' e => ?_⟩
    rw [Finset.coe_union, Set.union_subset_iff] at e
    exact H _ (f _ e.1) (f' _ e.2)
  induction h using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨a, ha, rfl⟩ | hx
    · exact ⟨{a}, by simpa, fun _ e => algebraMap_mem_gen (by simpa using e)⟩
    · exact ⟨∅, by simp, fun _ _ => mem_gen_of_mem hx⟩
  | zero => exact ⟨∅, by simp, fun _ _ => zero_mem _⟩
  | one => exact ⟨∅, by simp, fun _ _ => one_mem _⟩
  | add x y _ _ hx hy => exact two (fun _ => add_mem) hx hy
  | neg x _ hx => exact two (fun _ a _ => neg_mem a) hx hx
  | mul x y _ _ hx hy => exact two (fun _ => mul_mem) hx hy

theorem isIntegral_iff_exists_monic_coeff_mem (C : Subring L) (x : L) :
    IsIntegral C x ↔ ∃ p : L[X], (p.Monic ∧ p.eval x = 0) ∧ ∀ i, p.coeff i ∈ C := by
  constructor
  · rintro ⟨p, hp, e⟩
    exact ⟨p.map (algebraMap C L), ⟨hp.map _, by rwa [eval_map]⟩, fun i => by rw [coeff_map]; exact (p.coeff i).2⟩
  · rintro ⟨p, ⟨hp, e⟩, hc⟩
    have : p ∈ lifts (algebraMap C L) := (lifts_iff_coeff_lifts p).2 fun i => ⟨⟨_, hc i⟩, rfl⟩
    obtain ⟨q, rfl, -, hq⟩ := lifts_and_natDegree_eq_and_monic this hp
    exact ⟨q, hq, by rwa [eval_map] at e⟩

theorem finitely_determined_mem_integralClosure (φ y : L) : IsFinitelyDetermined fun R : Subring K => y ∈ hScaleBound10 R φ :=
  finitely_determined_congr (finitely_determined_exists fun p : L[X] => finitely_determined_and (finitely_determined_const _) (finitely_determined_forall_of_finset p.support (fun i => finitely_determined_mem_gen {φ} (p.coeff i))
    fun i hi R => by rw [notMem_support_iff.1 hi]; exact zero_mem _)) fun _ => mem_integralClosureOfGenerator_iff.trans (isIntegral_iff_exists_monic_coeff_mem _ _)

theorem finitely_determined_isUnit_gen (s : Set L) (y : L) : IsFinitelyDetermined fun R : Subring K => IsSubringUnit (gen R s) y :=
  finitely_determined_and (finitely_determined_const _) (finitely_determined_and (finitely_determined_mem_gen _ _) (finitely_determined_mem_gen _ _))

theorem finitely_determined_isUnit (y : K) : IsFinitelyDetermined fun R : Subring K => IsSubringUnit R y :=
  finitely_determined_and (finitely_determined_const _) (finitely_determined_and (finitely_determined_mem _) (finitely_determined_mem _))

theorem eventually_coeffs_mem (p : K[X][Y]) : IsFinitelyDetermined fun R : Subring K => ∀ i j, (p.coeff i).coeff j ∈ R :=
  finitely_determined_forall_of_finset p.support (fun i => finitely_determined_forall_of_finset (p.coeff i).support (fun _ => finitely_determined_mem _)
    fun j hj R => by rw [notMem_support_iff.1 hj]; exact zero_mem _)
    fun i hi R j => by rw [notMem_support_iff.1 hi]; exact zero_mem _

theorem finitely_determined_weightedSpan {n : ℕ} (e : Fin n → L) (y : L) : IsFinitelyDetermined fun R : Subring K => InSubringSpan R e y :=
  finitely_determined_exists fun _ => finitely_determined_and (finitely_determined_forall_fintype fun _ => finitely_determined_mem _) (finitely_determined_const _)

theorem property_transfer (h : IsFinitelyDetermined P) (a : ∀ R, P' R → P R) (b : ∀ R R', P' R → P R' → P' R') : IsFinitelyDetermined P' := fun R e => by
  obtain ⟨s, hs, f⟩ := h R (a R e)
  exact ⟨s, hs, fun R' e' => b R R' e (f _ e')⟩

variable {m : ℕ} (Q : Fin m → Place2 K L)

theorem finitely_determined_growth (c : GaussianRayAgreement K L m) : IsFinitelyDetermined fun R : Subring K => c.Good R Q := by
  have h1 : IsFinitelyDetermined fun R : Subring K => ∀ i j, (c.G.coeff i).coeff j ∈ R ∧ (c.h.coeff i).coeff j ∈ R :=
    finitely_determined_congr (finitely_determined_and (eventually_coeffs_mem c.G) (eventually_coeffs_mem c.h)) (by simp [forall_and])
  have h2 : IsFinitelyDetermined fun R : Subring K =>
      ∃ p ∈ ({coeffDerivative5 c.G, derivative c.G, hessianDet c.G} : Set K[X][Y]), IsSubringUnit (c.ring R) (c.val p) :=
    finitely_determined_exists fun _ => finitely_determined_and (finitely_determined_const _) (finitely_determined_isUnit_gen _ _)
  have h3 : IsFinitelyDetermined fun R : Subring K => ∀ j, c.points9 = some j → IsSubringUnit (c.ring R) (c.val (derivative c.G)) ∧
      (∀ y ∈ ({c.φ, c.z, (c.val c.h)⁻¹} : Set L), (Q j).1 y ≤ 1 ∧ (Q j).ev y ∈ R) ∧
      (c.z - algebraMap K L ((Q j).ev c.z)) / c.residualTerm Q ∈ c.ring R :=
    finitely_determined_forall_fintype fun j => finitely_determined_imp fun _ => finitely_determined_and (finitely_determined_isUnit_gen _ _) (finitely_determined_and (finitely_determined_forall_of_finset {c.φ, c.z, (c.val c.h)⁻¹}
      (fun _ => finitely_determined_imp fun _ => finitely_determined_and (finitely_determined_const _) (finitely_determined_mem _)) fun y hy _ h => absurd (by simpa using h) hy)
      (finitely_determined_mem_gen _ _))
  exact property_transfer (finitely_determined_and h1 (finitely_determined_and h2 h3)) (fun _ h => ⟨h.coeff, h.nodal, h.point⟩) fun _ _ h a =>
    ⟨h.tr, h.monic, h.degree, h.root, h.top, a.1, h.ne, a.2.1, h.off, a.2.2⟩

theorem finitely_determined_datum (d : Derivation K L L) (k : ℕ) (Δ : ChartFamily K L m) :
    IsFinitelyDetermined fun R : Subring K => Δ.Good R Q d k := by
  have h1 : IsFinitelyDetermined fun R : Subring K => ∀ b, InSubringSpan R Δ.e (Δ.u b) ∧ Δ.φ b ∈ Δ.ring R b :=
    finitely_determined_forall_fintype fun _ => finitely_determined_and (finitely_determined_weightedSpan _ _) (finitely_determined_mem_gen _ _)
  have h2 : IsFinitelyDetermined fun R : Subring K => ∀ b i, Δ.e i / Δ.u b ∈ hScaleBound10 R (Δ.φ b) :=
    finitely_determined_forall_fintype fun _ => finitely_determined_forall_fintype fun _ => finitely_determined_mem_integralClosure _ _
  have h3 : IsFinitelyDetermined fun R : Subring K => ∀ b, ∀ c ∈ Δ.toImportedCharts b, c.φ = Δ.φ b ∧ c.Good R Q ∧ c.z ∈ Δ.ring R b ∧
      (∀ i, Δ.e i / Δ.u b ∈ c.ring R) ∧ IsSubringUnit (c.ring R) (Δ.u b / c.chartRatio Q d ^ k) :=
    finitely_determined_forall_fintype fun _ => finitely_determined_forall_finset _ fun c => finitely_determined_and (finitely_determined_const _) (finitely_determined_and (finitely_determined_growth Q c) (finitely_determined_and (finitely_determined_mem_gen _ _)
      (finitely_determined_and (finitely_determined_forall_fintype fun _ => finitely_determined_mem_gen _ _) (finitely_determined_isUnit_gen _ _))))
  have h4 : IsFinitelyDetermined fun R : Subring K => ∀ b, ∃ β : GaussianRayAgreement K L m → L, (∀ c, β c ∈ Δ.ring R b) ∧
      ∑ c ∈ Δ.toImportedCharts b, β c * c.val c.h = 1 := by
    refine finitely_determined_forall_fintype fun b => finitely_determined_congr (finitely_determined_exists fun β : GaussianRayAgreement K L m → L => finitely_determined_and (finitely_determined_forall_finset (Δ.toImportedCharts b)
      fun c => finitely_determined_mem_gen (Set.range fun i => Δ.e i / Δ.u b) (β c))
      (finitely_determined_const (∑ c ∈ Δ.toImportedCharts b, β c * c.val c.h = 1))) fun R => ⟨fun ⟨β, a, e⟩ => ⟨β, fun c _ => a c, e⟩, ?_⟩
    rintro ⟨β, a, e⟩
    refine ⟨fun c => if c ∈ Δ.toImportedCharts b then β c else 0, fun c => ?_, e ▸ Finset.sum_congr rfl fun c hc => by simp [hc]⟩
    beta_reduce
    split_ifs with hc
    exacts [a c hc, zero_mem _]
  refine property_transfer (finitely_determined_and h1 (finitely_determined_and h2 (finitely_determined_and h3 (finitely_determined_and h4 (finitely_determined_and ?_ ?_)))))
    (fun _ h => ⟨h.mem, h.integral, h.chart2, h.cover, h.discr, h.dual⟩) fun _ _ h a =>
    ⟨h.tr, h.indep, h.span, a.1, a.2.1, h.normal, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1, a.2.2.2.2.2⟩
  · exact finitely_determined_forall_fintype fun _ => finitely_determined_exists fun _ => finitely_determined_exists fun _ => finitely_determined_exists fun _ =>
      finitely_determined_and (finitely_determined_forall_fintype fun _ => finitely_determined_mem_gen _ _) (finitely_determined_and (finitely_determined_const _) (finitely_determined_isUnit _))
  · exact finitely_determined_exists fun _ => finitely_determined_exists fun _ => finitely_determined_exists fun _ =>
      finitely_determined_and (finitely_determined_forall_fintype fun _ => finitely_determined_mem_gen _ _) (finitely_determined_and (finitely_determined_const _) (finitely_determined_isUnit _))

end ArithmeticCore.Pipeline.BoundedFibers
