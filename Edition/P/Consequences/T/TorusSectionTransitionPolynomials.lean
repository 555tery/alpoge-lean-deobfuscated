/- Reading edition
Constructs polynomial descriptions of torus transitions between natural chart sections by
clearing denominators on universal overlaps and establishing compatibility across three
charts.
-/

module
public import P.Consequences.T.TorusExtensionChartData

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open Module MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace TorusExtension

abbrev ChartPoint (ρ : ι → MvPolynomial (Fin (r + 1)) k) (b : Fin (r + 1)) (R : Type) [CommRing R]
    [Algebra k R] : Type :=
  {x : Fin (r + 1) → R // x b = 1 ∧ ∀ i, aeval x (ρ i) = 0}

private theorem torus_coord_one {t : ℕ} {R : Type} [CommRing R] (ε : Option (Fin t × Bool)) :
    torusFactor (1 : Fin t → Rˣ) ε = 1 := by
  rcases ε with _ | ⟨j, _ | _⟩ <;> simp [torusFactor]

section Universal
variable {T : ProjectiveGroupFunctor ρ} {t : ℕ} {E : TorusExtension T t} (hT : ∀ j, T.degreeBound30 j)
  (σ : ∀ (b : Fin (r + 1)) (R : Type) [CommRing R] [Algebra k R], ChartPoint ρ b R → E.CoordinateFamily R)
  (hσ : ∀ (b : Fin (r + 1)) (R : Type) [CommRing R] [Algebra k R] (x : ChartPoint ρ b R),
    T.FieldInequalityAt (E.proj (σ b R x)) b x.1)
  (hMapEq12 : ∀ (b : Fin (r + 1)) (R S : Type) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (f : R →ₐ[k] S) (x : ChartPoint ρ b R) (y : ChartPoint ρ b S), (∀ l, y.1 l = f (x.1 l)) →
    E.map f (σ b R x) = σ b S y)

include hT in
private theorem rescale_chart_point {b c : Fin (r + 1)} {R : Type} [CommRing R] [Algebra k R] {x : Fin (r + 1) → R}
    (hx : x b = 1 ∧ ∀ i, aeval x (ρ i) = 0) {u : R} (hu : u * x c = 1) :
    (fun l => u * x l) c = 1 ∧ ∀ i, aeval (fun l => u * x l) (ρ i) = 0 := by
  obtain ⟨P, hP⟩ := T.exists_point_of_chart_solution (hT b) hx.1 hx.2
  exact T.pointLift (T.smul (hT c) hP hu)

include hT in
private theorem exists_universal_overlap_algebra (b c : Fin (r + 1)) :
    ∃ (V : Type) (_ : CommRing V) (_ : Algebra k V) (x : ChartPoint ρ b V) (y : ChartPoint ρ c V),
      (∀ l, x.1 l = x.1 c * y.1 l) ∧
      (∀ v : V, ∃ (p : MvPolynomial (Fin (r + 1)) k) (n : ℕ), aeval x.1 p = x.1 c ^ n * v) ∧
      ∀ (R : Type) [CommRing R] [Algebra k R] (x' : ChartPoint ρ b R) (y' : ChartPoint ρ c R),
        (∀ l, x'.1 l = x'.1 c * y'.1 l) → ∃ ψ : V →ₐ[k] R, ∀ l, ψ (x.1 l) = x'.1 l ∧ ψ (y.1 l) = y'.1 l := by
  classical
  let J : Ideal (MvPolynomial (Fin (r + 1)) k) := Ideal.span (insert (X b - 1) (Set.range ρ))
  let A := MvPolynomial (Fin (r + 1)) k ⧸ J
  let g : A := Ideal.Quotient.mk J (X c)
  let V := Localization.Away g
  let pt : Fin (r + 1) → V := fun l => algebraMap A V (Ideal.Quotient.mk J (X l))
  have hPoint4 : ∀ p, aeval pt p = algebraMap A V (Ideal.Quotient.mk J p) := fun p => by
    have h : (aeval pt : MvPolynomial (Fin (r + 1)) k →ₐ[k] V) =
        (IsScalarTower.toAlgHom k A V).comp (Ideal.Quotient.mkₐ k J) :=
      MvPolynomial.algHom_ext fun l => by simp [pt]; rfl
    exact DFunLike.congr_fun h p
  have hb : pt b = 1 := by
    show algebraMap A V (Ideal.Quotient.mk J (X b)) = 1
    rw [← map_one (algebraMap A V), ← map_one (Ideal.Quotient.mk J)]
    congr 1
    rw [Ideal.Quotient.eq]
    exact Ideal.subset_span (Set.mem_insert _ _)
  have hρ : ∀ i, aeval pt (ρ i) = 0 := fun i => by
    have hmem : ρ i ∈ J := Ideal.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
    rw [hPoint4, Ideal.Quotient.eq_zero_iff_mem.2 hmem, map_zero]
  let w : V := IsLocalization.Away.invSelf g
  have hw : w * pt c = 1 := by rw [mul_comm]; exact IsLocalization.Away.mul_invSelf g
  refine ⟨V, inferInstance, inferInstance, ⟨pt, hb, hρ⟩, ⟨fun l => w * pt l, rescale_chart_point hT ⟨hb, hρ⟩ hw⟩, fun l => ?_,
    fun v => ?_, fun R _ _ x' y' hxy => ?_⟩
  · show pt l = pt c * (w * pt l)
    rw [← mul_assoc, mul_comm (pt c), hw, one_mul]
  · obtain ⟨⟨a, m⟩, hWitness⟩ := IsLocalization.mk'_surjective (Submonoid.powers g) v
    change IsLocalization.mk' V a m = v at hWitness
    subst hWitness
    obtain ⟨n, hn⟩ := m.2
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    refine ⟨p, n, ?_⟩
    show aeval pt p = pt c ^ n * _
    rw [hPoint4, ← IsLocalization.mk'_spec' V (Ideal.Quotient.mk J p) m, ← hn, map_pow]
  · have hKer : J ≤ RingHom.ker (aeval x'.1 : MvPolynomial (Fin (r + 1)) k →ₐ[k] R) := by
      rw [Ideal.span_le]
      rintro p (rfl | ⟨i, rfl⟩)
      · simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, aeval_X, map_one]
        rw [x'.2.1, sub_self]
      · exact x'.2.2 i
    let φ : A →ₐ[k] R := Ideal.Quotient.liftₐ J (aeval x'.1) fun p hp => hKer hp
    have hφ : ∀ p, φ (Ideal.Quotient.mk J p) = aeval x'.1 p := fun p => rfl
    have hu : IsUnit (φ g) := by
      rw [hφ, aeval_X]
      exact IsUnit.of_mul_eq_one (y'.1 b) (by rw [← hxy b, x'.2.1])
    let ψ : V →ₐ[k] R := IsLocalization.Away.liftAlgHom g hu
    have hψ : ∀ a, ψ (algebraMap A V a) = φ a := fun a => by simp [ψ]
    have hPsiImage : ∀ l, ψ (pt l) = x'.1 l := fun l => by
      show ψ (algebraMap A V _) = _
      rw [hψ, hφ, aeval_X]
    have hw' : ψ w * x'.1 c = 1 := by rw [← hPsiImage c, ← map_mul, hw, map_one]
    refine ⟨ψ, fun l => ⟨hPsiImage l, ?_⟩⟩
    show ψ (w * pt l) = y'.1 l
    rw [map_mul, hPsiImage, hxy l]
    linear_combination (y'.1 l) * hw'

include hT hσ in
private theorem section_sub_eq_torus_element {b c : Fin (r + 1)} {R : Type} [CommRing R] [Algebra k R] (x : ChartPoint ρ b R)
    (y : ChartPoint ρ c R) (hxy : ∀ l, x.1 l = x.1 c * y.1 l) :
    ∃ s : Fin t → Rˣ, σ b R x - σ c R y = E.torusElement (.ofMul s) := by
  obtain ⟨P, hP⟩ := T.exists_point_of_chart_solution (hT b) x.2.1 x.2.2
  have hu : y.1 b * x.1 c = 1 := by rw [mul_comm, ← hxy, x.2.1]
  have hPc : T.FieldInequalityAt P c y.1 := by
    have h := T.smul (hT c) hP hu
    convert h using 1
    funext l
    rw [Pi.smul_apply, smul_eq_mul, hxy l, ← mul_assoc, hu, one_mul]
  have h0 : E.proj (σ b R x - σ c R y) = 0 := by
    rw [map_sub, T.ext (hσ b R x) hP, T.ext (hσ c R y) hPc, sub_self]
  obtain ⟨s, hs⟩ := (E.exact _).1 h0
  exact ⟨s.toMul, hs.symm⟩

include hMapEq12 in
private theorem transition_coord_map {b c : Fin (r + 1)} {V R : Type} [CommRing V] [Algebra k V] [CommRing R]
    [Algebra k R] (ψ : V →ₐ[k] R) (x : ChartPoint ρ b V) (y : ChartPoint ρ c V) (x' : ChartPoint ρ b R)
    (y' : ChartPoint ρ c R) (hx : ∀ l, x'.1 l = ψ (x.1 l)) (hy : ∀ l, y'.1 l = ψ (y.1 l)) (s : Fin t → Vˣ)
    (s' : Fin t → Rˣ) (hs : σ b V x - σ c V y = E.torusElement (.ofMul s))
    (hs' : σ b R x' - σ c R y' = E.torusElement (.ofMul s')) (ε : Option (Fin t × Bool)) :
    torusFactor s' ε = ψ (torusFactor s ε) := by
  have h : E.torusElement (.ofMul s') = E.map ψ (E.torusElement (.ofMul s)) := by
    rw [← hs', ← hs, map_sub, hMapEq12 b V R ψ x x' hx, hMapEq12 c V R ψ y y' hy]
  rw [E.torusElementMap] at h
  obtain rfl := Additive.ofMul.injective (E.torusElementInjective h)
  exact torus_factor_map (ψ : V →+* R) s ε

include hT hσ hMapEq12 in
private theorem exists_transition_polynomial (b c : Fin (r + 1)) (ε : Option (Fin t × Bool)) :
    ∃ (n : ℕ) (A : MvPolynomial (Fin (r + 1)) k), ∀ (R : Type) [CommRing R] [Algebra k R] (x : ChartPoint ρ b R)
      (y : ChartPoint ρ c R), (∀ l, x.1 l = x.1 c * y.1 l) → ∀ s : Fin t → Rˣ,
      σ b R x - σ c R y = E.torusElement (.ofMul s) → aeval x.1 A = x.1 c ^ n * torusFactor s ε := by
  obtain ⟨V, _, _, evaluatedRoot, normalizedY, hrel, hnum, hlift⟩ := exists_universal_overlap_algebra hT b c
  obtain ⟨firstCost, hSqrtPos⟩ := section_sub_eq_torus_element hT σ hσ evaluatedRoot normalizedY hrel
  obtain ⟨A, n, hA⟩ := hnum (torusFactor firstCost ε)
  refine ⟨n, A, fun R _ _ x y hxy s hs => ?_⟩
  obtain ⟨ψ, hψ⟩ := hlift R x y hxy
  rw [transition_coord_map σ hMapEq12 ψ evaluatedRoot normalizedY x y (fun l => (hψ l).1.symm) (fun l => (hψ l).2.symm) firstCost s hSqrtPos hs ε,
    ← (hψ c).1, ← map_pow, ← map_mul, ← hA, comp_aeval_apply]
  exact congrArg (fun f => aeval f A) (funext fun l => (hψ l).1.symm)

include hT hσ hMapEq12 in
private theorem transition_polynomial_cocycle (N₁ : ℕ)
    (A : Fin (r + 1) → Fin (r + 1) → Option (Fin t × Bool) → MvPolynomial (Fin (r + 1)) k)
    (hA : ∀ b c ε (R : Type) [CommRing R] [Algebra k R] (x : ChartPoint ρ b R) (y : ChartPoint ρ c R),
      (∀ l, x.1 l = x.1 c * y.1 l) → ∀ s : Fin t → Rˣ, σ b R x - σ c R y = E.torusElement (.ofMul s) →
      aeval x.1 (A b c ε) = x.1 c ^ N₁ * torusFactor s ε)
    (b b' b'' : Fin (r + 1)) (ε : Option (Fin t × Bool)) :
    ∃ m : ℕ, ∀ (R : Type) [CommRing R] [Algebra k R] (x : ChartPoint ρ b R) (x' : ChartPoint ρ b' R),
      (∀ l, x.1 l = x.1 b' * x'.1 l) → ∀ s : Fin t → Rˣ, σ b R x - σ b' R x' = E.torusElement (.ofMul s) →
      x.1 b'' ^ m * (aeval x.1 (A b b'' ε) - x.1 b' ^ N₁ * aeval x'.1 (A b' b'' ε) * torusFactor s ε) = 0 := by
  obtain ⟨V, _, _, evaluatedRoot, normalizedY, hrel, -, hlift⟩ := exists_universal_overlap_algebra hT b b'
  obtain ⟨firstCost, hSqrtPos⟩ := section_sub_eq_torus_element hT σ hσ evaluatedRoot normalizedY hrel
  let W := Localization.Away (evaluatedRoot.1 b'')
  let φ : V →ₐ[k] W := IsScalarTower.toAlgHom k V W
  have hTransformEq7 : ∀ {c : Fin (r + 1)} (z : ChartPoint ρ c V),
      (fun l => φ (z.1 l)) c = 1 ∧ ∀ i, aeval (fun l => φ (z.1 l)) (ρ i) = 0 := fun z =>
    ⟨by simp [z.2.1], fun i => by rw [← comp_aeval_apply, z.2.2 i, map_zero]⟩
  let w : ChartPoint ρ b W := ⟨fun l => φ (evaluatedRoot.1 l), hTransformEq7 evaluatedRoot⟩
  let w' : ChartPoint ρ b' W := ⟨fun l => φ (normalizedY.1 l), hTransformEq7 normalizedY⟩
  let gi : W := IsLocalization.Away.invSelf (evaluatedRoot.1 b'')
  have hgi : gi * w.1 b'' = 1 := by rw [mul_comm]; exact IsLocalization.Away.mul_invSelf _
  let z : ChartPoint ρ b'' W := ⟨fun l => gi * w.1 l, rescale_chart_point hT w.2 hgi⟩
  have hRelation7 : ∀ l, w.1 l = w.1 b' * w'.1 l := fun l => by
    show φ _ = φ _ * φ _
    rw [← map_mul, ← hrel]
  have hwz : ∀ l, w.1 l = w.1 b'' * z.1 l := fun l => by
    show w.1 l = w.1 b'' * (gi * w.1 l)
    rw [← mul_assoc, mul_comm (w.1 b''), hgi, one_mul]
  have hFactorization2 : ∀ l, w'.1 l = w'.1 b'' * z.1 l := fun l => by
    show w'.1 l = w'.1 b'' * (gi * w.1 l)
    linear_combination (-(w'.1 b'') * gi) * hRelation7 l + (gi * w'.1 l) * hRelation7 b'' - (w'.1 l) * hgi
  obtain ⟨t₁, ht₁⟩ := section_sub_eq_torus_element hT σ hσ w z hwz
  obtain ⟨t₂, ht₂⟩ := section_sub_eq_torus_element hT σ hσ w' z hFactorization2
  let sigma_mem : Fin t → Wˣ := fun j => Units.map (φ : V →* W) (firstCost j)
  have hsAux3 : σ b W w - σ b' W w' = E.torusElement (.ofMul sigma_mem) := by
    have h : σ b W w - σ b' W w' = E.map φ (E.torusElement (.ofMul firstCost)) := by
      rw [← hSqrtPos, map_sub, hMapEq12 b V W φ evaluatedRoot w (fun l => rfl), hMapEq12 b' V W φ normalizedY w' (fun l => rfl)]
    rw [h, E.torusElementMap]
  have ht : t₁ = sigma_mem * t₂ := by
    apply Additive.ofMul.injective
    apply E.torusElementInjective
    rw [← ht₁, ofMul_mul, map_add, ← hsAux3, ← ht₂, sub_add_sub_cancel]
  have hZeroTerm : algebraMap V W (aeval evaluatedRoot.1 (A b b'' ε) - evaluatedRoot.1 b' ^ N₁ * aeval normalizedY.1 (A b' b'' ε) * torusFactor firstCost ε)
      = 0 := by
    have e1 := hA b b'' ε W w z hwz t₁ ht₁
    have e2 := hA b' b'' ε W w' z hFactorization2 t₂ ht₂
    have hEstimate12 : φ (torusFactor firstCost ε) = torusFactor sigma_mem ε := (torus_factor_map (φ : V →+* W) firstCost ε).symm
    change φ _ = 0
    rw [map_sub, map_mul, map_mul, map_pow, comp_aeval_apply, comp_aeval_apply, hEstimate12]
    change aeval w.1 _ - w.1 b' ^ N₁ * aeval w'.1 _ * _ = 0
    rw [e1, e2, ht, torus_factor_mul, hRelation7 b'']
    ring
  obtain ⟨⟨_, m, rfl⟩, hm⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (evaluatedRoot.1 b'')) W _).1 hZeroTerm
  refine ⟨m, fun R _ _ x x' hxx' s hs => ?_⟩
  obtain ⟨ψ, hψ⟩ := hlift R x x' hxx'
  have hx : x.1 = fun l => ψ (evaluatedRoot.1 l) := funext fun l => (hψ l).1.symm
  have hx' : x'.1 = fun l => ψ (normalizedY.1 l) := funext fun l => (hψ l).2.symm
  have h := congrArg ψ hm
  rw [map_zero] at h
  simp only [map_mul, map_sub, map_pow, comp_aeval_apply] at h
  rw [transition_coord_map σ hMapEq12 ψ evaluatedRoot normalizedY x x' (fun l => (hψ l).1.symm) (fun l => (hψ l).2.symm) firstCost s hSqrtPos hs ε, hx, hx']
  exact h

end Universal

variable {T : ProjectiveGroupFunctor ρ} {t : ℕ} {E : TorusExtension T t}

theorem exists_transition_data_of_sections (hT : ∀ j, T.degreeBound30 j) (hE : E.HasNaturalChartSections) : Nonempty E.ChartData := by
  choose σ hσ hMapEq12 using hE
  choose n A hA using fun b c ε => exists_transition_polynomial hT σ hσ hMapEq12 b c ε
  obtain ⟨N₁, hN₁⟩ : ∃ N₁, ∀ b c ε, n b c ε ≤ N₁ :=
    ⟨Finset.univ.sup fun q : Fin (r + 1) × Fin (r + 1) × Option (Fin t × Bool) => n q.1 q.2.1 q.2.2,
      fun b c ε => Finset.le_sup (f := fun q : Fin (r + 1) × Fin (r + 1) × Option (Fin t × Bool) =>
        n q.1 q.2.1 q.2.2) (Finset.mem_univ (b, c, ε))⟩
  obtain ⟨A', hA', hAPrime5⟩ : ∃ A' : Fin (r + 1) → Fin (r + 1) → Option (Fin t × Bool) → MvPolynomial (Fin (r + 1)) k,
      (∀ b c ε (R : Type) [CommRing R] [Algebra k R] (x : ChartPoint ρ b R) (y : ChartPoint ρ c R),
        (∀ l, x.1 l = x.1 c * y.1 l) → ∀ s : Fin t → Rˣ, σ b R x - σ c R y = E.torusElement (.ofMul s) →
        aeval x.1 (A' b c ε) = x.1 c ^ N₁ * torusFactor s ε) ∧ ∀ b c, A' b c none = X c ^ N₁ := by
    refine ⟨fun b c ε => ε.elim (X c ^ N₁) fun e => X c ^ (N₁ - n b c (some e)) * A b c (some e),
      fun b c ε R _ _ x y hxy s hs => ?_, fun b c => rfl⟩
    rcases ε with _ | e
    · simp
    · show aeval x.1 (X c ^ (N₁ - n b c (some e)) * A b c (some e)) = _
      rw [map_mul, map_pow, aeval_X, hA b c (some e) R x y hxy s hs, ← mul_assoc, ← pow_add,
        Nat.sub_add_cancel (hN₁ b c (some e))]
  choose m hm using fun b b' b'' ε => transition_polynomial_cocycle hT σ hσ hMapEq12 N₁ A' hA' b b' b'' ε
  obtain ⟨M, hM, hMLe3⟩ : ∃ M, M ≠ 0 ∧ ∀ b b' b'' ε, m b b' b'' ε ≤ M :=
    ⟨(Finset.univ.sup fun q : Fin (r + 1) × Fin (r + 1) × Fin (r + 1) × Option (Fin t × Bool) =>
      m q.1 q.2.1 q.2.2.1 q.2.2.2) + 1, Nat.succ_ne_zero _, fun b b' b'' ε =>
      (Finset.le_sup (f := fun q : Fin (r + 1) × Fin (r + 1) × Fin (r + 1) × Option (Fin t × Bool) =>
        m q.1 q.2.1 q.2.2.1 q.2.2.2) (Finset.mem_univ (b, b', b'', ε))).trans (Nat.le_succ _)⟩
  refine ⟨{
    sec := σ
    sectionBound := hσ
    baseChange5 := hMapEq12
    N := N₁ + M
    H := fun b c ε => X c ^ M * A' b c ε
    none_eq_pow := fun b c => ?_
    chartRestriction := ?_
    chartCompatibility := ?_
    chartVanishing := ?_ }⟩
  · rw [hAPrime5, ← pow_add, Nat.add_comm M N₁]
  · intro b R _ _ Q x hx ε
    have hxx : ∀ l, x l = x b * x l := fun l => by rw [(T.pointLift hx).1, one_mul]
    obtain ⟨s, hs⟩ := section_sub_eq_torus_element hT σ hσ ⟨x, T.pointLift hx⟩ ⟨x, T.pointLift hx⟩ hxx
    have hs1 : s = 1 := by
      apply Additive.ofMul.injective
      apply E.torusElementInjective
      rw [← hs, sub_self, ofMul_one, map_zero]
    have e := hA' b b ε R ⟨x, T.pointLift hx⟩ ⟨x, T.pointLift hx⟩ hxx s hs
    dsimp only at e
    rw [map_mul, map_pow, aeval_X, e, hs1, torus_coord_one, (T.pointLift hx).1]
    simp
  · intro b b' R _ _ Q x x' hx hx' s hs b'' ε
    have hxx : ∀ l, x l = x b' * x' l := fun l => congrFun (T.compatible3 hx hx') l
    have e := hm b b' b'' ε R ⟨x, T.pointLift hx⟩ ⟨x', T.pointLift hx'⟩ hxx s hs
    dsimp only at e
    have e' : x b'' ^ M * (aeval x (A' b b'' ε) - x b' ^ N₁ * aeval x' (A' b' b'' ε) * torusFactor s ε) = 0 := by
      rw [← Nat.sub_add_cancel (hMLe3 b b' b'' ε), pow_add, mul_assoc, e, mul_zero]
    simp only [map_mul, map_pow, aeval_X]
    rw [hxx b''] at e' ⊢
    linear_combination e'
  · intro b c L _ _ Q x hx hc ε
    simp only [map_mul, map_pow, aeval_X, hc, zero_pow hM, zero_mul]

end TorusExtension
end ArithmeticResults.LogCotangent2
