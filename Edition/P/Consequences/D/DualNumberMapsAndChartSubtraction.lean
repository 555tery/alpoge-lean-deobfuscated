/- Reading edition
Constructs algebra maps into dual numbers, establishes chart uniqueness and lifting
through nil kernels, and derives subtraction of infinitesimal coordinates from additivity
at the identity.
-/

module
public import P.Consequences.P.ProjectiveGroupFunctorCotangentCriteria

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.InfinitesimalFormExistence
open MvPolynomial TrivSqZeroExt
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (T : ProjectiveGroupFunctor ρ)

def dualNumberHom {A R : Type} [CommRing A] [Algebra k A] [CommRing R] [Algebra k R] (g : A →ₐ[k] R) (δ : A → R)
    (hAddRelation : ∀ a b, δ (a + b) = δ a + δ b) (hmul : ∀ a b, δ (a * b) = g a * δ b + g b * δ a)
    (hc : ∀ c : k, δ (algebraMap k A c) = 0) : A →ₐ[k] DualNumber R where
  toFun a := inl (g a) + inr (δ a)
  map_one' := by
    have := hc 1
    rw [map_one] at this
    ext <;> simp [this]
  map_mul' a b := by ext <;> simp [hmul] <;> ring
  map_zero' := by
    have h0 : δ 0 = 0 := by simpa using hAddRelation 0 0
    ext <;> simp [h0]
  map_add' a b := by ext <;> simp [hAddRelation]
  commutes' c := by ext <;> simp [hc, algebraMap_eq_inl']

theorem dual_number_hom_apply {A R : Type} [CommRing A] [Algebra k A] [CommRing R] [Algebra k R] (g : A →ₐ[k] R)
    (δ : A → R) (hAddRelation hmul hc) (a : A) : dualNumberHom g δ hAddRelation hmul hc a = inl (g a) + inr (δ a) := rfl

def derivationDualHom {L : Type} [CommRing L] [Algebra k L] (D : Derivation k L L) : L →ₐ[k] DualNumber L :=
  dualNumberHom (AlgHom.id k L) D (fun a b => D.map_add a b)
    (fun a b => by simp [D.leibniz, smul_eq_mul]) (fun c => D.map_algebraMap c)

theorem derivation_dual_hom_apply {L : Type} [CommRing L] [Algebra k L] (D : Derivation k L L) (t : L) :
    derivationDualHom D t = inl t + inr (D t) := rfl

theorem chart_coords_unique {R : Type} [CommRing R] [Algebra k R] {P : T.CoordinateFamily R} {j} {x y : Fin (r + 1) → R}
    (hx : T.FieldInequalityAt P j x) (hy : T.FieldInequalityAt P j y) : x = y := by
  have h := T.compatible3 hx hy
  rwa [(T.pointLift hx).1, one_smul] at h

theorem chart_coords_congr {R : Type} [CommRing R] [Algebra k R] {P : T.CoordinateFamily R} {j} {x y : Fin (r + 1) → R}
    (hx : T.FieldInequalityAt P j x) (h : x = y) : T.FieldInequalityAt P j y := h ▸ hx

theorem zero_chart_base_change {o : Fin (r + 1)} {e : Fin (r + 1) → k} (h0 : T.FieldInequalityAt (0 : T.CoordinateFamily k) o e) (R : Type) [CommRing R]
    [Algebra k R] : T.FieldInequalityAt (0 : T.CoordinateFamily R) o fun l => algebraMap k R (e l) := by
  have h := T.mapsTo3 (Algebra.ofId k R) h0
  rwa [map_zero] at h

theorem eq_of_chart_coords_eq {R : Type} [CommRing R] [Algebra k R] {P Q : T.CoordinateFamily R} {j} {x y : Fin (r + 1) → R}
    (hx : T.FieldInequalityAt P j x) (hy : T.FieldInequalityAt Q j y) (h : x = y) : P = Q := T.ext hx (h ▸ hy)

theorem map_map_of_comp_eq {R S U : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] [CommRing U] [Algebra k U]
    (f : R →ₐ[k] S) (f' : S →ₐ[k] U) (g : R →ₐ[k] U) (h : ∀ u, f' (f u) = g u) (P : T.CoordinateFamily R) :
    T.map f' (T.map f P) = T.map g P := by
  rw [T.map_map]; have : f'.comp f = g := AlgHom.ext h
  rw [this]

theorem exists_chart_lift_of_nil_kernel {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (π : S →ₐ[k] R)
    (hπ : Function.Surjective π) (hnil : ∀ s, π s = 0 → IsNilpotent s) (P : T.CoordinateFamily S) {j}
    (h : ∃ y, T.FieldInequalityAt (T.map π P) j y) : ∃ y, T.FieldInequalityAt P j y := by
  obtain ⟨I, hI⟩ := T.isOpen P j
  have h1 : I.map π = ⊤ := (hI R π).1 h
  obtain ⟨a, ha, hA7⟩ := (Ideal.mem_map_iff_of_surjective π hπ).1 (h1 ▸ Submodule.mem_top : (1 : R) ∈ I.map π)
  have hn : IsNilpotent (a - 1) := hnil _ (by simp [hA7])
  have hu : IsUnit a := by simpa using hn.isUnit_one_add
  have hI' : I = ⊤ := Ideal.eq_top_of_isUnit_mem I ha hu
  obtain ⟨y, hy⟩ := (hI S (AlgHom.id k S)).2 (by simp [hI'])
  exact ⟨y, by rwa [T.map_id] at hy⟩

theorem is_nilpotent_of_fst_eq_zero {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M]
    [IsCentralScalar R M] {s : TrivSqZeroExt R M} (h : s.fst = 0) : IsNilpotent s :=
  ⟨2, by ext <;> simp [pow_two, h]⟩

theorem aeval_map_coords2 {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (φ : R →ₐ[k] S)
    (x : Fin (r + 1) → R) (p : MvPolynomial (Fin (r + 1)) k) : aeval (fun i => φ (x i)) p = φ (aeval x p) := by
  rw [← AlgHom.comp_apply, comp_aeval]

def outerDualNumberHom (R : Type) [CommRing R] [Algebra k R] : DualNumber R →ₐ[k] DualNumber (DualNumber R) :=
  dualNumberHom ((inlAlgHom k R R).comp (fstHom k R R)) (fun u => inl u.snd) (fun a b => by simp)
    (fun a b => by ext <;> simp; ring) (fun c => by simp [algebraMap_eq_inl'])

theorem outer_dual_inclusion_apply (R : Type) [CommRing R] [Algebra k R] (u : DualNumber R) :
    outerDualNumberHom (k := k) R u = inl (inl u.fst) + inr (inl u.snd) := rfl

def swap (R : Type) [CommRing R] [Algebra k R] : DualNumber (DualNumber R) →ₐ[k] DualNumber (DualNumber R) :=
  dualNumberHom (dualNumberHom ((fstHom k R R).comp (fstHom k (DualNumber R) (DualNumber R))) (fun s => s.snd.fst)
      (fun a b => by simp) (fun a b => by simp; ring) (fun c => by simp [algebraMap_eq_inl']))
    (fun s => inl s.fst.snd + inr s.snd.snd) (fun a b => by ext <;> simp <;> ring)
    (fun a b => by ext <;> simp [dual_number_hom_apply] <;> ring) (fun c => by ext <;> simp [algebraMap_eq_inl'])

theorem swap_apply2 (R : Type) [CommRing R] [Algebra k R] (s : DualNumber (DualNumber R)) :
    swap (k := k) R s = inl (inl s.fst.fst + inr s.snd.fst) + inr (inl s.fst.snd + inr s.snd.snd) := rfl

def negateInfinitesimal (R : Type) [CommRing R] [Algebra k R] : DualNumber R →ₐ[k] DualNumber R :=
  dualNumberHom (fstHom k R R) (fun u => -u.snd) (fun a b => by simp; ring) (fun a b => by simp; ring)
    (fun c => by simp [algebraMap_eq_inl'])

theorem negate_infinitesimal_apply (R : Type) [CommRing R] [Algebra k R] (u : DualNumber R) :
    negateInfinitesimal (k := k) R u = inl u.fst + inr (-u.snd) := rfl

theorem identity_chart_sub_of_additive {o : Fin (r + 1)} {e : Fin (r + 1) → k} (h0 : T.FieldInequalityAt (0 : T.CoordinateFamily k) o e) (ht : T.AdditiveAtIdentity o e)
    {R : Type} [CommRing R] [Algebra k R] {m m' : Fin (r + 1) → R} {P Q : T.CoordinateFamily (DualNumber R)}
    (hP : T.FieldInequalityAt P o fun a => inl (algebraMap k R (e a)) + inr (m a))
    (hQ : T.FieldInequalityAt Q o fun a => inl (algebraMap k R (e a)) + inr (m' a)) :
    T.FieldInequalityAt (P - Q) o fun a => inl (algebraMap k R (e a)) + inr (m a - m' a) := by
  have hN : T.FieldInequalityAt (T.map (negateInfinitesimal R) Q) o fun a => inl (algebraMap k R (e a)) + inr (-m' a) :=
    chart_coords_congr T (T.mapsTo3 _ hQ) (by funext a; simp [negate_infinitesimal_apply])
  have hz : Q + T.map (negateInfinitesimal R) Q = 0 :=
    eq_of_chart_coords_eq T (ht R m' (fun a => -m' a) Q _ hQ hN) (zero_chart_base_change T h0 _) (by funext a; ext <;> simp [algebraMap_eq_inl'])
  have h := ht R m (fun a => -m' a) P _ hP hN
  rw [← neg_eq_of_add_eq_zero_right hz, ← sub_eq_add_neg] at h
  exact chart_coords_congr T h (by funext a; simp [sub_eq_add_neg])

theorem chart_of_invalid_chart {R : Type} [CommRing R] [Algebra k R] {P : T.CoordinateFamily R} {j} {x : Fin (r + 1) → R}
    (hP : T.FieldInequalityAt P j x) (hj : ¬T.degreeBound30 j) (Q : T.CoordinateFamily R) (i) (y : Fin (r + 1) → R) : T.FieldInequalityAt Q i y := by
  have : Subsingleton R := not_nontrivial_iff_subsingleton.mp fun h => hj (T.chartOf2 hP)
  obtain ⟨I, hI⟩ := T.isOpen Q i
  obtain ⟨z, hz⟩ := (hI R (AlgHom.id k R)).2 (Subsingleton.elim _ _)
  rw [T.map_id] at hz
  exact chart_coords_congr T hz (Subsingleton.elim _ _)

end ArithmeticResults.LogCotangent2.InfinitesimalFormExistence
