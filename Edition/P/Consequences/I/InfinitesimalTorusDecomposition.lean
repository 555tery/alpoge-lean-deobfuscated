/- Reading edition
Uses dual numbers to decompose infinitesimal differences in extension coordinates into
polynomial expressions in base tangent coordinates and constant multiples of logarithmic
torus derivatives.
-/

module
public import P.Consequences.T.TorusExtensionProjectiveCharts
public import P.Consequences.A.AdditivityOfInfinitesimalChartCoordinates

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open Module MvPolynomial TrivSqZeroExt
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

private theorem aeval_dual_number_eq_sum_pderiv {R : Type} [CommRing R] [Algebra k R] (ξ compositeMap : Fin (r + 1) → R)
    (p : MvPolynomial (Fin (r + 1)) k) :
    aeval (fun m => inl (ξ m) + inr (compositeMap m) : Fin (r + 1) → DualNumber R) p =
      inl (aeval ξ p) + inr (∑ n, aeval ξ (pderiv n p) * compositeMap n) := by
  induction p using MvPolynomial.induction_on with
  | C a => ext <;> simp [algebraMap_eq_inl']
  | add p q hp hq => rw [map_add, hp, hq]; ext <;> simp [Finset.sum_add_distrib, add_mul]
  | mul_X p i hp =>
    rw [map_mul, hp, aeval_X]
    ext
    · simp
    · simp only [snd_mul, snd_add, snd_inl, snd_inr, fst_add, fst_inl, fst_inr, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op, Derivation.leibniz, pderiv_X, Pi.single_apply, map_add, map_mul, aeval_X, add_zero, zero_add,
        apply_ite (aeval ξ), map_zero, map_one, mul_add, add_mul, Finset.sum_add_distrib, ite_mul, mul_ite, one_mul,
        zero_mul, mul_zero, mul_one, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum, Finset.sum_mul]
      rw [add_comm]
      exact congrArg (_ + ·) (Finset.sum_congr rfl fun x _ => by ring)

namespace TorusExtension
variable {T : ProjectiveGroupFunctor ρ} {t : ℕ} {E : TorusExtension T t}

private def infinitesimalUnit {R : Type} [CommRing R] (w : R) : (DualNumber R)ˣ where
  val := inl 1 + inr w
  inv := inl 1 - inr w
  val_inv := by ext <;> simp
  inv_val := by ext <;> simp

private def scaleDualNumberHom (R : Type) [CommRing R] [Algebra k R] (w : R) : DualNumber k →ₐ[k] DualNumber R :=
  InfinitesimalFormExistence.dualNumberHom ((Algebra.ofId k R).comp (fstHom k k k)) (fun u => algebraMap k R u.snd * w)
    (fun a b => by simp [add_mul]) (fun a b => by simp; ring) (fun c => by simp [algebraMap_eq_inl'])

private theorem scaleDualNumberHom_apply (R : Type) [CommRing R] [Algebra k R] (w : R) (u : DualNumber k) :
    scaleDualNumberHom R w u = inl (algebraMap k R u.fst) + inr (algebraMap k R u.snd * w) := rfl

private theorem map_infinitesimalUnit_one (R : Type) [CommRing R] [Algebra k R] (w : R) :
    Units.map (scaleDualNumberHom (k := k) R w : DualNumber k →* DualNumber R) (infinitesimalUnit (1 : k)) = infinitesimalUnit w := by
  apply Units.ext
  ext <;> simp [infinitesimalUnit, scaleDualNumberHom_apply]

private theorem unit_div_constant_part {R : Type} [CommRing R] [Algebra k R] (u : (DualNumber R)ˣ) :
    u / Units.map (((inlAlgHom k R R).comp (fstHom k R R) : DualNumber R →ₐ[k] DualNumber R) :
      DualNumber R →* DualNumber R) u =
      infinitesimalUnit ((u : DualNumber R).snd * ((u⁻¹ : (DualNumber R)ˣ) : DualNumber R).fst) := by
  apply Units.ext
  have hu : ((u⁻¹ : (DualNumber R)ˣ) : DualNumber R).fst * (u : DualNumber R).fst = 1 := by
    rw [← fst_mul, Units.inv_mul, fst_one]
  rw [div_eq_mul_inv, Units.val_mul, Units.coe_map_inv]
  ext
  · simp [infinitesimalUnit]; linear_combination hu
  · simp [infinitesimalUnit, mul_comm]

private theorem torusWeight_one {R : Type} [CommRing R] (ε : Option (Fin t × Bool)) :
    torusFactor (1 : Fin t → Rˣ) ε = 1 := by
  rcases ε with _ | ⟨j, _ | _⟩ <;> simp [torusFactor]

namespace ChartData
variable (D : E.ChartData) {n : ℕ} {ρ' : Fin n → MvPolynomial (Fin (ambientDimension r t + 1)) k}

private theorem section_add_torus_has_coords {R : Type} [CommRing R] [Algebra k R] (b : Fin (r + 1))
    (x : {x : Fin (r + 1) → R // x b = 1 ∧ ∀ i, aeval x (ρ i) = 0}) (u : Fin t → Rˣ) :
    D.FieldInequalityAt (D.sec b R x + E.torusElement (.ofMul u)) ((index r t).symm (b, b, none)) (D.liftedCoords3 b x.1 u) := by
  refine ⟨Or.inl (by simp [IsDiagonalChart]), ?_⟩
  have hidx : (index r t ((index r t).symm (b, b, none))).1 = b := by simp
  have key : ∀ (b' : Fin (r + 1)) (hb : b' = b) (h' : x.1 b' = 1 ∧ ∀ i, aeval x.1 (ρ i) = 0),
      D.sec b R x = D.sec b' R ⟨x.1, h'⟩ := by
    rintro _ rfl _; rfl
  have hat : T.FieldInequalityAt (E.proj (D.sec b R x + E.torusElement (.ofMul u))) (index r t ((index r t).symm (b, b, none))).1 x.1 := by
    rw [hidx, map_add, (E.exact _).2 ⟨_, rfl⟩, add_zero]
    exact D.sectionBound b R x
  refine ⟨x.1, u, hat, congrArg (· + _) (key _ hidx _), ?_⟩
  rw [hidx]

private theorem restrictCoordinates_one_eq_aeval (b : Fin (r + 1)) {R : Type} [CommRing R] [Algebra k R] (x : Fin (r + 1) → R)
    (m : Fin (ambientDimension r t + 1)) :
    D.liftedCoords3 b x 1 m = aeval x (X (index r t m).2.1 * D.H b (index r t m).1 (index r t m).2.2) := by
  simp [liftedCoords3, torusWeight_one]

private theorem exists_torus_tangent_coords (hT : ∀ j, T.degreeBound30 j) (hV : D.LiftSatisfies ρ') (hC : D.LiftSurjective ρ')
    {o : Fin (ambientDimension r t + 1)} {e : Fin (ambientDimension r t + 1) → k}
    (h0 : (D.group hT hV hC).FieldInequalityAt (0 : E.CoordinateFamily k) o e) (j : Fin t) :
    ∃ κ : Fin (ambientDimension r t + 1) → k, (D.group hT hV hC).FieldInequalityAt
      (E.torusElement (.ofMul (Pi.mulSingle j (infinitesimalUnit (1 : k))))) o fun a => inl (e a) + inr (κ a) := by
  set G := D.group hT hV hC
  have h1 : (fun i => Units.map (fstHom k k k : DualNumber k →* k) ((Pi.mulSingle j (infinitesimalUnit (1 : k)) : Fin t → (DualNumber k)ˣ) i)) = 1 := by
    funext i
    by_cases hij : i = j
    · subst hij; apply Units.ext; simp [infinitesimalUnit]
    · simp [Pi.mulSingle_apply, hij]
  have hz : E.map (fstHom k k k) (E.torusElement (.ofMul (Pi.mulSingle j (infinitesimalUnit (1 : k))))) = 0 := by
    rw [E.torusElementMap, h1, ofMul_one, map_zero]
  have hAtZero : G.FieldInequalityAt (G.map (fstHom k k k) (E.torusElement (.ofMul (Pi.mulSingle j (infinitesimalUnit (1 : k)))))) o e := by
    change G.FieldInequalityAt (E.map (fstHom k k k) _) o e
    rw [hz]; exact h0
  obtain ⟨y, hy⟩ := InfinitesimalFormExistence.exists_chart_lift_of_nil_kernel G (fstHom k k k) (fun u => ⟨inl u, rfl⟩)
    (fun s hs => InfinitesimalFormExistence.is_nilpotent_of_fst_eq_zero hs) _ ⟨e, hAtZero⟩
  have hfst := InfinitesimalFormExistence.chart_coords_unique G (G.mapsTo3 (fstHom k k k) hy) hAtZero
  refine ⟨fun a => (y a).snd, InfinitesimalFormExistence.chart_coords_congr G hy (funext fun a => ?_)⟩
  have := congrFun hfst a
  ext <;> simp_all

private theorem torus_tangent_coords_linear (hT : ∀ j, T.degreeBound30 j) (hV : D.LiftSatisfies ρ') (hC : D.LiftSurjective ρ')
    {o : Fin (ambientDimension r t + 1)} {e : Fin (ambientDimension r t + 1) → k}
    (h0 : (D.group hT hV hC).FieldInequalityAt (0 : E.CoordinateFamily k) o e) {κ : Fin t → Fin (ambientDimension r t + 1) → k}
    (hκ : ∀ j, (D.group hT hV hC).FieldInequalityAt (E.torusElement (.ofMul (Pi.mulSingle j (infinitesimalUnit (1 : k))))) o
      fun a => inl (e a) + inr (κ j a))
    {R : Type} [CommRing R] [Algebra k R] (w : Fin t → R) :
    (D.group hT hV hC).FieldInequalityAt (E.torusElement (.ofMul fun i => infinitesimalUnit (w i))) o
      fun a => inl (algebraMap k R (e a)) + inr (∑ j, algebraMap k R (κ j a) * w j) := by
  set G := D.group hT hV hC
  have ht := InfinitesimalFormExistence.additive_at_identity_of_zero_chart G h0
  have key : ∀ s : Finset (Fin t), G.FieldInequalityAt (E.torusElement (.ofMul fun i => if i ∈ s then infinitesimalUnit (w i) else 1)) o
      fun a => inl (algebraMap k R (e a)) + inr (∑ j ∈ s, algebraMap k R (κ j a) * w j) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, if_false, Finset.sum_empty]
      rw [show (Additive.ofMul fun _ : Fin t => (1 : (DualNumber R)ˣ)) = 0 from ofMul_one, map_zero]
      exact InfinitesimalFormExistence.chart_coords_congr G (InfinitesimalFormExistence.zero_chart_base_change G h0 _) (funext fun a => by ext <;> simp [algebraMap_eq_inl'])
    | insert j s hj ih =>
      have hsplit : (fun i => if i ∈ insert j s then infinitesimalUnit (w i) else 1) =
          (fun i => if i ∈ s then infinitesimalUnit (w i) else 1) *
            fun i => Units.map (scaleDualNumberHom (k := k) R (w j) : DualNumber k →* DualNumber R) ((Pi.mulSingle j (infinitesimalUnit (1 : k)) : Fin t → (DualNumber k)ˣ) i) := by
        funext i
        by_cases hij : i = j
        · subst hij; simp [hj, map_infinitesimalUnit_one]
        · simp [hij, Pi.mulSingle_apply]
      rw [hsplit, ofMul_mul, map_add, ← E.torusElementMap]
      have h2 := InfinitesimalFormExistence.chart_coords_congr G (G.mapsTo3 (scaleDualNumberHom (k := k) R (w j)) (hκ j))
        (funext fun a => by simp [scaleDualNumberHom_apply] :
          (fun a => scaleDualNumberHom  (k := k) R (w j) (inl (e a) + inr (κ j a))) =
            fun a => inl (algebraMap k R (e a)) + inr (algebraMap k R (κ j a) * w j))
      exact InfinitesimalFormExistence.chart_coords_congr G (ht R _ _ _ _ ih h2) (funext fun a => by rw [Finset.sum_insert hj, add_comm (algebraMap k R (κ j a) * w j)])
  have := key Finset.univ
  simp only [Finset.mem_univ, if_true] at this
  exact this

theorem exists_infinitesimal_decomposition (hT : ∀ j, T.degreeBound30 j) (hV : D.LiftSatisfies ρ') (hC : D.LiftSurjective ρ') {o : Fin (ambientDimension r t + 1)}
    {e : Fin (ambientDimension r t + 1) → k} (h0 : (D.group hT hV hC).FieldInequalityAt (0 : E.CoordinateFamily k) o e)
    {c : Fin (ambientDimension r t + 1) → Fin (ambientDimension r t + 1) → Fin (ambientDimension r t + 1) →
      MvPolynomial (Fin (ambientDimension r t + 1)) k}
    (hUnfold : (D.group hT hV hC).DescribesInfinitesimalDifference o e c) (a : Fin (ambientDimension r t + 1)) (l : Fin (r + 1)) :
    ∃ (P : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) (κ : Fin t → k),
      ∀ (R : Type) [CommRing R] [Algebra k R] (ξ compositeMap : Fin (r + 1) → R) (U : Fin t → (DualNumber R)ˣ),
        ξ l = 1 → compositeMap l = 0 → (∀ i, aeval (fun m => inl (ξ m) + inr (compositeMap m) : Fin (r + 1) → DualNumber R) (ρ i) = 0) →
        ∑ m, aeval (fun m => (D.liftedCoords3 l (fun m => inl (ξ m) + inr (compositeMap m)) U m).fst)
            (c a ((index r t).symm (l, l, none)) m) * (D.liftedCoords3 l (fun m => inl (ξ m) + inr (compositeMap m)) U m).snd =
          ∑ m, aeval ξ (P m) * compositeMap m +
            ∑ j, algebraMap k R (κ j) * ((U j : DualNumber R).snd * (((U j)⁻¹ : (DualNumber R)ˣ) : DualNumber R).fst) := by
  choose κ hκ using fun j => exists_torus_tangent_coords D hT hV hC h0 j
  set G := D.group hT hV hC
  set c0 := (index r t).symm (l, l, none)
  set Y : Fin (ambientDimension r t + 1) → MvPolynomial (Fin (r + 1)) k :=
    fun m => X (index r t m).2.1 * D.H l (index r t m).1 (index r t m).2.2 with hY
  refine ⟨fun n => ∑ m, bind₁ Y (c a c0 m) * pderiv n (Y m), fun j => κ j a, ?_⟩
  intro R _ _ ξ compositeMap U hl hl' hρ
  set X_dvd_sub_const : Fin (r + 1) → DualNumber R := fun m => inl (ξ m) + inr (compositeMap m) with hDualEq
  have hxd : X_dvd_sub_const l = 1 ∧ ∀ i, aeval X_dvd_sub_const (ρ i) = 0 := ⟨by simp [X_dvd_sub_const, hl, hl'], hρ⟩
  let π : DualNumber R →ₐ[k] DualNumber R := (inlAlgHom k R R).comp (fstHom k R R)
  have hπ : ∀ v, π v = inl v.fst := fun v => rfl
  have hMapEq : ∀ u : Fin t → (DualNumber R)ˣ, G.FieldInequalityAt (D.sec l _ ⟨X_dvd_sub_const, hxd⟩ + E.torusElement (.ofMul u) -
      E.map π (D.sec l _ ⟨X_dvd_sub_const, hxd⟩ + E.torusElement (.ofMul u))) o fun a => inl (algebraMap k R (e a)) +
        inr (∑ m, aeval (fun m => (D.liftedCoords3 l X_dvd_sub_const u m).fst) (c a c0 m) * (D.liftedCoords3 l X_dvd_sub_const u m).snd) := by
    intro u
    have hP := section_add_torus_has_coords D l ⟨X_dvd_sub_const, hxd⟩ u
    refine hUnfold R c0 _ _ _ _ (InfinitesimalFormExistence.chart_coords_congr G hP (funext fun m => (inl_fst_add_inr_snd_eq _).symm)) ?_
    exact InfinitesimalFormExistence.chart_coords_congr G (G.mapsTo3 π hP) (funext fun m => hπ _)
  have h1 := hMapEq U
  have hS := hMapEq 1
  rw [ofMul_one, map_zero, add_zero] at hS
  have hB : G.FieldInequalityAt (E.torusElement (.ofMul U) - E.map π (E.torusElement (.ofMul U))) o fun a => inl (algebraMap k R (e a)) +
      inr (∑ j, algebraMap k R (κ j a) *
        ((U j : DualNumber R).snd * (((U j)⁻¹ : (DualNumber R)ˣ) : DualNumber R).fst)) := by
    have hU : E.torusElement (.ofMul U) - E.map π (E.torusElement (.ofMul U)) = E.torusElement (.ofMul fun i =>
        infinitesimalUnit ((U i : DualNumber R).snd * (((U i)⁻¹ : (DualNumber R)ˣ) : DualNumber R).fst)) := by
      rw [E.torusElementMap, ← map_sub, ← ofMul_div]
      congr 1
      congr 1
      funext i
      rw [Pi.div_apply]
      exact unit_div_constant_part (U i)
    rw [hU]
    exact torus_tangent_coords_linear D hT hV hC h0 hκ _
  have hsum := InfinitesimalFormExistence.additive_at_identity_of_zero_chart G h0 R _ _ _ _ hS hB
  have heq : D.sec l _ ⟨X_dvd_sub_const, hxd⟩ + E.torusElement (.ofMul U) - E.map π (D.sec l _ ⟨X_dvd_sub_const, hxd⟩ + E.torusElement (.ofMul U)) =
      (D.sec l _ ⟨X_dvd_sub_const, hxd⟩ - E.map π (D.sec l _ ⟨X_dvd_sub_const, hxd⟩)) +
        (E.torusElement (.ofMul U) - E.map π (E.torusElement (.ofMul U))) := by
    rw [map_add]; abel
  have h2 := congrArg TrivSqZeroExt.snd
    (congrFun (InfinitesimalFormExistence.chart_coords_unique G h1 ((congrArg (fun P => G.FieldInequalityAt P o _) heq).mpr hsum)) a)
  simp only [snd_add, snd_inl, snd_inr, zero_add] at h2
  rw [h2]
  congr 1
  have hc : ∀ m, D.liftedCoords3 l X_dvd_sub_const 1 m = inl (aeval ξ (Y m)) + inr (∑ n, aeval ξ (pderiv n (Y m)) * compositeMap n) :=
    fun m => by rw [restrictCoordinates_one_eq_aeval, aeval_dual_number_eq_sum_pderiv]
  have hb : ∀ p, aeval (fun m => aeval ξ (Y m)) p = aeval ξ (bind₁ Y p) := fun p => (aeval_bind₁ _ _ _).symm
  simp only [hc, fst_add, fst_inl, fst_inr, add_zero, snd_add, snd_inl, snd_inr, zero_add, hb]
  simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

end ChartData
end TorusExtension
end ArithmeticResults.LogCotangent2
