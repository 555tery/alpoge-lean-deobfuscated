/- Reading edition
Constructs generator changes realizing projective pencil directions while preserving their
span, and normalizes nondegenerate pairs by renaming coordinates away from independent
data.
-/

module

public import P.PrimeCoordinates.E.EventualGramEqualityAndConeTransport

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ProjectiveLifts
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ}

theorem two_le_prime_pow_succ (p j : ℕ) [Fact p.Prime] : 2 ≤ p ^ (j + 1) :=
  Nat.one_lt_pow j.succ_ne_zero (Fact.out : p.Prime).one_lt
private theorem slot_compression_zero_nat_cast (n : ℕ) : slotCompression p 0 (n : ZMod (p ^ (j + 1))) = n := by
  rw [slotCompression, pow_zero, Nat.div_one, ZMod.val_natCast, ZMod.natCast_eq_natCast_iff]
  exact (Nat.mod_modEq _ _).of_dvd (dvd_pow_self p j.succ_ne_zero)
theorem reduce_coeffs_add (a b : LevelVector p j) : reduceCoeffs (a + b) = reduceCoeffs a + reduceCoeffs b :=
  Finsupp.ext fun i => digit_zero_add (a i) (b i)
theorem reduce_coeffs_smul (s : ZMod p) (a : LevelVector p j) : reduceCoeffs ((s.val : ZMod (p ^ (j + 1))) • a) = s • reduceCoeffs a :=
  Finsupp.ext fun i => (digit_zero_mul _ (a i)).trans (by rw [slot_compression_zero_nat_cast, ZMod.natCast_zmod_val]; rfl)
theorem reduce_coeffs_basis (i : ℕ) : reduceCoeffs (basisVector i : LevelVector p j) = Finsupp.single i 1 := by
  rw [reduceCoeffs, Finsupp.mapRange_single, ← Nat.cast_one (R := ZMod (p ^ (j + 1))), slot_compression_zero_nat_cast, Nat.cast_one]
theorem generator_forms_independent (g : LinearGroup p j) : LinearIndependent (ZMod p) ![reduceCoeffs (survives g 0),
    reduceCoeffs (survives g 1)] := by
  obtain ⟨b, -, hb, -⟩ := exists_surjective_group_reduction (p := p) (n := j)
  have base : LinearIndependent (ZMod p) ![(Finsupp.single 0 1 : CoordSpace p), Finsupp.single 1 1] :=
    LinearIndependent.pair_iff.2 fun s t e => ⟨by simpa using congrArg (· 0) e, by simpa using congrArg (· 1) e⟩
  have := base.map' (b g).1.toLinearMap (LinearEquiv.ker _)
  convert this using 1
  ext1 i
  fin_cases i <;> simp [← hb, reduce_coeffs_basis]

def companionPoint : OnePoint (ZMod p) → OnePoint (ZMod p)
  | OnePoint.infty => (0 : ZMod p)
  | (_ : ZMod p) => OnePoint.infty
theorem ne_companion_point (s : OnePoint (ZMod p)) : s ≠ companionPoint s := by
  induction s using OnePoint.rec
  exacts [OnePoint.infty_ne_coe _, OnePoint.coe_ne_infty _]
theorem pencil_companion_independent {d d' : CoordSpace p} (h : LinearIndependent (ZMod p) ![d, d']) (s : OnePoint (ZMod p)) :
    LinearIndependent (ZMod p) ![pencilLine p d d' s, pencilLine p d d' (companionPoint s)] := by
  induction s using OnePoint.rec with
  | infty => exact LinearIndependent.pair_symm_iff.1 (by simpa [pencilLine, companionPoint] using h)
  | coe s => exact (LinearIndependent.pair_add_smul_left_iff s).2 h
theorem pencil_line_ne_zero {d d' : CoordSpace p} (h : LinearIndependent (ZMod p) ![d, d']) (s : OnePoint (ZMod p)) :
    pencilLine p d d' s ≠ 0 := (pencil_companion_independent h s).ne_zero 0

structure ProjectiveGeneratorChange (g g' : LinearGroup p j) (s : OnePoint (ZMod p)) : Prop where
  line : evenLinearForm (survives g' 0) = projectiveForm (evenLinearForm (survives g 0)) (evenLinearForm (survives g 1)) s
  second_line : evenLinearForm (survives g' 1) = projectiveCompanion (evenLinearForm (survives g 0)) (evenLinearForm (survives g 1)) s
  first_reduction : reduceCoeffs (survives g' 0) = pencilLine p (reduceCoeffs (survives g 0)) (reduceCoeffs (survives g 1)) s
  second_reduction : reduceCoeffs (survives g' 1) = pencilLine p (reduceCoeffs (survives g 0)) (reduceCoeffs
      (survives g 1)) (companionPoint s)
  span : Submodule.span (ZMod (p ^ (j + 1))) (survives g' '' ({0, 1} : Finset ℕ)) =
    Submodule.span (ZMod (p ^ (j + 1))) (survives g '' ({0, 1} : Finset ℕ))
private theorem exists_generator_of_independent_pair {a b : LevelVector p j} (h : LinearIndependent
    (ZMod p) ![reduceCoeffs a, reduceCoeffs b]) :
    ∃ g : LinearGroup p j, survives g 0 = a ∧ survives g 1 = b := by
  obtain ⟨g, hg⟩ := exists_partition_chain_coordinates ![a, b] (by convert h using 1; ext1 i; fin_cases i <;> rfl) Fin.valEmbedding
  exact ⟨g, hg 0, hg 1⟩
theorem exists_projective_generator_change (g : LinearGroup p j) (s : OnePoint (ZMod p)) : ∃ g', ProjectiveGeneratorChange g g' s := by
  have h := generator_forms_independent g
  induction s using OnePoint.rec with
  | infty =>
    obtain ⟨g', e₀, e₁⟩ := exists_generator_of_independent_pair (a := survives g 1) (b :=
        survives g 0) (LinearIndependent.pair_symm_iff.1 h)
    refine ⟨g', congrArg evenLinearForm e₀, congrArg evenLinearForm e₁, congrArg reduceCoeffs e₀, by simp [e₁,
        pencilLine, companionPoint], ?_⟩
    simp only [Finset.coe_pair, Set.image_pair, e₀, e₁, Set.pair_comm]
  | coe s =>
    have hReduceAddSmul : reduceCoeffs (survives g 0 + (s.val : ZMod (p ^ (j + 1))) • survives g 1) =
        reduceCoeffs (survives g 0) + s • reduceCoeffs (survives g 1) := by
      rw [reduce_coeffs_add, reduce_coeffs_smul]
    obtain ⟨g', e₀, e₁⟩ := exists_generator_of_independent_pair (hReduceAddSmul ▸ (LinearIndependent.pair_add_smul_left_iff s).2 h)
    refine ⟨g', ?_, congrArg evenLinearForm e₁, (congrArg reduceCoeffs e₀).trans hReduceAddSmul, congrArg reduceCoeffs e₁, ?_⟩
    · rw [e₀, evenLinearForm, linear_form_add, linear_form_smul]
      rfl
    · simp only [Finset.coe_pair, Set.image_pair, e₀, e₁]
      refine Submodule.ext fun x => ?_
      simp only [Submodule.mem_span_pair]
      exact ⟨fun ⟨a, b, e⟩ => ⟨a, b + a * s.val, by rw [← e]; module⟩,
        fun ⟨a, b, e⟩ => ⟨a, b - a * s.val, by rw [← e]; module⟩⟩

omit [Fact p.Prime] in
theorem even_linear_form_survives_one (i : ℕ) : evenLinearForm (survives (1 : LinearGroup p j) i) =
    coord2 (p ^ (j + 1)) (evenEmbedding i) := linear_form_single_one evenEmbedding i
theorem nondegenerate_transformed_pair (g : LinearGroup p j) : Uniform2 (pair2 (evenLinearForm (survives g 0))
    (evenLinearForm (survives g 1))) :=
  (nondegenerate_generator_family g Fin.valEmbedding).comp (uniform_fibers_equiv (piFinTwoEquiv fun _ => ZMod (p ^ (j + 1))))
theorem nondegenerate_lifted_coord (g : LinearGroup p j) (i : ℕ) : Uniform2 (evenLinearForm (survives g i)) :=
  (nondegenerate_family_iff.1 (nondegenerate_generator_family g (⟨fun _ : Unit => i, fun _ _ _ => rfl⟩ : Unit ↪ ℕ))).1 ()
private theorem Uniform2.approx_equal_joint_laws {Γ : Type} [Fintype Γ] {E E' : SampleDomain →
    Γ} (h : Uniform2 E) (h' : Uniform2 E') : ApproxEqualJointLaws E E' :=
  fun c => (h.2 c).trans (h'.2 c).symm
theorem exists_renaming_of_fiberCount_eq {E₁ E₂ : SampleDomain → ZMod (p ^ (j + 1))} (hE : Uniform2 (pair2 E₁ E₂)) :
    ∃ σ : RenamingGroup, rename2 σ E₁ = evenLinearForm (survives (1 : LinearGroup p j) 0) ∧ rename2 σ E₂ =
        evenLinearForm (survives (1 : LinearGroup p j) 1) := by
  obtain ⟨σ, e⟩ := conj' hE.1 (nondegenerate_transformed_pair 1).1 (Uniform2.approx_equal_joint_laws hE
      (nondegenerate_transformed_pair 1))
  exact ⟨σ, congrArg (Prod.fst ∘ ·) e, congrArg (Prod.snd ∘ ·) e⟩
private theorem exists_rename_off_level {Δ : Type} {Z : SampleDomain → Δ} (hDataZ : Loc Z) : ∃ σ : RenamingGroup,
    DependsOffLevelCoordinates p j (rename2 σ Z) := by
  obtain ⟨I, hI⟩ := hDataZ
  let Γ := (n : I) → Fin (SizedIndex.size (n : CoordSlot))
  let N := Fintype.card (Γ × Fin (p ^ (j + 1) + 1))
  have hN : p ^ (j + 1) + 1 ≤ N := by
    simp only [N, Fintype.card_prod, Fintype.card_fin]
    exact Nat.le_mul_of_pos_left _ Fintype.card_pos
  have hq := two_le_prime_pow_succ p j
  have : NeZero N := ⟨by omega⟩
  let e : ZMod N ≃ Γ × Fin (p ^ (j + 1) + 1) := Fintype.equivOfCardEq (ZMod.card N)
  have u : Uniform2 (coord2 N 0) :=
    (nondegenerate_family_iff.1 (nondegenerate_coord_family (q := N) (by omega) (⟨fun _ : Unit => 0, fun _ _ _ => rfl⟩ : Unit ↪ ℕ))).1 ()
  have u' : Uniform2 (Prod.fst ∘ e ∘ coord2 N 0) :=
    (nondegenerate_pair_iff.1 (show Uniform2 (pair2 _ (Prod.snd ∘ e ∘ coord2 N 0)) from u.comp (uniform_fibers_equiv e))).1
  obtain ⟨σ, hσ⟩ := conj' (coordinate_restriction_nondegenerate I).1 u'.1 (Uniform2.approx_equal_joint_laws
      (coordinate_restriction_nondegenerate I) u')
  refine ⟨σ, {digitIndex N 0}, fun ω ω' h => hI fun n hn => ?_, fun l hl => ?_⟩
  · have c : coord2 N 0 ω = coord2 N 0 ω' := by rw [coord2, coord2, h _ (by simp)]
    have : rename2 σ (restrictTo I) ω = rename2 σ (restrictTo I) ω' := by simp only [hσ, Function.comp, c]
    exact congrFun this ⟨n, hn⟩
  · have := congrArg Prod.fst (Finset.mem_singleton.1 hl)
    simp only [digitIndex] at this
    omega
theorem exists_rename_pair_and_independent {E₁ E₂ : SampleDomain → ZMod (p ^ (j + 1))} (hE : Uniform2 (pair2 E₁ E₂))
    {Δ : Type} {Z : SampleDomain → Δ}
    (hDataZ : Indep (pair2 E₁ E₂) Z) : ∃ σ : RenamingGroup, rename2 σ E₁ = evenLinearForm (survives (1 : LinearGroup p j) 0) ∧
      rename2 σ E₂ = evenLinearForm (survives (1 : LinearGroup p j) 1) ∧ DependsOffLevelCoordinates p j (rename2 σ Z) := by
  obtain ⟨τ, I, hI, off⟩ := exists_rename_off_level (p := p) (j := j) hDataZ.2.1
  have u := nondegenerate_transformed_pair (1 : LinearGroup p j)
  have dep : DependsOn (pair2 (evenLinearForm (survives (1 : LinearGroup p j) 0)) (evenLinearForm (survives (1 : LinearGroup p j) 1)))
      (({digitIndex (p ^ (j + 1)) (evenEmbedding 0), digitIndex (p ^ (j + 1)) (evenEmbedding 1)} : Finset CoordSlot) :
          Set CoordSlot) := fun ω ω' h => by
    simp only [even_linear_form_survives_one, pair2, coord2]
    rw [h _ (by simp), h _ (by simp)]
  have ind := indep_of_disjoint_supports dep hI (by simp [off])
  obtain ⟨σ, e⟩ := conj' (hE.1.pair2 hDataZ.2.1) (u.1.pair2 ind.2.1) fun c => by
    have law : prob (fun ω => rename2 τ Z ω = c.2) = prob fun ω => Z ω = c.2 := prob_rename τ (hDataZ.2.1.comp (· = c.2))
    simp only [Prod.ext_iff (y := c)]
    rw [hDataZ.2.2, ind.2.2, law, Uniform2.approx_equal_joint_laws hE u]
  have eZ : rename2 σ Z = rename2 τ Z := congrArg (Prod.snd ∘ ·) e
  exact ⟨σ, congrArg (Prod.fst ∘ Prod.fst ∘ ·) e, congrArg (Prod.snd ∘ Prod.fst ∘ ·) e, I, eZ ▸ hI, off⟩
theorem norm_from_zero_rename (σ : RenamingGroup) (x : W.M.F) : norm2 (σ • x) = norm2 x := by rw [norm2, norm2,
    ← dist_smul σ x, action_zero]
theorem smul_shifted_step_eq_rename {q y : LevelFunction W (j + 1)} (hq : Eqv q) (hy : Eqv y) {E₁ E₂ : SampleDomain → ZMod (p ^ (j + 1))}
    (hE : Uniform2 (pair2 E₁ E₂)) (σ : RenamingGroup) (s) : σ • component2 q y E₁ E₂ s =
        component2 q y (rename2 σ E₁) (rename2 σ E₂) s := by
  obtain ⟨u, u', -⟩ := nondegenerate_pair_iff.1 (nondegenerate_shear hE s).1
  rw [component2, smul_box2, hq σ _ u, hy σ _ u']
  induction s using OnePoint.rec <;> rfl

variable [W.IsDense]
theorem isAdapted_of_fixed_other_indices {x : LevelFunction W (j + 1)} (hx : Eqv x) (g : LinearGroup p j) :
    (coordinateExpansion evenEmbedding g 0).IsAdapted W (x (evenLinearForm (survives g 1))) := by
  have u := (nondegenerate_pair_iff.1 (nondegenerate_transformed_pair (1 : LinearGroup p j))).2.1
  have e : x (evenLinearForm (survives g 1)) = rho2 _ evenEmbedding g • x (evenLinearForm (survives 1 1)) := by
    rw [hx _ _ u, rho_apply_linear_form evenEmbedding (two_le_prime_pow_succ p j)]
    rfl
  rw [e, SignedDigitExpansion.IsAdapted, coordinateExpansion, inv_smul_smul]
  refine ((hx.perm_apply_eq_of_fixes_torsion u).supported_on_of_depends_on (I := {digitIndex (p ^ (j + 1))
      (evenEmbedding 1)}) fun ω ω' h => ?_).agreeOff
    (Finset.disjoint_singleton.2 fun e => zero_ne_one (evenEmbedding.injective (congrArg Prod.snd e)))
  rw [even_linear_form_survives_one, coord2, coord2, h _ (by simp)]
theorem AvoidsLevelCoordinates.agreeOff {y : W.M.F} (hy : AvoidsLevelCoordinates p j y) (i : ℕ) :
    (coordinateExpansion evenEmbedding (1 : LinearGroup p j) i).IsAdapted W y := by
  obtain ⟨I, hI, off⟩ := hy
  rw [SignedDigitExpansion.IsAdapted, coordinateExpansion, map_one, inv_one, one_smul]
  exact hI.agreeOff (by simp [off])

end AuxiliaryTheory.PrimeCoordinates.ProjectiveLifts
