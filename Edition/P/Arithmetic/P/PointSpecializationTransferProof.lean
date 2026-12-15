/- Reading edition
Converts a variety point into a specialization on the function field via stalk local
rings, and shows bounded fractions that are not regular force exceptional coordinates.
-/

module
public import P.Arithmetic.P.PairToAtlasTransferStatements
public import P.Arithmetic.L.LocalRingsAndPointEvaluation

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2
open ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.V.SchemeSetting2 Variety2

namespace PointSpecializationTransfer
variable {k : Type} [Field k] {V : Variety2 k} {F : Type} [Field F] [Algebra k F]

def stalkEquivLocalRing (x : V.X) : V.X.presheaf.stalk x ≃+* localRing2 x :=
  RingEquiv.ofBijective (algebraMap (V.X.presheaf.stalk x) V.K).rangeRestrict
    ⟨fun _ _ h => stalk_algebraMap_injective x (congrArg Subtype.val h), RingHom.rangeRestrict_surjective _⟩

def toRationalPoint2 (P : V.RationalPoint2 F) : ArithmeticCore.V.RationalPoint2 V.K F where
  A := localRing2 P.pt
  φ := P.eval.comp (stalkEquivLocalRing P.pt).symm.toRingHom

theorem mem_converted_ring_iff_regular (P : V.RationalPoint2 F) (f : V.K) : f ∈ (toRationalPoint2 P).A ↔ IsRegularAt2 P.pt f := Iff.rfl

private theorem converted_phi_eq_value (P : V.RationalPoint2 F) (y : localRing2 P.pt) : (toRationalPoint2 P).φ y = P.value2 y := by
  obtain ⟨_, a, rfl⟩ := y
  rw [Variety2.RationalPoint2.value_algebraMap_stalk]
  exact congrArg P.eval ((RingEquiv.symm_apply_eq _).2 rfl)

theorem converted_val_eq_value (P : V.RationalPoint2 F) : (toRationalPoint2 P).val = P.value2 := by
  funext y
  unfold ArithmeticCore.V.RationalPoint2.val
  split_ifs with h
  · exact converted_phi_eq_value P ⟨y, h⟩
  · show 0 = Function.extend (algebraMap _ V.K) P.eval 0 y
    rw [Function.extend_apply' _ _ _ h]
    rfl

private theorem isRegularAt_aeval_and_value_aeval5 (P : V.RationalPoint2 F) {σ : Type} {w : σ → V.K} (hw : ∀ j, IsRegularAt2 P.pt (w j))
    (p : MvPolynomial σ ℤ) : IsRegularAt2 P.pt (MvPolynomial.aeval w p) ∧
      P.value2 (MvPolynomial.aeval w p) = MvPolynomial.aeval (P.value2 ∘ w) p := by
  let w₀ : σ → localRing2 P.pt := fun j => ⟨w j, hw j⟩
  have key : ∀ {S : Type} [CommRing S] (ψ : localRing2 P.pt →+* S),
      ψ (MvPolynomial.aeval w₀ p) = MvPolynomial.aeval (ψ ∘ w₀) p := by
    intro S _ ψ
    rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left,
      RingHom.ext_int (ψ.comp _) (algebraMap ℤ S)]
  have h₁ : MvPolynomial.aeval w p = ((MvPolynomial.aeval w₀ p : localRing2 P.pt) : V.K) :=
    (key (localRing2 P.pt).subtype).symm
  have h₂ : (toRationalPoint2 P).φ (MvPolynomial.aeval w₀ p) = MvPolynomial.aeval (P.value2 ∘ w) p :=
    (key (toRationalPoint2 P).φ).trans (congrArg (fun u => MvPolynomial.aeval u p) (funext fun j => converted_phi_eq_value P (w₀ j)))
  rw [h₁]
  exact ⟨(MvPolynomial.aeval w₀ p).2, (converted_phi_eq_value P _).symm.trans h₂⟩

theorem exceptional_of_irregular_bounded_fraction [NumberField k] {G G' : ℕ → ℕ} (hG : Lift G G') (hL : Size2.BoxEstimates G) {q s g : ℕ}
    (𝒜 : V.Atlas2 q s) (h𝒜 : 𝒜.Size2 g) [NumberField F] (P : V.RationalPoint2 F) (hP : P.pt ∈ (𝒜.U 0).1) {f : V.K}
    (hf : AlgOfSize2 g 𝒜.τ f) (hreg : ¬ IsRegularAt2 P.pt f) : Exceptional2 (G' g) (P.value2 ∘ 𝒜.τ) := by
  obtain ⟨-, -, -, -, hQuot, -, -, -, hGSize, -⟩ := hL
  have hlt : ∀ b, b < G b := fun b => calc
    b < b + 2 := by omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G b := hG.1.2 b
  have hmono : ∀ {σ : Type} {e e' : ℕ} (H : MvPolynomial σ ℤ), e ≤ e' → Bounded2 e H → Bounded2 e' H :=
    fun _ he hH => ⟨hH.1.trans he, hH.2.trans (Nat.pow_le_pow_right (by norm_num) he)⟩
  let E : IndependentParameterField := ⟨V.K, Fin V.dim, 𝒜.τ, 𝒜.independent⟩
  have hsg := h𝒜.1
  have hbase : Function.Injective 𝒜.base := 𝒜.independent.injective.of_comp
  have hdim : V.dim ≤ s := by simpa using Fintype.card_le_of_injective _ hbase
  have product_le_saturatedFamily : E.StructuralData g (𝒜.t 0) := ⟨by simp only [E, Fintype.card_fin]; omega, by simp only [Fintype.card_fin]; omega,
    h𝒜.2 0⟩
  have hgen : f ∈ gen (𝒜.t 0) := by rw [𝒜.adjoinTop]; trivial
  obtain ⟨a, b, -, hb, hNonneg6, hab⟩ := hQuot E g (Fin s) (𝒜.t 0) f product_le_saturatedFamily hf hgen
  have ht : ∀ j, IsRegularAt2 P.pt (𝒜.t 0 j) := fun j =>
    (𝒜.embedCoordVars 0 (𝒜.t 0 j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) P.pt hP
  have hspec : Specialises2 (𝒜.t 0) (P.value2 ∘ 𝒜.t 0) := fun p hp => by
    rw [← (isRegularAt_aeval_and_value_aeval5 P ht p).2, hp, ← map_zero (algebraMap k V.K), Variety2.RationalPoint2.value_algebraMap, map_zero]
  have hVal2 : MvPolynomial.aeval (P.value2 ∘ 𝒜.t 0) b = 0 := by
    rw [← (isRegularAt_aeval_and_value_aeval5 P ht b).2]
    by_contra hNonzero
    have hunit := (Variety2.RationalPoint2.value_ne_zero_iff_isUnitAt P).1 hNonzero
    rw [(eq_inv_mul_iff_mul_eq₀ hNonneg6).2 hab] at hreg
    exact hreg ((localRing2 P.pt).mul_mem hunit.2.2 (isRegularAt_aeval_and_value_aeval5 P ht a).1)
  obtain ⟨H, hHNonneg, hErrorBound, hH⟩ := hGSize E (G g) (Fin s) (𝒜.t 0) 𝒜.base b rfl
    (fun l => let ⟨R, hSizePos2, hRb, hR⟩ := h𝒜.2 0 l; ⟨R, hSizePos2, hmono R (hlt g).le hRb, hR⟩) hb hNonneg6
  have hIterate : Monotone fun n => G^[n] g :=
    monotone_nat_of_le_succ fun n => by rw [Function.iterate_succ_apply']; exact (hlt _).le
  have hGLePow : G (G g) ≤ G' g := (hIterate (by norm_num : 2 ≤ 99)).trans (hG.2 g)
  have hz : MvPolynomial.aeval ((P.value2 ∘ 𝒜.t 0) ∘ 𝒜.base) H = 0 := hH F _ hspec hVal2
  exact ⟨H, hHNonneg, hmono H hGLePow hErrorBound, hz⟩

end PointSpecializationTransfer

open PointSpecializationTransfer in
theorem point_specialization_transfer_holds : PointSpecializationTransfer := by
  intro G G' hG hL k _ _ V q s 𝒜 F _ _ _ P hP
  refine ⟨toRationalPoint2 P, converted_val_eq_value P, fun g h𝒜 => ?_⟩
  by_cases hgen : ContainsAlgebraicElementsOfSize g 𝒜.τ (toRationalPoint2 P)
  · exact Or.inr hgen
  · simp only [ContainsAlgebraicElementsOfSize, not_forall] at hgen
    obtain ⟨f, hf, hfA⟩ := hgen
    exact Or.inl (exceptional_of_irregular_bounded_fraction hG hL 𝒜 h𝒜 P hP hf hfA)

end ArithmeticCore.Complete2
