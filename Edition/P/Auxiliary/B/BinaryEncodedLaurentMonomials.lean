/- Reading edition
Encodes Laurent monomials by binary digit tables with centered exponents, bounds their
norms and variable ranges, and shows any small-norm polynomial agrees off one variable
with a signed sum of such monomials.
-/

module

public import P.Auxiliary.F.FrameReductionsAndIntermediateBoxes

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.MonomialEncoding
open Finset FiniteConstructions Classical
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow
    binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
noncomputable section

def centeredExponent (d : ℕ) (v : Fin (d + 1) → F) : SignType × ℤ := (1, (binaryEncode v : ℤ) - 2 ^ d)

abbrev ComplexSubfield (i d : ℕ) := Fin (i + 1) × Fin (d + 1)

def encodedMonomial {i d : ℕ} (φ : ComplexSubfield i d → F) : LaurentPoly := ∏ j : Fin (i + 1),
    mono j (centeredExponent d fun t => φ (j, t))

variable {i d c m D : ℕ}

lemma normFromZero_encodedMonomial_le (hD : 2 ^ d ≤ D) (φ : ComplexSubfield i d → F) : norm2 D (encodedMonomial φ) ≤ 2 ^ (i + 1) := by
  refine (norm_prod_le _ _).trans ?_
  have h : ∀ j : Fin (i + 1), norm2 D (mono j (centeredExponent d fun t => φ (j, t))) ≤ 2 := fun j => by
    refine norm_mono_le_two ?_
    have h1 : ((binaryEncode fun t => φ (j, t) : ℕ) : ℤ) < 2 ^ (d + 1) := by exact_mod_cast binaryEncode_lt_two_pow _
    have h2 : (2 : ℤ) ^ d ≤ D := by exact_mod_cast hD
    have h3 : (0 : ℤ) ≤ (binaryEncode fun t => φ (j, t) : ℕ) := Int.natCast_nonneg _
    rw [pow_succ] at h1
    simp only [centeredExponent]
    rw [abs_le]
    constructor <;> linarith
  calc _ ≤ ∏ _j : Fin (i + 1), (2 : ℝ) := prod_le_prod₀ (fun j _ => normOf_nonneg _ _) fun j _ => h j
    _ = 2 ^ (i + 1) := by simp

lemma varsInRange_encodedMonomial (φ : ComplexSubfield i d → F) : VarsInRange 0 (i + 1) (encodedMonomial φ) :=
  VarsInRange.abelianProd fun j _ => supportedIn_mono _ (Nat.zero_le _) j.2

lemma prod_mono_eq_monomialOf {R : Type} [Fintype R] (v : R → ℕ) (a : R → ℤ) :
    ∏ r, mono (v r) (1, a r) = monomialOf (∑ r, Finsupp.single (v r) (a r)) := by
  have key : ∀ s : Finset R, ∏ r ∈ s, mono (v r) (1, a r) = monomialOf (∑ r ∈ s, Finsupp.single (v r) (a r)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [monomialOf, AddMonoidAlgebra.one_def]
    | insert r s hr ih =>
      rw [prod_insert hr, sum_insert hr, ih]
      simp [mono, monomialOf, AddMonoidAlgebra.single_mul_single]
  exact key univ

lemma mono_sign_eq_mul (i : ℕ) (s : SignType) (a : ℤ) : mono i (s, a) = mono i (1, a) * (s : LaurentPoly) := by
  cases s <;> simp [mono]

def discriminant_estimates_le_bound (d c : ℕ) (p : (Fin i → Fin (2 * c + 1)) × Fin (m + 1)) : Fin (i + 1) → ℕ :=
  Fin.snoc (α := fun _ => ℕ) (fun j => p.1 j + (2 ^ d - c)) (2 ^ d - p.2)

def encodeState (d c : ℕ) (p : (Fin i → Fin (2 * c + 1)) × Fin (m + 1)) (a : ComplexSubfield i d) : F :=
    binaryDecode (d + 1) (discriminant_estimates_le_bound d c p a.1) a.2

lemma binaryEncode_digitAssignment (h : c + m < 2 ^ d) (p : (Fin i → Fin (2 * c + 1)) × Fin (m + 1)) (j : Fin (i + 1)) :
    binaryEncode (fun t => encodeState d c p (j, t)) = discriminant_estimates_le_bound d c p j := by
  refine binaryEncode_binaryDecode (n := d + 1) (k := discriminant_estimates_le_bound d c p j) ?_
  rw [pow_succ]
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp only [discriminant_estimates_le_bound, Fin.snoc_last]; omega
  · have := (p.1 j).2
    simp only [discriminant_estimates_le_bound, Fin.snoc_castSucc]; omega

lemma encode_state_injective (h : c + m < 2 ^ d) : (encodeState (i := i) (m := m) d c).Injective := by
  intro p q e
  have k : ∀ j, discriminant_estimates_le_bound d c p j = discriminant_estimates_le_bound d c q j :=
      fun j => by rw [← binaryEncode_digitAssignment h, ← binaryEncode_digitAssignment h, e]
  refine Prod.ext (funext fun j => Fin.ext ?_) (Fin.ext ?_)
  · simpa [discriminant_estimates_le_bound] using k j.castSucc
  · have h1 := k (Fin.last i)
    have := p.2.2
    have := q.2.2
    simp only [discriminant_estimates_le_bound, Fin.snoc_last] at h1
    omega

lemma encodedMonomial_digitAssignment (h : c + m < 2 ^ d) (p : (Fin i → Fin (2 * c + 1)) × Fin (m + 1)) :
    encodedMonomial (encodeState d c p) = monomialOf (exponentVector Fin.val c fun r => p.1 r) * mono i (1, -(p.2.1 : ℤ)) := by
  have h2 := p.2.2
  simp only [encodedMonomial, centeredExponent, binaryEncode_digitAssignment h, Fin.prod_univ_castSucc,
      discriminant_estimates_le_bound, Fin.snoc_last, Fin.snoc_castSucc, exponentVector, ← prod_mono_eq_monomialOf]
  congr 1
  · refine prod_congr rfl fun j _ => ?_
    rw [Nat.cast_add, Nat.cast_sub (by omega), Fin.val_castSucc]
    congr 2
    push_cast; ring
  · rw [Nat.cast_sub (by omega)]
    congr 2
    push_cast; ring

theorem exists_signed_monomial_representation {w : LaurentPoly} (hD : 0 < D) (hn : norm2 D w ≤ 2 ^ m) (he :
    VarsInRange 0 i w) (h : D * m + m < 2 ^ d) :
    ∃ β : (ComplexSubfield i d → F) → SignType, AgreesOffVar i (∑ φ, encodedMonomial φ * (β φ : LaurentPoly)) w := by
  obtain ⟨b, hb⟩ := dual_core_variant (v := (Fin.val : Fin i → ℕ)) Fin.val_injective hD hn
    fun e h1 j h2 => ⟨⟨j, (he e h1 j h2).2⟩, rfl⟩
  refine ⟨Function.extend (encodeState d (D * m)) (fun p => b p.1 p.2) fun _ => 0, ?_⟩
  convert hb using 1
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_of_injective (encodeState d (D * m)) (encode_state_injective h) _ _ (fun φ hφ => ?_) fun p => ?_).symm
  · rw [Function.extend_apply' _ _ _ hφ]; simp
  · rw [(encode_state_injective h).extend_apply, encodedMonomial_digitAssignment h, mono_sign_eq_mul i (b p.1 p.2), mul_assoc]

end
end AuxiliaryTheory.SignedSumProduct.MonomialEncoding
