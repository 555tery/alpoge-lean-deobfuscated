/- Reading edition
Restates the adjoint lattice pair framework with its quadratic form identity, parity lemma
and valuation logarithm. Combines these with generator monotonicity to obtain integrality
of lattice section values and an integrality criterion.
-/

import P.Periods.S.SmallRelationIntegralityVariant
import P.Periods.L.LatticeThetaGaloisTransport

section

open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix

variable {h j m n r t : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} {κ ν : ℂ} {R : Subring ℂ}
    {z : RealCoordinatePair (Fin h)}
  {v w : RealCoordinatePair (Fin h) →ₗ[ℝ] RealCoordinatePair (Fin h)} {A : ValuationSubring ℂ}

theorem IsProjectiveNormalizer.div_mem_regularSubalgebra {ι : Type} {x : ι → ℂ} {ν' : ℂ} (p : IsProjectiveNormalizer R x ν) (q : ∀ i,
    x i / ν' ∈ R) :
    ν / ν' ∈ R :=
  have ⟨_, _, i, i₀, k⟩ := p
  div_mul_div_cancel₀ i₀ ▸ R.mul_mem k (q i)

variable (W v w n) in
structure IsPolarizedEndomorphismPair : Prop where
  left : IsLatticeEndomorphism W v
  right : IsLatticeEndomorphism W w
  adjoint : ∀ a c, symplecticPairing3 (w a) c = symplecticPairing3 a (v c)
  square : ∀ a, v (w (v a)) = n • v a

namespace IsPolarizedEndomorphismPair

theorem symm (p : IsPolarizedEndomorphismPair n W v w) : IsPolarizedEndomorphismPair n W w v := by
  have adj (a c) : symplecticPairing3 (v a) c = symplecticPairing3 a (w c) := by
    rw [symplectic_skew, ← p.adjoint, ← symplectic_skew]
  refine ⟨p.right, p.left, adj, fun a => eq_of_sym_eq_forall fun c => ?_⟩
  rw [p.adjoint, adj, p.adjoint, p.square, symplectic_pairing_nsmul_left, symplectic_pairing_nsmul_right,
    p.adjoint]

theorem sym_combination_sq_identity2 (p : IsPolarizedEndomorphismPair n W v w) (m : ℕ) (a c) :
    symplecticPairing3 ((n + m) • a - 2 • w (v a)) ((n + m) • c - 2 • w (v c)) + 4 * m * symplecticPairing3
      (v a) (v c) = (n + m) ^ 2 * symplecticPairing3 a c := by
  have sub (a b c : RealCoordinatePair (Fin h)) :
    symplecticPairing3 (a - b) c = symplecticPairing3 a c - symplecticPairing3 b c ∧
    symplecticPairing3 c (a - b) = symplecticPairing3 c a - symplecticPairing3 c b := by
    constructor <;> simp [symplecticPairing3] <;> ring
  simp only [sub, symplectic_pairing_nsmul_left, symplectic_pairing_nsmul_right, p.adjoint, p.square,
    ← p.symm.adjoint a]
  push_cast
  ring

theorem div_mem_regularSubalgebra [IsLocalRing R] (p : IsPolarizedEndomorphismPair n W v w) (hW : IsPeriodMatrix W)
    (b : HasIntegralThetaValues2 r W κ R) (hr : 2 ≤ r) {B G}
    (hG : IntegralQuasiPeriodicFunction W R r t B G) {c : ℕ} (ht : Even (r * (n + m) + t + r)) (hc : (n + m) ^ 2 + c =
      (r ^ j) ^ 2)
    (hB : ∀ a a', B a a' = 4 * m * symplecticPairing3 (v a) (v a') + c * symplecticPairing3 a a')
    (hz : IsProjectiveNormalizer R (scaledTwistedTheta W κ (r ^ 2) z) ν) (l) :
    scaledTwistedTheta W κ (r ^ 2) ((n + m) • z - 2 • w (v z)) l * G z / ν ^ (r ^ j) ^ 2 ∈ R :=
  (((p.right.comp p.left).integralQuasiPeriodic_shift hW b (by omega) (n + m) l).mul hG).div_mem_regularSubalgebra hW b hr ht
    (fun a a' => by
    rw [Pi.add_apply, Pi.add_apply, hB, ← add_assoc, ← hc]
    exact (congrArg (· + _) (p.sym_combination_sq_identity2 m a a')).trans (by push_cast; ring)) hz

end IsPolarizedEndomorphismPair

theorem even_of_sq_add_eq_prime_pow_sq {c : ℕ} (e : n ^ 2 + c = (r ^ j) ^ 2) : Even (r * n + c * (r * 1) + r) := by
  rw [show r * n + c * (r * 1) + r = r * (n + c + 1) by ring, Nat.even_mul, or_iff_not_imp_left,
    Nat.not_even_iff_odd, Nat.even_add_one, Nat.not_even_iff_odd, Nat.odd_add,
      ← Nat.odd_pow_iff two_ne_zero (n := n),
    ← Nat.odd_add, e]
  exact fun o => o.pow.pow

theorem exists_valuation_hom (A : ValuationSubring ℂ) : ∃ f : ℂ → Additive A.ValueGroupˣ,
    (∀ x ≠ 0, ∀ y ≠ 0, f (x * y) = f x + f y ∧ (f x ≤ f y ↔ x / y ∈ A)) ∧ ∀ x ≠ 0, ∀ k : ℕ,
      f (x ^ k) = k • f x := by
  classical
  refine ⟨fun x =>
    if o : x = 0 then 0 else .ofMul (.mk0 (A.valuation x) (A.valuation.ne_zero_iff.2 o)),
    fun x x₀ y y₀ => ⟨?_, ?_⟩, fun x x₀ k => ?_⟩
  · simp only [x₀, y₀, mul_ne_zero x₀ y₀, dite_false]
    exact Units.ext (map_mul _ _ _)
  · simp only [x₀, y₀, dite_false]
    rw [← A.valuation_le_one_iff, map_div₀,
      div_le_one₀ (zero_lt_iff.2 (A.valuation.ne_zero_iff.2 y₀))]
    rfl
  · simp only [x₀, pow_ne_zero k x₀, dite_false]
    exact Units.ext (map_pow _ _ _)

variable (b : HasIntegralThetaValues2 r W κ A.toSubring) (hW : IsPeriodMatrix W) (hr : 2 ≤ r)
include b hW hr

theorem HasIntegralThetaValues2.exists_normalizing_coordinate2 (z) :
    ∃ l, IsProjectiveNormalizer A.toSubring (scaledTwistedTheta W κ (r ^ 2) z) (scaledTwistedTheta W κ
      (r ^ 2) z l) := by
  have r₀ := NeZero.mk (show r ^ 2 ≠ 0 by positivity)
  obtain ⟨c, hc⟩ :=
    Finite.exists_max fun c : BoundedCoordinatePair (Fin h) (r ^ 2) =>
    A.valuation (scaledTwistedTheta W κ (r ^ 2) z (integerRepresentatives c))
  choose u hu d hd using b.exists_unit_scaledTheta_reduce2 hW r₀.out
  have c₀ : scaledTwistedTheta W κ (r ^ 2) z (integerRepresentatives c) ≠ 0 :=
    fun o => (b.exists_scaledTheta_ne_zero hW hr z).elim fun l ne =>
    right_ne_zero_of_mul ((hd l z).symm.trans_ne ne) (by simpa [o] using hc (d l))
  refine ⟨integerRepresentatives c, c₀, fun l => ?_, integerRepresentatives c, c₀, (div_self c₀).symm ▸ one_mem _⟩
  rw [hd, mul_div_assoc]
  refine mul_mem (hu l) ((A.valuation_le_one_iff _).1 ?_)
  rw [map_div₀]
  exact div_le_one_of_le₀ (hc _) zero_le

theorem IsPolarizedEndomorphismPair.exists_unit_of_isUnit_linear_sum (p : IsPolarizedEndomorphismPair n W v w) (n₀ : n ≠ 0) (m₀ : m ≠ 0)
    (hm : n + m = r ^ j)
    (fix : v z = z) (hz : IsProjectiveNormalizer A.toSubring (scaledTwistedTheta W κ (r ^ 2) z) ν) :
    ∃ l, scaledTwistedTheta W κ (r ^ 2) ((n + m) • z - 2 • w z) l ≠ 0 ∧
      ν ^ (r ^ j) ^ 2 / (scaledTwistedTheta W κ (r ^ 2) ((n + m) • z - 2 • w z) l * ν ^ (4 * m)) ∈
        A := by
  have : IsLocalRing A.toSubring := inferInstanceAs (IsLocalRing A)
  have r₀ : r ≠ 0 := by omega
  choose l hl using b.exists_normalizing_coordinate2 hW hr
  obtain ⟨size2, two, pow⟩ := exists_valuation_hom A
  obtain ⟨f, hf⟩ :
    ∃ f : RealCoordinatePair (Fin h) → _, ∀ {z ν}, IsProjectiveNormalizer A.toSubring (scaledTwistedTheta W κ (r ^ 2) z) ν →
      size2 ν = f z :=
        ⟨_, fun {z ν} k => le_antisymm ((two _ k.1 _ (hl z).1).2.2 (k.div_mem_regularSubalgebra (hl z).2.1))
        ((two _ (hl z).1 _ k.1).2.2 (k.2.1 _))⟩
  have le {x y z ξ η ν} (a : IsProjectiveNormalizer A.toSubring (scaledTwistedTheta W κ (r ^ 2) x) ξ)
      (b : IsProjectiveNormalizer A.toSubring (scaledTwistedTheta W κ (r ^ 2) y) η)
      (c : IsProjectiveNormalizer A.toSubring (scaledTwistedTheta W κ (r ^ 2) z) ν) (i k : ℕ) :
      (ξ * η ^ i / ν ^ k ∈ A ↔ f x + i • f y ≤ k • f z) ∧ (ν ^ k / (ξ * η ^ i) ∈ A ↔
        k • f z ≤ f x + i • f y) := by
    rw [← hf a, ← hf b, ← hf c, ← pow _ b.1, ← pow _ c.1, ← (two _ a.1 _ (pow_ne_zero i b.1)).1]
    exact ⟨(two _ (mul_ne_zero a.1 (pow_ne_zero i b.1)) _ (pow_ne_zero k c.1)).2.symm,
      (two _ (pow_ne_zero k c.1) _ (mul_ne_zero a.1 (pow_ne_zero i b.1))).2.symm⟩
  have law (x y) : f (x + y) + f (x - y) = 2 • f x + 2 • f y := by
    obtain ⟨ξ, η, p, q, e⟩ := b.generates_add_sub hW hr (hl x) (hl y)
    rw [← hf p, ← hf q, ← (two _ p.1 _ q.1).1, e,
      (two _ (pow_ne_zero 2 (hl x).1) _ (pow_ne_zero 2 (hl y).1)).1,
      pow _ (hl x).1, pow _ (hl y).1, hf (hl x), hf (hl y)]
  have key {v w} (p : IsPolarizedEndomorphismPair n W v w) (x) :
      n • f ((n + m) • x - 2 • w (v x)) + (4 * m) • f (w (v x)) = (n * (n + m) ^ 2) • f x := by
    refine quadratic_scaled_reflection_identity law (β := (w ∘ₗ v).toAddMonoidHom) n₀ (fun x =>
      p.symm.square _) (fun x => ?_) rfl x
    obtain ⟨c, hc⟩ :=
      Nat.exists_eq_add_of_le (Nat.pow_le_pow_left (Nat.lt_pow_self hr (n := n)).le 2)
    have := p.div_mem_regularSubalgebra (m := 0) hW b hr ((isIntegralPeriodEndomorphism_zero.integralQuasiPeriodic_shift hW b r₀ 1 (l x)).pow c)
      (even_of_sq_add_eq_prime_pow_sq hc.symm) hc.symm (by simp) (hl x) (l (n • x - 2 • w (v x)))
    simp only [Pi.pow_apply, LinearMap.zero_apply, smul_zero, sub_zero, one_smul] at this
    exact le_of_add_le_add_right (((le (hl _) (hl x) (hl x) _ _).1.1 this).trans_eq (by
      rw [hc, add_nsmul]))
  have sq : (n + m) ^ 2 + 0 = (r ^ j) ^ 2 := by rw [hm, add_zero]
  have low := p.symm.div_mem_regularSubalgebra hW b hr ((p.right.integralQuasiPeriodic_sq hW b r₀ (l (w z))).pow (2 * m))
    (by simpa using even_of_sq_add_eq_prime_pow_sq sq) sq (fun a a' => by
      simp; ring) hz (l ((n + m) • z - 2 • v (w z)))
  rw [Pi.pow_apply, ← pow_mul, ← mul_assoc, ← hm] at low
  replace low := nsmul_le_nsmul_right ((le (hl _) (hl (w z)) hz _ _).1.1 low) n
  have scale : f (v (w z)) = n • n • f z := by
    have zero : f 0 = 0 := by simpa using quadratic_zsmul_add_zsmul law 0 0 z z
    simpa [show v (w z) = n • z by
      simpa only [fix] using p.square z, sq, ← mul_nsmul', ← natCast_zsmul, pow_two,
      mul_zsmul] using quadratic_zsmul_add_zsmul law n 0 z z
  rw [← mul_nsmul', ← key p.symm z, nsmul_add, add_le_add_iff_left, scale, smul_comm] at low
  replace low := le_of_nsmul_le_nsmul_right n₀ (le_of_nsmul_le_nsmul_right (n := 4 * m) (by
    omega) low)
  refine ⟨l _, (hl _).1, (le (hl _) hz hz _ _).2.2 (le_of_nsmul_le_nsmul_right n₀ ?_)⟩
  rw [← hm, ← mul_nsmul', ← key p z, fix, nsmul_add, smul_comm n (4 * m)]
  exact add_le_add_right (nsmul_le_nsmul_right low _) _

end Reduction24

end

section

open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix

variable {g h k n q r : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} {κ ν μ : ℂ} {R₀ R : Subring ℂ}
    {Γ : Subgroup (RingAut ℂ)}
  {X : GaloisThetaSystem g k Γ} {N Q' : RealCoordinatePair (Fin g) →ₗ[ℝ] RealCoordinatePair (Fin h)}
    {Q : RealCoordinatePair (Fin h) →ₗ[ℝ] RealCoordinatePair (Fin g)} {a : RealCoordinatePair (Fin g)}

theorem IsProjectiveNormalizer.mono {ι : Type} {x : ι → ℂ} (p : IsProjectiveNormalizer R₀ x ν) (le : R₀ ≤ R) :
    IsProjectiveNormalizer R x ν :=
  ⟨p.1, fun i => le (p.2.1 i), p.2.2.imp fun _ k => ⟨k.1, le k.2⟩⟩

theorem GaloisThetaSystem.PolarizedIsogenyData.div_mem_regularSubalgebra [IsLocalRing R] (e : X.PolarizedIsogenyData W N Q' Q q n)
    (b : HasIntegralThetaValues2 r W κ R)
    (hr : 2 ≤ r) {d : ℕ} {F : RealCoordinatePair (Fin g) →
      ℂ} (hF : IsPeriodicThetaForm X.Ω X.lattice (r ^ 4 * q * (4 * d)) F)
    (int : X.IntegralOnTorsion r R F) (ha : IsProjectiveNormalizer R (scaledTwistedTheta W κ (r ^ 2) (N (r ^ 2 • a))) ν) :
    F a / ν ^ (4 * d) ∈ R := by
  have r₀ : r ≠ 0 := by omega
  obtain ⟨A, le, dom⟩ := exists_valuationSubring_dominating3 R
  obtain ⟨left, w, right, adj, n, n₀, sq⟩ := e.exists_adjoint_endomorphism
  have p : IsPolarizedEndomorphismPair n W (N ∘ₗ Q) w := ⟨left, right, adj, fun _ => sq _⟩
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_lt (Nat.lt_pow_self hr (n := n + d))
  have hm : n + (d + (c + 1)) = r ^ (n + d) := by omega
  have fix : (N ∘ₗ Q) (N (r ^ 2 • a)) = N (r ^ 2 • a) := congrArg N (e.retract _)
  obtain ⟨l, l₀, inv⟩ := p.exists_unit_of_isUnit_linear_sum (b.mono le) e.isPeriodMatrix hr n₀ (by omega) hm fix (ha.mono le)
  obtain ⟨hm2, -, i, i₀, hi⟩ := id ha
  have sq : (n + (d + (c + 1))) ^ 2 + 0 = (r ^ (n + d)) ^ 2 := by rw [hm, add_zero]
  have form := left.integralQuasiPeriodic_sq e.isPeriodMatrix b r₀ i
  have one := p.div_mem_regularSubalgebra e.isPeriodMatrix b hr (form.pow (2 * (d + (c + 1)))) (by
    simpa using even_of_sq_add_eq_prime_pow_sq sq) sq
    (fun _ _ => by simp; ring) ha l
  have two := p.div_mem_regularSubalgebra e.isPeriodMatrix b hr ((form.pow (2 * (c + 1))).mul (e.integralQuasiPeriodic_of_section r₀ hF int))
    (by simpa using even_of_sq_add_eq_prime_pow_sq sq) sq (fun _ _ => by simp; ring) ha l
  simp only [Pi.mul_apply, Pi.pow_apply, fix, e.retract] at one two
  rw [← Nat.cast_smul_eq_nsmul ℝ (r ^ 2) a, inv_smul_smul₀ (by
    positivity), Nat.cast_smul_eq_nsmul] at two
  generalize scaledTwistedTheta W κ (r ^ 2) (_ - _) l = y at l₀ inv one two
  generalize scaledTwistedTheta W κ (r ^ 2) _ i = x at i₀ hi one two
  have s₀ := pow_ne_zero ((r ^ (n + d)) ^ 2) hm2
  generalize ν ^ (r ^ (n + d)) ^ 2 = s at s₀ inv one two
  have unit := dom (y * ν ^ (4 * (d + (c + 1))) / s) (by
    convert R.mul_mem one (R.pow_mem hi (4 * (d + (c + 1)))) using 1
    rw [div_pow]
    field_simp
    ring) (inv_div _ s ▸ inv)
  convert R.mul_mem (R.mul_mem two (R.pow_mem hi (4 * (c + 1)))) unit using 1
  rw [div_pow]
  field_simp
  ring

theorem integrality_criterion_of_lattice_sections (hr : 2 ≤ r) : ThetaIntegralityPropagation r := by
  intro g h k Γ X W N Q' Q q n κ R₀ R _ m ψ e b le basis
  obtain ⟨d, hd⟩ : ∃ d, 4 * (64 * q) = d + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (by have := e.ne_zero; omega)).symm⟩
  have deg : (16 * r ^ 2 * q) ^ 2 = r ^ 4 * q * (4 * (64 * q)) := by ring
  rw [deg] at basis ⊢
  let y (a) := scaledTwistedTheta W κ (r ^ 2) (N (r ^ 2 • a))
  have span (l l') : ∃ c : Fin m → ℂ, (∀ i, c i ∈ R) ∧ ∀ a ν, y a l * y a l' ^ d / ν = ∑ i,
    c i * (ψ i a / ν) := by
    obtain ⟨form, int⟩ := e.product_isLatticeSection_and_integral b (by omega) l l' (d := d) ⟨128 * q - 1, by omega⟩ rfl
    obtain ⟨c, hc, mem⟩ := basis.hSpanning4 _ (hd ▸ form)
    refine ⟨c, fun i => le (mem int i), fun a ν => (congrArg (· / ν) (congrFun hc a)).trans ?_⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_div, mul_div_assoc]
  have bound {S : Subring ℂ} [IsLocalRing S] (le : R₀ ≤ S) {a ν} (p : IsProjectiveNormalizer S (y a) ν) (i) :
      ψ i a / ν ^ (d + 1) ∈ S :=
        hd ▸ e.div_mem_regularSubalgebra (b.mono le) hr (basis.form i) (fun j x o => le (basis.integral i j x o)) p
  have down {a μ} (p : IsProjectiveNormalizer R (ψ · a) μ) : ∃ ν, IsProjectiveNormalizer R (y a) ν ∧ ν ^ (d + 1) / μ ∈ R := by
    obtain ⟨A, le', dom⟩ := exists_valuationSubring_dominating3 R
    have : IsLocalRing A.toSubring := inferInstanceAs (IsLocalRing A)
    obtain ⟨l, hl⟩ := (b.mono (le.trans le')).exists_normalizing_coordinate2 e.isPeriodMatrix hr (N (r ^ 2 • a))
    have mem (l') : y a l' * y a l ^ d / μ ∈ R := (span l' l).elim fun c k =>
      k.2 a μ ▸ sum_mem fun i _ => mul_mem (k.1 i) (p.2.1 i)
    have top : y a l ^ (d + 1) / μ ∈ R := pow_succ' (y a l) d ▸ mem l
    have l₀ : y a l ≠ 0 := hl.1
    refine ⟨_, ⟨l₀, fun l' => ?_, l, l₀, (div_self l₀).symm ▸ one_mem _⟩, top⟩
    convert R.mul_mem (mem l') (dom _ top (inv_div _ μ ▸ (p.mono le').div_mem_regularSubalgebra
      (bound (le.trans le') hl))) using 1
    have := p.1
    field_simp
    ring
  intro a μ p
  obtain ⟨ν, hν, top⟩ := down p
  refine ⟨fun a' μ' p' => ?_, fun s F hF int => ?_⟩
  · obtain ⟨ν', hν', -⟩ := down p'
    obtain ⟨-, ξ, -, k, -⟩ := (b.mono le).generates_add_sub e.isPeriodMatrix hr hν hν'
    rw [← map_sub, ← smul_sub] at k
    obtain ⟨hk, -, l, l₀, hl⟩ := id k
    obtain ⟨c, hc, sum⟩ := span l l
    obtain ⟨i, i₀, hi⟩ := exists_unit_of_isUnit_linear_sum hc (bound le k)
      (sum _ _ ▸ div_ne_zero (mul_ne_zero l₀ (pow_ne_zero _ l₀)) (pow_ne_zero _ hk))
      (by rw [← sum, ← pow_succ', inv_div, ← div_pow]; exact pow_mem hl _)
    exact ⟨_, pow_ne_zero _ hk, bound le k, i, (div_ne_zero_iff.1 i₀).1,
      inv_div _ (ξ ^ (d + 1)) ▸ hi⟩
  · convert R.mul_mem (e.div_mem_regularSubalgebra (b.mono le) hr (d := 64 * q * s) (by convert hF using 1; ring)
      (fun j x o => le (int j x o)) hν) (R.pow_mem top s) using 1
    rw [div_pow, ← pow_mul, ← hd, mul_assoc 4, div_mul_div_cancel₀ (pow_ne_zero _ hν.1)]

end Reduction24

end
