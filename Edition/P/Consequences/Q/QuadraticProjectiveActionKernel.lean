/- Reading edition
Characterizes fixed projective points by eigenvectors and proves that the kernel of the
GL2 action over the quadratic finite field is its center.
-/

module

public import P.Consequences.Q.QuadraticFieldProjectiveAction

@[expose] public section

namespace ArithmeticResults

open scoped LinearAlgebra.Projectivization

variable {p : ℕ} [Fact p.Prime]

private theorem quadratic_action_fix_iff_eigenvector (g : GL (Fin 2) (ZMod p)) (v : Fin 2 → GaloisField p 2)
    (hWitness : v ≠ 0) :
    quadraticProjectiveAction p g (Projectivization.mk (GaloisField p 2) v hWitness) =
        Projectivization.mk (GaloisField p 2) v hWitness ↔
      ∃ a : GaloisField p 2,
        a • v = (g.val.map (algebraMap (ZMod p) (GaloisField p 2))).mulVec v := by
  change Matrix.GeneralLinearGroup.toLin
      (Matrix.GeneralLinearGroup.map (algebraMap (ZMod p) (GaloisField p 2)) g) •
      Projectivization.mk (GaloisField p 2) v hWitness = _ ↔ _
  rw [Projectivization.smul_mk, Projectivization.mk_eq_mk_iff']
  rfl

theorem quadratic_projective_ker_eq_center : (quadraticProjectiveAction p).ker = Subgroup.center (GL (Fin 2) (ZMod p)) := by
  ext g
  rw [MonoidHom.mem_ker, Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar]
  constructor
  · intro hg
    have key (v : Fin 2 → GaloisField p 2) (hWitness : v ≠ 0) := (quadratic_action_fix_iff_eigenvector g v hWitness).1
      (by rw [hg]; rfl)
    obtain ⟨a, ha⟩ := key ![1, 0] (by simp)
    obtain ⟨b, hb⟩ := key ![0, 1] (by simp)
    obtain ⟨c, hc⟩ := key ![1, 1] (by simp)
    have hinj := (algebraMap (ZMod p) (GaloisField p 2)).injective
    have h0 := congrFun ha 0
    have h1 := congrFun ha 1
    have h2 := congrFun hb 0
    have h3 := congrFun hb 1
    have h4 := congrFun hc 0
    have h5 := congrFun hc 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1 h2 h3 h4 h5
    refine ⟨g.val 0 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> apply hinj <;> simp <;> grind
  · rintro ⟨c, hc⟩
    refine Equiv.ext fun x ↦ ?_
    induction x using Projectivization.ind with
    | h v hWitness =>
      refine (quadratic_action_fix_iff_eigenvector g v hWitness).2 ⟨algebraMap (ZMod p) (GaloisField p 2) c, ?_⟩
      ext i
      fin_cases i <;> simp [← hc, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end ArithmeticResults
