import OMAStatements.S_mo_129947
import Mathlib

namespace OMA.MO129947

open OMA.S_mo_129947

open OMA.S_mo_129947

theorem main' : 
    ∀ N : ℕ,
      ((Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) :
          Matrix.SpecialLinearGroup (Fin 2) ℤ →* Matrix.SpecialLinearGroup (Fin 2) (ZMod N)).ker :
          Set (Matrix.SpecialLinearGroup (Fin 2) ℤ)) = Gamma N ∧
      (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) :
          Matrix.SpecialLinearGroup (Fin 2) ℤ →* Matrix.SpecialLinearGroup (Fin 2) (ZMod N)).ker.Normal
    := by
  intro N
  refine ⟨?_, inferInstance⟩
  have one : ∀ i j : Fin 2, (((1 : Matrix (Fin 2) (Fin 2) ℤ) i j : ℤ) : ZMod N) =
      (1 : Matrix (Fin 2) (Fin 2) (ZMod N)) i j := fun i j =>
    congrFun (congrFun (Matrix.map_one (Int.cast : ℤ → ZMod N) Int.cast_zero Int.cast_one) i) j
  ext A
  rw [SetLike.mem_coe, MonoidHom.mem_ker]
  constructor
  · intro h
    change ∀ i j : Fin 2, (N : ℤ) ∣
      ((A : Matrix (Fin 2) (Fin 2) ℤ) i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j)
    intro i j
    have h2 : (((A : Matrix (Fin 2) (Fin 2) ℤ) i j : ℤ) : ZMod N) =
        (1 : Matrix (Fin 2) (Fin 2) (ZMod N)) i j :=
      congrArg (fun B : Matrix.SpecialLinearGroup (Fin 2) (ZMod N) =>
        (B : Matrix (Fin 2) (Fin 2) (ZMod N)) i j) h
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).mp (h2.trans (one i j).symm).symm
  · intro h
    have h' : ∀ i j : Fin 2, (N : ℤ) ∣
      ((A : Matrix (Fin 2) (Fin 2) ℤ) i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j) := h
    ext i j
    exact ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).mpr (h' i j)).symm.trans (one i j)

end OMA.MO129947

theorem OMA.solution : type_of% @OMA.S_mo_129947.main := by
  exact OMA.MO129947.main'
