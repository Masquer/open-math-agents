import OMAStatements.S_mo_401643
import Mathlib

namespace OMA.MO401643

open OMA.S_mo_401643
open CategoryTheory

universe u v w w'

theorem hom_of_ne (A B : FOneAlg.{v}) (h : (0 : A.carrier) ≠ 1) : Nonempty (A ⟶ B) := by
  classical
  have : Nontrivial A.carrier := ⟨⟨0, 1, h⟩⟩
  exact ⟨({ toFun := fun a => if IsUnit a then 1 else 0
            map_zero' := by simp
            map_one' := by simp
            map_mul' := fun a b => by
              by_cases ha : IsUnit a <;> by_cases hb : IsUnit b <;>
                simp [IsUnit.mul_iff, ha, hb] } : A.carrier →*₀ B.carrier)⟩

theorem hom_of_eq (A B : FOneAlg.{v}) (h : (0 : B.carrier) = 1) : Nonempty (A ⟶ B) :=
  ⟨({ toFun := fun _ => 1
      map_zero' := h.symm
      map_one' := rfl
      map_mul' := fun _ _ => (mul_one 1).symm } : A.carrier →*₀ B.carrier)⟩

theorem generic {C : Type w} [Category.{w'} C] (X Y : C) (h1 : (X ⟶ Y) → False)
    (h2 : (Y ⟶ X) → False) : ¬ ∃ F : C ⥤ FOneAlg.{v}, Nonempty F.FullyFaithful := by
  rintro ⟨F, ⟨hF⟩⟩
  by_cases h : (0 : (F.obj X).carrier) = 1
  · obtain ⟨m⟩ := hom_of_eq (F.obj Y) (F.obj X) h
    exact h2 (hF.preimage m)
  · obtain ⟨m⟩ := hom_of_ne (F.obj X) (F.obj Y) h
    exact h1 (hF.preimage m)

theorem no23 {R S : Type*} [NonAssocSemiring R] [NonAssocSemiring S] (hR : (1 + 1 : R) = 0)
    (hS : (1 + 1 : S) ≠ 0) (g : R →+* S) : False :=
  hS (by rw [← map_one g, ← map_add, hR, map_zero])

theorem no32 {R S : Type*} [NonAssocSemiring R] [NonAssocSemiring S] (hR : (1 + 1 + 1 : R) = 0)
    (hS : (1 + 1 + 1 : S) ≠ 0) (g : R →+* S) : False :=
  hS (by rw [← map_one g, ← map_add, ← map_add, hR, map_zero])

theorem two2 : (1 + 1 : ULift.{u} (ZMod 2)) = 0 := by
  apply ULift.ext; decide

theorem two3 : (1 + 1 : ULift.{u} (ZMod 3)) ≠ 0 := by
  intro h
  have h' := congrArg ULift.down h
  revert h'; decide

theorem three3 : (1 + 1 + 1 : ULift.{u} (ZMod 3)) = 0 := by
  apply ULift.ext; decide

theorem three2 : (1 + 1 + 1 : ULift.{u} (ZMod 2)) ≠ 0 := by
  intro h
  have h' := congrArg ULift.down h
  revert h'; decide

theorem main' :
    (¬ ∃ F : RingCat.{u} ⥤ FOneAlg.{v}, Nonempty F.FullyFaithful) ∧
    (¬ ∃ F : SemiRingCat.{u} ⥤ FOneAlg.{v}, Nonempty F.FullyFaithful) ∧
    (¬ ∃ F : CommRingCat.{u} ⥤ FOneAlg.{v}, Nonempty F.FullyFaithful) ∧
    (¬ ∃ F : CommSemiRingCat.{u} ⥤ FOneAlg.{v}, Nonempty F.FullyFaithful) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact generic (RingCat.of (ULift.{u} (ZMod 2))) (RingCat.of (ULift.{u} (ZMod 3)))
      (fun f => no23 (R := ULift.{u} (ZMod 2)) (S := ULift.{u} (ZMod 3)) two2 two3 f.hom)
      (fun f => no32 (R := ULift.{u} (ZMod 3)) (S := ULift.{u} (ZMod 2)) three3 three2 f.hom)
  · exact generic (SemiRingCat.of (ULift.{u} (ZMod 2))) (SemiRingCat.of (ULift.{u} (ZMod 3)))
      (fun f => no23 (R := ULift.{u} (ZMod 2)) (S := ULift.{u} (ZMod 3)) two2 two3 f.hom)
      (fun f => no32 (R := ULift.{u} (ZMod 3)) (S := ULift.{u} (ZMod 2)) three3 three2 f.hom)
  · exact generic (CommRingCat.of (ULift.{u} (ZMod 2))) (CommRingCat.of (ULift.{u} (ZMod 3)))
      (fun f => no23 (R := ULift.{u} (ZMod 2)) (S := ULift.{u} (ZMod 3)) two2 two3 f.hom)
      (fun f => no32 (R := ULift.{u} (ZMod 3)) (S := ULift.{u} (ZMod 2)) three3 three2 f.hom)
  · exact generic (CommSemiRingCat.of (ULift.{u} (ZMod 2)))
      (CommSemiRingCat.of (ULift.{u} (ZMod 3)))
      (fun f => no23 (R := ULift.{u} (ZMod 2)) (S := ULift.{u} (ZMod 3)) two2 two3 f.hom)
      (fun f => no32 (R := ULift.{u} (ZMod 3)) (S := ULift.{u} (ZMod 2)) three3 three2 f.hom)

end OMA.MO401643

theorem OMA.solution : type_of% @OMA.S_mo_401643.main := by
  exact OMA.MO401643.main'
