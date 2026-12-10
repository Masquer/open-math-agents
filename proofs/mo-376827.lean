import OMAStatements.S_mo_376827
import Mathlib

namespace OMA.MO376827

open OMA.S_mo_376827

open OMA.S_mo_376827

theorem ad_val (a x : Sl3) : (ad a x).val = a.val * x.val - x.val * a.val := rfl

theorem h1v : h1.val = Matrix.single 0 0 1 - Matrix.single 1 1 1 := rfl

theorem e1v : e1.val = Matrix.single 0 1 1 := rfl

theorem e2v : e2.val = Matrix.single 1 2 1 := rfl

theorem exv : extremal.val = Matrix.single 1 0 1 := rfl

/-- The elements of sl(3) whose third row vanishes. -/
def rowZero : Submodule ℂ Sl3 where
  carrier := {x | ∀ j : Fin 3, x.val 2 j = 0}
  add_mem' := by
    intro a b ha hb j
    have e : (a + b).val = a.val + b.val := rfl
    rw [e, Matrix.add_apply, ha j, hb j, add_zero]
  zero_mem' := by
    intro j
    rfl
  smul_mem' := by
    intro c x hx j
    have e : (c • x).val = c • x.val := rfl
    rw [e, Matrix.smul_apply, hx j, smul_zero]

theorem row_closed (a : Sl3) (ha : ∀ j : Fin 3, a.val 2 j = 0) (x : Sl3)
    (hx : ∀ j : Fin 3, x.val 2 j = 0) (j : Fin 3) : (ad a x).val 2 j = 0 := by
  rw [ad_val, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp [ha, hx]

theorem demazure_le : demazureModule ≤ rowZero := by
  apply sInf_le
  refine ⟨?_, fun x hx => ?_, fun x hx => ?_⟩
  · show ∀ j : Fin 3, extremal.val 2 j = 0
    intro j
    rw [exv]
    exact Matrix.single_apply_of_row_ne (by decide) _ _ _
  · show ∀ j : Fin 3, (ad e1 x).val 2 j = 0
    intro j
    refine row_closed e1 (fun k => ?_) x hx j
    rw [e1v]
    exact Matrix.single_apply_of_row_ne (by decide) _ _ _
  · show ∀ j : Fin 3, (ad e2 x).val 2 j = 0
    intro j
    refine row_closed e2 (fun k => ?_) x hx j
    rw [e2v]
    exact Matrix.single_apply_of_row_ne (by decide) _ _ _

theorem c_h1_01 (M : Matrix (Fin 3) (Fin 3) ℂ) :
    (h1.val * M - M * h1.val) 0 1 = 2 * M 0 1 := by
  simp [h1v, Matrix.mul_apply, Matrix.single_apply]
  ring

theorem c_h1_10 (M : Matrix (Fin 3) (Fin 3) ℂ) :
    (h1.val * M - M * h1.val) 1 0 = -2 * M 1 0 := by
  simp [h1v, Matrix.mul_apply, Matrix.single_apply]
  ring

theorem c_h1_02 (M : Matrix (Fin 3) (Fin 3) ℂ) :
    (h1.val * M - M * h1.val) 0 2 = M 0 2 := by
  simp [h1v, Matrix.mul_apply, Matrix.single_apply]

theorem c_h1_12 (M : Matrix (Fin 3) (Fin 3) ℂ) :
    (h1.val * M - M * h1.val) 1 2 = -M 1 2 := by
  simp [h1v, Matrix.mul_apply, Matrix.single_apply]

theorem c_e2_12 (M : Matrix (Fin 3) (Fin 3) ℂ) :
    (e2.val * M - M * e2.val) 1 2 = M 2 2 - M 1 1 := by
  simp [e2v, Matrix.mul_apply, Matrix.single_apply]

theorem inter_bot (x : Sl3) (hD : x ∈ demazureModule) (hH : ad h1 x = 0) (hE : ad e2 x = 0) :
    x = 0 := by
  have hrow : ∀ j : Fin 3, x.val 2 j = 0 := demazure_le hD
  have hHv : h1.val * x.val - x.val * h1.val = 0 := by
    have h := congrArg Subtype.val hH
    rw [ad_val] at h
    exact h
  have hEv : e2.val * x.val - x.val * e2.val = 0 := by
    have h := congrArg Subtype.val hE
    rw [ad_val] at h
    exact h
  have htr : Matrix.trace x.val = 0 := LinearMap.mem_ker.mp x.property
  rw [Matrix.trace_fin_three] at htr
  have a01 : x.val 0 1 = 0 := by
    have h := congrFun (congrFun hHv 0) 1
    rw [c_h1_01] at h
    simpa using h
  have a10 : x.val 1 0 = 0 := by
    have h := congrFun (congrFun hHv 1) 0
    rw [c_h1_10] at h
    simpa using h
  have a02 : x.val 0 2 = 0 := by
    have h := congrFun (congrFun hHv 0) 2
    rw [c_h1_02] at h
    simpa using h
  have a12 : x.val 1 2 = 0 := by
    have h := congrFun (congrFun hHv 1) 2
    rw [c_h1_12] at h
    simpa using h
  have a11 : x.val 1 1 = 0 := by
    have h := congrFun (congrFun hEv 1) 2
    rw [c_e2_12, hrow 2] at h
    simpa using h
  have a00 : x.val 0 0 = 0 := by
    rw [a11, hrow 2] at htr
    simpa using htr
  have hall : ∀ i j : Fin 3, x.val i j = 0 := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact a00
    · exact a01
    · exact a02
    · exact a10
    · exact a11
    · exact a12
    · exact hrow 0
    · exact hrow 1
    · exact hrow 2
  apply Subtype.ext
  ext i j
  exact hall i j

theorem module_zero : moduleMultiplicity = 0 := by
  unfold moduleMultiplicity
  have hbot : (demazureModule ⊓ ((ad h1).ker ⊓ (ad h2).ker) ⊓
      ((ad e1 ∘ₗ ad e1).ker ⊓ (ad e2).ker) : Submodule ℂ Sl3) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨⟨hD, hH, -⟩, -, hE⟩ := hx
    exact inter_bot x hD (LinearMap.mem_ker.mp hH) (LinearMap.mem_ker.mp hE)
  rw [hbot]
  exact finrank_bot ℂ Sl3

theorem crystal_one : crystalMultiplicity = 1 := by
  decide

theorem main' : moduleMultiplicity = 0 ∧ crystalMultiplicity = 1 :=
  ⟨module_zero, crystal_one⟩

end OMA.MO376827

theorem OMA.solution : type_of% @OMA.S_mo_376827.main := by
  exact OMA.MO376827.main'
