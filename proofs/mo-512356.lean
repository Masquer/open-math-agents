import OMAStatements.S_mo_512356
import Mathlib

namespace OMA.MO512356

open OMA.S_mo_512356

open OMA.S_mo_512356

theorem main' : 
    (∀ (A : Type) (z : A) (mul : A → A → A) (p q : Chart A),
      glue z mul p q ↔ ∃ a, mul a a = z ∧
        p = constantChart z a ∧ q = constantChart z a) ∧
    (∀ (A : Type) (z u : A) (add mul : A → A → A), u ≠ z →
      add z z = z → mul z z = z → mul z u = z → mul u z = z →
      ∃ p : Chart (A × A), glue (z,z) (dualMul add mul) p p ∧ p.x 0 ≠ (z,z))
    := by
  have P1 : ∀ (A : Type) (z : A) (mul : A → A → A) (p q : OMA.S_mo_512356.Chart A), OMA.S_mo_512356.glue z mul p q ↔ ∃ a, mul a a = z ∧ p = OMA.S_mo_512356.constantChart z a ∧ q = OMA.S_mo_512356.constantChart z a := by
    intro A z mul p q
    have ext : ∀ (c : OMA.S_mo_512356.Chart A) (a : A), c.x = (fun i => if i = 0 then a else z) → c.y = (fun _ => z) → c = OMA.S_mo_512356.constantChart z a := by
      rintro ⟨cx, cy⟩ a (h1 : cx = _) (h2 : cy = _)
      subst h1 h2
      rfl
    unfold OMA.S_mo_512356.glue OMA.S_mo_512356.finiteChart
    constructor
    · rintro ⟨-, -, h3, h4, h5, h6⟩
      have e0 : p.x 0 = q.x 0 := by simpa using h3 0
      have m : mul (p.x 0) (p.x 0) = z := by simpa using h6 0
      rw [e0] at m
      refine ⟨q.x 0, m, ext p _ (funext h3) (funext fun j => ?_), ext q _ (funext fun i => ?_) (funext h5)⟩
      · have m2 := h6 (j + 1)
        simpa using m2
      · cases i with
        | zero => simp
        | succ k => simp [h4 k]
    · rintro ⟨a, ha, rfl, rfl⟩
      refine ⟨⟨1, fun i hi => ?_⟩, ⟨1, fun i hi => ?_⟩, fun i => ?_, fun i => ?_, fun i => rfl, fun i => ?_⟩
      · have h0 : i ≠ 0 := by omega
        simp [OMA.S_mo_512356.constantChart, h0]
      · have h0 : i ≠ 0 := by omega
        simp [OMA.S_mo_512356.constantChart, h0]
      · simp [OMA.S_mo_512356.constantChart]
      · simp [OMA.S_mo_512356.constantChart]
      · cases i with
        | zero => simpa [OMA.S_mo_512356.constantChart] using ha
        | succ _ => simp [OMA.S_mo_512356.constantChart]
  refine ⟨P1, ?_⟩
  intro A z u add mul hu h1 h2 h3 h4
  have hd : OMA.S_mo_512356.dualMul add mul (z, u) (z, u) = (z, z) := by
    show (mul z z, add (mul z u) (mul u z)) = (z, z)
    rw [h2, h3, h4, h1]
  refine ⟨OMA.S_mo_512356.constantChart (z, z) (z, u), (P1 (A × A) (z, z) (OMA.S_mo_512356.dualMul add mul) _ _).mpr ⟨(z, u), hd, rfl, rfl⟩, ?_⟩
  intro h
  exact hu (by simpa [OMA.S_mo_512356.constantChart] using h)

end OMA.MO512356

theorem OMA.solution : type_of% @OMA.S_mo_512356.main := by
  exact OMA.MO512356.main'
