import OMAStatements.S_mo_124197
import Mathlib

namespace OMA.MO124197

open OMA.S_mo_124197

open OMA.S_mo_124197

open OMA.S_mo_124197
theorem main' : 
    ∀ (C : Calc) (Q₁ : C.D ya) (Q₂ : C.D yb) (P : C.D yc)
    (A : C.D a) (B : C.D b),
    C.down c yc rfl (C.mul (C.up y yc rfl (C.mul
      (C.down y ya rfl (C.mul (C.up a ya rfl A) Q₁))
      (C.down y yb rfl (C.mul (C.up b yb rfl B) Q₂)))) P) =
    C.down c abc rfl (C.mul (kernel C Q₁ Q₂ P)
      (C.mul (C.up a abc rfl A) (C.up b abc rfl B)))
    := by
  intro C Q₁ Q₂ P A B
  have ac : ∀ (p q r s t : C.D full), C.mul (C.mul (C.mul p q) (C.mul r s)) t = C.mul (C.mul (C.mul s q) t) (C.mul r p) := by
    intro p q r s t
    have e1 : C.mul (C.mul r p) (C.mul s q) = C.mul (C.mul p q) (C.mul r s) := by
      rw [C.assoc r p (C.mul s q), ← C.assoc p s q, C.comm p s, C.assoc s p q, ← C.assoc r s (C.mul p q), C.comm (C.mul r s) (C.mul p q)]
    rw [C.comm (C.mul (C.mul s q) t) (C.mul r p), ← C.assoc (C.mul r p) (C.mul s q) t, e1]
  unfold kernel
  rw [C.tensor (i := y) (j := yc)]
  rw [C.base (i := y) (j := ya) (k := yc) (l := (true, true, false, true)) rfl rfl rfl rfl]
  rw [C.base (i := y) (j := yb) (k := yc) (l := (true, false, true, true)) rfl rfl rfl rfl]
  rw [C.proj (i := yc) (j := (true, true, false, true))]
  rw [C.base (i := yc) (j := (true, false, true, true)) (k := (true, true, false, true)) (l := full) rfl rfl rfl rfl]
  rw [C.pull (i := yb) (j := (true, false, true, true)) (k := full) rfl]
  rw [C.comm (C.up ya (true, true, false, true) rfl _) (C.down (true, true, false, true) full rfl _)]
  rw [C.proj (i := (true, true, false, true)) (j := full)]
  rw [C.pull (i := ya) (j := (true, true, false, true)) (k := full) rfl]
  rw [C.push (i := yc) (j := (true, true, false, true)) (k := full) rfl]
  rw [C.proj (i := yc) (j := full)]
  rw [C.push (i := c) (j := yc) (k := full) rfl]
  rw [C.tensor (i := ya) (j := full), C.tensor (i := yb) (j := full)]
  rw [C.pull (i := a) (j := ya) (k := full) rfl, C.pull (i := b) (j := yb) (k := full) rfl]
  rw [C.proj (i := abc) (j := full)]
  rw [C.push (i := c) (j := abc) (k := full) rfl]
  rw [C.tensor (i := abc) (j := full)]
  rw [C.pull (i := a) (j := abc) (k := full) rfl, C.pull (i := b) (j := abc) (k := full) rfl]
  rw [ac (C.up b full rfl B) (C.up yb full rfl Q₂) (C.up a full rfl A) (C.up ya full rfl Q₁) (C.up yc full rfl P)]

end OMA.MO124197

theorem OMA.solution : type_of% @OMA.S_mo_124197.main := by
  exact OMA.MO124197.main'
