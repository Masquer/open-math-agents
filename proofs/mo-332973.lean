import OMAStatements.S_mo_332973
import Mathlib

namespace OMA.MO332973

open OMA.S_mo_332973

open OMA.S_mo_332973

open OMA.S_mo_332973
theorem main' : 
    ((-64 : Int) % 7 ≠ 0) ∧ points = 8 ∧
    ∀ (V W : Type) (F : V → V) (G : W → W)
      (addV : V → V → V) (addW : W → W → W) (z : V) (o : W)
      (v : Int → V → V) (w : Int → W → W) (cup : V → V → W)
      (rankH rankW : Nat),
    (∀ x, F (F x) = addV (v (8-(points:Int)) (F x)) (v (-7) x)) →
    (∀ x, v 0 x = z) → (∀ x, addV z x = x) →
    (∀ r s x y, cup (v r x) (v s y) = w (r*s) (cup x y)) →
    (∀ x y, G (cup x y) = cup (F (F x)) (F (F y))) →
    G o = o → (∀ x y, G (addW x y) = addW (G x) (G y)) →
    (∀ r, w r o = o) → (∀ r x y, w r (addW x y) = addW (w r x) (w r y)) →
    (∀ x, ∃ l : List (V × V), x = l.foldr (fun p t => addW (cup p.1 p.2) t) o) →
    rankH ≤ 2*2 → 2*rankW = 4*3 →
    (∀ x, G x = w 49 x) ∧ rankH < rankW
    := by
  have hp : points = 8 := by decide
  refine ⟨by decide, hp, ?_⟩
  intro V W F G addV addW z o v w cup rankH rankW hF hv0 hz hcup hG hGo hGadd hwo hwadd hrep hH hW
  have hFF : ∀ x, F (F x) = v (-7) x := by
    intro x
    have e : (8 : Int) - ((8 : Nat) : Int) = 0 := by norm_num
    rw [hF x, hp, e, hv0, hz]
  refine ⟨?_, by omega⟩
  intro x
  obtain ⟨l, rfl⟩ := hrep x
  induction l with
  | nil =>
    show G o = w 49 o
    rw [hGo, hwo]
  | cons p t ih =>
    simp only [List.foldr_cons]
    rw [hGadd, hwadd, ih, hG, hFF, hFF, hcup]
    norm_num

end OMA.MO332973

theorem OMA.solution : type_of% @OMA.S_mo_332973.main := by
  exact OMA.MO332973.main'
