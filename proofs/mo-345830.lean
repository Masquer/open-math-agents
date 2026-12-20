import OMAStatements.S_mo_345830
import Mathlib

namespace OMA.MO345830

open OMA.S_mo_345830

open OMA.S_mo_345830

theorem main' : 
    ∀ (G D Pic : Type) [DecidableEq G] (K : List G) (o : G)
      (tr : G → D) (same : G → Prop) [DecidablePred same]
      (pol : G → Pic) (z : D) (add : D → D → D) (pair : D → Int)
      (degree : Nat) (square genus sections : Int),
    o ∈ K → K.Nodup → same o →
    (∀ g, same g → pol g = pol o) →
    (∀ x y, pol x = pol y → x = y) →
    degree = (K.filter (fun g => decide (same g))).length →
    pair z = 0 → (∀ x y, pair (add x y) = pair x + pair y) →
    (∀ g, tr g = tr o) → pair (tr o) = 2 →
    (degree = 1 → square = pair ((K.map tr).foldr add z)) →
    2*sections = square → 2*genus - 2 = square →
    degree = 1 ∧ square = 2*(K.length:Int) ∧ sections = (K.length:Int) ∧
    genus = (K.length:Int)+1 ∧ sections-1 < 2*(K.length:Int)-1
    := by
  intro G D Pic _ K o tr same _ pol z add pair degree square genus sections hoK hnd hso hpol hinj hdeg hz hadd htr h2 hsq hsec hgen
  have hall : ∀ g ∈ K.filter (fun g => decide (same g)), g = o := by
    intro g hg
    exact hinj g o (hpol g (of_decide_eq_true (List.mem_filter.mp hg).2))
  have hmem : o ∈ K.filter (fun g => decide (same g)) := List.mem_filter.mpr ⟨hoK, decide_eq_true hso⟩
  have hnd2 : (K.filter (fun g => decide (same g))).Nodup := hnd.filter _
  have hlen : ∀ l : List G, l.Nodup → (∀ g ∈ l, g = o) → o ∈ l → l.length = 1 := by
    intro l hl hlo hol
    rcases l with _ | ⟨a, _ | ⟨b, t⟩⟩
    · simp at hol
    · rfl
    · have ha : a = o := hlo a (by simp)
      have hb : b = o := hlo b (by simp)
      rw [ha, hb] at hl
      simp at hl
  have hd1 : degree = 1 := by
    rw [hdeg]
    exact hlen _ hnd2 hall hmem
  have hfold : ∀ l : List G, pair ((l.map tr).foldr add z) = 2 * (l.length : Int) := by
    intro l
    induction l with
    | nil => simpa using hz
    | cons g t ih =>
      rw [List.map_cons, List.foldr_cons, hadd, ih, htr g, h2, List.length_cons]
      push_cast
      ring
  have hsq2 : square = 2 * (K.length : Int) := by
    rw [hsq hd1, hfold]
  have hpos : 0 < K.length := List.length_pos_of_mem hoK
  refine ⟨hd1, hsq2, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega

end OMA.MO345830

theorem OMA.solution : type_of% @OMA.S_mo_345830.main := by
  exact OMA.MO345830.main'
