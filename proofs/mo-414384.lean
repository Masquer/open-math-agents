import OMAStatements.S_mo_414384
import Mathlib

namespace OMA.MO414384

open OMA.S_mo_414384

def ev : Form → Bool
  | Form.var _ => true
  | Form.top => true
  | Form.bot => false
  | Form.neg A => !(ev A)
  | Form.disj A B => ev A || ev B
  | Form.conj A B => ev A && ev B

theorem sound {Γ Δ : List Form} (h : Deriv Γ Δ) : Γ.all ev = true → Δ.any ev = true := by
  induction h with
  | ax_bot => simp [ev]
  | ax_top => simp [ev]
  | ax_atom n => simp [ev]
  | wl A h ih =>
    simp only [List.all_cons, List.all_append, List.any_cons, List.any_append, List.all_nil,
      List.any_nil, ev, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.or_false,
      Bool.and_true, ← Bool.not_eq_true] at *
    tauto
  | wr A h ih =>
    simp only [List.all_cons, List.all_append, List.any_cons, List.any_append, List.all_nil,
      List.any_nil, ev, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.or_false,
      Bool.and_true, ← Bool.not_eq_true] at *
    tauto
  | xl A B h ih =>
    simp only [List.all_cons, List.all_append, List.any_cons, List.any_append, List.all_nil,
      List.any_nil, ev, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.or_false,
      Bool.and_true, ← Bool.not_eq_true] at *
    tauto
  | xr A B h ih =>
    simp only [List.all_cons, List.all_append, List.any_cons, List.any_append, List.all_nil,
      List.any_nil, ev, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.or_false,
      Bool.and_true, ← Bool.not_eq_true] at *
    tauto
  | cl A h ih =>
    simp only [List.all_cons, List.all_append, List.any_cons, List.any_append, List.all_nil,
      List.any_nil, ev, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.or_false,
      Bool.and_true, ← Bool.not_eq_true] at *
    tauto
  | cr A h ih =>
    simp only [List.all_cons, List.all_append, List.any_cons, List.any_append, List.all_nil,
      List.any_nil, ev, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.or_false,
      Bool.and_true, ← Bool.not_eq_true] at *
    tauto
  | negl A h ih =>
    simp only [List.all_cons, List.all_append, List.any_cons, List.any_append, List.all_nil,
      List.any_nil, ev, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.or_false,
      Bool.and_true, ← Bool.not_eq_true] at *
    tauto
  | negr A h ih =>
    simp only [List.all_cons, List.all_append, List.any_cons, List.any_append, List.all_nil,
      List.any_nil, ev, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.or_false,
      Bool.and_true, ← Bool.not_eq_true] at *
    tauto
  | conjl A B h ih =>
    simp only [List.all_cons, List.all_append, List.any_cons, List.any_append, List.all_nil,
      List.any_nil, ev, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.or_false,
      Bool.and_true, ← Bool.not_eq_true] at *
    tauto
  | conjr A B h1 h2 ih1 ih2 =>
    simp only [List.all_cons, List.all_append, List.any_cons, List.any_append, List.all_nil,
      List.any_nil, ev, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.or_false,
      Bool.and_true, ← Bool.not_eq_true] at *
    tauto
  | disjl A B h1 h2 ih1 ih2 =>
    simp only [List.all_cons, List.all_append, List.any_cons, List.any_append, List.all_nil,
      List.any_nil, ev, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.or_false,
      Bool.and_true, ← Bool.not_eq_true] at *
    tauto
  | disjr A B h ih =>
    simp only [List.all_cons, List.all_append, List.any_cons, List.any_append, List.all_nil,
      List.any_nil, ev, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.or_false,
      Bool.and_true, ← Bool.not_eq_true] at *
    tauto
  | cut A h1 h2 ih1 ih2 =>
    simp only [List.all_cons, List.all_append, List.any_cons, List.any_append, List.all_nil,
      List.any_nil, ev, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.or_false,
      Bool.and_true, ← Bool.not_eq_true] at *
    tauto

end OMA.MO414384

open OMA.S_mo_414384 OMA.MO414384 in
theorem OMA.solution : type_of% @OMA.S_mo_414384.main := by
  intro h
  exact Bool.false_ne_true (sound h rfl)
