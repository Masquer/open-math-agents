import OMAStatements.S_mo_334113_c2
import Mathlib

namespace OMA.MO334113C2

open OMA.S_mo_334113_c2

open OMA.S_mo_334113_c2

def w (r : ZMod 3) : ZMod 2 × ZMod 2 :=
  if r = 0 then (1, 0) else if r = 1 then (0, 1) else (1, 1)

def Phi (s : Finset (ℕ × ℕ)) : ZMod 2 × ZMod 2 := ∑ p ∈ s, w ((p.1 + p.2 : ℕ) : ZMod 3)

theorem w3 : ∀ r : ZMod 3, w r + w (r + 1) + w (r + 2) = 0 := by decide

theorem w_ne : ∀ r : ZMod 3, w r ≠ 0 := by decide

theorem two : ∀ x : ZMod 2 × ZMod 2, x + x = 0 := by decide

theorem key_of_aligned (p q r : ℕ × ℕ) (h : aligned p q r) :
    p ≠ q ∧ w ((p.1 + p.2 : ℕ) : ZMod 3) + w ((q.1 + q.2 : ℕ) : ZMod 3)
      + w ((r.1 + r.2 : ℕ) : ZMod 3) = 0 := by
  obtain ⟨x, y, h | h | h | h⟩ := h
  · obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨fun hh => by rw [Prod.mk.injEq] at hh; omega, ?_⟩
    have e := w3 ((x + y : ℕ) : ZMod 3)
    have c1 : ((x + 1 + y : ℕ) : ZMod 3) = ((x + y : ℕ) : ZMod 3) + 1 := by
      push_cast
      ring
    have c2 : ((x + 2 + y : ℕ) : ZMod 3) = ((x + y : ℕ) : ZMod 3) + 2 := by
      push_cast
      ring
    show w ((x + y : ℕ) : ZMod 3) + w ((x + 1 + y : ℕ) : ZMod 3)
      + w ((x + 2 + y : ℕ) : ZMod 3) = 0
    rw [c1, c2]
    exact e
  · obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨fun hh => by rw [Prod.mk.injEq] at hh; omega, ?_⟩
    have e := w3 ((x + y : ℕ) : ZMod 3)
    have c1 : ((x + 1 + y : ℕ) : ZMod 3) = ((x + y : ℕ) : ZMod 3) + 1 := by
      push_cast
      ring
    have c2 : ((x + 2 + y : ℕ) : ZMod 3) = ((x + y : ℕ) : ZMod 3) + 2 := by
      push_cast
      ring
    show w ((x + 2 + y : ℕ) : ZMod 3) + w ((x + 1 + y : ℕ) : ZMod 3)
      + w ((x + y : ℕ) : ZMod 3) = 0
    rw [c1, c2]
    linear_combination e
  · obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨fun hh => by rw [Prod.mk.injEq] at hh; omega, ?_⟩
    have e := w3 ((x + y : ℕ) : ZMod 3)
    have c1 : ((x + (y + 1) : ℕ) : ZMod 3) = ((x + y : ℕ) : ZMod 3) + 1 := by
      push_cast
      ring
    have c2 : ((x + (y + 2) : ℕ) : ZMod 3) = ((x + y : ℕ) : ZMod 3) + 2 := by
      push_cast
      ring
    show w ((x + y : ℕ) : ZMod 3) + w ((x + (y + 1) : ℕ) : ZMod 3)
      + w ((x + (y + 2) : ℕ) : ZMod 3) = 0
    rw [c1, c2]
    exact e
  · obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨fun hh => by rw [Prod.mk.injEq] at hh; omega, ?_⟩
    have e := w3 ((x + y : ℕ) : ZMod 3)
    have c1 : ((x + (y + 1) : ℕ) : ZMod 3) = ((x + y : ℕ) : ZMod 3) + 1 := by
      push_cast
      ring
    have c2 : ((x + (y + 2) : ℕ) : ZMod 3) = ((x + y : ℕ) : ZMod 3) + 2 := by
      push_cast
      ring
    show w ((x + (y + 2) : ℕ) : ZMod 3) + w ((x + (y + 1) : ℕ) : ZMod 3)
      + w ((x + y : ℕ) : ZMod 3) = 0
    rw [c1, c2]
    linear_combination e

theorem phi_jump (n : ℕ) (s t : Finset (ℕ × ℕ)) (h : jump n s t) : Phi t = Phi s := by
  obtain ⟨p, q, r, hal, hp, hq, hrb, hr, rfl⟩ := h
  obtain ⟨hpq, key⟩ := key_of_aligned p q r hal
  have hq' : q ∈ s.erase p := Finset.mem_erase.mpr ⟨fun hh => hpq hh.symm, hq⟩
  have hr' : r ∉ (s.erase p).erase q :=
    fun hh => hr (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hh))
  have e1 := Finset.add_sum_erase s (fun x : ℕ × ℕ => w ((x.1 + x.2 : ℕ) : ZMod 3)) hp
  have e2 := Finset.add_sum_erase (s.erase p)
    (fun x : ℕ × ℕ => w ((x.1 + x.2 : ℕ) : ZMod 3)) hq'
  have t2 := two (w ((r.1 + r.2 : ℕ) : ZMod 3))
  unfold Phi
  rw [Finset.sum_insert hr']
  linear_combination e1 + e2 - key + t2

theorem phi_rtg (n : ℕ) (s t : Finset (ℕ × ℕ)) (h : Relation.ReflTransGen (jump n) s t) :
    Phi t = Phi s := by
  induction h with
  | refl => rfl
  | tail _ hj ih => rw [phi_jump n _ _ hj, ih]

theorem phi_start : Phi (start 2) = 0 := by decide +kernel

theorem main' : ¬ (
    ∀ n : ℕ, 1 ≤ n → ∃ p : ℕ × ℕ,
    Relation.ReflTransGen (jump n) (start n) {p}
   ) := by
  intro hmain
  obtain ⟨p, hp⟩ := hmain 2 (by norm_num)
  have h1 := phi_rtg 2 _ _ hp
  rw [phi_start] at h1
  have h2 : Phi {p} = w ((p.1 + p.2 : ℕ) : ZMod 3) := by
    unfold Phi
    rw [Finset.sum_singleton]
  rw [h2] at h1
  exact w_ne _ h1

end OMA.MO334113C2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_334113_c2.main) := by
  exact OMA.MO334113C2.main'
