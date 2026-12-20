import OMAStatements.S_mo_454256
import Mathlib

namespace OMA.MO454256

open OMA.S_mo_454256

open OMA.S_mo_454256

theorem main' : 
    ∀ k : Nat,
    (∀ i j : Fin k, ((i.val,0) : Nat × Nat) = (j.val,0) → i=j) ∧
    (∀ q : List Bool, OrientedBordism (List.replicate k true) q → k ≤ q.length) ∧
    (2 ≤ k → ∀ q : List Bool, OrientedBordism (List.replicate k true) q →
      ¬ ∃ f : Fin q.length → Unit, ∀ i j, f i = f j → i = j)
    := by
  intro k
  have hsum : ∀ l : List Bool, OMA.S_mo_454256.signedSum l = (l.map (fun b : Bool => if b then (1 : Int) else -1)).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons b t ih =>
      show (if b then (1 : Int) else -1) + OMA.S_mo_454256.signedSum t = _
      rw [ih, List.map_cons, List.sum_cons]
  have happ : ∀ l1 l2 : List Bool, OMA.S_mo_454256.signedSum (l1 ++ l2) = OMA.S_mo_454256.signedSum l1 + OMA.S_mo_454256.signedSum l2 := by
    intro l1 l2
    rw [hsum (l1 ++ l2), hsum l1, hsum l2, List.map_append, List.sum_append]
  have hperm : ∀ l1 l2 : List Bool, List.Perm l1 l2 → OMA.S_mo_454256.signedSum l1 = OMA.S_mo_454256.signedSum l2 := by
    intro l1 l2 h
    rw [hsum l1, hsum l2]
    exact (h.map _).sum_eq
  have hends : ∀ w : List OMA.S_mo_454256.Piece, OMA.S_mo_454256.signedSum (OMA.S_mo_454256.ends w) = 0 := by
    intro w
    induction w with
    | nil => rfl
    | cons p t ih =>
      cases p with
      | circle => exact ih
      | interval b =>
        show (if b then (1 : Int) else -1) + ((if (!b) then (1 : Int) else -1) + OMA.S_mo_454256.signedSum (OMA.S_mo_454256.ends t)) = 0
        rw [ih]
        cases b <;> rfl
  have hle : ∀ q : List Bool, OMA.S_mo_454256.signedSum q ≤ (q.length : Int) := by
    intro q
    induction q with
    | nil => simp [OMA.S_mo_454256.signedSum]
    | cons b t ih =>
      have hb : (if b then (1 : Int) else -1) ≤ 1 := by cases b <;> decide
      show (if b then (1 : Int) else -1) + OMA.S_mo_454256.signedSum t ≤ ((t.length + 1 : ℕ) : Int)
      push_cast
      linarith
  have hrep : ∀ n : ℕ, OMA.S_mo_454256.signedSum ((List.replicate n true).map Bool.not) = -(n : Int) := by
    intro n
    induction n with
    | zero => simp [OMA.S_mo_454256.signedSum]
    | succ m ih =>
      show (-1 : Int) + OMA.S_mo_454256.signedSum ((List.replicate m true).map Bool.not) = -((m + 1 : ℕ) : Int)
      rw [ih]
      push_cast
      ring
  have hk : ∀ q : List Bool, OMA.S_mo_454256.OrientedBordism (List.replicate k true) q → k ≤ q.length := by
    rintro q ⟨w, hw⟩
    have h1 := hperm _ _ hw
    rw [hends w, happ, hrep k] at h1
    have h3 := hle q
    omega
  refine ⟨fun i j h => Fin.ext (congrArg Prod.fst h), hk, fun h2k q hq => ?_⟩
  rintro ⟨f, hf⟩
  have hlen := hk q hq
  have h01 := hf ⟨0, by omega⟩ ⟨1, by omega⟩ (Subsingleton.elim _ _)
  exact Nat.zero_ne_one (congrArg Fin.val h01)

end OMA.MO454256

theorem OMA.solution : type_of% @OMA.S_mo_454256.main := by
  exact OMA.MO454256.main'
