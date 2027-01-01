import OMAStatements.S_mo_408788_c2
import Mathlib

namespace P408788
open OMA.S_mo_408788_c2

/-- The elementwise action on subsets. -/
def liftA {P : OperadData} {A : Type} (a : ∀ n, P.Op n → (Fin n → A) → A) :
    ∀ n, P.Op n → (Fin n → Set A) → Set A :=
  fun n o S => {z | ∃ x : Fin n → A, (∀ i, x i ∈ S i) ∧ z = a n o x}

lemma models_set (P : OperadData) (b : P.Op 2) (u : P.Op 0) (A : Type) (mul : A → A → A) (one : A)
    (h : P.Models A mul one b u) : P.Models (Set A) (setMul mul) {one} b u := by
  obtain ⟨a, h1, h2, h3, h4, h5⟩ := h
  refine ⟨liftA a, ?_, ?_, ?_, ?_, ?_⟩
  · intro S
    ext z
    simp only [liftA, Set.mem_ofPred_eq, h1]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx 0
    · intro hz; exact ⟨fun _ => z, fun i => by rwa [Fin.fin_one_eq_zero i], rfl⟩
  · intro n σ o S
    ext z
    simp only [liftA, Set.mem_ofPred_eq, h2, Function.comp_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x ∘ σ, fun i => hx (σ i), rfl⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y ∘ σ.symm, fun i => ?_, ?_⟩
      · have := hy (σ.symm i)
        simpa using this
      · congr 1; funext i; simp
  · intro n k m e o p S
    ext z
    simp only [liftA, Set.mem_ofPred_eq, h3]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨fun i => a (m i) (p i) (fun j => x (e ⟨i, j⟩)), fun i => ⟨_, fun j => hx _, rfl⟩, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      choose w hw hyw using hy
      refine ⟨fun l => w (e.symm l).1 (e.symm l).2, fun l => ?_, ?_⟩
      · have := hw (e.symm l).1 (e.symm l).2
        simpa using this
      · congr 1
        funext i
        rw [hyw i]
        congr 1
        funext j
        show w i j = w (e.symm (e ⟨i, j⟩)).fst (e.symm (e ⟨i, j⟩)).snd
        rw [Equiv.symm_apply_apply]
  · intro S
    ext z
    simp only [liftA, Set.mem_ofPred_eq, h4, setMul]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x 0, hx 0, x 1, hx 1, rfl⟩
    · rintro ⟨x, hx, y, hy, rfl⟩
      refine ⟨![x, y], fun i => ?_, rfl⟩
      fin_cases i
      · exact hx
      · exact hy
  · intro S
    ext z
    simp only [liftA, Set.mem_ofPred_eq, h5, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, -, rfl⟩; rfl
    · rintro rfl; exact ⟨Fin.elim0, fun i => i.elim0, rfl⟩

end P408788

open OMA.S_mo_408788_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_408788_c2.main := by
  refine ⟨P408788.models_set, ?_⟩
  rintro P b u ⟨G, _, hG⟩
  refine ⟨Set G, setMul (· * ·), {1}, P408788.models_set P b u G _ _ hG, ∅, fun T => ⟨?_, ?_⟩⟩
  · intro h
    have : (1 : G) ∈ setMul (· * ·) T ∅ := by rw [h]; rfl
    obtain ⟨x, -, y, hy, -⟩ := this
    exact hy
  · intro h
    have : (1 : G) ∈ setMul (· * ·) ∅ T := by rw [h]; rfl
    obtain ⟨x, hx, -⟩ := this
    exact hx
