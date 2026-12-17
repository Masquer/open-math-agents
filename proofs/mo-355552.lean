import OMAStatements.S_mo_355552
import Mathlib

namespace OMA.MO355552

open OMA.S_mo_355552

open OMA.S_mo_355552

theorem main' : 
    (∀ (m : Nat),
      (∀ a : Fin m → Bool, charMul a a = charOne m) ∧
      (∀ a b : Fin m → Bool, charMul a b = charMul b a) ∧
      (∀ a b c : Fin m → Bool, charMul (charMul a b) c = charMul a (charMul b c)) ∧
      (∀ etas : List (Fin m → Bool), IsGloballyGeneric etas → SatisfiesArthurMult etas)) ∧
    (∀ (m n : Nat), m ≥ 1 → n ≥ 2 →
      ∃ etas : List (Fin m → Bool),
        etas.length = n ∧ SatisfiesArthurMult etas ∧ ¬ IsGloballyGeneric etas) ∧
    ((∀ etas : List (Fin 0 → Bool), IsGloballyGeneric etas) ∧
     (∀ (m : Nat) (etas : List (Fin m → Bool)),
       etas.length ≤ 1 → SatisfiesArthurMult etas → IsGloballyGeneric etas)) ∧
    (∀ (m : Nat) (prefixEtas : List (Fin m → Bool)),
      SatisfiesArthurMult (globalProd prefixEtas :: prefixEtas) ∧
      (∀ η : Fin m → Bool, SatisfiesArthurMult (η :: prefixEtas) → η = globalProd prefixEtas))
    := by
  have kc : ∀ x y : Bool, xor x y = xor y x := by decide
  have ka : ∀ x y z : Bool, xor (xor x y) z = xor x (xor y z) := by decide
  have ks : ∀ x : Bool, xor x x = false := by decide
  have kf : ∀ x : Bool, xor x false = x := by decide
  have ke : ∀ x y : Bool, xor x y = false → x = y := by decide
  have hself : ∀ (m : ℕ) (a : Fin m → Bool),
      OMA.S_mo_355552.charMul a a = OMA.S_mo_355552.charOne m :=
    fun m a => funext fun i => ks (a i)
  have hone : ∀ (m : ℕ) (a : Fin m → Bool),
      OMA.S_mo_355552.charMul a (OMA.S_mo_355552.charOne m) = a :=
    fun m a => funext fun i => kf (a i)
  have hgen : ∀ (m : ℕ) (etas : List (Fin m → Bool)), OMA.S_mo_355552.IsGloballyGeneric etas →
      OMA.S_mo_355552.globalProd etas = OMA.S_mo_355552.charOne m := by
    intro m etas
    induction etas with
    | nil => exact fun _ => rfl
    | cons η rest ih =>
      intro h
      have h1 : η = OMA.S_mo_355552.charOne m := h η (List.mem_cons.mpr (Or.inl rfl))
      have h2 := ih (fun η' hη' => h η' (List.mem_cons_of_mem _ hη'))
      show OMA.S_mo_355552.charMul η (OMA.S_mo_355552.globalProd rest)
        = OMA.S_mo_355552.charOne m
      rw [h1, h2]
      exact hself m _
  refine ⟨fun m => ⟨hself m, fun a b => funext fun i => kc _ _,
    fun a b c => funext fun i => ka _ _ _, hgen m⟩, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro m n hm hn
    have hrep : ∀ k : ℕ, OMA.S_mo_355552.globalProd
        (List.replicate k (OMA.S_mo_355552.charOne m)) = OMA.S_mo_355552.charOne m :=
      fun k => hgen m _ (fun η hη => List.eq_of_mem_replicate hη)
    refine ⟨(fun _ => true) :: (fun _ => true) ::
      List.replicate (n - 2) (OMA.S_mo_355552.charOne m), ?_, ?_, ?_⟩
    · simp only [List.length_cons, List.length_replicate]
      omega
    · show OMA.S_mo_355552.charMul (fun _ => true) (OMA.S_mo_355552.charMul (fun _ => true)
        (OMA.S_mo_355552.globalProd (List.replicate (n - 2) (OMA.S_mo_355552.charOne m))))
        = OMA.S_mo_355552.charOne m
      rw [hrep]
      exact funext fun i => rfl
    · intro h
      have h1 : (fun _ => true) = OMA.S_mo_355552.charOne m :=
        h (fun _ => true) (List.mem_cons.mpr (Or.inl rfl))
      have h2 := congrFun h1 ⟨0, by omega⟩
      simp [OMA.S_mo_355552.charOne] at h2
  · intro etas η _
    exact funext fun i => i.elim0
  · intro m etas hl hs η hη
    rcases etas with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · cases hη
    · have hηa : η = a := by simpa using hη
      have hs' : OMA.S_mo_355552.charMul a (OMA.S_mo_355552.charOne m)
          = OMA.S_mo_355552.charOne m := hs
      exact hηa.trans ((hone m a).symm.trans hs')
    · simp only [List.length_cons] at hl
      omega
  · intro m pre
    have h0 : OMA.S_mo_355552.SatisfiesArthurMult (OMA.S_mo_355552.globalProd pre :: pre) :=
      hself m (OMA.S_mo_355552.globalProd pre)
    refine ⟨h0, fun η hs => funext fun i => ?_⟩
    have hs' : OMA.S_mo_355552.charMul η (OMA.S_mo_355552.globalProd pre)
        = OMA.S_mo_355552.charOne m := hs
    exact ke (η i) (OMA.S_mo_355552.globalProd pre i) (congrFun hs' i)

end OMA.MO355552

theorem OMA.solution : type_of% @OMA.S_mo_355552.main := by
  exact OMA.MO355552.main'
