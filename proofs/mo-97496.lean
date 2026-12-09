import OMAStatements.S_mo_97496
import Mathlib

namespace OMA.MO97496

open OMA.S_mo_97496

def frobOfAmbi (C D : SmallCat.{0}) (L : CatFunctor C D) (R : CatFunctor D C)
    (a1 : Adjunction L R) (a2 : Adjunction R L) : FrobeniusMonad C where
  F := L.comp R
  η := fun x => a1.unit x
  η_nat := fun f => a1.unit_nat f
  μ := fun x => R.map (a1.counit (L.obj x))
  μ_nat := by
    intro x y f
    show C.comp (R.map (L.map (R.map (L.map f)))) (R.map (a1.counit (L.obj y))) =
      C.comp (R.map (a1.counit (L.obj x))) (R.map (L.map f))
    rw [← R.map_comp, ← R.map_comp, a1.counit_nat]
  μ_η_left := fun x => a1.triangle_right (L.obj x)
  μ_η_right := by
    intro x
    show C.comp (R.map (L.map (a1.unit x))) (R.map (a1.counit (L.obj x))) =
      C.id (R.obj (L.obj x))
    rw [← R.map_comp, a1.triangle_left, R.map_id]
  μ_assoc := by
    intro x
    show C.comp (R.map (L.map (R.map (a1.counit (L.obj x))))) (R.map (a1.counit (L.obj x))) =
      C.comp (R.map (a1.counit (L.obj (R.obj (L.obj x))))) (R.map (a1.counit (L.obj x)))
    rw [← R.map_comp, ← R.map_comp, a1.counit_nat]
  ε := fun x => a2.counit x
  ε_nat := fun f => a2.counit_nat f
  δ := fun x => R.map (a2.unit (L.obj x))
  δ_nat := by
    intro x y f
    show C.comp (R.map (L.map f)) (R.map (a2.unit (L.obj y))) =
      C.comp (R.map (a2.unit (L.obj x))) (R.map (L.map (R.map (L.map f))))
    rw [← R.map_comp, ← R.map_comp, a2.unit_nat]
  δ_ε_left := fun x => a2.triangle_left (L.obj x)
  δ_ε_right := by
    intro x
    show C.comp (R.map (a2.unit (L.obj x))) (R.map (L.map (a2.counit x))) =
      C.id (R.obj (L.obj x))
    rw [← R.map_comp, a2.triangle_right, R.map_id]
  δ_coassoc := by
    intro x
    show C.comp (R.map (a2.unit (L.obj x))) (R.map (L.map (R.map (a2.unit (L.obj x))))) =
      C.comp (R.map (a2.unit (L.obj x))) (R.map (a2.unit (L.obj (R.obj (L.obj x)))))
    rw [← R.map_comp, ← R.map_comp, a2.unit_nat]
  frob_left := by
    intro x
    show C.comp (R.map (L.map (R.map (a2.unit (L.obj x)))))
        (R.map (a1.counit (L.obj (R.obj (L.obj x))))) =
      C.comp (R.map (a1.counit (L.obj x))) (R.map (a2.unit (L.obj x)))
    rw [← R.map_comp, ← R.map_comp, a1.counit_nat]
  frob_right := by
    intro x
    show C.comp (R.map (a2.unit (L.obj (R.obj (L.obj x)))))
        (R.map (L.map (R.map (a1.counit (L.obj x))))) =
      C.comp (R.map (a1.counit (L.obj x))) (R.map (a2.unit (L.obj x)))
    rw [← R.map_comp, ← R.map_comp, a2.unit_nat]

theorem rel_ext {A B : Type} {R S : A → B → Prop} (h : ∀ a b, R a b ↔ S a b) : R = S := by
  funext a b
  exact propext (h a b)

def rcomp {A B C : Type} (R : A → B → Prop) (S : B → C → Prop) : A → C → Prop :=
  fun a c => ∃ b, R a b ∧ S b c
def fmap {A B : Type} (R : A → B → Prop) : A × Bool → B × Bool → Prop :=
  fun p q => R p.1 q.1 ∧ p.2 = q.2
def eta (A : Type) : A → A × Bool → Prop := fun a q => a = q.1
def mu (A : Type) : (A × Bool) × Bool → A × Bool → Prop :=
  fun p q => p.1.1 = q.1 ∧ p.1.2 = p.2 ∧ p.2 = q.2
def eps (A : Type) : A × Bool → A → Prop := fun p a => p.1 = a
def del (A : Type) : A × Bool → (A × Bool) × Bool → Prop :=
  fun p q => p.1 = q.1.1 ∧ p.2 = q.1.2 ∧ p.2 = q.2

theorem fmap_id (A : Type) :
    fmap (fun (a b : A) => a = b) = fun (p q : A × Bool) => p = q := by
  refine rel_ext ?_
  rintro ⟨a, s⟩ ⟨b, t⟩
  first
    | (simp [rcomp, fmap, mu, eta, eps, del]; done)
    | (simp [rcomp, fmap, mu, eta, eps, del]; aesop)
    | (simp [-existsAndEq, rcomp, fmap, mu, eta, eps, del]; aesop)
    | aesop (add norm simp [rcomp, fmap, mu, eta, eps, del])

theorem fmap_comp {A B C : Type} (f : A → B → Prop) (g : B → C → Prop) :
    fmap (rcomp f g) = rcomp (fmap f) (fmap g) := by
  refine rel_ext ?_
  rintro ⟨a, s⟩ ⟨c, t⟩
  show ((∃ b, f a b ∧ g b c) ∧ s = t) ↔ ∃ m : B × Bool, (f a m.1 ∧ s = m.2) ∧ g m.1 c ∧ m.2 = t
  constructor
  · rintro ⟨⟨b, hab, hbc⟩, hst⟩
    exact ⟨(b, s), ⟨hab, rfl⟩, hbc, hst⟩
  · rintro ⟨⟨b, u⟩, ⟨hab, hsu⟩, hbc, hut⟩
    exact ⟨⟨b, hab, hbc⟩, hsu.trans hut⟩

theorem eta_nat {A A' : Type} (f : A → A' → Prop) :
    rcomp f (eta A') = rcomp (eta A) (fmap f) := by
  refine rel_ext ?_
  rintro a ⟨b, t⟩
  first
    | (simp [rcomp, fmap, mu, eta, eps, del]; done)
    | (simp [rcomp, fmap, mu, eta, eps, del]; aesop)
    | (simp [-existsAndEq, rcomp, fmap, mu, eta, eps, del]; aesop)
    | aesop (add norm simp [rcomp, fmap, mu, eta, eps, del])

theorem mu_nat {A A' : Type} (f : A → A' → Prop) :
    rcomp (fmap (fmap f)) (mu A') = rcomp (mu A) (fmap f) := by
  refine rel_ext ?_
  rintro ⟨⟨a, s1⟩, s2⟩ ⟨b, t⟩
  show (∃ m : (A' × Bool) × Bool,
      ((f a m.1.1 ∧ s1 = m.1.2) ∧ s2 = m.2) ∧ m.1.1 = b ∧ m.1.2 = m.2 ∧ m.2 = t) ↔
    ∃ m : A × Bool, (a = m.1 ∧ s1 = s2 ∧ s2 = m.2) ∧ f m.1 b ∧ m.2 = t
  constructor
  · rintro ⟨⟨⟨a', u1⟩, u2⟩, ⟨⟨hf, h1⟩, h2⟩, h3, h4, h5⟩
    have hf' : f a a' := hf
    have h1' : s1 = u1 := h1
    have h2' : s2 = u2 := h2
    have h3' : a' = b := h3
    have h4' : u1 = u2 := h4
    have h5' : u2 = t := h5
    exact ⟨(a, s2), ⟨rfl, (h1'.trans h4').trans h2'.symm, rfl⟩, h3' ▸ hf', h2'.trans h5'⟩
  · rintro ⟨⟨c, v⟩, ⟨h1, h2, h3⟩, hf, h4⟩
    have h1' : a = c := h1
    have h2' : s1 = s2 := h2
    have h3' : s2 = v := h3
    have hf' : f c b := hf
    have h4' : v = t := h4
    exact ⟨((b, s1), s2), ⟨⟨h1'.symm ▸ hf', rfl⟩, rfl⟩, rfl, h2', h3'.trans h4'⟩

theorem mu_eta_left (A : Type) :
    rcomp (eta (A × Bool)) (mu A) = fun (p q : A × Bool) => p = q := by
  refine rel_ext ?_
  rintro ⟨a, s⟩ ⟨b, t⟩
  first
    | (simp [rcomp, fmap, mu, eta, eps, del]; done)
    | (simp [rcomp, fmap, mu, eta, eps, del]; aesop)
    | (simp [-existsAndEq, rcomp, fmap, mu, eta, eps, del]; aesop)
    | aesop (add norm simp [rcomp, fmap, mu, eta, eps, del])

theorem mu_eta_right (A : Type) :
    rcomp (fmap (eta A)) (mu A) = fun (p q : A × Bool) => p = q := by
  refine rel_ext ?_
  rintro ⟨a, s⟩ ⟨b, t⟩
  show (∃ m : (A × Bool) × Bool, (a = m.1.1 ∧ s = m.2) ∧ m.1.1 = b ∧ m.1.2 = m.2 ∧ m.2 = t) ↔
    (a, s) = (b, t)
  constructor
  · rintro ⟨⟨⟨a', u1⟩, u2⟩, ⟨h1, h2⟩, h3, h4, h5⟩
    have h1' : a = a' := h1
    have h2' : s = u2 := h2
    have h3' : a' = b := h3
    have h5' : u2 = t := h5
    exact congrArg₂ Prod.mk (h1'.trans h3') (h2'.trans h5')
  · intro h
    have ha : a = b := congrArg Prod.fst h
    have hs : s = t := congrArg Prod.snd h
    exact ⟨((a, s), s), ⟨rfl, rfl⟩, ha, rfl, hs⟩

theorem mu_assoc (A : Type) :
    rcomp (fmap (mu A)) (mu A) = rcomp (mu (A × Bool)) (mu A) := by
  refine rel_ext ?_
  rintro ⟨⟨⟨a, s1⟩, s2⟩, s3⟩ ⟨b, t⟩
  first
    | (simp [rcomp, fmap, mu, eta, eps, del]; done)
    | (simp [rcomp, fmap, mu, eta, eps, del]; aesop)
    | (simp [-existsAndEq, rcomp, fmap, mu, eta, eps, del]; aesop)
    | aesop (add norm simp [rcomp, fmap, mu, eta, eps, del])

theorem eps_nat {A A' : Type} (f : A → A' → Prop) :
    rcomp (fmap f) (eps A') = rcomp (eps A) f := by
  refine rel_ext ?_
  rintro ⟨a, s⟩ b
  first
    | (simp [rcomp, fmap, mu, eta, eps, del]; done)
    | (simp [rcomp, fmap, mu, eta, eps, del]; aesop)
    | (simp [-existsAndEq, rcomp, fmap, mu, eta, eps, del]; aesop)
    | aesop (add norm simp [rcomp, fmap, mu, eta, eps, del])

theorem del_nat {A A' : Type} (f : A → A' → Prop) :
    rcomp (fmap f) (del A') = rcomp (del A) (fmap (fmap f)) := by
  refine rel_ext ?_
  rintro ⟨a, s⟩ ⟨⟨b, t1⟩, t2⟩
  show (∃ m : A' × Bool, (f a m.1 ∧ s = m.2) ∧ m.1 = b ∧ m.2 = t1 ∧ m.2 = t2) ↔
    ∃ m : (A × Bool) × Bool,
      (a = m.1.1 ∧ s = m.1.2 ∧ s = m.2) ∧ (f m.1.1 b ∧ m.1.2 = t1) ∧ m.2 = t2
  constructor
  · rintro ⟨⟨a', u⟩, ⟨hf, h1⟩, h2, h3, h4⟩
    have hf' : f a a' := hf
    have h1' : s = u := h1
    have h2' : a' = b := h2
    have h3' : u = t1 := h3
    have h4' : u = t2 := h4
    exact ⟨((a, s), s), ⟨rfl, rfl, rfl⟩, ⟨h2' ▸ hf', h1'.trans h3'⟩, h1'.trans h4'⟩
  · rintro ⟨⟨⟨c, v1⟩, v2⟩, ⟨h1, h2, h3⟩, ⟨hf, h4⟩, h5⟩
    have h1' : a = c := h1
    have h2' : s = v1 := h2
    have h3' : s = v2 := h3
    have hf' : f c b := hf
    have h4' : v1 = t1 := h4
    have h5' : v2 = t2 := h5
    exact ⟨(b, s), ⟨h1'.symm ▸ hf', rfl⟩, rfl, h2'.trans h4', h3'.trans h5'⟩

theorem del_eps_left (A : Type) :
    rcomp (del A) (eps (A × Bool)) = fun (p q : A × Bool) => p = q := by
  refine rel_ext ?_
  rintro ⟨a, s⟩ ⟨b, t⟩
  first
    | (simp [rcomp, fmap, mu, eta, eps, del]; done)
    | (simp [rcomp, fmap, mu, eta, eps, del]; aesop)
    | (simp [-existsAndEq, rcomp, fmap, mu, eta, eps, del]; aesop)
    | aesop (add norm simp [rcomp, fmap, mu, eta, eps, del])

theorem del_eps_right (A : Type) :
    rcomp (del A) (fmap (eps A)) = fun (p q : A × Bool) => p = q := by
  refine rel_ext ?_
  rintro ⟨a, s⟩ ⟨b, t⟩
  first
    | (simp [rcomp, fmap, mu, eta, eps, del]; done)
    | (simp [rcomp, fmap, mu, eta, eps, del]; aesop)
    | (simp [-existsAndEq, rcomp, fmap, mu, eta, eps, del]; aesop)
    | aesop (add norm simp [rcomp, fmap, mu, eta, eps, del])

theorem del_coassoc (A : Type) :
    rcomp (del A) (fmap (del A)) = rcomp (del A) (del (A × Bool)) := by
  refine rel_ext ?_
  rintro ⟨a, s⟩ ⟨⟨⟨b, t1⟩, t2⟩, t3⟩
  first
    | (simp [rcomp, fmap, mu, eta, eps, del]; done)
    | (simp [rcomp, fmap, mu, eta, eps, del]; aesop)
    | (simp [-existsAndEq, rcomp, fmap, mu, eta, eps, del]; aesop)
    | aesop (add norm simp [rcomp, fmap, mu, eta, eps, del])

theorem frob_left (A : Type) :
    rcomp (fmap (del A)) (mu (A × Bool)) = rcomp (mu A) (del A) := by
  refine rel_ext ?_
  rintro ⟨⟨a, s1⟩, s2⟩ ⟨⟨b, t1⟩, t2⟩
  first
    | (simp [rcomp, fmap, mu, eta, eps, del]; done)
    | (simp [rcomp, fmap, mu, eta, eps, del]; aesop)
    | (simp [-existsAndEq, rcomp, fmap, mu, eta, eps, del]; aesop)
    | aesop (add norm simp [rcomp, fmap, mu, eta, eps, del])

theorem frob_right (A : Type) :
    rcomp (del (A × Bool)) (fmap (mu A)) = rcomp (mu A) (del A) := by
  refine rel_ext ?_
  rintro ⟨⟨a, s1⟩, s2⟩ ⟨⟨b, t1⟩, t2⟩
  first
    | (simp [rcomp, fmap, mu, eta, eps, del]; done)
    | (simp [rcomp, fmap, mu, eta, eps, del]; aesop)
    | (simp [-existsAndEq, rcomp, fmap, mu, eta, eps, del]; aesop)
    | aesop (add norm simp [rcomp, fmap, mu, eta, eps, del])

def relF : CatFunctor relCat relCat where
  obj := fun (A : Type) => A × Bool
  map := fun {A B} (R : A → B → Prop) => fmap R
  map_id := fun A => fmap_id A
  map_comp := fun f g => fmap_comp f g

def relM : FrobeniusMonad relCat where
  F := relF
  η := fun (A : Type) => eta A
  η_nat := fun f => eta_nat f
  μ := fun (A : Type) => mu A
  μ_nat := fun f => mu_nat f
  μ_η_left := fun A => mu_eta_left A
  μ_η_right := fun A => mu_eta_right A
  μ_assoc := fun A => mu_assoc A
  ε := fun (A : Type) => eps A
  ε_nat := fun f => eps_nat f
  δ := fun (A : Type) => del A
  δ_nat := fun f => del_nat f
  δ_ε_left := fun A => del_eps_left A
  δ_ε_right := fun A => del_eps_right A
  δ_coassoc := fun A => del_coassoc A
  frob_left := fun A => frob_left A
  frob_right := fun A => frob_right A

def toAlg (C : SmallCat.{0}) (M : FrobeniusMonad C) : EndFrobeniusAlg C where
  carrier := M.F
  unit := ⟨M.η, fun f => M.η_nat f⟩
  mul := ⟨M.μ, fun f => M.μ_nat f⟩
  counit := ⟨M.ε, fun f => M.ε_nat f⟩
  comul := ⟨M.δ, fun f => M.δ_nat f⟩
  mul_unit_left := M.μ_η_left
  mul_unit_right := M.μ_η_right
  mul_assoc := M.μ_assoc
  comul_counit_left := M.δ_ε_left
  comul_counit_right := M.δ_ε_right
  comul_coassoc := M.δ_coassoc
  frob_left := M.frob_left
  frob_right := M.frob_right

def ofAlg (C : SmallCat.{0}) (A : EndFrobeniusAlg C) : FrobeniusMonad C where
  F := A.carrier
  η := A.unit.app
  η_nat := fun f => A.unit.nat f
  μ := A.mul.app
  μ_nat := fun f => A.mul.nat f
  μ_η_left := A.mul_unit_left
  μ_η_right := A.mul_unit_right
  μ_assoc := A.mul_assoc
  ε := A.counit.app
  ε_nat := fun f => A.counit.nat f
  δ := A.comul.app
  δ_nat := fun f => A.comul.nat f
  δ_ε_left := A.comul_counit_left
  δ_ε_right := A.comul_counit_right
  δ_coassoc := A.comul_coassoc
  frob_left := A.frob_left
  frob_right := A.frob_right

end OMA.MO97496

open OMA.S_mo_97496 OMA.MO97496 in
theorem OMA.solution : type_of% @OMA.S_mo_97496.main := by
  refine ⟨fun C D L R a1 a2 => ⟨frobOfAmbi C D L R a1 a2, rfl⟩, ?_, ?_, ?_⟩
  · exact ⟨relM, (((), false) : Unit × Bool), (((), true) : Unit × Bool),
      fun h => Bool.false_ne_true (congrArg Prod.snd h)⟩
  · exact fun C => ⟨⟨toAlg C, ofAlg C, fun M => rfl, fun A => rfl⟩⟩
  · intro W R hrefl hsymm htrans
    refine ⟨fun P w h => ⟨w, hrefl w, h⟩, ?_, fun P w h => h w (hrefl w),
      fun P w h v hwv u hvu => h u (htrans w v u hwv hvu), ?_, ?_⟩
    · rintro P w ⟨v, hwv, u, hvu, hu⟩
      exact ⟨u, htrans w v u hwv hvu, hu⟩
    · intro P Q
      constructor
      · intro h w hp v hwv
        exact h v ⟨w, hsymm w v hwv, hp⟩
      · rintro h w ⟨v, hwv, hp⟩
        exact h v hp w (hsymm w v hwv)
    · intro P Q w
      constructor
      · rintro ⟨v, hwv, hp, hq⟩
        exact ⟨⟨v, hwv, hp⟩, fun u hwu => hq u (htrans v w u (hsymm w v hwv) hwu)⟩
      · rintro ⟨⟨v, hwv, hp⟩, hq⟩
        exact ⟨v, hwv, hp, fun u hvu => hq u (htrans w v u hwv hvu)⟩
