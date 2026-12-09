import OMAStatements.S_mo_503708
import Mathlib

namespace OMA.MO503708

open OMA.S_mo_503708

deriving instance DecidableEq for D1Elem
deriving instance DecidableEq for L5Elem

theorem cast_inj' {α β : Type} (e : α = β) {a b : α} (h : (e ▸ a : β) = e ▸ b) : a = b := by
  subst e
  exact h

theorem cast_cast' {α β : Type} (e : α = β) (b : β) : (e ▸ (e.symm ▸ b : α) : β) = b := by
  subst e
  rfl

theorem cast_eq' {α β : Type} (e : α = β) (a : α) (b : β) (h : (e ▸ a : β) = b) :
    a = (e.symm ▸ b : α) := by
  subst e
  exact h

theorem part1 (S K : AlgCat) (U : ReductFunctor S K)
    (hfree : ∀ (X : Type), ∃ (F : K.Obj) (η : X → K.Carrier F), IsFreeIn K X F η ∧
      ∃ s : S.Obj, U.obj s = F) (A : K.Obj) :
    ∃ (s : S.Obj) (h : K.Hom (U.obj s) A), Function.Surjective (K.toFun h) := by
  obtain ⟨F, η, hF, s, hs⟩ := hfree (K.Carrier A)
  subst hs
  obtain ⟨h, hh, _⟩ := hF.univ A id
  exact ⟨s, h, fun a => ⟨η a, hh a⟩⟩

theorem part2 (S K : AlgCat) (U : ReductFunctor S K) (X : Type) (s : S.Obj) (η : X → S.Carrier s)
    (hK : IsFreeIn K X (U.obj s) (fun x => (U.carrierEq s).symm ▸ η x)) :
    IsFreeIn S X s η ↔
      ∀ (t : S.Obj) (h : K.Hom (U.obj s) (U.obj t)), ∃ h' : S.Hom s t, U.map h' = h := by
  constructor
  · intro hS t h
    obtain ⟨h', hh', _⟩ := hS.univ t
      (fun x => U.carrierEq t ▸ K.toFun h ((U.carrierEq s).symm ▸ η x))
    refine ⟨h', ?_⟩
    obtain ⟨k, _, hk⟩ := hK.univ (U.obj t) (fun x => K.toFun h ((U.carrierEq s).symm ▸ η x))
    have e1 : U.map h' = k := hk _ (fun x => by
      have h3 := U.map_toFun h' (η x)
      rw [hh' x] at h3
      exact cast_inj' (U.carrierEq t) h3)
    have e2 : h = k := hk _ (fun x => rfl)
    rw [e1, e2]
  · intro hall
    refine ⟨fun A f => ?_⟩
    obtain ⟨k, hk1, hk2⟩ := hK.univ (U.obj A) (fun x => (U.carrierEq A).symm ▸ f x)
    obtain ⟨h', hh'⟩ := hall A k
    refine ⟨h', ?_, ?_⟩
    · intro x
      have h3 := U.map_toFun h' (η x)
      rw [hh', hk1 x] at h3
      rw [← h3]
      exact cast_cast' (U.carrierEq A) (f x)
    · intro h'' hh''
      apply U.map_inj
      rw [hh']
      exact hk2 _ (fun x => by
        have h3 := U.map_toFun h'' (η x)
        rw [hh'' x] at h3
        exact cast_eq' (U.carrierEq A) _ _ h3)

/-! The three-element chain. -/

def leB1 : D1Elem → D1Elem → Bool
  | .bot, _ => true
  | _, .top => true
  | .gen, .gen => true
  | _, _ => false

def inf1 : D1Elem → D1Elem → D1Elem
  | .bot, _ => .bot
  | _, .bot => .bot
  | .top, y => y
  | x, .top => x
  | .gen, .gen => .gen

def sup1 : D1Elem → D1Elem → D1Elem
  | .top, _ => .top
  | _, .top => .top
  | .bot, y => y
  | x, .bot => x
  | .gen, .gen => .gen

def himp1 (x y : D1Elem) : D1Elem := if leB1 x y then D1Elem.top else y

def cohimp1 (x y : D1Elem) : D1Elem := if leB1 x y then D1Elem.bot else x

theorem le1_refl : ∀ x : D1Elem, leB1 x x = true := by
  intro x; cases x <;> rfl
theorem le1_trans : ∀ {x y z : D1Elem}, leB1 x y = true → leB1 y z = true → leB1 x z = true := by
  intro x y z; cases x <;> cases y <;> cases z <;> decide
theorem le1_antisymm : ∀ {x y : D1Elem}, leB1 x y = true → leB1 y x = true → x = y := by
  intro x y; cases x <;> cases y <;> decide
theorem le1_top : ∀ x : D1Elem, leB1 x D1Elem.top = true := by
  intro x; cases x <;> rfl
theorem bot_le1 : ∀ x : D1Elem, leB1 D1Elem.bot x = true := by
  intro x; cases x <;> rfl
theorem inf1_le_left : ∀ x y : D1Elem, leB1 (inf1 x y) x = true := by
  intro x y; cases x <;> cases y <;> rfl
theorem inf1_le_right : ∀ x y : D1Elem, leB1 (inf1 x y) y = true := by
  intro x y; cases x <;> cases y <;> rfl
theorem le1_inf : ∀ {x y z : D1Elem}, leB1 x y = true → leB1 x z = true →
    leB1 x (inf1 y z) = true := by
  intro x y z; cases x <;> cases y <;> cases z <;> decide
theorem le1_sup_left : ∀ x y : D1Elem, leB1 x (sup1 x y) = true := by
  intro x y; cases x <;> cases y <;> rfl
theorem le1_sup_right : ∀ x y : D1Elem, leB1 y (sup1 x y) = true := by
  intro x y; cases x <;> cases y <;> rfl
theorem sup1_le : ∀ {x y z : D1Elem}, leB1 x z = true → leB1 y z = true →
    leB1 (sup1 x y) z = true := by
  intro x y z; cases x <;> cases y <;> cases z <;> decide
theorem inf1_sup : ∀ a b c : D1Elem, inf1 a (sup1 b c) = sup1 (inf1 a b) (inf1 a c) := by
  intro a b c; cases a <;> cases b <;> cases c <;> rfl
theorem le1_himp_iff : ∀ {a b c : D1Elem},
    leB1 a (himp1 b c) = true ↔ leB1 (inf1 a b) c = true := by
  intro a b c; cases a <;> cases b <;> cases c <;> decide
theorem cohimp1_le_iff : ∀ {a b c : D1Elem},
    leB1 (cohimp1 a b) c = true ↔ leB1 a (sup1 b c) = true := by
  intro a b c; cases a <;> cases b <;> cases c <;> decide

def H1 : BiHeyting where
  Carrier := D1Elem
  le := fun x y => leB1 x y = true
  le_refl := le1_refl
  le_trans := le1_trans
  le_antisymm := le1_antisymm
  top := D1Elem.top
  le_top := le1_top
  bot := D1Elem.bot
  bot_le := bot_le1
  inf := inf1
  inf_le_left := inf1_le_left
  inf_le_right := inf1_le_right
  le_inf := le1_inf
  sup := sup1
  le_sup_left := le1_sup_left
  le_sup_right := le1_sup_right
  sup_le := sup1_le
  inf_sup := inf1_sup
  himp := himp1
  le_himp_iff := le1_himp_iff
  cohimp := cohimp1
  cohimp_le_iff := cohimp1_le_iff

/-! The five-element lattice. -/

def leB5 : L5Elem → L5Elem → Bool
  | .bot, _ => true
  | _, .top => true
  | .a, .a => true
  | .a, .c => true
  | .b, .b => true
  | .b, .c => true
  | .c, .c => true
  | _, _ => false

def inf5 : L5Elem → L5Elem → L5Elem
  | .top, y => y
  | x, .top => x
  | .bot, _ => .bot
  | _, .bot => .bot
  | .c, y => y
  | x, .c => x
  | .a, .a => .a
  | .b, .b => .b
  | .a, .b => .bot
  | .b, .a => .bot

def sup5 : L5Elem → L5Elem → L5Elem
  | .bot, y => y
  | x, .bot => x
  | .top, _ => .top
  | _, .top => .top
  | .c, _ => .c
  | _, .c => .c
  | .a, .a => .a
  | .b, .b => .b
  | .a, .b => .c
  | .b, .a => .c

def all5 : List L5Elem := [L5Elem.bot, L5Elem.a, L5Elem.b, L5Elem.c, L5Elem.top]

def himp5 (x y : L5Elem) : L5Elem :=
  (all5.filter (fun z => leB5 (inf5 z x) y)).foldl sup5 L5Elem.bot

def cohimp5 (x y : L5Elem) : L5Elem :=
  (all5.filter (fun z => leB5 x (sup5 y z))).foldl inf5 L5Elem.top

theorem le5_refl : ∀ x : L5Elem, leB5 x x = true := by
  intro x; cases x <;> rfl
theorem le5_trans : ∀ {x y z : L5Elem}, leB5 x y = true → leB5 y z = true → leB5 x z = true := by
  intro x y z; cases x <;> cases y <;> cases z <;> decide
theorem le5_antisymm : ∀ {x y : L5Elem}, leB5 x y = true → leB5 y x = true → x = y := by
  intro x y; cases x <;> cases y <;> decide
theorem le5_top : ∀ x : L5Elem, leB5 x L5Elem.top = true := by
  intro x; cases x <;> rfl
theorem bot_le5 : ∀ x : L5Elem, leB5 L5Elem.bot x = true := by
  intro x; cases x <;> rfl
theorem inf5_le_left : ∀ x y : L5Elem, leB5 (inf5 x y) x = true := by
  intro x y; cases x <;> cases y <;> rfl
theorem inf5_le_right : ∀ x y : L5Elem, leB5 (inf5 x y) y = true := by
  intro x y; cases x <;> cases y <;> rfl
theorem le5_inf : ∀ {x y z : L5Elem}, leB5 x y = true → leB5 x z = true →
    leB5 x (inf5 y z) = true := by
  intro x y z; cases x <;> cases y <;> cases z <;> decide
theorem le5_sup_left : ∀ x y : L5Elem, leB5 x (sup5 x y) = true := by
  intro x y; cases x <;> cases y <;> rfl
theorem le5_sup_right : ∀ x y : L5Elem, leB5 y (sup5 x y) = true := by
  intro x y; cases x <;> cases y <;> rfl
theorem sup5_le : ∀ {x y z : L5Elem}, leB5 x z = true → leB5 y z = true →
    leB5 (sup5 x y) z = true := by
  intro x y z; cases x <;> cases y <;> cases z <;> decide
theorem inf5_sup : ∀ a b c : L5Elem, inf5 a (sup5 b c) = sup5 (inf5 a b) (inf5 a c) := by
  intro a b c; cases a <;> cases b <;> cases c <;> rfl
theorem le5_himp_iff : ∀ {a b c : L5Elem},
    leB5 a (himp5 b c) = true ↔ leB5 (inf5 a b) c = true := by
  intro a b c; cases a <;> cases b <;> cases c <;> decide
theorem cohimp5_le_iff : ∀ {a b c : L5Elem},
    leB5 (cohimp5 a b) c = true ↔ leB5 a (sup5 b c) = true := by
  intro a b c; cases a <;> cases b <;> cases c <;> decide

def H5 : BiHeyting where
  Carrier := L5Elem
  le := fun x y => leB5 x y = true
  le_refl := le5_refl
  le_trans := le5_trans
  le_antisymm := le5_antisymm
  top := L5Elem.top
  le_top := le5_top
  bot := L5Elem.bot
  bot_le := bot_le5
  inf := inf5
  inf_le_left := inf5_le_left
  inf_le_right := inf5_le_right
  le_inf := le5_inf
  sup := sup5
  le_sup_left := le5_sup_left
  le_sup_right := le5_sup_right
  sup_le := sup5_le
  inf_sup := inf5_sup
  himp := himp5
  le_himp_iff := le5_himp_iff
  cohimp := cohimp5
  cohimp_le_iff := cohimp5_le_iff

/-! Lattice facts in an arbitrary bounded distributive lattice. -/

theorem b_inf_self (L : BDL) (y : L.Carrier) : L.inf y y = y :=
  L.le_antisymm (L.inf_le_left y y) (L.le_inf (L.le_refl y) (L.le_refl y))
theorem b_inf_bot_left (L : BDL) (y : L.Carrier) : L.inf L.bot y = L.bot :=
  L.le_antisymm (L.inf_le_left _ _) (L.bot_le _)
theorem b_inf_bot_right (L : BDL) (y : L.Carrier) : L.inf y L.bot = L.bot :=
  L.le_antisymm (L.inf_le_right _ _) (L.bot_le _)
theorem b_inf_top_left (L : BDL) (y : L.Carrier) : L.inf L.top y = y :=
  L.le_antisymm (L.inf_le_right _ _) (L.le_inf (L.le_top y) (L.le_refl y))
theorem b_inf_top_right (L : BDL) (y : L.Carrier) : L.inf y L.top = y :=
  L.le_antisymm (L.inf_le_left _ _) (L.le_inf (L.le_refl y) (L.le_top y))
theorem b_sup_self (L : BDL) (y : L.Carrier) : L.sup y y = y :=
  L.le_antisymm (L.sup_le (L.le_refl y) (L.le_refl y)) (L.le_sup_left y y)
theorem b_sup_bot_left (L : BDL) (y : L.Carrier) : L.sup L.bot y = y :=
  L.le_antisymm (L.sup_le (L.bot_le y) (L.le_refl y)) (L.le_sup_right _ _)
theorem b_sup_bot_right (L : BDL) (y : L.Carrier) : L.sup y L.bot = y :=
  L.le_antisymm (L.sup_le (L.le_refl y) (L.bot_le y)) (L.le_sup_left _ _)
theorem b_sup_top_left (L : BDL) (y : L.Carrier) : L.sup L.top y = L.top :=
  L.le_antisymm (L.le_top _) (L.le_sup_left _ _)
theorem b_sup_top_right (L : BDL) (y : L.Carrier) : L.sup y L.top = L.top :=
  L.le_antisymm (L.le_top _) (L.le_sup_right _ _)

def lift1 (L : BDL) (x : L.Carrier) : D1Elem → L.Carrier
  | .bot => L.bot
  | .gen => x
  | .top => L.top

theorem free1 (L : BDL) (x : L.Carrier) :
    ∃! h : BDLHom H1.toBDL L, h.toFun D1Elem.gen = x := by
  refine ⟨⟨lift1 L x, rfl, rfl, ?_, ?_⟩, rfl, ?_⟩
  · intro a b
    cases a <;> cases b <;>
      first
        | exact (b_inf_self L _).symm
        | exact (b_inf_bot_left L _).symm
        | exact (b_inf_bot_right L _).symm
        | exact (b_inf_top_left L _).symm
        | exact (b_inf_top_right L _).symm
  · intro a b
    cases a <;> cases b <;>
      first
        | exact (b_sup_self L _).symm
        | exact (b_sup_bot_left L _).symm
        | exact (b_sup_bot_right L _).symm
        | exact (b_sup_top_left L _).symm
        | exact (b_sup_top_right L _).symm
  · intro h hh
    obtain ⟨f, ht, hb, hi, hs⟩ := h
    have e : f = lift1 L x := by
      funext z
      cases z
      · exact hb
      · exact hh
      · exact ht
    subst e
    rfl

theorem partb : ∀ z : H1.Carrier, H1.sup (H1.neg z) (H1.neg (H1.neg z)) = H1.top := by
  intro z
  cases z <;> rfl

theorem partc : H5.sup (H5.neg L5Elem.a) (H5.neg (H5.neg L5Elem.a)) ≠ H5.top := by
  show sup5 (himp5 L5Elem.a L5Elem.bot) (himp5 (himp5 L5Elem.a L5Elem.bot) L5Elem.bot) ≠ L5Elem.top
  decide

theorem partd : ¬ ∃ h : BiHeytingHom H1 H5, h.toFun D1Elem.gen = L5Elem.a := by
  rintro ⟨h, hg⟩
  have hneg : ∀ z : H1.Carrier, h.toFun (H1.neg z) = H5.neg (h.toFun z) := fun z => by
    show h.toFun (H1.himp z H1.bot) = H5.himp (h.toFun z) H5.bot
    rw [h.map_himp, h.map_bot]
  have e := h.map_sup (H1.neg D1Elem.gen) (H1.neg (H1.neg D1Elem.gen))
  have e2 : H1.sup (H1.neg D1Elem.gen) (H1.neg (H1.neg D1Elem.gen)) = H1.top := partb D1Elem.gen
  have e3 : h.toFun (H1.neg D1Elem.gen) = H5.neg L5Elem.a :=
    (hneg D1Elem.gen).trans (congrArg H5.neg hg)
  have e4 : h.toFun (H1.neg (H1.neg D1Elem.gen)) = H5.neg (H5.neg L5Elem.a) :=
    (hneg (H1.neg D1Elem.gen)).trans (congrArg H5.neg e3)
  have e5 : H5.top = H5.sup (H5.neg L5Elem.a) (H5.neg (H5.neg L5Elem.a)) :=
    calc H5.top = h.toFun H1.top := h.map_top.symm
      _ = h.toFun (H1.sup (H1.neg D1Elem.gen) (H1.neg (H1.neg D1Elem.gen))) :=
          congrArg h.toFun e2.symm
      _ = H5.sup (h.toFun (H1.neg D1Elem.gen)) (h.toFun (H1.neg (H1.neg D1Elem.gen))) := e
      _ = H5.sup (H5.neg L5Elem.a) (H5.neg (H5.neg L5Elem.a)) := congrArg₂ H5.sup e3 e4
  exact partc e5.symm

theorem part4 (P : CompleteSupPoset) :
    ∃ (sInf : (P.Carrier → Prop) → P.Carrier),
      (∀ S x, S x → P.le (sInf S) x) ∧
      (∀ S z, (∀ x, S x → P.le z x) → P.le z (sInf S)) :=
  ⟨fun S => P.sSup (fun y => ∀ x, S x → P.le y x),
    fun S x hx => P.sSup_le (fun y hy => hy x hx),
    fun S z hz => P.le_sSup hz⟩

end OMA.MO503708

open OMA.S_mo_503708 OMA.MO503708 in
theorem OMA.solution : type_of% @OMA.S_mo_503708.main := by
  exact ⟨part1, part2,
    ⟨H1, H5, rfl, rfl, D1Elem.gen, L5Elem.a, free1, partb, partc, partd⟩, part4⟩
