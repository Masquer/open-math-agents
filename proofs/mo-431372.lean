import OMAStatements.S_mo_431372
import Mathlib

namespace OMA.MO431372

open OMA.S_mo_431372

open OMA.S_mo_431372

theorem lc_iff.{u} (M : SetStruct.{u}) (x : M.Dom) :
    LeastClass M x ↔ IsSet M x ∧ ∀ y, M.mem y x → LeastClass M y := by
  constructor
  · intro h
    cases h with
    | intro _ h1 h2 => exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact LeastClass.intro x h1 h2

theorem lc_ind.{u} (M : SetStruct.{u}) (C : M.Dom → Prop)
    (hC : ∀ x, IsSet M x → (∀ y, M.mem y x → C y) → C x) : ∀ x, LeastClass M x → C x := by
  intro x hx
  induction hx with
  | intro x h1 _ ih => exact hC x h1 ih

theorem bisim_refl.{u} (M : SetStruct.{u}) (x : M.Dom) : Bisim M x x :=
  ⟨Eq, fun _ _ h => h ▸ ⟨fun u hu => ⟨u, hu, rfl⟩, fun v hv => ⟨v, hv, rfl⟩⟩, rfl⟩

theorem bisim_symm.{u} {M : SetStruct.{u}} {a b : M.Dom} (h : Bisim M a b) : Bisim M b a := by
  obtain ⟨R, hR, hab⟩ := h
  exact ⟨fun p q => R q p, fun p q hpq => ⟨(hR q p hpq).2, (hR q p hpq).1⟩, hab⟩

theorem bisim_trans.{u} {M : SetStruct.{u}} {a b c : M.Dom} (h1 : Bisim M a b)
    (h2 : Bisim M b c) : Bisim M a c := by
  obtain ⟨R₁, hR₁, hab⟩ := h1
  obtain ⟨R₂, hR₂, hbc⟩ := h2
  refine ⟨fun p r => ∃ q, R₁ p q ∧ R₂ q r, ?_, b, hab, hbc⟩
  rintro p r ⟨q, hpq, hqr⟩
  refine ⟨fun u hu => ?_, fun w hw => ?_⟩
  · obtain ⟨v, hv, huv⟩ := (hR₁ p q hpq).1 u hu
    obtain ⟨w, hw, hvw⟩ := (hR₂ q r hqr).1 v hv
    exact ⟨w, hw, v, huv, hvw⟩
  · obtain ⟨v, hv, hvw⟩ := (hR₂ q r hqr).2 w hw
    obtain ⟨u, hu, huv⟩ := (hR₁ p q hpq).2 v hv
    exact ⟨u, hu, v, huv, hvw⟩

theorem bisim_fwd.{u} {M : SetStruct.{u}} {a b : M.Dom} (h : Bisim M a b) (u : M.Dom)
    (hu : M.mem u a) : ∃ v, M.mem v b ∧ Bisim M u v := by
  obtain ⟨R, hR, hab⟩ := h
  obtain ⟨v, hv, huv⟩ := (hR a b hab).1 u hu
  exact ⟨v, hv, R, hR, huv⟩

theorem bisim_bwd.{u} {M : SetStruct.{u}} {a b : M.Dom} (h : Bisim M a b) (v : M.Dom)
    (hv : M.mem v b) : ∃ u, M.mem u a ∧ Bisim M u v := by
  obtain ⟨R, hR, hab⟩ := h
  obtain ⟨u, hu, huv⟩ := (hR a b hab).2 v hv
  exact ⟨u, hu, R, hR, huv⟩

theorem sq_mem.{u} (M : SetStruct.{u}) (x y : SubI M) :
    (ScottQuot M).mem (Quotient.mk (bisimSetoid M) x) (Quotient.mk (bisimSetoid M) y) ↔
      ∃ u : M.Dom, M.mem u y.1 ∧ Bisim M u x.1 := Iff.rfl

theorem sq_sound.{u} (M : SetStruct.{u}) (x y : SubI M) (h : Bisim M x.1 y.1) :
    (Quotient.mk (bisimSetoid M) x : (ScottQuot M).Dom) = Quotient.mk (bisimSetoid M) y :=
  Quotient.sound h

theorem sq_exact.{u} (M : SetStruct.{u}) (x y : SubI M)
    (h : (Quotient.mk (bisimSetoid M) x : (ScottQuot M).Dom) = Quotient.mk (bisimSetoid M) y) :
    Bisim M x.1 y.1 :=
  Quotient.exact h

theorem sq_ext.{u} (M : SetStruct.{u}) (a b : (ScottQuot M).Dom)
    (h : Coext (ScottQuot M) a b) : a = b := by
  revert h
  refine Quotient.inductionOn₂ a b ?_
  intro x y h
  apply sq_sound
  have hx := (lc_iff M x.1).1 x.2
  have hy := (lc_iff M y.1).1 y.2
  refine ⟨fun p q => Bisim M p q ∨ (p = x.1 ∧ q = y.1), ?_, Or.inr ⟨rfl, rfl⟩⟩
  rintro p q (hpq | ⟨rfl, rfl⟩)
  · refine ⟨fun u hu => ?_, fun v hv => ?_⟩
    · obtain ⟨v, hv, huv⟩ := bisim_fwd hpq u hu
      exact ⟨v, hv, Or.inl huv⟩
    · obtain ⟨u, hu, huv⟩ := bisim_bwd hpq v hv
      exact ⟨u, hu, Or.inl huv⟩
  · refine ⟨fun u hu => ?_, fun v hv => ?_⟩
    · have h1 : (ScottQuot M).mem (Quotient.mk (bisimSetoid M) ⟨u, hx.2 u hu⟩)
          (Quotient.mk (bisimSetoid M) x) := ⟨u, hu, bisim_refl M u⟩
      obtain ⟨v, hv, hvu⟩ := (sq_mem M _ _).1 ((h _).1 h1)
      exact ⟨v, hv, Or.inl (bisim_symm hvu)⟩
    · have h1 : (ScottQuot M).mem (Quotient.mk (bisimSetoid M) ⟨v, hy.2 v hv⟩)
          (Quotient.mk (bisimSetoid M) y) := ⟨v, hv, bisim_refl M v⟩
      obtain ⟨u, hu, huv⟩ := (sq_mem M _ _).1 ((h _).2 h1)
      exact ⟨u, hu, Or.inl huv⟩

theorem sq_wf.{u} (M : SetStruct.{u}) : WellFounded (ScottQuot M).mem := by
  have key : ∀ x : M.Dom, LeastClass M x → ∀ h : LeastClass M x,
      Acc (ScottQuot M).mem (Quotient.mk (bisimSetoid M) ⟨x, h⟩) := by
    intro x hx
    induction hx with
    | intro x _ h2 ih =>
      intro h
      constructor
      intro z
      refine Quotient.inductionOn z ?_
      rintro ⟨z, hz⟩ hmem
      obtain ⟨u, hu, huz⟩ := (sq_mem M _ _).1 hmem
      have e : (Quotient.mk (bisimSetoid M) ⟨z, hz⟩ : (ScottQuot M).Dom) =
          Quotient.mk (bisimSetoid M) ⟨u, h2 u hu⟩ := sq_sound M _ _ (bisim_symm huz)
      rw [e]
      exact ih u hu _
  constructor
  intro a
  refine Quotient.inductionOn a ?_
  rintro ⟨x, hx⟩
  exact key x hx hx

theorem holds_and.{u} (M : SetStruct.{u}) (φ ψ : Formula) (ρ : Nat → M.Dom) :
    Holds M (.and φ ψ) ρ ↔ Holds M φ ρ ∧ Holds M ψ ρ := by
  show ¬ (Holds M φ ρ → ¬ Holds M ψ ρ) ↔ _
  rw [Classical.not_imp, Classical.not_not]

theorem holds_or.{u} (M : SetStruct.{u}) (φ ψ : Formula) (ρ : Nat → M.Dom) :
    Holds M (.or φ ψ) ρ ↔ Holds M φ ρ ∨ Holds M ψ ρ := by
  show (¬ Holds M φ ρ → Holds M ψ ρ) ↔ _
  exact or_iff_not_imp_left.symm

theorem holds_neg.{u} (M : SetStruct.{u}) (φ : Formula) (ρ : Nat → M.Dom) :
    Holds M (.neg φ) ρ ↔ ¬ Holds M φ ρ := Iff.rfl

theorem holds_ex.{u} (M : SetStruct.{u}) (φ : Formula) (ρ : Nat → M.Dom) :
    Holds M (.ex φ) ρ ↔ ∃ x, Holds M φ (consEnv x ρ) := by
  show ¬ (∀ x, ¬ Holds M φ (consEnv x ρ)) ↔ _
  exact not_forall_not

theorem holds_iff.{u} (M : SetStruct.{u}) (φ ψ : Formula) (ρ : Nat → M.Dom) :
    Holds M (.iff φ ψ) ρ ↔ (Holds M φ ρ ↔ Holds M ψ ρ) := by
  show Holds M (.and (.imp φ ψ) (.imp ψ φ)) ρ ↔ _
  rw [holds_and]
  exact iff_def.symm

def IsEmp.{u} (M : SetStruct.{u}) (x : M.Dom) : Prop := ∀ z, ¬ M.mem z x

def IsPow.{u} (M : SetStruct.{u}) (p a : M.Dom) : Prop := ∀ x, M.mem x p ↔ Subset M x a

def BC.{u} (M : SetStruct.{u}) (c : M.Dom) : Prop :=
  ∀ w, M.mem w c → IsEmp M w ∨ ∃ w', M.mem w' c ∧ IsPow M w w'

def Wst.{u} (M : SetStruct.{u}) (y : M.Dom) : Prop := ∃ c, BC M c ∧ M.mem y c

def fmBC (c : Nat) : Formula :=
  .all (.imp (.mem 0 (c + 1))
    (.or (fmEmpty 0) (.ex (.and (.mem 0 (c + 2)) (fmPowerSet 1 0)))))

def fmW (i : Nat) : Formula := .ex (.and (fmBC 0) (.mem (i + 1) 0))

def fmTag : Formula :=
  .and (fmW 0) (.and (.mem 1 0) (.all (.imp (fmW 0) (.imp (.mem 2 0) (fmSubset 1 0)))))

def pairFm : Formula :=
  .or (.and (fmEmpty 1) (.eq 0 2)) (.and (.neg (fmEmpty 1)) (.eq 0 3))

theorem holds_fmSubset.{u} (M : SetStruct.{u}) (a b : Nat) (ρ : Nat → M.Dom) :
    Holds M (fmSubset a b) ρ ↔ Subset M (ρ a) (ρ b) := Iff.rfl

theorem holds_fmEmpty.{u} (M : SetStruct.{u}) (e : Nat) (ρ : Nat → M.Dom) :
    Holds M (fmEmpty e) ρ ↔ IsEmp M (ρ e) := Iff.rfl

theorem holds_fmPowerSet.{u} (M : SetStruct.{u}) (p a : Nat) (ρ : Nat → M.Dom) :
    Holds M (fmPowerSet p a) ρ ↔ IsPow M (ρ p) (ρ a) := by
  unfold fmPowerSet IsPow
  simp only [Holds, holds_iff, holds_fmSubset, consEnv]

theorem holds_fmBC.{u} (M : SetStruct.{u}) (c : Nat) (ρ : Nat → M.Dom) :
    Holds M (fmBC c) ρ ↔ BC M (ρ c) := by
  unfold fmBC BC
  simp only [Holds, holds_or, holds_ex, holds_and, holds_fmEmpty, holds_fmPowerSet, consEnv]

theorem holds_fmW.{u} (M : SetStruct.{u}) (i : Nat) (ρ : Nat → M.Dom) :
    Holds M (fmW i) ρ ↔ Wst M (ρ i) := by
  unfold fmW Wst
  simp only [Holds, holds_ex, holds_and, holds_fmBC, consEnv]

theorem holds_fmTag.{u} (M : SetStruct.{u}) (ρ : Nat → M.Dom) (x y : M.Dom) :
    Holds M fmTag (consEnv y (consEnv x ρ)) ↔
      Wst M y ∧ M.mem x y ∧ ∀ y', Wst M y' → M.mem x y' → Subset M y y' := by
  unfold fmTag
  simp only [Holds, holds_and, holds_fmW, holds_fmSubset, consEnv]

theorem holds_pairFm.{u} (M : SetStruct.{u}) (ρ : Nat → M.Dom) (x y : M.Dom) :
    Holds M pairFm (consEnv y (consEnv x ρ)) ↔
      (IsEmp M x ∧ y = ρ 0) ∨ (¬ IsEmp M x ∧ y = ρ 1) := by
  unfold pairFm
  simp only [Holds, holds_or, holds_and, holds_neg, holds_fmEmpty, consEnv]

theorem holds_regularity.{u} (M : SetStruct.{u}) (ρ : Nat → M.Dom) :
    Holds M axiomRegularity ρ ↔
      ∀ a : M.Dom, (∃ x, M.mem x a) → ∃ y, M.mem y a ∧ ∀ z, M.mem z y → ¬ M.mem z a := by
  unfold axiomRegularity
  simp only [Holds, holds_and, holds_ex, holds_neg, consEnv]

theorem sq_reg.{u} (M : SetStruct.{u}) (ρ : Nat → (ScottQuot M).Dom) :
    Holds (ScottQuot M) axiomRegularity ρ := by
  rw [holds_regularity]
  rintro a ⟨x, hx⟩
  obtain ⟨y, hy, hmin⟩ := (sq_wf M).has_min {z | (ScottQuot M).mem z a} ⟨x, hx⟩
  exact ⟨y, hy, fun z hzy hza => hmin z hza hzy⟩

theorem st_empty.{u} (M : SetStruct.{u}) (h : SatisfiesST M) :
    ∃ e : M.Dom, IsSet M e ∧ IsEmp M e := by
  obtain ⟨I, hI, _⟩ := h.strongInfinity
  obtain ⟨r, hr, hr2⟩ := h.extentReplacement .bot (fun _ => I) I hI
    (fun _ _ _ h1 _ => False.elim h1)
  refine ⟨r, hr, fun x hx => ?_⟩
  obtain ⟨_, _, hf⟩ := (hr2 x).1 hx
  exact hf

theorem st_pair.{u} (M : SetStruct.{u}) (h : SatisfiesST M) (a b : M.Dom) :
    ∃ p : M.Dom, IsSet M p ∧ ∀ x, M.mem x p ↔ x = a ∨ x = b := by
  obtain ⟨e, he, hee⟩ := st_empty M h
  obtain ⟨p1, hp1, hp1m⟩ := h.powerSet e he
  obtain ⟨p2, hp2, hp2m⟩ := h.powerSet p1 hp1
  have he1 : M.mem e p1 := (hp1m e).2 ⟨he, fun z hz => (hee z hz).elim⟩
  have he2 : M.mem e p2 := (hp2m e).2 ⟨he, fun z hz => (hee z hz).elim⟩
  have h12 : M.mem p1 p2 := (hp2m p1).2 ⟨hp1, fun z hz => hz⟩
  obtain ⟨r, hr, hrm⟩ := h.extentReplacement pairFm (consEnv a (consEnv b (fun _ => b))) p2 hp2
    (by
      intro x y z hy hz
      rw [holds_pairFm] at hy hz
      have hyz : y = z := by
        rcases hy with ⟨h1, e1⟩ | ⟨h1, e1⟩ <;> rcases hz with ⟨h2, e2⟩ | ⟨h2, e2⟩
        · exact e1.trans e2.symm
        · exact (h2 h1).elim
        · exact (h1 h2).elim
        · exact e1.trans e2.symm
      subst hyz
      exact fun _ => Iff.rfl)
  refine ⟨r, hr, fun x => ?_⟩
  rw [hrm x]
  constructor
  · rintro ⟨w, _, hw⟩
    rw [holds_pairFm] at hw
    rcases hw with ⟨_, e1⟩ | ⟨_, e1⟩
    · exact Or.inl e1
    · exact Or.inr e1
  · rintro (h1 | h1)
    · exact ⟨e, he2, (holds_pairFm M _ _ _).2 (Or.inl ⟨hee, h1⟩)⟩
    · exact ⟨p1, h12, (holds_pairFm M _ _ _).2 (Or.inr ⟨fun hc => hc e he1, h1⟩)⟩

theorem part2.{u} (M : SetStruct.{u}) (h : SatisfiesST M) :
    (∃ e : (ScottQuot M).Dom, ∀ x, ¬ (ScottQuot M).mem x e) ∧
    (∀ a b : (ScottQuot M).Dom, ∃ p, ∀ x, (ScottQuot M).mem x p ↔ x = a ∨ x = b) ∧
    (∀ a : (ScottQuot M).Dom, ∃ u, ∀ x, (ScottQuot M).mem x u ↔
      ∃ y, (ScottQuot M).mem x y ∧ (ScottQuot M).mem y a) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨e, he, hee⟩ := st_empty M h
    have hl : LeastClass M e := LeastClass.intro e he (fun y hy => (hee y hy).elim)
    refine ⟨Quotient.mk (bisimSetoid M) ⟨e, hl⟩, fun x => ?_⟩
    refine Quotient.inductionOn x ?_
    intro z hmem
    obtain ⟨u, hu, _⟩ := (sq_mem M _ _).1 hmem
    exact hee u hu
  · intro a b
    refine Quotient.inductionOn₂ a b ?_
    rintro ⟨x0, hx0⟩ ⟨y0, hy0⟩
    obtain ⟨p, hp, hpm⟩ := st_pair M h x0 y0
    have hl : LeastClass M p := LeastClass.intro p hp (fun y hy => by
      rcases (hpm y).1 hy with e1 | e1
      · rw [e1]; exact hx0
      · rw [e1]; exact hy0)
    refine ⟨Quotient.mk (bisimSetoid M) ⟨p, hl⟩, fun x => ?_⟩
    refine Quotient.inductionOn x ?_
    rintro ⟨z, hz⟩
    constructor
    · intro hmem
      obtain ⟨u, hu, huz⟩ := (sq_mem M _ _).1 hmem
      rcases (hpm u).1 hu with e1 | e1
      · rw [e1] at huz
        exact Or.inl (sq_sound M _ _ (bisim_symm huz))
      · rw [e1] at huz
        exact Or.inr (sq_sound M _ _ (bisim_symm huz))
    · rintro (hb | hb)
      · exact (sq_mem M _ _).2 ⟨x0, (hpm x0).2 (Or.inl rfl), bisim_symm (sq_exact M _ _ hb)⟩
      · exact (sq_mem M _ _).2 ⟨y0, (hpm y0).2 (Or.inr rfl), bisim_symm (sq_exact M _ _ hb)⟩
  · intro a
    refine Quotient.inductionOn a ?_
    rintro ⟨x0, hx0⟩
    have hx := (lc_iff M x0).1 hx0
    obtain ⟨u, hu, hum⟩ := h.infiniteUnion x0 hx.1
    have hl : LeastClass M u := LeastClass.intro u hu (fun y hy => by
      obtain ⟨w, hyw, hwx⟩ := (hum y).1 hy
      exact ((lc_iff M w).1 (hx.2 w hwx)).2 y hyw)
    refine ⟨Quotient.mk (bisimSetoid M) ⟨u, hl⟩, fun x => ?_⟩
    refine Quotient.inductionOn x ?_
    rintro ⟨z, hz⟩
    constructor
    · intro hmem
      obtain ⟨w, hw, hwz⟩ := (sq_mem M _ _).1 hmem
      obtain ⟨y, hwy, hyx⟩ := (hum w).1 hw
      exact ⟨Quotient.mk (bisimSetoid M) ⟨y, hx.2 y hyx⟩, (sq_mem M _ _).2 ⟨w, hwy, hwz⟩,
        (sq_mem M _ _).2 ⟨y, hyx, bisim_refl M y⟩⟩
    · rintro ⟨y, hzy, hya⟩
      revert hzy hya
      refine Quotient.inductionOn y ?_
      rintro ⟨y1, hy1⟩ hzy hya
      obtain ⟨w, hwy, hwz⟩ := (sq_mem M _ _).1 hzy
      obtain ⟨v, hvx, hvy⟩ := (sq_mem M _ _).1 hya
      obtain ⟨w', hw'v, hw'w⟩ := bisim_bwd hvy w hwy
      exact (sq_mem M _ _).2 ⟨w', (hum w').2 ⟨v, hw'v, hvx⟩, bisim_trans hw'w hwz⟩

theorem zf_isSet.{u} (M : SetStruct.{u}) (hZ : SatisfiesZF M) (x : M.Dom) : IsSet M x := by
  obtain ⟨p, hp⟩ := hZ.pairing x x
  exact ⟨p, (hp x).2 (Or.inl rfl)⟩

theorem bisim_eq.{u} (M : SetStruct.{u}) (hext : ∀ a b : M.Dom, Coext M a b → a = b)
    (hwf : WellFounded M.mem) : ∀ x y : M.Dom, Bisim M x y → x = y := by
  intro x
  refine hwf.induction (C := fun x => ∀ y, Bisim M x y → x = y) x ?_
  intro x ih y hxy
  apply hext
  intro z
  constructor
  · intro hz
    obtain ⟨v, hv, hzv⟩ := bisim_fwd hxy z hz
    have e := ih z hz v hzv
    rw [e]
    exact hv
  · intro hz
    obtain ⟨u, hu, huz⟩ := bisim_bwd hxy z hz
    have e := ih u hu z huz
    rw [← e]
    exact hu

theorem lc_all.{u} (M : SetStruct.{u}) (hwf : WellFounded M.mem) (hs : ∀ x, IsSet M x) :
    ∀ x : M.Dom, LeastClass M x := by
  intro x
  refine hwf.induction (C := fun x => LeastClass M x) x ?_
  intro x ih
  exact LeastClass.intro x (hs x) ih

def sqIso.{u} (M : SetStruct.{u}) (hext : ∀ a b : M.Dom, Coext M a b → a = b)
    (hwf : WellFounded M.mem) (hs : ∀ x, IsSet M x) : SetStructIso (ScottQuot M) M where
  toFun := Quotient.lift (fun x : SubI M => x.1) (fun a b hab => bisim_eq M hext hwf a.1 b.1 hab)
  invFun := fun x => Quotient.mk (bisimSetoid M) ⟨x, lc_all M hwf hs x⟩
  left_inv := fun q => Quotient.inductionOn q (fun _ => rfl)
  right_inv := fun _ => rfl
  map_mem := fun a b => Quotient.inductionOn₂ a b (fun x y =>
    ⟨fun hm => by
      obtain ⟨u, hu, hux⟩ := (sq_mem M _ _).1 hm
      have e := bisim_eq M hext hwf u x.1 hux
      rw [e] at hu
      exact hu,
     fun hm => (sq_mem M _ _).2 ⟨x.1, hm, bisim_refl M x.1⟩⟩)

theorem iso_holds.{u} {N M : SetStruct.{u}} (e : SetStructIso N M) :
    ∀ (φ : Formula) (ρ : Nat → N.Dom), Holds N φ ρ ↔ Holds M φ (fun n => e.toFun (ρ n)) := by
  intro φ
  induction φ with
  | eq i j =>
    intro ρ
    constructor
    · intro h
      exact congrArg e.toFun h
    · intro h
      have h' : e.toFun (ρ i) = e.toFun (ρ j) := h
      have h2 := congrArg e.invFun h'
      rw [e.left_inv, e.left_inv] at h2
      exact h2
  | mem i j =>
    intro ρ
    exact e.map_mem _ _
  | bot =>
    intro ρ
    exact Iff.rfl
  | imp φ ψ ih1 ih2 =>
    intro ρ
    exact imp_congr (ih1 ρ) (ih2 ρ)
  | all φ ih =>
    intro ρ
    have hcons : ∀ x : N.Dom, (fun n => e.toFun (consEnv x ρ n)) =
        consEnv (e.toFun x) (fun n => e.toFun (ρ n)) := by
      intro x
      funext n
      cases n <;> rfl
    constructor
    · intro h y
      have h2 := (ih (consEnv (e.invFun y) ρ)).1 (h (e.invFun y))
      rw [hcons, e.right_inv] at h2
      exact h2
    · intro h x
      refine (ih (consEnv x ρ)).2 ?_
      rw [hcons]
      exact h (e.toFun x)

theorem exists_V.{u} (M : SetStruct.{u}) (hZ : SatisfiesZF M) :
    ∃ V : ℕ → M.Dom, IsEmp M (V 0) ∧ ∀ n, IsPow M (V (n + 1)) (V n) := by
  obtain ⟨e, he⟩ := hZ.emptySet
  have hp : ∀ a : M.Dom, ∃ p : M.Dom, IsPow M p a := hZ.powerSet
  choose P hP using hp
  exact ⟨fun n => Nat.rec (motive := fun _ => M.Dom) e (fun _ v => P v) n, he, fun _ => hP _⟩

theorem exists_num.{u} (M : SetStruct.{u}) (om : M.Dom)
    (h0 : ∃ e : M.Dom, M.mem e om ∧ ∀ z : M.Dom, ¬ M.mem z e)
    (hs : ∀ x : M.Dom, M.mem x om →
      ∃ s : M.Dom, M.mem s om ∧ ∀ z : M.Dom, M.mem z s ↔ M.mem z x ∨ z = x) :
    ∃ N : ℕ → M.Dom, (∀ n, M.mem (N n) om) ∧ IsEmp M (N 0) ∧
      ∀ n z, M.mem z (N (n + 1)) ↔ M.mem z (N n) ∨ z = N n := by
  obtain ⟨e, he, hee⟩ := h0
  have hs' : ∀ x : {x : M.Dom // M.mem x om}, ∃ s : {x : M.Dom // M.mem x om},
      ∀ z, M.mem z s.1 ↔ M.mem z x.1 ∨ z = x.1 := by
    rintro ⟨x, hx⟩
    obtain ⟨s, hs1, hs2⟩ := hs x hx
    exact ⟨⟨s, hs1⟩, hs2⟩
  choose S hS using hs'
  exact ⟨fun n => (Nat.rec (motive := fun _ => {x : M.Dom // M.mem x om}) ⟨e, he⟩
      (fun _ v => S v) n).1,
    fun n => (Nat.rec (motive := fun _ => {x : M.Dom // M.mem x om}) ⟨e, he⟩
      (fun _ v => S v) n).2, hee, fun _ z => hS _ z⟩

theorem V_step.{u} (M : SetStruct.{u}) (V : ℕ → M.Dom) (hV0 : IsEmp M (V 0))
    (hVs : ∀ n, IsPow M (V (n + 1)) (V n)) : ∀ n, Subset M (V n) (V (n + 1)) := by
  intro n
  induction n with
  | zero =>
    intro z hz
    exact (hV0 z hz).elim
  | succ n ih =>
    intro z hz
    exact (hVs (n + 1) z).2 (fun w hw => ih w ((hVs n z).1 hz w hw))

theorem V_mono.{u} (M : SetStruct.{u}) (V : ℕ → M.Dom) (hV0 : IsEmp M (V 0))
    (hVs : ∀ n, IsPow M (V (n + 1)) (V n)) : ∀ n m, n ≤ m → Subset M (V n) (V m) := by
  intro n m h
  induction h with
  | refl => exact fun z hz => hz
  | step _ ih => exact fun z hz => V_step M V hV0 hVs _ z (ih z hz)

theorem N_sub.{u} (M : SetStruct.{u}) (V N : ℕ → M.Dom) (hV0 : IsEmp M (V 0))
    (hVs : ∀ n, IsPow M (V (n + 1)) (V n)) (hN0 : IsEmp M (N 0))
    (hNs : ∀ n z, M.mem z (N (n + 1)) ↔ M.mem z (N n) ∨ z = N n) :
    ∀ n, Subset M (N n) (V n) := by
  intro n
  induction n with
  | zero =>
    intro z hz
    exact (hN0 z hz).elim
  | succ n ih =>
    intro z hz
    rcases (hNs n z).1 hz with h1 | h1
    · exact V_step M V hV0 hVs n z (ih z h1)
    · rw [h1]
      exact (hVs n _).2 ih

theorem N_notin.{u} (M : SetStruct.{u}) (V N : ℕ → M.Dom) (hV0 : IsEmp M (V 0))
    (hVs : ∀ n, IsPow M (V (n + 1)) (V n))
    (hNs : ∀ n z, M.mem z (N (n + 1)) ↔ M.mem z (N n) ∨ z = N n) :
    ∀ n, ¬ M.mem (N n) (V n) := by
  intro n
  induction n with
  | zero => exact hV0 _
  | succ n ih =>
    intro h
    exact ih ((hVs n _).1 h (N n) ((hNs n (N n)).2 (Or.inr rfl)))

theorem N_least.{u} (M : SetStruct.{u}) (V N : ℕ → M.Dom) (hV0 : IsEmp M (V 0))
    (hVs : ∀ n, IsPow M (V (n + 1)) (V n))
    (hNs : ∀ n z, M.mem z (N (n + 1)) ↔ M.mem z (N n) ∨ z = N n) :
    ∀ n m, M.mem (N n) (V m) → Subset M (V (n + 1)) (V m) := by
  intro n m h
  rcases Nat.lt_or_ge n m with hlt | hge
  · exact V_mono M V hV0 hVs (n + 1) m hlt
  · exact (N_notin M V N hV0 hVs hNs n (V_mono M V hV0 hVs m n hge _ h)).elim

theorem zf_adjoin.{u} (M : SetStruct.{u}) (hZ : SatisfiesZF M) (c y : M.Dom) :
    ∃ c' : M.Dom, ∀ z, M.mem z c' ↔ M.mem z c ∨ z = y := by
  obtain ⟨s, hs⟩ := hZ.pairing y y
  obtain ⟨t, ht⟩ := hZ.pairing c s
  obtain ⟨u, hu⟩ := hZ.union t
  refine ⟨u, fun z => ?_⟩
  rw [hu z]
  constructor
  · rintro ⟨w, hzw, hwt⟩
    rcases (ht w).1 hwt with e1 | e1
    · rw [e1] at hzw
      exact Or.inl hzw
    · rw [e1] at hzw
      exact Or.inr (((hs z).1 hzw).elim id id)
  · rintro (h1 | h1)
    · exact ⟨c, h1, (ht c).2 (Or.inl rfl)⟩
    · exact ⟨s, (hs z).2 (Or.inl h1), (ht s).2 (Or.inr rfl)⟩

theorem Wst_V.{u} (M : SetStruct.{u}) (hZ : SatisfiesZF M) (V : ℕ → M.Dom)
    (hV0 : IsEmp M (V 0)) (hVs : ∀ n, IsPow M (V (n + 1)) (V n)) : ∀ n, Wst M (V n) := by
  intro n
  induction n with
  | zero =>
    obtain ⟨c, hc⟩ := hZ.pairing (V 0) (V 0)
    refine ⟨c, fun w hw => Or.inl ?_, (hc _).2 (Or.inl rfl)⟩
    rcases (hc w).1 hw with e1 | e1 <;> rw [e1] <;> exact hV0
  | succ n ih =>
    obtain ⟨c, hc, hn⟩ := ih
    obtain ⟨c', hc'⟩ := zf_adjoin M hZ c (V (n + 1))
    refine ⟨c', fun w hw => ?_, (hc' _).2 (Or.inr rfl)⟩
    rcases (hc' w).1 hw with h1 | h1
    · rcases hc w h1 with h2 | ⟨w', hw', hp⟩
      · exact Or.inl h2
      · exact Or.inr ⟨w', (hc' w').2 (Or.inl hw'), hp⟩
    · rw [h1]
      exact Or.inr ⟨V n, (hc' _).2 (Or.inl hn), hVs n⟩

theorem Wst_inv.{u} (M : SetStruct.{u}) (hZ : SatisfiesZF M) (hwf : WellFounded M.mem)
    (V : ℕ → M.Dom) (hV0 : IsEmp M (V 0)) (hVs : ∀ n, IsPow M (V (n + 1)) (V n)) :
    ∀ y, Wst M y → ∃ n, y = V n := by
  intro y
  refine hwf.induction (C := fun y => Wst M y → ∃ n, y = V n) y ?_
  rintro y ih ⟨c, hc, hyc⟩
  rcases hc y hyc with h1 | ⟨w', hw', hp⟩
  · exact ⟨0, hZ.extensionality _ _
      (fun z => ⟨fun hz => (h1 z hz).elim, fun hz => (hV0 z hz).elim⟩)⟩
  · obtain ⟨n, hn⟩ := ih w' ((hp w').2 (fun z hz => hz)) ⟨c, hc, hw'⟩
    rw [hn] at hp
    exact ⟨n + 1, hZ.extensionality _ _
      (fun z => ⟨fun hz => (hVs n z).2 ((hp z).1 hz), fun hz => (hp z).2 ((hVs n z).1 hz)⟩)⟩

theorem zf_strongInf.{u} (M : SetStruct.{u}) (hZ : SatisfiesZF M) (hwf : WellFounded M.mem) :
    ∃ I : M.Dom, IsSet M I ∧
      ∀ x : M.Dom, M.mem x I ↔
        ∀ v : M.Dom, IsSet M v →
          (∀ w : M.Dom, IsSet M w → (∀ u : M.Dom, ¬ M.mem u w) → M.mem w v) →
          (∀ w u : M.Dom, IsSet M w → IsSet M u → M.mem w v →
            (∀ y : M.Dom, M.mem y u ↔ IsSet M y ∧ Subset M y w) → M.mem u v) →
          M.mem x v := by
  obtain ⟨V, hV0, hVs⟩ := exists_V M hZ
  obtain ⟨om, h0, hs⟩ := hZ.infinity
  obtain ⟨N, hNom, hN0, hNs⟩ := exists_num M om h0 hs
  have hW : ∀ y, Wst M y ↔ ∃ n, y = V n := fun y =>
    ⟨Wst_inv M hZ hwf V hV0 hVs y, fun ⟨n, hn⟩ => hn ▸ Wst_V M hZ V hV0 hVs n⟩
  obtain ⟨r, hr⟩ := hZ.replacement fmTag (fun _ => om) om (by
    intro x y z hy hz
    rw [holds_fmTag] at hy hz
    apply hZ.extensionality
    intro w
    exact ⟨fun hw => hy.2.2 z hz.1 hz.2.1 w hw, fun hw => hz.2.2 y hy.1 hy.2.1 w hw⟩)
  obtain ⟨I, hI⟩ := zf_adjoin M hZ r (V 0)
  have hIW : ∀ y, M.mem y I ↔ ∃ n, y = V n := by
    intro y
    rw [hI y]
    constructor
    · rintro (hy | hy)
      · obtain ⟨x, _, hx⟩ := (hr y).1 hy
        rw [holds_fmTag] at hx
        exact (hW y).1 hx.1
      · exact ⟨0, hy⟩
    · rintro ⟨n, hn⟩
      rw [hn]
      cases n with
      | zero => exact Or.inr rfl
      | succ n =>
        refine Or.inl ((hr _).2 ⟨N n, hNom n, (holds_fmTag M _ _ _).2
          ⟨(hW _).2 ⟨n + 1, rfl⟩, ?_, ?_⟩⟩)
        · exact (hVs n (N n)).2 (N_sub M V N hV0 hVs hN0 hNs n)
        · intro y' hy' hmem
          obtain ⟨m, hm⟩ := (hW y').1 hy'
          rw [hm] at hmem ⊢
          exact N_least M V N hV0 hVs hNs n m hmem
  have hset := zf_isSet M hZ
  refine ⟨I, hset I, fun x => ⟨?_, ?_⟩⟩
  · intro hx v _ hv0 hvs
    have hall : ∀ n, M.mem (V n) v := by
      intro n
      induction n with
      | zero => exact hv0 _ (hset _) hV0
      | succ n ih =>
        exact hvs (V n) (V (n + 1)) (hset _) (hset _) ih
          (fun y => ⟨fun h1 => ⟨hset y, (hVs n y).1 h1⟩, fun h1 => (hVs n y).2 h1.2⟩)
    obtain ⟨n, hn⟩ := (hIW x).1 hx
    rw [hn]
    exact hall n
  · intro h
    apply h I (hset I)
    · intro w _ hw
      rw [hIW]
      exact ⟨0, hZ.extensionality _ _
        (fun z => ⟨fun hz => (hw z hz).elim, fun hz => (hV0 z hz).elim⟩)⟩
    · intro w u _ _ hwI hu
      obtain ⟨n, hn⟩ := (hIW w).1 hwI
      rw [hn] at hu
      rw [hIW]
      exact ⟨n + 1, hZ.extensionality _ _
        (fun z => ⟨fun hz => (hVs n z).2 ((hu z).1 hz).2,
          fun hz => (hu z).2 ⟨hset z, (hVs n z).1 hz⟩⟩)⟩

theorem zf_st.{u} (M : SetStruct.{u}) (hZ : SatisfiesZF M) (hwf : WellFounded M.mem) :
    SatisfiesST M where
  strongInfinity := zf_strongInf M hZ hwf
  finiteUnion := by
    intro a b _ _
    obtain ⟨p, hp⟩ := hZ.pairing a b
    obtain ⟨u, hu⟩ := hZ.union p
    refine ⟨u, zf_isSet M hZ u, fun x => ?_⟩
    rw [hu x]
    constructor
    · rintro ⟨y, hxy, hyp⟩
      rcases (hp y).1 hyp with e1 | e1
      · rw [e1] at hxy
        exact Or.inl hxy
      · rw [e1] at hxy
        exact Or.inr hxy
    · rintro (h1 | h1)
      · exact ⟨a, h1, (hp a).2 (Or.inl rfl)⟩
      · exact ⟨b, h1, (hp b).2 (Or.inr rfl)⟩
  infiniteUnion := by
    intro a _
    obtain ⟨u, hu⟩ := hZ.union a
    exact ⟨u, zf_isSet M hZ u, hu⟩
  powerSet := by
    intro a _
    obtain ⟨p, hp⟩ := hZ.powerSet a
    exact ⟨p, zf_isSet M hZ p,
      fun x => ⟨fun h1 => ⟨zf_isSet M hZ x, (hp x).1 h1⟩, fun h1 => (hp x).2 h1.2⟩⟩
  extentReplacement := by
    intro φ ρ a _ hf
    obtain ⟨r, hr⟩ := hZ.replacement φ ρ a
      (fun x y z hy hz => hZ.extensionality y z (hf x y z hy hz))
    exact ⟨r, zf_isSet M hZ r, hr⟩

theorem part3.{u} (M : SetStruct.{u}) (hZ : SatisfiesZF M) (hwf : WellFounded M.mem) :
    SatisfiesST M ∧ (∀ x : M.Dom, LeastClass M x) ∧
    (∃ e : SetStructIso (ScottQuot M) M, ∀ (φ : Formula) (ρ : Nat → (ScottQuot M).Dom),
      Holds (ScottQuot M) φ ρ ↔ Holds M φ (fun n => e.toFun (ρ n))) ∧
    ((∀ ρ, Holds M (.neg axiomAC) ρ) → (∀ ρ, Holds (ScottQuot M) (.neg axiomAC) ρ)) ∧
    ((∀ ρ, Holds M (.neg axiomCH) ρ) → (∀ ρ, Holds (ScottQuot M) (.neg axiomCH) ρ)) := by
  have hs := zf_isSet M hZ
  refine ⟨zf_st M hZ hwf, lc_all M hwf hs,
    ⟨sqIso M hZ.extensionality hwf hs, iso_holds _⟩, ?_, ?_⟩
  · intro h ρ
    exact (iso_holds (sqIso M hZ.extensionality hwf hs) _ ρ).2 (h _)
  · intro h ρ
    exact (iso_holds (sqIso M hZ.extensionality hwf hs) _ ρ).2 (h _)

theorem zset_reg (a : ZFSet.{0}) (h : ∃ x : ZFSet.{0}, x ∈ a) :
    ∃ y : ZFSet.{0}, y ∈ a ∧ ∀ z : ZFSet.{0}, z ∈ y → ¬ z ∈ a := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨y, hy, hmin⟩ := ZFSet.mem_wf.has_min {z : ZFSet.{0} | z ∈ a} ⟨x, hx⟩
  exact ⟨y, hy, fun z hzy hza => hmin z hza hzy⟩

theorem zset_pair (a b : ZFSet.{0}) :
    ∃ p : ZFSet.{0}, ∀ x : ZFSet.{0}, x ∈ p ↔ x = a ∨ x = b :=
  ⟨{a, b}, fun _ => ZFSet.mem_pair⟩

theorem zset_union (a : ZFSet.{0}) :
    ∃ u : ZFSet.{0}, ∀ x : ZFSet.{0}, x ∈ u ↔ ∃ y : ZFSet.{0}, x ∈ y ∧ y ∈ a := by
  refine ⟨ZFSet.sUnion a, fun x => ?_⟩
  rw [ZFSet.mem_sUnion]
  exact ⟨fun ⟨z, hz, hxz⟩ => ⟨z, hxz, hz⟩, fun ⟨z, hxz, hz⟩ => ⟨z, hz, hxz⟩⟩

theorem zset_pow (a : ZFSet.{0}) :
    ∃ p : ZFSet.{0}, ∀ x : ZFSet.{0}, x ∈ p ↔ ∀ z : ZFSet.{0}, z ∈ x → z ∈ a :=
  ⟨ZFSet.powerset a, fun _ => ZFSet.mem_powerset⟩

theorem zset_inf : ∃ om : ZFSet.{0},
    (∃ e : ZFSet.{0}, e ∈ om ∧ ∀ z : ZFSet.{0}, ¬ z ∈ e) ∧
    (∀ x : ZFSet.{0}, x ∈ om →
      ∃ s : ZFSet.{0}, s ∈ om ∧ ∀ z : ZFSet.{0}, z ∈ s ↔ z ∈ x ∨ z = x) := by
  refine ⟨ZFSet.omega, ⟨∅, ZFSet.omega_zero, ZFSet.notMem_empty⟩, fun x hx => ?_⟩
  refine ⟨insert x x, ZFSet.omega_succ hx, fun z => ?_⟩
  rw [ZFSet.mem_insert_iff]
  exact or_comm

theorem zset_repl (R : ZFSet.{0} → ZFSet.{0} → Prop) (a : ZFSet.{0})
    (hR : ∀ x y z, R x y → R x z → y = z) :
    ∃ r : ZFSet.{0}, ∀ y : ZFSet.{0}, y ∈ r ↔ ∃ x : ZFSet.{0}, x ∈ a ∧ R x y := by
  have inst : ZFSet.Definable₁ (fun x : ZFSet.{0} => Classical.epsilon (R x)) :=
    Classical.allZFSetDefinable _
  refine ⟨ZFSet.image (fun x : ZFSet.{0} => Classical.epsilon (R x))
    (ZFSet.sep (fun x => ∃ y, R x y) a), fun y => ?_⟩
  rw [ZFSet.mem_image]
  constructor
  · rintro ⟨x, hx, hxy⟩
    rw [ZFSet.mem_sep] at hx
    refine ⟨x, hx.1, ?_⟩
    rw [← hxy]
    exact Classical.epsilon_spec hx.2
  · rintro ⟨x, hx, hxy⟩
    exact ⟨x, ZFSet.mem_sep.2 ⟨hx, y, hxy⟩, hR x _ _ (Classical.epsilon_spec ⟨y, hxy⟩) hxy⟩

def ZM : SetStruct.{1} := ⟨ZFSet.{0}, fun x y => x ∈ y⟩

theorem zm_zf : SatisfiesZF ZM where
  extensionality := fun _ _ h => ZFSet.ext h
  regularity := zset_reg
  emptySet := ⟨(∅ : ZFSet.{0}), ZFSet.notMem_empty⟩
  pairing := zset_pair
  union := zset_union
  powerSet := zset_pow
  infinity := zset_inf
  replacement := fun φ ρ a hf =>
    zset_repl (fun x y => Holds ZM φ (consEnv y (consEnv x ρ))) a hf

theorem zm_wf : WellFounded ZM.mem := ZFSet.mem_wf

def M5 : SetStruct.{0} := ⟨Fin 3, fun x y => y = 2 ∧ (x = 0 ∨ x = 2)⟩

theorem m5_not_lc : ∀ x : M5.Dom, LeastClass M5 x → x ≠ (2 : Fin 3) := by
  intro x hx
  induction hx with
  | intro x _ _ ih =>
    intro hx2
    exact ih (2 : Fin 3) ⟨hx2, Or.inr rfl⟩ rfl

theorem part5 : ∃ M : SetStruct.{0},
    (∃ a b : M.Dom, a ≠ b ∧ Coext M a b) ∧
    (∃ q : M.Dom, M.mem q q ∧ ¬ LeastClass M q) ∧
    (∃ x : M.Dom, LeastClass M x) ∧
    (∀ a b : (ScottQuot M).Dom, Coext (ScottQuot M) a b → a = b) ∧
    WellFounded (ScottQuot M).mem := by
  have h02 : ¬ ((0 : Fin 3) = 2) := by decide
  have h12 : ¬ ((1 : Fin 3) = 2) := by decide
  have h01 : ¬ ((0 : Fin 3) = 1) := by decide
  have hm : ∀ x y : Fin 3, M5.mem x y ↔ (y = 2 ∧ (x = 0 ∨ x = 2)) := fun _ _ => Iff.rfl
  refine ⟨M5, ?_, ?_, ?_, sq_ext M5, sq_wf M5⟩
  · refine ⟨(0 : Fin 3), (1 : Fin 3), h01, fun z => ?_⟩
    exact ⟨fun h => absurd ((hm _ _).1 h).1 h02, fun h => absurd ((hm _ _).1 h).1 h12⟩
  · exact ⟨(2 : Fin 3), (hm _ _).2 ⟨rfl, Or.inr rfl⟩, fun h => m5_not_lc _ h rfl⟩
  · refine ⟨(0 : Fin 3), LeastClass.intro (0 : Fin 3) ⟨(2 : Fin 3), (hm _ _).2 ⟨rfl, Or.inl rfl⟩⟩
      (fun y hy => absurd ((hm _ _).1 hy).1 h02)⟩

theorem main' : 
    (∀ (M : SetStruct.{0}),
      (∀ x, LeastClass M x ↔ IsSet M x ∧ ∀ y, M.mem y x → LeastClass M y) ∧
      (∀ C : M.Dom → Prop,
        (∀ x, IsSet M x → (∀ y, M.mem y x → C y) → C x) →
        ∀ x, LeastClass M x → C x) ∧
      (∀ a b : (ScottQuot M).Dom, Coext (ScottQuot M) a b → a = b) ∧
      WellFounded (ScottQuot M).mem ∧
      (∀ ρ, Holds (ScottQuot M) axiomRegularity ρ)) ∧
    (∀ (M : SetStruct.{0}), SatisfiesST M →
      (∃ e : (ScottQuot M).Dom, ∀ x, ¬ (ScottQuot M).mem x e) ∧
      (∀ a b : (ScottQuot M).Dom, ∃ p, ∀ x, (ScottQuot M).mem x p ↔ x = a ∨ x = b) ∧
      (∀ a : (ScottQuot M).Dom, ∃ u, ∀ x, (ScottQuot M).mem x u ↔
        ∃ y, (ScottQuot M).mem x y ∧ (ScottQuot M).mem y a)) ∧
    (∀ (M : SetStruct.{0}), SatisfiesZF M → WellFounded M.mem →
      SatisfiesST M ∧
      (∀ x : M.Dom, LeastClass M x) ∧
      (∃ e : SetStructIso (ScottQuot M) M,
        ∀ (φ : Formula) (ρ : Nat → (ScottQuot M).Dom),
          Holds (ScottQuot M) φ ρ ↔ Holds M φ (fun n => e.toFun (ρ n))) ∧
      ((∀ ρ, Holds M (.neg axiomAC) ρ) → (∀ ρ, Holds (ScottQuot M) (.neg axiomAC) ρ)) ∧
      ((∀ ρ, Holds M (.neg axiomCH) ρ) → (∀ ρ, Holds (ScottQuot M) (.neg axiomCH) ρ))) ∧
    (∃ M : SetStruct.{1},
      SatisfiesZF M ∧ WellFounded M.mem ∧ SatisfiesST M ∧
      (∀ x : M.Dom, LeastClass M x) ∧
      (∀ a b : (ScottQuot M).Dom, Coext (ScottQuot M) a b → a = b) ∧
      WellFounded (ScottQuot M).mem) ∧
    (∃ M : SetStruct.{0},
      (∃ a b : M.Dom, a ≠ b ∧ Coext M a b) ∧
      (∃ q : M.Dom, M.mem q q ∧ ¬ LeastClass M q) ∧
      (∃ x : M.Dom, LeastClass M x) ∧
      (∀ a b : (ScottQuot M).Dom, Coext (ScottQuot M) a b → a = b) ∧
      WellFounded (ScottQuot M).mem)
    := by
  refine ⟨fun M => ⟨lc_iff M, lc_ind M, sq_ext M, sq_wf M, sq_reg M⟩,
    fun M h => part2 M h, fun M hZ hwf => part3 M hZ hwf, ?_, part5⟩
  exact ⟨ZM, zm_zf, zm_wf, zf_st ZM zm_zf zm_wf, lc_all ZM zm_wf (zf_isSet ZM zm_zf),
    sq_ext ZM, sq_wf ZM⟩

end OMA.MO431372

theorem OMA.solution : type_of% @OMA.S_mo_431372.main := by
  exact OMA.MO431372.main'
