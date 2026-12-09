import OMAStatements.S_mo_468114
import Mathlib

namespace OMA.MO468114

open OMA.S_mo_468114

theorem srefl {G H : SmallGroup} (w : Word G H) : StarRel G H w w :=
  StarRel.linked (And.intro (fun _ => rfl) (fun _ => rfl))

def mulQ {G H : SmallGroup} (a b : StarCarrier G H) : StarCarrier G H :=
  Quot.lift
    (fun w : Word G H =>
      Quot.lift (fun v : Word G H => (Quot.mk (StarRel G H) (Word.mul w v) : StarCarrier G H))
        (fun _ _ h => Quot.sound (StarRel.mul_congr (srefl w) h)) b)
    (fun w₁ w₂ h => by
      induction b using Quot.ind
      exact Quot.sound (StarRel.mul_congr h (srefl _))) a

def invQ {G H : SmallGroup} (a : StarCarrier G H) : StarCarrier G H :=
  Quot.lift (fun w : Word G H => (Quot.mk (StarRel G H) (Word.inv w) : StarCarrier G H))
    (fun _ _ h => Quot.sound (StarRel.inv_congr h)) a

def starGroup (G H : SmallGroup) : SmallGroup where
  Carrier := StarCarrier G H
  mul := mulQ
  one := Quot.mk (StarRel G H) Word.one
  inv := invQ
  mul_assoc := by
    intro a b c
    induction a using Quot.ind
    induction b using Quot.ind
    induction c using Quot.ind
    exact Quot.sound (StarRel.mul_assoc _ _ _)
  one_mul := by
    intro a
    induction a using Quot.ind
    exact Quot.sound (StarRel.one_mul _)
  mul_one := by
    intro a
    induction a using Quot.ind
    exact Quot.sound (StarRel.mul_one _)
  inv_mul_cancel := by
    intro a
    induction a using Quot.ind
    exact Quot.sound (StarRel.inv_mul _)
  mul_inv_cancel := by
    intro a
    induction a using Quot.ind
    exact Quot.sound (StarRel.mul_inv _)

def i1 (G H : SmallGroup) : GroupHom G (starGroup G H) where
  toFun g := Quot.mk (StarRel G H) (Word.inl g)
  map_mul a b := Quot.sound (StarRel.inl_mul a b)
  map_one := Quot.sound StarRel.inl_one
  map_inv a := Quot.sound (StarRel.inl_inv a)

def i2 (G H : SmallGroup) : GroupHom H (starGroup G H) where
  toFun h := Quot.mk (StarRel G H) (Word.inr h)
  map_mul a b := Quot.sound (StarRel.inr_mul a b)
  map_one := Quot.sound StarRel.inr_one
  map_inv a := Quot.sound (StarRel.inr_inv a)

theorem evalG_resp {G H : SmallGroup} (σ : GroupHom H G) {w v : Word G H} (h : StarRel G H w v) :
    evalG σ.toFun w = evalG σ.toFun v := by
  induction h with
  | linked hl => exact hl.1 σ.toFun
  | inl_one => rfl
  | inl_mul a b => rfl
  | inl_inv a => rfl
  | inr_one => exact σ.map_one
  | inr_mul a b => exact σ.map_mul a b
  | inr_inv a => exact σ.map_inv a
  | mul_assoc a b c => exact G.mul_assoc (evalG σ.toFun a) (evalG σ.toFun b) (evalG σ.toFun c)
  | one_mul a => exact G.one_mul (evalG σ.toFun a)
  | mul_one a => exact G.mul_one (evalG σ.toFun a)
  | inv_mul a => exact G.inv_mul_cancel (evalG σ.toFun a)
  | mul_inv a => exact G.mul_inv_cancel (evalG σ.toFun a)
  | mul_congr h1 h2 ih1 ih2 => exact congrArg₂ G.mul ih1 ih2
  | inv_congr h1 ih => exact congrArg G.inv ih

theorem evalH_resp {G H : SmallGroup} (τ : GroupHom G H) {w v : Word G H} (h : StarRel G H w v) :
    evalH τ.toFun w = evalH τ.toFun v := by
  induction h with
  | linked hl => exact hl.2 τ.toFun
  | inl_one => exact τ.map_one
  | inl_mul a b => exact τ.map_mul a b
  | inl_inv a => exact τ.map_inv a
  | inr_one => rfl
  | inr_mul a b => rfl
  | inr_inv a => rfl
  | mul_assoc a b c => exact H.mul_assoc (evalH τ.toFun a) (evalH τ.toFun b) (evalH τ.toFun c)
  | one_mul a => exact H.one_mul (evalH τ.toFun a)
  | mul_one a => exact H.mul_one (evalH τ.toFun a)
  | inv_mul a => exact H.inv_mul_cancel (evalH τ.toFun a)
  | mul_inv a => exact H.mul_inv_cancel (evalH τ.toFun a)
  | mul_congr h1 h2 ih1 ih2 => exact congrArg₂ H.mul ih1 ih2
  | inv_congr h1 ih => exact congrArg H.inv ih

def eG (G H : SmallGroup) (σ : GroupHom H G) : GroupHom (starGroup G H) G where
  toFun x := Quot.lift (evalG σ.toFun) (fun _ _ h => evalG_resp σ h) x
  map_mul := by
    intro a b
    induction a using Quot.ind
    induction b using Quot.ind
    rfl
  map_one := rfl
  map_inv := by
    intro a
    induction a using Quot.ind
    rfl

def eH (G H : SmallGroup) (τ : GroupHom G H) : GroupHom (starGroup G H) H where
  toFun x := Quot.lift (evalH τ.toFun) (fun _ _ h => evalH_resp τ h) x
  map_mul := by
    intro a b
    induction a using Quot.ind
    induction b using Quot.ind
    rfl
  map_one := rfl
  map_inv := by
    intro a
    induction a using Quot.ind
    rfl

theorem inv_one' (G : SmallGroup) : G.inv G.one = G.one :=
  (G.one_mul (G.inv G.one)).symm.trans (G.mul_inv_cancel G.one)

def trivHom (A B : SmallGroup) : GroupHom A B where
  toFun _ := B.one
  map_mul _ _ := (B.one_mul B.one).symm
  map_one := rfl
  map_inv _ := (inv_one' B).symm

def phi (G H : SmallGroup) : GroupHom (starGroup G H) (prodGroup G H) where
  toFun x := ((eG G H (trivHom H G)).toFun x, (eH G H (trivHom G H)).toFun x)
  map_mul a b := Prod.ext ((eG G H (trivHom H G)).map_mul a b) ((eH G H (trivHom G H)).map_mul a b)
  map_one := Prod.ext (eG G H (trivHom H G)).map_one (eH G H (trivHom G H)).map_one
  map_inv a := Prod.ext ((eG G H (trivHom H G)).map_inv a) ((eH G H (trivHom G H)).map_inv a)

theorem comm12 (G H : SmallGroup) (g : G.Carrier) (h : H.Carrier)
    (hg : IsCentral G g) (hh : IsCentral H h) :
    (starGroup G H).mul ((i1 G H).toFun g) ((i2 G H).toFun h) =
      (starGroup G H).mul ((i2 G H).toFun h) ((i1 G H).toFun g) :=
  Quot.sound (StarRel.linked (And.intro (fun σ => hg (σ h)) (fun τ => (hh (τ g)).symm)))

theorem four_swap (S : SmallGroup) (a b c d : S.Carrier) (h : S.mul b c = S.mul c b) :
    S.mul (S.mul a b) (S.mul c d) = S.mul (S.mul a c) (S.mul b d) := by
  rw [S.mul_assoc a b (S.mul c d), ← S.mul_assoc b c d, h, S.mul_assoc c b d,
    ← S.mul_assoc a c (S.mul b d)]

theorem prod11 (G H : SmallGroup) (g₁ g₂ : G.Carrier) (h₁ h₂ : H.Carrier)
    (hg₂ : IsCentral G g₂) (hh₁ : IsCentral H h₁) :
    (starGroup G H).mul ((starGroup G H).mul ((i1 G H).toFun g₁) ((i2 G H).toFun h₁))
        ((starGroup G H).mul ((i1 G H).toFun g₂) ((i2 G H).toFun h₂)) =
      (starGroup G H).mul ((i1 G H).toFun (G.mul g₁ g₂)) ((i2 G H).toFun (H.mul h₁ h₂)) :=
  (four_swap (starGroup G H) _ _ _ _ (comm12 G H g₂ h₁ hg₂ hh₁).symm).trans
    (congrArg₂ (starGroup G H).mul ((i1 G H).map_mul g₁ g₂).symm ((i2 G H).map_mul h₁ h₂).symm)

theorem inv_eq_of_mul (S : SmallGroup) (x y : S.Carrier) (h : S.mul x y = S.one) : S.inv x = y :=
  calc S.inv x = S.mul (S.inv x) S.one := (S.mul_one _).symm
    _ = S.mul (S.inv x) (S.mul x y) := congrArg (S.mul (S.inv x)) h.symm
    _ = S.mul (S.mul (S.inv x) x) y := (S.mul_assoc _ _ _).symm
    _ = S.mul S.one y := congrArg (fun z => S.mul z y) (S.inv_mul_cancel x)
    _ = y := S.one_mul y

theorem normal (G H : SmallGroup) (hG : ∀ a b, G.mul a b = G.mul b a)
    (hH : ∀ a b, H.mul a b = H.mul b a) (w : Word G H) :
    ∃ g h, (Quot.mk (StarRel G H) w : (starGroup G H).Carrier) =
      (starGroup G H).mul ((i1 G H).toFun g) ((i2 G H).toFun h) := by
  have e1 : (i1 G H).toFun G.one = (starGroup G H).one := (i1 G H).map_one
  have e2 : (i2 G H).toFun H.one = (starGroup G H).one := (i2 G H).map_one
  induction w with
  | one =>
    exact ⟨G.one, H.one,
      ((congrArg₂ (starGroup G H).mul e1 e2).trans ((starGroup G H).one_mul _)).symm⟩
  | inl g =>
    exact ⟨g, H.one,
      ((congrArg ((starGroup G H).mul ((i1 G H).toFun g)) e2).trans
        ((starGroup G H).mul_one _)).symm⟩
  | inr h =>
    exact ⟨G.one, h,
      ((congrArg (fun z => (starGroup G H).mul z ((i2 G H).toFun h)) e1).trans
        ((starGroup G H).one_mul _)).symm⟩
  | mul w₁ w₂ ih₁ ih₂ =>
    obtain ⟨g₁, h₁, q₁⟩ := ih₁
    obtain ⟨g₂, h₂, q₂⟩ := ih₂
    exact ⟨G.mul g₁ g₂, H.mul h₁ h₂,
      (congrArg₂ (starGroup G H).mul q₁ q₂).trans
        (prod11 G H g₁ g₂ h₁ h₂ (fun x => hG g₂ x) (fun x => hH h₁ x))⟩
  | inv w ih =>
    obtain ⟨g, h, q⟩ := ih
    have hA : (i1 G H).toFun (G.mul g (G.inv g)) = (starGroup G H).one :=
      (congrArg (i1 G H).toFun (G.mul_inv_cancel g)).trans e1
    have hB : (i2 G H).toFun (H.mul h (H.inv h)) = (starGroup G H).one :=
      (congrArg (i2 G H).toFun (H.mul_inv_cancel h)).trans e2
    have hprod : (starGroup G H).mul
        ((starGroup G H).mul ((i1 G H).toFun g) ((i2 G H).toFun h))
        ((starGroup G H).mul ((i1 G H).toFun (G.inv g)) ((i2 G H).toFun (H.inv h))) =
        (starGroup G H).one :=
      (prod11 G H g (G.inv g) h (H.inv h) (fun x => hG (G.inv g) x) (fun x => hH h x)).trans
        ((congrArg₂ (starGroup G H).mul hA hB).trans ((starGroup G H).one_mul _))
    exact ⟨G.inv g, H.inv h,
      (congrArg (starGroup G H).inv q).trans (inv_eq_of_mul (starGroup G H) _ _ hprod)⟩

theorem normal' (G H : SmallGroup) (hG : ∀ a b, G.mul a b = G.mul b a)
    (hH : ∀ a b, H.mul a b = H.mul b a) (x : (starGroup G H).Carrier) :
    ∃ g h, x = (starGroup G H).mul ((i1 G H).toFun g) ((i2 G H).toFun h) := by
  induction x using Quot.ind with
  | mk w => exact normal G H hG hH w

end OMA.MO468114

open OMA.S_mo_468114 OMA.MO468114 in
theorem OMA.solution : type_of% @OMA.S_mo_468114.main := by
  intro G H
  refine ⟨starGroup G H, rfl, i1 G H, i2 G H, phi G H, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g
    rfl
  · intro h
    rfl
  · intro σ
    exact ⟨eG G H σ, fun g => rfl, fun h => rfl⟩
  · intro τ
    exact ⟨eH G H τ, fun g => rfl, fun h => rfl⟩
  · intro a b hab
    exact congrArg (eG G H (trivHom H G)).toFun hab
  · intro a b hab
    exact congrArg (eH G H (trivHom G H)).toFun hab
  · intro p
    exact ⟨(starGroup G H).mul ((i1 G H).toFun p.1) ((i2 G H).toFun p.2),
      Prod.ext (G.mul_one p.1) (H.one_mul p.2)⟩
  · intro g
    rfl
  · intro h
    rfl
  · intro g h hg hh
    exact comm12 G H g h hg hh
  · intro g₁ g₂ h₁ h₂ _ hg₂ hh₁ _
    exact prod11 G H g₁ g₂ h₁ h₂ hg₂ hh₁
  · intro g₁ g₂ h₁ h₂ e
    have e1 : G.mul g₁ G.one = G.mul g₂ G.one := congrArg (eG G H (trivHom H G)).toFun e
    have e2 : H.mul H.one h₁ = H.mul H.one h₂ := congrArg (eH G H (trivHom G H)).toFun e
    exact ⟨(G.mul_one g₁).symm.trans (e1.trans (G.mul_one g₂)),
      (H.one_mul h₁).symm.trans (e2.trans (H.one_mul h₂))⟩
  · intro hG hH
    refine ⟨?_, ?_⟩
    · intro x y hxy
      obtain ⟨g₁, h₁, rfl⟩ := normal' G H hG hH x
      obtain ⟨g₂, h₂, rfl⟩ := normal' G H hG hH y
      have e1 : G.mul g₁ G.one = G.mul g₂ G.one := congrArg Prod.fst hxy
      have e2 : H.mul H.one h₁ = H.mul H.one h₂ := congrArg Prod.snd hxy
      have e1' : g₁ = g₂ := (G.mul_one g₁).symm.trans (e1.trans (G.mul_one g₂))
      have e2' : h₁ = h₂ := (H.one_mul h₁).symm.trans (e2.trans (H.one_mul h₂))
      subst e1'
      subst e2'
      rfl
    · intro p
      exact ⟨(starGroup G H).mul ((i1 G H).toFun p.1) ((i2 G H).toFun p.2),
        Prod.ext (G.mul_one p.1) (H.one_mul p.2)⟩
