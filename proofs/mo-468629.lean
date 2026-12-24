import OMAStatements.S_mo_468629
import Mathlib

namespace OMA.MO468629

open OMA.S_mo_468629

open OMA.S_mo_468629

theorem map_trans (C : SmallCat) (F : DirDiag C) {i j k : F.I.Idx} (hij : F.I.le i j)
    (hjk : F.I.le j k) (hik : F.I.le i k) :
    F.map hik = C.comp (F.map hjk) (F.map hij) :=
  F.map_comp hij hjk

theorem push_map (C : SmallCat) (F : DirDiag C) {X : C.Obj} {i j k : F.I.Idx} (hij : F.I.le i j)
    (hjk : F.I.le j k) (hik : F.I.le i k) (g : C.Hom X (F.obj i)) :
    C.comp (F.map hik) g = C.comp (F.map hjk) (C.comp (F.map hij) g) := by
  rw [map_trans C F hij hjk hik]
  exact (C.comp_assoc _ _ _).symm

theorem persist (C : SmallCat) (F : DirDiag C) {X : C.Obj} {i j k k' : F.I.Idx}
    (g1 : C.Hom X (F.obj i)) (g2 : C.Hom X (F.obj j))
    (hi : F.I.le i k) (hj : F.I.le j k) (hkk' : F.I.le k k')
    (hi' : F.I.le i k') (hj' : F.I.le j k')
    (e : C.comp (F.map hi) g1 = C.comp (F.map hj) g2) :
    C.comp (F.map hi') g1 = C.comp (F.map hj') g2 := by
  rw [push_map C F hi hkk' hi' g1, push_map C F hj hkk' hj' g2, e]

theorem part1 (C D : SmallCat) (adj : Adjunction C D)
    (hR : PreservesFilteredColimits adj.R) (X : C.Obj) (hX : IsCompact C X) :
    IsCompact D (adj.L.obj X) := by
  intro F c hc
  obtain ⟨h1, h2⟩ := hX (mapDirDiag adj.R F) (mapCocone adj.R F c) (hR F c hc)
  constructor
  · intro f
    obtain ⟨i, g, hg'⟩ : ∃ (i : F.I.Idx) (g : C.Hom X (adj.R.obj (F.obj i))),
        C.comp (adj.R.map (c.ι i)) g = adj.toRight f := h1 (adj.toRight f)
    refine ⟨i, adj.toLeft g, ?_⟩
    have e1 := adj.nat_right (adj.toLeft g) (c.ι i)
    rw [adj.right_inv, hg'] at e1
    have e2 := congrArg (fun z => adj.toLeft z) e1
    simp only [adj.left_inv] at e2
    exact e2
  · intro i j g1 g2 hg
    have e : C.comp (adj.R.map (c.ι i)) (adj.toRight g1) =
        C.comp (adj.R.map (c.ι j)) (adj.toRight g2) := by
      rw [← adj.nat_right, ← adj.nat_right, hg]
    obtain ⟨k, hi, hj, hk⟩ := h2 i j (adj.toRight g1) (adj.toRight g2) e
    have hk' : C.comp (adj.R.map (F.map hi)) (adj.toRight g1) =
        C.comp (adj.R.map (F.map hj)) (adj.toRight g2) := hk
    rw [← adj.nat_right, ← adj.nat_right] at hk'
    have e2 := congrArg (fun z => adj.toLeft z) hk'
    simp only [adj.left_inv] at e2
    exact ⟨k, hi, hj, e2⟩

theorem initial_compact (C : SmallCat) (I0 : C.Obj) (hI : IsInitial C I0) : IsCompact C I0 := by
  intro F c _
  constructor
  · intro f
    obtain ⟨g, _⟩ := hI (F.obj F.I.base)
    obtain ⟨f0, hf0⟩ := hI c.apex
    exact ⟨F.I.base, g, (hf0 _).trans (hf0 f).symm⟩
  · intro i j g1 g2 _
    obtain ⟨k, hi, hj⟩ := F.I.directed i j
    obtain ⟨g, hg⟩ := hI (F.obj k)
    exact ⟨k, hi, hj, (hg _).trans (hg _).symm⟩

theorem coprod_compact (C : SmallCat) (A B S : C.Obj) (hA : IsCompact C A) (hB : IsCompact C B)
    (hS : IsBinaryCoproduct C A B S) : IsCompact C S := by
  obtain ⟨inl, inr, huniv⟩ := hS
  have jepi : ∀ (Y : C.Obj) (p q : C.Hom S Y), C.comp p inl = C.comp q inl →
      C.comp p inr = C.comp q inr → p = q := by
    intro Y p q e1 e2
    obtain ⟨h0, _, huq⟩ := huniv Y (C.comp q inl) (C.comp q inr)
    exact (huq p e1 e2).trans (huq q rfl rfl).symm
  intro F c hc
  obtain ⟨a1, a2⟩ := hA F c hc
  obtain ⟨b1, b2⟩ := hB F c hc
  constructor
  · intro f
    obtain ⟨i, gA, hgA⟩ := a1 (C.comp f inl)
    obtain ⟨j, gB, hgB⟩ := b1 (C.comp f inr)
    obtain ⟨k, hi, hj⟩ := F.I.directed i j
    obtain ⟨h, ⟨hl, hr⟩, _⟩ := huniv (F.obj k) (C.comp (F.map hi) gA) (C.comp (F.map hj) gB)
    refine ⟨k, h, jepi _ _ _ ?_ ?_⟩
    · rw [← C.comp_assoc, hl, C.comp_assoc, c.comm hi, hgA]
    · rw [← C.comp_assoc, hr, C.comp_assoc, c.comm hj, hgB]
  · intro i j g1 g2 hg
    have eA : C.comp (c.ι i) (C.comp g1 inl) = C.comp (c.ι j) (C.comp g2 inl) := by
      rw [C.comp_assoc, C.comp_assoc, hg]
    obtain ⟨k1, hi1, hj1, hk1⟩ := a2 i j _ _ eA
    have eB : C.comp (c.ι i) (C.comp g1 inr) = C.comp (c.ι j) (C.comp g2 inr) := by
      rw [C.comp_assoc, C.comp_assoc, hg]
    obtain ⟨k2, hi2, hj2, hk2⟩ := b2 i j _ _ eB
    obtain ⟨k, hk1k, hk2k⟩ := F.I.directed k1 k2
    refine ⟨k, F.I.le_trans hi1 hk1k, F.I.le_trans hj1 hk1k, jepi _ _ _ ?_ ?_⟩
    · exact (C.comp_assoc _ _ _).symm.trans
        ((persist C F _ _ hi1 hj1 hk1k _ _ hk1).trans (C.comp_assoc _ _ _))
    · exact (C.comp_assoc _ _ _).symm.trans
        ((persist C F _ _ hi2 hj2 hk2k _ _ hk2).trans (C.comp_assoc _ _ _))

theorem coeq_compact (C : SmallCat) (A B Q : C.Obj) (u v : C.Hom A B) (hA : IsCompact C A)
    (hB : IsCompact C B) (hQ : IsCoequalizer C A B Q u v) : IsCompact C Q := by
  obtain ⟨π, hπ, huniv⟩ := hQ
  have epi : ∀ (Y : C.Obj) (p q : C.Hom Q Y), C.comp p π = C.comp q π → p = q := by
    intro Y p q e
    have hq : C.comp (C.comp q π) u = C.comp (C.comp q π) v := by
      rw [← C.comp_assoc, ← C.comp_assoc, hπ]
    obtain ⟨h0, _, huq⟩ := huniv Y (C.comp q π) hq
    exact (huq p e).trans (huq q rfl).symm
  intro F c hc
  obtain ⟨_, a2⟩ := hA F c hc
  obtain ⟨b1, b2⟩ := hB F c hc
  constructor
  · intro f
    obtain ⟨i, g, hg⟩ := b1 (C.comp f π)
    have e : C.comp (c.ι i) (C.comp g u) = C.comp (c.ι i) (C.comp g v) := by
      rw [C.comp_assoc, C.comp_assoc, hg, ← C.comp_assoc, ← C.comp_assoc, hπ]
    obtain ⟨k, hi, hj, hk⟩ := a2 i i _ _ e
    have hk' : C.comp (C.comp (F.map hi) g) u = C.comp (C.comp (F.map hi) g) v :=
      (C.comp_assoc _ _ _).symm.trans (hk.trans (C.comp_assoc (F.map hj) g v))
    obtain ⟨h, hh, _⟩ := huniv (F.obj k) (C.comp (F.map hi) g) hk'
    refine ⟨k, h, epi _ _ _ ?_⟩
    rw [← C.comp_assoc, hh, C.comp_assoc, c.comm hi, hg]
  · intro i j g1 g2 hg
    have e : C.comp (c.ι i) (C.comp g1 π) = C.comp (c.ι j) (C.comp g2 π) := by
      rw [C.comp_assoc, C.comp_assoc, hg]
    obtain ⟨k, hi, hj, hk⟩ := b2 i j _ _ e
    exact ⟨k, hi, hj, epi _ _ _ ((C.comp_assoc _ _ _).symm.trans (hk.trans (C.comp_assoc _ _ _)))⟩

theorem pushout_compact (C : SmallCat) (A B K P : C.Obj) (f : C.Hom K A) (g : C.Hom K B)
    (hA : IsCompact C A) (hB : IsCompact C B) (hK : IsCompact C K)
    (hP : IsPushout C A B K P f g) : IsCompact C P := by
  obtain ⟨iA, iB, hsq, huniv⟩ := hP
  have jepi : ∀ (Y : C.Obj) (p q : C.Hom P Y), C.comp p iA = C.comp q iA →
      C.comp p iB = C.comp q iB → p = q := by
    intro Y p q e1 e2
    have hq : C.comp (C.comp q iA) f = C.comp (C.comp q iB) g := by
      rw [← C.comp_assoc, ← C.comp_assoc, hsq]
    obtain ⟨h0, _, huq⟩ := huniv Y (C.comp q iA) (C.comp q iB) hq
    exact (huq p e1 e2).trans (huq q rfl rfl).symm
  intro F c hc
  obtain ⟨a1, a2⟩ := hA F c hc
  obtain ⟨b1, b2⟩ := hB F c hc
  obtain ⟨_, k2⟩ := hK F c hc
  constructor
  · intro φ
    obtain ⟨i, gA, hgA⟩ := a1 (C.comp φ iA)
    obtain ⟨j, gB, hgB⟩ := b1 (C.comp φ iB)
    have e : C.comp (c.ι i) (C.comp gA f) = C.comp (c.ι j) (C.comp gB g) := by
      rw [C.comp_assoc, C.comp_assoc, hgA, hgB, ← C.comp_assoc, ← C.comp_assoc, hsq]
    obtain ⟨k, hi, hj, hk⟩ := k2 i j _ _ e
    obtain ⟨h, ⟨hl, hr⟩, _⟩ := huniv (F.obj k) (C.comp (F.map hi) gA) (C.comp (F.map hj) gB)
      ((C.comp_assoc _ _ _).symm.trans (hk.trans (C.comp_assoc _ _ _)))
    refine ⟨k, h, jepi _ _ _ ?_ ?_⟩
    · rw [← C.comp_assoc, hl, C.comp_assoc, c.comm hi, hgA]
    · rw [← C.comp_assoc, hr, C.comp_assoc, c.comm hj, hgB]
  · intro i j g1 g2 hg
    have eA : C.comp (c.ι i) (C.comp g1 iA) = C.comp (c.ι j) (C.comp g2 iA) := by
      rw [C.comp_assoc, C.comp_assoc, hg]
    obtain ⟨k1, hi1, hj1, hk1⟩ := a2 i j _ _ eA
    have eB : C.comp (c.ι i) (C.comp g1 iB) = C.comp (c.ι j) (C.comp g2 iB) := by
      rw [C.comp_assoc, C.comp_assoc, hg]
    obtain ⟨k2', hi2, hj2, hk2⟩ := b2 i j _ _ eB
    obtain ⟨k, hk1k, hk2k⟩ := F.I.directed k1 k2'
    refine ⟨k, F.I.le_trans hi1 hk1k, F.I.le_trans hj1 hk1k, jepi _ _ _ ?_ ?_⟩
    · exact (C.comp_assoc _ _ _).symm.trans
        ((persist C F _ _ hi1 hj1 hk1k _ _ hk1).trans (C.comp_assoc _ _ _))
    · exact (C.comp_assoc _ _ _).symm.trans
        ((persist C F _ _ hi2 hj2 hk2k _ _ hk2).trans (C.comp_assoc _ _ _))

theorem retract_compact (C : SmallCat) (X Y : C.Obj) (hY : IsCompact C Y)
    (hXY : IsRetract C X Y) : IsCompact C X := by
  obtain ⟨s, r, hrs⟩ := hXY
  intro F c hc
  obtain ⟨y1, y2⟩ := hY F c hc
  constructor
  · intro f
    obtain ⟨i, g, hg⟩ := y1 (C.comp f r)
    refine ⟨i, C.comp g s, ?_⟩
    rw [C.comp_assoc, hg, ← C.comp_assoc, hrs, C.comp_id]
  · intro i j g1 g2 hg
    have e : C.comp (c.ι i) (C.comp g1 r) = C.comp (c.ι j) (C.comp g2 r) := by
      rw [C.comp_assoc, C.comp_assoc, hg]
    obtain ⟨k, hi, hj, hk⟩ := y2 i j _ _ e
    refine ⟨k, hi, hj, ?_⟩
    have e3 : ∀ {l : F.I.Idx} (M : C.Hom (F.obj l) (F.obj k)) (g0 : C.Hom X (F.obj l)),
        C.comp (C.comp M (C.comp g0 r)) s = C.comp M g0 := by
      intro l M g0
      rw [← C.comp_assoc, ← C.comp_assoc, hrs, C.comp_id]
    rw [← e3 (F.map hi) g1, ← e3 (F.map hj) g2, hk]

theorem closure_compact (C : SmallCat) (S : C.Obj → Prop) (hS : ∀ G, S G → IsCompact C G) :
    ∀ X, FinColimClosure C S X → IsCompact C X := by
  intro X h
  induction h with
  | of_gen h => exact hS _ h
  | initial h => exact initial_compact C _ h
  | coprod _ _ h ihA ihB => exact coprod_compact C _ _ _ ihA ihB h
  | coeq _ _ h ihA ihB => exact coeq_compact C _ _ _ _ _ ihA ihB h
  | pushout _ _ _ h ihA ihB ihK => exact pushout_compact C _ _ _ _ _ _ ihA ihB ihK h

theorem part3 (C D : SmallCat) (adj : Adjunction C D) (S : C.Obj → Prop)
    (hR : PreservesFilteredColimits adj.R) (hS : ∀ G : C.Obj, S G → IsCompact C G)
    (hgen : GeneratedByFilteredColimits D (FinColimClosure D (ImagePred adj.L S))) (X : D.Obj) :
    IsCompact D X ↔ IsRetractOfClass D (FinColimClosure D (ImagePred adj.L S)) X := by
  constructor
  · intro hX
    obtain ⟨F, c, hP, hapex, hc⟩ := hgen X
    subst hapex
    obtain ⟨i, g, hg⟩ := (hX F c hc).1 (D.id c.apex)
    exact ⟨F.obj i, hP i, g, c.ι i, hg⟩
  · rintro ⟨Y, hY, hret⟩
    have hgen' : ∀ G : D.Obj, ImagePred adj.L S G → IsCompact D G := by
      rintro G ⟨G0, hG0, rfl⟩
      exact part1 C D adj hR G0 (hS G0 hG0)
    exact retract_compact D X Y (closure_compact D _ hgen' Y hY) hret

theorem monhom_ext {M N : MonoidData} (f g : MonHom M N) (h : f.toFun = g.toFun) : f = g := by
  obtain ⟨f1, f2, f3⟩ := f
  obtain ⟨g1, g2, g3⟩ := g
  have h' : f1 = g1 := h
  subst h'
  rfl

def omul (M : MonoidData) : Option M.Carrier → Option M.Carrier → Option M.Carrier
  | some a, some b => some (M.mul a b)
  | _, _ => none

theorem omul_one_left (M : MonoidData) (a : Option M.Carrier) : omul M (some M.one) a = a := by
  cases a with
  | none => rfl
  | some b => exact congrArg some (M.one_mul b)

theorem omul_one_right (M : MonoidData) (a : Option M.Carrier) : omul M a (some M.one) = a := by
  cases a with
  | none => rfl
  | some b => exact congrArg some (M.mul_one b)

theorem omul_assoc (M : MonoidData) (a b c : Option M.Carrier) :
    omul M (omul M a b) c = omul M a (omul M b c) := by
  cases a with
  | none => rfl
  | some a =>
    cases b with
    | none => rfl
    | some b =>
      cases c with
      | none => rfl
      | some c => exact congrArg some (M.mul_assoc a b c)

def germSetoid (F : DirDiag monCat) :
    Setoid ((k : F.I.Idx) → Option (MonoidData.Carrier (F.obj k))) where
  r := fun s t => ∃ k₀ : F.I.Idx, ∀ k, F.I.le k₀ k → s k = t k
  iseqv :=
    { refl := fun _ => ⟨F.I.base, fun _ _ => rfl⟩
      symm := fun ⟨k₀, h⟩ => ⟨k₀, fun k hk => (h k hk).symm⟩
      trans := fun ⟨k₁, h₁⟩ ⟨k₂, h₂⟩ => by
        obtain ⟨k, hk₁, hk₂⟩ := F.I.directed k₁ k₂
        exact ⟨k, fun l hl =>
          (h₁ l (F.I.le_trans hk₁ hl)).trans (h₂ l (F.I.le_trans hk₂ hl))⟩ }

def germMon (F : DirDiag monCat) : MonoidData where
  Carrier := Quotient (germSetoid F)
  one := Quotient.mk (germSetoid F) (fun k => some (MonoidData.one (F.obj k)))
  mul := Quotient.lift₂
    (fun s t => Quotient.mk (germSetoid F) (fun k => omul (F.obj k) (s k) (t k)))
    (fun s t s' t' hs ht => Quotient.sound (by
      obtain ⟨k₁, h₁⟩ := hs
      obtain ⟨k₂, h₂⟩ := ht
      obtain ⟨k, hk₁, hk₂⟩ := F.I.directed k₁ k₂
      refine ⟨k, fun l hl => ?_⟩
      show omul (F.obj l) (s l) (t l) = omul (F.obj l) (s' l) (t' l)
      rw [h₁ l (F.I.le_trans hk₁ hl), h₂ l (F.I.le_trans hk₂ hl)]))
  one_mul := fun a => Quotient.inductionOn a fun s =>
    congrArg (Quotient.mk (germSetoid F)) (funext fun k => omul_one_left (F.obj k) (s k))
  mul_one := fun a => Quotient.inductionOn a fun s =>
    congrArg (Quotient.mk (germSetoid F)) (funext fun k => omul_one_right (F.obj k) (s k))
  mul_assoc := fun a b c => Quotient.inductionOn a fun s => Quotient.inductionOn b fun t =>
    Quotient.inductionOn c fun u =>
      congrArg (Quotient.mk (germSetoid F))
        (funext fun k => omul_assoc (F.obj k) (s k) (t k) (u k))

noncomputable def germ (F : DirDiag monCat) (i : F.I.Idx) (x : MonoidData.Carrier (F.obj i)) :
    (k : F.I.Idx) → Option (MonoidData.Carrier (F.obj k)) :=
  fun k => @dite _ (F.I.le i k) (Classical.propDecidable _)
    (fun h => some (MonHom.toFun (F.map h) x)) (fun _ => none)

theorem germ_pos (F : DirDiag monCat) (i : F.I.Idx) (x : MonoidData.Carrier (F.obj i))
    (k : F.I.Idx) (h : F.I.le i k) : germ F i x k = some (MonHom.toFun (F.map h) x) := by
  unfold germ
  exact dif_pos h

noncomputable def germHom (F : DirDiag monCat) (i : F.I.Idx) : MonHom (F.obj i) (germMon F) where
  toFun := fun x => Quotient.mk (germSetoid F) (germ F i x)
  map_one := Quotient.sound ⟨i, fun k hk => by
    rw [germ_pos F i _ k hk]
    exact congrArg some (MonHom.map_one (F.map hk))⟩
  map_mul := fun a b => Quotient.sound ⟨i, fun k hk => by
    show germ F i _ k = omul (F.obj k) (germ F i a k) (germ F i b k)
    rw [germ_pos F i _ k hk, germ_pos F i a k hk, germ_pos F i b k hk]
    exact congrArg some (MonHom.map_mul (F.map hk) a b)⟩

theorem germ_comm (F : DirDiag monCat) {i j : F.I.Idx} (h : F.I.le i j)
    (x : MonoidData.Carrier (F.obj i)) :
    Quotient.mk (germSetoid F) (germ F j (MonHom.toFun (F.map h) x)) =
      Quotient.mk (germSetoid F) (germ F i x) := by
  refine Quotient.sound ⟨j, fun k hk => ?_⟩
  rw [germ_pos F j _ k hk, germ_pos F i x k (F.I.le_trans h hk)]
  have e := congrArg MonHom.toFun (F.map_comp h hk)
  exact congrArg some (congrFun e x).symm

noncomputable def germCocone (F : DirDiag monCat) : Cocone monCat F where
  apex := germMon F
  ι := fun i => germHom F i
  comm := fun {_ _} h => monhom_ext _ _ (funext fun x => germ_comm F h x)

theorem mon_colim_eq (F : DirDiag monCat) (c : Cocone monCat F) (hc : IsColimit monCat F c)
    (i j : F.I.Idx) (x : MonoidData.Carrier (F.obj i)) (y : MonoidData.Carrier (F.obj j))
    (h : MonHom.toFun (c.ι i) x = MonHom.toFun (c.ι j) y) :
    ∃ (k : F.I.Idx) (hi : F.I.le i k) (hj : F.I.le j k),
      MonHom.toFun (F.map hi) x = MonHom.toFun (F.map hj) y := by
  obtain ⟨m, hm, _⟩ := hc (germCocone F)
  have a1 : MonHom.toFun m (MonHom.toFun (c.ι i) x) = Quotient.mk (germSetoid F) (germ F i x) :=
    congrFun (congrArg MonHom.toFun (hm i)) x
  have a2 : MonHom.toFun m (MonHom.toFun (c.ι j) y) = Quotient.mk (germSetoid F) (germ F j y) :=
    congrFun (congrArg MonHom.toFun (hm j)) y
  have e1 : Quotient.mk (germSetoid F) (germ F i x) = Quotient.mk (germSetoid F) (germ F j y) := by
    rw [← a1, ← a2, h]
  obtain ⟨k₀, hk₀⟩ := Quotient.exact e1
  obtain ⟨k₁, hik₁, hjk₁⟩ := F.I.directed i j
  obtain ⟨k, hk₁k, hk₀k⟩ := F.I.directed k₁ k₀
  have e2 := hk₀ k hk₀k
  rw [germ_pos F i x k (F.I.le_trans hik₁ hk₁k), germ_pos F j y k (F.I.le_trans hjk₁ hk₁k)] at e2
  exact ⟨k, F.I.le_trans hik₁ hk₁k, F.I.le_trans hjk₁ hk₁k, Option.some.inj e2⟩

def imgMon (F : DirDiag monCat) (c : Cocone monCat F) : MonoidData where
  Carrier := {y : MonoidData.Carrier c.apex //
    ∃ (i : F.I.Idx) (x : MonoidData.Carrier (F.obj i)), MonHom.toFun (c.ι i) x = y}
  one := ⟨MonoidData.one c.apex, F.I.base, MonoidData.one (F.obj F.I.base),
    MonHom.map_one (c.ι F.I.base)⟩
  mul := fun a b => ⟨MonoidData.mul c.apex a.1 b.1, by
    obtain ⟨i, x, hx⟩ := a.2
    obtain ⟨j, y, hy⟩ := b.2
    obtain ⟨k, hi, hj⟩ := F.I.directed i j
    have e1 : MonHom.toFun (c.ι k) (MonHom.toFun (F.map hi) x) = MonHom.toFun (c.ι i) x :=
      congrFun (congrArg MonHom.toFun (c.comm hi)) x
    have e2 : MonHom.toFun (c.ι k) (MonHom.toFun (F.map hj) y) = MonHom.toFun (c.ι j) y :=
      congrFun (congrArg MonHom.toFun (c.comm hj)) y
    refine ⟨k, MonoidData.mul (F.obj k) (MonHom.toFun (F.map hi) x) (MonHom.toFun (F.map hj) y), ?_⟩
    exact (MonHom.map_mul (c.ι k) _ _).trans (by rw [e1, e2, hx, hy])⟩
  one_mul := fun a => Subtype.ext (MonoidData.one_mul c.apex a.1)
  mul_one := fun a => Subtype.ext (MonoidData.mul_one c.apex a.1)
  mul_assoc := fun a b c' => Subtype.ext (MonoidData.mul_assoc c.apex a.1 b.1 c'.1)

def imgHom (F : DirDiag monCat) (c : Cocone monCat F) (i : F.I.Idx) :
    MonHom (F.obj i) (imgMon F c) where
  toFun := fun x => ⟨MonHom.toFun (c.ι i) x, i, x, rfl⟩
  map_one := Subtype.ext (MonHom.map_one (c.ι i))
  map_mul := fun a b => Subtype.ext (MonHom.map_mul (c.ι i) a b)

def imgCocone (F : DirDiag monCat) (c : Cocone monCat F) : Cocone monCat F where
  apex := imgMon F c
  ι := fun i => imgHom F c i
  comm := fun {_ _} h => monhom_ext _ _
    (funext fun x => Subtype.ext (congrFun (congrArg MonHom.toFun (c.comm h)) x))

def imgIncl (F : DirDiag monCat) (c : Cocone monCat F) : MonHom (imgMon F c) c.apex :=
  ⟨fun a => a.1, rfl, fun _ _ => rfl⟩

theorem mon_colim_surj (F : DirDiag monCat) (c : Cocone monCat F) (hc : IsColimit monCat F c)
    (y : MonoidData.Carrier c.apex) :
    ∃ (i : F.I.Idx) (x : MonoidData.Carrier (F.obj i)), MonHom.toFun (c.ι i) x = y := by
  obtain ⟨m, hm, _⟩ := hc (imgCocone F c)
  obtain ⟨m0, _, huq⟩ := hc c
  have e1 : monCat.comp (imgIncl F c) m = m0 := by
    refine huq _ (fun i => ?_)
    apply monhom_ext
    funext x
    have a := congrFun (congrArg MonHom.toFun (hm i)) x
    exact congrArg Subtype.val a
  have e2 : monCat.id c.apex = m0 := huq _ (fun i => rfl)
  have e3 : (MonHom.toFun m y).1 = y := congrFun (congrArg MonHom.toFun (e1.trans e2.symm)) y
  obtain ⟨i, x, hx⟩ := (MonHom.toFun m y).2
  exact ⟨i, x, hx.trans e3⟩

theorem forget_preserves : PreservesFilteredColimits freeMonAdj.R := by
  intro F c hc d
  choose idx elt hspec using mon_colim_surj F c hc
  have dcomm : ∀ {i j : F.I.Idx} (h : F.I.le i j) (x : MonoidData.Carrier (F.obj i)),
      d.ι j (MonHom.toFun (F.map h) x) = d.ι i x := fun h x => congrFun (d.comm h) x
  have dwell : ∀ (i j : F.I.Idx) (x : MonoidData.Carrier (F.obj i))
      (y : MonoidData.Carrier (F.obj j)),
      MonHom.toFun (c.ι i) x = MonHom.toFun (c.ι j) y → d.ι i x = d.ι j y := by
    intro i j x y h
    obtain ⟨k, hi, hj, hk⟩ := mon_colim_eq F c hc i j x y h
    rw [← dcomm hi x, ← dcomm hj y, hk]
  refine ⟨fun y => d.ι (idx y) (elt y), ?_, ?_⟩
  · intro i
    funext x
    exact dwell _ i _ x (hspec (MonHom.toFun (c.ι i) x))
  · intro m' hm'
    funext y
    have a : m' (MonHom.toFun (c.ι (idx y)) (elt y)) = d.ι (idx y) (elt y) :=
      congrFun (hm' (idx y)) (elt y)
    rw [hspec y] at a
    exact a

def propCocone (F : DirDiag setCat) : Cocone setCat F where
  apex := Prop
  ι := fun _ _ => True
  comm := fun _ => rfl

theorem set_colim_surj (F : DirDiag setCat) (c : Cocone setCat F) (hc : IsColimit setCat F c)
    (y : c.apex) : ∃ (i : F.I.Idx) (x : F.obj i), c.ι i x = y := by
  obtain ⟨m0, _, huq⟩ := hc (propCocone F)
  have e1 : (fun _ => True : c.apex → Prop) = m0 := huq (fun _ => True) (fun i => rfl)
  have e2 : (fun y => ∃ (i : F.I.Idx) (x : F.obj i), c.ι i x = y) = m0 :=
    huq _ (fun i => funext fun x => propext ⟨fun _ => trivial, fun _ => ⟨i, x, rfl⟩⟩)
  have e3 : (∃ (i : F.I.Idx) (x : F.obj i), c.ι i x = y) = True := congrFun (e2.trans e1.symm) y
  rw [e3]
  trivial

def sgermSetoid (F : DirDiag setCat) : Setoid ((k : F.I.Idx) → Option (F.obj k)) where
  r := fun s t => ∃ k₀ : F.I.Idx, ∀ k, F.I.le k₀ k → s k = t k
  iseqv :=
    { refl := fun _ => ⟨F.I.base, fun _ _ => rfl⟩
      symm := fun ⟨k₀, h⟩ => ⟨k₀, fun k hk => (h k hk).symm⟩
      trans := fun ⟨k₁, h₁⟩ ⟨k₂, h₂⟩ => by
        obtain ⟨k, hk₁, hk₂⟩ := F.I.directed k₁ k₂
        exact ⟨k, fun l hl =>
          (h₁ l (F.I.le_trans hk₁ hl)).trans (h₂ l (F.I.le_trans hk₂ hl))⟩ }

noncomputable def sgerm (F : DirDiag setCat) (i : F.I.Idx) (x : F.obj i) :
    (k : F.I.Idx) → Option (F.obj k) :=
  fun k => @dite _ (F.I.le i k) (Classical.propDecidable _)
    (fun h => some (F.map h x)) (fun _ => none)

theorem sgerm_pos (F : DirDiag setCat) (i : F.I.Idx) (x : F.obj i)
    (k : F.I.Idx) (h : F.I.le i k) : sgerm F i x k = some (F.map h x) := by
  unfold sgerm
  exact dif_pos h

theorem sgerm_comm (F : DirDiag setCat) {i j : F.I.Idx} (h : F.I.le i j) (x : F.obj i) :
    Quotient.mk (sgermSetoid F) (sgerm F j (F.map h x)) =
      Quotient.mk (sgermSetoid F) (sgerm F i x) := by
  refine Quotient.sound ⟨j, fun k hk => ?_⟩
  rw [sgerm_pos F j _ k hk, sgerm_pos F i x k (F.I.le_trans h hk)]
  exact congrArg some (congrFun (F.map_comp h hk) x).symm

noncomputable def sgermCocone (F : DirDiag setCat) : Cocone setCat F where
  apex := Quotient (sgermSetoid F)
  ι := fun i x => Quotient.mk (sgermSetoid F) (sgerm F i x)
  comm := fun {_ _} h => funext fun x => sgerm_comm F h x

theorem set_colim_eq (F : DirDiag setCat) (c : Cocone setCat F) (hc : IsColimit setCat F c)
    (i j : F.I.Idx) (x : F.obj i) (y : F.obj j) (h : c.ι i x = c.ι j y) :
    ∃ (k : F.I.Idx) (hi : F.I.le i k) (hj : F.I.le j k), F.map hi x = F.map hj y := by
  obtain ⟨m, hm, _⟩ := hc (sgermCocone F)
  have a1 : m (c.ι i x) = Quotient.mk (sgermSetoid F) (sgerm F i x) := congrFun (hm i) x
  have a2 : m (c.ι j y) = Quotient.mk (sgermSetoid F) (sgerm F j y) := congrFun (hm j) y
  have e1 : Quotient.mk (sgermSetoid F) (sgerm F i x) =
      Quotient.mk (sgermSetoid F) (sgerm F j y) := by
    rw [← a1, ← a2, h]
  obtain ⟨k₀, hk₀⟩ := Quotient.exact e1
  obtain ⟨k₁, hik₁, hjk₁⟩ := F.I.directed i j
  obtain ⟨k, hk₁k, hk₀k⟩ := F.I.directed k₁ k₀
  have e2 := hk₀ k hk₀k
  rw [sgerm_pos F i x k (F.I.le_trans hik₁ hk₁k), sgerm_pos F j y k (F.I.le_trans hjk₁ hk₁k)] at e2
  exact ⟨k, F.I.le_trans hik₁ hk₁k, F.I.le_trans hjk₁ hk₁k, Option.some.inj e2⟩

theorem punit_compact : IsCompact setCat PUnit := by
  intro F c hc
  constructor
  · intro f
    obtain ⟨i, x, hx⟩ := set_colim_surj F c hc (f PUnit.unit)
    exact ⟨i, fun _ => x, funext fun _ => hx⟩
  · intro i j g1 g2 hg
    obtain ⟨k, hi, hj, hk⟩ := set_colim_eq F c hc i j (g1 PUnit.unit) (g2 PUnit.unit)
      (congrFun hg PUnit.unit)
    exact ⟨k, hi, hj, funext fun _ => hk⟩

def natPoset : DirectedPoset where
  Idx := Nat
  le := fun i j => i ≤ j
  le_refl := Nat.le_refl
  le_trans := fun h1 h2 => Nat.le_trans h1 h2
  base := 0
  directed := fun i j => ⟨max i j, Nat.le_max_left i j, Nat.le_max_right i j⟩

def natDiag : DirDiag setCat where
  I := natPoset
  obj := fun n => Fin n
  map := fun {_ _} h => Fin.castLE h
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

def natCocone : Cocone setCat natDiag where
  apex := Nat
  ι := fun n (x : Fin n) => x.val
  comm := fun _ => rfl

theorem natColim_aux (d : Cocone setCat natDiag) (i : ℕ) (x : Fin i) :
    d.ι (x.val + 1) (⟨x.val, Nat.lt_succ_self _⟩ : Fin (x.val + 1)) = d.ι i x := by
  have h : x.val + 1 ≤ i := x.isLt
  exact (congrFun (d.comm (i := x.val + 1) (j := i) h)
    (⟨x.val, Nat.lt_succ_self _⟩ : Fin (x.val + 1))).symm

theorem natColim : IsColimit setCat natDiag natCocone := by
  intro d
  refine ⟨fun (n : ℕ) => d.ι (n + 1) (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)), ?_, ?_⟩
  · intro i
    funext x
    exact natColim_aux d i x
  · intro m' hm'
    funext (n : ℕ)
    exact congrFun (hm' (n + 1)) (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1))

theorem nat_not_compact : ¬ IsCompact setCat Nat := by
  intro hN
  obtain ⟨i, g, hg⟩ : ∃ (i : ℕ) (g : ℕ → Fin i), (fun n => (g n).val) = (fun n : ℕ => n) :=
    (hN natDiag natCocone natColim).1 (fun n => n)
  have h1 : (g i).val = i := congrFun hg i
  have h2 := (g i).isLt
  omega

def listDiag : DirDiag monCat := mapDirDiag freeMonAdj.L natDiag

def listCocone : Cocone monCat listDiag := mapCocone freeMonAdj.L natDiag natCocone

theorem list_aux1 (M : MonoidData) (i : ℕ) (f : MonHom (freeMonObj (Fin i)) M)
    (g : ℕ → M.Carrier) (h : ∀ x : Fin i, g x.val = f.toFun [x]) :
    ∀ xs : List (Fin i), listEval g (List.map Fin.val xs) = f.toFun xs := by
  intro xs
  induction xs with
  | nil => exact f.map_one.symm
  | cons x xs ih =>
    have e : f.toFun (x :: xs) = M.mul (f.toFun [x]) (f.toFun xs) := f.map_mul [x] xs
    show M.mul (g x.val) (listEval g (List.map Fin.val xs)) = f.toFun (x :: xs)
    rw [ih, h x, e]

theorem list_aux2 (M : MonoidData) (m' : MonHom (freeMonObj ℕ) M)
    (g : ℕ → M.Carrier) (h : ∀ n : ℕ, m'.toFun [n] = g n) :
    ∀ l : List ℕ, m'.toFun l = listEval g l := by
  intro l
  induction l with
  | nil => exact m'.map_one
  | cons n l ih =>
    have e : m'.toFun (n :: l) = M.mul (m'.toFun [n]) (m'.toFun l) := m'.map_mul [n] l
    show m'.toFun (n :: l) = M.mul (g n) (listEval g l)
    rw [e, ih, h n]

theorem listColim : IsColimit monCat listDiag listCocone := by
  intro d
  obtain ⟨g, hgdef⟩ : ∃ g : ℕ → MonoidData.Carrier d.apex,
      g = fun n => MonHom.toFun (d.ι (n + 1)) [(⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1))] :=
    ⟨_, rfl⟩
  have hg1 : ∀ (i : ℕ) (x : Fin i), g x.val = MonHom.toFun (d.ι i) [x] := by
    intro i x
    rw [hgdef]
    have h : x.val + 1 ≤ i := x.isLt
    have e := congrFun (congrArg MonHom.toFun (d.comm (i := x.val + 1) (j := i) h))
      [(⟨x.val, Nat.lt_succ_self _⟩ : Fin (x.val + 1))]
    exact e.symm
  refine ⟨@Adjunction.toLeft setCat monCat freeMonAdj ℕ d.apex g, ?_, ?_⟩
  · intro i
    apply monhom_ext
    funext xs
    exact list_aux1 d.apex i (d.ι i) g (hg1 i) xs
  · intro m' hm'
    apply monhom_ext
    funext l
    refine list_aux2 d.apex m' g (fun n => ?_) l
    have a := congrFun (congrArg MonHom.toFun (hm' (n + 1)))
      [(⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1))]
    rw [hgdef]
    exact a

theorem list_not_compact : ¬ IsCompact monCat (freeMonAdj.L.obj Nat) := by
  intro hN
  obtain ⟨i, g, hg⟩ : ∃ (i : ℕ) (g : MonHom (freeMonObj ℕ) (freeMonObj (Fin i))),
      monCat.comp (listCocone.ι i) g = monCat.id (freeMonObj ℕ) :=
    (hN listDiag listCocone listColim).1 (monCat.id (freeMonObj ℕ))
  have e' : List.map Fin.val (g.toFun [i]) = [i] := congrFun (congrArg MonHom.toFun hg) [i]
  cases hgi : g.toFun [i] with
  | nil =>
    rw [hgi] at e'
    exact (List.cons_ne_nil i []) e'.symm
  | cons y ys =>
    rw [hgi] at e'
    have h1 : Fin.val y = i := (List.cons.inj e').1
    have h2 := y.isLt
    omega

theorem main' : 
    (∀ (C D : SmallCat) (adj : Adjunction C D),
      PreservesFilteredColimits adj.R →
      ∀ X : C.Obj, IsCompact C X → IsCompact D (adj.L.obj X)) ∧
    (∀ (C : SmallCat),
      (∀ I : C.Obj, IsInitial C I → IsCompact C I) ∧
      (∀ A B S : C.Obj, IsCompact C A → IsCompact C B →
        IsBinaryCoproduct C A B S → IsCompact C S) ∧
      (∀ (A B Q : C.Obj) (u v : C.Hom A B), IsCompact C A → IsCompact C B →
        IsCoequalizer C A B Q u v → IsCompact C Q) ∧
      (∀ (A B K P : C.Obj) (f : C.Hom K A) (g : C.Hom K B),
        IsCompact C A → IsCompact C B → IsCompact C K →
        IsPushout C A B K P f g → IsCompact C P) ∧
      (∀ X Y : C.Obj, IsCompact C Y → IsRetract C X Y → IsCompact C X)) ∧
    (∀ (C D : SmallCat) (adj : Adjunction C D) (S : C.Obj → Prop),
      PreservesFilteredColimits adj.R →
      (∀ G : C.Obj, S G → IsCompact C G) →
      GeneratedByFilteredColimits D (FinColimClosure D (ImagePred adj.L S)) →
      ∀ X : D.Obj,
        IsCompact D X ↔ IsRetractOfClass D (FinColimClosure D (ImagePred adj.L S)) X) ∧
    (PreservesFilteredColimits freeMonAdj.R ∧
     IsCompact setCat PUnit ∧
     IsCompact monCat (freeMonAdj.L.obj PUnit) ∧
     ¬ IsCompact setCat Nat ∧
     ¬ IsCompact monCat (freeMonAdj.L.obj Nat))
    := by
  exact ⟨part1,
    fun C => ⟨initial_compact C, fun A B S hA hB hS => coprod_compact C A B S hA hB hS,
      fun A B Q u v hA hB hQ => coeq_compact C A B Q u v hA hB hQ,
      fun A B K P f g hA hB hK hP => pushout_compact C A B K P f g hA hB hK hP,
      fun X Y hY h => retract_compact C X Y hY h⟩,
    fun C D adj S hR hS hgen X => part3 C D adj S hR hS hgen X,
    forget_preserves, punit_compact,
    part1 setCat monCat freeMonAdj forget_preserves PUnit punit_compact,
    nat_not_compact, list_not_compact⟩

end OMA.MO468629

theorem OMA.solution : type_of% @OMA.S_mo_468629.main := by
  exact OMA.MO468629.main'
