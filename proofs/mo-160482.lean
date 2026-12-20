import OMAStatements.S_mo_160482
import Mathlib

namespace OMA.MO160482

open OMA.S_mo_160482

open OMA.S_mo_160482

open OMA.S_mo_160482
theorem main' : 
    ∀ (s4 : Bool) (p : F),
    Der s4 p ↔ ∀ M : MatrixModel, admissible s4 M → reduced M → M.D (val M p)
    := by
  intro s4 p
  constructor
  · intro h M hM _
    obtain ⟨h1, h2, h3, h4⟩ := hM
    induction h with
    | ax hax => exact h1 _ hax
    | mp _ _ ih1 ih2 => exact h2 _ _ ih1 ih2
    | nec _ ih => exact h3 _ ih
    | gen x _ ih => exact h4 x _ ih
  · intro h
    let T : MatrixModel := ⟨F, F.atom, F.neg, F.arr, F.box, F.univ, Der s4⟩
    have valT : ∀ q : F, val T q = q := by
      intro q
      induction q with
      | atom k l => rfl
      | neg q ih => exact congrArg F.neg ih
      | arr q r ih1 ih2 => exact congrArg₂ F.arr ih1 ih2
      | box q ih => exact congrArg F.box ih
      | univ x q ih => exact congrArg (F.univ x) ih
    obtain ⟨s, hs⟩ : ∃ s : Setoid F, ∀ a b : F, s.r a b ↔ ∀ c : List Frame, Der s4 (run T c a) ↔ Der s4 (run T c b) :=
      ⟨⟨fun a b => ∀ c : List Frame, Der s4 (run T c a) ↔ Der s4 (run T c b), ⟨fun a c => Iff.rfl, fun h1 c => (h1 c).symm, fun h1 h2 c => (h1 c).trans (h2 c)⟩⟩, fun a b => Iff.rfl⟩
    have step : ∀ (fr : Frame) (a b : F), s.r a b → s.r (act T a fr) (act T b fr) := fun fr a b h1 => (hs _ _).mpr (fun c => (hs a b).mp h1 (fr :: c))
    have hneg : ∀ a b : F, s.r a b → s.r (F.neg a) (F.neg b) := fun a b h1 => step Frame.n a b h1
    have hbox : ∀ a b : F, s.r a b → s.r (F.box a) (F.box b) := fun a b h1 => step Frame.b a b h1
    have huniv : ∀ (x : Nat) (a b : F), s.r a b → s.r (F.univ x a) (F.univ x b) := fun x a b h1 => step (Frame.u x) a b h1
    have harrL : ∀ q a b : F, s.r a b → s.r (F.arr a q) (F.arr b q) := by
      intro q a b h1
      have h2 := step (Frame.left q) a b h1
      have e : ∀ a : F, act T a (Frame.left q) = F.arr a q := fun a => congrArg (F.arr a) (valT q)
      rw [e, e] at h2
      exact h2
    have harrR : ∀ q a b : F, s.r a b → s.r (F.arr q a) (F.arr q b) := by
      intro q a b h1
      have h2 := step (Frame.right q) a b h1
      have e : ∀ a : F, act T a (Frame.right q) = F.arr q a := fun a => congrArg (fun z => F.arr z a) (valT q)
      rw [e, e] at h2
      exact h2
    have harr : ∀ a a2 b b2 : F, s.r a a2 → s.r b b2 → s.r (F.arr a b) (F.arr a2 b2) := fun a a2 b b2 h1 h2 => s.iseqv.trans (harrL b a a2 h1) (harrR a2 b b2 h2)
    obtain ⟨M, π, hπ, e1, e2, e3, e4, e5, e6, e7⟩ : ∃ (M : MatrixModel) (π : F → M.A), (∀ y : M.A, ∃ a, π a = y) ∧ (∀ k l, M.pred k l = π (F.atom k l)) ∧ (∀ a, M.N (π a) = π (F.neg a)) ∧ (∀ a b, M.I (π a) (π b) = π (F.arr a b)) ∧ (∀ a, M.B (π a) = π (F.box a)) ∧ (∀ x a, M.U x (π a) = π (F.univ x a)) ∧ (∀ a, M.D (π a) ↔ Der s4 a) ∧ (∀ a b, s.r a b → π a = π b) :=
      ⟨⟨Quotient s, fun k l => Quotient.mk s (F.atom k l), Quotient.map F.neg (fun a b h1 => hneg a b h1), Quotient.map₂ F.arr (fun a a2 h1 b b2 h2 => harr a a2 b b2 h1 h2), Quotient.map F.box (fun a b h1 => hbox a b h1), fun x => Quotient.map (F.univ x) (fun a b h1 => huniv x a b h1), Quotient.lift (Der s4) (fun a b h1 => propext ((hs a b).mp h1 []))⟩, Quotient.mk s, fun y => Quotient.exists_rep y, fun k l => rfl, fun a => rfl, fun a b => rfl, fun a => rfl, fun x a => rfl, fun a => Iff.rfl, fun a b h1 => Quotient.sound h1⟩
    have valM : ∀ q : F, val M q = π q := by
      intro q
      induction q with
      | atom k l => exact e1 k l
      | neg q ih =>
        show M.N (val M q) = π (F.neg q)
        rw [ih, e2]
      | arr q r ih1 ih2 =>
        show M.I (val M q) (val M r) = π (F.arr q r)
        rw [ih1, ih2, e3]
      | box q ih =>
        show M.B (val M q) = π (F.box q)
        rw [ih, e4]
      | univ x q ih =>
        show M.U x (val M q) = π (F.univ x q)
        rw [ih, e5]
    have actM : ∀ (fr : Frame) (a : F), act M (π a) fr = π (act T a fr) := by
      intro fr a
      cases fr with
      | n => exact e2 a
      | b => exact e4 a
      | u x => exact e5 x a
      | left q =>
        show M.I (π a) (val M q) = π (F.arr a (val T q))
        rw [valM, valT, e3]
      | right q =>
        show M.I (val M q) (π a) = π (F.arr (val T q) a)
        rw [valM, valT, e3]
    have runM : ∀ (c : List Frame) (a : F), run M c (π a) = π (run T c a) := by
      intro c
      induction c with
      | nil =>
        intro a
        rfl
      | cons fr c ih =>
        intro a
        show run M c (act M (π a) fr) = π (run T c (act T a fr))
        rw [actM, ih]
    have hadm : admissible s4 M := by
      refine ⟨fun q hq => ?_, fun a b => ?_, fun a => ?_, fun x a => ?_⟩
      · rw [valM]
        exact (e6 q).mpr (Der.ax hq)
      · obtain ⟨a, rfl⟩ := hπ a
        obtain ⟨b, rfl⟩ := hπ b
        intro k1 k2
        rw [e3] at k1
        exact (e6 b).mpr (Der.mp ((e6 _).mp k1) ((e6 a).mp k2))
      · obtain ⟨a, rfl⟩ := hπ a
        intro k1
        rw [e4]
        exact (e6 _).mpr (Der.nec ((e6 a).mp k1))
      · obtain ⟨a, rfl⟩ := hπ a
        intro k1
        rw [e5]
        exact (e6 _).mpr (Der.gen x ((e6 a).mp k1))
    have hred : reduced M := by
      intro a b
      obtain ⟨a, rfl⟩ := hπ a
      obtain ⟨b, rfl⟩ := hπ b
      intro k
      apply e7
      rw [hs]
      intro c
      have k2 := k c
      rw [runM, runM] at k2
      exact ((e6 _).symm.trans k2).trans (e6 _)
    have h3 := h M hadm hred
    rw [valM] at h3
    exact (e6 p).mp h3

end OMA.MO160482

theorem OMA.solution : type_of% @OMA.S_mo_160482.main := by
  exact OMA.MO160482.main'
