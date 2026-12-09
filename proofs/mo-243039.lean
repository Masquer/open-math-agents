import OMAStatements.S_mo_243039
import Mathlib

namespace OMA.MO243039

open OMA.S_mo_243039

theorem sieve_ext {C : SmallCat} {A : C.Obj} (S R : Sieve C A)
    (h : ∀ (B : C.Obj) (f : C.Hom B A), S.mem f ↔ R.mem f) : S = R := by
  obtain ⟨m, d⟩ := S
  obtain ⟨m', d'⟩ := R
  have e : @m = @m' := by
    funext B f
    exact propext (h B f)
  subst e
  rfl

theorem top_pull {C : SmallCat} {A B : C.Obj} (g : C.Hom B A) :
    Sieve.pullback g (Sieve.top C A) = Sieve.top C B :=
  sieve_ext _ _ (fun _ _ => Iff.rfl)

def topElt {C : SmallCat} (J : GrothendieckTopology C) (A : C.Obj) : J.toCoverage.psh.obj A :=
  ⟨Sieve.top C A, J.top_mem A⟩

theorem map_top {C : SmallCat} (J : GrothendieckTopology C) {A B : C.Obj} (g : C.Hom B A) :
    J.toCoverage.psh.map g (topElt J A) = topElt J B :=
  Subtype.ext (top_pull g)

theorem map_mem {C : SmallCat} (J : GrothendieckTopology C) {A B : C.Obj} (S : Sieve C A)
    (hS : J.covers A S) (f : C.Hom B A) (hf : S.mem f) :
    J.toCoverage.psh.map f (⟨S, hS⟩ : J.toCoverage.psh.obj A) = topElt J B :=
  Subtype.ext (sieve_ext _ _ (fun _ h => ⟨fun _ => trivial, fun _ => S.downward_closed h hf⟩))

theorem sub_of_trivial {C : SmallCat} (J : GrothendieckTopology C) (ht : IsTrivialTopology J)
    (A : C.Obj) (a b : J.toCoverage.psh.obj A) : a = b :=
  Subtype.ext ((ht A a.1 a.2).trans (ht A b.1 b.2).symm)

theorem part1 (C : SmallCat) (J : GrothendieckTopology C) :
    IsSheaf J.toCoverage J.toCoverage.psh ↔ IsTrivialTopology J := by
  constructor
  · intro hsheaf A S hS
    have hmatch : IsMatchingFamily J.toCoverage.psh (J.toCoverage.fam A ⟨S, hS⟩)
        (fun i => topElt J ((J.toCoverage.fam A ⟨S, hS⟩).dom i)) := by
      intro i j D u v _
      exact (map_top J u).trans (map_top J v).symm
    have key := (hsheaf A ⟨S, hS⟩ _ hmatch).2 ⟨S, hS⟩ (topElt J A)
      (fun i => map_mem J S hS i.2.1 i.2.2) (fun i => map_top J _)
    exact congrArg Subtype.val key
  · intro ht A t x hx
    exact ⟨⟨topElt J A, fun i => sub_of_trivial J ht _ _ _⟩,
      fun s₁ s₂ _ _ => sub_of_trivial J ht _ _ _⟩

theorem part2 (C : SmallCat) (J : GrothendieckTopology C)
    (hs : IsSheaf J.toCoverage J.toCoverage.psh) :
    IsTerminalInSheaves J.toCoverage J.toCoverage.psh := by
  have ht : IsTrivialTopology J := (part1 C J).mp hs
  refine ⟨hs, fun F _ =>
    ⟨⟨⟨fun A _ => topElt J A, fun g x => sub_of_trivial J ht _ _ _⟩⟩, fun α β => ?_⟩⟩
  obtain ⟨a, ha⟩ := α
  obtain ⟨b, hb⟩ := β
  have e : a = b := by
    funext A x
    exact sub_of_trivial J ht A _ _
  subst e
  rfl

def C1 : SmallCat where
  Obj := Unit
  Hom := fun _ _ => Unit
  id := fun _ => ()
  comp := fun _ _ => ()
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  assoc := fun _ _ _ => rfl

def constPsh (X : Type) : Presheaf C1 where
  obj := fun _ => X
  map := fun _ x => x
  map_id := fun _ => rfl
  map_comp := fun _ _ _ => rfl

def cov (X : Type) : FunctorialCoverage C1 where
  psh := constPsh X
  fam := fun _ _ => { Idx := Unit, dom := fun _ => (), mor := fun _ => () }
  pullback_factors := fun _ _ _ => ⟨(), (), rfl⟩

theorem all_sheaf (X : Type) (F : Presheaf C1) : IsSheaf (cov X) F := by
  intro A t x hx
  refine ⟨⟨x (), fun i => ?_⟩, fun s₁ s₂ h₁ h₂ => ?_⟩
  · exact F.map_id (x ())
  · exact ((F.map_id s₁).symm.trans (h₁ ())).trans ((h₂ ()).symm.trans (F.map_id s₂))

theorem part3 : ∃ (C : SmallCat) (T₁ T₂ : FunctorialCoverage C),
    IsSheaf T₁ T₁.psh ∧ IsSheaf T₂ T₂.psh ∧
    (∀ F : Presheaf C, IsSheaf T₁ F ↔ IsSheaf T₂ F) ∧
    IsTerminalInSheaves T₁ T₁.psh ∧ ¬ IsTerminalInSheaves T₂ T₂.psh ∧
    ¬ Nonempty (PShIso T₁.psh T₂.psh) := by
  refine ⟨C1, cov Unit, cov Bool, all_sheaf Unit _, all_sheaf Bool _,
    fun F => ⟨fun _ => all_sheaf Bool F, fun _ => all_sheaf Unit F⟩, ?_, ?_, ?_⟩
  · refine ⟨all_sheaf Unit _, fun F _ => ⟨⟨⟨fun _ _ => (), fun _ _ => rfl⟩⟩, fun α β => ?_⟩⟩
    obtain ⟨a, ha⟩ := α
    obtain ⟨b, hb⟩ := β
    have e : a = b := by
      funext A x
      rfl
    subst e
    rfl
  · intro h
    have h2 := (h.2 (constPsh Unit) (all_sheaf Bool _)).2
      ⟨fun _ _ => true, fun _ _ => rfl⟩ ⟨fun _ _ => false, fun _ _ => rfl⟩
    have h3 : true = false :=
      congrArg (fun α : PShHom (constPsh Unit) (cov Bool).psh => α.app () ()) h2
    exact Bool.false_ne_true h3.symm
  · rintro ⟨e⟩
    have h1 : e.toHom.app () (e.invHom.app () true) = true := e.right_inv () true
    have h2 : e.toHom.app () (e.invHom.app () false) = false := e.right_inv () false
    have h3 : (true : Bool) = false := h1.symm.trans h2
    exact Bool.false_ne_true h3.symm

end OMA.MO243039

open OMA.S_mo_243039 OMA.MO243039 in
theorem OMA.solution : type_of% @OMA.S_mo_243039.main := by
  exact ⟨part1, part2, part3⟩
