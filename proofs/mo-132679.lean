import OMAStatements.S_mo_132679
import Mathlib

namespace OMA.MO132679

open OMA.S_mo_132679

open OMA.S_mo_132679

theorem part1 (v : ℕ → Prop) (φ : ElemFormula) :
    evalElem v (.disj φ (.neg φ)) ∧ evalElem v (.imp φ (.conj φ φ)) := by
  constructor
  · simp only [evalElem]
    exact em _
  · simp only [evalElem]
    exact fun h => ⟨h, h⟩

theorem part2 : ∃ P : ℕ → Prop, (∀ n : ℕ, P n ∨ ¬ P n) ∧ ∀ f : ℕ → Bool, ¬ WinsChoiceEM f P := by
  refine ⟨fun n => ((Denumerable.ofNat Nat.Partrec.Code n).eval n).Dom, fun n => em _, ?_⟩
  rintro f ⟨hf, hP⟩
  have h2 : Partrec (fun _ : ℕ => (Part.some 0 : Part ℕ)) := (Computable.const 0).partrec
  have hh : Partrec (fun n : ℕ => cond (f n) (Part.none : Part ℕ) (Part.some 0)) :=
    Partrec.cond hf Partrec.none h2
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hh)
  have hof : Denumerable.ofNat Nat.Partrec.Code (Encodable.encode c) = c :=
    Denumerable.ofNat_encode c
  have key := hP (Encodable.encode c)
  simp only [hof, hc] at key
  cases hfn : f (Encodable.encode c)
  · rw [hfn] at key
    exact key.2 rfl trivial
  · rw [hfn] at key
    exact False.elim (key.1 rfl)

theorem part3a : ∃ σ : Bool → Bool, ∀ P Q : Prop, WinsChoiceId σ P Q := by
  refine ⟨fun e => e, ?_⟩
  intro P Q e
  exact (em _).symm

theorem part3b : ∀ σ : Bool → Bool → Bool, ¬ ∀ P Q : Prop, WinsChoiceContraction σ P Q := by
  intro σ h
  cases hb : σ true false
  · have h1 := h False True true false
    rw [hb] at h1
    simp at h1
  · have h1 := h True False true false
    rw [hb] at h1
    simp at h1

theorem part4 (Prov : ℕ → Prop)
    (hg : ∃ g : ℕ →. ℕ, Nat.Partrec g ∧ ∀ n : ℕ, Prov n ↔ (g n).Dom)
    (hs : ∀ c : Nat.Partrec.Code, Prov (Encodable.encode c) →
      ¬ (c.eval (Encodable.encode c)).Dom) :
    ∃ c₀ : Nat.Partrec.Code,
      ¬ (c₀.eval (Encodable.encode c₀)).Dom ∧ ¬ Prov (Encodable.encode c₀) := by
  obtain ⟨g, hgp, hgd⟩ := hg
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hgp
  have hnp : ¬ Prov (Encodable.encode c) := by
    intro hp
    apply hs c hp
    rw [hc]
    exact (hgd _).mp hp
  refine ⟨c, ?_, hnp⟩
  intro hd
  apply hnp
  apply (hgd _).mpr
  rw [← hc]
  exact hd

theorem main' : 
    (∀ (v : ℕ → Prop) (φ : ElemFormula),
      evalElem v (.disj φ (.neg φ)) ∧ evalElem v (.imp φ (.conj φ φ))) ∧
    (∃ P : ℕ → Prop, (∀ n : ℕ, P n ∨ ¬ P n) ∧ ∀ f : ℕ → Bool, ¬ WinsChoiceEM f P) ∧
    ((∃ σ : Bool → Bool, ∀ P Q : Prop, WinsChoiceId σ P Q) ∧
     (∀ σ : Bool → Bool → Bool, ¬ ∀ P Q : Prop, WinsChoiceContraction σ P Q)) ∧
    (∀ (Prov : ℕ → Prop),
      (∃ g : ℕ →. ℕ, Nat.Partrec g ∧ ∀ n : ℕ, Prov n ↔ (g n).Dom) →
      (∀ c : Nat.Partrec.Code, Prov (Encodable.encode c) →
        ¬ (c.eval (Encodable.encode c)).Dom) →
      ∃ c₀ : Nat.Partrec.Code,
        ¬ (c₀.eval (Encodable.encode c₀)).Dom ∧ ¬ Prov (Encodable.encode c₀))
    := by
  exact ⟨part1, part2, ⟨part3a, part3b⟩, part4⟩

end OMA.MO132679

theorem OMA.solution : type_of% @OMA.S_mo_132679.main := by
  exact OMA.MO132679.main'
