import OMAStatements.S_mo_56728
import Mathlib

namespace OMA.MO56728

open OMA.S_mo_56728

open OMA.S_mo_56728

theorem other_ne : ∀ u : Fin 3, u ≠ otherVar u := by decide

theorem third_ne : ∀ u v : Fin 3, thirdVar u v ≠ u ∧ thirdVar u v ≠ v := by decide

def Tail {B : Type} (R : B → B → Prop) : ℕ → B → Prop
  | 0, x => ¬ R x x ∧ ¬ ∃ b, R x b
  | n + 1, x => ∃ b, ¬ R b b ∧ R x b ∧ Tail R n b

theorem tail_zero {B : Type} (R : B → B → Prop) (x : B) :
    Tail R 0 x ↔ (¬ R x x ∧ ¬ ∃ b, R x b) := Iff.rfl

theorem tail_succ {B : Type} (R : B → B → Prop) (n : ℕ) (x : B) :
    Tail R (n + 1) x ↔ ∃ b, ¬ R b b ∧ R x b ∧ Tail R n b := Iff.rfl

theorem eval_tail {B : Type} (R : B → B → Prop) :
    ∀ (n : ℕ) (u v : Fin 3) (ρ : Fin 3 → B), u ≠ v →
      (evalBin R ρ (tailFormula n u v) ↔ Tail R n (ρ u)) := by
  intro n
  induction n with
  | zero =>
    intro u v ρ h
    rw [tail_zero]
    simp only [tailFormula, evalBin, Function.update_self, Function.update_of_ne h]
  | succ n ih =>
    intro u v ρ h
    have key : ∀ a : B, evalBin R (Function.update ρ v a) (tailFormula n v u) ↔ Tail R n a := by
      intro a
      have h2 := ih v u (Function.update ρ v a) (Ne.symm h)
      rwa [Function.update_self] at h2
    rw [tail_succ]
    simp only [tailFormula, evalBin, Function.update_self, Function.update_of_ne h, key]

theorem eval_edge {B : Type} (R : B → B → Prop) (u v : Fin 3) (ρ : Fin 3 → B) :
    evalBin R ρ (edgeFormula u v) ↔ ∃ w, ¬ R w w ∧ R (ρ u) w ∧ R w (ρ v) := by
  obtain ⟨h1, h2⟩ := third_ne u v
  simp only [edgeFormula, evalBin, Function.update_self, Function.update_of_ne (Ne.symm h1),
    Function.update_of_ne (Ne.symm h2)]

theorem upd_comp {A B : Type} (f : A → B) (ρ : Fin 3 → A) (v : Fin 3) (a : A) :
    (fun i => f (Function.update ρ v a i)) = Function.update (fun i => f (ρ i)) v (f a) := by
  funext i
  by_cases h : i = v
  · subst h
    simp only [Function.update_self]
  · simp only [Function.update_of_ne h]

theorem back_ind {B : Type} (R : B → B → Prop) :
    ∀ (φ : FO3BinUn) (σ : Fin 3 → {x : B // R x x}),
      evalBin R (fun i => (σ i).1) (transInner φ) ↔
        evalBinUn (fun a b : {x : B // R x x} => ∃ w, ¬ R w w ∧ R a.1 w ∧ R w b.1)
          (fun k (a : {x : B // R x x}) => Tail R (k + 2) a.1) σ φ := by
  intro φ
  induction φ with
  | rel u v =>
    intro σ
    simp only [transInner]
    rw [eval_edge]
    exact Iff.rfl
  | un k u =>
    intro σ
    simp only [transInner]
    rw [eval_tail R _ _ _ _ (other_ne u)]
    exact Iff.rfl
  | not φ ih =>
    intro σ
    simp only [transInner, evalBin, evalBinUn]
    rw [ih σ]
  | and φ ψ ih1 ih2 =>
    intro σ
    simp only [transInner, evalBin, evalBinUn]
    rw [ih1 σ, ih2 σ]
  | ex v φ ih =>
    intro σ
    simp only [transInner, evalBin, evalBinUn, Function.update_self]
    constructor
    · rintro ⟨a, ha, h⟩
      refine ⟨⟨a, ha⟩, (ih _).mp ?_⟩
      have e := upd_comp (Subtype.val : {x : B // R x x} → B) σ v ⟨a, ha⟩
      rw [e]
      exact h
    · rintro ⟨a, h⟩
      have h2 := (ih (Function.update σ v a)).mpr h
      have e := upd_comp (Subtype.val : {x : B // R x x} → B) σ v a
      rw [e] at h2
      exact ⟨a.1, a.2, h2⟩

def Rb {A : Type} (E : A → A → Prop) (P : ℕ → A → Prop) (N : ℕ) :
    A ⊕ (A × A) ⊕ Fin (N + 1) → A ⊕ (A × A) ⊕ Fin (N + 1) → Prop
  | .inl a, .inl b => a = b
  | .inl a, .inr (.inl p) => p.1 = a ∧ E p.1 p.2
  | .inl a, .inr (.inr r) => ∃ k, r.val = k + 1 ∧ P k a
  | .inr (.inl p), .inl b => p.2 = b
  | .inr (.inl _), .inr (.inl _) => False
  | .inr (.inl _), .inr (.inr _) => False
  | .inr (.inr _), .inl _ => False
  | .inr (.inr _), .inr (.inl _) => False
  | .inr (.inr r), .inr (.inr s) => r.val = s.val + 1

theorem rb_inl {A : Type} (E : A → A → Prop) (P : ℕ → A → Prop) (N : ℕ) (a : A) :
    Rb E P N (Sum.inl a) (Sum.inl a) := by
  show a = a
  rfl

theorem rb_loop {A : Type} (E : A → A → Prop) (P : ℕ → A → Prop) (N : ℕ)
    (x : A ⊕ (A × A) ⊕ Fin (N + 1)) : Rb E P N x x ↔ ∃ a, x = Sum.inl a := by
  rcases x with a | p | r
  · exact ⟨fun _ => ⟨a, rfl⟩, fun _ => rb_inl E P N a⟩
  · constructor
    · intro h
      exact False.elim h
    · rintro ⟨a, h⟩
      cases h
  · constructor
    · intro h
      have h' : r.val = r.val + 1 := h
      omega
    · rintro ⟨a, h⟩
      cases h

theorem rb_edge {A : Type} (E : A → A → Prop) (P : ℕ → A → Prop) (N : ℕ) (a b : A) :
    (∃ w, ¬ Rb E P N w w ∧ Rb E P N (Sum.inl a) w ∧ Rb E P N w (Sum.inl b)) ↔ E a b := by
  constructor
  · rintro ⟨w, h1, h2, h3⟩
    rcases w with c | p | r
    · exact absurd (rb_inl E P N c) h1
    · have h2' : p.1 = a ∧ E p.1 p.2 := h2
      have h3' : p.2 = b := h3
      rw [← h2'.1, ← h3']
      exact h2'.2
    · exact False.elim h3
  · intro h
    refine ⟨Sum.inr (Sum.inl (a, b)), ?_, ?_, ?_⟩
    · intro hh
      exact False.elim hh
    · exact ⟨rfl, h⟩
    · show b = b
      rfl

theorem rb_tail_chain {A : Type} (E : A → A → Prop) (P : ℕ → A → Prop) (N : ℕ) :
    ∀ (m : ℕ) (r : Fin (N + 1)), Tail (Rb E P N) m (Sum.inr (Sum.inr r)) ↔ m = r.val := by
  intro m
  induction m with
  | zero =>
    intro r
    have hr := r.isLt
    rw [tail_zero]
    constructor
    · rintro ⟨-, h⟩
      by_contra hne
      apply h
      refine ⟨Sum.inr (Sum.inr ⟨r.val - 1, by omega⟩), ?_⟩
      show r.val = (r.val - 1) + 1
      omega
    · intro h
      constructor
      · intro hh
        have hh' : r.val = r.val + 1 := hh
        omega
      · rintro ⟨b, hb⟩
        rcases b with c | p | s
        · exact hb
        · exact hb
        · have hb' : r.val = s.val + 1 := hb
          omega
  | succ m ih =>
    intro r
    have hr := r.isLt
    rw [tail_succ]
    constructor
    · rintro ⟨b, -, hb, ht⟩
      rcases b with c | p | s
      · exact False.elim hb
      · exact False.elim hb
      · have hb' : r.val = s.val + 1 := hb
        have h3 := (ih s).mp ht
        omega
    · intro h
      refine ⟨Sum.inr (Sum.inr ⟨m, by omega⟩), ?_, ?_, (ih _).mpr rfl⟩
      · intro hh
        have hh' : m = m + 1 := hh
        omega
      · show r.val = m + 1
        omega

theorem rb_tail_dom {A : Type} (E : A → A → Prop) (P : ℕ → A → Prop) (N : ℕ) (k : ℕ) (a : A) :
    Tail (Rb E P N) (k + 2) (Sum.inl a) ↔ k < N ∧ P k a := by
  rw [tail_succ]
  constructor
  · rintro ⟨b, hb1, hb2, ht⟩
    rcases b with c | p | r
    · exact absurd (rb_inl E P N c) hb1
    · rw [tail_succ] at ht
      obtain ⟨b', hb1', hb2', -⟩ := ht
      rcases b' with c | q | s
      · exact absurd (rb_inl E P N c) hb1'
      · exact False.elim hb2'
      · exact False.elim hb2'
    · have hb2' : ∃ k', r.val = k' + 1 ∧ P k' a := hb2
      obtain ⟨k', hk1, hk2⟩ := hb2'
      have h3 := (rb_tail_chain E P N (k + 1) r).mp ht
      have hr := r.isLt
      have hkk : k' = k := by omega
      rw [hkk] at hk2
      exact ⟨by omega, hk2⟩
  · rintro ⟨hk, hP⟩
    refine ⟨Sum.inr (Sum.inr ⟨k + 1, by omega⟩), ?_, ?_, ?_⟩
    · intro hh
      have hh' : k + 1 = k + 1 + 1 := hh
      omega
    · exact ⟨k, rfl, hP⟩
    · exact (rb_tail_chain E P N (k + 1) _).mpr rfl

def bd : FO3BinUn → ℕ
  | .rel _ _ => 0
  | .un k _ => k + 1
  | .not φ => bd φ
  | .and φ ψ => max (bd φ) (bd ψ)
  | .ex _ φ => bd φ

theorem fwd_ind {A : Type} (E : A → A → Prop) (P : ℕ → A → Prop) (N : ℕ) :
    ∀ (φ : FO3BinUn), bd φ ≤ N → ∀ (ρ : Fin 3 → A),
      (evalBin (Rb E P N) (fun i => Sum.inl (ρ i)) (transInner φ) ↔ evalBinUn E P ρ φ) := by
  intro φ
  induction φ with
  | rel u v =>
    intro _ ρ
    simp only [transInner]
    rw [eval_edge]
    exact rb_edge E P N (ρ u) (ρ v)
  | un k u =>
    intro hb ρ
    have hk : k + 1 ≤ N := hb
    simp only [transInner]
    rw [eval_tail (Rb E P N) _ _ _ _ (other_ne u)]
    have key := rb_tail_dom E P N k (ρ u)
    constructor
    · intro h
      exact (key.mp h).2
    · intro h
      exact key.mpr ⟨hk, h⟩
  | not φ ih =>
    intro hb ρ
    simp only [transInner, evalBin, evalBinUn]
    rw [ih hb ρ]
  | and φ ψ ih1 ih2 =>
    intro hb ρ
    have h1 : bd φ ≤ N := le_trans (le_max_left _ _) hb
    have h2 : bd ψ ≤ N := le_trans (le_max_right _ _) hb
    simp only [transInner, evalBin, evalBinUn]
    rw [ih1 h1 ρ, ih2 h2 ρ]
  | ex v φ ih =>
    intro hb ρ
    simp only [transInner, evalBin, evalBinUn, Function.update_self]
    constructor
    · rintro ⟨x, hx, h⟩
      obtain ⟨a, rfl⟩ := (rb_loop E P N x).mp hx
      refine ⟨a, (ih hb _).mp ?_⟩
      have e := upd_comp (Sum.inl : A → A ⊕ (A × A) ⊕ Fin (N + 1)) ρ v a
      rw [e]
      exact h
    · rintro ⟨a, h⟩
      have h2 := (ih hb (Function.update ρ v a)).mpr h
      have e := upd_comp (Sum.inl : A → A ⊕ (A × A) ⊕ Fin (N + 1)) ρ v a
      rw [e] at h2
      exact ⟨Sum.inl a, rb_inl E P N a, h2⟩

theorem sat_fwd (φ : FO3BinUn) {A : Type} (E : A → A → Prop) (P : ℕ → A → Prop) (ρ : Fin 3 → A)
    (h : evalBinUn E P ρ φ) :
    evalBin (Rb E P (bd φ)) (fun i => Sum.inl (ρ i)) (translateSat φ) := by
  simp only [translateSat, evalBin]
  exact ⟨rb_inl E P _ _, rb_inl E P _ _, rb_inl E P _ _, (fwd_ind E P (bd φ) φ le_rfl ρ).mpr h⟩

theorem sat_bwd (φ : FO3BinUn) {B : Type} (R : B → B → Prop) (ρ : Fin 3 → B)
    (h : evalBin R ρ (translateSat φ)) :
    ∃ σ : Fin 3 → {x : B // R x x},
      evalBinUn (fun a b : {x : B // R x x} => ∃ w, ¬ R w w ∧ R a.1 w ∧ R w b.1)
        (fun k (a : {x : B // R x x}) => Tail R (k + 2) a.1) σ φ := by
  simp only [translateSat, evalBin] at h
  obtain ⟨h0, h1, h2, h3⟩ := h
  have hall : ∀ i : Fin 3, R (ρ i) (ρ i) := by
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  exact ⟨fun i => ⟨ρ i, hall i⟩, (back_ind R φ (fun i => ⟨ρ i, hall i⟩)).mp h3⟩

theorem eval_embed {A : Type} (E : A → A → Prop) (P : ℕ → A → Prop) :
    ∀ (ψ : FO3Bin) (ρ : Fin 3 → A), evalBinUn E P ρ (embedBin ψ) ↔ evalBin E ρ ψ := by
  intro ψ
  induction ψ with
  | rel u v =>
    intro ρ
    exact Iff.rfl
  | not φ ih =>
    intro ρ
    simp only [embedBin, evalBin, evalBinUn]
    rw [ih ρ]
  | and φ χ ih1 ih2 =>
    intro ρ
    simp only [embedBin, evalBin, evalBinUn]
    rw [ih1 ρ, ih2 ρ]
  | ex v φ ih =>
    intro ρ
    simp only [embedBin, evalBin, evalBinUn, ih]

theorem sat_iff (φ : FO3BinUn) : SatBinUn φ ↔ SatBin (translateSat φ) := by
  constructor
  · rintro ⟨A, -, E, P, ρ, h⟩
    exact ⟨A ⊕ (A × A) ⊕ Fin (bd φ + 1), ⟨Sum.inl (ρ 0)⟩, Rb E P (bd φ),
      fun i => Sum.inl (ρ i), sat_fwd φ E P ρ h⟩
  · rintro ⟨B, -, R, ρ, h⟩
    obtain ⟨σ, hσ⟩ := sat_bwd φ R ρ h
    exact ⟨{x : B // R x x}, ⟨σ 0⟩, _, _, σ, hσ⟩

theorem main' : 
    (∀ φ : FO3BinUn, SatBinUn φ ↔ SatBin (translateSat φ)) ∧
    (∀ φ : FO3BinUn, FinSatBinUn φ ↔ FinSatBin (translateSat φ)) ∧
    (∀ φ : FO3BinUn, ValidBinUn φ ↔ ValidBin (translateValid φ)) ∧
    (∀ ψ : FO3Bin,
      (SatBin ψ ↔ SatBinUn (embedBin ψ)) ∧
      (FinSatBin ψ ↔ FinSatBinUn (embedBin ψ)) ∧
      (ValidBin ψ ↔ ValidBinUn (embedBin ψ)))
    := by
  refine ⟨sat_iff, ?_, ?_, ?_⟩
  · intro φ
    constructor
    · rintro ⟨A, hF, -, E, P, ρ, h⟩
      exact ⟨A ⊕ (A × A) ⊕ Fin (bd φ + 1), inferInstance, ⟨Sum.inl (ρ 0)⟩, Rb E P (bd φ),
        fun i => Sum.inl (ρ i), sat_fwd φ E P ρ h⟩
    · rintro ⟨B, hF, -, R, ρ, h⟩
      obtain ⟨σ, hσ⟩ := sat_bwd φ R ρ h
      exact ⟨{x : B // R x x}, Fintype.ofFinite _, ⟨σ 0⟩, _, _, σ, hσ⟩
  · intro φ
    constructor
    · intro hv A hA R ρ
      show ¬ evalBin R ρ (translateSat (FO3BinUn.not φ))
      intro hs
      obtain ⟨A', hA', E, P, ρ', hn⟩ := (sat_iff (FO3BinUn.not φ)).mpr ⟨A, hA, R, ρ, hs⟩
      exact hn (@hv A' hA' E P ρ')
    · intro hv A hA E P ρ
      by_contra hn
      obtain ⟨B, hB, R, ρ', h'⟩ := (sat_iff (FO3BinUn.not φ)).mp ⟨A, hA, E, P, ρ, hn⟩
      exact @hv B hB R ρ' h'
  · intro ψ
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rintro ⟨A, hA, R, ρ, h⟩
      exact ⟨A, hA, R, fun _ _ => True, ρ, (eval_embed R _ ψ ρ).mpr h⟩
    · rintro ⟨A, hA, E, P, ρ, h⟩
      exact ⟨A, hA, E, ρ, (eval_embed E P ψ ρ).mp h⟩
    · rintro ⟨A, hF, hA, R, ρ, h⟩
      exact ⟨A, hF, hA, R, fun _ _ => True, ρ, (eval_embed R _ ψ ρ).mpr h⟩
    · rintro ⟨A, hF, hA, E, P, ρ, h⟩
      exact ⟨A, hF, hA, E, ρ, (eval_embed E P ψ ρ).mp h⟩
    · intro hv A hA E P ρ
      exact (eval_embed E P ψ ρ).mpr (@hv A hA E ρ)
    · intro hv A hA R ρ
      exact (eval_embed R (fun _ _ => True) ψ ρ).mp (@hv A hA R (fun _ _ => True) ρ)

end OMA.MO56728

theorem OMA.solution : type_of% @OMA.S_mo_56728.main := by
  exact OMA.MO56728.main'
