import OMAStatements.S_neural_code_six_neurons_5max_6
import Mathlib

namespace OMA.NEURALCODESIXNEURONS5MAX6

open OMA.S_neural_code_six_neurons_5max_6

open OMA.S_neural_code_six_neurons_5max_6

abbrev E := EuclideanSpace ℝ (Fin 3)

def HP (a b c d : ℝ) : Set E := {p | d < a * p 0 + b * p 1 + c * p 2}

theorem HP_open (a b c d : ℝ) : IsOpen (HP a b c d) := by
  have h1 : Continuous fun p : E => a * p 0 + b * p 1 + c * p 2 := by fun_prop
  exact isOpen_lt continuous_const h1

theorem HP_convex (a b c d : ℝ) : Convex ℝ (HP a b c d) := by
  intro p hp q hq s t hs ht hst
  have hp' : d < a * p 0 + b * p 1 + c * p 2 := hp
  have hq' : d < a * q 0 + b * q 1 + c * q 2 := hq
  have h := (convex_Ioi d) (Set.mem_Ioi.2 hp') (Set.mem_Ioi.2 hq') hs ht hst
  rw [Set.mem_Ioi, smul_eq_mul, smul_eq_mul] at h
  show d < a * (s • p + t • q) 0 + b * (s • p + t • q) 1 + c * (s • p + t • q) 2
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linarith

def U : Fin 6 → Set E :=
  ![HP 0 0 2 3,
    HP 0 1 0 0 ∩ (HP 0 0 1 0 ∩ HP (-1) (-1) (-1) (-1)),
    HP 1 0 0 0 ∩ HP 0 1 0 0,
    HP 0 0 2 3 ∩ (HP 0 (-1) 1 2 ∩ HP 1 0 0 0),
    HP 1 0 0 0 ∩ (HP 0 1 0 0 ∩ HP 0 0 (-1) (-2)),
    HP 1 0 0 0 ∩ (HP 0 0 1 0 ∩ HP (-1) (-1) (-1) (-1))]

theorem U_open (i : Fin 6) : IsOpen (U i) := by
  fin_cases i
  · exact (HP_open _ _ _ _)
  · exact (HP_open _ _ _ _).inter ((HP_open _ _ _ _).inter (HP_open _ _ _ _))
  · exact (HP_open _ _ _ _).inter (HP_open _ _ _ _)
  · exact (HP_open _ _ _ _).inter ((HP_open _ _ _ _).inter (HP_open _ _ _ _))
  · exact (HP_open _ _ _ _).inter ((HP_open _ _ _ _).inter (HP_open _ _ _ _))
  · exact (HP_open _ _ _ _).inter ((HP_open _ _ _ _).inter (HP_open _ _ _ _))

theorem U_convex (i : Fin 6) : Convex ℝ (U i) := by
  fin_cases i
  · exact (HP_convex _ _ _ _)
  · exact (HP_convex _ _ _ _).inter ((HP_convex _ _ _ _).inter (HP_convex _ _ _ _))
  · exact (HP_convex _ _ _ _).inter (HP_convex _ _ _ _)
  · exact (HP_convex _ _ _ _).inter ((HP_convex _ _ _ _).inter (HP_convex _ _ _ _))
  · exact (HP_convex _ _ _ _).inter ((HP_convex _ _ _ _).inter (HP_convex _ _ _ _))
  · exact (HP_convex _ _ _ _).inter ((HP_convex _ _ _ _).inter (HP_convex _ _ _ _))

def ofB (b : Fin 6 → Bool) : Finset (Fin 6) := Finset.univ.filter (fun i => b i = true)

theorem mem_ofB (b : Fin 6 → Bool) (i : Fin 6) : i ∈ ofB b ↔ b i = true := by
  unfold ofB
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ i, h⟩⟩

theorem exB (P : Prop) : ∃ b : Bool, (b = true ↔ P) := by
  by_cases h : P
  · exact ⟨true, ⟨fun _ => h, fun _ => rfl⟩⟩
  · exact ⟨false, ⟨fun h1 => Bool.noConfusion h1, fun h1 => absurd h1 h⟩⟩

def codeF : Finset (Finset (Fin 6)) :=
  {{1, 2, 4, 5}, {0, 2, 3}, {0, 2, 4}, {0, 3, 5}, {0, 1}, {0, 2}, {0, 3}, {2, 4}, {0}, {1}, {5}, ∅}

theorem andB {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  subst ha
  subst hb
  rfl

theorem notB (a : Bool) (h : ¬(a = true)) : (!a) = true := by
  cases a
  · rfl
  · exact absurd rfl h

theorem negB (a : Bool) (P : Prop) (h : a = true ↔ P) (hn : (!a) = true) : ¬P := by
  intro hp
  have h1 := h.2 hp
  subst h1
  exact absurd hn (by decide)

def allB (f : Bool → Bool) : Bool := f false && f true

theorem allB_spec (f : Bool → Bool) (h : allB f = true) (a : Bool) : f a = true := by
  unfold allB at h
  rw [Bool.and_eq_true] at h
  cases a
  · exact h.1
  · exact h.2

def hypB (a0 a1 _a2 a3 a4 a5 a6 : Bool) : Bool :=
  !(!a0 && !a6) &&
    (!(a0 && (a1 && (a3 && a4))) &&
    (!(a1 && (a5 && a6)) &&
    !(a0 && (a3 && (a4 && !a5)))))

def chk : Bool :=
  allB fun a0 => allB fun a1 => allB fun a2 => allB fun a3 => allB fun a4 => allB fun a5 => allB fun a6 =>
    (!hypB a0 a1 a2 a3 a4 a5 a6 || decide (ofB ![a0, a1 && (a2 && a3), a4 && a1, a0 && (a5 && a4), a4 && (a1 && a6), a4 && (a2 && a3)] ∈ codeF))

theorem chk_true : chk = true := by decide +kernel

theorem table (a0 a1 a2 a3 a4 a5 a6 : Bool) (h : hypB a0 a1 a2 a3 a4 a5 a6 = true) :
    ofB ![a0, a1 && (a2 && a3), a4 && a1, a0 && (a5 && a4), a4 && (a1 && a6), a4 && (a2 && a3)] ∈ codeF := by
  have e0 := allB_spec _ chk_true a0
  have e1 := allB_spec _ e0 a1
  have e2 := allB_spec _ e1 a2
  have e3 := allB_spec _ e2 a3
  have e4 := allB_spec _ e3 a4
  have e5 := allB_spec _ e4 a5
  have e6 := allB_spec _ e5 a6
  have h1 : (!hypB a0 a1 a2 a3 a4 a5 a6 || decide (ofB ![a0, a1 && (a2 && a3), a4 && a1, a0 && (a5 && a4), a4 && (a1 && a6), a4 && (a2 && a3)] ∈ codeF)) = true := e6
  rw [h] at h1
  have h2 : decide (ofB ![a0, a1 && (a2 && a3), a4 && a1, a0 && (a5 && a4), a4 && (a1 && a6), a4 && (a2 && a3)] ∈ codeF) = true := h1
  exact of_decide_eq_true h2

theorem rel (p : E) :
    ¬(¬(p ∈ HP 0 0 2 3) ∧ ¬(p ∈ HP 0 0 (-1) (-2))) ∧
    ¬(p ∈ HP 0 0 2 3 ∧ p ∈ HP 0 1 0 0 ∧ p ∈ HP (-1) (-1) (-1) (-1) ∧ p ∈ HP 1 0 0 0) ∧
    ¬(p ∈ HP 0 1 0 0 ∧ p ∈ HP 0 (-1) 1 2 ∧ p ∈ HP 0 0 (-1) (-2)) ∧
    ¬(p ∈ HP 0 0 2 3 ∧ p ∈ HP (-1) (-1) (-1) (-1) ∧ p ∈ HP 1 0 0 0 ∧ ¬(p ∈ HP 0 (-1) 1 2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨u, v⟩
    have u' : ¬((3 : ℝ) < 0 * p 0 + 0 * p 1 + 2 * p 2) := u
    have v' : ¬(((-2) : ℝ) < 0 * p 0 + 0 * p 1 + (-1) * p 2) := v
    linarith
  · rintro ⟨u, v, w, t⟩
    have u' : (3 : ℝ) < 0 * p 0 + 0 * p 1 + 2 * p 2 := u
    have v' : (0 : ℝ) < 0 * p 0 + 1 * p 1 + 0 * p 2 := v
    have w' : ((-1) : ℝ) < (-1) * p 0 + (-1) * p 1 + (-1) * p 2 := w
    have t' : (0 : ℝ) < 1 * p 0 + 0 * p 1 + 0 * p 2 := t
    linarith
  · rintro ⟨u, v, w⟩
    have u' : (0 : ℝ) < 0 * p 0 + 1 * p 1 + 0 * p 2 := u
    have v' : (2 : ℝ) < 0 * p 0 + (-1) * p 1 + 1 * p 2 := v
    have w' : ((-2) : ℝ) < 0 * p 0 + 0 * p 1 + (-1) * p 2 := w
    linarith
  · rintro ⟨u, v, w, t⟩
    have u' : (3 : ℝ) < 0 * p 0 + 0 * p 1 + 2 * p 2 := u
    have v' : ((-1) : ℝ) < (-1) * p 0 + (-1) * p 1 + (-1) * p 2 := v
    have w' : (0 : ℝ) < 1 * p 0 + 0 * p 1 + 0 * p 2 := w
    have t' : ¬((2 : ℝ) < 0 * p 0 + (-1) * p 1 + 1 * p 2) := t
    linarith

theorem word_mem (σ : Finset (Fin 6)) (p : E) (h : ∀ i, p ∈ U i ↔ i ∈ σ) : σ ∈ code := by
  obtain ⟨a0, ha0⟩ := exB (p ∈ HP 0 0 2 3)
  obtain ⟨a1, ha1⟩ := exB (p ∈ HP 0 1 0 0)
  obtain ⟨a2, ha2⟩ := exB (p ∈ HP 0 0 1 0)
  obtain ⟨a3, ha3⟩ := exB (p ∈ HP (-1) (-1) (-1) (-1))
  obtain ⟨a4, ha4⟩ := exB (p ∈ HP 1 0 0 0)
  obtain ⟨a5, ha5⟩ := exB (p ∈ HP 0 (-1) 1 2)
  obtain ⟨a6, ha6⟩ := exB (p ∈ HP 0 0 (-1) (-2))
  have g0 : (0 : Fin 6) ∈ σ ↔ (a0) = true := by
    rw [ha0]
    exact (h 0).symm
  have g1 : (1 : Fin 6) ∈ σ ↔ (a1 && (a2 && a3)) = true := by
    rw [Bool.and_eq_true, Bool.and_eq_true, ha1, ha2, ha3]
    exact (h 1).symm
  have g2 : (2 : Fin 6) ∈ σ ↔ (a4 && a1) = true := by
    rw [Bool.and_eq_true, ha4, ha1]
    exact (h 2).symm
  have g3 : (3 : Fin 6) ∈ σ ↔ (a0 && (a5 && a4)) = true := by
    rw [Bool.and_eq_true, Bool.and_eq_true, ha0, ha5, ha4]
    exact (h 3).symm
  have g4 : (4 : Fin 6) ∈ σ ↔ (a4 && (a1 && a6)) = true := by
    rw [Bool.and_eq_true, Bool.and_eq_true, ha4, ha1, ha6]
    exact (h 4).symm
  have g5 : (5 : Fin 6) ∈ σ ↔ (a4 && (a2 && a3)) = true := by
    rw [Bool.and_eq_true, Bool.and_eq_true, ha4, ha2, ha3]
    exact (h 5).symm
  have hσ : σ = ofB ![a0, a1 && (a2 && a3), a4 && a1, a0 && (a5 && a4), a4 && (a1 && a6), a4 && (a2 && a3)] := by
    ext i
    rw [mem_ofB]
    fin_cases i
    · exact g0
    · exact g1
    · exact g2
    · exact g3
    · exact g4
    · exact g5
  obtain ⟨r0, r1, r2, r3⟩ := rel p
  have k0 : (!(!a0 && !a6)) = true := by
    refine notB _ (fun hc => ?_)
    rw [Bool.and_eq_true] at hc
    exact r0 ⟨negB a0 _ ha0 hc.1, negB a6 _ ha6 hc.2⟩
  have k1 : (!(a0 && (a1 && (a3 && a4)))) = true := by
    refine notB _ (fun hc => ?_)
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hc
    exact r1 ⟨ha0.1 hc.1, ha1.1 hc.2.1, ha3.1 hc.2.2.1, ha4.1 hc.2.2.2⟩
  have k2 : (!(a1 && (a5 && a6))) = true := by
    refine notB _ (fun hc => ?_)
    rw [Bool.and_eq_true, Bool.and_eq_true] at hc
    exact r2 ⟨ha1.1 hc.1, ha5.1 hc.2.1, ha6.1 hc.2.2⟩
  have k3 : (!(a0 && (a3 && (a4 && !a5)))) = true := by
    refine notB _ (fun hc => ?_)
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hc
    exact r3 ⟨ha0.1 hc.1, ha3.1 hc.2.1, ha4.1 hc.2.2.1, negB a5 _ ha5 hc.2.2.2⟩
  have hh : hypB a0 a1 a2 a3 a4 a5 a6 = true := by
    unfold hypB
    exact andB k0 (andB k1 (andB k2 k3))
  have hw := table a0 a1 a2 a3 a4 a5 a6 hh
  rw [hσ]
  exact hw

theorem word_real (σ : Finset (Fin 6)) (h : σ ∈ code) : ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ σ := by
  simp only [code, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
  · refine ⟨!₂[((1/4) : ℝ), ((1/4) : ℝ), ((1/4) : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_false (show ¬(((3 : ℝ) < 0 * (1/4) + 0 * (1/4) + 2 * (1/4))) from by norm_num) (by decide)
    · exact iff_of_true (show ((0 : ℝ) < 0 * (1/4) + 1 * (1/4) + 0 * (1/4)) ∧ (((0 : ℝ) < 0 * (1/4) + 0 * (1/4) + 1 * (1/4)) ∧ (((-1) : ℝ) < (-1) * (1/4) + (-1) * (1/4) + (-1) * (1/4))) from by norm_num) (by decide)
    · exact iff_of_true (show ((0 : ℝ) < 1 * (1/4) + 0 * (1/4) + 0 * (1/4)) ∧ ((0 : ℝ) < 0 * (1/4) + 1 * (1/4) + 0 * (1/4)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((3 : ℝ) < 0 * (1/4) + 0 * (1/4) + 2 * (1/4)) ∧ (((2 : ℝ) < 0 * (1/4) + (-1) * (1/4) + 1 * (1/4)) ∧ ((0 : ℝ) < 1 * (1/4) + 0 * (1/4) + 0 * (1/4)))) from by norm_num) (by decide)
    · exact iff_of_true (show ((0 : ℝ) < 1 * (1/4) + 0 * (1/4) + 0 * (1/4)) ∧ (((0 : ℝ) < 0 * (1/4) + 1 * (1/4) + 0 * (1/4)) ∧ (((-2) : ℝ) < 0 * (1/4) + 0 * (1/4) + (-1) * (1/4))) from by norm_num) (by decide)
    · exact iff_of_true (show ((0 : ℝ) < 1 * (1/4) + 0 * (1/4) + 0 * (1/4)) ∧ (((0 : ℝ) < 0 * (1/4) + 0 * (1/4) + 1 * (1/4)) ∧ (((-1) : ℝ) < (-1) * (1/4) + (-1) * (1/4) + (-1) * (1/4))) from by norm_num) (by decide)
  · refine ⟨!₂[(1 : ℝ), (1 : ℝ), (4 : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_true (show ((3 : ℝ) < 0 * 1 + 0 * 1 + 2 * 4) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 0 * 1 + 1 * 1 + 0 * 4) ∧ (((0 : ℝ) < 0 * 1 + 0 * 1 + 1 * 4) ∧ (((-1) : ℝ) < (-1) * 1 + (-1) * 1 + (-1) * 4))) from by norm_num) (by decide)
    · exact iff_of_true (show ((0 : ℝ) < 1 * 1 + 0 * 1 + 0 * 4) ∧ ((0 : ℝ) < 0 * 1 + 1 * 1 + 0 * 4) from by norm_num) (by decide)
    · exact iff_of_true (show ((3 : ℝ) < 0 * 1 + 0 * 1 + 2 * 4) ∧ (((2 : ℝ) < 0 * 1 + (-1) * 1 + 1 * 4) ∧ ((0 : ℝ) < 1 * 1 + 0 * 1 + 0 * 4)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * 1 + 0 * 1 + 0 * 4) ∧ (((0 : ℝ) < 0 * 1 + 1 * 1 + 0 * 4) ∧ (((-2) : ℝ) < 0 * 1 + 0 * 1 + (-1) * 4))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * 1 + 0 * 1 + 0 * 4) ∧ (((0 : ℝ) < 0 * 1 + 0 * 1 + 1 * 4) ∧ (((-1) : ℝ) < (-1) * 1 + (-1) * 1 + (-1) * 4))) from by norm_num) (by decide)
  · refine ⟨!₂[((1/4) : ℝ), ((1/4) : ℝ), ((7/4) : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_true (show ((3 : ℝ) < 0 * (1/4) + 0 * (1/4) + 2 * (7/4)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 0 * (1/4) + 1 * (1/4) + 0 * (7/4)) ∧ (((0 : ℝ) < 0 * (1/4) + 0 * (1/4) + 1 * (7/4)) ∧ (((-1) : ℝ) < (-1) * (1/4) + (-1) * (1/4) + (-1) * (7/4)))) from by norm_num) (by decide)
    · exact iff_of_true (show ((0 : ℝ) < 1 * (1/4) + 0 * (1/4) + 0 * (7/4)) ∧ ((0 : ℝ) < 0 * (1/4) + 1 * (1/4) + 0 * (7/4)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((3 : ℝ) < 0 * (1/4) + 0 * (1/4) + 2 * (7/4)) ∧ (((2 : ℝ) < 0 * (1/4) + (-1) * (1/4) + 1 * (7/4)) ∧ ((0 : ℝ) < 1 * (1/4) + 0 * (1/4) + 0 * (7/4)))) from by norm_num) (by decide)
    · exact iff_of_true (show ((0 : ℝ) < 1 * (1/4) + 0 * (1/4) + 0 * (7/4)) ∧ (((0 : ℝ) < 0 * (1/4) + 1 * (1/4) + 0 * (7/4)) ∧ (((-2) : ℝ) < 0 * (1/4) + 0 * (1/4) + (-1) * (7/4))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * (1/4) + 0 * (1/4) + 0 * (7/4)) ∧ (((0 : ℝ) < 0 * (1/4) + 0 * (1/4) + 1 * (7/4)) ∧ (((-1) : ℝ) < (-1) * (1/4) + (-1) * (1/4) + (-1) * (7/4)))) from by norm_num) (by decide)
  · refine ⟨!₂[(1 : ℝ), ((-4) : ℝ), (2 : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_true (show ((3 : ℝ) < 0 * 1 + 0 * (-4) + 2 * 2) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 0 * 1 + 1 * (-4) + 0 * 2) ∧ (((0 : ℝ) < 0 * 1 + 0 * (-4) + 1 * 2) ∧ (((-1) : ℝ) < (-1) * 1 + (-1) * (-4) + (-1) * 2))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * 1 + 0 * (-4) + 0 * 2) ∧ ((0 : ℝ) < 0 * 1 + 1 * (-4) + 0 * 2)) from by norm_num) (by decide)
    · exact iff_of_true (show ((3 : ℝ) < 0 * 1 + 0 * (-4) + 2 * 2) ∧ (((2 : ℝ) < 0 * 1 + (-1) * (-4) + 1 * 2) ∧ ((0 : ℝ) < 1 * 1 + 0 * (-4) + 0 * 2)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * 1 + 0 * (-4) + 0 * 2) ∧ (((0 : ℝ) < 0 * 1 + 1 * (-4) + 0 * 2) ∧ (((-2) : ℝ) < 0 * 1 + 0 * (-4) + (-1) * 2))) from by norm_num) (by decide)
    · exact iff_of_true (show ((0 : ℝ) < 1 * 1 + 0 * (-4) + 0 * 2) ∧ (((0 : ℝ) < 0 * 1 + 0 * (-4) + 1 * 2) ∧ (((-1) : ℝ) < (-1) * 1 + (-1) * (-4) + (-1) * 2)) from by norm_num) (by decide)
  · refine ⟨!₂[((-4) : ℝ), (1 : ℝ), (2 : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_true (show ((3 : ℝ) < 0 * (-4) + 0 * 1 + 2 * 2) from by norm_num) (by decide)
    · exact iff_of_true (show ((0 : ℝ) < 0 * (-4) + 1 * 1 + 0 * 2) ∧ (((0 : ℝ) < 0 * (-4) + 0 * 1 + 1 * 2) ∧ (((-1) : ℝ) < (-1) * (-4) + (-1) * 1 + (-1) * 2)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * (-4) + 0 * 1 + 0 * 2) ∧ ((0 : ℝ) < 0 * (-4) + 1 * 1 + 0 * 2)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((3 : ℝ) < 0 * (-4) + 0 * 1 + 2 * 2) ∧ (((2 : ℝ) < 0 * (-4) + (-1) * 1 + 1 * 2) ∧ ((0 : ℝ) < 1 * (-4) + 0 * 1 + 0 * 2))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * (-4) + 0 * 1 + 0 * 2) ∧ (((0 : ℝ) < 0 * (-4) + 1 * 1 + 0 * 2) ∧ (((-2) : ℝ) < 0 * (-4) + 0 * 1 + (-1) * 2))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * (-4) + 0 * 1 + 0 * 2) ∧ (((0 : ℝ) < 0 * (-4) + 0 * 1 + 1 * 2) ∧ (((-1) : ℝ) < (-1) * (-4) + (-1) * 1 + (-1) * 2))) from by norm_num) (by decide)
  · refine ⟨!₂[(1 : ℝ), (1 : ℝ), (2 : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_true (show ((3 : ℝ) < 0 * 1 + 0 * 1 + 2 * 2) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 0 * 1 + 1 * 1 + 0 * 2) ∧ (((0 : ℝ) < 0 * 1 + 0 * 1 + 1 * 2) ∧ (((-1) : ℝ) < (-1) * 1 + (-1) * 1 + (-1) * 2))) from by norm_num) (by decide)
    · exact iff_of_true (show ((0 : ℝ) < 1 * 1 + 0 * 1 + 0 * 2) ∧ ((0 : ℝ) < 0 * 1 + 1 * 1 + 0 * 2) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((3 : ℝ) < 0 * 1 + 0 * 1 + 2 * 2) ∧ (((2 : ℝ) < 0 * 1 + (-1) * 1 + 1 * 2) ∧ ((0 : ℝ) < 1 * 1 + 0 * 1 + 0 * 2))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * 1 + 0 * 1 + 0 * 2) ∧ (((0 : ℝ) < 0 * 1 + 1 * 1 + 0 * 2) ∧ (((-2) : ℝ) < 0 * 1 + 0 * 1 + (-1) * 2))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * 1 + 0 * 1 + 0 * 2) ∧ (((0 : ℝ) < 0 * 1 + 0 * 1 + 1 * 2) ∧ (((-1) : ℝ) < (-1) * 1 + (-1) * 1 + (-1) * 2))) from by norm_num) (by decide)
  · refine ⟨!₂[(1 : ℝ), ((-4) : ℝ), (4 : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_true (show ((3 : ℝ) < 0 * 1 + 0 * (-4) + 2 * 4) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 0 * 1 + 1 * (-4) + 0 * 4) ∧ (((0 : ℝ) < 0 * 1 + 0 * (-4) + 1 * 4) ∧ (((-1) : ℝ) < (-1) * 1 + (-1) * (-4) + (-1) * 4))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * 1 + 0 * (-4) + 0 * 4) ∧ ((0 : ℝ) < 0 * 1 + 1 * (-4) + 0 * 4)) from by norm_num) (by decide)
    · exact iff_of_true (show ((3 : ℝ) < 0 * 1 + 0 * (-4) + 2 * 4) ∧ (((2 : ℝ) < 0 * 1 + (-1) * (-4) + 1 * 4) ∧ ((0 : ℝ) < 1 * 1 + 0 * (-4) + 0 * 4)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * 1 + 0 * (-4) + 0 * 4) ∧ (((0 : ℝ) < 0 * 1 + 1 * (-4) + 0 * 4) ∧ (((-2) : ℝ) < 0 * 1 + 0 * (-4) + (-1) * 4))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * 1 + 0 * (-4) + 0 * 4) ∧ (((0 : ℝ) < 0 * 1 + 0 * (-4) + 1 * 4) ∧ (((-1) : ℝ) < (-1) * 1 + (-1) * (-4) + (-1) * 4))) from by norm_num) (by decide)
  · refine ⟨!₂[(1 : ℝ), (1 : ℝ), ((-4) : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_false (show ¬(((3 : ℝ) < 0 * 1 + 0 * 1 + 2 * (-4))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 0 * 1 + 1 * 1 + 0 * (-4)) ∧ (((0 : ℝ) < 0 * 1 + 0 * 1 + 1 * (-4)) ∧ (((-1) : ℝ) < (-1) * 1 + (-1) * 1 + (-1) * (-4)))) from by norm_num) (by decide)
    · exact iff_of_true (show ((0 : ℝ) < 1 * 1 + 0 * 1 + 0 * (-4)) ∧ ((0 : ℝ) < 0 * 1 + 1 * 1 + 0 * (-4)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((3 : ℝ) < 0 * 1 + 0 * 1 + 2 * (-4)) ∧ (((2 : ℝ) < 0 * 1 + (-1) * 1 + 1 * (-4)) ∧ ((0 : ℝ) < 1 * 1 + 0 * 1 + 0 * (-4)))) from by norm_num) (by decide)
    · exact iff_of_true (show ((0 : ℝ) < 1 * 1 + 0 * 1 + 0 * (-4)) ∧ (((0 : ℝ) < 0 * 1 + 1 * 1 + 0 * (-4)) ∧ (((-2) : ℝ) < 0 * 1 + 0 * 1 + (-1) * (-4))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * 1 + 0 * 1 + 0 * (-4)) ∧ (((0 : ℝ) < 0 * 1 + 0 * 1 + 1 * (-4)) ∧ (((-1) : ℝ) < (-1) * 1 + (-1) * 1 + (-1) * (-4)))) from by norm_num) (by decide)
  · refine ⟨!₂[((-4) : ℝ), ((-4) : ℝ), (2 : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_true (show ((3 : ℝ) < 0 * (-4) + 0 * (-4) + 2 * 2) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 0 * (-4) + 1 * (-4) + 0 * 2) ∧ (((0 : ℝ) < 0 * (-4) + 0 * (-4) + 1 * 2) ∧ (((-1) : ℝ) < (-1) * (-4) + (-1) * (-4) + (-1) * 2))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * (-4) + 0 * (-4) + 0 * 2) ∧ ((0 : ℝ) < 0 * (-4) + 1 * (-4) + 0 * 2)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((3 : ℝ) < 0 * (-4) + 0 * (-4) + 2 * 2) ∧ (((2 : ℝ) < 0 * (-4) + (-1) * (-4) + 1 * 2) ∧ ((0 : ℝ) < 1 * (-4) + 0 * (-4) + 0 * 2))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * (-4) + 0 * (-4) + 0 * 2) ∧ (((0 : ℝ) < 0 * (-4) + 1 * (-4) + 0 * 2) ∧ (((-2) : ℝ) < 0 * (-4) + 0 * (-4) + (-1) * 2))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * (-4) + 0 * (-4) + 0 * 2) ∧ (((0 : ℝ) < 0 * (-4) + 0 * (-4) + 1 * 2) ∧ (((-1) : ℝ) < (-1) * (-4) + (-1) * (-4) + (-1) * 2))) from by norm_num) (by decide)
  · refine ⟨!₂[((-4) : ℝ), (1 : ℝ), (1 : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_false (show ¬(((3 : ℝ) < 0 * (-4) + 0 * 1 + 2 * 1)) from by norm_num) (by decide)
    · exact iff_of_true (show ((0 : ℝ) < 0 * (-4) + 1 * 1 + 0 * 1) ∧ (((0 : ℝ) < 0 * (-4) + 0 * 1 + 1 * 1) ∧ (((-1) : ℝ) < (-1) * (-4) + (-1) * 1 + (-1) * 1)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * (-4) + 0 * 1 + 0 * 1) ∧ ((0 : ℝ) < 0 * (-4) + 1 * 1 + 0 * 1)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((3 : ℝ) < 0 * (-4) + 0 * 1 + 2 * 1) ∧ (((2 : ℝ) < 0 * (-4) + (-1) * 1 + 1 * 1) ∧ ((0 : ℝ) < 1 * (-4) + 0 * 1 + 0 * 1))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * (-4) + 0 * 1 + 0 * 1) ∧ (((0 : ℝ) < 0 * (-4) + 1 * 1 + 0 * 1) ∧ (((-2) : ℝ) < 0 * (-4) + 0 * 1 + (-1) * 1))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * (-4) + 0 * 1 + 0 * 1) ∧ (((0 : ℝ) < 0 * (-4) + 0 * 1 + 1 * 1) ∧ (((-1) : ℝ) < (-1) * (-4) + (-1) * 1 + (-1) * 1))) from by norm_num) (by decide)
  · refine ⟨!₂[(1 : ℝ), ((-4) : ℝ), (1 : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_false (show ¬(((3 : ℝ) < 0 * 1 + 0 * (-4) + 2 * 1)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 0 * 1 + 1 * (-4) + 0 * 1) ∧ (((0 : ℝ) < 0 * 1 + 0 * (-4) + 1 * 1) ∧ (((-1) : ℝ) < (-1) * 1 + (-1) * (-4) + (-1) * 1))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * 1 + 0 * (-4) + 0 * 1) ∧ ((0 : ℝ) < 0 * 1 + 1 * (-4) + 0 * 1)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((3 : ℝ) < 0 * 1 + 0 * (-4) + 2 * 1) ∧ (((2 : ℝ) < 0 * 1 + (-1) * (-4) + 1 * 1) ∧ ((0 : ℝ) < 1 * 1 + 0 * (-4) + 0 * 1))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * 1 + 0 * (-4) + 0 * 1) ∧ (((0 : ℝ) < 0 * 1 + 1 * (-4) + 0 * 1) ∧ (((-2) : ℝ) < 0 * 1 + 0 * (-4) + (-1) * 1))) from by norm_num) (by decide)
    · exact iff_of_true (show ((0 : ℝ) < 1 * 1 + 0 * (-4) + 0 * 1) ∧ (((0 : ℝ) < 0 * 1 + 0 * (-4) + 1 * 1) ∧ (((-1) : ℝ) < (-1) * 1 + (-1) * (-4) + (-1) * 1)) from by norm_num) (by decide)
  · refine ⟨!₂[((-4) : ℝ), ((-4) : ℝ), ((-4) : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_false (show ¬(((3 : ℝ) < 0 * (-4) + 0 * (-4) + 2 * (-4))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 0 * (-4) + 1 * (-4) + 0 * (-4)) ∧ (((0 : ℝ) < 0 * (-4) + 0 * (-4) + 1 * (-4)) ∧ (((-1) : ℝ) < (-1) * (-4) + (-1) * (-4) + (-1) * (-4)))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * (-4) + 0 * (-4) + 0 * (-4)) ∧ ((0 : ℝ) < 0 * (-4) + 1 * (-4) + 0 * (-4))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((3 : ℝ) < 0 * (-4) + 0 * (-4) + 2 * (-4)) ∧ (((2 : ℝ) < 0 * (-4) + (-1) * (-4) + 1 * (-4)) ∧ ((0 : ℝ) < 1 * (-4) + 0 * (-4) + 0 * (-4)))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * (-4) + 0 * (-4) + 0 * (-4)) ∧ (((0 : ℝ) < 0 * (-4) + 1 * (-4) + 0 * (-4)) ∧ (((-2) : ℝ) < 0 * (-4) + 0 * (-4) + (-1) * (-4)))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * (-4) + 0 * (-4) + 0 * (-4)) ∧ (((0 : ℝ) < 0 * (-4) + 0 * (-4) + 1 * (-4)) ∧ (((-1) : ℝ) < (-1) * (-4) + (-1) * (-4) + (-1) * (-4)))) from by norm_num) (by decide)

theorem main' : 
    ∃ (d : ℕ) (U : Fin 6 → Set (EuclideanSpace ℝ (Fin d))),
      (∀ i, IsOpen (U i) ∧ Convex ℝ (U i)) ∧
      ∀ σ : Finset (Fin 6), σ ∈ code ↔
        ∃ x : EuclideanSpace ℝ (Fin d), ∀ i : Fin 6, x ∈ U i ↔ i ∈ σ
    := by
  refine ⟨3, U, fun i => ⟨U_open i, U_convex i⟩, fun σ => ⟨word_real σ, ?_⟩⟩
  rintro ⟨p, h⟩
  exact word_mem σ p h

end OMA.NEURALCODESIXNEURONS5MAX6

theorem OMA.solution : type_of% @OMA.S_neural_code_six_neurons_5max_6.main := by
  exact OMA.NEURALCODESIXNEURONS5MAX6.main'
