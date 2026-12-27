import OMAStatements.S_neural_code_six_neurons_5max_4
import Mathlib

namespace OMA.NEURALCODESIXNEURONS5MAX4

open OMA.S_neural_code_six_neurons_5max_4

open OMA.S_neural_code_six_neurons_5max_4

abbrev E := EuclideanSpace ℝ (Fin 2)

def HP (a b c : ℝ) : Set E := {p | c < a * p 0 + b * p 1}

theorem HP_open (a b c : ℝ) : IsOpen (HP a b c) := by
  have h1 : Continuous fun p : E => a * p 0 + b * p 1 := by fun_prop
  exact isOpen_lt continuous_const h1

theorem HP_convex (a b c : ℝ) : Convex ℝ (HP a b c) := by
  intro p hp q hq s t hs ht hst
  have hp' : c < a * p 0 + b * p 1 := hp
  have hq' : c < a * q 0 + b * q 1 := hq
  have h := (convex_Ioi c) (Set.mem_Ioi.2 hp') (Set.mem_Ioi.2 hq') hs ht hst
  rw [Set.mem_Ioi, smul_eq_mul, smul_eq_mul] at h
  show c < a * (s • p + t • q) 0 + b * (s • p + t • q) 1
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linarith

def U : Fin 6 → Set E :=
  ![HP 0 1 1 ∩ HP (-1) 0 (-10),
    HP 0 1 0 ∩ HP (-1) (-1) (-1),
    HP 15 1 153 ∩ (HP (-15) (-1) (-154) ∩ HP 1 0 9),
    HP 1 0 0 ∩ HP (-1) (-1) (-1),
    HP 1 0 0 ∩ (HP 0 1 0 ∩ HP (-1) 0 (-10)),
    HP 1 0 0 ∩ (HP 0 1 0 ∩ (HP (-1) 0 (-10) ∩ HP 0 (-1) (-3)))]

theorem U_open (i : Fin 6) : IsOpen (U i) := by
  fin_cases i
  · exact (HP_open _ _ _).inter (HP_open _ _ _)
  · exact (HP_open _ _ _).inter (HP_open _ _ _)
  · exact (HP_open _ _ _).inter ((HP_open _ _ _).inter (HP_open _ _ _))
  · exact (HP_open _ _ _).inter (HP_open _ _ _)
  · exact (HP_open _ _ _).inter ((HP_open _ _ _).inter (HP_open _ _ _))
  · exact (HP_open _ _ _).inter ((HP_open _ _ _).inter ((HP_open _ _ _).inter (HP_open _ _ _)))

theorem U_convex (i : Fin 6) : Convex ℝ (U i) := by
  fin_cases i
  · exact (HP_convex _ _ _).inter (HP_convex _ _ _)
  · exact (HP_convex _ _ _).inter (HP_convex _ _ _)
  · exact (HP_convex _ _ _).inter ((HP_convex _ _ _).inter (HP_convex _ _ _))
  · exact (HP_convex _ _ _).inter (HP_convex _ _ _)
  · exact (HP_convex _ _ _).inter ((HP_convex _ _ _).inter (HP_convex _ _ _))
  · exact (HP_convex _ _ _).inter ((HP_convex _ _ _).inter ((HP_convex _ _ _).inter (HP_convex _ _ _)))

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
  {{1, 3, 4, 5}, {0, 2, 4}, {0, 4, 5}, {0, 1}, {2, 3}, {0, 4}, {4, 5}, {0}, {1}, {2}, {3}, ∅}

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

def hypB (a0 a1 a2 a3 a4 _a5 a6 a7 a8 : Bool) : Bool :=
  !(a0 && (a3 && a7)) &&
    (!(!a0 && !a8) &&
    (!(a6 && !a7) &&
    (!(!a1 && (a2 && a3)) &&
    (!(a1 && (a4 && a8)) &&
    !(a0 && !a2)))))

def chk : Bool :=
  allB fun a0 => allB fun a1 => allB fun a2 => allB fun a3 => allB fun a4 => allB fun a5 => allB fun a6 => allB fun a7 => allB fun a8 =>
    (!hypB a0 a1 a2 a3 a4 a5 a6 a7 a8 || decide (ofB ![a0 && a1, a2 && a3, a4 && (a5 && a6), a7 && a3, a7 && (a2 && a1), a7 && (a2 && (a1 && a8))] ∈ codeF))

theorem chk_true : chk = true := by decide +kernel

theorem table (a0 a1 a2 a3 a4 a5 a6 a7 a8 : Bool) (h : hypB a0 a1 a2 a3 a4 a5 a6 a7 a8 = true) :
    ofB ![a0 && a1, a2 && a3, a4 && (a5 && a6), a7 && a3, a7 && (a2 && a1), a7 && (a2 && (a1 && a8))] ∈ codeF := by
  have e0 := allB_spec _ chk_true a0
  have e1 := allB_spec _ e0 a1
  have e2 := allB_spec _ e1 a2
  have e3 := allB_spec _ e2 a3
  have e4 := allB_spec _ e3 a4
  have e5 := allB_spec _ e4 a5
  have e6 := allB_spec _ e5 a6
  have e7 := allB_spec _ e6 a7
  have e8 := allB_spec _ e7 a8
  have h1 : (!hypB a0 a1 a2 a3 a4 a5 a6 a7 a8 || decide (ofB ![a0 && a1, a2 && a3, a4 && (a5 && a6), a7 && a3, a7 && (a2 && a1), a7 && (a2 && (a1 && a8))] ∈ codeF)) = true := e8
  rw [h] at h1
  have h2 : decide (ofB ![a0 && a1, a2 && a3, a4 && (a5 && a6), a7 && a3, a7 && (a2 && a1), a7 && (a2 && (a1 && a8))] ∈ codeF) = true := h1
  exact of_decide_eq_true h2

theorem rel (p : E) :
    ¬(p ∈ HP 0 1 1 ∧ p ∈ HP (-1) (-1) (-1) ∧ p ∈ HP 1 0 0) ∧
    ¬(¬(p ∈ HP 0 1 1) ∧ ¬(p ∈ HP 0 (-1) (-3))) ∧
    ¬(p ∈ HP 1 0 9 ∧ ¬(p ∈ HP 1 0 0)) ∧
    ¬(¬(p ∈ HP (-1) 0 (-10)) ∧ p ∈ HP 0 1 0 ∧ p ∈ HP (-1) (-1) (-1)) ∧
    ¬(p ∈ HP (-1) 0 (-10) ∧ p ∈ HP 15 1 153 ∧ p ∈ HP 0 (-1) (-3)) ∧
    ¬(p ∈ HP 0 1 1 ∧ ¬(p ∈ HP 0 1 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨u, v, w⟩
    have u' : (1 : ℝ) < 0 * p 0 + 1 * p 1 := u
    have v' : ((-1) : ℝ) < (-1) * p 0 + (-1) * p 1 := v
    have w' : (0 : ℝ) < 1 * p 0 + 0 * p 1 := w
    linarith
  · rintro ⟨u, v⟩
    have u' : ¬((1 : ℝ) < 0 * p 0 + 1 * p 1) := u
    have v' : ¬(((-3) : ℝ) < 0 * p 0 + (-1) * p 1) := v
    linarith
  · rintro ⟨u, v⟩
    have u' : (9 : ℝ) < 1 * p 0 + 0 * p 1 := u
    have v' : ¬((0 : ℝ) < 1 * p 0 + 0 * p 1) := v
    linarith
  · rintro ⟨u, v, w⟩
    have u' : ¬(((-10) : ℝ) < (-1) * p 0 + 0 * p 1) := u
    have v' : (0 : ℝ) < 0 * p 0 + 1 * p 1 := v
    have w' : ((-1) : ℝ) < (-1) * p 0 + (-1) * p 1 := w
    linarith
  · rintro ⟨u, v, w⟩
    have u' : ((-10) : ℝ) < (-1) * p 0 + 0 * p 1 := u
    have v' : (153 : ℝ) < 15 * p 0 + 1 * p 1 := v
    have w' : ((-3) : ℝ) < 0 * p 0 + (-1) * p 1 := w
    linarith
  · rintro ⟨u, v⟩
    have u' : (1 : ℝ) < 0 * p 0 + 1 * p 1 := u
    have v' : ¬((0 : ℝ) < 0 * p 0 + 1 * p 1) := v
    linarith

theorem word_mem (σ : Finset (Fin 6)) (p : E) (h : ∀ i, p ∈ U i ↔ i ∈ σ) : σ ∈ code := by
  obtain ⟨a0, ha0⟩ := exB (p ∈ HP 0 1 1)
  obtain ⟨a1, ha1⟩ := exB (p ∈ HP (-1) 0 (-10))
  obtain ⟨a2, ha2⟩ := exB (p ∈ HP 0 1 0)
  obtain ⟨a3, ha3⟩ := exB (p ∈ HP (-1) (-1) (-1))
  obtain ⟨a4, ha4⟩ := exB (p ∈ HP 15 1 153)
  obtain ⟨a5, ha5⟩ := exB (p ∈ HP (-15) (-1) (-154))
  obtain ⟨a6, ha6⟩ := exB (p ∈ HP 1 0 9)
  obtain ⟨a7, ha7⟩ := exB (p ∈ HP 1 0 0)
  obtain ⟨a8, ha8⟩ := exB (p ∈ HP 0 (-1) (-3))
  have g0 : (0 : Fin 6) ∈ σ ↔ (a0 && a1) = true := by
    rw [Bool.and_eq_true, ha0, ha1]
    exact (h 0).symm
  have g1 : (1 : Fin 6) ∈ σ ↔ (a2 && a3) = true := by
    rw [Bool.and_eq_true, ha2, ha3]
    exact (h 1).symm
  have g2 : (2 : Fin 6) ∈ σ ↔ (a4 && (a5 && a6)) = true := by
    rw [Bool.and_eq_true, Bool.and_eq_true, ha4, ha5, ha6]
    exact (h 2).symm
  have g3 : (3 : Fin 6) ∈ σ ↔ (a7 && a3) = true := by
    rw [Bool.and_eq_true, ha7, ha3]
    exact (h 3).symm
  have g4 : (4 : Fin 6) ∈ σ ↔ (a7 && (a2 && a1)) = true := by
    rw [Bool.and_eq_true, Bool.and_eq_true, ha7, ha2, ha1]
    exact (h 4).symm
  have g5 : (5 : Fin 6) ∈ σ ↔ (a7 && (a2 && (a1 && a8))) = true := by
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, ha7, ha2, ha1, ha8]
    exact (h 5).symm
  have hσ : σ = ofB ![a0 && a1, a2 && a3, a4 && (a5 && a6), a7 && a3, a7 && (a2 && a1), a7 && (a2 && (a1 && a8))] := by
    ext i
    rw [mem_ofB]
    fin_cases i
    · exact g0
    · exact g1
    · exact g2
    · exact g3
    · exact g4
    · exact g5
  obtain ⟨r0, r1, r2, r3, r4, r5⟩ := rel p
  have k0 : (!(a0 && (a3 && a7))) = true := by
    refine notB _ (fun hc => ?_)
    rw [Bool.and_eq_true, Bool.and_eq_true] at hc
    exact r0 ⟨ha0.1 hc.1, ha3.1 hc.2.1, ha7.1 hc.2.2⟩
  have k1 : (!(!a0 && !a8)) = true := by
    refine notB _ (fun hc => ?_)
    rw [Bool.and_eq_true] at hc
    exact r1 ⟨negB a0 _ ha0 hc.1, negB a8 _ ha8 hc.2⟩
  have k2 : (!(a6 && !a7)) = true := by
    refine notB _ (fun hc => ?_)
    rw [Bool.and_eq_true] at hc
    exact r2 ⟨ha6.1 hc.1, negB a7 _ ha7 hc.2⟩
  have k3 : (!(!a1 && (a2 && a3))) = true := by
    refine notB _ (fun hc => ?_)
    rw [Bool.and_eq_true, Bool.and_eq_true] at hc
    exact r3 ⟨negB a1 _ ha1 hc.1, ha2.1 hc.2.1, ha3.1 hc.2.2⟩
  have k4 : (!(a1 && (a4 && a8))) = true := by
    refine notB _ (fun hc => ?_)
    rw [Bool.and_eq_true, Bool.and_eq_true] at hc
    exact r4 ⟨ha1.1 hc.1, ha4.1 hc.2.1, ha8.1 hc.2.2⟩
  have k5 : (!(a0 && !a2)) = true := by
    refine notB _ (fun hc => ?_)
    rw [Bool.and_eq_true] at hc
    exact r5 ⟨ha0.1 hc.1, negB a2 _ ha2 hc.2⟩
  have hh : hypB a0 a1 a2 a3 a4 a5 a6 a7 a8 = true := by
    unfold hypB
    exact andB k0 (andB k1 (andB k2 (andB k3 (andB k4 k5))))
  have hw := table a0 a1 a2 a3 a4 a5 a6 a7 a8 hh
  rw [hσ]
  exact hw

theorem word_real (σ : Finset (Fin 6)) (h : σ ∈ code) : ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ σ := by
  simp only [code, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
  · refine ⟨!₂[((1/4) : ℝ), ((1/4) : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_false (show ¬(((1 : ℝ) < 0 * (1/4) + 1 * (1/4)) ∧ (((-10) : ℝ) < (-1) * (1/4) + 0 * (1/4))) from by norm_num) (by decide)
    · exact iff_of_true (show ((0 : ℝ) < 0 * (1/4) + 1 * (1/4)) ∧ (((-1) : ℝ) < (-1) * (1/4) + (-1) * (1/4)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((153 : ℝ) < 15 * (1/4) + 1 * (1/4)) ∧ ((((-154) : ℝ) < (-15) * (1/4) + (-1) * (1/4)) ∧ ((9 : ℝ) < 1 * (1/4) + 0 * (1/4)))) from by norm_num) (by decide)
    · exact iff_of_true (show ((0 : ℝ) < 1 * (1/4) + 0 * (1/4)) ∧ (((-1) : ℝ) < (-1) * (1/4) + (-1) * (1/4)) from by norm_num) (by decide)
    · exact iff_of_true (show ((0 : ℝ) < 1 * (1/4) + 0 * (1/4)) ∧ (((0 : ℝ) < 0 * (1/4) + 1 * (1/4)) ∧ (((-10) : ℝ) < (-1) * (1/4) + 0 * (1/4))) from by norm_num) (by decide)
    · exact iff_of_true (show ((0 : ℝ) < 1 * (1/4) + 0 * (1/4)) ∧ (((0 : ℝ) < 0 * (1/4) + 1 * (1/4)) ∧ ((((-10) : ℝ) < (-1) * (1/4) + 0 * (1/4)) ∧ (((-3) : ℝ) < 0 * (1/4) + (-1) * (1/4)))) from by norm_num) (by decide)
  · refine ⟨!₂[((19/2) : ℝ), (11 : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_true (show ((1 : ℝ) < 0 * (19/2) + 1 * 11) ∧ (((-10) : ℝ) < (-1) * (19/2) + 0 * 11) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 0 * (19/2) + 1 * 11) ∧ (((-1) : ℝ) < (-1) * (19/2) + (-1) * 11)) from by norm_num) (by decide)
    · exact iff_of_true (show ((153 : ℝ) < 15 * (19/2) + 1 * 11) ∧ ((((-154) : ℝ) < (-15) * (19/2) + (-1) * 11) ∧ ((9 : ℝ) < 1 * (19/2) + 0 * 11)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * (19/2) + 0 * 11) ∧ (((-1) : ℝ) < (-1) * (19/2) + (-1) * 11)) from by norm_num) (by decide)
    · exact iff_of_true (show ((0 : ℝ) < 1 * (19/2) + 0 * 11) ∧ (((0 : ℝ) < 0 * (19/2) + 1 * 11) ∧ (((-10) : ℝ) < (-1) * (19/2) + 0 * 11)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * (19/2) + 0 * 11) ∧ (((0 : ℝ) < 0 * (19/2) + 1 * 11) ∧ ((((-10) : ℝ) < (-1) * (19/2) + 0 * 11) ∧ (((-3) : ℝ) < 0 * (19/2) + (-1) * 11)))) from by norm_num) (by decide)
  · refine ⟨!₂[(1 : ℝ), (2 : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_true (show ((1 : ℝ) < 0 * 1 + 1 * 2) ∧ (((-10) : ℝ) < (-1) * 1 + 0 * 2) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 0 * 1 + 1 * 2) ∧ (((-1) : ℝ) < (-1) * 1 + (-1) * 2)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((153 : ℝ) < 15 * 1 + 1 * 2) ∧ ((((-154) : ℝ) < (-15) * 1 + (-1) * 2) ∧ ((9 : ℝ) < 1 * 1 + 0 * 2))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * 1 + 0 * 2) ∧ (((-1) : ℝ) < (-1) * 1 + (-1) * 2)) from by norm_num) (by decide)
    · exact iff_of_true (show ((0 : ℝ) < 1 * 1 + 0 * 2) ∧ (((0 : ℝ) < 0 * 1 + 1 * 2) ∧ (((-10) : ℝ) < (-1) * 1 + 0 * 2)) from by norm_num) (by decide)
    · exact iff_of_true (show ((0 : ℝ) < 1 * 1 + 0 * 2) ∧ (((0 : ℝ) < 0 * 1 + 1 * 2) ∧ ((((-10) : ℝ) < (-1) * 1 + 0 * 2) ∧ (((-3) : ℝ) < 0 * 1 + (-1) * 2))) from by norm_num) (by decide)
  · refine ⟨!₂[((-12) : ℝ), (2 : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_true (show ((1 : ℝ) < 0 * (-12) + 1 * 2) ∧ (((-10) : ℝ) < (-1) * (-12) + 0 * 2) from by norm_num) (by decide)
    · exact iff_of_true (show ((0 : ℝ) < 0 * (-12) + 1 * 2) ∧ (((-1) : ℝ) < (-1) * (-12) + (-1) * 2) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((153 : ℝ) < 15 * (-12) + 1 * 2) ∧ ((((-154) : ℝ) < (-15) * (-12) + (-1) * 2) ∧ ((9 : ℝ) < 1 * (-12) + 0 * 2))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * (-12) + 0 * 2) ∧ (((-1) : ℝ) < (-1) * (-12) + (-1) * 2)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * (-12) + 0 * 2) ∧ (((0 : ℝ) < 0 * (-12) + 1 * 2) ∧ (((-10) : ℝ) < (-1) * (-12) + 0 * 2))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * (-12) + 0 * 2) ∧ (((0 : ℝ) < 0 * (-12) + 1 * 2) ∧ ((((-10) : ℝ) < (-1) * (-12) + 0 * 2) ∧ (((-3) : ℝ) < 0 * (-12) + (-1) * 2)))) from by norm_num) (by decide)
  · refine ⟨!₂[(11 : ℝ), ((-23/2) : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_false (show ¬(((1 : ℝ) < 0 * 11 + 1 * (-23/2)) ∧ (((-10) : ℝ) < (-1) * 11 + 0 * (-23/2))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 0 * 11 + 1 * (-23/2)) ∧ (((-1) : ℝ) < (-1) * 11 + (-1) * (-23/2))) from by norm_num) (by decide)
    · exact iff_of_true (show ((153 : ℝ) < 15 * 11 + 1 * (-23/2)) ∧ ((((-154) : ℝ) < (-15) * 11 + (-1) * (-23/2)) ∧ ((9 : ℝ) < 1 * 11 + 0 * (-23/2))) from by norm_num) (by decide)
    · exact iff_of_true (show ((0 : ℝ) < 1 * 11 + 0 * (-23/2)) ∧ (((-1) : ℝ) < (-1) * 11 + (-1) * (-23/2)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * 11 + 0 * (-23/2)) ∧ (((0 : ℝ) < 0 * 11 + 1 * (-23/2)) ∧ (((-10) : ℝ) < (-1) * 11 + 0 * (-23/2)))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * 11 + 0 * (-23/2)) ∧ (((0 : ℝ) < 0 * 11 + 1 * (-23/2)) ∧ ((((-10) : ℝ) < (-1) * 11 + 0 * (-23/2)) ∧ (((-3) : ℝ) < 0 * 11 + (-1) * (-23/2))))) from by norm_num) (by decide)
  · refine ⟨!₂[(1 : ℝ), (3 : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_true (show ((1 : ℝ) < 0 * 1 + 1 * 3) ∧ (((-10) : ℝ) < (-1) * 1 + 0 * 3) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 0 * 1 + 1 * 3) ∧ (((-1) : ℝ) < (-1) * 1 + (-1) * 3)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((153 : ℝ) < 15 * 1 + 1 * 3) ∧ ((((-154) : ℝ) < (-15) * 1 + (-1) * 3) ∧ ((9 : ℝ) < 1 * 1 + 0 * 3))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * 1 + 0 * 3) ∧ (((-1) : ℝ) < (-1) * 1 + (-1) * 3)) from by norm_num) (by decide)
    · exact iff_of_true (show ((0 : ℝ) < 1 * 1 + 0 * 3) ∧ (((0 : ℝ) < 0 * 1 + 1 * 3) ∧ (((-10) : ℝ) < (-1) * 1 + 0 * 3)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * 1 + 0 * 3) ∧ (((0 : ℝ) < 0 * 1 + 1 * 3) ∧ ((((-10) : ℝ) < (-1) * 1 + 0 * 3) ∧ (((-3) : ℝ) < 0 * 1 + (-1) * 3)))) from by norm_num) (by decide)
  · refine ⟨!₂[(1 : ℝ), (1 : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_false (show ¬(((1 : ℝ) < 0 * 1 + 1 * 1) ∧ (((-10) : ℝ) < (-1) * 1 + 0 * 1)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 0 * 1 + 1 * 1) ∧ (((-1) : ℝ) < (-1) * 1 + (-1) * 1)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((153 : ℝ) < 15 * 1 + 1 * 1) ∧ ((((-154) : ℝ) < (-15) * 1 + (-1) * 1) ∧ ((9 : ℝ) < 1 * 1 + 0 * 1))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * 1 + 0 * 1) ∧ (((-1) : ℝ) < (-1) * 1 + (-1) * 1)) from by norm_num) (by decide)
    · exact iff_of_true (show ((0 : ℝ) < 1 * 1 + 0 * 1) ∧ (((0 : ℝ) < 0 * 1 + 1 * 1) ∧ (((-10) : ℝ) < (-1) * 1 + 0 * 1)) from by norm_num) (by decide)
    · exact iff_of_true (show ((0 : ℝ) < 1 * 1 + 0 * 1) ∧ (((0 : ℝ) < 0 * 1 + 1 * 1) ∧ ((((-10) : ℝ) < (-1) * 1 + 0 * 1) ∧ (((-3) : ℝ) < 0 * 1 + (-1) * 1))) from by norm_num) (by decide)
  · refine ⟨!₂[((-11) : ℝ), (12 : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_true (show ((1 : ℝ) < 0 * (-11) + 1 * 12) ∧ (((-10) : ℝ) < (-1) * (-11) + 0 * 12) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 0 * (-11) + 1 * 12) ∧ (((-1) : ℝ) < (-1) * (-11) + (-1) * 12)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((153 : ℝ) < 15 * (-11) + 1 * 12) ∧ ((((-154) : ℝ) < (-15) * (-11) + (-1) * 12) ∧ ((9 : ℝ) < 1 * (-11) + 0 * 12))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * (-11) + 0 * 12) ∧ (((-1) : ℝ) < (-1) * (-11) + (-1) * 12)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * (-11) + 0 * 12) ∧ (((0 : ℝ) < 0 * (-11) + 1 * 12) ∧ (((-10) : ℝ) < (-1) * (-11) + 0 * 12))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * (-11) + 0 * 12) ∧ (((0 : ℝ) < 0 * (-11) + 1 * 12) ∧ ((((-10) : ℝ) < (-1) * (-11) + 0 * 12) ∧ (((-3) : ℝ) < 0 * (-11) + (-1) * 12)))) from by norm_num) (by decide)
  · refine ⟨!₂[((-12) : ℝ), (1 : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_false (show ¬(((1 : ℝ) < 0 * (-12) + 1 * 1) ∧ (((-10) : ℝ) < (-1) * (-12) + 0 * 1)) from by norm_num) (by decide)
    · exact iff_of_true (show ((0 : ℝ) < 0 * (-12) + 1 * 1) ∧ (((-1) : ℝ) < (-1) * (-12) + (-1) * 1) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((153 : ℝ) < 15 * (-12) + 1 * 1) ∧ ((((-154) : ℝ) < (-15) * (-12) + (-1) * 1) ∧ ((9 : ℝ) < 1 * (-12) + 0 * 1))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * (-12) + 0 * 1) ∧ (((-1) : ℝ) < (-1) * (-12) + (-1) * 1)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * (-12) + 0 * 1) ∧ (((0 : ℝ) < 0 * (-12) + 1 * 1) ∧ (((-10) : ℝ) < (-1) * (-12) + 0 * 1))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * (-12) + 0 * 1) ∧ (((0 : ℝ) < 0 * (-12) + 1 * 1) ∧ ((((-10) : ℝ) < (-1) * (-12) + 0 * 1) ∧ (((-3) : ℝ) < 0 * (-12) + (-1) * 1)))) from by norm_num) (by decide)
  · refine ⟨!₂[(10 : ℝ), ((7/2) : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_false (show ¬(((1 : ℝ) < 0 * 10 + 1 * (7/2)) ∧ (((-10) : ℝ) < (-1) * 10 + 0 * (7/2))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 0 * 10 + 1 * (7/2)) ∧ (((-1) : ℝ) < (-1) * 10 + (-1) * (7/2))) from by norm_num) (by decide)
    · exact iff_of_true (show ((153 : ℝ) < 15 * 10 + 1 * (7/2)) ∧ ((((-154) : ℝ) < (-15) * 10 + (-1) * (7/2)) ∧ ((9 : ℝ) < 1 * 10 + 0 * (7/2))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * 10 + 0 * (7/2)) ∧ (((-1) : ℝ) < (-1) * 10 + (-1) * (7/2))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * 10 + 0 * (7/2)) ∧ (((0 : ℝ) < 0 * 10 + 1 * (7/2)) ∧ (((-10) : ℝ) < (-1) * 10 + 0 * (7/2)))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * 10 + 0 * (7/2)) ∧ (((0 : ℝ) < 0 * 10 + 1 * (7/2)) ∧ ((((-10) : ℝ) < (-1) * 10 + 0 * (7/2)) ∧ (((-3) : ℝ) < 0 * 10 + (-1) * (7/2))))) from by norm_num) (by decide)
  · refine ⟨!₂[(1 : ℝ), ((-12) : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_false (show ¬(((1 : ℝ) < 0 * 1 + 1 * (-12)) ∧ (((-10) : ℝ) < (-1) * 1 + 0 * (-12))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 0 * 1 + 1 * (-12)) ∧ (((-1) : ℝ) < (-1) * 1 + (-1) * (-12))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((153 : ℝ) < 15 * 1 + 1 * (-12)) ∧ ((((-154) : ℝ) < (-15) * 1 + (-1) * (-12)) ∧ ((9 : ℝ) < 1 * 1 + 0 * (-12)))) from by norm_num) (by decide)
    · exact iff_of_true (show ((0 : ℝ) < 1 * 1 + 0 * (-12)) ∧ (((-1) : ℝ) < (-1) * 1 + (-1) * (-12)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * 1 + 0 * (-12)) ∧ (((0 : ℝ) < 0 * 1 + 1 * (-12)) ∧ (((-10) : ℝ) < (-1) * 1 + 0 * (-12)))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * 1 + 0 * (-12)) ∧ (((0 : ℝ) < 0 * 1 + 1 * (-12)) ∧ ((((-10) : ℝ) < (-1) * 1 + 0 * (-12)) ∧ (((-3) : ℝ) < 0 * 1 + (-1) * (-12))))) from by norm_num) (by decide)
  · refine ⟨!₂[((-12) : ℝ), ((-12) : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_false (show ¬(((1 : ℝ) < 0 * (-12) + 1 * (-12)) ∧ (((-10) : ℝ) < (-1) * (-12) + 0 * (-12))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 0 * (-12) + 1 * (-12)) ∧ (((-1) : ℝ) < (-1) * (-12) + (-1) * (-12))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((153 : ℝ) < 15 * (-12) + 1 * (-12)) ∧ ((((-154) : ℝ) < (-15) * (-12) + (-1) * (-12)) ∧ ((9 : ℝ) < 1 * (-12) + 0 * (-12)))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * (-12) + 0 * (-12)) ∧ (((-1) : ℝ) < (-1) * (-12) + (-1) * (-12))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * (-12) + 0 * (-12)) ∧ (((0 : ℝ) < 0 * (-12) + 1 * (-12)) ∧ (((-10) : ℝ) < (-1) * (-12) + 0 * (-12)))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * (-12) + 0 * (-12)) ∧ (((0 : ℝ) < 0 * (-12) + 1 * (-12)) ∧ ((((-10) : ℝ) < (-1) * (-12) + 0 * (-12)) ∧ (((-3) : ℝ) < 0 * (-12) + (-1) * (-12))))) from by norm_num) (by decide)

theorem main' : 
    ∃ (d : ℕ) (U : Fin 6 → Set (EuclideanSpace ℝ (Fin d))),
      (∀ i, IsOpen (U i) ∧ Convex ℝ (U i)) ∧
      ∀ σ : Finset (Fin 6), σ ∈ code ↔
        ∃ x : EuclideanSpace ℝ (Fin d), ∀ i : Fin 6, x ∈ U i ↔ i ∈ σ
    := by
  refine ⟨2, U, fun i => ⟨U_open i, U_convex i⟩, fun σ => ⟨word_real σ, ?_⟩⟩
  rintro ⟨p, h⟩
  exact word_mem σ p h

end OMA.NEURALCODESIXNEURONS5MAX4

theorem OMA.solution : type_of% @OMA.S_neural_code_six_neurons_5max_4.main := by
  exact OMA.NEURALCODESIXNEURONS5MAX4.main'
