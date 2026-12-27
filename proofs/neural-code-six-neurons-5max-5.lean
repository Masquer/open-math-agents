import OMAStatements.S_neural_code_six_neurons_5max_5
import Mathlib

namespace OMA.NEURALCODESIXNEURONS5MAX5

open OMA.S_neural_code_six_neurons_5max_5

open OMA.S_neural_code_six_neurons_5max_5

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
  ![HP (-1) 2 6,
    HP 1 0 4 ∩ HP 0 1 0,
    HP 2 (-2) 13 ∩ (HP (-2) 2 (-15) ∩ HP 0 (-1) (-2)),
    HP 1 0 4 ∩ (HP (-1) 0 (-6) ∩ HP 0 (-1) (-5)),
    HP 1 0 0 ∩ (HP 0 1 0 ∩ (HP (-1) 0 (-10) ∩ HP 0 (-1) (-5))),
    HP 1 0 0 ∩ (HP 0 1 0 ∩ (HP (-1) 0 (-10) ∩ (HP 0 (-1) (-5) ∩ HP (-1) 0 (-6))))]

theorem U_open (i : Fin 6) : IsOpen (U i) := by
  fin_cases i
  · exact (HP_open _ _ _)
  · exact (HP_open _ _ _).inter (HP_open _ _ _)
  · exact (HP_open _ _ _).inter ((HP_open _ _ _).inter (HP_open _ _ _))
  · exact (HP_open _ _ _).inter ((HP_open _ _ _).inter (HP_open _ _ _))
  · exact (HP_open _ _ _).inter ((HP_open _ _ _).inter ((HP_open _ _ _).inter (HP_open _ _ _)))
  · exact (HP_open _ _ _).inter ((HP_open _ _ _).inter ((HP_open _ _ _).inter ((HP_open _ _ _).inter (HP_open _ _ _))))

theorem U_convex (i : Fin 6) : Convex ℝ (U i) := by
  fin_cases i
  · exact (HP_convex _ _ _)
  · exact (HP_convex _ _ _).inter (HP_convex _ _ _)
  · exact (HP_convex _ _ _).inter ((HP_convex _ _ _).inter (HP_convex _ _ _))
  · exact (HP_convex _ _ _).inter ((HP_convex _ _ _).inter (HP_convex _ _ _))
  · exact (HP_convex _ _ _).inter ((HP_convex _ _ _).inter ((HP_convex _ _ _).inter (HP_convex _ _ _)))
  · exact (HP_convex _ _ _).inter ((HP_convex _ _ _).inter ((HP_convex _ _ _).inter ((HP_convex _ _ _).inter (HP_convex _ _ _))))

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
  {{1, 3, 4, 5}, {0, 4, 5}, {1, 2, 4}, {0, 1}, {2, 3}, {1, 4}, {4, 5}, {0}, {1}, {2}, {3}, ∅}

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

def hypB (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Bool) : Bool :=
  !(a0 && (a1 && a7)) &&
    (!(a0 && (a3 && a5)) &&
    (!(a1 && !a8) &&
    (!(!a1 && !a6) &&
    (!(a6 && !a9) &&
    (!(a5 && !a7) &&
    (!(a2 && (a3 && a6)) &&
    !(a4 && (a5 && !a9))))))))

def chk : Bool :=
  allB fun a0 => allB fun a1 => allB fun a2 => allB fun a3 => allB fun a4 => allB fun a5 => allB fun a6 => allB fun a7 => allB fun a8 => allB fun a9 =>
    (!hypB a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 || decide (ofB ![a0, a1 && a2, a3 && (a4 && a5), a1 && (a6 && a7), a8 && (a2 && (a9 && a7)), a8 && (a2 && (a9 && (a7 && a6)))] ∈ codeF))

theorem chk_true : chk = true := by decide +kernel

theorem table (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Bool) (h : hypB a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 = true) :
    ofB ![a0, a1 && a2, a3 && (a4 && a5), a1 && (a6 && a7), a8 && (a2 && (a9 && a7)), a8 && (a2 && (a9 && (a7 && a6)))] ∈ codeF := by
  have e0 := allB_spec _ chk_true a0
  have e1 := allB_spec _ e0 a1
  have e2 := allB_spec _ e1 a2
  have e3 := allB_spec _ e2 a3
  have e4 := allB_spec _ e3 a4
  have e5 := allB_spec _ e4 a5
  have e6 := allB_spec _ e5 a6
  have e7 := allB_spec _ e6 a7
  have e8 := allB_spec _ e7 a8
  have e9 := allB_spec _ e8 a9
  have h1 : (!hypB a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 || decide (ofB ![a0, a1 && a2, a3 && (a4 && a5), a1 && (a6 && a7), a8 && (a2 && (a9 && a7)), a8 && (a2 && (a9 && (a7 && a6)))] ∈ codeF)) = true := e9
  rw [h] at h1
  have h2 : decide (ofB ![a0, a1 && a2, a3 && (a4 && a5), a1 && (a6 && a7), a8 && (a2 && (a9 && a7)), a8 && (a2 && (a9 && (a7 && a6)))] ∈ codeF) = true := h1
  exact of_decide_eq_true h2

theorem rel (p : E) :
    ¬(p ∈ HP (-1) 2 6 ∧ p ∈ HP 1 0 4 ∧ p ∈ HP 0 (-1) (-5)) ∧
    ¬(p ∈ HP (-1) 2 6 ∧ p ∈ HP 2 (-2) 13 ∧ p ∈ HP 0 (-1) (-2)) ∧
    ¬(p ∈ HP 1 0 4 ∧ ¬(p ∈ HP 1 0 0)) ∧
    ¬(¬(p ∈ HP 1 0 4) ∧ ¬(p ∈ HP (-1) 0 (-6))) ∧
    ¬(p ∈ HP (-1) 0 (-6) ∧ ¬(p ∈ HP (-1) 0 (-10))) ∧
    ¬(p ∈ HP 0 (-1) (-2) ∧ ¬(p ∈ HP 0 (-1) (-5))) ∧
    ¬(p ∈ HP 0 1 0 ∧ p ∈ HP 2 (-2) 13 ∧ p ∈ HP (-1) 0 (-6)) ∧
    ¬(p ∈ HP (-2) 2 (-15) ∧ p ∈ HP 0 (-1) (-2) ∧ ¬(p ∈ HP (-1) 0 (-10))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨u, v, w⟩
    have u' : (6 : ℝ) < (-1) * p 0 + 2 * p 1 := u
    have v' : (4 : ℝ) < 1 * p 0 + 0 * p 1 := v
    have w' : ((-5) : ℝ) < 0 * p 0 + (-1) * p 1 := w
    linarith
  · rintro ⟨u, v, w⟩
    have u' : (6 : ℝ) < (-1) * p 0 + 2 * p 1 := u
    have v' : (13 : ℝ) < 2 * p 0 + (-2) * p 1 := v
    have w' : ((-2) : ℝ) < 0 * p 0 + (-1) * p 1 := w
    linarith
  · rintro ⟨u, v⟩
    have u' : (4 : ℝ) < 1 * p 0 + 0 * p 1 := u
    have v' : ¬((0 : ℝ) < 1 * p 0 + 0 * p 1) := v
    linarith
  · rintro ⟨u, v⟩
    have u' : ¬((4 : ℝ) < 1 * p 0 + 0 * p 1) := u
    have v' : ¬(((-6) : ℝ) < (-1) * p 0 + 0 * p 1) := v
    linarith
  · rintro ⟨u, v⟩
    have u' : ((-6) : ℝ) < (-1) * p 0 + 0 * p 1 := u
    have v' : ¬(((-10) : ℝ) < (-1) * p 0 + 0 * p 1) := v
    linarith
  · rintro ⟨u, v⟩
    have u' : ((-2) : ℝ) < 0 * p 0 + (-1) * p 1 := u
    have v' : ¬(((-5) : ℝ) < 0 * p 0 + (-1) * p 1) := v
    linarith
  · rintro ⟨u, v, w⟩
    have u' : (0 : ℝ) < 0 * p 0 + 1 * p 1 := u
    have v' : (13 : ℝ) < 2 * p 0 + (-2) * p 1 := v
    have w' : ((-6) : ℝ) < (-1) * p 0 + 0 * p 1 := w
    linarith
  · rintro ⟨u, v, w⟩
    have u' : ((-15) : ℝ) < (-2) * p 0 + 2 * p 1 := u
    have v' : ((-2) : ℝ) < 0 * p 0 + (-1) * p 1 := v
    have w' : ¬(((-10) : ℝ) < (-1) * p 0 + 0 * p 1) := w
    linarith

theorem word_mem (σ : Finset (Fin 6)) (p : E) (h : ∀ i, p ∈ U i ↔ i ∈ σ) : σ ∈ code := by
  obtain ⟨a0, ha0⟩ := exB (p ∈ HP (-1) 2 6)
  obtain ⟨a1, ha1⟩ := exB (p ∈ HP 1 0 4)
  obtain ⟨a2, ha2⟩ := exB (p ∈ HP 0 1 0)
  obtain ⟨a3, ha3⟩ := exB (p ∈ HP 2 (-2) 13)
  obtain ⟨a4, ha4⟩ := exB (p ∈ HP (-2) 2 (-15))
  obtain ⟨a5, ha5⟩ := exB (p ∈ HP 0 (-1) (-2))
  obtain ⟨a6, ha6⟩ := exB (p ∈ HP (-1) 0 (-6))
  obtain ⟨a7, ha7⟩ := exB (p ∈ HP 0 (-1) (-5))
  obtain ⟨a8, ha8⟩ := exB (p ∈ HP 1 0 0)
  obtain ⟨a9, ha9⟩ := exB (p ∈ HP (-1) 0 (-10))
  have g0 : (0 : Fin 6) ∈ σ ↔ (a0) = true := by
    rw [ha0]
    exact (h 0).symm
  have g1 : (1 : Fin 6) ∈ σ ↔ (a1 && a2) = true := by
    rw [Bool.and_eq_true, ha1, ha2]
    exact (h 1).symm
  have g2 : (2 : Fin 6) ∈ σ ↔ (a3 && (a4 && a5)) = true := by
    rw [Bool.and_eq_true, Bool.and_eq_true, ha3, ha4, ha5]
    exact (h 2).symm
  have g3 : (3 : Fin 6) ∈ σ ↔ (a1 && (a6 && a7)) = true := by
    rw [Bool.and_eq_true, Bool.and_eq_true, ha1, ha6, ha7]
    exact (h 3).symm
  have g4 : (4 : Fin 6) ∈ σ ↔ (a8 && (a2 && (a9 && a7))) = true := by
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, ha8, ha2, ha9, ha7]
    exact (h 4).symm
  have g5 : (5 : Fin 6) ∈ σ ↔ (a8 && (a2 && (a9 && (a7 && a6)))) = true := by
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, ha8, ha2, ha9, ha7, ha6]
    exact (h 5).symm
  have hσ : σ = ofB ![a0, a1 && a2, a3 && (a4 && a5), a1 && (a6 && a7), a8 && (a2 && (a9 && a7)), a8 && (a2 && (a9 && (a7 && a6)))] := by
    ext i
    rw [mem_ofB]
    fin_cases i
    · exact g0
    · exact g1
    · exact g2
    · exact g3
    · exact g4
    · exact g5
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7⟩ := rel p
  have k0 : (!(a0 && (a1 && a7))) = true := by
    refine notB _ (fun hc => ?_)
    rw [Bool.and_eq_true, Bool.and_eq_true] at hc
    exact r0 ⟨ha0.1 hc.1, ha1.1 hc.2.1, ha7.1 hc.2.2⟩
  have k1 : (!(a0 && (a3 && a5))) = true := by
    refine notB _ (fun hc => ?_)
    rw [Bool.and_eq_true, Bool.and_eq_true] at hc
    exact r1 ⟨ha0.1 hc.1, ha3.1 hc.2.1, ha5.1 hc.2.2⟩
  have k2 : (!(a1 && !a8)) = true := by
    refine notB _ (fun hc => ?_)
    rw [Bool.and_eq_true] at hc
    exact r2 ⟨ha1.1 hc.1, negB a8 _ ha8 hc.2⟩
  have k3 : (!(!a1 && !a6)) = true := by
    refine notB _ (fun hc => ?_)
    rw [Bool.and_eq_true] at hc
    exact r3 ⟨negB a1 _ ha1 hc.1, negB a6 _ ha6 hc.2⟩
  have k4 : (!(a6 && !a9)) = true := by
    refine notB _ (fun hc => ?_)
    rw [Bool.and_eq_true] at hc
    exact r4 ⟨ha6.1 hc.1, negB a9 _ ha9 hc.2⟩
  have k5 : (!(a5 && !a7)) = true := by
    refine notB _ (fun hc => ?_)
    rw [Bool.and_eq_true] at hc
    exact r5 ⟨ha5.1 hc.1, negB a7 _ ha7 hc.2⟩
  have k6 : (!(a2 && (a3 && a6))) = true := by
    refine notB _ (fun hc => ?_)
    rw [Bool.and_eq_true, Bool.and_eq_true] at hc
    exact r6 ⟨ha2.1 hc.1, ha3.1 hc.2.1, ha6.1 hc.2.2⟩
  have k7 : (!(a4 && (a5 && !a9))) = true := by
    refine notB _ (fun hc => ?_)
    rw [Bool.and_eq_true, Bool.and_eq_true] at hc
    exact r7 ⟨ha4.1 hc.1, ha5.1 hc.2.1, negB a9 _ ha9 hc.2.2⟩
  have hh : hypB a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 = true := by
    unfold hypB
    exact andB k0 (andB k1 (andB k2 (andB k3 (andB k4 (andB k5 (andB k6 k7))))))
  have hw := table a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hh
  rw [hσ]
  exact hw

theorem word_real (σ : Finset (Fin 6)) (h : σ ∈ code) : ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ σ := by
  simp only [code, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
  · refine ⟨!₂[(5 : ℝ), (1 : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_false (show ¬(((6 : ℝ) < (-1) * 5 + 2 * 1)) from by norm_num) (by decide)
    · exact iff_of_true (show ((4 : ℝ) < 1 * 5 + 0 * 1) ∧ ((0 : ℝ) < 0 * 5 + 1 * 1) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((13 : ℝ) < 2 * 5 + (-2) * 1) ∧ ((((-15) : ℝ) < (-2) * 5 + 2 * 1) ∧ (((-2) : ℝ) < 0 * 5 + (-1) * 1))) from by norm_num) (by decide)
    · exact iff_of_true (show ((4 : ℝ) < 1 * 5 + 0 * 1) ∧ ((((-6) : ℝ) < (-1) * 5 + 0 * 1) ∧ (((-5) : ℝ) < 0 * 5 + (-1) * 1)) from by norm_num) (by decide)
    · exact iff_of_true (show ((0 : ℝ) < 1 * 5 + 0 * 1) ∧ (((0 : ℝ) < 0 * 5 + 1 * 1) ∧ ((((-10) : ℝ) < (-1) * 5 + 0 * 1) ∧ (((-5) : ℝ) < 0 * 5 + (-1) * 1))) from by norm_num) (by decide)
    · exact iff_of_true (show ((0 : ℝ) < 1 * 5 + 0 * 1) ∧ (((0 : ℝ) < 0 * 5 + 1 * 1) ∧ ((((-10) : ℝ) < (-1) * 5 + 0 * 1) ∧ ((((-5) : ℝ) < 0 * 5 + (-1) * 1) ∧ (((-6) : ℝ) < (-1) * 5 + 0 * 1)))) from by norm_num) (by decide)
  · refine ⟨!₂[(1 : ℝ), (4 : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_true (show ((6 : ℝ) < (-1) * 1 + 2 * 4) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((4 : ℝ) < 1 * 1 + 0 * 4) ∧ ((0 : ℝ) < 0 * 1 + 1 * 4)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((13 : ℝ) < 2 * 1 + (-2) * 4) ∧ ((((-15) : ℝ) < (-2) * 1 + 2 * 4) ∧ (((-2) : ℝ) < 0 * 1 + (-1) * 4))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((4 : ℝ) < 1 * 1 + 0 * 4) ∧ ((((-6) : ℝ) < (-1) * 1 + 0 * 4) ∧ (((-5) : ℝ) < 0 * 1 + (-1) * 4))) from by norm_num) (by decide)
    · exact iff_of_true (show ((0 : ℝ) < 1 * 1 + 0 * 4) ∧ (((0 : ℝ) < 0 * 1 + 1 * 4) ∧ ((((-10) : ℝ) < (-1) * 1 + 0 * 4) ∧ (((-5) : ℝ) < 0 * 1 + (-1) * 4))) from by norm_num) (by decide)
    · exact iff_of_true (show ((0 : ℝ) < 1 * 1 + 0 * 4) ∧ (((0 : ℝ) < 0 * 1 + 1 * 4) ∧ ((((-10) : ℝ) < (-1) * 1 + 0 * 4) ∧ ((((-5) : ℝ) < 0 * 1 + (-1) * 4) ∧ (((-6) : ℝ) < (-1) * 1 + 0 * 4)))) from by norm_num) (by decide)
  · refine ⟨!₂[(8 : ℝ), (1 : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_false (show ¬(((6 : ℝ) < (-1) * 8 + 2 * 1)) from by norm_num) (by decide)
    · exact iff_of_true (show ((4 : ℝ) < 1 * 8 + 0 * 1) ∧ ((0 : ℝ) < 0 * 8 + 1 * 1) from by norm_num) (by decide)
    · exact iff_of_true (show ((13 : ℝ) < 2 * 8 + (-2) * 1) ∧ ((((-15) : ℝ) < (-2) * 8 + 2 * 1) ∧ (((-2) : ℝ) < 0 * 8 + (-1) * 1)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((4 : ℝ) < 1 * 8 + 0 * 1) ∧ ((((-6) : ℝ) < (-1) * 8 + 0 * 1) ∧ (((-5) : ℝ) < 0 * 8 + (-1) * 1))) from by norm_num) (by decide)
    · exact iff_of_true (show ((0 : ℝ) < 1 * 8 + 0 * 1) ∧ (((0 : ℝ) < 0 * 8 + 1 * 1) ∧ ((((-10) : ℝ) < (-1) * 8 + 0 * 1) ∧ (((-5) : ℝ) < 0 * 8 + (-1) * 1))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * 8 + 0 * 1) ∧ (((0 : ℝ) < 0 * 8 + 1 * 1) ∧ ((((-10) : ℝ) < (-1) * 8 + 0 * 1) ∧ ((((-5) : ℝ) < 0 * 8 + (-1) * 1) ∧ (((-6) : ℝ) < (-1) * 8 + 0 * 1))))) from by norm_num) (by decide)
  · refine ⟨!₂[(5 : ℝ), (6 : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_true (show ((6 : ℝ) < (-1) * 5 + 2 * 6) from by norm_num) (by decide)
    · exact iff_of_true (show ((4 : ℝ) < 1 * 5 + 0 * 6) ∧ ((0 : ℝ) < 0 * 5 + 1 * 6) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((13 : ℝ) < 2 * 5 + (-2) * 6) ∧ ((((-15) : ℝ) < (-2) * 5 + 2 * 6) ∧ (((-2) : ℝ) < 0 * 5 + (-1) * 6))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((4 : ℝ) < 1 * 5 + 0 * 6) ∧ ((((-6) : ℝ) < (-1) * 5 + 0 * 6) ∧ (((-5) : ℝ) < 0 * 5 + (-1) * 6))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * 5 + 0 * 6) ∧ (((0 : ℝ) < 0 * 5 + 1 * 6) ∧ ((((-10) : ℝ) < (-1) * 5 + 0 * 6) ∧ (((-5) : ℝ) < 0 * 5 + (-1) * 6)))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * 5 + 0 * 6) ∧ (((0 : ℝ) < 0 * 5 + 1 * 6) ∧ ((((-10) : ℝ) < (-1) * 5 + 0 * 6) ∧ ((((-5) : ℝ) < 0 * 5 + (-1) * 6) ∧ (((-6) : ℝ) < (-1) * 5 + 0 * 6))))) from by norm_num) (by decide)
  · refine ⟨!₂[(5 : ℝ), ((-2) : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_false (show ¬(((6 : ℝ) < (-1) * 5 + 2 * (-2))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((4 : ℝ) < 1 * 5 + 0 * (-2)) ∧ ((0 : ℝ) < 0 * 5 + 1 * (-2))) from by norm_num) (by decide)
    · exact iff_of_true (show ((13 : ℝ) < 2 * 5 + (-2) * (-2)) ∧ ((((-15) : ℝ) < (-2) * 5 + 2 * (-2)) ∧ (((-2) : ℝ) < 0 * 5 + (-1) * (-2))) from by norm_num) (by decide)
    · exact iff_of_true (show ((4 : ℝ) < 1 * 5 + 0 * (-2)) ∧ ((((-6) : ℝ) < (-1) * 5 + 0 * (-2)) ∧ (((-5) : ℝ) < 0 * 5 + (-1) * (-2))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * 5 + 0 * (-2)) ∧ (((0 : ℝ) < 0 * 5 + 1 * (-2)) ∧ ((((-10) : ℝ) < (-1) * 5 + 0 * (-2)) ∧ (((-5) : ℝ) < 0 * 5 + (-1) * (-2))))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * 5 + 0 * (-2)) ∧ (((0 : ℝ) < 0 * 5 + 1 * (-2)) ∧ ((((-10) : ℝ) < (-1) * 5 + 0 * (-2)) ∧ ((((-5) : ℝ) < 0 * 5 + (-1) * (-2)) ∧ (((-6) : ℝ) < (-1) * 5 + 0 * (-2)))))) from by norm_num) (by decide)
  · refine ⟨!₂[(6 : ℝ), (1 : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_false (show ¬(((6 : ℝ) < (-1) * 6 + 2 * 1)) from by norm_num) (by decide)
    · exact iff_of_true (show ((4 : ℝ) < 1 * 6 + 0 * 1) ∧ ((0 : ℝ) < 0 * 6 + 1 * 1) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((13 : ℝ) < 2 * 6 + (-2) * 1) ∧ ((((-15) : ℝ) < (-2) * 6 + 2 * 1) ∧ (((-2) : ℝ) < 0 * 6 + (-1) * 1))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((4 : ℝ) < 1 * 6 + 0 * 1) ∧ ((((-6) : ℝ) < (-1) * 6 + 0 * 1) ∧ (((-5) : ℝ) < 0 * 6 + (-1) * 1))) from by norm_num) (by decide)
    · exact iff_of_true (show ((0 : ℝ) < 1 * 6 + 0 * 1) ∧ (((0 : ℝ) < 0 * 6 + 1 * 1) ∧ ((((-10) : ℝ) < (-1) * 6 + 0 * 1) ∧ (((-5) : ℝ) < 0 * 6 + (-1) * 1))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * 6 + 0 * 1) ∧ (((0 : ℝ) < 0 * 6 + 1 * 1) ∧ ((((-10) : ℝ) < (-1) * 6 + 0 * 1) ∧ ((((-5) : ℝ) < 0 * 6 + (-1) * 1) ∧ (((-6) : ℝ) < (-1) * 6 + 0 * 1))))) from by norm_num) (by decide)
  · refine ⟨!₂[(1 : ℝ), (1 : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_false (show ¬(((6 : ℝ) < (-1) * 1 + 2 * 1)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((4 : ℝ) < 1 * 1 + 0 * 1) ∧ ((0 : ℝ) < 0 * 1 + 1 * 1)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((13 : ℝ) < 2 * 1 + (-2) * 1) ∧ ((((-15) : ℝ) < (-2) * 1 + 2 * 1) ∧ (((-2) : ℝ) < 0 * 1 + (-1) * 1))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((4 : ℝ) < 1 * 1 + 0 * 1) ∧ ((((-6) : ℝ) < (-1) * 1 + 0 * 1) ∧ (((-5) : ℝ) < 0 * 1 + (-1) * 1))) from by norm_num) (by decide)
    · exact iff_of_true (show ((0 : ℝ) < 1 * 1 + 0 * 1) ∧ (((0 : ℝ) < 0 * 1 + 1 * 1) ∧ ((((-10) : ℝ) < (-1) * 1 + 0 * 1) ∧ (((-5) : ℝ) < 0 * 1 + (-1) * 1))) from by norm_num) (by decide)
    · exact iff_of_true (show ((0 : ℝ) < 1 * 1 + 0 * 1) ∧ (((0 : ℝ) < 0 * 1 + 1 * 1) ∧ ((((-10) : ℝ) < (-1) * 1 + 0 * 1) ∧ ((((-5) : ℝ) < 0 * 1 + (-1) * 1) ∧ (((-6) : ℝ) < (-1) * 1 + 0 * 1)))) from by norm_num) (by decide)
  · refine ⟨!₂[((-12) : ℝ), ((-2) : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_true (show ((6 : ℝ) < (-1) * (-12) + 2 * (-2)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((4 : ℝ) < 1 * (-12) + 0 * (-2)) ∧ ((0 : ℝ) < 0 * (-12) + 1 * (-2))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((13 : ℝ) < 2 * (-12) + (-2) * (-2)) ∧ ((((-15) : ℝ) < (-2) * (-12) + 2 * (-2)) ∧ (((-2) : ℝ) < 0 * (-12) + (-1) * (-2)))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((4 : ℝ) < 1 * (-12) + 0 * (-2)) ∧ ((((-6) : ℝ) < (-1) * (-12) + 0 * (-2)) ∧ (((-5) : ℝ) < 0 * (-12) + (-1) * (-2)))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * (-12) + 0 * (-2)) ∧ (((0 : ℝ) < 0 * (-12) + 1 * (-2)) ∧ ((((-10) : ℝ) < (-1) * (-12) + 0 * (-2)) ∧ (((-5) : ℝ) < 0 * (-12) + (-1) * (-2))))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * (-12) + 0 * (-2)) ∧ (((0 : ℝ) < 0 * (-12) + 1 * (-2)) ∧ ((((-10) : ℝ) < (-1) * (-12) + 0 * (-2)) ∧ ((((-5) : ℝ) < 0 * (-12) + (-1) * (-2)) ∧ (((-6) : ℝ) < (-1) * (-12) + 0 * (-2)))))) from by norm_num) (by decide)
  · refine ⟨!₂[(5 : ℝ), (5 : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_false (show ¬(((6 : ℝ) < (-1) * 5 + 2 * 5)) from by norm_num) (by decide)
    · exact iff_of_true (show ((4 : ℝ) < 1 * 5 + 0 * 5) ∧ ((0 : ℝ) < 0 * 5 + 1 * 5) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((13 : ℝ) < 2 * 5 + (-2) * 5) ∧ ((((-15) : ℝ) < (-2) * 5 + 2 * 5) ∧ (((-2) : ℝ) < 0 * 5 + (-1) * 5))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((4 : ℝ) < 1 * 5 + 0 * 5) ∧ ((((-6) : ℝ) < (-1) * 5 + 0 * 5) ∧ (((-5) : ℝ) < 0 * 5 + (-1) * 5))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * 5 + 0 * 5) ∧ (((0 : ℝ) < 0 * 5 + 1 * 5) ∧ ((((-10) : ℝ) < (-1) * 5 + 0 * 5) ∧ (((-5) : ℝ) < 0 * 5 + (-1) * 5)))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * 5 + 0 * 5) ∧ (((0 : ℝ) < 0 * 5 + 1 * 5) ∧ ((((-10) : ℝ) < (-1) * 5 + 0 * 5) ∧ ((((-5) : ℝ) < 0 * 5 + (-1) * 5) ∧ (((-6) : ℝ) < (-1) * 5 + 0 * 5))))) from by norm_num) (by decide)
  · refine ⟨!₂[((-5) : ℝ), ((-12) : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_false (show ¬(((6 : ℝ) < (-1) * (-5) + 2 * (-12))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((4 : ℝ) < 1 * (-5) + 0 * (-12)) ∧ ((0 : ℝ) < 0 * (-5) + 1 * (-12))) from by norm_num) (by decide)
    · exact iff_of_true (show ((13 : ℝ) < 2 * (-5) + (-2) * (-12)) ∧ ((((-15) : ℝ) < (-2) * (-5) + 2 * (-12)) ∧ (((-2) : ℝ) < 0 * (-5) + (-1) * (-12))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((4 : ℝ) < 1 * (-5) + 0 * (-12)) ∧ ((((-6) : ℝ) < (-1) * (-5) + 0 * (-12)) ∧ (((-5) : ℝ) < 0 * (-5) + (-1) * (-12)))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * (-5) + 0 * (-12)) ∧ (((0 : ℝ) < 0 * (-5) + 1 * (-12)) ∧ ((((-10) : ℝ) < (-1) * (-5) + 0 * (-12)) ∧ (((-5) : ℝ) < 0 * (-5) + (-1) * (-12))))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * (-5) + 0 * (-12)) ∧ (((0 : ℝ) < 0 * (-5) + 1 * (-12)) ∧ ((((-10) : ℝ) < (-1) * (-5) + 0 * (-12)) ∧ ((((-5) : ℝ) < 0 * (-5) + (-1) * (-12)) ∧ (((-6) : ℝ) < (-1) * (-5) + 0 * (-12)))))) from by norm_num) (by decide)
  · refine ⟨!₂[(5 : ℝ), ((-12) : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_false (show ¬(((6 : ℝ) < (-1) * 5 + 2 * (-12))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((4 : ℝ) < 1 * 5 + 0 * (-12)) ∧ ((0 : ℝ) < 0 * 5 + 1 * (-12))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((13 : ℝ) < 2 * 5 + (-2) * (-12)) ∧ ((((-15) : ℝ) < (-2) * 5 + 2 * (-12)) ∧ (((-2) : ℝ) < 0 * 5 + (-1) * (-12)))) from by norm_num) (by decide)
    · exact iff_of_true (show ((4 : ℝ) < 1 * 5 + 0 * (-12)) ∧ ((((-6) : ℝ) < (-1) * 5 + 0 * (-12)) ∧ (((-5) : ℝ) < 0 * 5 + (-1) * (-12))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * 5 + 0 * (-12)) ∧ (((0 : ℝ) < 0 * 5 + 1 * (-12)) ∧ ((((-10) : ℝ) < (-1) * 5 + 0 * (-12)) ∧ (((-5) : ℝ) < 0 * 5 + (-1) * (-12))))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * 5 + 0 * (-12)) ∧ (((0 : ℝ) < 0 * 5 + 1 * (-12)) ∧ ((((-10) : ℝ) < (-1) * 5 + 0 * (-12)) ∧ ((((-5) : ℝ) < 0 * 5 + (-1) * (-12)) ∧ (((-6) : ℝ) < (-1) * 5 + 0 * (-12)))))) from by norm_num) (by decide)
  · refine ⟨!₂[((-12) : ℝ), ((-12) : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_false (show ¬(((6 : ℝ) < (-1) * (-12) + 2 * (-12))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((4 : ℝ) < 1 * (-12) + 0 * (-12)) ∧ ((0 : ℝ) < 0 * (-12) + 1 * (-12))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((13 : ℝ) < 2 * (-12) + (-2) * (-12)) ∧ ((((-15) : ℝ) < (-2) * (-12) + 2 * (-12)) ∧ (((-2) : ℝ) < 0 * (-12) + (-1) * (-12)))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((4 : ℝ) < 1 * (-12) + 0 * (-12)) ∧ ((((-6) : ℝ) < (-1) * (-12) + 0 * (-12)) ∧ (((-5) : ℝ) < 0 * (-12) + (-1) * (-12)))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * (-12) + 0 * (-12)) ∧ (((0 : ℝ) < 0 * (-12) + 1 * (-12)) ∧ ((((-10) : ℝ) < (-1) * (-12) + 0 * (-12)) ∧ (((-5) : ℝ) < 0 * (-12) + (-1) * (-12))))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * (-12) + 0 * (-12)) ∧ (((0 : ℝ) < 0 * (-12) + 1 * (-12)) ∧ ((((-10) : ℝ) < (-1) * (-12) + 0 * (-12)) ∧ ((((-5) : ℝ) < 0 * (-12) + (-1) * (-12)) ∧ (((-6) : ℝ) < (-1) * (-12) + 0 * (-12)))))) from by norm_num) (by decide)

theorem main' : 
    ∃ (d : ℕ) (U : Fin 6 → Set (EuclideanSpace ℝ (Fin d))),
      (∀ i, IsOpen (U i) ∧ Convex ℝ (U i)) ∧
      ∀ σ : Finset (Fin 6), σ ∈ code ↔
        ∃ x : EuclideanSpace ℝ (Fin d), ∀ i : Fin 6, x ∈ U i ↔ i ∈ σ
    := by
  refine ⟨2, U, fun i => ⟨U_open i, U_convex i⟩, fun σ => ⟨word_real σ, ?_⟩⟩
  rintro ⟨p, h⟩
  exact word_mem σ p h

end OMA.NEURALCODESIXNEURONS5MAX5

theorem OMA.solution : type_of% @OMA.S_neural_code_six_neurons_5max_5.main := by
  exact OMA.NEURALCODESIXNEURONS5MAX5.main'
