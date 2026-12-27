import OMAStatements.S_neural_code_six_neurons_7max_9
import Mathlib

namespace OMA.NEURALCODESIXNEURONS7MAX9

open OMA.S_neural_code_six_neurons_7max_9

open OMA.S_neural_code_six_neurons_7max_9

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
  ![HP 0 1 9,
    HP 1 0 9,
    HP (-1) (-1) (-1),
    HP 1 0 0 ∩ (HP 0 1 0 ∩ (HP (-1) (-1) (-10) ∩ HP 1 1 2)),
    HP 1 0 0 ∩ (HP 0 1 0 ∩ (HP (-1) (-1) (-10) ∩ HP (-1) 0 (-8))),
    HP 1 0 0 ∩ (HP 0 1 0 ∩ (HP (-1) (-1) (-10) ∩ HP 0 (-1) (-8)))]

theorem U_open (i : Fin 6) : IsOpen (U i) := by
  fin_cases i
  · exact (HP_open _ _ _)
  · exact (HP_open _ _ _)
  · exact (HP_open _ _ _)
  · exact (HP_open _ _ _).inter ((HP_open _ _ _).inter ((HP_open _ _ _).inter (HP_open _ _ _)))
  · exact (HP_open _ _ _).inter ((HP_open _ _ _).inter ((HP_open _ _ _).inter (HP_open _ _ _)))
  · exact (HP_open _ _ _).inter ((HP_open _ _ _).inter ((HP_open _ _ _).inter (HP_open _ _ _)))

theorem U_convex (i : Fin 6) : Convex ℝ (U i) := by
  fin_cases i
  · exact (HP_convex _ _ _)
  · exact (HP_convex _ _ _)
  · exact (HP_convex _ _ _)
  · exact (HP_convex _ _ _).inter ((HP_convex _ _ _).inter ((HP_convex _ _ _).inter (HP_convex _ _ _)))
  · exact (HP_convex _ _ _).inter ((HP_convex _ _ _).inter ((HP_convex _ _ _).inter (HP_convex _ _ _)))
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
  {{0, 3, 4}, {1, 3, 5}, {2, 4, 5}, {3, 4, 5}, {0, 1}, {0, 2}, {1, 2}, {3, 4}, {3, 5}, {4, 5}, {0}, {1}, {2}, ∅}

theorem table : ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 : Bool,
    (¬(a0 = true ∧ a1 = true ∧ a2 = true) ∧
     ¬(a0 = true ∧ a8 = true) ∧
     ¬(a1 = true ∧ a7 = true) ∧
     ¬(a2 = true ∧ a6 = true) ∧
     ¬(a3 = true ∧ ¬(a6 = true) ∧ ¬(a8 = true)) ∧
     ¬(a4 = true ∧ ¬(a6 = true) ∧ ¬(a7 = true)) ∧
     ¬(a5 = true ∧ ¬(a7 = true) ∧ ¬(a8 = true))) →
    ofB ![a0, a1, a2, a3 && (a4 && (a5 && a6)), a3 && (a4 && (a5 && a7)), a3 && (a4 && (a5 && a8))] ∈ codeF := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8
  cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> cases a5 <;> cases a6 <;> cases a7 <;> cases a8 <;> decide +kernel

theorem rel (p : E) :
    ¬(p ∈ HP 0 1 9 ∧ p ∈ HP 1 0 9 ∧ p ∈ HP (-1) (-1) (-1)) ∧
    ¬(p ∈ HP 0 1 9 ∧ p ∈ HP 0 (-1) (-8)) ∧
    ¬(p ∈ HP 1 0 9 ∧ p ∈ HP (-1) 0 (-8)) ∧
    ¬(p ∈ HP (-1) (-1) (-1) ∧ p ∈ HP 1 1 2) ∧
    ¬(p ∈ HP 1 0 0 ∧ ¬(p ∈ HP 1 1 2) ∧ ¬(p ∈ HP 0 (-1) (-8))) ∧
    ¬(p ∈ HP 0 1 0 ∧ ¬(p ∈ HP 1 1 2) ∧ ¬(p ∈ HP (-1) 0 (-8))) ∧
    ¬(p ∈ HP (-1) (-1) (-10) ∧ ¬(p ∈ HP (-1) 0 (-8)) ∧ ¬(p ∈ HP 0 (-1) (-8))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨u, v, w⟩
    have u' : (9 : ℝ) < 0 * p 0 + 1 * p 1 := u
    have v' : (9 : ℝ) < 1 * p 0 + 0 * p 1 := v
    have w' : ((-1) : ℝ) < (-1) * p 0 + (-1) * p 1 := w
    linarith
  · rintro ⟨u, v⟩
    have u' : (9 : ℝ) < 0 * p 0 + 1 * p 1 := u
    have v' : ((-8) : ℝ) < 0 * p 0 + (-1) * p 1 := v
    linarith
  · rintro ⟨u, v⟩
    have u' : (9 : ℝ) < 1 * p 0 + 0 * p 1 := u
    have v' : ((-8) : ℝ) < (-1) * p 0 + 0 * p 1 := v
    linarith
  · rintro ⟨u, v⟩
    have u' : ((-1) : ℝ) < (-1) * p 0 + (-1) * p 1 := u
    have v' : (2 : ℝ) < 1 * p 0 + 1 * p 1 := v
    linarith
  · rintro ⟨u, v, w⟩
    have u' : (0 : ℝ) < 1 * p 0 + 0 * p 1 := u
    have v' : ¬((2 : ℝ) < 1 * p 0 + 1 * p 1) := v
    have w' : ¬(((-8) : ℝ) < 0 * p 0 + (-1) * p 1) := w
    linarith
  · rintro ⟨u, v, w⟩
    have u' : (0 : ℝ) < 0 * p 0 + 1 * p 1 := u
    have v' : ¬((2 : ℝ) < 1 * p 0 + 1 * p 1) := v
    have w' : ¬(((-8) : ℝ) < (-1) * p 0 + 0 * p 1) := w
    linarith
  · rintro ⟨u, v, w⟩
    have u' : ((-10) : ℝ) < (-1) * p 0 + (-1) * p 1 := u
    have v' : ¬(((-8) : ℝ) < (-1) * p 0 + 0 * p 1) := v
    have w' : ¬(((-8) : ℝ) < 0 * p 0 + (-1) * p 1) := w
    linarith

theorem word_mem (σ : Finset (Fin 6)) (p : E) (h : ∀ i, p ∈ U i ↔ i ∈ σ) : σ ∈ code := by
  obtain ⟨a0, ha0⟩ := exB (p ∈ HP 0 1 9)
  obtain ⟨a1, ha1⟩ := exB (p ∈ HP 1 0 9)
  obtain ⟨a2, ha2⟩ := exB (p ∈ HP (-1) (-1) (-1))
  obtain ⟨a3, ha3⟩ := exB (p ∈ HP 1 0 0)
  obtain ⟨a4, ha4⟩ := exB (p ∈ HP 0 1 0)
  obtain ⟨a5, ha5⟩ := exB (p ∈ HP (-1) (-1) (-10))
  obtain ⟨a6, ha6⟩ := exB (p ∈ HP 1 1 2)
  obtain ⟨a7, ha7⟩ := exB (p ∈ HP (-1) 0 (-8))
  obtain ⟨a8, ha8⟩ := exB (p ∈ HP 0 (-1) (-8))
  have g0 : (0 : Fin 6) ∈ σ ↔ (a0) = true := by
    rw [ha0]
    exact (h 0).symm
  have g1 : (1 : Fin 6) ∈ σ ↔ (a1) = true := by
    rw [ha1]
    exact (h 1).symm
  have g2 : (2 : Fin 6) ∈ σ ↔ (a2) = true := by
    rw [ha2]
    exact (h 2).symm
  have g3 : (3 : Fin 6) ∈ σ ↔ (a3 && (a4 && (a5 && a6))) = true := by
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, ha3, ha4, ha5, ha6]
    exact (h 3).symm
  have g4 : (4 : Fin 6) ∈ σ ↔ (a3 && (a4 && (a5 && a7))) = true := by
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, ha3, ha4, ha5, ha7]
    exact (h 4).symm
  have g5 : (5 : Fin 6) ∈ σ ↔ (a3 && (a4 && (a5 && a8))) = true := by
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, ha3, ha4, ha5, ha8]
    exact (h 5).symm
  have hσ : σ = ofB ![a0, a1, a2, a3 && (a4 && (a5 && a6)), a3 && (a4 && (a5 && a7)), a3 && (a4 && (a5 && a8))] := by
    ext i
    rw [mem_ofB]
    fin_cases i
    · exact g0
    · exact g1
    · exact g2
    · exact g3
    · exact g4
    · exact g5
  obtain ⟨r0, r1, r2, r3, r4, r5, r6⟩ := rel p
  have hw := table a0 a1 a2 a3 a4 a5 a6 a7 a8
    ⟨fun hc => r0 ⟨ha0.1 hc.1, ha1.1 hc.2.1, ha2.1 hc.2.2⟩,
     fun hc => r1 ⟨ha0.1 hc.1, ha8.1 hc.2⟩,
     fun hc => r2 ⟨ha1.1 hc.1, ha7.1 hc.2⟩,
     fun hc => r3 ⟨ha2.1 hc.1, ha6.1 hc.2⟩,
     fun hc => r4 ⟨ha3.1 hc.1, fun hw => hc.2.1 (ha6.2 hw), fun hw => hc.2.2 (ha8.2 hw)⟩,
     fun hc => r5 ⟨ha4.1 hc.1, fun hw => hc.2.1 (ha6.2 hw), fun hw => hc.2.2 (ha7.2 hw)⟩,
     fun hc => r6 ⟨ha5.1 hc.1, fun hw => hc.2.1 (ha7.2 hw), fun hw => hc.2.2 (ha8.2 hw)⟩⟩
  rw [hσ]
  exact hw

theorem word_real (σ : Finset (Fin 6)) (h : σ ∈ code) : ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ σ := by
  simp only [code, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
  · refine ⟨!₂[((1/4) : ℝ), ((37/4) : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_true (show ((9 : ℝ) < 0 * (1/4) + 1 * (37/4)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((9 : ℝ) < 1 * (1/4) + 0 * (37/4))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-1) : ℝ) < (-1) * (1/4) + (-1) * (37/4))) from by norm_num) (by decide)
    · exact iff_of_true (show ((0 : ℝ) < 1 * (1/4) + 0 * (37/4)) ∧ (((0 : ℝ) < 0 * (1/4) + 1 * (37/4)) ∧ ((((-10) : ℝ) < (-1) * (1/4) + (-1) * (37/4)) ∧ ((2 : ℝ) < 1 * (1/4) + 1 * (37/4)))) from by norm_num) (by decide)
    · exact iff_of_true (show ((0 : ℝ) < 1 * (1/4) + 0 * (37/4)) ∧ (((0 : ℝ) < 0 * (1/4) + 1 * (37/4)) ∧ ((((-10) : ℝ) < (-1) * (1/4) + (-1) * (37/4)) ∧ (((-8) : ℝ) < (-1) * (1/4) + 0 * (37/4)))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * (1/4) + 0 * (37/4)) ∧ (((0 : ℝ) < 0 * (1/4) + 1 * (37/4)) ∧ ((((-10) : ℝ) < (-1) * (1/4) + (-1) * (37/4)) ∧ (((-8) : ℝ) < 0 * (1/4) + (-1) * (37/4))))) from by norm_num) (by decide)
  · refine ⟨!₂[((37/4) : ℝ), ((1/4) : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_false (show ¬(((9 : ℝ) < 0 * (37/4) + 1 * (1/4))) from by norm_num) (by decide)
    · exact iff_of_true (show ((9 : ℝ) < 1 * (37/4) + 0 * (1/4)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-1) : ℝ) < (-1) * (37/4) + (-1) * (1/4))) from by norm_num) (by decide)
    · exact iff_of_true (show ((0 : ℝ) < 1 * (37/4) + 0 * (1/4)) ∧ (((0 : ℝ) < 0 * (37/4) + 1 * (1/4)) ∧ ((((-10) : ℝ) < (-1) * (37/4) + (-1) * (1/4)) ∧ ((2 : ℝ) < 1 * (37/4) + 1 * (1/4)))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * (37/4) + 0 * (1/4)) ∧ (((0 : ℝ) < 0 * (37/4) + 1 * (1/4)) ∧ ((((-10) : ℝ) < (-1) * (37/4) + (-1) * (1/4)) ∧ (((-8) : ℝ) < (-1) * (37/4) + 0 * (1/4))))) from by norm_num) (by decide)
    · exact iff_of_true (show ((0 : ℝ) < 1 * (37/4) + 0 * (1/4)) ∧ (((0 : ℝ) < 0 * (37/4) + 1 * (1/4)) ∧ ((((-10) : ℝ) < (-1) * (37/4) + (-1) * (1/4)) ∧ (((-8) : ℝ) < 0 * (37/4) + (-1) * (1/4)))) from by norm_num) (by decide)
  · refine ⟨!₂[((1/4) : ℝ), ((1/4) : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_false (show ¬(((9 : ℝ) < 0 * (1/4) + 1 * (1/4))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((9 : ℝ) < 1 * (1/4) + 0 * (1/4))) from by norm_num) (by decide)
    · exact iff_of_true (show (((-1) : ℝ) < (-1) * (1/4) + (-1) * (1/4)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * (1/4) + 0 * (1/4)) ∧ (((0 : ℝ) < 0 * (1/4) + 1 * (1/4)) ∧ ((((-10) : ℝ) < (-1) * (1/4) + (-1) * (1/4)) ∧ ((2 : ℝ) < 1 * (1/4) + 1 * (1/4))))) from by norm_num) (by decide)
    · exact iff_of_true (show ((0 : ℝ) < 1 * (1/4) + 0 * (1/4)) ∧ (((0 : ℝ) < 0 * (1/4) + 1 * (1/4)) ∧ ((((-10) : ℝ) < (-1) * (1/4) + (-1) * (1/4)) ∧ (((-8) : ℝ) < (-1) * (1/4) + 0 * (1/4)))) from by norm_num) (by decide)
    · exact iff_of_true (show ((0 : ℝ) < 1 * (1/4) + 0 * (1/4)) ∧ (((0 : ℝ) < 0 * (1/4) + 1 * (1/4)) ∧ ((((-10) : ℝ) < (-1) * (1/4) + (-1) * (1/4)) ∧ (((-8) : ℝ) < 0 * (1/4) + (-1) * (1/4)))) from by norm_num) (by decide)
  · refine ⟨!₂[(1 : ℝ), (2 : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_false (show ¬(((9 : ℝ) < 0 * 1 + 1 * 2)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((9 : ℝ) < 1 * 1 + 0 * 2)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-1) : ℝ) < (-1) * 1 + (-1) * 2)) from by norm_num) (by decide)
    · exact iff_of_true (show ((0 : ℝ) < 1 * 1 + 0 * 2) ∧ (((0 : ℝ) < 0 * 1 + 1 * 2) ∧ ((((-10) : ℝ) < (-1) * 1 + (-1) * 2) ∧ ((2 : ℝ) < 1 * 1 + 1 * 2))) from by norm_num) (by decide)
    · exact iff_of_true (show ((0 : ℝ) < 1 * 1 + 0 * 2) ∧ (((0 : ℝ) < 0 * 1 + 1 * 2) ∧ ((((-10) : ℝ) < (-1) * 1 + (-1) * 2) ∧ (((-8) : ℝ) < (-1) * 1 + 0 * 2))) from by norm_num) (by decide)
    · exact iff_of_true (show ((0 : ℝ) < 1 * 1 + 0 * 2) ∧ (((0 : ℝ) < 0 * 1 + 1 * 2) ∧ ((((-10) : ℝ) < (-1) * 1 + (-1) * 2) ∧ (((-8) : ℝ) < 0 * 1 + (-1) * 2))) from by norm_num) (by decide)
  · refine ⟨!₂[(10 : ℝ), (10 : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_true (show ((9 : ℝ) < 0 * 10 + 1 * 10) from by norm_num) (by decide)
    · exact iff_of_true (show ((9 : ℝ) < 1 * 10 + 0 * 10) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-1) : ℝ) < (-1) * 10 + (-1) * 10)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * 10 + 0 * 10) ∧ (((0 : ℝ) < 0 * 10 + 1 * 10) ∧ ((((-10) : ℝ) < (-1) * 10 + (-1) * 10) ∧ ((2 : ℝ) < 1 * 10 + 1 * 10)))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * 10 + 0 * 10) ∧ (((0 : ℝ) < 0 * 10 + 1 * 10) ∧ ((((-10) : ℝ) < (-1) * 10 + (-1) * 10) ∧ (((-8) : ℝ) < (-1) * 10 + 0 * 10)))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * 10 + 0 * 10) ∧ (((0 : ℝ) < 0 * 10 + 1 * 10) ∧ ((((-10) : ℝ) < (-1) * 10 + (-1) * 10) ∧ (((-8) : ℝ) < 0 * 10 + (-1) * 10)))) from by norm_num) (by decide)
  · refine ⟨!₂[((-14) : ℝ), (10 : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_true (show ((9 : ℝ) < 0 * (-14) + 1 * 10) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((9 : ℝ) < 1 * (-14) + 0 * 10)) from by norm_num) (by decide)
    · exact iff_of_true (show (((-1) : ℝ) < (-1) * (-14) + (-1) * 10) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * (-14) + 0 * 10) ∧ (((0 : ℝ) < 0 * (-14) + 1 * 10) ∧ ((((-10) : ℝ) < (-1) * (-14) + (-1) * 10) ∧ ((2 : ℝ) < 1 * (-14) + 1 * 10)))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * (-14) + 0 * 10) ∧ (((0 : ℝ) < 0 * (-14) + 1 * 10) ∧ ((((-10) : ℝ) < (-1) * (-14) + (-1) * 10) ∧ (((-8) : ℝ) < (-1) * (-14) + 0 * 10)))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * (-14) + 0 * 10) ∧ (((0 : ℝ) < 0 * (-14) + 1 * 10) ∧ ((((-10) : ℝ) < (-1) * (-14) + (-1) * 10) ∧ (((-8) : ℝ) < 0 * (-14) + (-1) * 10)))) from by norm_num) (by decide)
  · refine ⟨!₂[(10 : ℝ), ((-14) : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_false (show ¬(((9 : ℝ) < 0 * 10 + 1 * (-14))) from by norm_num) (by decide)
    · exact iff_of_true (show ((9 : ℝ) < 1 * 10 + 0 * (-14)) from by norm_num) (by decide)
    · exact iff_of_true (show (((-1) : ℝ) < (-1) * 10 + (-1) * (-14)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * 10 + 0 * (-14)) ∧ (((0 : ℝ) < 0 * 10 + 1 * (-14)) ∧ ((((-10) : ℝ) < (-1) * 10 + (-1) * (-14)) ∧ ((2 : ℝ) < 1 * 10 + 1 * (-14))))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * 10 + 0 * (-14)) ∧ (((0 : ℝ) < 0 * 10 + 1 * (-14)) ∧ ((((-10) : ℝ) < (-1) * 10 + (-1) * (-14)) ∧ (((-8) : ℝ) < (-1) * 10 + 0 * (-14))))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * 10 + 0 * (-14)) ∧ (((0 : ℝ) < 0 * 10 + 1 * (-14)) ∧ ((((-10) : ℝ) < (-1) * 10 + (-1) * (-14)) ∧ (((-8) : ℝ) < 0 * 10 + (-1) * (-14))))) from by norm_num) (by decide)
  · refine ⟨!₂[(1 : ℝ), (8 : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_false (show ¬(((9 : ℝ) < 0 * 1 + 1 * 8)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((9 : ℝ) < 1 * 1 + 0 * 8)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-1) : ℝ) < (-1) * 1 + (-1) * 8)) from by norm_num) (by decide)
    · exact iff_of_true (show ((0 : ℝ) < 1 * 1 + 0 * 8) ∧ (((0 : ℝ) < 0 * 1 + 1 * 8) ∧ ((((-10) : ℝ) < (-1) * 1 + (-1) * 8) ∧ ((2 : ℝ) < 1 * 1 + 1 * 8))) from by norm_num) (by decide)
    · exact iff_of_true (show ((0 : ℝ) < 1 * 1 + 0 * 8) ∧ (((0 : ℝ) < 0 * 1 + 1 * 8) ∧ ((((-10) : ℝ) < (-1) * 1 + (-1) * 8) ∧ (((-8) : ℝ) < (-1) * 1 + 0 * 8))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * 1 + 0 * 8) ∧ (((0 : ℝ) < 0 * 1 + 1 * 8) ∧ ((((-10) : ℝ) < (-1) * 1 + (-1) * 8) ∧ (((-8) : ℝ) < 0 * 1 + (-1) * 8)))) from by norm_num) (by decide)
  · refine ⟨!₂[(8 : ℝ), (1 : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_false (show ¬(((9 : ℝ) < 0 * 8 + 1 * 1)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((9 : ℝ) < 1 * 8 + 0 * 1)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-1) : ℝ) < (-1) * 8 + (-1) * 1)) from by norm_num) (by decide)
    · exact iff_of_true (show ((0 : ℝ) < 1 * 8 + 0 * 1) ∧ (((0 : ℝ) < 0 * 8 + 1 * 1) ∧ ((((-10) : ℝ) < (-1) * 8 + (-1) * 1) ∧ ((2 : ℝ) < 1 * 8 + 1 * 1))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * 8 + 0 * 1) ∧ (((0 : ℝ) < 0 * 8 + 1 * 1) ∧ ((((-10) : ℝ) < (-1) * 8 + (-1) * 1) ∧ (((-8) : ℝ) < (-1) * 8 + 0 * 1)))) from by norm_num) (by decide)
    · exact iff_of_true (show ((0 : ℝ) < 1 * 8 + 0 * 1) ∧ (((0 : ℝ) < 0 * 8 + 1 * 1) ∧ ((((-10) : ℝ) < (-1) * 8 + (-1) * 1) ∧ (((-8) : ℝ) < 0 * 8 + (-1) * 1))) from by norm_num) (by decide)
  · refine ⟨!₂[(1 : ℝ), (1 : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_false (show ¬(((9 : ℝ) < 0 * 1 + 1 * 1)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((9 : ℝ) < 1 * 1 + 0 * 1)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-1) : ℝ) < (-1) * 1 + (-1) * 1)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * 1 + 0 * 1) ∧ (((0 : ℝ) < 0 * 1 + 1 * 1) ∧ ((((-10) : ℝ) < (-1) * 1 + (-1) * 1) ∧ ((2 : ℝ) < 1 * 1 + 1 * 1)))) from by norm_num) (by decide)
    · exact iff_of_true (show ((0 : ℝ) < 1 * 1 + 0 * 1) ∧ (((0 : ℝ) < 0 * 1 + 1 * 1) ∧ ((((-10) : ℝ) < (-1) * 1 + (-1) * 1) ∧ (((-8) : ℝ) < (-1) * 1 + 0 * 1))) from by norm_num) (by decide)
    · exact iff_of_true (show ((0 : ℝ) < 1 * 1 + 0 * 1) ∧ (((0 : ℝ) < 0 * 1 + 1 * 1) ∧ ((((-10) : ℝ) < (-1) * 1 + (-1) * 1) ∧ (((-8) : ℝ) < 0 * 1 + (-1) * 1))) from by norm_num) (by decide)
  · refine ⟨!₂[((-13) : ℝ), (14 : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_true (show ((9 : ℝ) < 0 * (-13) + 1 * 14) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((9 : ℝ) < 1 * (-13) + 0 * 14)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-1) : ℝ) < (-1) * (-13) + (-1) * 14)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * (-13) + 0 * 14) ∧ (((0 : ℝ) < 0 * (-13) + 1 * 14) ∧ ((((-10) : ℝ) < (-1) * (-13) + (-1) * 14) ∧ ((2 : ℝ) < 1 * (-13) + 1 * 14)))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * (-13) + 0 * 14) ∧ (((0 : ℝ) < 0 * (-13) + 1 * 14) ∧ ((((-10) : ℝ) < (-1) * (-13) + (-1) * 14) ∧ (((-8) : ℝ) < (-1) * (-13) + 0 * 14)))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * (-13) + 0 * 14) ∧ (((0 : ℝ) < 0 * (-13) + 1 * 14) ∧ ((((-10) : ℝ) < (-1) * (-13) + (-1) * 14) ∧ (((-8) : ℝ) < 0 * (-13) + (-1) * 14)))) from by norm_num) (by decide)
  · refine ⟨!₂[(10 : ℝ), ((-9) : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_false (show ¬(((9 : ℝ) < 0 * 10 + 1 * (-9))) from by norm_num) (by decide)
    · exact iff_of_true (show ((9 : ℝ) < 1 * 10 + 0 * (-9)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-1) : ℝ) < (-1) * 10 + (-1) * (-9))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * 10 + 0 * (-9)) ∧ (((0 : ℝ) < 0 * 10 + 1 * (-9)) ∧ ((((-10) : ℝ) < (-1) * 10 + (-1) * (-9)) ∧ ((2 : ℝ) < 1 * 10 + 1 * (-9))))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * 10 + 0 * (-9)) ∧ (((0 : ℝ) < 0 * 10 + 1 * (-9)) ∧ ((((-10) : ℝ) < (-1) * 10 + (-1) * (-9)) ∧ (((-8) : ℝ) < (-1) * 10 + 0 * (-9))))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * 10 + 0 * (-9)) ∧ (((0 : ℝ) < 0 * 10 + 1 * (-9)) ∧ ((((-10) : ℝ) < (-1) * 10 + (-1) * (-9)) ∧ (((-8) : ℝ) < 0 * 10 + (-1) * (-9))))) from by norm_num) (by decide)
  · refine ⟨!₂[((-14) : ℝ), ((-14) : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_false (show ¬(((9 : ℝ) < 0 * (-14) + 1 * (-14))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((9 : ℝ) < 1 * (-14) + 0 * (-14))) from by norm_num) (by decide)
    · exact iff_of_true (show (((-1) : ℝ) < (-1) * (-14) + (-1) * (-14)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * (-14) + 0 * (-14)) ∧ (((0 : ℝ) < 0 * (-14) + 1 * (-14)) ∧ ((((-10) : ℝ) < (-1) * (-14) + (-1) * (-14)) ∧ ((2 : ℝ) < 1 * (-14) + 1 * (-14))))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * (-14) + 0 * (-14)) ∧ (((0 : ℝ) < 0 * (-14) + 1 * (-14)) ∧ ((((-10) : ℝ) < (-1) * (-14) + (-1) * (-14)) ∧ (((-8) : ℝ) < (-1) * (-14) + 0 * (-14))))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * (-14) + 0 * (-14)) ∧ (((0 : ℝ) < 0 * (-14) + 1 * (-14)) ∧ ((((-10) : ℝ) < (-1) * (-14) + (-1) * (-14)) ∧ (((-8) : ℝ) < 0 * (-14) + (-1) * (-14))))) from by norm_num) (by decide)
  · refine ⟨!₂[((-8) : ℝ), (9 : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_false (show ¬(((9 : ℝ) < 0 * (-8) + 1 * 9)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((9 : ℝ) < 1 * (-8) + 0 * 9)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-1) : ℝ) < (-1) * (-8) + (-1) * 9)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * (-8) + 0 * 9) ∧ (((0 : ℝ) < 0 * (-8) + 1 * 9) ∧ ((((-10) : ℝ) < (-1) * (-8) + (-1) * 9) ∧ ((2 : ℝ) < 1 * (-8) + 1 * 9)))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * (-8) + 0 * 9) ∧ (((0 : ℝ) < 0 * (-8) + 1 * 9) ∧ ((((-10) : ℝ) < (-1) * (-8) + (-1) * 9) ∧ (((-8) : ℝ) < (-1) * (-8) + 0 * 9)))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * (-8) + 0 * 9) ∧ (((0 : ℝ) < 0 * (-8) + 1 * 9) ∧ ((((-10) : ℝ) < (-1) * (-8) + (-1) * 9) ∧ (((-8) : ℝ) < 0 * (-8) + (-1) * 9)))) from by norm_num) (by decide)

theorem main' : 
    IsConvexCode code
    := by
  refine ⟨2, U, ⟨U_open, fun σ => ⟨word_real σ, ?_⟩⟩, U_convex⟩
  rintro ⟨p, h⟩
  exact word_mem σ p h

end OMA.NEURALCODESIXNEURONS7MAX9

theorem OMA.solution : type_of% @OMA.S_neural_code_six_neurons_7max_9.main := by
  exact OMA.NEURALCODESIXNEURONS7MAX9.main'
