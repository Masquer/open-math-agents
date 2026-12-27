import OMAStatements.S_neural_code_six_neurons_7max_10
import Mathlib

namespace OMA.NEURALCODESIXNEURONS7MAX10

open OMA.S_neural_code_six_neurons_7max_10

open OMA.S_neural_code_six_neurons_7max_10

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
  ![HP 1 (-1) 1 7,
    HP 1 (-1) 0 1 ∩ (HP (-1) 1 0 (-2) ∩ (HP 0 0 1 0 ∩ HP 0 2 (-1) 1)),
    HP 1 0 0 4 ∩ (HP (-1) 0 0 (-6) ∩ (HP 0 0 1 0 ∩ HP 0 0 (-1) (-1))),
    HP (-1) 0 0 (-6) ∩ (HP 0 1 0 0 ∩ (HP 0 (-1) 0 (-1) ∩ HP 0 0 1 0)),
    HP 1 0 0 0 ∩ (HP (-1) 0 0 (-10) ∩ (HP 0 1 0 0 ∩ (HP 0 (-1) 0 (-1) ∩ (HP 0 0 1 0 ∩ HP 0 0 (-1) (-1))))),
    HP 1 0 0 0 ∩ (HP (-1) 0 0 (-10) ∩ (HP 0 1 0 0 ∩ (HP 0 (-1) 0 (-1) ∩ (HP 0 0 1 0 ∩ (HP 0 0 (-1) (-1) ∩ HP 1 0 0 4)))))]

theorem U_open (i : Fin 6) : IsOpen (U i) := by
  fin_cases i
  · exact (HP_open _ _ _ _)
  · exact (HP_open _ _ _ _).inter ((HP_open _ _ _ _).inter ((HP_open _ _ _ _).inter (HP_open _ _ _ _)))
  · exact (HP_open _ _ _ _).inter ((HP_open _ _ _ _).inter ((HP_open _ _ _ _).inter (HP_open _ _ _ _)))
  · exact (HP_open _ _ _ _).inter ((HP_open _ _ _ _).inter ((HP_open _ _ _ _).inter (HP_open _ _ _ _)))
  · exact (HP_open _ _ _ _).inter ((HP_open _ _ _ _).inter ((HP_open _ _ _ _).inter ((HP_open _ _ _ _).inter ((HP_open _ _ _ _).inter (HP_open _ _ _ _)))))
  · exact (HP_open _ _ _ _).inter ((HP_open _ _ _ _).inter ((HP_open _ _ _ _).inter ((HP_open _ _ _ _).inter ((HP_open _ _ _ _).inter ((HP_open _ _ _ _).inter (HP_open _ _ _ _))))))

theorem U_convex (i : Fin 6) : Convex ℝ (U i) := by
  fin_cases i
  · exact (HP_convex _ _ _ _)
  · exact (HP_convex _ _ _ _).inter ((HP_convex _ _ _ _).inter ((HP_convex _ _ _ _).inter (HP_convex _ _ _ _)))
  · exact (HP_convex _ _ _ _).inter ((HP_convex _ _ _ _).inter ((HP_convex _ _ _ _).inter (HP_convex _ _ _ _)))
  · exact (HP_convex _ _ _ _).inter ((HP_convex _ _ _ _).inter ((HP_convex _ _ _ _).inter (HP_convex _ _ _ _)))
  · exact (HP_convex _ _ _ _).inter ((HP_convex _ _ _ _).inter ((HP_convex _ _ _ _).inter ((HP_convex _ _ _ _).inter ((HP_convex _ _ _ _).inter (HP_convex _ _ _ _)))))
  · exact (HP_convex _ _ _ _).inter ((HP_convex _ _ _ _).inter ((HP_convex _ _ _ _).inter ((HP_convex _ _ _ _).inter ((HP_convex _ _ _ _).inter ((HP_convex _ _ _ _).inter (HP_convex _ _ _ _))))))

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
  {{2, 3, 4, 5}, {0, 4, 5}, {1, 3, 4}, {0, 1}, {0, 2}, {0, 3}, {1, 2}, {3, 4}, {4, 5}, {0}, {1}, {2}, {3}, ∅}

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

def hypB (a0 a1 a2 _a3 a4 a5 a6 a7 a8 a9 a10 a11 : Bool) : Bool :=
  !(a6 && !a11) &&
    (!(a0 && (a6 && (a7 && a8))) &&
    (!(!a5 && !a6) &&
    (!(a2 && (a5 && a9)) &&
    (!(a5 && !a10) &&
    (!(a4 && (!a7 && a9)) &&
    (!(!a8 && !a9) &&
    !(a1 && (a8 && !a10))))))))

def chk : Bool :=
  allB fun a0 => allB fun a1 => allB fun a2 => allB fun a3 => allB fun a4 => allB fun a5 => allB fun a6 => allB fun a7 => allB fun a8 => allB fun a9 => allB fun a10 => allB fun a11 =>
    (!hypB a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 || decide (ofB ![a0, a1 && (a2 && (a3 && a4)), a5 && (a6 && (a3 && a7)), a6 && (a8 && (a9 && a3)), a10 && (a11 && (a8 && (a9 && (a3 && a7)))), a10 && (a11 && (a8 && (a9 && (a3 && (a7 && a5)))))] ∈ codeF))

theorem chk_true : chk = true := by decide +kernel

theorem table (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Bool) (h : hypB a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 = true) :
    ofB ![a0, a1 && (a2 && (a3 && a4)), a5 && (a6 && (a3 && a7)), a6 && (a8 && (a9 && a3)), a10 && (a11 && (a8 && (a9 && (a3 && a7)))), a10 && (a11 && (a8 && (a9 && (a3 && (a7 && a5)))))] ∈ codeF := by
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
  have e10 := allB_spec _ e9 a10
  have e11 := allB_spec _ e10 a11
  have h1 : (!hypB a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 || decide (ofB ![a0, a1 && (a2 && (a3 && a4)), a5 && (a6 && (a3 && a7)), a6 && (a8 && (a9 && a3)), a10 && (a11 && (a8 && (a9 && (a3 && a7)))), a10 && (a11 && (a8 && (a9 && (a3 && (a7 && a5)))))] ∈ codeF)) = true := e11
  rw [h] at h1
  have h2 : decide (ofB ![a0, a1 && (a2 && (a3 && a4)), a5 && (a6 && (a3 && a7)), a6 && (a8 && (a9 && a3)), a10 && (a11 && (a8 && (a9 && (a3 && a7)))), a10 && (a11 && (a8 && (a9 && (a3 && (a7 && a5)))))] ∈ codeF) = true := h1
  exact of_decide_eq_true h2

theorem rel (p : E) :
    ¬(p ∈ HP (-1) 0 0 (-6) ∧ ¬(p ∈ HP (-1) 0 0 (-10))) ∧
    ¬(p ∈ HP 1 (-1) 1 7 ∧ p ∈ HP (-1) 0 0 (-6) ∧ p ∈ HP 0 0 (-1) (-1) ∧ p ∈ HP 0 1 0 0) ∧
    ¬(¬(p ∈ HP 1 0 0 4) ∧ ¬(p ∈ HP (-1) 0 0 (-6))) ∧
    ¬(p ∈ HP (-1) 1 0 (-2) ∧ p ∈ HP 1 0 0 4 ∧ p ∈ HP 0 (-1) 0 (-1)) ∧
    ¬(p ∈ HP 1 0 0 4 ∧ ¬(p ∈ HP 1 0 0 0)) ∧
    ¬(p ∈ HP 0 2 (-1) 1 ∧ ¬(p ∈ HP 0 0 (-1) (-1)) ∧ p ∈ HP 0 (-1) 0 (-1)) ∧
    ¬(¬(p ∈ HP 0 1 0 0) ∧ ¬(p ∈ HP 0 (-1) 0 (-1))) ∧
    ¬(p ∈ HP 1 (-1) 0 1 ∧ p ∈ HP 0 1 0 0 ∧ ¬(p ∈ HP 1 0 0 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨u, v⟩
    have u' : ((-6) : ℝ) < (-1) * p 0 + 0 * p 1 + 0 * p 2 := u
    have v' : ¬(((-10) : ℝ) < (-1) * p 0 + 0 * p 1 + 0 * p 2) := v
    linarith
  · rintro ⟨u, v, w, t⟩
    have u' : (7 : ℝ) < 1 * p 0 + (-1) * p 1 + 1 * p 2 := u
    have v' : ((-6) : ℝ) < (-1) * p 0 + 0 * p 1 + 0 * p 2 := v
    have w' : ((-1) : ℝ) < 0 * p 0 + 0 * p 1 + (-1) * p 2 := w
    have t' : (0 : ℝ) < 0 * p 0 + 1 * p 1 + 0 * p 2 := t
    linarith
  · rintro ⟨u, v⟩
    have u' : ¬((4 : ℝ) < 1 * p 0 + 0 * p 1 + 0 * p 2) := u
    have v' : ¬(((-6) : ℝ) < (-1) * p 0 + 0 * p 1 + 0 * p 2) := v
    linarith
  · rintro ⟨u, v, w⟩
    have u' : ((-2) : ℝ) < (-1) * p 0 + 1 * p 1 + 0 * p 2 := u
    have v' : (4 : ℝ) < 1 * p 0 + 0 * p 1 + 0 * p 2 := v
    have w' : ((-1) : ℝ) < 0 * p 0 + (-1) * p 1 + 0 * p 2 := w
    linarith
  · rintro ⟨u, v⟩
    have u' : (4 : ℝ) < 1 * p 0 + 0 * p 1 + 0 * p 2 := u
    have v' : ¬((0 : ℝ) < 1 * p 0 + 0 * p 1 + 0 * p 2) := v
    linarith
  · rintro ⟨u, v, w⟩
    have u' : (1 : ℝ) < 0 * p 0 + 2 * p 1 + (-1) * p 2 := u
    have v' : ¬(((-1) : ℝ) < 0 * p 0 + 0 * p 1 + (-1) * p 2) := v
    have w' : ((-1) : ℝ) < 0 * p 0 + (-1) * p 1 + 0 * p 2 := w
    linarith
  · rintro ⟨u, v⟩
    have u' : ¬((0 : ℝ) < 0 * p 0 + 1 * p 1 + 0 * p 2) := u
    have v' : ¬(((-1) : ℝ) < 0 * p 0 + (-1) * p 1 + 0 * p 2) := v
    linarith
  · rintro ⟨u, v, w⟩
    have u' : (1 : ℝ) < 1 * p 0 + (-1) * p 1 + 0 * p 2 := u
    have v' : (0 : ℝ) < 0 * p 0 + 1 * p 1 + 0 * p 2 := v
    have w' : ¬((0 : ℝ) < 1 * p 0 + 0 * p 1 + 0 * p 2) := w
    linarith

theorem word_mem (σ : Finset (Fin 6)) (p : E) (h : ∀ i, p ∈ U i ↔ i ∈ σ) : σ ∈ code := by
  obtain ⟨a0, ha0⟩ := exB (p ∈ HP 1 (-1) 1 7)
  obtain ⟨a1, ha1⟩ := exB (p ∈ HP 1 (-1) 0 1)
  obtain ⟨a2, ha2⟩ := exB (p ∈ HP (-1) 1 0 (-2))
  obtain ⟨a3, ha3⟩ := exB (p ∈ HP 0 0 1 0)
  obtain ⟨a4, ha4⟩ := exB (p ∈ HP 0 2 (-1) 1)
  obtain ⟨a5, ha5⟩ := exB (p ∈ HP 1 0 0 4)
  obtain ⟨a6, ha6⟩ := exB (p ∈ HP (-1) 0 0 (-6))
  obtain ⟨a7, ha7⟩ := exB (p ∈ HP 0 0 (-1) (-1))
  obtain ⟨a8, ha8⟩ := exB (p ∈ HP 0 1 0 0)
  obtain ⟨a9, ha9⟩ := exB (p ∈ HP 0 (-1) 0 (-1))
  obtain ⟨a10, ha10⟩ := exB (p ∈ HP 1 0 0 0)
  obtain ⟨a11, ha11⟩ := exB (p ∈ HP (-1) 0 0 (-10))
  have g0 : (0 : Fin 6) ∈ σ ↔ (a0) = true := by
    rw [ha0]
    exact (h 0).symm
  have g1 : (1 : Fin 6) ∈ σ ↔ (a1 && (a2 && (a3 && a4))) = true := by
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, ha1, ha2, ha3, ha4]
    exact (h 1).symm
  have g2 : (2 : Fin 6) ∈ σ ↔ (a5 && (a6 && (a3 && a7))) = true := by
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, ha5, ha6, ha3, ha7]
    exact (h 2).symm
  have g3 : (3 : Fin 6) ∈ σ ↔ (a6 && (a8 && (a9 && a3))) = true := by
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, ha6, ha8, ha9, ha3]
    exact (h 3).symm
  have g4 : (4 : Fin 6) ∈ σ ↔ (a10 && (a11 && (a8 && (a9 && (a3 && a7))))) = true := by
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, ha10, ha11, ha8, ha9, ha3, ha7]
    exact (h 4).symm
  have g5 : (5 : Fin 6) ∈ σ ↔ (a10 && (a11 && (a8 && (a9 && (a3 && (a7 && a5)))))) = true := by
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, ha10, ha11, ha8, ha9, ha3, ha7, ha5]
    exact (h 5).symm
  have hσ : σ = ofB ![a0, a1 && (a2 && (a3 && a4)), a5 && (a6 && (a3 && a7)), a6 && (a8 && (a9 && a3)), a10 && (a11 && (a8 && (a9 && (a3 && a7)))), a10 && (a11 && (a8 && (a9 && (a3 && (a7 && a5)))))] := by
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
  have k0 : (!(a6 && !a11)) = true := by
    refine notB _ (fun hc => ?_)
    rw [Bool.and_eq_true] at hc
    exact r0 ⟨ha6.1 hc.1, negB a11 _ ha11 hc.2⟩
  have k1 : (!(a0 && (a6 && (a7 && a8)))) = true := by
    refine notB _ (fun hc => ?_)
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hc
    exact r1 ⟨ha0.1 hc.1, ha6.1 hc.2.1, ha7.1 hc.2.2.1, ha8.1 hc.2.2.2⟩
  have k2 : (!(!a5 && !a6)) = true := by
    refine notB _ (fun hc => ?_)
    rw [Bool.and_eq_true] at hc
    exact r2 ⟨negB a5 _ ha5 hc.1, negB a6 _ ha6 hc.2⟩
  have k3 : (!(a2 && (a5 && a9))) = true := by
    refine notB _ (fun hc => ?_)
    rw [Bool.and_eq_true, Bool.and_eq_true] at hc
    exact r3 ⟨ha2.1 hc.1, ha5.1 hc.2.1, ha9.1 hc.2.2⟩
  have k4 : (!(a5 && !a10)) = true := by
    refine notB _ (fun hc => ?_)
    rw [Bool.and_eq_true] at hc
    exact r4 ⟨ha5.1 hc.1, negB a10 _ ha10 hc.2⟩
  have k5 : (!(a4 && (!a7 && a9))) = true := by
    refine notB _ (fun hc => ?_)
    rw [Bool.and_eq_true, Bool.and_eq_true] at hc
    exact r5 ⟨ha4.1 hc.1, negB a7 _ ha7 hc.2.1, ha9.1 hc.2.2⟩
  have k6 : (!(!a8 && !a9)) = true := by
    refine notB _ (fun hc => ?_)
    rw [Bool.and_eq_true] at hc
    exact r6 ⟨negB a8 _ ha8 hc.1, negB a9 _ ha9 hc.2⟩
  have k7 : (!(a1 && (a8 && !a10))) = true := by
    refine notB _ (fun hc => ?_)
    rw [Bool.and_eq_true, Bool.and_eq_true] at hc
    exact r7 ⟨ha1.1 hc.1, ha8.1 hc.2.1, negB a10 _ ha10 hc.2.2⟩
  have hh : hypB a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 = true := by
    unfold hypB
    exact andB k0 (andB k1 (andB k2 (andB k3 (andB k4 (andB k5 (andB k6 k7))))))
  have hw := table a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 hh
  rw [hσ]
  exact hw

theorem word_real (σ : Finset (Fin 6)) (h : σ ∈ code) : ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ σ := by
  simp only [code, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
  · refine ⟨!₂[((9/2) : ℝ), ((1/2) : ℝ), ((1/2) : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_false (show ¬(((7 : ℝ) < 1 * (9/2) + (-1) * (1/2) + 1 * (1/2))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((1 : ℝ) < 1 * (9/2) + (-1) * (1/2) + 0 * (1/2)) ∧ ((((-2) : ℝ) < (-1) * (9/2) + 1 * (1/2) + 0 * (1/2)) ∧ (((0 : ℝ) < 0 * (9/2) + 0 * (1/2) + 1 * (1/2)) ∧ ((1 : ℝ) < 0 * (9/2) + 2 * (1/2) + (-1) * (1/2))))) from by norm_num) (by decide)
    · exact iff_of_true (show ((4 : ℝ) < 1 * (9/2) + 0 * (1/2) + 0 * (1/2)) ∧ ((((-6) : ℝ) < (-1) * (9/2) + 0 * (1/2) + 0 * (1/2)) ∧ (((0 : ℝ) < 0 * (9/2) + 0 * (1/2) + 1 * (1/2)) ∧ (((-1) : ℝ) < 0 * (9/2) + 0 * (1/2) + (-1) * (1/2)))) from by norm_num) (by decide)
    · exact iff_of_true (show (((-6) : ℝ) < (-1) * (9/2) + 0 * (1/2) + 0 * (1/2)) ∧ (((0 : ℝ) < 0 * (9/2) + 1 * (1/2) + 0 * (1/2)) ∧ ((((-1) : ℝ) < 0 * (9/2) + (-1) * (1/2) + 0 * (1/2)) ∧ ((0 : ℝ) < 0 * (9/2) + 0 * (1/2) + 1 * (1/2)))) from by norm_num) (by decide)
    · exact iff_of_true (show ((0 : ℝ) < 1 * (9/2) + 0 * (1/2) + 0 * (1/2)) ∧ ((((-10) : ℝ) < (-1) * (9/2) + 0 * (1/2) + 0 * (1/2)) ∧ (((0 : ℝ) < 0 * (9/2) + 1 * (1/2) + 0 * (1/2)) ∧ ((((-1) : ℝ) < 0 * (9/2) + (-1) * (1/2) + 0 * (1/2)) ∧ (((0 : ℝ) < 0 * (9/2) + 0 * (1/2) + 1 * (1/2)) ∧ (((-1) : ℝ) < 0 * (9/2) + 0 * (1/2) + (-1) * (1/2)))))) from by norm_num) (by decide)
    · exact iff_of_true (show ((0 : ℝ) < 1 * (9/2) + 0 * (1/2) + 0 * (1/2)) ∧ ((((-10) : ℝ) < (-1) * (9/2) + 0 * (1/2) + 0 * (1/2)) ∧ (((0 : ℝ) < 0 * (9/2) + 1 * (1/2) + 0 * (1/2)) ∧ ((((-1) : ℝ) < 0 * (9/2) + (-1) * (1/2) + 0 * (1/2)) ∧ (((0 : ℝ) < 0 * (9/2) + 0 * (1/2) + 1 * (1/2)) ∧ ((((-1) : ℝ) < 0 * (9/2) + 0 * (1/2) + (-1) * (1/2)) ∧ ((4 : ℝ) < 1 * (9/2) + 0 * (1/2) + 0 * (1/2))))))) from by norm_num) (by decide)
  · refine ⟨!₂[((15/2) : ℝ), ((1/2) : ℝ), ((1/2) : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_true (show ((7 : ℝ) < 1 * (15/2) + (-1) * (1/2) + 1 * (1/2)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((1 : ℝ) < 1 * (15/2) + (-1) * (1/2) + 0 * (1/2)) ∧ ((((-2) : ℝ) < (-1) * (15/2) + 1 * (1/2) + 0 * (1/2)) ∧ (((0 : ℝ) < 0 * (15/2) + 0 * (1/2) + 1 * (1/2)) ∧ ((1 : ℝ) < 0 * (15/2) + 2 * (1/2) + (-1) * (1/2))))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((4 : ℝ) < 1 * (15/2) + 0 * (1/2) + 0 * (1/2)) ∧ ((((-6) : ℝ) < (-1) * (15/2) + 0 * (1/2) + 0 * (1/2)) ∧ (((0 : ℝ) < 0 * (15/2) + 0 * (1/2) + 1 * (1/2)) ∧ (((-1) : ℝ) < 0 * (15/2) + 0 * (1/2) + (-1) * (1/2))))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-6) : ℝ) < (-1) * (15/2) + 0 * (1/2) + 0 * (1/2)) ∧ (((0 : ℝ) < 0 * (15/2) + 1 * (1/2) + 0 * (1/2)) ∧ ((((-1) : ℝ) < 0 * (15/2) + (-1) * (1/2) + 0 * (1/2)) ∧ ((0 : ℝ) < 0 * (15/2) + 0 * (1/2) + 1 * (1/2))))) from by norm_num) (by decide)
    · exact iff_of_true (show ((0 : ℝ) < 1 * (15/2) + 0 * (1/2) + 0 * (1/2)) ∧ ((((-10) : ℝ) < (-1) * (15/2) + 0 * (1/2) + 0 * (1/2)) ∧ (((0 : ℝ) < 0 * (15/2) + 1 * (1/2) + 0 * (1/2)) ∧ ((((-1) : ℝ) < 0 * (15/2) + (-1) * (1/2) + 0 * (1/2)) ∧ (((0 : ℝ) < 0 * (15/2) + 0 * (1/2) + 1 * (1/2)) ∧ (((-1) : ℝ) < 0 * (15/2) + 0 * (1/2) + (-1) * (1/2)))))) from by norm_num) (by decide)
    · exact iff_of_true (show ((0 : ℝ) < 1 * (15/2) + 0 * (1/2) + 0 * (1/2)) ∧ ((((-10) : ℝ) < (-1) * (15/2) + 0 * (1/2) + 0 * (1/2)) ∧ (((0 : ℝ) < 0 * (15/2) + 1 * (1/2) + 0 * (1/2)) ∧ ((((-1) : ℝ) < 0 * (15/2) + (-1) * (1/2) + 0 * (1/2)) ∧ (((0 : ℝ) < 0 * (15/2) + 0 * (1/2) + 1 * (1/2)) ∧ ((((-1) : ℝ) < 0 * (15/2) + 0 * (1/2) + (-1) * (1/2)) ∧ ((4 : ℝ) < 1 * (15/2) + 0 * (1/2) + 0 * (1/2))))))) from by norm_num) (by decide)
  · refine ⟨!₂[(2 : ℝ), ((3/4) : ℝ), ((1/4) : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_false (show ¬(((7 : ℝ) < 1 * 2 + (-1) * (3/4) + 1 * (1/4))) from by norm_num) (by decide)
    · exact iff_of_true (show ((1 : ℝ) < 1 * 2 + (-1) * (3/4) + 0 * (1/4)) ∧ ((((-2) : ℝ) < (-1) * 2 + 1 * (3/4) + 0 * (1/4)) ∧ (((0 : ℝ) < 0 * 2 + 0 * (3/4) + 1 * (1/4)) ∧ ((1 : ℝ) < 0 * 2 + 2 * (3/4) + (-1) * (1/4)))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((4 : ℝ) < 1 * 2 + 0 * (3/4) + 0 * (1/4)) ∧ ((((-6) : ℝ) < (-1) * 2 + 0 * (3/4) + 0 * (1/4)) ∧ (((0 : ℝ) < 0 * 2 + 0 * (3/4) + 1 * (1/4)) ∧ (((-1) : ℝ) < 0 * 2 + 0 * (3/4) + (-1) * (1/4))))) from by norm_num) (by decide)
    · exact iff_of_true (show (((-6) : ℝ) < (-1) * 2 + 0 * (3/4) + 0 * (1/4)) ∧ (((0 : ℝ) < 0 * 2 + 1 * (3/4) + 0 * (1/4)) ∧ ((((-1) : ℝ) < 0 * 2 + (-1) * (3/4) + 0 * (1/4)) ∧ ((0 : ℝ) < 0 * 2 + 0 * (3/4) + 1 * (1/4)))) from by norm_num) (by decide)
    · exact iff_of_true (show ((0 : ℝ) < 1 * 2 + 0 * (3/4) + 0 * (1/4)) ∧ ((((-10) : ℝ) < (-1) * 2 + 0 * (3/4) + 0 * (1/4)) ∧ (((0 : ℝ) < 0 * 2 + 1 * (3/4) + 0 * (1/4)) ∧ ((((-1) : ℝ) < 0 * 2 + (-1) * (3/4) + 0 * (1/4)) ∧ (((0 : ℝ) < 0 * 2 + 0 * (3/4) + 1 * (1/4)) ∧ (((-1) : ℝ) < 0 * 2 + 0 * (3/4) + (-1) * (1/4)))))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * 2 + 0 * (3/4) + 0 * (1/4)) ∧ ((((-10) : ℝ) < (-1) * 2 + 0 * (3/4) + 0 * (1/4)) ∧ (((0 : ℝ) < 0 * 2 + 1 * (3/4) + 0 * (1/4)) ∧ ((((-1) : ℝ) < 0 * 2 + (-1) * (3/4) + 0 * (1/4)) ∧ (((0 : ℝ) < 0 * 2 + 0 * (3/4) + 1 * (1/4)) ∧ ((((-1) : ℝ) < 0 * 2 + 0 * (3/4) + (-1) * (1/4)) ∧ ((4 : ℝ) < 1 * 2 + 0 * (3/4) + 0 * (1/4)))))))) from by norm_num) (by decide)
  · refine ⟨!₂[((11/2) : ℝ), (4 : ℝ), (6 : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_true (show ((7 : ℝ) < 1 * (11/2) + (-1) * 4 + 1 * 6) from by norm_num) (by decide)
    · exact iff_of_true (show ((1 : ℝ) < 1 * (11/2) + (-1) * 4 + 0 * 6) ∧ ((((-2) : ℝ) < (-1) * (11/2) + 1 * 4 + 0 * 6) ∧ (((0 : ℝ) < 0 * (11/2) + 0 * 4 + 1 * 6) ∧ ((1 : ℝ) < 0 * (11/2) + 2 * 4 + (-1) * 6))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((4 : ℝ) < 1 * (11/2) + 0 * 4 + 0 * 6) ∧ ((((-6) : ℝ) < (-1) * (11/2) + 0 * 4 + 0 * 6) ∧ (((0 : ℝ) < 0 * (11/2) + 0 * 4 + 1 * 6) ∧ (((-1) : ℝ) < 0 * (11/2) + 0 * 4 + (-1) * 6)))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-6) : ℝ) < (-1) * (11/2) + 0 * 4 + 0 * 6) ∧ (((0 : ℝ) < 0 * (11/2) + 1 * 4 + 0 * 6) ∧ ((((-1) : ℝ) < 0 * (11/2) + (-1) * 4 + 0 * 6) ∧ ((0 : ℝ) < 0 * (11/2) + 0 * 4 + 1 * 6)))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * (11/2) + 0 * 4 + 0 * 6) ∧ ((((-10) : ℝ) < (-1) * (11/2) + 0 * 4 + 0 * 6) ∧ (((0 : ℝ) < 0 * (11/2) + 1 * 4 + 0 * 6) ∧ ((((-1) : ℝ) < 0 * (11/2) + (-1) * 4 + 0 * 6) ∧ (((0 : ℝ) < 0 * (11/2) + 0 * 4 + 1 * 6) ∧ (((-1) : ℝ) < 0 * (11/2) + 0 * 4 + (-1) * 6)))))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * (11/2) + 0 * 4 + 0 * 6) ∧ ((((-10) : ℝ) < (-1) * (11/2) + 0 * 4 + 0 * 6) ∧ (((0 : ℝ) < 0 * (11/2) + 1 * 4 + 0 * 6) ∧ ((((-1) : ℝ) < 0 * (11/2) + (-1) * 4 + 0 * 6) ∧ (((0 : ℝ) < 0 * (11/2) + 0 * 4 + 1 * 6) ∧ ((((-1) : ℝ) < 0 * (11/2) + 0 * 4 + (-1) * 6) ∧ ((4 : ℝ) < 1 * (11/2) + 0 * 4 + 0 * 6))))))) from by norm_num) (by decide)
  · refine ⟨!₂[((9/2) : ℝ), ((-4) : ℝ), ((1/2) : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_true (show ((7 : ℝ) < 1 * (9/2) + (-1) * (-4) + 1 * (1/2)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((1 : ℝ) < 1 * (9/2) + (-1) * (-4) + 0 * (1/2)) ∧ ((((-2) : ℝ) < (-1) * (9/2) + 1 * (-4) + 0 * (1/2)) ∧ (((0 : ℝ) < 0 * (9/2) + 0 * (-4) + 1 * (1/2)) ∧ ((1 : ℝ) < 0 * (9/2) + 2 * (-4) + (-1) * (1/2))))) from by norm_num) (by decide)
    · exact iff_of_true (show ((4 : ℝ) < 1 * (9/2) + 0 * (-4) + 0 * (1/2)) ∧ ((((-6) : ℝ) < (-1) * (9/2) + 0 * (-4) + 0 * (1/2)) ∧ (((0 : ℝ) < 0 * (9/2) + 0 * (-4) + 1 * (1/2)) ∧ (((-1) : ℝ) < 0 * (9/2) + 0 * (-4) + (-1) * (1/2)))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-6) : ℝ) < (-1) * (9/2) + 0 * (-4) + 0 * (1/2)) ∧ (((0 : ℝ) < 0 * (9/2) + 1 * (-4) + 0 * (1/2)) ∧ ((((-1) : ℝ) < 0 * (9/2) + (-1) * (-4) + 0 * (1/2)) ∧ ((0 : ℝ) < 0 * (9/2) + 0 * (-4) + 1 * (1/2))))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * (9/2) + 0 * (-4) + 0 * (1/2)) ∧ ((((-10) : ℝ) < (-1) * (9/2) + 0 * (-4) + 0 * (1/2)) ∧ (((0 : ℝ) < 0 * (9/2) + 1 * (-4) + 0 * (1/2)) ∧ ((((-1) : ℝ) < 0 * (9/2) + (-1) * (-4) + 0 * (1/2)) ∧ (((0 : ℝ) < 0 * (9/2) + 0 * (-4) + 1 * (1/2)) ∧ (((-1) : ℝ) < 0 * (9/2) + 0 * (-4) + (-1) * (1/2))))))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * (9/2) + 0 * (-4) + 0 * (1/2)) ∧ ((((-10) : ℝ) < (-1) * (9/2) + 0 * (-4) + 0 * (1/2)) ∧ (((0 : ℝ) < 0 * (9/2) + 1 * (-4) + 0 * (1/2)) ∧ ((((-1) : ℝ) < 0 * (9/2) + (-1) * (-4) + 0 * (1/2)) ∧ (((0 : ℝ) < 0 * (9/2) + 0 * (-4) + 1 * (1/2)) ∧ ((((-1) : ℝ) < 0 * (9/2) + 0 * (-4) + (-1) * (1/2)) ∧ ((4 : ℝ) < 1 * (9/2) + 0 * (-4) + 0 * (1/2)))))))) from by norm_num) (by decide)
  · refine ⟨!₂[(0 : ℝ), ((1/2) : ℝ), (8 : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_true (show ((7 : ℝ) < 1 * 0 + (-1) * (1/2) + 1 * 8) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((1 : ℝ) < 1 * 0 + (-1) * (1/2) + 0 * 8) ∧ ((((-2) : ℝ) < (-1) * 0 + 1 * (1/2) + 0 * 8) ∧ (((0 : ℝ) < 0 * 0 + 0 * (1/2) + 1 * 8) ∧ ((1 : ℝ) < 0 * 0 + 2 * (1/2) + (-1) * 8)))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((4 : ℝ) < 1 * 0 + 0 * (1/2) + 0 * 8) ∧ ((((-6) : ℝ) < (-1) * 0 + 0 * (1/2) + 0 * 8) ∧ (((0 : ℝ) < 0 * 0 + 0 * (1/2) + 1 * 8) ∧ (((-1) : ℝ) < 0 * 0 + 0 * (1/2) + (-1) * 8)))) from by norm_num) (by decide)
    · exact iff_of_true (show (((-6) : ℝ) < (-1) * 0 + 0 * (1/2) + 0 * 8) ∧ (((0 : ℝ) < 0 * 0 + 1 * (1/2) + 0 * 8) ∧ ((((-1) : ℝ) < 0 * 0 + (-1) * (1/2) + 0 * 8) ∧ ((0 : ℝ) < 0 * 0 + 0 * (1/2) + 1 * 8))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * 0 + 0 * (1/2) + 0 * 8) ∧ ((((-10) : ℝ) < (-1) * 0 + 0 * (1/2) + 0 * 8) ∧ (((0 : ℝ) < 0 * 0 + 1 * (1/2) + 0 * 8) ∧ ((((-1) : ℝ) < 0 * 0 + (-1) * (1/2) + 0 * 8) ∧ (((0 : ℝ) < 0 * 0 + 0 * (1/2) + 1 * 8) ∧ (((-1) : ℝ) < 0 * 0 + 0 * (1/2) + (-1) * 8)))))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * 0 + 0 * (1/2) + 0 * 8) ∧ ((((-10) : ℝ) < (-1) * 0 + 0 * (1/2) + 0 * 8) ∧ (((0 : ℝ) < 0 * 0 + 1 * (1/2) + 0 * 8) ∧ ((((-1) : ℝ) < 0 * 0 + (-1) * (1/2) + 0 * 8) ∧ (((0 : ℝ) < 0 * 0 + 0 * (1/2) + 1 * 8) ∧ ((((-1) : ℝ) < 0 * 0 + 0 * (1/2) + (-1) * 8) ∧ ((4 : ℝ) < 1 * 0 + 0 * (1/2) + 0 * 8))))))) from by norm_num) (by decide)
  · refine ⟨!₂[((9/2) : ℝ), (3 : ℝ), ((1/2) : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_false (show ¬(((7 : ℝ) < 1 * (9/2) + (-1) * 3 + 1 * (1/2))) from by norm_num) (by decide)
    · exact iff_of_true (show ((1 : ℝ) < 1 * (9/2) + (-1) * 3 + 0 * (1/2)) ∧ ((((-2) : ℝ) < (-1) * (9/2) + 1 * 3 + 0 * (1/2)) ∧ (((0 : ℝ) < 0 * (9/2) + 0 * 3 + 1 * (1/2)) ∧ ((1 : ℝ) < 0 * (9/2) + 2 * 3 + (-1) * (1/2)))) from by norm_num) (by decide)
    · exact iff_of_true (show ((4 : ℝ) < 1 * (9/2) + 0 * 3 + 0 * (1/2)) ∧ ((((-6) : ℝ) < (-1) * (9/2) + 0 * 3 + 0 * (1/2)) ∧ (((0 : ℝ) < 0 * (9/2) + 0 * 3 + 1 * (1/2)) ∧ (((-1) : ℝ) < 0 * (9/2) + 0 * 3 + (-1) * (1/2)))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-6) : ℝ) < (-1) * (9/2) + 0 * 3 + 0 * (1/2)) ∧ (((0 : ℝ) < 0 * (9/2) + 1 * 3 + 0 * (1/2)) ∧ ((((-1) : ℝ) < 0 * (9/2) + (-1) * 3 + 0 * (1/2)) ∧ ((0 : ℝ) < 0 * (9/2) + 0 * 3 + 1 * (1/2))))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * (9/2) + 0 * 3 + 0 * (1/2)) ∧ ((((-10) : ℝ) < (-1) * (9/2) + 0 * 3 + 0 * (1/2)) ∧ (((0 : ℝ) < 0 * (9/2) + 1 * 3 + 0 * (1/2)) ∧ ((((-1) : ℝ) < 0 * (9/2) + (-1) * 3 + 0 * (1/2)) ∧ (((0 : ℝ) < 0 * (9/2) + 0 * 3 + 1 * (1/2)) ∧ (((-1) : ℝ) < 0 * (9/2) + 0 * 3 + (-1) * (1/2))))))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * (9/2) + 0 * 3 + 0 * (1/2)) ∧ ((((-10) : ℝ) < (-1) * (9/2) + 0 * 3 + 0 * (1/2)) ∧ (((0 : ℝ) < 0 * (9/2) + 1 * 3 + 0 * (1/2)) ∧ ((((-1) : ℝ) < 0 * (9/2) + (-1) * 3 + 0 * (1/2)) ∧ (((0 : ℝ) < 0 * (9/2) + 0 * 3 + 1 * (1/2)) ∧ ((((-1) : ℝ) < 0 * (9/2) + 0 * 3 + (-1) * (1/2)) ∧ ((4 : ℝ) < 1 * (9/2) + 0 * 3 + 0 * (1/2)))))))) from by norm_num) (by decide)
  · refine ⟨!₂[((1/2) : ℝ), ((1/2) : ℝ), ((1/2) : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_false (show ¬(((7 : ℝ) < 1 * (1/2) + (-1) * (1/2) + 1 * (1/2))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((1 : ℝ) < 1 * (1/2) + (-1) * (1/2) + 0 * (1/2)) ∧ ((((-2) : ℝ) < (-1) * (1/2) + 1 * (1/2) + 0 * (1/2)) ∧ (((0 : ℝ) < 0 * (1/2) + 0 * (1/2) + 1 * (1/2)) ∧ ((1 : ℝ) < 0 * (1/2) + 2 * (1/2) + (-1) * (1/2))))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((4 : ℝ) < 1 * (1/2) + 0 * (1/2) + 0 * (1/2)) ∧ ((((-6) : ℝ) < (-1) * (1/2) + 0 * (1/2) + 0 * (1/2)) ∧ (((0 : ℝ) < 0 * (1/2) + 0 * (1/2) + 1 * (1/2)) ∧ (((-1) : ℝ) < 0 * (1/2) + 0 * (1/2) + (-1) * (1/2))))) from by norm_num) (by decide)
    · exact iff_of_true (show (((-6) : ℝ) < (-1) * (1/2) + 0 * (1/2) + 0 * (1/2)) ∧ (((0 : ℝ) < 0 * (1/2) + 1 * (1/2) + 0 * (1/2)) ∧ ((((-1) : ℝ) < 0 * (1/2) + (-1) * (1/2) + 0 * (1/2)) ∧ ((0 : ℝ) < 0 * (1/2) + 0 * (1/2) + 1 * (1/2)))) from by norm_num) (by decide)
    · exact iff_of_true (show ((0 : ℝ) < 1 * (1/2) + 0 * (1/2) + 0 * (1/2)) ∧ ((((-10) : ℝ) < (-1) * (1/2) + 0 * (1/2) + 0 * (1/2)) ∧ (((0 : ℝ) < 0 * (1/2) + 1 * (1/2) + 0 * (1/2)) ∧ ((((-1) : ℝ) < 0 * (1/2) + (-1) * (1/2) + 0 * (1/2)) ∧ (((0 : ℝ) < 0 * (1/2) + 0 * (1/2) + 1 * (1/2)) ∧ (((-1) : ℝ) < 0 * (1/2) + 0 * (1/2) + (-1) * (1/2)))))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * (1/2) + 0 * (1/2) + 0 * (1/2)) ∧ ((((-10) : ℝ) < (-1) * (1/2) + 0 * (1/2) + 0 * (1/2)) ∧ (((0 : ℝ) < 0 * (1/2) + 1 * (1/2) + 0 * (1/2)) ∧ ((((-1) : ℝ) < 0 * (1/2) + (-1) * (1/2) + 0 * (1/2)) ∧ (((0 : ℝ) < 0 * (1/2) + 0 * (1/2) + 1 * (1/2)) ∧ ((((-1) : ℝ) < 0 * (1/2) + 0 * (1/2) + (-1) * (1/2)) ∧ ((4 : ℝ) < 1 * (1/2) + 0 * (1/2) + 0 * (1/2)))))))) from by norm_num) (by decide)
  · refine ⟨!₂[(6 : ℝ), ((1/2) : ℝ), ((1/2) : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_false (show ¬(((7 : ℝ) < 1 * 6 + (-1) * (1/2) + 1 * (1/2))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((1 : ℝ) < 1 * 6 + (-1) * (1/2) + 0 * (1/2)) ∧ ((((-2) : ℝ) < (-1) * 6 + 1 * (1/2) + 0 * (1/2)) ∧ (((0 : ℝ) < 0 * 6 + 0 * (1/2) + 1 * (1/2)) ∧ ((1 : ℝ) < 0 * 6 + 2 * (1/2) + (-1) * (1/2))))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((4 : ℝ) < 1 * 6 + 0 * (1/2) + 0 * (1/2)) ∧ ((((-6) : ℝ) < (-1) * 6 + 0 * (1/2) + 0 * (1/2)) ∧ (((0 : ℝ) < 0 * 6 + 0 * (1/2) + 1 * (1/2)) ∧ (((-1) : ℝ) < 0 * 6 + 0 * (1/2) + (-1) * (1/2))))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-6) : ℝ) < (-1) * 6 + 0 * (1/2) + 0 * (1/2)) ∧ (((0 : ℝ) < 0 * 6 + 1 * (1/2) + 0 * (1/2)) ∧ ((((-1) : ℝ) < 0 * 6 + (-1) * (1/2) + 0 * (1/2)) ∧ ((0 : ℝ) < 0 * 6 + 0 * (1/2) + 1 * (1/2))))) from by norm_num) (by decide)
    · exact iff_of_true (show ((0 : ℝ) < 1 * 6 + 0 * (1/2) + 0 * (1/2)) ∧ ((((-10) : ℝ) < (-1) * 6 + 0 * (1/2) + 0 * (1/2)) ∧ (((0 : ℝ) < 0 * 6 + 1 * (1/2) + 0 * (1/2)) ∧ ((((-1) : ℝ) < 0 * 6 + (-1) * (1/2) + 0 * (1/2)) ∧ (((0 : ℝ) < 0 * 6 + 0 * (1/2) + 1 * (1/2)) ∧ (((-1) : ℝ) < 0 * 6 + 0 * (1/2) + (-1) * (1/2)))))) from by norm_num) (by decide)
    · exact iff_of_true (show ((0 : ℝ) < 1 * 6 + 0 * (1/2) + 0 * (1/2)) ∧ ((((-10) : ℝ) < (-1) * 6 + 0 * (1/2) + 0 * (1/2)) ∧ (((0 : ℝ) < 0 * 6 + 1 * (1/2) + 0 * (1/2)) ∧ ((((-1) : ℝ) < 0 * 6 + (-1) * (1/2) + 0 * (1/2)) ∧ (((0 : ℝ) < 0 * 6 + 0 * (1/2) + 1 * (1/2)) ∧ ((((-1) : ℝ) < 0 * 6 + 0 * (1/2) + (-1) * (1/2)) ∧ ((4 : ℝ) < 1 * 6 + 0 * (1/2) + 0 * (1/2))))))) from by norm_num) (by decide)
  · refine ⟨!₂[((-1) : ℝ), ((-4) : ℝ), (5 : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_true (show ((7 : ℝ) < 1 * (-1) + (-1) * (-4) + 1 * 5) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((1 : ℝ) < 1 * (-1) + (-1) * (-4) + 0 * 5) ∧ ((((-2) : ℝ) < (-1) * (-1) + 1 * (-4) + 0 * 5) ∧ (((0 : ℝ) < 0 * (-1) + 0 * (-4) + 1 * 5) ∧ ((1 : ℝ) < 0 * (-1) + 2 * (-4) + (-1) * 5)))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((4 : ℝ) < 1 * (-1) + 0 * (-4) + 0 * 5) ∧ ((((-6) : ℝ) < (-1) * (-1) + 0 * (-4) + 0 * 5) ∧ (((0 : ℝ) < 0 * (-1) + 0 * (-4) + 1 * 5) ∧ (((-1) : ℝ) < 0 * (-1) + 0 * (-4) + (-1) * 5)))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-6) : ℝ) < (-1) * (-1) + 0 * (-4) + 0 * 5) ∧ (((0 : ℝ) < 0 * (-1) + 1 * (-4) + 0 * 5) ∧ ((((-1) : ℝ) < 0 * (-1) + (-1) * (-4) + 0 * 5) ∧ ((0 : ℝ) < 0 * (-1) + 0 * (-4) + 1 * 5)))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * (-1) + 0 * (-4) + 0 * 5) ∧ ((((-10) : ℝ) < (-1) * (-1) + 0 * (-4) + 0 * 5) ∧ (((0 : ℝ) < 0 * (-1) + 1 * (-4) + 0 * 5) ∧ ((((-1) : ℝ) < 0 * (-1) + (-1) * (-4) + 0 * 5) ∧ (((0 : ℝ) < 0 * (-1) + 0 * (-4) + 1 * 5) ∧ (((-1) : ℝ) < 0 * (-1) + 0 * (-4) + (-1) * 5)))))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * (-1) + 0 * (-4) + 0 * 5) ∧ ((((-10) : ℝ) < (-1) * (-1) + 0 * (-4) + 0 * 5) ∧ (((0 : ℝ) < 0 * (-1) + 1 * (-4) + 0 * 5) ∧ ((((-1) : ℝ) < 0 * (-1) + (-1) * (-4) + 0 * 5) ∧ (((0 : ℝ) < 0 * (-1) + 0 * (-4) + 1 * 5) ∧ ((((-1) : ℝ) < 0 * (-1) + 0 * (-4) + (-1) * 5) ∧ ((4 : ℝ) < 1 * (-1) + 0 * (-4) + 0 * 5))))))) from by norm_num) (by decide)
  · refine ⟨!₂[((5/2) : ℝ), (1 : ℝ), ((1/2) : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_false (show ¬(((7 : ℝ) < 1 * (5/2) + (-1) * 1 + 1 * (1/2))) from by norm_num) (by decide)
    · exact iff_of_true (show ((1 : ℝ) < 1 * (5/2) + (-1) * 1 + 0 * (1/2)) ∧ ((((-2) : ℝ) < (-1) * (5/2) + 1 * 1 + 0 * (1/2)) ∧ (((0 : ℝ) < 0 * (5/2) + 0 * 1 + 1 * (1/2)) ∧ ((1 : ℝ) < 0 * (5/2) + 2 * 1 + (-1) * (1/2)))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((4 : ℝ) < 1 * (5/2) + 0 * 1 + 0 * (1/2)) ∧ ((((-6) : ℝ) < (-1) * (5/2) + 0 * 1 + 0 * (1/2)) ∧ (((0 : ℝ) < 0 * (5/2) + 0 * 1 + 1 * (1/2)) ∧ (((-1) : ℝ) < 0 * (5/2) + 0 * 1 + (-1) * (1/2))))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-6) : ℝ) < (-1) * (5/2) + 0 * 1 + 0 * (1/2)) ∧ (((0 : ℝ) < 0 * (5/2) + 1 * 1 + 0 * (1/2)) ∧ ((((-1) : ℝ) < 0 * (5/2) + (-1) * 1 + 0 * (1/2)) ∧ ((0 : ℝ) < 0 * (5/2) + 0 * 1 + 1 * (1/2))))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * (5/2) + 0 * 1 + 0 * (1/2)) ∧ ((((-10) : ℝ) < (-1) * (5/2) + 0 * 1 + 0 * (1/2)) ∧ (((0 : ℝ) < 0 * (5/2) + 1 * 1 + 0 * (1/2)) ∧ ((((-1) : ℝ) < 0 * (5/2) + (-1) * 1 + 0 * (1/2)) ∧ (((0 : ℝ) < 0 * (5/2) + 0 * 1 + 1 * (1/2)) ∧ (((-1) : ℝ) < 0 * (5/2) + 0 * 1 + (-1) * (1/2))))))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * (5/2) + 0 * 1 + 0 * (1/2)) ∧ ((((-10) : ℝ) < (-1) * (5/2) + 0 * 1 + 0 * (1/2)) ∧ (((0 : ℝ) < 0 * (5/2) + 1 * 1 + 0 * (1/2)) ∧ ((((-1) : ℝ) < 0 * (5/2) + (-1) * 1 + 0 * (1/2)) ∧ (((0 : ℝ) < 0 * (5/2) + 0 * 1 + 1 * (1/2)) ∧ ((((-1) : ℝ) < 0 * (5/2) + 0 * 1 + (-1) * (1/2)) ∧ ((4 : ℝ) < 1 * (5/2) + 0 * 1 + 0 * (1/2)))))))) from by norm_num) (by decide)
  · refine ⟨!₂[((9/2) : ℝ), ((-2) : ℝ), ((1/2) : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_false (show ¬(((7 : ℝ) < 1 * (9/2) + (-1) * (-2) + 1 * (1/2))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((1 : ℝ) < 1 * (9/2) + (-1) * (-2) + 0 * (1/2)) ∧ ((((-2) : ℝ) < (-1) * (9/2) + 1 * (-2) + 0 * (1/2)) ∧ (((0 : ℝ) < 0 * (9/2) + 0 * (-2) + 1 * (1/2)) ∧ ((1 : ℝ) < 0 * (9/2) + 2 * (-2) + (-1) * (1/2))))) from by norm_num) (by decide)
    · exact iff_of_true (show ((4 : ℝ) < 1 * (9/2) + 0 * (-2) + 0 * (1/2)) ∧ ((((-6) : ℝ) < (-1) * (9/2) + 0 * (-2) + 0 * (1/2)) ∧ (((0 : ℝ) < 0 * (9/2) + 0 * (-2) + 1 * (1/2)) ∧ (((-1) : ℝ) < 0 * (9/2) + 0 * (-2) + (-1) * (1/2)))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-6) : ℝ) < (-1) * (9/2) + 0 * (-2) + 0 * (1/2)) ∧ (((0 : ℝ) < 0 * (9/2) + 1 * (-2) + 0 * (1/2)) ∧ ((((-1) : ℝ) < 0 * (9/2) + (-1) * (-2) + 0 * (1/2)) ∧ ((0 : ℝ) < 0 * (9/2) + 0 * (-2) + 1 * (1/2))))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * (9/2) + 0 * (-2) + 0 * (1/2)) ∧ ((((-10) : ℝ) < (-1) * (9/2) + 0 * (-2) + 0 * (1/2)) ∧ (((0 : ℝ) < 0 * (9/2) + 1 * (-2) + 0 * (1/2)) ∧ ((((-1) : ℝ) < 0 * (9/2) + (-1) * (-2) + 0 * (1/2)) ∧ (((0 : ℝ) < 0 * (9/2) + 0 * (-2) + 1 * (1/2)) ∧ (((-1) : ℝ) < 0 * (9/2) + 0 * (-2) + (-1) * (1/2))))))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * (9/2) + 0 * (-2) + 0 * (1/2)) ∧ ((((-10) : ℝ) < (-1) * (9/2) + 0 * (-2) + 0 * (1/2)) ∧ (((0 : ℝ) < 0 * (9/2) + 1 * (-2) + 0 * (1/2)) ∧ ((((-1) : ℝ) < 0 * (9/2) + (-1) * (-2) + 0 * (1/2)) ∧ (((0 : ℝ) < 0 * (9/2) + 0 * (-2) + 1 * (1/2)) ∧ ((((-1) : ℝ) < 0 * (9/2) + 0 * (-2) + (-1) * (1/2)) ∧ ((4 : ℝ) < 1 * (9/2) + 0 * (-2) + 0 * (1/2)))))))) from by norm_num) (by decide)
  · refine ⟨!₂[((-1) : ℝ), ((1/2) : ℝ), ((1/2) : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_false (show ¬(((7 : ℝ) < 1 * (-1) + (-1) * (1/2) + 1 * (1/2))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((1 : ℝ) < 1 * (-1) + (-1) * (1/2) + 0 * (1/2)) ∧ ((((-2) : ℝ) < (-1) * (-1) + 1 * (1/2) + 0 * (1/2)) ∧ (((0 : ℝ) < 0 * (-1) + 0 * (1/2) + 1 * (1/2)) ∧ ((1 : ℝ) < 0 * (-1) + 2 * (1/2) + (-1) * (1/2))))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((4 : ℝ) < 1 * (-1) + 0 * (1/2) + 0 * (1/2)) ∧ ((((-6) : ℝ) < (-1) * (-1) + 0 * (1/2) + 0 * (1/2)) ∧ (((0 : ℝ) < 0 * (-1) + 0 * (1/2) + 1 * (1/2)) ∧ (((-1) : ℝ) < 0 * (-1) + 0 * (1/2) + (-1) * (1/2))))) from by norm_num) (by decide)
    · exact iff_of_true (show (((-6) : ℝ) < (-1) * (-1) + 0 * (1/2) + 0 * (1/2)) ∧ (((0 : ℝ) < 0 * (-1) + 1 * (1/2) + 0 * (1/2)) ∧ ((((-1) : ℝ) < 0 * (-1) + (-1) * (1/2) + 0 * (1/2)) ∧ ((0 : ℝ) < 0 * (-1) + 0 * (1/2) + 1 * (1/2)))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * (-1) + 0 * (1/2) + 0 * (1/2)) ∧ ((((-10) : ℝ) < (-1) * (-1) + 0 * (1/2) + 0 * (1/2)) ∧ (((0 : ℝ) < 0 * (-1) + 1 * (1/2) + 0 * (1/2)) ∧ ((((-1) : ℝ) < 0 * (-1) + (-1) * (1/2) + 0 * (1/2)) ∧ (((0 : ℝ) < 0 * (-1) + 0 * (1/2) + 1 * (1/2)) ∧ (((-1) : ℝ) < 0 * (-1) + 0 * (1/2) + (-1) * (1/2))))))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * (-1) + 0 * (1/2) + 0 * (1/2)) ∧ ((((-10) : ℝ) < (-1) * (-1) + 0 * (1/2) + 0 * (1/2)) ∧ (((0 : ℝ) < 0 * (-1) + 1 * (1/2) + 0 * (1/2)) ∧ ((((-1) : ℝ) < 0 * (-1) + (-1) * (1/2) + 0 * (1/2)) ∧ (((0 : ℝ) < 0 * (-1) + 0 * (1/2) + 1 * (1/2)) ∧ ((((-1) : ℝ) < 0 * (-1) + 0 * (1/2) + (-1) * (1/2)) ∧ ((4 : ℝ) < 1 * (-1) + 0 * (1/2) + 0 * (1/2)))))))) from by norm_num) (by decide)
  · refine ⟨!₂[((-1) : ℝ), ((-4) : ℝ), ((-1) : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_false (show ¬(((7 : ℝ) < 1 * (-1) + (-1) * (-4) + 1 * (-1))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((1 : ℝ) < 1 * (-1) + (-1) * (-4) + 0 * (-1)) ∧ ((((-2) : ℝ) < (-1) * (-1) + 1 * (-4) + 0 * (-1)) ∧ (((0 : ℝ) < 0 * (-1) + 0 * (-4) + 1 * (-1)) ∧ ((1 : ℝ) < 0 * (-1) + 2 * (-4) + (-1) * (-1))))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((4 : ℝ) < 1 * (-1) + 0 * (-4) + 0 * (-1)) ∧ ((((-6) : ℝ) < (-1) * (-1) + 0 * (-4) + 0 * (-1)) ∧ (((0 : ℝ) < 0 * (-1) + 0 * (-4) + 1 * (-1)) ∧ (((-1) : ℝ) < 0 * (-1) + 0 * (-4) + (-1) * (-1))))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-6) : ℝ) < (-1) * (-1) + 0 * (-4) + 0 * (-1)) ∧ (((0 : ℝ) < 0 * (-1) + 1 * (-4) + 0 * (-1)) ∧ ((((-1) : ℝ) < 0 * (-1) + (-1) * (-4) + 0 * (-1)) ∧ ((0 : ℝ) < 0 * (-1) + 0 * (-4) + 1 * (-1))))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * (-1) + 0 * (-4) + 0 * (-1)) ∧ ((((-10) : ℝ) < (-1) * (-1) + 0 * (-4) + 0 * (-1)) ∧ (((0 : ℝ) < 0 * (-1) + 1 * (-4) + 0 * (-1)) ∧ ((((-1) : ℝ) < 0 * (-1) + (-1) * (-4) + 0 * (-1)) ∧ (((0 : ℝ) < 0 * (-1) + 0 * (-4) + 1 * (-1)) ∧ (((-1) : ℝ) < 0 * (-1) + 0 * (-4) + (-1) * (-1))))))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((0 : ℝ) < 1 * (-1) + 0 * (-4) + 0 * (-1)) ∧ ((((-10) : ℝ) < (-1) * (-1) + 0 * (-4) + 0 * (-1)) ∧ (((0 : ℝ) < 0 * (-1) + 1 * (-4) + 0 * (-1)) ∧ ((((-1) : ℝ) < 0 * (-1) + (-1) * (-4) + 0 * (-1)) ∧ (((0 : ℝ) < 0 * (-1) + 0 * (-4) + 1 * (-1)) ∧ ((((-1) : ℝ) < 0 * (-1) + 0 * (-4) + (-1) * (-1)) ∧ ((4 : ℝ) < 1 * (-1) + 0 * (-4) + 0 * (-1)))))))) from by norm_num) (by decide)

theorem main' : 
    ∃ (d : ℕ) (U : Fin 6 → Set (EuclideanSpace ℝ (Fin d))),
      (∀ i, IsOpen (U i) ∧ Convex ℝ (U i)) ∧
      ∀ σ : Finset (Fin 6), σ ∈ code ↔
        ∃ x : EuclideanSpace ℝ (Fin d), ∀ i : Fin 6, x ∈ U i ↔ i ∈ σ
    := by
  refine ⟨3, U, fun i => ⟨U_open i, U_convex i⟩, fun σ => ⟨word_real σ, ?_⟩⟩
  rintro ⟨p, h⟩
  exact word_mem σ p h

end OMA.NEURALCODESIXNEURONS7MAX10

theorem OMA.solution : type_of% @OMA.S_neural_code_six_neurons_7max_10.main := by
  exact OMA.NEURALCODESIXNEURONS7MAX10.main'
