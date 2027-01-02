import OMAStatements.S_arxiv_2404_05306_c2
import Mathlib

namespace PathCI
open OMA.S_arxiv_2404_05306_c2 Matrix

lemma cov_mul {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (h : PathModel S) (a b : Fin n) (hab : a ≤ b) :
    ∀ (d : ℕ) (c : Fin n), (c : ℕ) = b + d → S a c * S b b = S a b * S b c := by
  intro d
  induction d with
  | zero => intro c hc; have : c = b := Fin.ext (by simpa using hc); subst this; rfl
  | succ d ih =>
    intro c hc
    have hd : (b : ℕ) + d < n := by have := c.2; omega
    let p : Fin n := ⟨b + d, hd⟩
    have hp := ih p rfl
    have hpp : 0 < S p p := h.1.diag_pos
    rcases eq_or_lt_of_le hab with e | hlt
    · subst e; ring
    have h1 := h.2 a p c (by rw [Fin.lt_def] at *; simp [p]; omega) (by simp [p]; omega)
    rcases Nat.eq_zero_or_pos d with e | hd0
    · have : p = b := Fin.ext (by simp [p, e])
      rw [this] at h1; linarith
    have h2 := h.2 b p c (by rw [Fin.lt_def]; simp [p]; omega) (by simp [p]; omega)
    have : S p p * (S a c * S b b - S a b * S b c) = 0 := by linear_combination S b b * h1 - S a b * h2 + S p c * hp
    rcases mul_eq_zero.1 this with h3 | h3
    · exact absurd h3 hpp.ne'
    · linarith

lemma corr_mul {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (h : PathModel S) {a b c : Fin n} (hab : a ≤ b) (hbc : b ≤ c) :
    corr S a c = corr S a b * corr S b c := by
  have h1 := cov_mul h a b hab (c - b) c (by rw [Fin.le_def] at hbc; omega)
  have ha : 0 < S a a := h.1.diag_pos
  have hb : 0 < S b b := h.1.diag_pos
  have hc : 0 < S c c := h.1.diag_pos
  unfold corr
  rw [Real.sqrt_mul ha.le, Real.sqrt_mul ha.le, Real.sqrt_mul hb.le]
  have sa := Real.sqrt_pos.2 ha
  have sb := Real.sqrt_pos.2 hb
  have sc := Real.sqrt_pos.2 hc
  have hs : √(S b b) * √(S b b) = S b b := Real.mul_self_sqrt hb.le
  rw [div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination √(S a a) * √(S c c) * h1 + S a c * √(S a a) * √(S c c) * hs

lemma corr_le {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (h : PathModel S) (a b : Fin n) : |corr S a b| ≤ 1 := by
  have ha : 0 < S a a := h.1.diag_pos
  have hb : 0 < S b b := h.1.diag_pos
  have hd := (h.1.posSemidef.submatrix ![a, b]).det_nonneg
  have hs : S b a = S a b := by simpa using h.1.1.apply a b
  rw [Matrix.det_fin_two] at hd
  simp [hs] at hd
  unfold corr
  rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_le_one (Real.sqrt_pos.2 (mul_pos ha hb))]
  exact Real.abs_le_sqrt (by nlinarith)

/-- independent increments started afresh after node `m` -/
def B (n m : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun a t => if t ≤ a ∧ ((t : ℕ) ≤ m ↔ (a : ℕ) ≤ m) then 1 else 0

def c (n m : ℕ) (a : Fin n) : ℝ := ∑ t, B n m a t

lemma c_pos (n m : ℕ) (a : Fin n) : 0 < c n m a := by
  refine Finset.sum_pos' (fun t _ => ?_) ⟨a, Finset.mem_univ _, ?_⟩
  · unfold B; split_ifs <;> norm_num
  · simp [B]

lemma entry (n m : ℕ) (a b : Fin n) (hab : a ≤ b) :
    (B n m * (B n m)ᴴ) a b = if ((a : ℕ) ≤ m ↔ (b : ℕ) ≤ m) then c n m a else 0 := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial]
  split_ifs with h
  · refine Finset.sum_congr rfl fun t _ => ?_
    unfold B
    by_cases h1 : t ≤ a ∧ ((t : ℕ) ≤ m ↔ (a : ℕ) ≤ m)
    · rw [if_pos h1, if_pos ⟨h1.1.trans hab, h1.2.trans h⟩, mul_one]
    · rw [if_neg h1, zero_mul]
  · refine Finset.sum_eq_zero fun t _ => ?_
    unfold B
    by_cases h1 : t ≤ a ∧ ((t : ℕ) ≤ m ↔ (a : ℕ) ≤ m)
    · rw [if_neg (c := t ≤ b ∧ _) (fun h2 => h (h1.2.symm.trans h2.2)), mul_zero]
    · rw [if_neg h1, zero_mul]

lemma model (n m : ℕ) : PathModel (B n m * (B n m)ᴴ) := by
  constructor
  · apply Matrix.PosDef.mul_conjTranspose_self
    apply Matrix.vecMul_injective_of_isUnit
    rw [Matrix.isUnit_iff_isUnit_det]
    have : (B n m).det = 1 := by
      rw [Matrix.det_of_isLowerTriangular]
      · simp [B]
      · intro a b hab
        have : a < b := by simpa using hab
        simp [B, not_le.2 this]
    rw [this]; exact isUnit_one
  · intro i j k hij hk
    have hjk : j ≤ k := by rw [Fin.le_def]; omega
    rw [entry n m i k (hij.le.trans hjk), entry n m j j le_rfl, entry n m i j hij.le, entry n m j k hjk]
    rw [Fin.lt_def] at hij
    split_ifs <;> first | (exfalso; omega) | ring

lemma counter {n : ℕ} {i j k l : Fin n} (hij : i < j) (hkl : k < l) (h : ¬ (k ≤ i ∧ j ≤ l)) :
    ∃ S : Matrix (Fin n) (Fin n) ℝ, PathModel S ∧ corr S i j = 0 ∧ corr S k l ≠ 0 := by
  obtain ⟨m, h1, h2⟩ : ∃ m : ℕ, ¬ ((i : ℕ) ≤ m ↔ (j : ℕ) ≤ m) ∧ ((k : ℕ) ≤ m ↔ (l : ℕ) ≤ m) := by
    simp only [Fin.lt_def, Fin.le_def] at *
    by_cases hk : (k : ℕ) ≤ i
    · exact ⟨j - 1, by omega, by omega⟩
    · exact ⟨i, by omega, by omega⟩
  refine ⟨_, model n m, ?_, ?_⟩
  · unfold corr; rw [entry n m i j hij.le, if_neg h1, zero_div]
  · have hp := (model n m).1
    unfold corr
    rw [entry n m k l hkl.le, if_pos h2]
    exact div_ne_zero (c_pos n m k).ne' (Real.sqrt_pos.2 (mul_pos hp.diag_pos hp.diag_pos)).ne'

end PathCI

open PathCI OMA.S_arxiv_2404_05306_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2404_05306_c2.main := by
  intro n i j k l hij hkl
  have key : k ≤ i ∧ j ≤ l → ∀ S : Matrix (Fin n) (Fin n) ℝ, PathModel S → |corr S k l| ≤ |corr S i j| := by
    rintro ⟨h1, h2⟩ S hS
    rw [corr_mul hS h1 (hij.le.trans h2), corr_mul hS hij.le h2, abs_mul, abs_mul]
    have e1 := corr_le hS k i
    have e2 := corr_le hS j l
    have := abs_nonneg (corr S i j)
    calc _ ≤ 1 * (|corr S i j| * 1) := by gcongr
      _ = _ := by ring
  refine ⟨⟨fun h => ?_, fun h S hS h0 => ?_⟩, ⟨fun h => ?_, fun h ε hε => ⟨ε, hε, fun S hS h0 => (key h S hS).trans h0⟩⟩⟩
  · by_contra hc
    obtain ⟨S, hS, h1, h2⟩ := counter hij hkl hc
    exact h2 (h S hS h1)
  · have := key h S hS
    rw [h0, abs_zero] at this
    exact abs_nonpos_iff.1 this
  · by_contra hc
    obtain ⟨S, hS, h1, h2⟩ := counter hij hkl hc
    obtain ⟨δ, hδ, hh⟩ := h (|corr S k l| / 2) (by positivity)
    have := hh S hS (by rw [h1, abs_zero]; exact hδ.le)
    have h3 := abs_pos.2 h2
    linarith
