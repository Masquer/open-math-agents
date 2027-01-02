import OMAStatements.S_mo_420032_c2
import Mathlib

namespace W11Siegel

lemma term_bounds (a x B : ℤ) (hx0 : 0 ≤ x) (hxB : x ≤ B) :
    0 ≤ a * x + B * max (-a) 0 ∧ a * x + B * max (-a) 0 ≤ |a| * B := by
  rcases le_or_gt 0 a with ha | ha
  · rw [max_eq_right (by linarith), abs_of_nonneg ha]
    constructor <;> nlinarith
  · rw [max_eq_left (by linarith), abs_of_neg ha]
    constructor <;> nlinarith

lemma pigeon (M N Q B : ℕ) (A : Matrix (Fin M) (Fin N) ℤ) (hA : ∀ i j, |A i j| ≤ Q)
    (hc : (N * Q * B + 1) ^ M < (B + 1) ^ N) :
    ∃ x : Fin N → ℤ, x ≠ 0 ∧ A.mulVec x = 0 ∧ ∀ j, |x j| ≤ B := by
  let xi : (Fin N → Fin (B + 1)) → Fin N → ℤ := fun x j => ((x j : ℕ) : ℤ)
  have hxi0 : ∀ x j, 0 ≤ xi x j := fun x j => Int.natCast_nonneg _
  have hxiB : ∀ x j, xi x j ≤ B := fun x j => by
    have := (x j).isLt
    simp only [xi]
    omega
  let y : (Fin N → Fin (B + 1)) → Fin M → ℤ := fun x i =>
    ∑ j, (A i j * xi x j + (B : ℤ) * max (-A i j) 0)
  have hy0 : ∀ x i, 0 ≤ y x i := fun x i =>
    Finset.sum_nonneg fun j _ => (term_bounds _ _ _ (hxi0 x j) (hxiB x j)).1
  have hyB : ∀ x i, y x i ≤ N * Q * B := fun x i => by
    calc y x i ≤ ∑ _j : Fin N, (Q : ℤ) * B :=
          Finset.sum_le_sum fun j _ => (term_bounds _ _ _ (hxi0 x j) (hxiB x j)).2.trans
            (mul_le_mul_of_nonneg_right (hA i j) (by positivity))
      _ = N * Q * B := by simp [mul_assoc]
  have hlt : ∀ x i, (y x i).toNat < N * Q * B + 1 := fun x i => by
    have h1 := hyB x i
    have h2 := hy0 x i
    have h3 : (((N * Q * B : ℕ) : ℤ)) = (N : ℤ) * Q * B := by push_cast; ring
    rw [← h3] at h1
    omega
  let f : (Fin N → Fin (B + 1)) → (Fin M → Fin (N * Q * B + 1)) := fun x i =>
    ⟨(y x i).toNat, hlt x i⟩
  obtain ⟨x, x', hne, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simpa using hc)
  have hyy : ∀ i, y x i = y x' i := by
    intro i
    have := congrArg (fun g => (g i : ℕ)) hf
    simp only [f] at this
    have := hy0 x i
    have := hy0 x' i
    omega
  refine ⟨xi x - xi x', ?_, ?_, ?_⟩
  · intro h
    apply hne
    funext j
    have := congrFun h j
    simp only [Pi.sub_apply, Pi.zero_apply, xi, sub_eq_zero] at this
    exact Fin.ext (by exact_mod_cast this)
  · rw [Matrix.mulVec_sub]
    funext i
    have := hyy i
    simp only [y, Finset.sum_add_distrib] at this
    simp only [Pi.sub_apply, Pi.zero_apply, Matrix.mulVec, dotProduct]
    linarith
  · intro j
    simp only [Pi.sub_apply]
    have := hxi0 x j
    have := hxi0 x' j
    have := hxiB x j
    have := hxiB x' j
    rw [abs_le]
    constructor <;> linarith

lemma count (M N Q : ℕ) (hMN : M < N) (hQ : 1 ≤ Q) :
    let B := ⌊((N * Q : ℕ) : ℝ) ^ ((M : ℝ) / ((N : ℝ) - M))⌋₊
    (N * Q * B + 1) ^ M < (B + 1) ^ N := by
  intro B
  set t : ℝ := ((N * Q : ℕ) : ℝ) ^ ((M : ℝ) / ((N : ℝ) - M)) with ht
  have hNQ : 1 ≤ N * Q := Nat.mul_pos (by omega) (by omega)
  have ht0 : 0 ≤ t := Real.rpow_nonneg (by positivity) _
  have hBt : t < (B : ℝ) + 1 := Nat.lt_floor_add_one t
  have hNM : (0 : ℝ) < (N : ℝ) - M := by
    have : (M : ℝ) < N := by exact_mod_cast hMN
    linarith
  have htpow : t ^ (N - M) = ((N * Q : ℕ) : ℝ) ^ M := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have : (M : ℝ) / ((N : ℝ) - M) * ((N - M : ℕ) : ℝ) = M := by
      rw [Nat.cast_sub hMN.le]
      field_simp
    rw [this, Real.rpow_natCast]
  have key : ((N * Q : ℕ) : ℝ) ^ M < ((B : ℝ) + 1) ^ (N - M) := by
    rw [← htpow]
    exact pow_lt_pow_left₀ hBt ht0 (by omega)
  have key' : (N * Q) ^ M < (B + 1) ^ (N - M) := by exact_mod_cast key
  calc (N * Q * B + 1) ^ M ≤ (N * Q * (B + 1)) ^ M := by
        apply Nat.pow_le_pow_left
        nlinarith
    _ = (N * Q) ^ M * (B + 1) ^ M := by rw [mul_pow]
    _ < (B + 1) ^ (N - M) * (B + 1) ^ M :=
        Nat.mul_lt_mul_of_pos_right key' (by positivity)
    _ = (B + 1) ^ N := by rw [← pow_add, Nat.sub_add_cancel hMN.le]

end W11Siegel

theorem OMA.solution : type_of% @OMA.S_mo_420032_c2.main := by
  refine ⟨W11Siegel.pigeon, fun M N Q A hMN hQ hA => ?_⟩
  exact W11Siegel.pigeon M N Q _ A hA (W11Siegel.count M N Q hMN hQ)
