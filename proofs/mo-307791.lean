import OMAStatements.S_mo_307791
import Mathlib

namespace OMA.MO307791

open OMA.S_mo_307791

open OMA.S_mo_307791

theorem xnd3 : ¬ ((Polynomial.X : Polynomial ℂ) ∣ Polynomial.X + 3) := by
  rw [Polynomial.X_dvd_iff]
  simp

theorem xnd27 : ¬ ((Polynomial.X : Polynomial ℂ) ∣ Polynomial.X + 27) := by
  rw [Polynomial.X_dvd_iff]
  simp

theorem step (p q : Polynomial ℂ) (hq : q ≠ 0)
    (h : (Polynomial.X + 3) ^ 3 * (Polynomial.X + 27) * q ^ 3 = Polynomial.X * p ^ 3) :
    ∃ p₁ q₁ : Polynomial ℂ, q = Polynomial.X * q₁ ∧ q₁ ≠ 0 ∧
      (Polynomial.X + 3) ^ 3 * (Polynomial.X + 27) * q₁ ^ 3 = Polynomial.X * p₁ ^ 3 := by
  have hX : Prime (Polynomial.X : Polynomial ℂ) := Polynomial.prime_X
  have hd : (Polynomial.X : Polynomial ℂ) ∣ (Polynomial.X + 3) ^ 3 * (Polynomial.X + 27) * q ^ 3 :=
    Dvd.intro _ h.symm
  have hdq : (Polynomial.X : Polynomial ℂ) ∣ q := by
    rcases hX.dvd_or_dvd hd with h1 | h1
    · rcases hX.dvd_or_dvd h1 with h2 | h2
      · exact absurd (hX.dvd_of_dvd_pow h2) xnd3
      · exact absurd h2 xnd27
    · exact hX.dvd_of_dvd_pow h1
  obtain ⟨q₁, rfl⟩ := hdq
  have hq₁ : q₁ ≠ 0 := by
    rintro rfl
    exact hq (mul_zero _)
  have h2 : Polynomial.X * p ^ 3 = Polynomial.X *
      (Polynomial.X * (Polynomial.X * ((Polynomial.X + 3) ^ 3 * (Polynomial.X + 27) * q₁ ^ 3))) := by
    linear_combination -h
  have h3 := mul_left_cancel₀ (Polynomial.X_ne_zero (R := ℂ)) h2
  have hdp : (Polynomial.X : Polynomial ℂ) ∣ p := hX.dvd_of_dvd_pow (Dvd.intro _ h3.symm)
  obtain ⟨p₁, rfl⟩ := hdp
  refine ⟨p₁, q₁, rfl, hq₁, ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 3 (Polynomial.X_ne_zero (R := ℂ)))
  linear_combination h

theorem desc : ∀ n : ℕ, ∀ p q : Polynomial ℂ, q.natDegree ≤ n → q ≠ 0 →
    (Polynomial.X + 3) ^ 3 * (Polynomial.X + 27) * q ^ 3 = Polynomial.X * p ^ 3 → False := by
  intro n
  induction n with
  | zero =>
    intro p q hn hq h
    obtain ⟨_, q₁, rfl, hq₁, _⟩ := step p q hq h
    rw [Polynomial.natDegree_X_mul hq₁] at hn
    omega
  | succ n ih =>
    intro p q hn hq h
    obtain ⟨p₁, q₁, rfl, hq₁, h₁⟩ := step p q hq h
    rw [Polynomial.natDegree_X_mul hq₁] at hn
    exact ih p₁ q₁ (by omega) hq₁ h₁

theorem main' : ¬ (
    ∃ p q : Polynomial ℂ,
      q ≠ 0 ∧
      (Polynomial.X + 3) ^ 3 * (Polynomial.X + 27) * q ^ 3 = Polynomial.X * p ^ 3
   ) := by
  rintro ⟨p, q, hq, h⟩
  exact desc q.natDegree p q le_rfl hq h

end OMA.MO307791

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_307791.main) := by
  exact OMA.MO307791.main'
