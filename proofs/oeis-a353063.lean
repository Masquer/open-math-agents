import OMAStatements.S_oeis_a353063
import Mathlib

namespace OMA.OEISA353063

open OMA.S_oeis_a353063

open OMA.S_oeis_a353063

def cc : ℕ → ℕ → ℕ
  | 0, _ => 1
  | m + 1, k => cc m k * (if orbit m k % 2 = 1 then 3 else 1)

def Dd (x : ℕ) : ℤ := if x % 2 = 0 then -(2 * (x : ℤ) + 1) else 2 * (x : ℤ) + 1

theorem orbit_succ (m k : ℕ) : orbit (m + 1) k = step (orbit m k) := by
  unfold orbit
  rw [Function.iterate_succ_apply']

theorem cd_eq (m n : ℕ) : centeredDifference m n = Dd (orbit m n) := by
  unfold centeredDifference
  rw [orbit_succ]
  generalize orbit m n = x
  unfold Dd step
  split_ifs <;> push_cast <;> omega

theorem cc_odd (m k : ℕ) : cc m k % 2 = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show cc m k * (if orbit m k % 2 = 1 then 3 else 1) % 2 = 1
    split_ifs <;> omega

theorem orbit_lin (m : ℕ) : ∀ k t : ℕ, orbit m (k + 2 ^ m * t) = orbit m k + cc m k * t := by
  induction m with
  | zero =>
    intro k t
    simp [orbit, cc]
  | succ m ih =>
    intro k t
    rw [orbit_succ, orbit_succ]
    have h1 : k + 2 ^ (m + 1) * t = k + 2 ^ m * (2 * t) := by ring
    rw [h1, ih k (2 * t)]
    show step (orbit m k + cc m k * (2 * t)) =
      step (orbit m k) + cc m k * (if orbit m k % 2 = 1 then 3 else 1) * t
    generalize orbit m k = a
    generalize cc m k = c
    rcases Nat.mod_two_eq_zero_or_one a with h | h
    · rw [if_neg (by omega : ¬ a % 2 = 1)]
      have e : c * (2 * t) = 2 * (c * t) := by ring
      have e1 : c * 1 * t = c * t := by ring
      rw [e, e1]
      generalize c * t = y
      unfold step
      split_ifs <;> omega
    · rw [if_pos h]
      have e : c * (2 * t) = 2 * (c * t) := by ring
      have e3 : c * 3 * t = 3 * (c * t) := by ring
      rw [e, e3]
      generalize c * t = y
      unfold step
      split_ifs <;> omega

theorem orbit_bound (m : ℕ) : ∀ k : ℕ, orbit m k + 1 ≤ cc m k * (k / 2 ^ m + 1) := by
  induction m with
  | zero =>
    intro k
    simp [orbit, cc]
  | succ m ih =>
    intro k
    have h := ih k
    rw [orbit_succ]
    show step (orbit m k) + 1 ≤
      cc m k * (if orbit m k % 2 = 1 then 3 else 1) * (k / 2 ^ (m + 1) + 1)
    have hq : k / 2 ^ (m + 1) = k / 2 ^ m / 2 := by
      rw [pow_succ, Nat.div_div_eq_div_mul]
    rw [hq]
    generalize orbit m k = a at h ⊢
    generalize cc m k = c at h ⊢
    generalize k / 2 ^ m = q at h ⊢
    have h2 : c * (q + 1) ≤ 2 * (c * (q / 2 + 1)) := by
      have h20 : q + 1 ≤ 2 * (q / 2 + 1) := by omega
      calc c * (q + 1) ≤ c * (2 * (q / 2 + 1)) := Nat.mul_le_mul_left c h20
        _ = 2 * (c * (q / 2 + 1)) := by ring
    have h3 : a + 1 ≤ 2 * (c * (q / 2 + 1)) := le_trans h h2
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha
    · rw [if_neg (by omega : ¬ a % 2 = 1), mul_one]
      generalize c * (q / 2 + 1) = Z at h3 ⊢
      unfold step
      rw [if_pos ha]
      omega
    · rw [if_pos ha]
      have e : c * 3 * (q / 2 + 1) = 3 * (c * (q / 2 + 1)) := by ring
      rw [e]
      generalize c * (q / 2 + 1) = Z at h3 ⊢
      unfold step
      split_ifs <;> omega

theorem step_pos (x : ℕ) (hx : 0 < x) : 0 < step x := by
  unfold step
  split_ifs <;> omega

theorem orbit_pos (m : ℕ) : ∀ k : ℕ, 0 < k → 0 < orbit m k := by
  induction m with
  | zero =>
    intro k hk
    simpa [orbit] using hk
  | succ m ih =>
    intro k hk
    rw [orbit_succ]
    exact step_pos _ (ih k hk)

theorem Dd_sum (x c : ℕ) (hc : c % 2 = 1) :
    Dd (x + 2 * c) + 2 * Dd (x + c) + Dd x = 0 := by
  unfold Dd
  split_ifs <;> push_cast <;> omega

theorem row_facts (m k : ℕ) :
    centeredDifference m (k + 2 ^ m) = Dd (orbit m k + cc m k) ∧
    centeredDifference m k = Dd (orbit m k) ∧
    ∀ t : ℕ, centeredDifference m (k + 2 ^ m * (t + 2)) +
      2 * centeredDifference m (k + 2 ^ m * (t + 1)) +
      centeredDifference m (k + 2 ^ m * t) = 0 := by
  refine ⟨?_, cd_eq m k, ?_⟩
  · have h := orbit_lin m k 1
    rw [mul_one, mul_one] at h
    rw [cd_eq, h]
  · intro t
    rw [cd_eq, cd_eq, cd_eq, orbit_lin, orbit_lin, orbit_lin]
    have e1 : orbit m k + cc m k * (t + 2) = (orbit m k + cc m k * t) + 2 * cc m k := by ring
    have e2 : orbit m k + cc m k * (t + 1) = (orbit m k + cc m k * t) + cc m k := by ring
    rw [e1, e2]
    exact Dd_sum _ _ (cc_odd m k)

theorem part2 (m : ℕ) (first second : ℕ → ℤ) (hrow : IsRow m first second)
    (k : ℕ) (hk : 0 < k) (hkm : k < 2 ^ m) :
    pairedValue first second k = (orbit m k : ℚ) := by
  simp only [IsRow] at hrow
  obtain ⟨r1, r2, -⟩ := hrow k hk hkm.le
  obtain ⟨h1, h2, -⟩ := row_facts m k
  rw [h2] at r1 r2
  rw [h1] at r2
  have hc := cc_odd m k
  have hb := orbit_bound m k
  rw [Nat.div_eq_of_lt hkm] at hb
  generalize orbit m k = a at r1 r2 hb ⊢
  generalize cc m k = c at r1 r2 hb hc
  have hac : a + 1 ≤ c := by omega
  have hq : (a : ℚ) + 1 ≤ c := by exact_mod_cast hac
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha
  · have e1 : Dd a = -(2 * (a : ℤ) + 1) := by
      unfold Dd
      rw [if_pos ha]
    have e2 : Dd (a + c) = 2 * ((a + c : ℕ) : ℤ) + 1 := by
      unfold Dd
      rw [if_neg (by omega)]
    rw [e1] at r1 r2
    rw [e2] at r2
    push_cast at r2
    have hf : first k = 2 * (c : ℤ) - 2 * a - 1 := by omega
    have hs : second k = -(c : ℤ) := by omega
    have A1 : |((second k : ℤ) : ℚ)| = (c : ℚ) := by
      rw [hs]
      push_cast
      rw [abs_neg]
      exact abs_of_nonneg (Nat.cast_nonneg c)
    have A2 : |((first k : ℤ) : ℚ)| = 2 * (c : ℚ) - 2 * a - 1 := by
      rw [hf]
      push_cast
      exact abs_of_nonneg (by linarith)
    unfold pairedValue
    rw [A1, A2]
    ring
  · have e1 : Dd a = 2 * (a : ℤ) + 1 := by
      unfold Dd
      rw [if_neg (by omega)]
    have e2 : Dd (a + c) = -(2 * ((a + c : ℕ) : ℤ) + 1) := by
      unfold Dd
      rw [if_pos (by omega)]
    rw [e1] at r1 r2
    rw [e2] at r2
    push_cast at r2
    have hf : first k = 2 * (a : ℤ) - 2 * c + 1 := by omega
    have hs : second k = (c : ℤ) := by omega
    have A1 : |((second k : ℤ) : ℚ)| = (c : ℚ) := by
      rw [hs]
      push_cast
      exact abs_of_nonneg (Nat.cast_nonneg c)
    have A2 : |((first k : ℤ) : ℚ)| = 2 * (c : ℚ) - 2 * a - 1 := by
      rw [hf]
      push_cast
      rw [abs_of_nonpos (by linarith)]
      ring
    unfold pairedValue
    rw [A1, A2]
    ring

theorem main' :
    (∀ m : ℕ, ∃ first second, IsRow m first second) ∧
    (∀ (m : ℕ) (first second : ℕ → ℤ), IsRow m first second →
      ∀ k : ℕ, 0 < k → k < 2 ^ m → pairedValue first second k = (orbit m k : ℚ)) ∧
    ((∀ k : ℕ, 0 < k →
      ∃ (m : ℕ) (first second : ℕ → ℤ),
        IsRow m first second ∧ k < 2 ^ m ∧ pairedValue first second k ≤ 2) →
      ∀ k : ℕ, 0 < k → ∃ m : ℕ, orbit m k = 1) := by
  refine ⟨?_, fun m first second hrow k hk hkm => part2 m first second hrow k hk hkm, ?_⟩
  · intro m
    refine ⟨fun k => Dd (orbit m k + cc m k) + 2 * Dd (orbit m k),
      fun k => if orbit m k % 2 = 0 then -(cc m k : ℤ) else (cc m k : ℤ), ?_⟩
    simp only [IsRow]
    intro k _ _
    obtain ⟨h1, h2, h3⟩ := row_facts m k
    refine ⟨?_, ?_, h3⟩
    · rw [h2]
      have hc := cc_odd m k
      generalize orbit m k = a
      generalize cc m k = c at hc ⊢
      unfold Dd
      split_ifs <;> push_cast <;> omega
    · rw [h1, h2]
  · intro H k hk
    obtain ⟨m, first, second, hrow, hkm, hp⟩ := H k hk
    rw [part2 m first second hrow k hk hkm] at hp
    have h2 : orbit m k ≤ 2 := by exact_mod_cast hp
    have h1 := orbit_pos m k hk
    rcases (by omega : orbit m k = 1 ∨ orbit m k = 2) with h | h
    · exact ⟨m, h⟩
    · refine ⟨m + 1, ?_⟩
      rw [orbit_succ, h]
      decide

end OMA.OEISA353063

theorem OMA.solution : type_of% @OMA.S_oeis_a353063.main := by
  exact OMA.OEISA353063.main'
