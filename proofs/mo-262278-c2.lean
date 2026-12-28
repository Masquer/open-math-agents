import OMAStatements.S_mo_262278_c2
import Mathlib

namespace OMA.MO262278C2

open OMA.S_mo_262278_c2

open OMA.S_mo_262278_c2

theorem it_id (f : ℕ → ℕ) (h : ∀ n, f n = n) (k x : ℕ) : f^[k] x = x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, h, ih]

theorem it_mul (f : ℕ → ℕ) (p : ℕ) (h : ∀ n, f n = p * n) (k x : ℕ) :
    f^[k] x = p ^ k * x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, h, ih, pow_succ]
    ring

theorem it_pred (f : ℕ → ℕ) (h : ∀ n, f n = n - 1) (k x : ℕ) : f^[k] x = x - k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, h, ih]
    omega

theorem it_zero (f : ℕ → ℕ) (h : ∀ n, f n = 0) (k x : ℕ) :
    f^[k] x = if k = 0 then x else 0 := by
  cases k with
  | zero => simp
  | succ k =>
    rw [Function.iterate_succ_apply', h]
    simp

theorem it_shift (f : ℕ → ℕ) (c : ℕ) (h : ∀ n, f n = if n = 0 then 0 else n + c) (k x : ℕ) :
    f^[k] x = if x = 0 then 0 else x + k * c := by
  induction k generalizing x with
  | zero => by_cases hx : x = 0 <;> simp [hx]
  | succ k ih =>
    rw [Function.iterate_succ_apply, h, ih]
    by_cases hx : x = 0
    · simp [hx]
    · simp only [hx, if_false]
      rw [if_neg (by omega)]
      ring

theorem fam1 (α β : ℕ → ℕ) (p : ℕ) (ha : ∀ n, α n = n) (hb : ∀ n, β n = p * n) :
    IsSolution α β := by
  refine ⟨ha 0, by rw [hb, Nat.mul_zero], ?_, ?_⟩
  · intro n m m'
    simp only [it_id α ha]
  · intro m n n'
    simp only [it_mul β p hb, it_id α ha]
    ring

theorem fam2 (α β : ℕ → ℕ) (p : ℕ) (ha : ∀ n, α n = p * n) (hb : ∀ n, β n = n) :
    IsSolution α β := by
  refine ⟨by rw [ha, Nat.mul_zero], hb 0, ?_, ?_⟩
  · intro n m m'
    simp only [it_mul α p ha, it_id β hb]
    ring
  · intro m n n'
    simp only [it_id β hb]

theorem fam3 (α β : ℕ → ℕ) (ha : ∀ n, α n = n - 1) (hb : ∀ n, β n = n - 1) :
    IsSolution α β := by
  refine ⟨by simp [ha], by simp [hb], ?_, ?_⟩
  · intro n m m'
    simp only [it_pred α ha, it_pred β hb]
    omega
  · intro m n n'
    simp only [it_pred α ha, it_pred β hb]
    omega

theorem fam4 (α β : ℕ → ℕ) (c : ℕ) (ha : ∀ n, α n = if n = 0 then 0 else n + c)
    (hb : ∀ n, β n = 0) : IsSolution α β := by
  refine ⟨by simp [ha], hb 0, ?_, ?_⟩
  · intro n m m'
    simp only [it_shift α c ha, it_zero β hb]
    split_ifs <;> omega
  · intro m n n'
    simp only [it_shift α c ha, it_zero β hb]
    by_cases hm : m = 0 <;> simp [hm]

theorem fam5 (α β : ℕ → ℕ) (c : ℕ) (ha : ∀ n, α n = 0)
    (hb : ∀ n, β n = if n = 0 then 0 else n + c) : IsSolution α β := by
  refine ⟨ha 0, by simp [hb], ?_, ?_⟩
  · intro n m m'
    simp only [it_shift β c hb, it_zero α ha]
    by_cases hn : n = 0 <;> simp [hn]
  · intro m n n'
    simp only [it_shift β c hb, it_zero α ha]
    split_ifs <;> omega

theorem iter_ge (f : ℕ → ℕ) (hm : ∀ x y, x ≤ y → f x ≤ f y) (m : ℕ) (h : m ≤ f m) :
    ∀ t x, m ≤ x → m ≤ f^[t] x := by
  intro t
  induction t with
  | zero =>
    intro x hx
    exact hx
  | succ t ih =>
    intro x hx
    rw [Function.iterate_succ_apply]
    exact ih (f x) (le_trans h (hm m x hx))

theorem iter_exp (f : ℕ → ℕ) (he : ∀ x, x ≤ f x) : ∀ t y, y ≤ f^[t] y := by
  intro t
  induction t with
  | zero =>
    intro y
    exact le_rfl
  | succ t ih =>
    intro y
    rw [Function.iterate_succ_apply]
    exact le_trans (he y) (ih (f y))

theorem expanding (f : ℕ → ℕ) (g1 k : ℕ) (hm : ∀ x y, x ≤ y → f x ≤ f y)
    (hstep : ∀ m', f (1 + m') = g1 + f^[k] m') (h1 : 1 ≤ g1) : ∀ n, n ≤ f n := by
  intro n
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have h2 := iter_ge f hm n ih k n le_rfl
    have h3 := hstep n
    rw [Nat.add_comm 1 n] at h3
    omega

theorem no_big (f : ℕ → ℕ) (k : ℕ) (hm : ∀ x y, x ≤ y → f x ≤ f y)
    (hstep : ∀ m', f (1 + m') = f 1 + f^[k] m') (ha : 2 ≤ f 1) (hk : 2 ≤ k) : False := by
  have he := expanding f (f 1) k hm hstep (by omega)
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 + 1 := ⟨k - 2, by omega⟩
  have h1 := hstep 1
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at h1
  have h2 := iter_exp f he j (f (f 1))
  have h3 := hm 2 (f 1) ha
  have h4 : f (1 + 1) = f 2 := rfl
  omega

theorem lin (f : ℕ → ℕ) (p : ℕ) (h0 : f 0 = 0) (hstep : ∀ m', f (1 + m') = p + f m') :
    ∀ n, f n = p * n := by
  intro n
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    have h := hstep n
    rw [Nat.add_comm 1 n] at h
    rw [h, ih]
    ring

theorem idn (f : ℕ → ℕ) (k : ℕ) (h0 : f 0 = 0) (hstep : ∀ m', f (1 + m') = 1 + f^[k] m') :
    ∀ n, f n = n := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    have h := hstep n
    rw [Nat.add_comm 1 n, Function.iterate_fixed ih] at h
    omega

theorem zer (f : ℕ → ℕ) (k : ℕ) (hk : 1 ≤ k) (h0 : f 0 = 0)
    (hstep : ∀ m', f (1 + m') = f^[k] m') : ∀ n, f n = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    have h := hstep n
    rw [Nat.add_comm 1 n, Function.iterate_succ_apply, ih, Function.iterate_fixed h0] at h
    exact h

theorem forward (α β : ℕ → ℕ) (hs : IsSolution α β) :
    ((∃ p : ℕ, (∀ n, α n = n) ∧ (∀ n, β n = p * n)) ∨
     (∃ p : ℕ, (∀ n, α n = p * n) ∧ (∀ n, β n = n)) ∨
     ((∀ n, α n = n - 1) ∧ (∀ n, β n = n - 1)) ∨
     (∃ c : ℕ, (∀ n, α n = if n = 0 then 0 else n + c) ∧ (∀ n, β n = 0)) ∨
     (∃ c : ℕ, (∀ n, α n = 0) ∧ (∀ n, β n = if n = 0 then 0 else n + c))) := by
  obtain ⟨a0, b0, E1, E2⟩ := hs
  have A1 : ∀ m', α (1 + m') = α 1 + α^[β 1] m' := by
    intro m'
    have h := E1 1 1 m'
    simp only [Function.iterate_one] at h
    exact h
  have B1 : ∀ n', β (1 + n') = β 1 + β^[α 1] n' := by
    intro n'
    have h := E2 1 1 n'
    simp only [Function.iterate_one] at h
    exact h
  have hmα : ∀ x y, x ≤ y → α x ≤ α y := by
    intro x y hxy
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hxy
    have h := E1 1 x d
    simp only [Function.iterate_one] at h
    omega
  rcases Nat.eq_zero_or_pos (β 1) with hb | hb
  · have A2 : ∀ m', α (1 + m') = α 1 + m' := by
      intro m'
      have h := A1 m'
      rw [hb, Function.iterate_zero_apply] at h
      exact h
    rcases Nat.eq_zero_or_pos (α 1) with ha | ha
    · right; right; left
      have B2 : ∀ n', β (1 + n') = n' := by
        intro n'
        have h := B1 n'
        rw [hb, ha, Function.iterate_zero_apply] at h
        omega
      constructor
      · intro n
        cases n with
        | zero => simpa using a0
        | succ n =>
          have h := A2 n
          rw [Nat.add_comm 1 n] at h
          omega
      · intro n
        cases n with
        | zero => simpa using b0
        | succ n =>
          have h := B2 n
          rw [Nat.add_comm 1 n] at h
          omega
    · right; right; right; left
      refine ⟨α 1 - 1, ?_, ?_⟩
      · intro n
        cases n with
        | zero => simpa using a0
        | succ n =>
          have h := A2 n
          rw [Nat.add_comm 1 n] at h
          rw [if_neg (by omega)]
          omega
      · exact zer β (α 1) ha b0 (fun n' => by
          have h := B1 n'
          rw [hb] at h
          omega)
  · rcases Nat.eq_zero_or_pos (α 1) with ha | ha
    · right; right; right; right
      have B2 : ∀ n', β (1 + n') = β 1 + n' := by
        intro n'
        have h := B1 n'
        rw [ha, Function.iterate_zero_apply] at h
        exact h
      refine ⟨β 1 - 1, ?_, ?_⟩
      · exact zer α (β 1) hb a0 (fun m' => by
          have h := A1 m'
          rw [ha] at h
          omega)
      · intro n
        cases n with
        | zero => simpa using b0
        | succ n =>
          have h := B2 n
          rw [Nat.add_comm 1 n] at h
          rw [if_neg (by omega)]
          omega
    · by_cases hb1 : β 1 = 1
      · right; left
        refine ⟨α 1, ?_, ?_⟩
        · exact lin α (α 1) a0 (fun m' => by
            have h := A1 m'
            rw [hb1, Function.iterate_one] at h
            exact h)
        · exact idn β (α 1) b0 (fun n' => by
            have h := B1 n'
            rw [hb1] at h
            exact h)
      · by_cases ha1 : α 1 = 1
        · left
          refine ⟨β 1, ?_, ?_⟩
          · exact idn α (β 1) a0 (fun m' => by
              have h := A1 m'
              rw [ha1] at h
              exact h)
          · exact lin β (β 1) b0 (fun n' => by
              have h := B1 n'
              rw [ha1, Function.iterate_one] at h
              exact h)
        · exact (no_big α (β 1) hmα A1 (by omega) (by omega)).elim

theorem main' : 
    ∀ α β : ℕ → ℕ, IsSolution α β ↔
    ((∃ p : ℕ, (∀ n, α n = n) ∧ (∀ n, β n = p * n)) ∨
     (∃ p : ℕ, (∀ n, α n = p * n) ∧ (∀ n, β n = n)) ∨
     ((∀ n, α n = n - 1) ∧ (∀ n, β n = n - 1)) ∨
     (∃ c : ℕ, (∀ n, α n = if n = 0 then 0 else n + c) ∧ (∀ n, β n = 0)) ∨
     (∃ c : ℕ, (∀ n, α n = 0) ∧ (∀ n, β n = if n = 0 then 0 else n + c)))
    := by
  intro α β
  constructor
  · exact forward α β
  · rintro (⟨p, ha, hb⟩ | ⟨p, ha, hb⟩ | ⟨ha, hb⟩ | ⟨c, ha, hb⟩ | ⟨c, ha, hb⟩)
    · exact fam1 α β p ha hb
    · exact fam2 α β p ha hb
    · exact fam3 α β ha hb
    · exact fam4 α β c ha hb
    · exact fam5 α β c ha hb

end OMA.MO262278C2

theorem OMA.solution : type_of% @OMA.S_mo_262278_c2.main := by
  exact OMA.MO262278C2.main'
