import OMAStatements.S_mo_469818_c2
import Mathlib

namespace OMA.MO469818C2

open OMA.S_mo_469818_c2

open OMA.S_mo_469818_c2

open Matrix

theorem om_pow_n (n : ℕ) [NeZero n] : omega n ^ n = 1 :=
  (Complex.isPrimitiveRoot_exp n (NeZero.ne n)).pow_eq_one

theorem om_ne (n : ℕ) : omega n ≠ 0 := Complex.exp_ne_zero _

theorem om_star (n : ℕ) : star (omega n) * omega n = 1 := by
  unfold omega
  rw [← starRingEnd_apply, ← Complex.exp_conj, ← Complex.exp_add]
  have e : (starRingEnd ℂ) (2 * (Real.pi : ℂ) * Complex.I / n) + 2 * (Real.pi : ℂ) * Complex.I / n
      = 0 := by
    simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_natCast, map_ofNat]
    ring
  rw [e, Complex.exp_zero]

theorem om_val_add (n : ℕ) [NeZero n] (j : ZMod n) (a : ℕ) :
    omega n ^ (j + (a : ZMod n)).val = omega n ^ (j.val + a) := by
  rw [pow_eq_pow_mod (j.val + a) (om_pow_n n), ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]

theorem om_half (n : ℕ) [NeZero n] (k : ℤ) (h : 2 * k ≡ (n : ℤ) [ZMOD 2 * n]) :
    omega n ^ k = -1 := by
  obtain ⟨t, ht⟩ := (Int.modEq_iff_dvd).1 h
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have hc : (n : ℂ) - 2 * (k : ℂ) = 2 * n * t := by exact_mod_cast ht
  unfold omega
  rw [← Complex.exp_int_mul]
  have e : (k : ℂ) * (2 * Real.pi * Complex.I / n) =
      Real.pi * Complex.I + ((-t : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    field_simp
    linear_combination -hc
  rw [e, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem shift_pow (n : ℕ) [NeZero n] (a : ℕ) :
    shift n ^ a = Matrix.of fun i j : ZMod n => if i = j + (a : ZMod n) then (1 : ℂ) else 0 := by
  induction a with
  | zero =>
    ext i j
    simp [Matrix.one_apply]
  | succ a ih =>
    rw [pow_succ, ih]
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, shift]
    have e : j + ((a + 1 : ℕ) : ZMod n) = j + 1 + (a : ZMod n) := by
      push_cast
      ring
    rw [e, Finset.sum_eq_single (j + 1)]
    · simp
    · intro x _ hx
      simp [hx]
    · intro hx
      exact absurd (Finset.mem_univ _) hx

theorem clock_pow (n : ℕ) [NeZero n] (b : ℕ) :
    clock n ^ b = Matrix.diagonal fun j : ZMod n => omega n ^ (j.val * b) := by
  unfold clock
  rw [Matrix.diagonal_pow]
  congr 1
  funext j
  simp [pow_mul]

theorem shift_pow_n (n : ℕ) [NeZero n] : shift n ^ n = 1 := by
  rw [shift_pow]
  ext i j
  simp [Matrix.one_apply]

theorem clock_pow_n (n : ℕ) [NeZero n] : clock n ^ n = 1 := by
  rw [clock_pow]
  have e : (fun j : ZMod n => omega n ^ (j.val * n)) = fun _ => 1 := by
    funext j
    rw [mul_comm, pow_mul, om_pow_n, one_pow]
  rw [e, Matrix.diagonal_one]

theorem comm_rel (n : ℕ) [NeZero n] (a b : ℕ) :
    clock n ^ b * shift n ^ a = (omega n ^ (a * b)) • (shift n ^ a * clock n ^ b) := by
  rw [shift_pow, clock_pow]
  ext i j
  rw [Matrix.diagonal_mul, Matrix.smul_apply, Matrix.mul_diagonal]
  simp only [Matrix.of_apply]
  by_cases h : i = j + (a : ZMod n)
  · subst h
    have key : omega n ^ ((j + (a : ZMod n)).val * b) = omega n ^ (a * b) * omega n ^ (j.val * b) := by
      rw [pow_mul, om_val_add, ← pow_mul, ← pow_add]
      congr 1
      ring
    rw [if_pos rfl, mul_one, one_mul, smul_eq_mul]
    exact key
  · rw [if_neg h, mul_zero, zero_mul, smul_zero]

theorem shift_unit (n : ℕ) [NeZero n] : shift n ∈ Matrix.unitaryGroup (ZMod n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext i k
  simp only [Matrix.mul_apply, Matrix.star_apply, shift, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (i + 1)]
  · simp
  · intro x _ hx
    simp [hx]
  · intro hx
    exact absurd (Finset.mem_univ _) hx

theorem clock_unit (n : ℕ) [NeZero n] : clock n ∈ Matrix.unitaryGroup (ZMod n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  unfold clock
  rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_one]
  congr 1
  funext j
  simp only [Pi.star_apply, star_pow, ← mul_pow, om_star, one_pow]

theorem u_r {n : ℕ} [NeZero n] {U : Matrix (ZMod n) (ZMod n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (ZMod n) ℂ) : U * Uᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.1 hU

theorem u_l {n : ℕ} [NeZero n] {U : Matrix (ZMod n) (ZMod n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (ZMod n) ℂ) : Uᴴ * U = 1 :=
  Matrix.mem_unitaryGroup_iff'.1 hU

theorem u_r' {n : ℕ} [NeZero n] {U : Matrix (ZMod n) (ZMod n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (ZMod n) ℂ) (M : Matrix (ZMod n) (ZMod n) ℂ) :
    U * (Uᴴ * M) = M := by
  rw [← mul_assoc, u_r hU, one_mul]

theorem u_l' {n : ℕ} [NeZero n] {U : Matrix (ZMod n) (ZMod n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (ZMod n) ℂ) (M : Matrix (ZMod n) (ZMod n) ℂ) :
    Uᴴ * (U * M) = M := by
  rw [← mul_assoc, u_l hU, one_mul]

theorem u_star {n : ℕ} [NeZero n] {U : Matrix (ZMod n) (ZMod n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (ZMod n) ℂ) : Uᴴ ∈ Matrix.unitaryGroup (ZMod n) ℂ :=
  Unitary.star_mem hU

theorem phi_iff {n : ℕ} [NeZero n] {U₁ U₂ : Matrix (ZMod n) (ZMod n) ℂ}
    (h1 : U₁ ∈ Matrix.unitaryGroup (ZMod n) ℂ) (h2 : U₂ ∈ Matrix.unitaryGroup (ZMod n) ℂ)
    (P : Matrix (ZMod n) (ZMod n) ℂ) :
    phi U₁ U₂ P = 0 ↔ P * (U₁ * U₂ᴴ) = -((U₁ * U₂ᴴ) * P) := by
  constructor
  · intro h
    have e : P * (U₁ * U₂ᴴ) + (U₁ * U₂ᴴ) * P = U₁ * phi U₁ U₂ P * U₂ᴴ := by
      unfold phi
      simp only [mul_add, add_mul, mul_assoc, u_r' h1, u_r h2, mul_one]
    rw [h, mul_zero, zero_mul] at e
    exact eq_neg_of_add_eq_zero_left e
  · intro h
    have e : phi U₁ U₂ P = U₁ᴴ * (P * (U₁ * U₂ᴴ) + (U₁ * U₂ᴴ) * P) * U₂ := by
      unfold phi
      simp only [mul_add, add_mul, mul_assoc, u_l' h1, u_l h2, mul_one]
    rw [e, h, neg_add_cancel, mul_zero, zero_mul]

theorem W_ne {n : ℕ} [NeZero n] {U₁ U₂ : Matrix (ZMod n) (ZMod n) ℂ}
    (h1 : U₁ ∈ Matrix.unitaryGroup (ZMod n) ℂ) (h2 : U₂ ∈ Matrix.unitaryGroup (ZMod n) ℂ) :
    U₁ * U₂ᴴ ≠ 0 := by
  intro h
  have e : U₁ = (U₁ * U₂ᴴ) * U₂ := by rw [mul_assoc, u_l h2, mul_one]
  rw [h, zero_mul] at e
  have e2 := u_r h1
  rw [e, zero_mul] at e2
  exact zero_ne_one e2

theorem self_neg_zero {n : ℕ} [NeZero n] (M : Matrix (ZMod n) (ZMod n) ℂ) (h : M = -M) : M = 0 := by
  have e : (2 : ℂ) • M = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h]
    rw [neg_add_cancel]
  exact (smul_eq_zero.1 e).resolve_left two_ne_zero

theorem anti_pow {n : ℕ} [NeZero n] (P W : Matrix (ZMod n) (ZMod n) ℂ) (h : P * W = -(W * P))
    (k : ℕ) : P ^ k * W = ((-1 : ℂ) ^ k) • (W * P ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc P ^ (k + 1) * W = P ^ k * (P * W) := by rw [pow_succ, mul_assoc]
      _ = -((P ^ k * W) * P) := by rw [h, mul_neg, mul_assoc]
      _ = -((((-1 : ℂ) ^ k) • (W * P ^ k)) * P) := by rw [ih]
      _ = ((-1 : ℂ) ^ (k + 1)) • (W * P ^ (k + 1)) := by
        rw [Matrix.smul_mul, mul_assoc, ← pow_succ, pow_succ (-1 : ℂ) k, mul_neg, mul_one, neg_smul]

theorem pauli_mul (n : ℕ) [NeZero n] (a b r s : ℕ) :
    pauli n a b * pauli n r s =
      (omega n ^ (r * b)) • (shift n ^ (a + r) * clock n ^ (b + s)) := by
  calc pauli n a b * pauli n r s
      = shift n ^ a * (clock n ^ b * shift n ^ r) * clock n ^ s := by
        simp only [pauli, mul_assoc]
    _ = shift n ^ a * ((omega n ^ (r * b)) • (shift n ^ r * clock n ^ b)) * clock n ^ s := by
        rw [comm_rel]
    _ = (omega n ^ (r * b)) • (shift n ^ (a + r) * clock n ^ (b + s)) := by
        simp only [Matrix.mul_smul, Matrix.smul_mul, pow_add, mul_assoc]

theorem pauli_anti (n : ℕ) [NeZero n] (a b r s : ℕ)
    (h : 2 * ((a : ℤ) * s - (b : ℤ) * r) ≡ (n : ℤ) [ZMOD 2 * n]) :
    pauli n r s * pauli n a b = -(pauli n a b * pauli n r s) := by
  have e := om_half n _ h
  rw [zpow_sub₀ (om_ne n), div_eq_iff (zpow_ne_zero _ (om_ne n))] at e
  have e1 : omega n ^ ((a : ℤ) * (s : ℤ)) = omega n ^ (a * s) := by
    rw [← Nat.cast_mul, zpow_natCast]
  have e2 : omega n ^ ((b : ℤ) * (r : ℤ)) = omega n ^ (b * r) := by
    rw [← Nat.cast_mul, zpow_natCast]
  rw [e1, e2] at e
  rw [pauli_mul n r s a b, pauli_mul n a b r s, e, neg_one_mul, neg_smul, add_comm r a,
    add_comm s b, mul_comm b r]

theorem pauli_pow (n : ℕ) [NeZero n] (a b : ℕ) (k : ℕ) :
    ∃ c : ℂ, c ≠ 0 ∧ pauli n a b ^ k = c • (shift n ^ (a * k) * clock n ^ (b * k)) := by
  induction k with
  | zero => exact ⟨1, one_ne_zero, by simp⟩
  | succ k ih =>
    obtain ⟨c, hc, h⟩ := ih
    refine ⟨c * omega n ^ (a * (b * k)), mul_ne_zero hc (pow_ne_zero _ (om_ne n)), ?_⟩
    have e : shift n ^ (a * k) * clock n ^ (b * k) = pauli n (a * k) (b * k) := rfl
    rw [pow_succ, h, e, Matrix.smul_mul, pauli_mul, smul_smul, mul_add_one, mul_add_one]

theorem pauli_K (n : ℕ) [NeZero n] (a b : ℕ) :
    ∃ c : ℂ, c ≠ 0 ∧ pauli n a b ^ (n / Nat.gcd (Nat.gcd a b) n) =
      c • (1 : Matrix (ZMod n) (ZMod n) ℂ) := by
  obtain ⟨c, hc, h⟩ := pauli_pow n a b (n / Nat.gcd (Nat.gcd a b) n)
  refine ⟨c, hc, ?_⟩
  have hgn : Nat.gcd (Nat.gcd a b) n * (n / Nat.gcd (Nat.gcd a b) n) = n :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  obtain ⟨a', ha'⟩ : Nat.gcd (Nat.gcd a b) n ∣ a :=
    Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
  obtain ⟨b', hb'⟩ : Nat.gcd (Nat.gcd a b) n ∣ b :=
    Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  rw [h]
  generalize Nat.gcd (Nat.gcd a b) n = g at *
  generalize n / g = K at *
  have ea : a * K = n * a' := by
    calc a * K = (g * a') * K := by rw [← ha']
      _ = (g * K) * a' := by ring
      _ = n * a' := by rw [hgn]
  have eb : b * K = n * b' := by
    calc b * K = (g * b') * K := by rw [← hb']
      _ = (g * K) * b' := by ring
      _ = n * b' := by rw [hgn]
  rw [ea, eb, pow_mul, pow_mul, shift_pow_n, clock_pow_n, one_pow, one_pow, mul_one]

theorem even_of_anti (n : ℕ) [NeZero n] (a b : ℕ) (W : Matrix (ZMod n) (ZMod n) ℂ) (hW : W ≠ 0)
    (h : pauli n a b * W = -(W * pauli n a b)) : Even (n / Nat.gcd (Nat.gcd a b) n) := by
  obtain ⟨c, hc, hP⟩ := pauli_K n a b
  have h2 := anti_pow (pauli n a b) W h (n / Nat.gcd (Nat.gcd a b) n)
  rw [hP] at h2
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  rw [hodd.neg_one_pow] at h2
  simp only [Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, neg_smul, one_smul] at h2
  have h3 := self_neg_zero _ h2
  exact hW ((smul_eq_zero.1 h3).resolve_left hc)

theorem exists_rs (n a b : ℕ) (hn : 0 < n) (hK : Even (n / Nat.gcd (Nat.gcd a b) n)) :
    ∃ r s : ℕ, 2 * ((a : ℤ) * s - (b : ℤ) * r) ≡ (n : ℤ) [ZMOD 2 * n] := by
  obtain ⟨K', hK'⟩ := hK
  have hgn : Nat.gcd (Nat.gcd a b) n * (n / Nat.gcd (Nat.gcd a b) n) = n :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  rw [hK'] at hgn
  obtain ⟨u₁, v₁, h1⟩ : ∃ u v : ℤ, (Nat.gcd a b : ℤ) = a * u + b * v :=
    ⟨_, _, Nat.gcd_eq_gcd_ab a b⟩
  obtain ⟨u₂, v₂, h2⟩ : ∃ u v : ℤ, (Nat.gcd (Nat.gcd a b) n : ℤ) = (Nat.gcd a b : ℤ) * u + n * v :=
    ⟨_, _, Nat.gcd_eq_gcd_ab (Nat.gcd a b) n⟩
  have hnz : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  have hK2 : (n : ℤ) = (Nat.gcd (Nat.gcd a b) n : ℤ) * ((K' : ℤ) + K') := by
    exact_mod_cast hgn.symm
  obtain ⟨s, hs⟩ : ∃ s : ℕ, (s : ℤ) = (K' : ℤ) * u₁ * u₂ - n * (((K' : ℤ) * u₁ * u₂) / n) :=
    ⟨(((K' : ℤ) * u₁ * u₂) % n).toNat, by
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hnz), Int.emod_def]⟩
  obtain ⟨r, hr⟩ : ∃ r : ℕ, (r : ℤ) = -((K' : ℤ) * v₁ * u₂) - n * ((-((K' : ℤ) * v₁ * u₂)) / n) :=
    ⟨((-((K' : ℤ) * v₁ * u₂)) % n).toNat, by
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hnz), Int.emod_def]⟩
  refine ⟨r, s, ?_⟩
  rw [Int.modEq_iff_dvd]
  refine ⟨(K' : ℤ) * v₂ + a * (((K' : ℤ) * u₁ * u₂) / n) - b * ((-((K' : ℤ) * v₁ * u₂)) / n), ?_⟩
  rw [hs, hr]
  linear_combination (2 * (K' : ℤ) * u₂) * h1 + (2 * (K' : ℤ)) * h2 + hK2

theorem conj_lemma {n : ℕ} [NeZero n] (P W Q : Matrix (ZMod n) (ZMod n) ℂ)
    (hQu : Q ∈ Matrix.unitaryGroup (ZMod n) ℂ) (hW : P * W = -(W * P)) (hQ : Q * P = -(P * Q)) :
    (W * Qᴴ) * P = P * (W * Qᴴ) := by
  have e1 : Qᴴ * P = -(P * Qᴴ) := by
    have t : Qᴴ * (Q * P) * Qᴴ = Qᴴ * (-(P * Q)) * Qᴴ := by rw [hQ]
    simp only [mul_assoc, u_l' hQu, mul_neg, neg_mul, u_r hQu, mul_one] at t
    rw [t, neg_neg]
  calc W * Qᴴ * P = W * (Qᴴ * P) := mul_assoc _ _ _
    _ = -(W * P) * Qᴴ := by rw [e1, mul_neg, neg_mul, mul_assoc]
    _ = P * W * Qᴴ := by rw [← hW]
    _ = P * (W * Qᴴ) := mul_assoc _ _ _

theorem core_iff (n : ℕ) [NeZero n] (a b : ℕ) (U₁ U₂ : Matrix (ZMod n) (ZMod n) ℂ)
    (h1 : U₁ ∈ Matrix.unitaryGroup (ZMod n) ℂ) (h2 : U₂ ∈ Matrix.unitaryGroup (ZMod n) ℂ) :
    phi U₁ U₂ (pauli n a b) = 0 ↔
      ∃ r s : ℕ, 2 * ((a : ℤ) * s - (b : ℤ) * r) ≡ (n : ℤ) [ZMOD 2 * n] ∧
        ∃ C ∈ Matrix.unitaryGroup (ZMod n) ℂ, C * pauli n a b = pauli n a b * C ∧
          U₁ = C * pauli n r s * U₂ := by
  rw [phi_iff h1 h2]
  constructor
  · intro hW
    have hK := even_of_anti n a b _ (W_ne h1 h2) hW
    obtain ⟨r, s, hrs⟩ := exists_rs n a b (Nat.pos_of_ne_zero (NeZero.ne n)) hK
    have hQ := pauli_anti n a b r s hrs
    have hQu : pauli n r s ∈ Matrix.unitaryGroup (ZMod n) ℂ :=
      mul_mem (pow_mem (shift_unit n) r) (pow_mem (clock_unit n) s)
    refine ⟨r, s, hrs, U₁ * U₂ᴴ * (pauli n r s)ᴴ, ?_, ?_, ?_⟩
    · exact mul_mem (mul_mem h1 (u_star h2)) (u_star hQu)
    · exact conj_lemma _ _ _ hQu hW hQ
    · simp only [mul_assoc, u_l' hQu, u_l h2, mul_one]
  · rintro ⟨r, s, hrs, C, hC, hCP, hU⟩
    have hQ := pauli_anti n a b r s hrs
    have eW : U₁ * U₂ᴴ = C * pauli n r s := by
      rw [hU]
      simp only [mul_assoc, u_r h2, mul_one]
    rw [eW]
    calc pauli n a b * (C * pauli n r s) = (pauli n a b * C) * pauli n r s := (mul_assoc _ _ _).symm
      _ = C * pauli n a b * pauli n r s := by rw [hCP]
      _ = C * (pauli n a b * pauli n r s) := mul_assoc _ _ _
      _ = -(C * (pauli n r s * pauli n a b)) := by rw [hQ, mul_neg, neg_neg]
      _ = -(C * pauli n r s * pauli n a b) := by rw [mul_assoc]

theorem even_iff (n : ℕ) [NeZero n] (a b : ℕ) :
    (∃ U₁ ∈ Matrix.unitaryGroup (ZMod n) ℂ, ∃ U₂ ∈ Matrix.unitaryGroup (ZMod n) ℂ,
      phi U₁ U₂ (pauli n a b) = 0) ↔ Even (n / Nat.gcd (Nat.gcd a b) n) := by
  constructor
  · rintro ⟨U₁, h1, U₂, h2, h⟩
    exact even_of_anti n a b _ (W_ne h1 h2) ((phi_iff h1 h2 _).1 h)
  · intro hK
    obtain ⟨r, s, hrs⟩ := exists_rs n a b (Nat.pos_of_ne_zero (NeZero.ne n)) hK
    have hQu : pauli n r s ∈ Matrix.unitaryGroup (ZMod n) ℂ :=
      mul_mem (pow_mem (shift_unit n) r) (pow_mem (clock_unit n) s)
    refine ⟨pauli n r s, hQu, 1, one_mem _, ?_⟩
    exact (core_iff n a b _ _ hQu (one_mem _)).2
      ⟨r, s, hrs, 1, one_mem _, by rw [one_mul, mul_one], by rw [one_mul, mul_one]⟩

theorem anti_XZ {n : ℕ} [NeZero n] (X Z W : Matrix (ZMod n) (ZMod n) ℂ) (hX : X * W = -(W * X))
    (hZ : Z * W = -(W * Z)) : X * Z * W = W * (X * Z) := by
  calc X * Z * W = X * (Z * W) := mul_assoc _ _ _
    _ = -(X * W * Z) := by rw [hZ, mul_neg, mul_assoc]
    _ = W * X * Z := by rw [hX, neg_mul, neg_neg]
    _ = W * (X * Z) := mul_assoc _ _ _

theorem part1 (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    ¬ ∃ U₁ ∈ Matrix.unitaryGroup (ZMod n) ℂ, ∃ U₂ ∈ Matrix.unitaryGroup (ZMod n) ℂ,
      ∀ a b : Fin n, ¬ ((a : ℕ) = 0 ∧ (b : ℕ) = 0) → phi U₁ U₂ (pauli n a b) = 0 := by
  rintro ⟨U₁, h1, U₂, h2, h⟩
  have hX : phi U₁ U₂ (pauli n 1 0) = 0 := h ⟨1, by omega⟩ ⟨0, by omega⟩ (by simp)
  have hZ : phi U₁ U₂ (pauli n 0 1) = 0 := h ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)
  have hXZ : phi U₁ U₂ (pauli n 1 1) = 0 := h ⟨1, by omega⟩ ⟨1, by omega⟩ (by simp)
  rw [phi_iff h1 h2] at hX hZ hXZ
  have eX : pauli n 1 0 = shift n := by simp [pauli]
  have eZ : pauli n 0 1 = clock n := by simp [pauli]
  have eXZ : pauli n 1 1 = shift n * clock n := by simp [pauli]
  rw [eX] at hX
  rw [eZ] at hZ
  rw [eXZ, anti_XZ _ _ _ hX hZ] at hXZ
  have h0 := self_neg_zero _ hXZ
  have hu : shift n * clock n ∈ Matrix.unitaryGroup (ZMod n) ℂ :=
    mul_mem (shift_unit n) (clock_unit n)
  apply W_ne h1 h2
  have t : U₁ * U₂ᴴ = U₁ * U₂ᴴ * (shift n * clock n) * (shift n * clock n)ᴴ := by
    rw [mul_assoc (U₁ * U₂ᴴ), u_r hu, mul_one]
  rw [t, h0, zero_mul]

theorem main' : 
    ∀ (n : ℕ) [NeZero n], 2 ≤ n →
    (¬ ∃ U₁ ∈ unitaryGroup (ZMod n) ℂ, ∃ U₂ ∈ unitaryGroup (ZMod n) ℂ,
      ∀ a b : Fin n, ¬ ((a : ℕ) = 0 ∧ (b : ℕ) = 0) → phi U₁ U₂ (pauli n a b) = 0) ∧
    (∀ a b : Fin n, ¬ ((a : ℕ) = 0 ∧ (b : ℕ) = 0) →
      ((∃ U₁ ∈ unitaryGroup (ZMod n) ℂ, ∃ U₂ ∈ unitaryGroup (ZMod n) ℂ,
          phi U₁ U₂ (pauli n a b) = 0) ↔
        Even (n / Nat.gcd (Nat.gcd a b) n))) ∧
    (∀ a b : Fin n, ¬ ((a : ℕ) = 0 ∧ (b : ℕ) = 0) →
      ∀ U₁ ∈ unitaryGroup (ZMod n) ℂ, ∀ U₂ ∈ unitaryGroup (ZMod n) ℂ,
        (phi U₁ U₂ (pauli n a b) = 0 ↔
          ∃ r s : ℕ, 2 * ((a : ℤ) * s - (b : ℤ) * r) ≡ n [ZMOD 2 * n] ∧
            ∃ C ∈ unitaryGroup (ZMod n) ℂ, C * pauli n a b = pauli n a b * C ∧
              U₁ = C * pauli n r s * U₂))
    := by
  intro n _ hn
  refine ⟨part1 n hn, ?_, ?_⟩
  · intro a b _
    exact even_iff n a b
  · intro a b _ U₁ h1 U₂ h2
    exact core_iff n a b U₁ U₂ h1 h2

end OMA.MO469818C2

theorem OMA.solution : type_of% @OMA.S_mo_469818_c2.main := by
  exact OMA.MO469818C2.main'
