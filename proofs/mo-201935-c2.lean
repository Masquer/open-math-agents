import OMAStatements.S_mo_201935_c2
import Mathlib

namespace OMA.MO201935C2

open OMA.S_mo_201935_c2

open OMA.S_mo_201935_c2

theorem newton (N x k : ℤ) (hk : N = 2 * k + 1) (h : N ∣ x ^ 2 - 2) :
    ∃ y : ℤ, N ^ 2 ∣ y ^ 2 - 2 := by
  obtain ⟨e, he⟩ := h
  subst hk
  refine ⟨x * (6 - x ^ 2) * (-(k ^ 2 + k)),
    (k ^ 2 + k) ^ 2 * e ^ 2 * (x ^ 2 - 8) - 2 * (4 * (-(k ^ 2 + k)) + 1), ?_⟩
  linear_combination ((k ^ 2 + k) ^ 2 * (x ^ 2 - 8) * (x ^ 2 - 2 + (2 * k + 1) * e)) * he

theorem base (p : ℕ) (hp : p.Prime) (h8 : p % 8 = 1) : ∃ x : ℤ, (p : ℤ) ∣ x ^ 2 - 2 := by
  have := Fact.mk hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    omega
  obtain ⟨r, hr⟩ := (ZMod.exists_sq_eq_two_iff hp2).2 (Or.inl h8)
  refine ⟨(r.val : ℤ), ?_⟩
  have h1 : ((r.val : ℤ) : ZMod p) = r := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow, h1, Int.cast_ofNat, hr]
  ring

theorem two_sq : ∀ n : ℕ, 0 < n → (∀ p : ℕ, p.Prime → p ∣ n → p % 8 = 1) →
    ∃ x : ℤ, (n : ℤ) ∣ x ^ 2 - 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn hp
    rcases Nat.lt_or_ge n 2 with h2 | h2
    · have h1 : n = 1 := by omega
      subst h1
      exact ⟨0, by simp⟩
    · have hne : n ≠ 1 := by omega
      obtain ⟨p, hpr, m, hm⟩ : ∃ p : ℕ, p.Prime ∧ p ∣ n :=
        ⟨n.minFac, Nat.minFac_prime hne, Nat.minFac_dvd n⟩
      subst hm
      have hp8 : p % 8 = 1 := hp p hpr (dvd_mul_right p m)
      have hmpos : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
      have hmlt : m < p * m := lt_mul_of_one_lt_left hmpos hpr.one_lt
      have hpm : ∀ q : ℕ, q.Prime → q ∣ m → q % 8 = 1 :=
        fun q hq hqm => hp q hq (Dvd.dvd.mul_left hqm p)
      obtain ⟨x, hx⟩ := ih m hmlt hmpos hpm
      by_cases hdiv : p ∣ m
      · have h2m : ¬ 2 ∣ m := fun h => by
          have := hpm 2 Nat.prime_two h
          omega
        obtain ⟨k, hk⟩ : ∃ k : ℤ, (m : ℤ) = 2 * k + 1 := ⟨((m / 2 : ℕ) : ℤ), by omega⟩
        obtain ⟨y, hy⟩ := newton (m : ℤ) x k hk hx
        obtain ⟨t, ht⟩ := hdiv
        refine ⟨y, dvd_trans ⟨(t : ℤ), ?_⟩ hy⟩
        rw [ht]
        push_cast
        ring
      · have hcop : IsCoprime (p : ℤ) (m : ℤ) :=
          Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hpr).2 hdiv)
        obtain ⟨x1, e1, he1⟩ := base p hpr hp8
        obtain ⟨e, he⟩ := hx
        obtain ⟨u, v, huv⟩ := id hcop
        refine ⟨x1 * (v * m) + x * (u * p), ?_⟩
        rw [Nat.cast_mul]
        apply IsCoprime.mul_dvd hcop
        · exact ⟨u * (x - x1) * (x1 * (v * m) + x * (u * p) + x1) + e1, by
            linear_combination (x1 * (x1 * (v * m) + x * (u * p) + x1)) * huv + he1⟩
        · exact ⟨v * (x1 - x) * (x1 * (v * m) + x * (u * p) + x) + e, by
            linear_combination (x * (x1 * (v * m) + x * (u * p) + x)) * huv + he⟩

theorem sq_mod_four (n : ℕ) : n ^ 2 % 4 = n % 2 := by
  have h4 : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  rw [Nat.pow_mod]
  interval_cases h : n % 4 <;> omega

theorem prim_odd (a b c : ℕ) (h : a ^ 2 + b ^ 2 = c ^ 2) (hcop : Nat.Coprime a b) : ¬ 2 ∣ c := by
  intro h2
  have ka := sq_mod_four a
  have kb := sq_mod_four b
  have kc := sq_mod_four c
  have ha : a % 2 = 0 := by omega
  have hb : b % 2 = 0 := by omega
  have := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero ha) (Nat.dvd_of_mod_eq_zero hb)
  rw [Nat.Coprime.gcd_eq_one hcop] at this
  omega

theorem main' : 
    ∀ a b c : ℕ, 0 < c → a ^ 2 + b ^ 2 = c ^ 2 →
    (IsSquare ((a * b : ℕ) : ZMod (c ^ 2)) ↔
      ∀ p : ℕ, p.Prime → p ∣ c / Nat.gcd a b → p % 8 = 1)
    := by
  intro a b c hc habc
  have hgpos : 0 < Nat.gcd a b := by
    apply Nat.pos_of_ne_zero
    intro h0
    obtain ⟨ha0, hb0⟩ := Nat.gcd_eq_zero_iff.1 h0
    rw [ha0, hb0] at habc
    have h1 : c ^ 2 = 0 := by simpa using habc.symm
    have h2 : c = 0 := by simpa using h1
    omega
  have hcop : Nat.Coprime (a / Nat.gcd a b) (b / Nat.gcd a b) := Nat.coprime_div_gcd_div_gcd hgpos
  obtain ⟨a', ha⟩ := Nat.gcd_dvd_left a b
  obtain ⟨b', hb⟩ := Nat.gcd_dvd_right a b
  rw [Nat.div_eq_of_eq_mul_right hgpos ha, Nat.div_eq_of_eq_mul_right hgpos hb] at hcop
  have hgc : Nat.gcd a b ∣ c := by
    have h1 : (Nat.gcd a b) ^ 2 ∣ c ^ 2 := by
      rw [← habc]
      exact dvd_add (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left a b) 2)
        (pow_dvd_pow_of_dvd (Nat.gcd_dvd_right a b) 2)
    exact (Nat.pow_dvd_pow_iff (by norm_num)).1 h1
  obtain ⟨c', hc'⟩ := hgc
  generalize Nat.gcd a b = g at *
  subst ha hb hc'
  rw [Nat.mul_div_cancel_left c' hgpos]
  have hprim : a' ^ 2 + b' ^ 2 = c' ^ 2 := by
    have h1 : g ^ 2 * (a' ^ 2 + b' ^ 2) = g ^ 2 * c' ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow] at habc
      rw [mul_add]
      exact habc
    exact Nat.eq_of_mul_eq_mul_left (by positivity) h1
  have hc'pos : 0 < c' := Nat.pos_of_ne_zero (by rintro rfl; simp at hc)
  have hprimZ : (a' : ℤ) ^ 2 + (b' : ℤ) ^ 2 = (c' : ℤ) ^ 2 := by exact_mod_cast hprim
  have : NeZero ((g * c') ^ 2) := ⟨pow_ne_zero 2 (Nat.mul_ne_zero hgpos.ne' hc'pos.ne')⟩
  constructor
  · rintro ⟨r, hr⟩ p hp hpc
    obtain ⟨x, hxr⟩ : ∃ x : ℤ, (x : ZMod ((g * c') ^ 2)) = r :=
      ⟨(r.val : ℤ), by rw [Int.cast_natCast, ZMod.natCast_zmod_val]⟩
    have h1 : (((g * c') ^ 2 : ℕ) : ℤ) ∣ x ^ 2 - ((g * a' * (g * b') : ℕ) : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow, hxr, Int.cast_natCast, hr]
      ring
    obtain ⟨k, hk⟩ := h1
    push_cast at hk
    have h2 : (g : ℤ) ^ 2 ∣ x ^ 2 := ⟨(a' : ℤ) * b' + (c' : ℤ) ^ 2 * k, by linear_combination hk⟩
    obtain ⟨w, hw⟩ := (Int.pow_dvd_pow_iff (by norm_num)).1 h2
    have h4 : w ^ 2 = (a' : ℤ) * b' + (c' : ℤ) ^ 2 * k := by
      have hg0 : (g : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hgpos.ne')
      apply mul_left_cancel₀ hg0
      rw [hw] at hk
      linear_combination hk
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact prim_odd a' b' c' hprim hcop hpc
    have := Fact.mk hp
    have hpa : ¬ p ∣ a' := by
      intro h
      have hb2 : p ∣ b' ^ 2 :=
        (Nat.dvd_add_right (dvd_pow h two_ne_zero)).1 (hprim ▸ dvd_pow hpc two_ne_zero)
      have := Nat.dvd_gcd h (hp.dvd_of_dvd_pow hb2)
      rw [Nat.Coprime.gcd_eq_one hcop] at this
      exact hp.ne_one (Nat.dvd_one.1 this)
    have hc0 : (c' : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff c' p).2 hpc
    have hA : (a' : ZMod p) ≠ 0 := fun h => hpa ((ZMod.natCast_eq_zero_iff a' p).1 h)
    have hAB : (a' : ZMod p) ^ 2 + (b' : ZMod p) ^ 2 = 0 := by
      have h5 : ((a' ^ 2 + b' ^ 2 : ℕ) : ZMod p) = ((c' ^ 2 : ℕ) : ZMod p) := by rw [hprim]
      push_cast at h5
      rw [h5, hc0]
      ring
    have hB : (b' : ZMod p) ≠ 0 := by
      intro h
      rw [h] at hAB
      apply hA
      simpa using hAB
    have hW : (w : ZMod p) ^ 2 = (a' : ZMod p) * (b' : ZMod p) := by
      have h5 : ((w ^ 2 : ℤ) : ZMod p) = (((a' : ℤ) * b' + (c' : ℤ) ^ 2 * k : ℤ) : ZMod p) := by
        rw [h4]
      push_cast at h5
      rw [h5, hc0]
      ring
    have hWne : (w : ZMod p) ≠ 0 := by
      intro h
      rw [h] at hW
      have h6 : (a' : ZMod p) * (b' : ZMod p) = 0 := by simpa using hW.symm
      rcases mul_eq_zero.1 h6 with h7 | h7
      · exact hA h7
      · exact hB h7
    have hAinv : (a' : ZMod p) * (a' : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ hA
    have hWinv : (w : ZMod p) * (w : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ hWne
    have hneg : IsSquare (-1 : ZMod p) :=
      ⟨(b' : ZMod p) * (a' : ZMod p)⁻¹, by
        linear_combination (-((a' : ZMod p)⁻¹) ^ 2) * hAB
          + ((a' : ZMod p) * (a' : ZMod p)⁻¹ + 1) * hAinv⟩
    have htwo : IsSquare (2 : ZMod p) :=
      ⟨((a' : ZMod p) + (b' : ZMod p)) * (w : ZMod p)⁻¹, by
        linear_combination (-((w : ZMod p)⁻¹) ^ 2) * hAB + (2 * ((w : ZMod p)⁻¹) ^ 2) * hW
          - (2 * (1 + (w : ZMod p) * (w : ZMod p)⁻¹)) * hWinv⟩
    have h43 : p % 4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff.1 hneg
    have h87 := (ZMod.exists_sq_eq_two_iff hp2).1 htwo
    omega
  · intro hall
    have hodd : ¬ 2 ∣ c' := fun h => by
      have := hall 2 Nat.prime_two h
      omega
    obtain ⟨x, hx⟩ := two_sq c' hc'pos hall
    obtain ⟨kk, hk⟩ : ∃ kk : ℤ, (c' : ℤ) = 2 * kk + 1 := ⟨((c' / 2 : ℕ) : ℤ), by omega⟩
    obtain ⟨y, f, hf⟩ := newton (c' : ℤ) x kk hk hx
    obtain ⟨T, hT⟩ : ∃ T : ℤ,
        T = (g : ℤ) * (((a' : ℤ) + b') * y * (-(2 * kk ^ 2 + 2 * kk))) := ⟨_, rfl⟩
    have hdiv : (((g * c') ^ 2 : ℕ) : ℤ) ∣ T * T - ((g * a' * (g * b') : ℕ) : ℤ) := by
      rw [hT]
      refine ⟨y ^ 2 * (2 * kk ^ 2 + 2 * kk) ^ 2 + 2 * (a' : ℤ) * b' * f * (2 * kk ^ 2 + 2 * kk) ^ 2
        + (a' : ℤ) * b' * (2 * (2 * kk ^ 2 + 2 * kk) - 1), ?_⟩
      push_cast
      linear_combination ((g : ℤ) ^ 2 * y ^ 2 * (2 * kk ^ 2 + 2 * kk) ^ 2) * hprimZ
        + (2 * (g : ℤ) ^ 2 * a' * b' * (2 * kk ^ 2 + 2 * kk) ^ 2) * hf
        - ((g : ℤ) ^ 2 * a' * b' * (2 * (2 * kk ^ 2 + 2 * kk) - 1) * ((c' : ℤ) + 2 * kk + 1)) * hk
    refine ⟨(T : ZMod ((g * c') ^ 2)), ?_⟩
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hdiv
    rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, sub_eq_zero] at h0
    exact h0.symm

end OMA.MO201935C2

theorem OMA.solution : type_of% @OMA.S_mo_201935_c2.main := by
  exact OMA.MO201935C2.main'
