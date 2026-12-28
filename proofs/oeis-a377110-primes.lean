import OMAStatements.S_oeis_a377110_primes
import Mathlib

namespace OMA.OEISA377110PRIMES

open OMA.S_oeis_a377110_primes

open OMA.S_oeis_a377110_primes

noncomputable def sg (p : ℕ) (n : ℕ) : ZMod p × ZMod p × ZMod p × ZMod p :=
  (((coords n).1 : ZMod p), ((coords n).2.1 : ZMod p), ((coords n).2.2.1 : ZMod p),
    ((coords n).2.2.2 : ZMod p))

def stepF (p : ℕ) (c : ZMod p × ZMod p × ZMod p × ZMod p) : ZMod p × ZMod p × ZMod p × ZMod p :=
  (2 * c.1 + 2 * c.2.1 + 3 * c.2.2.1, c.1 + 2 * c.2.1 + 3 * c.2.2.2,
    c.1 + 2 * c.2.2.1 + 2 * c.2.2.2, c.2.1 + c.2.2.1 + 2 * c.2.2.2)

theorem sg_succ (p n : ℕ) : sg p (n + 1) = stepF p (sg p n) := by
  simp [sg, stepF, coords]

theorem stepF_inj (p : ℕ) (hp : p.Prime) (h23 : p ≠ 23) : Function.Injective (stepF p) := by
  have : Fact p.Prime := ⟨hp⟩
  have h23' : (23 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((23 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact h23 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h')
  rintro ⟨x, y, z, w⟩ ⟨x', y', z', w'⟩ h
  simp only [stepF, Prod.mk.injEq] at h
  obtain ⟨e1, e2, e3, e4⟩ := h
  have hx : (23 : ZMod p) * (x - x') = 0 := by
    linear_combination 2 * e1 + 10 * e2 + 9 * e3 - 24 * e4
  have hy : (23 : ZMod p) * (y - y') = 0 := by
    linear_combination 5 * e1 + 2 * e2 - 12 * e3 + 9 * e4
  have hz : (23 : ZMod p) * (z - z') = 0 := by
    linear_combination 3 * e1 - 8 * e2 + 2 * e3 + 10 * e4
  have hw : (23 : ZMod p) * (w - w') = 0 := by
    linear_combination -4 * e1 + 3 * e2 + 5 * e3 + 2 * e4
  have fx := sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left h23')
  have fy := sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left h23')
  have fz := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left h23')
  have fw := sub_eq_zero.mp ((mul_eq_zero.mp hw).resolve_left h23')
  rw [fx, fy, fz, fw]

theorem c23 : coords 23 = (5784397706237854, 4090186754982235, 3339623572751061, 2361470423992852)
    ∧ coords 1 = (2, 1, 1, 0) ∧ coords 3 = (38, 23, 21, 12) := by
  have h0 : coords 0 = (1, 0, 0, 0) := rfl
  have h1 : coords 1 = (2, 1, 1, 0) := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, coords, h0]; norm_num
  have h2 : coords 2 = (9, 4, 4, 2) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, coords, h1]; norm_num
  have h3 : coords 3 = (38, 23, 21, 12) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, coords, h2]; norm_num
  have h4 : coords 4 = (185, 120, 104, 68) := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, coords, h3]; norm_num
  have h5 : coords 5 = (922, 629, 529, 360) := by
    rw [show (5 : ℕ) = 4 + 1 from rfl, coords, h4]; norm_num
  have h6 : coords 6 = (4689, 3260, 2700, 1878) := by
    rw [show (6 : ℕ) = 5 + 1 from rfl, coords, h5]; norm_num
  have h7 : coords 7 = (23998, 16843, 13845, 9716) := by
    rw [show (7 : ℕ) = 6 + 1 from rfl, coords, h6]; norm_num
  have h8 : coords 8 = (123217, 86832, 71120, 50120) := by
    rw [show (8 : ℕ) = 7 + 1 from rfl, coords, h7]; norm_num
  have h9 : coords 9 = (633458, 447241, 365697, 258192) := by
    rw [show (9 : ℕ) = 8 + 1 from rfl, coords, h8]; norm_num
  have h10 : coords 10 = (3258489, 2302516, 1881236, 1329322) := by
    rw [show (10 : ℕ) = 9 + 1 from rfl, coords, h9]; norm_num
  have h11 : coords 11 = (16765718, 11851487, 9679605, 6842396) := by
    rw [show (11 : ℕ) = 10 + 1 from rfl, coords, h10]; norm_num
  have h12 : coords 12 = (86273225, 60995880, 49809720, 35215884) := by
    rw [show (12 : ℕ) = 11 + 1 from rfl, coords, h11]; norm_num
  have h13 : coords 13 = (443967370, 313912637, 256324433, 181237368) := by
    rw [show (13 : ℕ) = 12 + 1 from rfl, coords, h12]; norm_num
  have h14 : coords 14 = (2284733313, 1615504748, 1319090972, 932711806) := by
    rw [show (14 : ℕ) = 13 + 1 from rfl, coords, h13]; norm_num
  have h15 : coords 15 = (11757749038, 8313878227, 6788338869, 4800019332) := by
    rw [show (15 : ℕ) = 14 + 1 from rfl, coords, h14]; norm_num
  have h16 : coords 16 = (60508271137, 42785563488, 34934465440, 24702255760) := by
    rw [show (16 : ℕ) = 15 + 1 from rfl, coords, h15]; norm_num
  have h17 : coords 17 = (311391065570, 220186165393, 179781713537, 127124540448) := by
    rw [show (17 : ℕ) = 16 + 1 from rfl, coords, h16]; norm_num
  have h18 : coords 18 = (1602499602537, 1133137017700, 925203573540, 654216959826) := by
    rw [show (18 : ℕ) = 17 + 1 from rfl, coords, h17]; norm_num
  have h19 : coords 19 = (8246883961094, 5831424517415, 4761340669269, 3366774510892) := by
    rw [show (19 : ℕ) = 18 + 1 from rfl, coords, h18]; norm_num
  have h20 : coords 20 = (42440638964825, 30010056528600, 24503114321416, 17326314208468) := by
    rw [show (20 : ℕ) = 19 + 1 from rfl, coords, h19]; norm_num
  have h21 : coords 21 = (218410733951098, 154439694647429, 126099496024593, 89165799266952) := by
    rw [show (21 : ℕ) = 20 + 1 from rfl, coords, h20]; norm_num
  have h22 : coords 22 = (1123999345270833, 794787521046812, 648941324534188, 458870789205926) := by
    rw [show (22 : ℕ) = 21 + 1 from rfl, coords, h21]; norm_num
  have h23 : coords 23 = (5784397706237854, 4090186754982235, 3339623572751061, 2361470423992852) := by
    rw [show (23 : ℕ) = 22 + 1 from rfl, coords, h22]; norm_num
  exact ⟨h23, h1, h3⟩

theorem gen (P : ℕ → Prop) (N0 T n0 : ℕ) (hT : 0 < T)
    (hper : ∀ n, N0 ≤ n → (P (n + T) ↔ P n)) (hn0 : N0 ≤ n0) (h0 : P n0) :
    {n : ℕ | P n}.Infinite ∧ ∃ N L : ℕ, 0 < L ∧ ∀ i : ℕ, N ≤ i →
      Nat.nth P (i + L + 1) - Nat.nth P (i + L) = Nat.nth P (i + 1) - Nat.nth P i := by
  classical
  have hk : ∀ k : ℕ, P (n0 + k * T) := by
    intro k
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      have e : n0 + (k + 1) * T = (n0 + k * T) + T := by ring
      rw [e]
      exact (hper _ (le_trans hn0 (Nat.le_add_right _ _))).mpr ih
  have hinf : {n : ℕ | P n}.Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => n0 + k * T) ?_ hk
    intro k1 k2 h
    have h' : n0 + k1 * T = n0 + k2 * T := h
    exact Nat.eq_of_mul_eq_mul_right hT (by omega)
  refine ⟨hinf, ?_⟩
  obtain ⟨c, hc⟩ : ∃ c, Nat.count P (N0 + T) = Nat.count P N0 + c :=
    ⟨Nat.count P (N0 + T) - Nat.count P N0, by
      have := Nat.count_monotone P (Nat.le_add_right N0 T)
      omega⟩
  have hcount : ∀ n, N0 ≤ n → Nat.count P (n + T) = Nat.count P n + c := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact hc
    | succ n hn ih =>
      have e : n + 1 + T = (n + T) + 1 := by omega
      have hite : (if P (n + T) then 1 else 0 : ℕ) = if P n then 1 else 0 :=
        if_congr (hper n hn) rfl rfl
      rw [e, Nat.count_succ, Nat.count_succ, ih, hite]
      ring
  have hcpos : 0 < c := by
    have h1 := hcount n0 hn0
    have h2 : Nat.count P (n0 + 1) ≤ Nat.count P (n0 + T) :=
      Nat.count_monotone P (by omega)
    rw [Nat.count_succ, if_pos h0] at h2
    omega
  have hnth : ∀ i, Nat.count P N0 ≤ i → Nat.nth P (i + c) = Nat.nth P i + T := by
    intro i hi
    have hPn : P (Nat.nth P i) := Nat.nth_mem_of_infinite hinf i
    have hcn : Nat.count P (Nat.nth P i) = i := Nat.count_nth_of_infinite hinf i
    have hge : N0 ≤ Nat.nth P i := by
      by_contra hlt
      have h2 : Nat.count P (Nat.nth P i + 1) ≤ Nat.count P N0 :=
        Nat.count_monotone P (by omega)
      rw [Nat.count_succ, if_pos hPn] at h2
      omega
    have h3 := hcount _ hge
    rw [hcn] at h3
    have h4 := Nat.nth_count ((hper _ hge).mpr hPn)
    rw [h3] at h4
    exact h4
  refine ⟨Nat.count P N0, c, hcpos, ?_⟩
  intro i hi
  have e1 : i + c + 1 = (i + 1) + c := by omega
  rw [e1, hnth (i + 1) (by omega), hnth i hi]
  omega

theorem main' : 
    ∀ p : ℕ, p.Prime →
      {n : ℕ | (p : ℤ) ∣ a n}.Infinite ∧
        ∃ N L : ℕ, 0 < L ∧ ∀ i : ℕ, N ≤ i →
          Nat.nth (fun n => (p : ℤ) ∣ a n) (i + L + 1) - Nat.nth (fun n => (p : ℤ) ∣ a n) (i + L) =
            Nat.nth (fun n => (p : ℤ) ∣ a n) (i + 1) - Nat.nth (fun n => (p : ℤ) ∣ a n) i
    := by
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hP : ∀ n, ((p : ℤ) ∣ a n) ↔ (sg p n).2.1 = 0 := by
    intro n
    show _ ↔ (((coords n).2.1 : ℤ) : ZMod p) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    rfl
  by_cases h23 : p = 23
  · subst h23
    obtain ⟨k23, k1, k3⟩ := c23
    have hbase : sg 23 (1 + 22) = sg 23 1 := by
      show sg 23 23 = sg 23 1
      simp only [sg, k23, k1]
      decide
    have hper : ∀ n, 1 ≤ n → sg 23 (n + 22) = sg 23 n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact hbase
      | succ n hn ih =>
        have e : n + 1 + 22 = (n + 22) + 1 := by omega
        rw [e, sg_succ 23 (n + 22), ih, sg_succ 23 n]
    refine gen _ 1 22 3 (by norm_num) ?_ (by norm_num) ?_
    · intro n hn
      rw [hP, hP, hper n hn]
    · show ((23 : ℕ) : ℤ) ∣ (coords 3).2.1
      rw [k3]
      norm_num
  · obtain ⟨x, y, hxy, hσ⟩ := Finite.exists_ne_map_eq_of_infinite (sg p)
    wlog hlt : x < y generalizing x y with H
    · exact H y x hxy.symm hσ.symm (by omega)
    obtain ⟨T, rfl⟩ : ∃ T, y = x + T := ⟨y - x, by omega⟩
    have hT : 0 < T := by omega
    have hinj := stepF_inj p hp h23
    have hdown : ∀ d, d ≤ x → sg p (x - d + T) = sg p (x - d) := by
      intro d
      induction d with
      | zero => intro _; exact hσ.symm
      | succ d ih =>
        intro hd
        have ih' := ih (by omega)
        have e1 : x - d = (x - (d + 1)) + 1 := by omega
        have e2 : x - d + T = (x - (d + 1) + T) + 1 := by omega
        rw [e2, e1, sg_succ, sg_succ] at ih'
        exact hinj ih'
    have h0T : sg p (0 + T) = sg p 0 := by
      have := hdown x (le_refl x)
      simpa using this
    have hall : ∀ n, sg p (n + T) = sg p n := by
      intro n
      induction n with
      | zero => exact h0T
      | succ n ih =>
        have e : n + 1 + T = (n + T) + 1 := by omega
        rw [e, sg_succ p (n + T), ih, sg_succ p n]
    refine gen _ 0 T 0 hT ?_ (le_refl 0) ?_
    · intro n _
      rw [hP, hP, hall n]
    · rw [hP]
      simp [sg, coords]

end OMA.OEISA377110PRIMES

theorem OMA.solution : type_of% @OMA.S_oeis_a377110_primes.main := by
  exact OMA.OEISA377110PRIMES.main'
