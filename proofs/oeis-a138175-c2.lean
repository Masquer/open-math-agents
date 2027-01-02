import OMAStatements.S_oeis_a138175_c2
import Mathlib

namespace OMA.OEISA138175C2

open OMA.S_oeis_a138175_c2

open OMA.S_oeis_a138175_c2

def a138_th1 {R : Type} [CommRing R] (x g v : R) : R := x * (2 * g ^ 2 * v)

def a138_th2 {R : Type} [CommRing R] (x t g v : R) : R :=
  x * (2 * g ^ 2 * v) + x ^ 2 * (8 * g ^ 3 * v ^ 2 + 12 * t * g ^ 2 * v ^ 3)

def a138_th3 {R : Type} [CommRing R] (x t g v : R) : R :=
  x * (2 * g ^ 2 * v) + 3 * x ^ 2 * (8 * g ^ 3 * v ^ 2 + 12 * t * g ^ 2 * v ^ 3) +
    x ^ 3 * (12 * g ^ 2 * v ^ 4 + 48 * g ^ 4 * v ^ 3 + 144 * t * g ^ 3 * v ^ 4 +
      216 * t ^ 2 * g ^ 2 * v ^ 5)

def a138_EE {R : Type} [CommRing R] (x g a b c : R) : R :=
  (1056 * a - 1524 * b + 468 * c) + x * (1352 * a + 320 * b - 1248 * c) +
    x ^ 2 * (54 * g + 2223 * a + 810 * b - 3159 * c) +
    x ^ 3 * (3264 * g + 16560 * a + 23112 * b + 8424 * c) + 58 * x ^ 2

def a138_F {R : Type} [CommRing R] (t a b : R) : R :=
  ((1 - 2 * t) ^ 4 * (1 - 3 * t ^ 2) ^ 5 *
    (58 * (t - t ^ 3) ^ 2)) +
  a * ((1 - 2 * t) ^ 3 * (1 - 3 * t ^ 2) ^ 5 *
    (54 * (t - t ^ 3) ^ 2
      + 3264 * (t - t ^ 3) ^ 3)) +
  a ^ 2 * b * ((1 - 2 * t) ^ 2 * (1 - 3 * t ^ 2) ^ 4 *
    (848 * (t - t ^ 3) ^ 2
      - 252 * (t - t ^ 3) ^ 3
      + 96192 * (t - t ^ 3) ^ 4)) +
  a ^ 2 * b ^ 3 * ((1 - 2 * t) ^ 2 * (1 - 3 * t ^ 2) ^ 2 *
    (-1440 * (t - t ^ 3) ^ 2 * t
      - 41088 * (t - t ^ 3) ^ 3 * t
      - 104004 * (t - t ^ 3) ^ 4 * t
      + 580608 * (t - t ^ 3) ^ 5 * t)) +
  a ^ 2 * b ^ 4 * ((1 - 2 * t) ^ 2 * (1 - 3 * t ^ 2) ^ 1 *
    (5616 * (t - t ^ 3) ^ 3
      - 14976 * (t - t ^ 3) ^ 4
      - 37908 * (t - t ^ 3) ^ 5
      + 101088 * (t - t ^ 3) ^ 6)) +
  a ^ 2 * b ^ 5 * ((1 - 2 * t) ^ 2 * (1 - 3 * t ^ 2) ^ 0 *
    (101088 * (t - t ^ 3) ^ 3 * t ^ 2
      - 269568 * (t - t ^ 3) ^ 4 * t ^ 2
      - 682344 * (t - t ^ 3) ^ 5 * t ^ 2
      + 1819584 * (t - t ^ 3) ^ 6 * t ^ 2)) +
  a ^ 3 * b ^ 2 * ((1 - 2 * t) ^ 1 * (1 - 3 * t ^ 2) ^ 3 *
    (-960 * (t - t ^ 3) ^ 2
      - 27392 * (t - t ^ 3) ^ 3
      - 69336 * (t - t ^ 3) ^ 4
      + 387072 * (t - t ^ 3) ^ 5)) +
  a ^ 3 * b ^ 4 * ((1 - 2 * t) ^ 1 * (1 - 3 * t ^ 2) ^ 1 *
    (67392 * (t - t ^ 3) ^ 3 * t
      - 179712 * (t - t ^ 3) ^ 4 * t
      - 454896 * (t - t ^ 3) ^ 5 * t
      + 1213056 * (t - t ^ 3) ^ 6 * t)) +
  a ^ 4 * b ^ 3 * ((1 - 2 * t) ^ 0 * (1 - 3 * t ^ 2) ^ 2 *
    (22464 * (t - t ^ 3) ^ 3
      - 59904 * (t - t ^ 3) ^ 4
      - 151632 * (t - t ^ 3) ^ 5
      + 404352 * (t - t ^ 3) ^ 6))

theorem a138_F1 {R : Type} [CommRing R] (t : R) : a138_F t 1 1 = 0 := by
  unfold a138_F
  ring

theorem a138_FE {R : Type} [CommRing R] (t g v : R) :
    (1 - 2 * t) ^ 4 * (1 - 3 * t ^ 2) ^ 5 *
      a138_EE (t - t ^ 3) g (a138_th1 (t - t ^ 3) g v) (a138_th2 (t - t ^ 3) t g v)
        (a138_th3 (t - t ^ 3) t g v) =
      a138_F t (g * (1 - 2 * t)) (v * (1 - 3 * t ^ 2)) := by
  unfold a138_F a138_EE a138_th1 a138_th2 a138_th3
  ring

theorem a138_alg {R : Type} [CommRing R] (t g v : R) (hg : g * (1 - 2 * t) = 1)
    (hv : v * (1 - 3 * t ^ 2) = 1) :
    a138_EE (t - t ^ 3) g (a138_th1 (t - t ^ 3) g v) (a138_th2 (t - t ^ 3) t g v)
      (a138_th3 (t - t ^ 3) t g v) = 0 := by
  have k := a138_FE t g v
  rw [hg, hv, a138_F1] at k
  generalize a138_EE (t - t ^ 3) g (a138_th1 (t - t ^ 3) g v) (a138_th2 (t - t ^ 3) t g v)
    (a138_th3 (t - t ^ 3) t g v) = e at k ⊢
  have k2 : e = (g * (1 - 2 * t)) ^ 4 * (v * (1 - 3 * t ^ 2)) ^ 5 * e := by
    rw [hg, hv]
    ring
  rw [k2]
  linear_combination (g ^ 4 * v ^ 5) * k

theorem a138_Dmul (a b : PowerSeries ℚ) :
    PowerSeries.derivative ℚ (a * b) =
      a * PowerSeries.derivative ℚ b + b * PowerSeries.derivative ℚ a := by
  simp

theorem a138_Dnum (k : ℕ) [k.AtLeastTwo] :
    PowerSeries.derivative ℚ (OfNat.ofNat k : PowerSeries ℚ) = 0 :=
  Derivation.map_natCast (PowerSeries.derivative ℚ) k

theorem a138_Dp2 (a : PowerSeries ℚ) :
    PowerSeries.derivative ℚ (a ^ 2) = 2 * a * PowerSeries.derivative ℚ a := by
  rw [pow_two, a138_Dmul]
  ring

theorem a138_Dp3 (a : PowerSeries ℚ) :
    PowerSeries.derivative ℚ (a ^ 3) = 3 * a ^ 2 * PowerSeries.derivative ℚ a := by
  have e : a ^ 3 = a ^ 2 * a := by ring
  rw [e, a138_Dmul, a138_Dp2]
  ring

theorem a138_theta (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X * PowerSeries.derivative ℚ f) =
      (n : ℚ) * PowerSeries.coeff n f := by
  cases n with
  | zero => simp
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    push_cast
    ring

theorem a138_cn (k : ℕ) [k.AtLeastTwo] (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n ((no_index (OfNat.ofNat k) : PowerSeries ℚ) * f) =
      (OfNat.ofNat k : ℚ) * PowerSeries.coeff n f := by
  have e : (OfNat.ofNat k : PowerSeries ℚ) = PowerSeries.C (OfNat.ofNat k : ℚ) :=
    (map_ofNat (PowerSeries.C (R := ℚ)) k).symm
  rw [e, PowerSeries.coeff_C_mul]

open PowerSeries in
theorem main' : 
    ∀ T G : ℚ⟦X⟧, T - T ^ 3 = X →
    coeff 0 T = 0 →
    G * (1 - 2 * T) = 1 →
    ∀ n : ℕ, 3 ≤ n →
      12 * (n : ℚ) * ((n : ℚ) - 1) * (39 * (n : ℚ) - 88) * coeff n G -
        8 * ((n : ℚ) - 1) * (156 * (n : ℚ) ^ 2 - 352 * (n : ℚ) + 27) * coeff (n - 1) G +
        9 * (-351 * (n : ℚ) ^ 3 + 2196 * (n : ℚ) ^ 2 - 4325 * (n : ℚ) + 2680) * coeff (n - 2) G +
        24 * (39 * (n : ℚ) - 49) * (3 * (n : ℚ) - 7) * (3 * (n : ℚ) - 8) * coeff (n - 3) G = 0
    := by
  intro T G hT _ hG n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  obtain ⟨V, hDT⟩ : ∃ V, PowerSeries.derivative ℚ T = V := ⟨_, rfl⟩
  have hX : PowerSeries.derivative ℚ (PowerSeries.X : PowerSeries ℚ) = 1 :=
    PowerSeries.derivative_X
  have hD2 : PowerSeries.derivative ℚ (2 : PowerSeries ℚ) = 0 := a138_Dnum 2
  have hD3 : PowerSeries.derivative ℚ (3 : PowerSeries ℚ) = 0 := a138_Dnum 3
  have hD8 : PowerSeries.derivative ℚ (8 : PowerSeries ℚ) = 0 := a138_Dnum 8
  have hD12 : PowerSeries.derivative ℚ (12 : PowerSeries ℚ) = 0 := a138_Dnum 12
  have h1 := congrArg (PowerSeries.derivative ℚ) hT
  simp only [map_sub, a138_Dp3, hDT, hX] at h1
  have hV : V * (1 - 3 * T ^ 2) = 1 := by linear_combination h1
  have h2 := congrArg (PowerSeries.derivative ℚ) hG
  simp only [a138_Dmul, map_sub, hD2, hDT, Derivation.map_one_eq_zero] at h2
  have hDG : PowerSeries.derivative ℚ G = 2 * G ^ 2 * V := by
    linear_combination G * h2 - (PowerSeries.derivative ℚ G) * hG
  have h3 := congrArg (PowerSeries.derivative ℚ) hV
  simp only [a138_Dmul, map_sub, hD3, a138_Dp2, hDT, Derivation.map_one_eq_zero] at h3
  have hDV : PowerSeries.derivative ℚ V = 6 * T * V ^ 3 := by
    linear_combination V * h3 - (PowerSeries.derivative ℚ V) * hV
  have c1 : PowerSeries.X * PowerSeries.derivative ℚ G = a138_th1 PowerSeries.X G V := by
    rw [hDG]
    rfl
  have c2 : PowerSeries.X * PowerSeries.derivative ℚ (a138_th1 PowerSeries.X G V) =
      a138_th2 PowerSeries.X T G V := by
    unfold a138_th1 a138_th2
    simp only [a138_Dmul, hD2, a138_Dp2, hDG, hDV, hX]
    ring
  have c3 : PowerSeries.X * PowerSeries.derivative ℚ (a138_th2 PowerSeries.X T G V) =
      a138_th3 PowerSeries.X T G V := by
    unfold a138_th2 a138_th3
    simp only [a138_Dmul, hD2, hD8, hD12, a138_Dp2, a138_Dp3, map_add, hDG, hDV, hDT, hX]
    ring
  have t1 : ∀ k : ℕ, PowerSeries.coeff k (a138_th1 PowerSeries.X G V) =
      (k : ℚ) * PowerSeries.coeff k G := by
    intro k
    rw [← c1]
    exact a138_theta G k
  have t2 : ∀ k : ℕ, PowerSeries.coeff k (a138_th2 PowerSeries.X T G V) =
      (k : ℚ) ^ 2 * PowerSeries.coeff k G := by
    intro k
    rw [← c2, a138_theta, t1]
    ring
  have t3 : ∀ k : ℕ, PowerSeries.coeff k (a138_th3 PowerSeries.X T G V) =
      (k : ℚ) ^ 3 * PowerSeries.coeff k G := by
    intro k
    rw [← c3, a138_theta, t2]
    ring
  have hE := a138_alg T G V hG hV
  rw [hT] at hE
  have hc := congrArg (PowerSeries.coeff (m + 3)) hE
  unfold a138_EE at hc
  have s1 : ∀ f : PowerSeries ℚ, PowerSeries.coeff (m + 3) (PowerSeries.X * f) =
      PowerSeries.coeff (m + 2) f := fun f => PowerSeries.coeff_succ_X_mul (m + 2) f
  have s2 : ∀ f : PowerSeries ℚ, PowerSeries.coeff (m + 3) (PowerSeries.X ^ 2 * f) =
      PowerSeries.coeff (m + 1) f := fun f => PowerSeries.coeff_X_pow_mul f 2 (m + 1)
  have s3 : ∀ f : PowerSeries ℚ, PowerSeries.coeff (m + 3) (PowerSeries.X ^ 3 * f) =
      PowerSeries.coeff m f := fun f => PowerSeries.coeff_X_pow_mul f 3 m
  have s0 : PowerSeries.coeff (m + 3) ((PowerSeries.X : PowerSeries ℚ) ^ 2) = 0 := by
    rw [PowerSeries.coeff_X_pow]
    simp
  simp only [map_add, map_sub, s1, s2, s3, a138_cn, s0, t1, t2, t3, map_zero, mul_zero,
    add_zero] at hc
  have e1 : m + 3 - 1 = m + 2 := by omega
  have e2 : m + 3 - 2 = m + 1 := by omega
  have e3 : m + 3 - 3 = m := by omega
  rw [e1, e2, e3]
  push_cast at hc ⊢
  linear_combination hc

end OMA.OEISA138175C2

theorem OMA.solution : type_of% @OMA.S_oeis_a138175_c2.main := by
  exact OMA.OEISA138175C2.main'
