import OMAStatements.S_mo_222561
import Mathlib

namespace OMA.MO222561

open OMA.S_mo_222561

open OMA.S_mo_222561

theorem main' : 
    Part2ExplicitTwoIsogeny ∧ Part3PadicMinimalWitnesses
    := by
  have P2 : OMA.S_mo_222561.Part2ExplicitTwoIsogeny := by
    unfold OMA.S_mo_222561.Part2ExplicitTwoIsogeny
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a b x y h
      linear_combination (-(y * y) * (y * y - 2 * a * x * x + (x * x * x + a * x * x + b * x))) * h
    · intro a b
      simp only [OMA.S_mo_222561.c4E2, OMA.S_mo_222561.c4E1]
      ring
    · intro a b
      simp only [OMA.S_mo_222561.discE2, OMA.S_mo_222561.discE1]
      ring
    · intro a b
      simp only [OMA.S_mo_222561.discE2, OMA.S_mo_222561.discE1]
      ring
  have P3 : OMA.S_mo_222561.Part3PadicMinimalWitnesses := by
    unfold OMA.S_mo_222561.Part3PadicMinimalWitnesses
    intro p hp h5
    obtain ⟨_, hE⟩ := hp
    have hP5 : (5 : Int) ≤ Int.ofNat p := by
      show (5 : Int) ≤ (p : Int)
      omega
    have hP0 : Int.ofNat p ≠ 0 := by
      intro h0
      linarith
    have PW : ∀ k : Nat, Int.ofNat (p ^ k) = Int.ofNat p ^ k := fun k => Int.natCast_pow p k
    have nd1 : ¬ Int.ofNat p ∣ (1 : Int) := fun h => by
      linarith [Int.le_of_dvd (by norm_num : (0 : Int) < 1) h]
    have nd2 : ¬ Int.ofNat p ∣ (2 : Int) := fun h => by
      linarith [Int.le_of_dvd (by norm_num : (0 : Int) < 2) h]
    have nd3 : ¬ Int.ofNat p ∣ (3 : Int) := fun h => by
      linarith [Int.le_of_dvd (by norm_num : (0 : Int) < 3) h]
    have ndm : ∀ x y : Int, ¬ Int.ofNat p ∣ x → ¬ Int.ofNat p ∣ y → ¬ Int.ofNat p ∣ x * y := fun x y hx hy h => (hE x y h).elim hx hy
    have nd4 : ¬ Int.ofNat p ∣ (4 : Int) := by
      rw [show (4 : Int) = 2 * 2 by norm_num]
      exact ndm 2 2 nd2 nd2
    have nd16 : ¬ Int.ofNat p ∣ (16 : Int) := by
      rw [show (16 : Int) = 4 * 4 by norm_num]
      exact ndm 4 4 nd4 nd4
    have nd64 : ¬ Int.ofNat p ∣ (64 : Int) := by
      rw [show (64 : Int) = 16 * 4 by norm_num]
      exact ndm 16 4 nd16 nd4
    have nd256 : ¬ Int.ofNat p ∣ (256 : Int) := by
      rw [show (256 : Int) = 16 * 16 by norm_num]
      exact ndm 16 16 nd16 nd16
    have nd4096 : ¬ Int.ofNat p ∣ (4096 : Int) := by
      rw [show (4096 : Int) = 64 * 64 by norm_num]
      exact ndm 64 64 nd64 nd64
    have nd48 : ¬ Int.ofNat p ∣ (48 : Int) := by
      rw [show (48 : Int) = 16 * 3 by norm_num]
      exact ndm 16 3 nd16 nd3
    have nd192 : ¬ Int.ofNat p ∣ (192 : Int) := by
      rw [show (192 : Int) = 64 * 3 by norm_num]
      exact ndm 64 3 nd64 nd3
    have ndn : ∀ x : Int, ¬ Int.ofNat p ∣ x → ¬ Int.ofNat p ∣ -x := fun x hx h => hx (dvd_neg.mp h)
    have nda : ∀ t : Int, Int.ofNat p ∣ t → ¬ Int.ofNat p ∣ 1 + t := fun t ht h => nd1 ((dvd_add_left ht).mp h)
    have dP : ∀ (n : Nat) (c : Int), 1 ≤ n → Int.ofNat p ∣ c * Int.ofNat p ^ n := fun n c hn => Dvd.dvd.mul_left (dvd_pow_self _ (by omega)) c
    have EV : ∀ (k : Nat) (u : Int), ¬ Int.ofNat p ∣ u → OMA.S_mo_222561.HasExactVal p k (Int.ofNat p ^ k * u) := by
      intro k u hu
      show Int.ofNat (p ^ k) ∣ Int.ofNat p ^ k * u ∧ ¬ Int.ofNat (p ^ (k + 1)) ∣ Int.ofNat p ^ k * u
      rw [PW k, PW (k + 1), pow_succ]
      exact ⟨dvd_mul_right _ _, fun h => hu ((mul_dvd_mul_iff_left (pow_ne_zero k hP0)).mp h)⟩
    refine ⟨?_, ?_, ?_⟩
    · intro n hn
      show OMA.S_mo_222561.HasExactVal p 0 (OMA.S_mo_222561.c4E1 1 (Int.ofNat (p ^ n))) ∧ OMA.S_mo_222561.HasExactVal p 0 (OMA.S_mo_222561.c4E2 1 (Int.ofNat (p ^ n))) ∧ OMA.S_mo_222561.HasExactVal p (2 * n) (OMA.S_mo_222561.discE1 1 (Int.ofNat (p ^ n))) ∧ OMA.S_mo_222561.HasExactVal p n (OMA.S_mo_222561.discE2 1 (Int.ofNat (p ^ n)))
      have e1 : OMA.S_mo_222561.c4E1 1 (Int.ofNat (p ^ n)) = Int.ofNat p ^ (0) * (16 * (1 + (-3) * Int.ofNat p ^ n)) := by
        rw [PW (n)]
        simp only [OMA.S_mo_222561.c4E1]
        ring
      have e2 : OMA.S_mo_222561.c4E2 1 (Int.ofNat (p ^ n)) = Int.ofNat p ^ (0) * (16 * (1 + (12) * Int.ofNat p ^ n)) := by
        rw [PW (n)]
        simp only [OMA.S_mo_222561.c4E2, OMA.S_mo_222561.c4E1]
        ring
      have e3 : OMA.S_mo_222561.discE1 1 (Int.ofNat (p ^ n)) = Int.ofNat p ^ (2 * n) * (16 * (1 + (-4) * Int.ofNat p ^ n)) := by
        rw [PW (n)]
        simp only [OMA.S_mo_222561.discE1]
        ring
      have e4 : OMA.S_mo_222561.discE2 1 (Int.ofNat (p ^ n)) = Int.ofNat p ^ (n) * (256 * ((1 + (-4) * Int.ofNat p ^ n) * (1 + (-4) * Int.ofNat p ^ n))) := by
        rw [PW (n)]
        simp only [OMA.S_mo_222561.discE2, OMA.S_mo_222561.discE1]
        ring
      rw [e1, e2, e3, e4]
      exact ⟨EV (0) _ (ndm _ _ nd16 (nda _ (dP n (-3) hn))), EV (0) _ (ndm _ _ nd16 (nda _ (dP n (12) hn))), EV (2 * n) _ (ndm _ _ nd16 (nda _ (dP n (-4) hn))), EV (n) _ (ndm _ _ nd256 (ndm _ _ (nda _ (dP n (-4) hn)) (nda _ (dP n (-4) hn))))⟩
    · intro n hn
      show OMA.S_mo_222561.HasExactVal p 2 (OMA.S_mo_222561.c4E1 (Int.ofNat p) (Int.ofNat (p ^ (n + 2)))) ∧ OMA.S_mo_222561.HasExactVal p 2 (OMA.S_mo_222561.c4E2 (Int.ofNat p) (Int.ofNat (p ^ (n + 2)))) ∧ OMA.S_mo_222561.HasExactVal p (6 + 2 * n) (OMA.S_mo_222561.discE1 (Int.ofNat p) (Int.ofNat (p ^ (n + 2)))) ∧ OMA.S_mo_222561.HasExactVal p (6 + n) (OMA.S_mo_222561.discE2 (Int.ofNat p) (Int.ofNat (p ^ (n + 2))))
      have e1 : OMA.S_mo_222561.c4E1 (Int.ofNat p) (Int.ofNat (p ^ (n + 2))) = Int.ofNat p ^ (2) * (16 * (1 + (-3) * Int.ofNat p ^ n)) := by
        rw [PW (n + 2)]
        simp only [OMA.S_mo_222561.c4E1]
        ring
      have e2 : OMA.S_mo_222561.c4E2 (Int.ofNat p) (Int.ofNat (p ^ (n + 2))) = Int.ofNat p ^ (2) * (16 * (1 + (12) * Int.ofNat p ^ n)) := by
        rw [PW (n + 2)]
        simp only [OMA.S_mo_222561.c4E2, OMA.S_mo_222561.c4E1]
        ring
      have e3 : OMA.S_mo_222561.discE1 (Int.ofNat p) (Int.ofNat (p ^ (n + 2))) = Int.ofNat p ^ (6 + 2 * n) * (16 * (1 + (-4) * Int.ofNat p ^ n)) := by
        rw [PW (n + 2)]
        simp only [OMA.S_mo_222561.discE1]
        ring
      have e4 : OMA.S_mo_222561.discE2 (Int.ofNat p) (Int.ofNat (p ^ (n + 2))) = Int.ofNat p ^ (6 + n) * (256 * ((1 + (-4) * Int.ofNat p ^ n) * (1 + (-4) * Int.ofNat p ^ n))) := by
        rw [PW (n + 2)]
        simp only [OMA.S_mo_222561.discE2, OMA.S_mo_222561.discE1]
        ring
      rw [e1, e2, e3, e4]
      exact ⟨EV (2) _ (ndm _ _ nd16 (nda _ (dP n (-3) hn))), EV (2) _ (ndm _ _ nd16 (nda _ (dP n (12) hn))), EV (6 + 2 * n) _ (ndm _ _ nd16 (nda _ (dP n (-4) hn))), EV (6 + n) _ (ndm _ _ nd256 (ndm _ _ (nda _ (dP n (-4) hn)) (nda _ (dP n (-4) hn))))⟩
    · show OMA.S_mo_222561.HasExactVal p 2 (OMA.S_mo_222561.c4E1 0 (Int.ofNat (p ^ 2))) ∧ OMA.S_mo_222561.HasExactVal p 2 (OMA.S_mo_222561.c4E2 0 (Int.ofNat (p ^ 2))) ∧ OMA.S_mo_222561.HasExactVal p 6 (OMA.S_mo_222561.discE1 0 (Int.ofNat (p ^ 2))) ∧ OMA.S_mo_222561.HasExactVal p 6 (OMA.S_mo_222561.discE2 0 (Int.ofNat (p ^ 2)))
      have e1 : OMA.S_mo_222561.c4E1 0 (Int.ofNat (p ^ 2)) = Int.ofNat p ^ (2) * (-48) := by
        rw [PW (2)]
        simp only [OMA.S_mo_222561.c4E1]
        ring
      have e2 : OMA.S_mo_222561.c4E2 0 (Int.ofNat (p ^ 2)) = Int.ofNat p ^ (2) * 192 := by
        rw [PW (2)]
        simp only [OMA.S_mo_222561.c4E2, OMA.S_mo_222561.c4E1]
        ring
      have e3 : OMA.S_mo_222561.discE1 0 (Int.ofNat (p ^ 2)) = Int.ofNat p ^ (6) * (-64) := by
        rw [PW (2)]
        simp only [OMA.S_mo_222561.discE1]
        ring
      have e4 : OMA.S_mo_222561.discE2 0 (Int.ofNat (p ^ 2)) = Int.ofNat p ^ (6) * 4096 := by
        rw [PW (2)]
        simp only [OMA.S_mo_222561.discE2, OMA.S_mo_222561.discE1]
        ring
      rw [e1, e2, e3, e4]
      exact ⟨EV (2) _ (ndn _ nd48), EV (2) _ nd192, EV (6) _ (ndn _ nd64), EV (6) _ nd4096⟩
  exact ⟨P2, P3⟩

end OMA.MO222561

theorem OMA.solution : type_of% @OMA.S_mo_222561.main := by
  exact OMA.MO222561.main'
