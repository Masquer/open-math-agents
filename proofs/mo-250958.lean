import OMAStatements.S_mo_250958
import Mathlib

namespace OMA.MO250958

open OMA.S_mo_250958

open OMA.S_mo_250958

open OMA.S_mo_250958
theorem main' : 
    ∀ (G : Type) [Group G] (z : G) (e : ℕ → G) (n : ℕ),
    z * z = 1 → (∀ a, z * a = a * z) →
    (∀ i, i < n → e i * e i = 1) →
    (∀ i j, i < j → j < n → e i * e j = z * (e j * e i)) →
    ∀ (x y : ℕ → Bool) (a b c : Bool),
      (bit z a * word e x n) * (bit z b * word e y n) =
        bit z (xor (whitney x y n) (xor a (xor b c))) *
          (bit z c * word e (fun i => xor (x i) (y i)) n)
    := by
  intro G _ z e n hz hc he hanti x y a b c
  have hb : ∀ p q : Bool, bit z p * bit z q = bit z (xor p q) := by
    intro p q
    cases p <;> cases q <;> simp [bit, hz]
  have hcz : ∀ (p : Bool) (g : G), bit z p * g = g * bit z p := by
    intro p g
    cases p
    · simp [bit]
    · simpa [bit] using hc g
  have G1 : ∀ (Bx Wx By Wy Zt : G), (∀ g, Zt * g = g * Zt) → Bx * ((Zt * (By * Wx)) * Wy) = Zt * ((Bx * By) * (Wx * Wy)) := by
    intro Bx Wx By Wy Zt hZ
    rw [mul_assoc Zt (By * Wx) Wy, ← mul_assoc Bx Zt, ← hZ Bx, mul_assoc Zt Bx, mul_assoc By Wx Wy, ← mul_assoc Bx By (Wx * Wy)]
  have G2 : ∀ (Zt B Zw W : G), (∀ g, Zw * g = g * Zw) → Zt * (B * (Zw * W)) = (Zt * Zw) * (B * W) := by
    intro Zt B Zw W hZ
    rw [← mul_assoc B Zw W, ← hZ B, mul_assoc Zw B W, ← mul_assoc Zt Zw]
  have L3 : ∀ m, m < n → ∀ k, k ≤ m → word e x k * e m = bit z (total x k) * (e m * word e x k) := by
    intro m hm k
    induction k with
    | zero =>
      intro _
      show (1 : G) * e m = bit z false * (e m * 1)
      simp [bit]
    | succ k ih =>
      intro hk
      have hAB := hanti k m (by omega) hm
      show bit (e k) (x k) * word e x k * e m = bit z (xor (x k) (total x k)) * (e m * (bit (e k) (x k) * word e x k))
      rw [mul_assoc (bit (e k) (x k)) (word e x k) (e m), ih (by omega)]
      cases x k
      · cases total x k
        · simp [bit]
        · simp [bit]
      · cases total x k
        · show e k * (1 * (e m * word e x k)) = z * (e m * (e k * word e x k))
          rw [one_mul, ← mul_assoc (e k) (e m), hAB, mul_assoc z, mul_assoc (e m)]
        · show e k * (z * (e m * word e x k)) = 1 * (e m * (e k * word e x k))
          rw [← mul_assoc (e k) z, ← hc (e k), mul_assoc z (e k), ← mul_assoc (e k) (e m), hAB, mul_assoc z (e m * e k), ← mul_assoc z z, hz, mul_assoc (e m)]
  have hmain : ∀ m, m ≤ n → word e x m * word e y m = bit z (whitney x y m) * word e (fun i => xor (x i) (y i)) m := by
    intro m
    induction m with
    | zero =>
      intro _
      show (1 : G) * 1 = bit z false * 1
      simp [bit]
    | succ m ih =>
      intro hm
      have ihm := ih (by omega)
      have F1 : ∀ p q : Bool, bit (e m) p * bit (e m) q = bit (e m) (xor p q) := by
        intro p q
        cases p <;> cases q <;> simp [bit, he m (by omega)]
      have hLm := L3 m (by omega) m (Nat.le_refl m)
      have F2 : ∀ q : Bool, word e x m * bit (e m) q = bit z (total x m && q) * (bit (e m) q * word e x m) := by
        intro q
        cases q
        · simp [bit]
        · simpa [bit] using hLm
      show bit (e m) (x m) * word e x m * (bit (e m) (y m) * word e y m) = bit z (xor (total x m && y m) (whitney x y m)) * (bit (e m) (xor (x m) (y m)) * word e (fun i => xor (x i) (y i)) m)
      rw [mul_assoc (bit (e m) (x m)) (word e x m), ← mul_assoc (word e x m) (bit (e m) (y m)) (word e y m), F2 (y m), G1 _ _ _ _ _ (hcz (total x m && y m)), F1, ihm, G2 _ _ _ _ (hcz (whitney x y m)), hb]
  have hmn := hmain n (Nat.le_refl n)
  have hL : bit z a * word e x n * (bit z b * word e y n) = bit z (xor (xor a b) (whitney x y n)) * word e (fun i => xor (x i) (y i)) n := by
    rw [mul_assoc (bit z a) (word e x n), ← mul_assoc (word e x n) (bit z b) (word e y n), ← hcz b (word e x n), mul_assoc (bit z b) (word e x n), hmn, ← mul_assoc (bit z a) (bit z b), hb, ← mul_assoc (bit z (xor a b)), hb]
  have hR : bit z (xor (whitney x y n) (xor a (xor b c))) * (bit z c * word e (fun i => xor (x i) (y i)) n) = bit z (xor (xor (whitney x y n) (xor a (xor b c))) c) * word e (fun i => xor (x i) (y i)) n := by
    rw [← mul_assoc, hb]
  have hbool : xor (xor a b) (whitney x y n) = xor (xor (whitney x y n) (xor a (xor b c))) c := by
    cases a <;> cases b <;> cases c <;> cases whitney x y n <;> rfl
  rw [hL, hR, hbool]

end OMA.MO250958

theorem OMA.solution : type_of% @OMA.S_mo_250958.main := by
  exact OMA.MO250958.main'
