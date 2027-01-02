import OMAStatements.S_mo_404537_c2

private theorem countUnits (F : Type) [Field F] [Fintype F] (f : ℕ) :
    Nat.card {x : Fˣ // x ^ f = 1} = f.gcd (Fintype.card F - 1) := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_units]
  let d := f.gcd (Nat.card Fˣ)
  have hd : d ∣ Nat.card Fˣ := Nat.gcd_dvd_right f (Nat.card Fˣ)
  haveI : NeZero d := ⟨fun h => Nat.card_pos.ne' (Nat.zero_dvd.mp (h ▸ hd))⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
  have hg' : orderOf (g ^ (orderOf g / d)) = d :=
    orderOf_pow_orderOf_div (orderOf_pos g).ne' (hg.symm ▸ hd)
  have hr : IsPrimitiveRoot (g ^ (orderOf g / d)) d :=
    IsPrimitiveRoot.iff_orderOf.mpr hg'
  calc
    _ = Nat.card (rootsOfUnity d F) := by
      apply Nat.card_congr
      refine Equiv.subtypeEquivRight fun x => ?_
      change x ^ f = 1 ↔ x ^ d = 1
      rw [← orderOf_dvd_iff_pow_eq_one, ← orderOf_dvd_iff_pow_eq_one]
      exact ⟨fun h => Nat.dvd_gcd h (orderOf_dvd_natCard x),
        fun h => h.trans (Nat.gcd_dvd_left _ _)⟩
    _ = d := hr.card_rootsOfUnity' 

private theorem squareMod (q : ℕ) : q ^ 2 % 4 = q % 2 := by
  rw [pow_two, Nat.mul_mod]
  have h : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
  rcases h with h | h | h | h <;> simp [h] <;> omega

private theorem squarePowMod (q k : ℕ) (hk : 0 < k) :
    (q ^ 2) ^ k % 4 = q % 2 := by
  cases k with
  | zero => omega
  | succ k =>
    induction k with
    | zero => simpa using squareMod q
    | succ k ih =>
      rw [pow_succ, Nat.mul_mod, ih (by omega), squareMod]
      have h : q % 2 = 0 ∨ q % 2 = 1 := by omega
      rcases h with h | h <;> simp [h]

private theorem oddPowMod (q k : ℕ) :
    q ^ (2 * k + 1) % 4 = q % 4 ∨
      (q ^ (2 * k + 1)) % 2 = 0 ∧ q % 2 = 0 := by
  cases k with
  | zero => simp
  | succ k =>
    rw [pow_succ, pow_mul]
    have hm : ((q ^ 2) ^ (k + 1) * q) % 4 = (q % 2 * (q % 4)) % 4 := by
      rw [Nat.mul_mod, squarePowMod q (k + 1) (by omega)]
    have h : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
    rcases h with h | h | h | h
    all_goals have ht : q % 2 = (q % 4) % 2 := by omega
    all_goals rw [h] at ht
    all_goals norm_num at ht
    all_goals rw [ht, h] at hm
    all_goals norm_num at hm
    all_goals omega

private theorem gcd4 (a : ℕ) : Nat.gcd 4 a = Nat.gcd 4 (a % 4) :=
  (Nat.gcd_rec 4 a).trans (Nat.gcd_comm _ _)

private theorem gcd2 (a : ℕ) : Nat.gcd 2 a = Nat.gcd 2 (a % 2) :=
  (Nat.gcd_rec 2 a).trans (Nat.gcd_comm _ _)

private theorem gcd4Odd (a : ℕ) (h : a % 2 = 1) : Nat.gcd 4 a = 1 := by
  rw [gcd4]
  have hr : a % 4 = 1 ∨ a % 4 = 3 := by omega
  rcases hr with hr | hr <;> rw [hr] <;> decide

theorem OMA.solution : type_of% @OMA.S_mo_404537_c2.main := by
  refine ⟨countUnits, ?_, ?_, ?_, ?_, ?_⟩
  · intro F _ _ f q hq
    let e : {x : Fˣ // x ^ (q + 1) = 1 ∧ x ^ f = 1} ≃
        {x : Fˣ // x ^ (f.gcd (q + 1)) = 1} :=
      Equiv.subtypeEquivRight fun x => by
        rw [← orderOf_dvd_iff_pow_eq_one, ← orderOf_dvd_iff_pow_eq_one,
          ← orderOf_dvd_iff_pow_eq_one, Nat.dvd_gcd_iff]
        exact and_comm
    have hd : q + 1 ∣ q ^ 2 - 1 := by
      use q - 1
      cases q <;> simp <;> ring_nf <;> omega
    rw [Nat.card_congr e, countUnits, hq, Nat.gcd_eq_left (dvd_trans (Nat.gcd_dvd_right ..) hd)]
  · intro q n hq he hn
    obtain ⟨k, hk⟩ := he
    have hp : 1 ≤ q ^ n := Nat.one_le_pow _ _ hq
    have hm : q ^ n % 4 = q % 2 := by
      rw [hk, ← two_mul, pow_mul]
      exact squarePowMod q k (by omega)
    rw [gcd2, gcd4]
    by_cases h : q % 2 = 0
    · have h₁ : (q - 1) % 2 = 1 := by omega
      have h₂ : (q ^ n - 1) % 4 = 3 := by omega
      rw [h₁, h₂]
      decide
    · have h₁ : (q - 1) % 2 = 0 := by omega
      have h₂ : (q ^ n - 1) % 4 = 0 := by omega
      rw [h₁, h₂]
      decide
  · intro q n hq ho
    obtain ⟨k, rfl⟩ := ho
    have hp : 1 ≤ q ^ (2 * k + 1) := Nat.one_le_pow _ _ hq
    rcases oddPowMod q k with hm | ⟨hm, hq₂⟩
    · rw [gcd4 (q - 1), gcd4 (q ^ (2 * k + 1) - 1)]
      congr 1
      omega
    · rw [gcd4Odd _ (by omega), gcd4Odd _ (by omega)]
  · intro q n hq ho
    obtain ⟨k, rfl⟩ := ho
    rcases oddPowMod q k with hm | ⟨hm, hq₂⟩
    · rw [gcd4 (q + 1), gcd4 (q ^ (2 * k + 1) + 1)]
      congr 1
      omega
    · rw [gcd4Odd _ (by omega), gcd4Odd _ (by omega)]
  · intro q n hq he hn
    obtain ⟨k, hk⟩ := he
    have hp : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ hq
    have hm : q ^ n % 4 = q % 2 := by
      rw [hk, ← two_mul, pow_mul]
      exact squarePowMod q k (by omega)
    have hs := squareMod q
    rw [gcd2, gcd4]
    by_cases h : q % 2 = 0
    · have h₁ : (q ^ 2 - 1) % 2 = 1 := by omega
      have h₂ : (q ^ n + 1) % 4 = 1 := by omega
      rw [h₁, h₂]
      decide
    · have h₁ : (q ^ 2 - 1) % 2 = 0 := by omega
      have h₂ : (q ^ n + 1) % 4 = 2 := by omega
      rw [h₁, h₂]
      decide
