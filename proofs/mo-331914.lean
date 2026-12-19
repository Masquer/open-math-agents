import OMAStatements.S_mo_331914
import Mathlib

namespace OMA.MO331914

open OMA.S_mo_331914

open OMA.S_mo_331914

theorem main' : 
    ¬ ∃ F : Γ → Γ, (∀ x y, F x = F y → x = y) ∧
      (∀ y, ∃ x, F x = y) ∧
      ∀ x y, F (op 3 x y) = op 9 (F x) (F y)
    := by
  rintro ⟨F, hinj, hsurj, hF⟩
  have hfst : ∀ x y : OMA.S_mo_331914.Γ, (F (OMA.S_mo_331914.op 3 x y)).1 = (F x).1 + (F y).1 := by
    intro x y
    have h := congrArg Prod.fst (hF x y)
    exact h
  have hopC : ∀ c c' : Fin 11, OMA.S_mo_331914.op 3 (0, c) (0, c') = ((0, c + c') : OMA.S_mo_331914.Γ) := by decide
  have hE0 : OMA.S_mo_331914.op 3 (0, 0) (0, 0) = ((0, 0) : OMA.S_mo_331914.Γ) := by decide
  have hopZ : ∀ m m' : ℤ, OMA.S_mo_331914.op 3 (m, 0) (m', 0) = ((m + m', 0) : OMA.S_mo_331914.Γ) := by
    intro m m'
    refine Prod.ext rfl (Fin.ext ?_)
    show ((0 : Fin 11).val + 3 ^ (m % 5).toNat * (0 : Fin 11).val) % 11 = (0 : Fin 11).val
    simp
  have hopM : ∀ (m : ℤ) (c : Fin 11), OMA.S_mo_331914.op 3 (0, c) (m, 0) = ((m, c) : OMA.S_mo_331914.Γ) := by
    intro m c
    refine Prod.ext (zero_add m) (Fin.ext ?_)
    show (c.val + 3 ^ ((0 : ℤ) % 5).toNat * (0 : Fin 11).val) % 11 = c.val
    simp [Nat.mod_eq_of_lt c.isLt]
  have hE : (F ((0, 0) : OMA.S_mo_331914.Γ)).1 = 0 := by
    have h := hfst (0, 0) (0, 0)
    rw [hE0] at h
    linarith
  have hadd : ∀ c c' : Fin 11, (F ((0, c + c') : OMA.S_mo_331914.Γ)).1 = (F ((0, c) : OMA.S_mo_331914.Γ)).1 + (F ((0, c') : OMA.S_mo_331914.Γ)).1 := by
    intro c c'
    have h := hfst (0, c) (0, c')
    rw [hopC] at h
    exact h
  have h11 : ∀ c : Fin 11, c + c + (c + c) + (c + c + (c + c)) + (c + c) + c = 0 := by decide
  have hpsi : ∀ c : Fin 11, (F ((0, c) : OMA.S_mo_331914.Γ)).1 = 0 := by
    intro c
    have a1 := hadd c c
    have a2 := hadd (c + c) (c + c)
    have a3 := hadd (c + c + (c + c)) (c + c + (c + c))
    have a4 := hadd (c + c + (c + c) + (c + c + (c + c))) (c + c)
    have a5 := hadd (c + c + (c + c) + (c + c + (c + c)) + (c + c)) c
    rw [h11 c] at a5
    linarith
  have hchi : ∀ m m' : ℤ, (F ((m + m', 0) : OMA.S_mo_331914.Γ)).1 = (F ((m, 0) : OMA.S_mo_331914.Γ)).1 + (F ((m', 0) : OMA.S_mo_331914.Γ)).1 := by
    intro m m'
    have h := hfst (m, 0) (m', 0)
    rw [hopZ] at h
    exact h
  have hnat : ∀ k : ℕ, (F (((k : ℤ), 0) : OMA.S_mo_331914.Γ)).1 = (k : ℤ) * (F ((1, 0) : OMA.S_mo_331914.Γ)).1 := by
    intro k
    induction k with
    | zero =>
      rw [Nat.cast_zero, zero_mul]
      exact hE
    | succ j ih =>
      rw [Nat.cast_succ, hchi, ih]
      ring
  have hneg : ∀ m : ℤ, (F ((-m, 0) : OMA.S_mo_331914.Γ)).1 = -(F ((m, 0) : OMA.S_mo_331914.Γ)).1 := by
    intro m
    have h := hchi m (-m)
    rw [add_neg_cancel] at h
    linarith
  have hint : ∀ m : ℤ, (F ((m, 0) : OMA.S_mo_331914.Γ)).1 = m * (F ((1, 0) : OMA.S_mo_331914.Γ)).1 := by
    intro m
    obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg m
    · exact hnat k
    · rw [hneg, hnat]
      ring
  obtain ⟨⟨m, c0⟩, hx⟩ := hsurj (1, 0)
  have hm : m * (F ((1, 0) : OMA.S_mo_331914.Γ)).1 = 1 := by
    have h := hfst (0, c0) (m, 0)
    rw [hopM, hx, hpsi, hint] at h
    have h' : (1 : ℤ) = 0 + m * (F ((1, 0) : OMA.S_mo_331914.Γ)).1 := h
    linarith
  obtain ⟨c, hu⟩ : ∃ c : Fin 11, F ((0, 1) : OMA.S_mo_331914.Γ) = (0, c) := ⟨(F ((0, 1) : OMA.S_mo_331914.Γ)).2, Prod.ext (hpsi 1) rfl⟩
  have h3 : OMA.S_mo_331914.op 9 ((0, 0) : OMA.S_mo_331914.Γ) (0, 0) = (0, 0) := by decide
  have fin : c = 0 → False := by
    intro hc
    subst hc
    have h2 := hF (0, 1) (0, 1)
    rw [hu] at h2
    have h4 : F (OMA.S_mo_331914.op 3 (0, 1) (0, 1)) = F ((0, 1) : OMA.S_mo_331914.Γ) := by
      rw [h2, hu, h3]
    exact absurd (hinj _ _ h4) (by decide)
  rcases Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ hm) with h1 | h1
  · subst h1
    have hrel : ∀ c0 : Fin 11, OMA.S_mo_331914.op 3 (1, c0) (0, 1) = OMA.S_mo_331914.op 3 (OMA.S_mo_331914.op 3 (OMA.S_mo_331914.op 3 (0, 1) (0, 1)) (0, 1)) (1, c0) := by decide
    have h := congrArg F (hrel c0)
    simp only [hF, hx, hu] at h
    exact fin ((by decide : ∀ c : Fin 11, OMA.S_mo_331914.op 9 (1, 0) (0, c) = OMA.S_mo_331914.op 9 (OMA.S_mo_331914.op 9 (OMA.S_mo_331914.op 9 (0, c) (0, c)) (0, c)) (1, 0) → c = 0) c h)
  · subst h1
    have hrel : ∀ c0 : Fin 11, OMA.S_mo_331914.op 3 (-1, c0) (0, 1) = OMA.S_mo_331914.op 3 (OMA.S_mo_331914.op 3 (OMA.S_mo_331914.op 3 (OMA.S_mo_331914.op 3 (0, 1) (0, 1)) (0, 1)) (0, 1)) (-1, c0) := by decide
    have h := congrArg F (hrel c0)
    simp only [hF, hx, hu] at h
    exact fin ((by decide : ∀ c : Fin 11, OMA.S_mo_331914.op 9 (1, 0) (0, c) = OMA.S_mo_331914.op 9 (OMA.S_mo_331914.op 9 (OMA.S_mo_331914.op 9 (OMA.S_mo_331914.op 9 (0, c) (0, c)) (0, c)) (0, c)) (1, 0) → c = 0) c h)

end OMA.MO331914

theorem OMA.solution : type_of% @OMA.S_mo_331914.main := by
  exact OMA.MO331914.main'
