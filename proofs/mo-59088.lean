import OMAStatements.S_mo_59088
import Mathlib

namespace OMA.MO59088

open OMA.S_mo_59088

open OMA.S_mo_59088

open OMA.S_mo_59088
theorem main' : 
    ∀ (K : Type) [Field K] [IsAlgClosed K] [Infinite K] [ExpChar K 5],
    (∀ x y : K, onCurve x y → onCurve (x^5) (y^5)) ∧
    ∀ (J : Type) [Zero J] (aj : K → K → J) (F : J → J),
    (∀ x y, onCurve x y → aj x y ≠ 0) →
    (∀ x y u v, onCurve x y → onCurve u v → aj x y = aj u v → x = u) →
    (∀ x y, onCurve x y → F (aj x y) = aj (x^5) (y^5)) →
    (∃ a, F a ≠ 0) ∧
    (∀ x y, onCurve x y → ∃ u v, onCurve u v ∧ F (aj x y) = aj u v) ∧
    (∀ n : ℕ, 0 < n → ∃ x y, onCurve x y ∧ F^[n] (aj x y) ≠ aj x y)
    := by
  intro K _ _ _ _
  have hfrob : ∀ x y : K, onCurve x y → onCurve (x ^ 5) (y ^ 5) := by
    intro x y h
    have h1 : y ^ 2 = x ^ 5 - x := h
    show (y ^ 5) ^ 2 = (x ^ 5) ^ 5 - x ^ 5
    rw [← sub_pow_expChar (x ^ 5) x, ← h1]
    ring
  refine ⟨hfrob, ?_⟩
  intro J _ aj F hne hinj hF
  have hiter : ∀ (n : ℕ) (x y : K), onCurve x y → onCurve (x ^ 5 ^ n) (y ^ 5 ^ n) ∧ F^[n] (aj x y) = aj (x ^ 5 ^ n) (y ^ 5 ^ n) := by
    intro n
    induction n with
    | zero =>
      intro x y h
      rw [pow_zero, pow_one, pow_one]
      exact ⟨h, rfl⟩
    | succ k ih =>
      intro x y h
      obtain ⟨h1, h2⟩ := ih (x ^ 5) (y ^ 5) (hfrob x y h)
      rw [← pow_mul, ← pow_mul, ← pow_succ'] at h1 h2
      rw [Function.iterate_succ_apply, hF x y h]
      exact ⟨h1, h2⟩
  have h00 : onCurve (0 : K) 0 := by
    show (0 : K) ^ 2 = 0 ^ 5 - 0
    norm_num
  refine ⟨⟨aj 0 0, ?_⟩, ?_, ?_⟩
  · rw [hF 0 0 h00]
    exact hne _ _ (hfrob 0 0 h00)
  · intro x y h
    exact ⟨x ^ 5, y ^ 5, hfrob x y h, hF x y h⟩
  · intro n hn
    classical
    have hp : (Polynomial.X ^ 5 ^ n - Polynomial.X : Polynomial K) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero K (Nat.one_lt_pow hn.ne' (by norm_num))
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (Polynomial.X ^ 5 ^ n - Polynomial.X : Polynomial K).roots.toFinset
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x ^ 5 - x) (n := 2) (by norm_num)
    have hxy : onCurve x y := hy
    refine ⟨x, y, hxy, ?_⟩
    intro heq
    obtain ⟨h1, h2⟩ := hiter n x y hxy
    have hxx : x ^ 5 ^ n = x := hinj _ _ _ _ h1 hxy (h2.symm.trans heq)
    apply hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
    simp [hxx]

end OMA.MO59088

theorem OMA.solution : type_of% @OMA.S_mo_59088.main := by
  exact OMA.MO59088.main'
