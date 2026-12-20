import OMAStatements.S_mo_275674
import Mathlib

namespace OMA.MO275674

open OMA.S_mo_275674

open OMA.S_mo_275674

theorem main' : 
    (∀ a b c d : Int, (∀ x y, form a b c d x y x y = 0) ↔
      (∃ k : Int, (∀ x y u v, form a b c d x y u v = k*(x*v - y*u)) ∧
        (∀ n x y u v, form a b c d (-n*n*y) x (-n*n*v) u =
          n*n*form a b c d x y u v))) ∧
    (∀ n m a b c d : Int, 2 ≤ n → 2 ≤ m →
      carries n m a b → carries m n c d →
      a*c - m*b*n*d = 1 → a*n*d + m*b*c = 0 → n = m)
    := by
  refine ⟨fun a b c d => ⟨fun h => ?_, fun ⟨k, hk, _⟩ x y => ?_⟩, ?_⟩
  · have h1 := h 1 0
    have h2 := h 0 1
    have h3 := h 1 1
    simp only [OMA.S_mo_275674.form] at h1 h2 h3
    have ha : a = 0 := by linarith
    have hd : d = 0 := by linarith
    have hc : c = -b := by linarith
    refine ⟨b, fun x y u v => ?_, fun n x y u v => ?_⟩
    · simp only [OMA.S_mo_275674.form, ha, hd, hc]
      ring
    · simp only [OMA.S_mo_275674.form, ha, hd, hc]
      ring
  · rw [hk]
    ring
  · intro n m a b c d hn hm h1 h2 h3 h4
    have hprod : (a^2 + m^2*b^2) * (c^2 + n^2*d^2) = 1 := by
      have e : (a^2 + m^2*b^2) * (c^2 + n^2*d^2) = (a*c - m*b*n*d)^2 + (a*n*d + m*b*c)^2 := by ring
      rw [e, h3, h4]
      norm_num
    have hA : a^2 + m^2*b^2 = 1 := Int.eq_one_of_mul_eq_one_right (by positivity) hprod
    have hC : c^2 + n^2*d^2 = 1 := Int.eq_one_of_mul_eq_one_left (by positivity) hprod
    have hm2 : 4 ≤ m^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hm)]
    have hn2 : 4 ≤ n^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr hn)]
    have hb : b = 0 := by
      by_contra hb
      have hb0 : 0 < b^2 := lt_of_le_of_ne (sq_nonneg b) (Ne.symm (pow_ne_zero 2 hb))
      nlinarith [sq_nonneg a, mul_nonneg (sub_nonneg.mpr hm2) (sub_nonneg.mpr (Int.add_one_le_iff.mpr hb0))]
    have hd : d = 0 := by
      by_contra hd
      have hd0 : 0 < d^2 := lt_of_le_of_ne (sq_nonneg d) (Ne.symm (pow_ne_zero 2 hd))
      nlinarith [sq_nonneg c, mul_nonneg (sub_nonneg.mpr hn2) (sub_nonneg.mpr (Int.add_one_le_iff.mpr hd0))]
    have ha2 : a^2 = 1 := by linear_combination hA - m^2*b * hb
    have hc2 : c^2 = 1 := by linear_combination hC - n^2*d * hd
    obtain ⟨_, v, -, hv⟩ := h1 0 1
    obtain ⟨_, w, -, hw⟩ := h2 0 1
    have e1 : n = m * (a * v) := by linear_combination (-n) * ha2 + a * hv
    have e2 : m = n * (c * w) := by linear_combination (-m) * hc2 + c * hw
    exact Int.dvd_antisymm (by linarith) (by linarith) (Dvd.intro _ e2.symm) (Dvd.intro _ e1.symm)

end OMA.MO275674

theorem OMA.solution : type_of% @OMA.S_mo_275674.main := by
  exact OMA.MO275674.main'
