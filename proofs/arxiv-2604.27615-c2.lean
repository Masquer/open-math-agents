import OMAStatements.S_arxiv_2604_27615_c2
import Mathlib

open OMA.S_arxiv_2604_27615_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2604_27615_c2.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨a, b, c⟩ ⟨ha, hb, hc, hd⟩ s t hs ht
    dsimp only at ha hb hc hd
    simp only [Good, act, u]
    refine ⟨⟨mul_ne_zero hs ha, mul_ne_zero (mul_ne_zero hs ht) hb,
      mul_ne_zero (mul_ne_zero hs (pow_ne_zero 2 ht)) hc, ?_⟩, ?_⟩
    · have : (s * t * b) ^ 2 - 4 * (s * a) * (s * t ^ 2 * c) = (s * t) ^ 2 * (b ^ 2 - 4 * a * c) := by
        ring
      rw [this]; exact mul_ne_zero (pow_ne_zero 2 (mul_ne_zero hs ht)) hd
    · field_simp
  · rintro ⟨a, b, c⟩ ⟨ha, hb, hc, hd⟩
    dsimp only at ha hb hc hd
    simp only [u]
    refine ⟨div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ha) hc) (pow_ne_zero 2 hb), ?_⟩
    intro h
    rw [div_eq_one_iff_eq (pow_ne_zero 2 hb)] at h
    exact hd (by rw [h]; ring)
  · rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ ⟨ha, hb, hc, hd⟩ ⟨ha', hb', hc', hd'⟩
    dsimp only at ha hb hc hd ha' hb' hc' hd'
    simp only [u, act, Prod.mk.injEq]
    constructor
    · intro h
      refine ⟨a' / a, b' * a / (a' * b), div_ne_zero ha' ha,
        div_ne_zero (mul_ne_zero hb' ha) (mul_ne_zero ha' hb), ?_, ?_, ?_⟩
      · field_simp
      · field_simp
      · rw [div_eq_div_iff (pow_ne_zero 2 hb) (pow_ne_zero 2 hb')] at h
        field_simp
        linear_combination (1/4 : ℂ) * h
    · rintro ⟨s, t, hs, ht, h1, h2, h3⟩
      rw [← h1, ← h2, ← h3]
      field_simp
  · intro z hz hz1
    refine ⟨(z, 2, 1), ⟨hz, two_ne_zero, one_ne_zero, ?_⟩, ?_⟩
    · intro h
      apply hz1
      linear_combination (-1/4 : ℂ) * h
    · simp only [u]; ring
  · intro a b c hc
    constructor
    · rintro ⟨y, h1, h2⟩
      have hy : y = -b / (2 * c) := by
        field_simp; linear_combination h2
      rw [hy] at h1
      field_simp at h1
      linear_combination (-1 : ℂ) * h1
    · intro h
      refine ⟨-b / (2 * c), ?_, ?_⟩
      · field_simp
        linear_combination (-1 : ℂ) * h
      · field_simp; ring
