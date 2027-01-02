import OMAStatements.S_mo_455779_c2
import Mathlib

namespace FibGreedy
open OMA.S_mo_455779_c2

private def L : List ℕ := [0, 4, 10, 14, 20, 24, 30, 36, 40, 46, 50, 56, 60, 66, 72, 76, 82, 86, 92, 96, 102, 108, 112, 118, 122, 128, 132, 138, 150, 160, 169]
private def F : List ℕ := [1,2,3,5,8,13,21,34,55,89,144]

private lemma fib_iff {d : ℕ} (hd : d < 200) : IsFib d ↔ d ∈ F := by
  constructor
  · rintro ⟨k, hk, rfl⟩
    have : k < 13 := by
      by_contra h
      have := Nat.fib_mono (not_lt.mp h)
      have h13 : Nat.fib 13 = 233 := by decide
      omega
    interval_cases k <;> decide
  · intro h
    simp only [F, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h|h|h|h|h|h|h|h|h|h|h <;> subst h
    exacts [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩,
      ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩]

/-- The greedy rule as a recursion. -/
private def G (n : ℕ) : Prop := ∀ a, ∀ _ : a < n, G a → ¬ IsFib (n - a)
termination_by n

private lemma G_greedy : IsGreedy {n | G n} := by
  intro n
  simp only [Set.mem_setOf_eq]
  rw [G]
  exact ⟨fun h a ha hn => h a hn ha, fun h a hn ha => h a ha hn⟩

private lemma uniq {A B : Set ℕ} (hA : IsGreedy A) (hB : IsGreedy B) : A = B := by
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [hA n, hB n]
    exact ⟨fun h a ha hn => h a ((ih a hn).2 ha) hn, fun h a ha hn => h a ((ih a hn).1 ha) hn⟩

private lemma free {A : Set ℕ} (hA : IsGreedy A) : ∀ a ∈ A, ∀ b ∈ A, a < b → ¬ IsFib (b - a) :=
  fun a ha b hb hab => (hA b).1 hb a ha hab

/-- Ten consecutive integers contain at most two elements. -/
private lemma window {A : Set ℕ} (hA : IsGreedy A) (s : ℕ) : (A ∩ Set.Ico s (s + 10)).ncard ≤ 2 := by
  by_contra h
  have hfin : (A ∩ Set.Ico s (s + 10)).Finite := (Set.finite_Ico _ _).inter_of_right _
  have key : ∀ a ∈ A, ∀ b ∈ A, a < b → b < a + 10 → b = a + 4 ∨ b = a + 6 ∨ b = a + 7 ∨ b = a + 9 := by
    intro a ha b hb hab hlt
    have h1 := free hA a ha b hb hab
    rw [fib_iff (by omega)] at h1
    simp only [F, List.mem_cons, List.not_mem_nil, or_false, not_or] at h1
    omega
  have key2 : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → a < b + 10 → b < a + 10 →
      (b = a + 4 ∨ b = a + 6 ∨ b = a + 7 ∨ b = a + 9) ∨ (a = b + 4 ∨ a = b + 6 ∨ a = b + 7 ∨ a = b + 9) := by
    intro a ha b hb hab h1 h2
    rcases lt_or_gt_of_ne hab with h | h
    · exact Or.inl (key a ha b hb h h2)
    · exact Or.inr (key b hb a ha h h1)
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := (Set.two_lt_ncard_iff hfin).1 (not_le.1 h)
  simp only [Set.mem_inter_iff, Set.mem_Ico] at ha hb hc
  have h1 := key2 a ha.1 b hb.1 hab (by omega) (by omega)
  have h2 := key2 a ha.1 c hc.1 hac (by omega) (by omega)
  have h3 := key2 b hb.1 c hc.1 hbc (by omega) (by omega)
  omega

private lemma upper10 {A : Set ℕ} (hA : IsGreedy A) (q : ℕ) : (A ∩ Set.Iio (10 * q)).ncard ≤ 2 * q := by
  induction q with
  | zero => simp
  | succ q ih =>
    have : A ∩ Set.Iio (10 * (q + 1)) = (A ∩ Set.Iio (10 * q)) ∪ (A ∩ Set.Ico (10 * q) (10 * q + 10)) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_union, Set.mem_Ico]
      constructor
      · rintro ⟨h, h'⟩
        by_cases hx : x < 10 * q
        · exact Or.inl ⟨h, hx⟩
        · exact Or.inr ⟨h, by omega, by omega⟩
      · rintro (⟨h, h'⟩ | ⟨h, h'⟩) <;> exact ⟨h, by omega⟩
    rw [this]
    have h1 := Set.ncard_union_le (A ∩ Set.Iio (10 * q)) (A ∩ Set.Ico (10 * q) (10 * q + 10))
    have h2 := window hA (10 * q)
    omega

private lemma upper {A : Set ℕ} (hA : IsGreedy A) (N : ℕ) :
    (A ∩ Set.Iio N).ncard ≤ 2 * ((N + 9) / 10) := by
  refine le_trans (Set.ncard_le_ncard ?_ ((Set.finite_Iio _).inter_of_right _)) (upper10 hA _)
  rintro x ⟨h, h'⟩
  simp only [Set.mem_Iio] at h'
  exact ⟨h, by simp only [Set.mem_Iio]; omega⟩

/-- Every `n < N` is an element or an element plus one of the `m - 2` Fibonacci numbers below `fib m`. -/
private lemma lower {A : Set ℕ} (hA : IsGreedy A) (N m : ℕ) (hm : 2 ≤ m) (hN : N ≤ Nat.fib m) :
    N ≤ (m - 1) * (A ∩ Set.Iio N).ncard := by
  classical
  have hfin : (A ∩ Set.Iio N).Finite := (Set.finite_Iio _).inter_of_right _
  set T := hfin.toFinset with hT
  have hc : (A ∩ Set.Iio N).ncard = T.card := Set.ncard_eq_toFinset_card _ hfin
  let f : ℕ × ℕ → ℕ := fun p => p.2 + (if p.1 = 0 then 0 else Nat.fib (p.1 + 1))
  have hsub : Finset.range N ⊆ (Finset.range (m - 1) ×ˢ T).image f := by
    intro n hn
    rw [Finset.mem_range] at hn
    rw [Finset.mem_image]
    by_cases h : n ∈ A
    · refine ⟨(0, n), ?_, by simp [f]⟩
      simp only [Finset.mem_product, Finset.mem_range, hT, Set.Finite.mem_toFinset, Set.mem_inter_iff, Set.mem_Iio]
      exact ⟨by omega, h, hn⟩
    · rw [hA n] at h
      push Not at h
      obtain ⟨a, ha, han, k, hk, hfk⟩ := h
      have hkm : k < m := by
        by_contra hge
        have := Nat.fib_mono (not_lt.mp hge)
        omega
      refine ⟨(k - 1, a), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_range, hT, Set.Finite.mem_toFinset, Set.mem_inter_iff, Set.mem_Iio]
        exact ⟨by omega, ha, by omega⟩
      · have h1 : k - 1 ≠ 0 := by omega
        have h2 : k - 1 + 1 = k := by omega
        simp only [f, h1, if_false, h2, hfk]
        omega
  have := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_range, Finset.card_product, Finset.card_range] at this
  rw [hc]; exact this

private lemma table : ∀ n < 170, (n ∈ L ↔ ∀ a ∈ L, a < n → n - a ∉ F) := by decide +kernel

private lemma initial {A : Set ℕ} (hA : IsGreedy A) (n : ℕ) (hn : n < 170) : n ∈ A ↔ n ∈ L := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [hA n, table n hn]
    constructor
    · intro h a ha han
      rw [← fib_iff (by omega)]
      exact h a ((ih a han (by omega)).2 ha) han
    · intro h a ha han
      rw [fib_iff (by omega)]
      exact h a ((ih a han (by omega)).1 ha) han

private lemma evens : 169 ∈ L ∧ ∀ a ∈ L, a < 169 → Even a := by decide +kernel

end FibGreedy

open FibGreedy in
theorem OMA.solution : type_of% @OMA.S_mo_455779_c2.main := by
  refine ⟨⟨_, G_greedy, fun B hB => uniq hB G_greedy⟩, fun A hA =>
    ⟨free hA, upper hA, lower hA, (initial hA 169 (by norm_num)).2 evens.1, fun a ha h => ?_⟩⟩
  exact evens.2 a ((initial hA a (by omega)).1 ha) h
