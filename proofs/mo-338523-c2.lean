import OMAStatements.S_mo_338523_c2
import Mathlib

namespace OMA.MO338523C2

open OMA.S_mo_338523_c2

open OMA.S_mo_338523_c2

theorem V0 : ∀ l : List ℕ, 0 ≤ value l
  | [] => by simp [value]
  | [a] => by simp [value]
  | a :: b :: l => by
    have h := V0 (b :: l)
    simp only [value]
    exact add_nonneg (Nat.cast_nonneg a) (div_nonneg zero_le_one h)

theorem V1 : ∀ l : List ℕ, l ≠ [] → (∀ a ∈ l, 1 ≤ a) → 1 ≤ value l
  | [], hne, _ => absurd rfl hne
  | [a], _, hall => by
    have h : 1 ≤ a := hall a (by simp)
    simp only [value]
    exact_mod_cast h
  | a :: b :: t, _, hall => by
    have h : 1 ≤ a := hall a (by simp)
    have h0 := V0 (b :: t)
    simp only [value]
    have h1 : (1 : ℚ) ≤ a := by exact_mod_cast h
    have h2 : 0 ≤ 1 / value (b :: t) := div_nonneg zero_le_one h0
    linarith

theorem mem_even : ∀ (l : List ℕ) (a : ℕ), a ∈ evenTerms l → a ∈ l
  | [], a, h => by simp [evenTerms] at h
  | [b], a, h => by simpa [evenTerms] using h
  | b :: c :: l, a, h => by
    simp only [evenTerms, List.mem_cons] at h
    rcases h with h | h
    · simp [h]
    · have h' := mem_even l a h
      simp [h']

theorem main' : ¬ (
    ∃ φ : QPos ≃ₜ QPos × QPos, ∀ x : QPos, (x : ℚ) ≠ 1 →
    ∃ l : List ℕ, IsExpansion l x ∧
      ((φ x).1 : ℚ) = value (evenTerms l) ∧ ((φ x).2 : ℚ) = value (oddTerms l)
   ) := by
  rintro ⟨φ, hφ⟩
  have key : ∀ x : QPos, (x : ℚ) ≠ 1 → 1 ≤ ((φ x).2 : ℚ) := by
    intro x hx
    obtain ⟨l, ⟨_, htail, _⟩, _, h2⟩ := hφ x hx
    have hpos : 0 < ((φ x).2 : ℚ) := (φ x).2.2
    rw [h2] at hpos ⊢
    have hall : ∀ a ∈ evenTerms l.tail, 1 ≤ a := fun a ha => htail a (mem_even _ a ha)
    by_cases hnil : evenTerms l.tail = []
    · unfold oddTerms at hpos
      rw [hnil] at hpos
      simp [value] at hpos
    · exact V1 _ hnil hall
  have hx : ∀ q : QPos, (q : ℚ) < 1 →
      ((φ.symm ((⟨1, one_pos⟩ : QPos), q) : QPos) : ℚ) = 1 := by
    intro q hq
    by_contra hne
    have h := key _ hne
    rw [Homeomorph.apply_symm_apply] at h
    exact absurd h (not_le.mpr hq)
  have h2 := hx ⟨1 / 2, by norm_num⟩ (by norm_num)
  have h3 := hx ⟨1 / 3, by norm_num⟩ (by norm_num)
  have heq : φ.symm ((⟨1, one_pos⟩ : QPos), (⟨1 / 2, by norm_num⟩ : QPos)) =
      φ.symm ((⟨1, one_pos⟩ : QPos), (⟨1 / 3, by norm_num⟩ : QPos)) :=
    Subtype.ext (h2.trans h3.symm)
  have h4 := φ.symm.injective heq
  have h5 := congrArg (fun p : QPos × QPos => (p.2 : ℚ)) h4
  norm_num at h5

end OMA.MO338523C2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_338523_c2.main) := by
  exact OMA.MO338523C2.main'
