import OMAStatements.S_mo_378139
import Mathlib

namespace OMA.MO378139

open OMA.S_mo_378139

open OMA.S_mo_378139

theorem main' : 
    ∀ A : ℕ → Set ℕ,
      (∀ n, (A n).Infinite) →
      (∀ i j, i ≠ j → (A i ∩ A j).Finite) →
        ∃ B : Set ℕ, (∀ n, (A n ∩ B).Infinite) ∧ (∀ n, ¬ A n ⊆ B)
    := by
  intro A hA hfin
  have hex : ∀ m, ∃ x, x ∈ A m ∧ ∀ i, i < m → x ∉ A i := by
    intro m
    have hT : (⋃ i ∈ Set.Iio m, (A i ∩ A m)).Finite :=
      Set.Finite.biUnion (Set.finite_Iio m) (fun i hi => hfin i m (ne_of_lt (Set.mem_Iio.mp hi)))
    obtain ⟨x, hx1, hx2⟩ := ((hA m).sdiff hT).nonempty
    refine ⟨x, hx1, fun i hi hxi => hx2 ?_⟩
    exact Set.mem_biUnion (Set.mem_Iio.mpr hi) ⟨hxi, hx1⟩
  choose b hb1 hb2 using hex
  refine ⟨{x | ∀ m, x ≠ b m}, ?_, ?_⟩
  · intro n
    have hfinite : (b '' Set.Iic n).Finite := (Set.finite_Iic n).image b
    refine ((hA n).sdiff hfinite).mono ?_
    rintro x ⟨hx1, hx2⟩
    refine ⟨hx1, fun m hm => ?_⟩
    by_cases hmn : m ≤ n
    · exact hx2 ⟨m, hmn, hm.symm⟩
    · exact hb2 m n (by omega) (hm ▸ hx1)
  · intro n hsub
    exact hsub (hb1 n) n rfl

end OMA.MO378139

theorem OMA.solution : type_of% @OMA.S_mo_378139.main := by
  exact OMA.MO378139.main'
