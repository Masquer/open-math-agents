import OMAStatements.S_mo_417050
import Mathlib

open OMA.S_mo_417050 in
theorem OMA.solution : type_of% @OMA.S_mo_417050.main := by
  intro V T hT
  have hR : ∀ i, dist T.circumcenter (T.points i) = T.circumradius := fun i => by
    rw [dist_comm]
    exact T.dist_circumcenter_eq_circumradius i
  have hv : ∀ v : P, T.circumcenter ∈ voronoiCell V v ↔
      ∀ m ∈ V, m ≠ v → dist T.circumcenter v ≤ dist T.circumcenter m := by
    intro v
    simp only [voronoiCell, halfSpace, Set.mem_iInter, Set.mem_setOf_eq, Finset.mem_erase]
    constructor
    · intro h m hm hne
      exact h m ⟨hne, hm⟩
    · intro h m hm
      exact h m hm.2 hm.1
  have hr : ∀ v : P, T.circumcenter ∈ reducedCell V (Finset.univ.image T.points) v ↔
      ∀ m ∈ V, m ∉ Set.range T.points → dist T.circumcenter v ≤ dist T.circumcenter m := by
    intro v
    simp only [reducedCell, halfSpace, Set.mem_iInter, Set.mem_setOf_eq, Finset.mem_sdiff,
      Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range]
    constructor
    · intro h m hm hn
      exact h m ⟨hm, hn⟩
    · intro h m hm
      exact h m hm.1 hm.2
  have ha : ∀ i, T.circumcenter ∈ voronoiCell V (T.points i) ↔
      T.circumcenter ∈ reducedCell V (Finset.univ.image T.points) (T.points i) := by
    intro i
    rw [hv, hr]
    constructor
    · intro h m hm hn
      exact h m hm (fun e => hn ⟨i, e.symm⟩)
    · intro h m hm hne
      by_cases hmr : m ∈ Set.range T.points
      · obtain ⟨j, rfl⟩ := hmr
        rw [hR i, hR j]
      · exact h m hm hmr
  refine ⟨ha, ?_, ?_, ?_⟩
  · rw [ha 0, ha 1, ha 2]
  · intro i j
    rw [hr, hr, hR i, hR j]
  · intro i
    rw [hr, hR i]
    constructor
    · intro h m hm hn
      rw [dist_comm]
      exact h m hm hn
    · intro h m hm hn
      rw [dist_comm]
      exact h m hm hn
