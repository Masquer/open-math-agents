import OMAStatements.S_mo_381990
import Mathlib

namespace OMA.MO381990

open OMA.S_mo_381990

open OMA.S_mo_381990

open scoped BigOperators

/-- The vertex where all edges of a letter meet. -/
def hubL (l : Letter) : Vertex := ⟨2 * l.val + 1, by have := l.isLt; omega⟩

theorem hub_endpoint : ∀ a b : Vertex, Adj a b →
    hubL (letter (max a b)) = a ∨ hubL (letter (max a b)) = b := by
  decide

theorem child_of_hub : ∀ a m b : Vertex, Adj a m → Adj m b → a ≠ b →
    (a ≠ 0 ∧ parent a = m) ∨ (b ≠ 0 ∧ parent b = m) := by
  decide

theorem hub_exists (p : OMA.S_mo_381990.Path) (hp : Admissible p) :
    ∃ m : Vertex,
      (∃ i : Fin (p.length + 1), 0 < i.val ∧ i.val < p.length ∧ p.vertex i = m) ∧
      (∃ j : Fin (p.length + 1), p.vertex j ≠ 0 ∧ parent (p.vertex j) = m) := by
  obtain ⟨i, j, hij, hlet⟩ := hp
  have hi : hubL (letter (edge p i)) = p.vertex i.castSucc ∨
      hubL (letter (edge p i)) = p.vertex i.succ := hub_endpoint _ _ (p.adjacent i)
  have hj : hubL (letter (edge p j)) = p.vertex j.castSucc ∨
      hubL (letter (edge p j)) = p.vertex j.succ := hub_endpoint _ _ (p.adjacent j)
  have hh : hubL (letter (edge p i)) = hubL (letter (edge p j)) := congrArg hubL hlet
  rcases hi with hi | hi <;> rcases hj with hj | hj
  · exfalso
    have hk : i.castSucc = j.castSucc := p.injective (hi.symm.trans (hh.trans hj))
    exact hij (Fin.castSucc_injective _ hk)
  · have hk : i.castSucc = j.succ := p.injective (hi.symm.trans (hh.trans hj))
    have hkv : i.val = j.val + 1 := by
      have h := congrArg Fin.val hk
      simpa using h
    refine ⟨p.vertex i.castSucc, ⟨i.castSucc, ?_, ?_, rfl⟩, ?_⟩
    · show 0 < i.val
      omega
    · exact i.isLt
    · have hadj1 : Adj (p.vertex j.castSucc) (p.vertex i.castSucc) := by
        have h := p.adjacent j
        rwa [← hk] at h
      have hadj2 : Adj (p.vertex i.castSucc) (p.vertex i.succ) := p.adjacent i
      have hne : p.vertex j.castSucc ≠ p.vertex i.succ := by
        intro h
        have h' := congrArg Fin.val (p.injective h)
        simp at h'
        omega
      rcases child_of_hub _ _ _ hadj1 hadj2 hne with ⟨h0, hpar⟩ | ⟨h0, hpar⟩
      · exact ⟨j.castSucc, h0, hpar⟩
      · exact ⟨i.succ, h0, hpar⟩
  · have hk : i.succ = j.castSucc := p.injective (hi.symm.trans (hh.trans hj))
    have hkv : i.val + 1 = j.val := by
      have h := congrArg Fin.val hk
      simpa using h
    refine ⟨p.vertex j.castSucc, ⟨j.castSucc, ?_, ?_, rfl⟩, ?_⟩
    · show 0 < j.val
      omega
    · exact j.isLt
    · have hadj1 : Adj (p.vertex i.castSucc) (p.vertex j.castSucc) := by
        have h := p.adjacent i
        rwa [hk] at h
      have hadj2 : Adj (p.vertex j.castSucc) (p.vertex j.succ) := p.adjacent j
      have hne : p.vertex i.castSucc ≠ p.vertex j.succ := by
        intro h
        have h' := congrArg Fin.val (p.injective h)
        simp at h'
        omega
      rcases child_of_hub _ _ _ hadj1 hadj2 hne with ⟨h0, hpar⟩ | ⟨h0, hpar⟩
      · exact ⟨i.castSucc, h0, hpar⟩
      · exact ⟨j.succ, h0, hpar⟩
  · exfalso
    have hk : i.succ = j.succ := p.injective (hi.symm.trans (hh.trans hj))
    exact hij (Fin.succ_injective _ hk)

theorem not_compatible (p q : OMA.S_mo_381990.Path) (hp : Admissible p) (hq : Admissible q) :
    ¬ Compatible p q := by
  rintro ⟨-, hpq, hqp⟩
  obtain ⟨m, ⟨i, hi0, hil, him⟩, ⟨j, hj0, hjm⟩⟩ := hub_exists p hp
  obtain ⟨n, ⟨i', hi0', hil', him'⟩, ⟨j', hj0', hjm'⟩⟩ := hub_exists q hq
  rcases le_total m.val n.val with h | h
  · apply hpq
    unfold Above Anc
    exact ⟨i, j', hi0, hil, hj0', by rw [him, hjm']; exact h⟩
  · apply hqp
    unfold Above Anc
    exact ⟨i', j, hi0', hil', hj0, by rw [him', hjm]; exact h⟩

theorem family_le_one (F : Finset OMA.S_mo_381990.Path) (hF : Family F) : F.card ≤ 1 := by
  rw [Finset.card_le_one]
  intro p hp q hq
  by_contra hne
  exact not_compatible p q (hF.1 p hp) (hF.1 q hq) (hF.2 p hp q hq hne)

/-- The path 0, 1, 2 along the spine. -/
def p0 : OMA.S_mo_381990.Path where
  length := 2
  vertex := ![0, 1, 2]
  injective := by decide
  adjacent := by decide

theorem adm0 : Admissible p0 := by
  unfold Admissible
  exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, by decide⟩

theorem family_one : ∃ F : Finset OMA.S_mo_381990.Path, Family F ∧ F.card = 1 := by
  refine ⟨{p0}, ⟨fun p hp => ?_, fun p hp q hq hne => ?_⟩, Finset.card_singleton p0⟩
  · rw [Finset.mem_singleton] at hp
    rw [hp]
    exact adm0
  · exact absurd ((Finset.mem_singleton.mp hp).trans (Finset.mem_singleton.mp hq).symm) hne

/-- The weights as integers. -/
def weightZ (v : Vertex) (i : Letter) : ℤ :=
  if letter v = i then if v.val < 8 ∧ v.val % 2 = 1 then 1 else -1 else 0

theorem weight_cast (v : Vertex) (i : Letter) : weight v i = (weightZ v i : ℚ) := by
  unfold weight weightZ
  split_ifs <;> simp

theorem leaf_sum_int : ∀ v : Vertex, IsLeaf v → ∀ i : Letter,
    (∑ e : Vertex, if e ≠ 0 ∧ (e = v ∨ e.val ≤ (parent v).val) then weightZ e i else 0) = 0 := by
  decide

theorem leafSum_zero (v : Vertex) (hv : IsLeaf v) : leafSum v = 0 := by
  funext i
  have h2 := congrArg (Int.cast : ℤ → ℚ) (leaf_sum_int v hv i)
  push_cast at h2
  show (∑ e : Vertex, if e ≠ 0 ∧ (e = v ∨ e.val ≤ (parent v).val) then weight e i else 0) = 0
  simp only [weight_cast]
  exact h2

theorem leafSpan_bot : leafSpan = ⊥ := by
  unfold leafSpan
  rw [Submodule.span_eq_bot]
  rintro w ⟨v, hv, rfl⟩
  exact leafSum_zero v hv

theorem main' :
    (∀ i : Letter, (Finset.univ.filter (fun e : Vertex => e ≠ 0 ∧ letter e = i)).card ≤ 3) ∧
    (Finset.univ.filter IsLeaf).card = 4 ∧
    (∀ F : Finset OMA.S_mo_381990.Path, Family F → F.card ≤ 1) ∧
    (∃ F : Finset OMA.S_mo_381990.Path, Family F ∧ F.card = 1) ∧
    (Module.finrank ℚ leafSpan : ℚ) < 4 / 3 - 1 := by
  refine ⟨by decide, by decide, family_le_one, family_one, ?_⟩
  rw [leafSpan_bot, finrank_bot]
  norm_num

end OMA.MO381990

theorem OMA.solution : type_of% @OMA.S_mo_381990.main := by
  exact OMA.MO381990.main'
