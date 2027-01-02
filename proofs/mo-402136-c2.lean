import OMAStatements.S_mo_402136_c2
import Mathlib

namespace Ruzsa402136

open OMA.S_mo_402136_c2
open scoped Pointwise

lemma act_single (π : Equiv.Perm (ℕ × Bool)) (a : ℕ × Bool) (z : ℤ) :
    act π (Finsupp.single a z) = Finsupp.single (π a) z := by
  simp [act, Finsupp.domCongr]

lemma act_support (v : V) (π : Equiv.Perm (ℕ × Bool)) (h : Fixes (v.support.image Prod.fst) π) :
    act π v = v := by
  classical
  have h1 : act π v = act π (v.sum fun a z => Finsupp.single a z) := by rw [Finsupp.sum_single]
  rw [h1, Finsupp.sum, map_sum]
  conv_rhs => rw [← Finsupp.sum_single v, Finsupp.sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [act_single, h.2 a (Finset.mem_image_of_mem _ ha)]

/-- Swap the two atoms of every pair outside `E`. -/
def swapOut (E : Finset ℕ) : Equiv.Perm (ℕ × Bool) where
  toFun a := if a.1 ∈ E then a else (a.1, !a.2)
  invFun a := if a.1 ∈ E then a else (a.1, !a.2)
  left_inv a := by by_cases h : a.1 ∈ E <;> simp [h]
  right_inv a := by by_cases h : a.1 ∈ E <;> simp [h]

lemma swapOut_apply (E : Finset ℕ) (a) : swapOut E a = if a.1 ∈ E then a else (a.1, !a.2) := rfl

lemma swapOut_fixes (E : Finset ℕ) : Fixes E (swapOut E) := by
  refine ⟨fun a => ?_, fun a ha => ?_⟩
  · by_cases h : a.1 ∈ E <;> simp [swapOut_apply, h]
  · simp [swapOut_apply, ha]

lemma mem_of_swapOut_eq {E : Finset ℕ} {a} (h : swapOut E a = a) : a.1 ∈ E := by
  by_contra hn
  rw [swapOut_apply, if_neg hn] at h
  have := congrArg Prod.snd h
  simp at this

/-- The set of atoms in `V`. -/
def atoms : Set V := Set.range fun a : ℕ × Bool => Finsupp.single a (1 : ℤ)

lemma atoms_inv (π : Equiv.Perm (ℕ × Bool)) : act π '' atoms = atoms := by
  ext v
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨π a, (act_single π a 1).symm⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_, ⟨π.symm a, rfl⟩, by simp [act_single]⟩

lemma exists_inj (A B C : Set V) : ∃ f, IsRuzsaInjection A B C f := by
  classical
  have hc : ∀ x : V, ∃ q : V × V, x ∈ B - C → q.1 ∈ B ∧ q.2 ∈ C ∧ q.1 - q.2 = x := by
    intro x
    by_cases hx : x ∈ B - C
    · obtain ⟨b, hb, c, hc, h⟩ := Set.mem_sub.1 hx
      exact ⟨(b, c), fun _ => ⟨hb, hc, h⟩⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose s hs using hc
  refine ⟨fun p => (p.1 - (s p.2).1, p.1 - (s p.2).2), ?_, ?_⟩
  · rintro ⟨a, x⟩ ⟨ha, hx⟩
    exact ⟨Set.sub_mem_sub ha (hs x hx).1, Set.sub_mem_sub ha (hs x hx).2.1⟩
  · rintro ⟨a, x⟩ ⟨ha, hx⟩ ⟨a', x'⟩ ⟨ha', hx'⟩ h
    simp only [Prod.mk.injEq] at h
    have hxx : x = x' := by
      rw [← (hs x hx).2.2, ← (hs x' hx').2.2]
      have e1 : (s x).1 - (s x).2 = (a - (s x).2) - (a - (s x).1) := by abel
      have e2 : (s x').1 - (s x').2 = (a' - (s x').2) - (a' - (s x').1) := by abel
      rw [e1, e2]
      exact congrArg₂ (· - ·) h.2 h.1
    subst hxx
    have := h.1
    simp only [sub_left_inj] at this
    rw [this]

/-- The sum of the two atoms of pair `n`. -/
noncomputable def both (n : ℕ) : V := Finsupp.single (n, false) 1 + Finsupp.single (n, true) 1

lemma both_inj : Function.Injective both := by
  intro n m h
  by_contra hne
  have := DFunLike.congr_fun h (n, false)
  simp [both, Finsupp.single_apply, hne, Ne.symm hne] at this

lemma both_mem (n : ℕ) : both n ∈ atoms - (-atoms) := by
  refine Set.mem_sub.2 ⟨_, ⟨(n, false), rfl⟩, -Finsupp.single (n, true) 1, ?_, ?_⟩
  · simp [atoms]
  · simp [both]

lemma act_both (E : Finset ℕ) (n : ℕ) : act (swapOut E) (both n) = both n := by
  by_cases h : n ∈ E
  · simp [both, act_single, swapOut_apply, h]
  · simp [both, act_single, swapOut_apply, h, add_comm]

lemma no_supported (f : V × V → V × V) (E : Finset ℕ)
    (hf : IsRuzsaInjection {0} atoms (-atoms) f)
    (hE : SupportedBy (({0} : Set V) ×ˢ (atoms - (-atoms))) f E) : False := by
  classical
  let F : Finset V := (E ×ˢ (Finset.univ : Finset Bool)).image fun a => Finsupp.single a (1 : ℤ)
  let F' : Finset (V × V) := (F ×ˢ F).image fun p => (-p.1, p.2)
  have hmem : ∀ n : ℕ, ((0 : V), both n) ∈ ({0} : Set V) ×ˢ (atoms - (-atoms)) :=
    fun n => ⟨rfl, both_mem n⟩
  have hm : ∀ n : ℕ, f (0, both n) ∈ (F' : Set (V × V)) := by
    intro n
    have h1 := hE _ (swapOut_fixes E) _ (hmem n)
    simp only [act_both, map_zero] at h1
    obtain ⟨hy, hz⟩ := hf.1 (hmem n)
    obtain ⟨z0, hz0, y, ⟨a, rfl⟩, hya⟩ := Set.mem_sub.1 hy
    obtain ⟨z1, hz1, z, hz', hzb⟩ := Set.mem_sub.1 hz
    obtain ⟨b, hb⟩ : ∃ b : ℕ × Bool, Finsupp.single b (1 : ℤ) = -z := by simpa [atoms] using hz'
    rw [Set.mem_singleton_iff] at hz0 hz1
    subst hz0 hz1
    rw [zero_sub] at hya hzb
    rw [← hb] at hzb
    have h2 := congrArg Prod.fst h1
    have h3 := congrArg Prod.snd h1
    simp only [← hya, ← hzb, map_neg, act_single, neg_inj] at h2 h3
    have ha : a.1 ∈ E := mem_of_swapOut_eq
      (Finsupp.single_left_injective (one_ne_zero : (1 : ℤ) ≠ 0) h2).symm
    have hb' : b.1 ∈ E := mem_of_swapOut_eq
      (Finsupp.single_left_injective (one_ne_zero : (1 : ℤ) ≠ 0) h3).symm
    simp only [F', F, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product,
      Finset.mem_image, Finset.mem_univ, and_true]
    exact ⟨(Finsupp.single a 1, Finsupp.single b 1), ⟨⟨a, ha, rfl⟩, ⟨b, hb', rfl⟩⟩,
      Prod.ext hya hzb⟩
  have hinj : Function.Injective fun n : ℕ => f (0, both n) := by
    intro n m h
    exact both_inj (congrArg Prod.snd (hf.2 (hmem n) (hmem m) h))
  exact Set.infinite_range_of_injective hinj
    (F'.finite_toSet.subset (Set.range_subset_iff.2 hm))

end Ruzsa402136

open Ruzsa402136 OMA.S_mo_402136_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_402136_c2.main := by
  refine ⟨fun v => ⟨_, fun π h => act_support v π h⟩, {0}, atoms, -atoms, ⟨0, rfl⟩, ⟨_, ⟨(0, false), rfl⟩⟩,
    ⟨-Finsupp.single (0, false) 1, by simp [atoms]⟩, fun π _ => ⟨by simp, atoms_inv π, ?_⟩,
    exists_inj _ _ _, ?_⟩
  · conv_rhs => rw [← atoms_inv π]
    exact Set.image_neg_of_apply_neg_eq_neg fun x _ => map_neg _ _
  · rintro ⟨f, E, hf, hE⟩
    exact no_supported f E hf hE
