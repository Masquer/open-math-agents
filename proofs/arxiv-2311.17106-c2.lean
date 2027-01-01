import OMAStatements.S_arxiv_2311_17106_c2
import Mathlib

namespace P231117106
open OMA.S_arxiv_2311_17106_c2 Finset

lemma beads_core {e : ℕ} (S : Finset ℕ) {j : ℕ} (hj : j < e) :
    beads e (core e S) j = beads e S j := by
  have h : {x ∈ core e S | x % e = j} = (range (beads e S j)).image fun l => e * l + j := by
    ext x
    simp only [core, mem_filter, mem_biUnion, mem_range, mem_image]
    constructor
    · rintro ⟨⟨k, hk, l, hl, rfl⟩, hx⟩
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hk] at hx
      subst hx
      exact ⟨l, hl, rfl⟩
    · rintro ⟨l, hl, rfl⟩
      exact ⟨⟨j, hj, l, hl, rfl⟩, by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]⟩
  rw [beads, h, card_image_of_injective, card_range]
  intro a b hab
  have : e * a = e * b := by simpa using hab
  exact Nat.eq_of_mul_eq_mul_left (by omega) this

lemma core_iff {e : ℕ} (S T : Finset ℕ) :
    core e S = core e T ↔ ∀ j < e, beads e S j = beads e T j := by
  constructor
  · intro h j hj
    rw [← beads_core S hj, h, beads_core T hj]
  · intro h
    exact biUnion_congr rfl fun j hj => by rw [h j (mem_range.1 hj)]

/-- Summing over ranks is summing over an initial segment. -/
lemma sum_rank (g : ℕ → ℤ) (A : Finset ℕ) :
    ∑ x ∈ A, g #{y ∈ A | y < x} = ∑ l ∈ range #A, g l := by
  induction A using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have hn : a ∉ s := fun h => lt_irrefl _ (ha a h)
    rw [sum_insert hn, card_insert_of_notMem hn, sum_range_succ, ← ih, add_comm]
    congr 1
    · refine sum_congr rfl fun x hx => ?_
      rw [filter_insert, if_neg (not_lt.2 (ha x hx).le)]
    · rw [filter_insert, if_neg (lt_irrefl _), filter_true_of_mem ha]

lemma level_le {e : ℕ} (he : 0 < e) (S : Finset ℕ) (x : ℕ) : level e S x ≤ x / e := by
  rw [level, ← card_range (x / e)]
  refine card_le_card_of_injOn (· / e) ?_ ?_
  · intro y hy
    obtain ⟨_, h1, h2⟩ := mem_filter.1 (mem_coe.1 hy)
    refine mem_coe.2 (mem_range.2 ?_)
    have a := Nat.div_add_mod y e
    have b := Nat.div_add_mod x e
    have c : e * (y / e) < e * (x / e) := by omega
    exact Nat.lt_of_mul_lt_mul_left c
  · intro y hy z hz hyz
    obtain ⟨_, _, h2⟩ := mem_filter.1 (mem_coe.1 hy)
    obtain ⟨_, _, h3⟩ := mem_filter.1 (mem_coe.1 hz)
    have a := Nat.div_add_mod y e
    have b := Nat.div_add_mod z e
    simp only at hyz
    rw [hyz] at a
    omega

lemma key {e : ℕ} (he : 0 < e) (S : Finset ℕ) (f : ℕ → ℤ) :
    ∑ x ∈ S, f x = ∑ j ∈ range e, ∑ l ∈ range (beads e S j), f (e * l + j) +
      ∑ x ∈ S, ∑ l ∈ Ico (level e S x) (x / e), (f (e * (l + 1) + x % e) - f (e * l + x % e)) := by
  have h1 : ∑ j ∈ range e, ∑ l ∈ range (beads e S j), f (e * l + j) =
      ∑ x ∈ S, f (e * level e S x + x % e) := by
    rw [← sum_fiberwise_of_maps_to (s := S) (t := range e) (g := fun x => x % e)
      (fun x _ => mem_range.2 (Nat.mod_lt x he))]
    refine sum_congr rfl fun j _ => ?_
    rw [beads, ← sum_rank]
    refine sum_congr rfl fun x hx => ?_
    have hx2 := (mem_filter.1 hx).2
    rw [level, hx2, filter_filter]
    simp_rw [and_comm]
  rw [h1, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_Ico_sub (fun l => f (e * l + x % e)) (level_le he S x), Nat.div_add_mod]
  ring

lemma count {e m : ℕ} (he : 0 < e) (S : Finset ℕ) (i : ZMod m) :
    (#{x ∈ S | ((x : ℕ) : ZMod m) = i} : ℤ) =
      ∑ j ∈ range e, ∑ l ∈ range (beads e S j), (if ((e * l + j : ℕ) : ZMod m) = i then 1 else 0) +
      (content e m S (i - e) - content e m S i) := by
  have := key he S fun x => if ((x : ℕ) : ZMod m) = i then 1 else 0
  rw [card_filter]
  push_cast at this ⊢
  rw [this]
  congr 1
  simp only [content, card_filter]
  push_cast
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun l _ => ?_
  congr 1
  refine if_congr ?_ rfl rfl
  rw [eq_sub_iff_add_eq]
  constructor <;> intro h <;> rw [← h] <;> ring

lemma total {e m : ℕ} [NeZero m] (he : 0 < e) (S : Finset ℕ) :
    ((∑ x ∈ S, x : ℕ) : ℤ) = ∑ j ∈ range e, ∑ l ∈ range (beads e S j), ((e * l + j : ℕ) : ℤ) +
      e * ∑ i : ZMod m, (content e m S i : ℤ) := by
  have := key he S fun x => (x : ℤ)
  push_cast at this ⊢
  rw [this]
  congr 1
  simp only [content]
  push_cast
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have h2 := card_eq_sum_card_fiberwise (s := Ico (level e S x) (x / e)) (t := (univ : Finset (ZMod m)))
    (f := fun l => ((e * l + x % e : ℕ) : ZMod m)) (fun _ _ => mem_coe.2 (mem_univ _))
  have h3 : (#(Ico (level e S x) (x / e)) : ℤ) = ∑ i : ZMod m,
      (#{l ∈ Ico (level e S x) (x / e) | ((e * l + x % e : ℕ) : ZMod m) = i} : ℤ) := by
    exact_mod_cast h2
  push_cast at h3
  rw [← h3, ← nsmul_eq_mul', ← sum_const]
  exact sum_congr rfl fun l _ => by ring

lemma beads_zmod {m : ℕ} [NeZero m] (S : Finset ℕ) (i : ZMod m) :
    #{x ∈ S | ((x : ℕ) : ZMod m) = i} = beads m S i.val := by
  rw [beads]
  congr 1
  refine filter_congr fun x _ => ?_
  rw [← ZMod.val_natCast, (ZMod.val_injective m).eq_iff]

lemma iffmain {e m : ℕ} (he : 0 < e) (hm : 0 < m) (hc : Nat.Coprime e m) (S T : Finset ℕ)
    (hs : ∑ x ∈ T, x = ∑ x ∈ S, x) (hcore : core e T = core e S) :
    core m T = core m S ↔ content e m T = content e m S := by
  haveI : NeZero m := ⟨hm.ne'⟩
  rw [core_iff] at hcore
  have hA : ∀ f : ℕ → ℕ → ℤ, ∑ j ∈ range e, ∑ l ∈ range (beads e T j), f j l =
      ∑ j ∈ range e, ∑ l ∈ range (beads e S j), f j l := fun f =>
    sum_congr rfl fun j hj => by rw [hcore j (mem_range.1 hj)]
  constructor
  · intro h
    rw [core_iff] at h
    have hD : ∀ i : ZMod m, (content e m T (i - e) : ℤ) - content e m S (i - e) =
        content e m T i - content e m S i := by
      intro i
      have h1 := count (m := m) he T i
      have h2 := count (m := m) he S i
      rw [beads_zmod, h _ (ZMod.val_lt i), ← beads_zmod, h2, hA] at h1
      linarith
    have hk : ∀ k : ℕ, (content e m T (k * e : ZMod m) : ℤ) - content e m S (k * e : ZMod m) =
        content e m T 0 - content e m S 0 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [← ih, ← hD ((k + 1 : ℕ) * e : ZMod m)]
        have : ((k + 1 : ℕ) * e : ZMod m) - e = k * e := by push_cast; ring
        rw [this]
    have hall : ∀ i : ZMod m, (content e m T i : ℤ) - content e m S i =
        content e m T 0 - content e m S 0 := by
      intro i
      have h3 := hk (i * (e : ZMod m)⁻¹).val
      have h4 : (((i * (e : ZMod m)⁻¹).val : ℕ) : ZMod m) * e = i := by
        rw [ZMod.natCast_zmod_val, mul_assoc, mul_comm _ (e : ZMod m), ZMod.coe_mul_inv_eq_one e hc, mul_one]
      rwa [h4] at h3
    have t1 := total (m := m) he T
    have t2 := total (m := m) he S
    rw [hs, t2, hA] at t1
    have t3 : ∑ i : ZMod m, (content e m T i : ℤ) - ∑ i : ZMod m, (content e m S i : ℤ) = 0 := by
      have : (e : ℤ) ≠ 0 := by exact_mod_cast he.ne'
      have := mul_left_cancel₀ this (add_left_cancel t1)
      linarith
    rw [← sum_sub_distrib, sum_congr rfl fun i _ => hall i, sum_const, card_univ, ZMod.card,
      nsmul_eq_mul, mul_eq_zero] at t3
    have t4 := t3.resolve_left (by exact_mod_cast hm.ne')
    funext i
    have := hall i
    rw [t4] at this
    omega
  · intro h
    rw [core_iff]
    intro j hj
    have h1 := count (m := m) he T (j : ZMod m)
    have h2 := count (m := m) he S (j : ZMod m)
    rw [hA, h, ← h2, beads_zmod, beads_zmod, ZMod.val_natCast, Nat.mod_eq_of_lt hj] at h1
    exact_mod_cast h1

end P231117106

open P231117106 OMA.S_arxiv_2311_17106_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2311_17106_c2.main := by
  intro e m he hm hc S
  constructor
  · ext T
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, (iffmain he hm hc S T h1.2.1 h1.2.2).1 h2.2.2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, h1.1, h1.2.1, (iffmain he hm hc S T h1.2.1 h1.2.2).2 h2⟩
  · ext T
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h2, (iffmain hm he hc.symm S T h2.2.1 h2.2.2).1 h1.2.2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1.1, h1.2.1, (iffmain hm he hc.symm S T h1.2.1 h1.2.2).2 h2⟩, h1⟩
