import OMAStatements.S_mo_181472
import Mathlib

namespace OMA.MO181472

open OMA.S_mo_181472

open OMA.S_mo_181472

theorem five (k : Fin 5) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by
  revert k
  decide

theorem q0_sum {K : Type} [Field K] (x : Vec5 K) :
    quadric0 x = ∑ k : Fin 5, x k * x k := by
  rw [Fin.sum_univ_five]
  rfl

theorem q1_sum {K : Type} [Field K] (lam x : Vec5 K) :
    quadric1 lam x = ∑ k : Fin 5, lam k * (x k * x k) := by
  rw [Fin.sum_univ_five]
  rfl

def testPt {K : Type} [Field K] (i j : Fin 5) (iota : K) : Vec5 K :=
  fun k => if k = i then 1 else if k = j then iota else 0

theorem tp_i {K : Type} [Field K] (i j : Fin 5) (iota : K) : testPt i j iota i = 1 := by
  show (if i = i then (1 : K) else if i = j then iota else 0) = 1
  rw [if_pos rfl]

theorem tp_j {K : Type} [Field K] (i j : Fin 5) (iota : K) (hij : i ≠ j) :
    testPt i j iota j = iota := by
  show (if j = i then (1 : K) else if j = j then iota else 0) = iota
  rw [if_neg (Ne.symm hij), if_pos rfl]

theorem tp_o {K : Type} [Field K] (i j : Fin 5) (iota : K) (k : Fin 5) (hki : k ≠ i)
    (hkj : k ≠ j) : testPt i j iota k = 0 := by
  show (if k = i then (1 : K) else if k = j then iota else 0) = 0
  rw [if_neg hki, if_neg hkj]

theorem pd_of_has5 {K : Type} [Field K] (lam : Vec5 K) (h : HasFiveDistinctDiscRoots lam) :
    PairwiseDistinct lam := by
  obtain ⟨r, -, hroot, hcross⟩ := h
  have hex : ∀ k : Fin 5, ∃ m : Fin 5, (r k).1 + (r k).2 * lam m = 0 := by
    intro k
    have h0 : ((r k).1 + (r k).2 * lam 0) * ((r k).1 + (r k).2 * lam 1) *
        ((r k).1 + (r k).2 * lam 2) * ((r k).1 + (r k).2 * lam 3) *
        ((r k).1 + (r k).2 * lam 4) = 0 := hroot k
    rcases mul_eq_zero.mp h0 with h1 | h1
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · rcases mul_eq_zero.mp h2 with h3 | h3
        · rcases mul_eq_zero.mp h3 with h4 | h4
          · exact ⟨0, h4⟩
          · exact ⟨1, h4⟩
        · exact ⟨2, h3⟩
      · exact ⟨3, h2⟩
    · exact ⟨4, h1⟩
  choose m hm using hex
  have key : ∀ k k' : Fin 5, lam (m k) = lam (m k') → k = k' := by
    intro k k' hl
    by_contra hne
    apply hcross k k' hne
    have e1 := hm k
    have e2 := hm k'
    rw [← hl] at e2
    linear_combination (r k').2 * e1 - (r k).2 * e2
  have minj : Function.Injective m := fun k k' hk => key k k' (congrArg lam hk)
  have msurj : Function.Surjective m := Finite.injective_iff_surjective.mp minj
  intro i j hij hl
  obtain ⟨k, rfl⟩ := msurj i
  obtain ⟨k', rfl⟩ := msurj j
  exact hij (congrArg m (key k k' hl))

theorem has5_of_pd {K : Type} [Field K] (lam : Vec5 K) (h : PairwiseDistinct lam) :
    HasFiveDistinctDiscRoots lam := by
  refine ⟨fun k => (-lam k, 1), fun k => Or.inr ?_, fun k => ?_, fun i j hij => ?_⟩
  · show (1 : K) ≠ 0
    exact one_ne_zero
  · show (-lam k + 1 * lam 0) * (-lam k + 1 * lam 1) * (-lam k + 1 * lam 2) *
      (-lam k + 1 * lam 3) * (-lam k + 1 * lam 4) = 0
    rcases five k with rfl | rfl | rfl | rfl | rfl <;> ring
  · show -lam i * 1 - 1 * -lam j ≠ 0
    intro h0
    exact h i j hij (by linear_combination -h0)

theorem smooth_of_pd {K : Type} [Field K] (lam : Vec5 K) (h2 : (2 : K) ≠ 0)
    (h : PairwiseDistinct lam) : IsSmoothBaseLocus lam := by
  intro x hx
  obtain ⟨⟨i, hi⟩, hq0, -⟩ := hx
  have hj : ∃ j : Fin 5, j ≠ i ∧ x j ≠ 0 := by
    by_contra hno
    have hz : ∀ j : Fin 5, j ≠ i → x j = 0 := by
      intro j hji
      by_contra hxj
      exact hno ⟨j, hji, hxj⟩
    have hs : ∑ k : Fin 5, x k * x k = x i * x i := by
      apply Finset.sum_eq_single i
      · intro j _ hji
        rw [hz j hji, mul_zero]
      · intro hni
        exact absurd (Finset.mem_univ i) hni
    rw [q0_sum, hs] at hq0
    exact hi (mul_self_eq_zero.mp hq0)
  obtain ⟨j, hji, hxj⟩ := hj
  refine ⟨i, j, ?_⟩
  show (2 * x i) * (2 * lam j * x j) - (2 * x j) * (2 * lam i * x i) ≠ 0
  have e : (2 * x i) * (2 * lam j * x j) - (2 * x j) * (2 * lam i * x i) =
      2 * 2 * (x i * x j) * (lam j - lam i) := by ring
  rw [e]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h2) (mul_ne_zero hi hxj))
    (sub_ne_zero.mpr (h j i hji))

theorem pd_of_smooth {K : Type} [Field K] (lam : Vec5 K) (iota : K)
    (hiota : iota * iota = -1) (hs : IsSmoothBaseLocus lam) : PairwiseDistinct lam := by
  intro i j hij hl
  have s0 : ∑ k : Fin 5, testPt i j iota k * testPt i j iota k =
      testPt i j iota i * testPt i j iota i + testPt i j iota j * testPt i j iota j := by
    apply Finset.sum_eq_add i j hij
    · intro c _ hc
      rw [tp_o i j iota c hc.1 hc.2, mul_zero]
    · intro hni
      exact absurd (Finset.mem_univ i) hni
    · intro hnj
      exact absurd (Finset.mem_univ j) hnj
  have s1 : ∑ k : Fin 5, lam k * (testPt i j iota k * testPt i j iota k) =
      lam i * (testPt i j iota i * testPt i j iota i) +
        lam j * (testPt i j iota j * testPt i j iota j) := by
    apply Finset.sum_eq_add i j hij
    · intro c _ hc
      rw [tp_o i j iota c hc.1 hc.2, mul_zero, mul_zero]
    · intro hni
      exact absurd (Finset.mem_univ i) hni
    · intro hnj
      exact absurd (Finset.mem_univ j) hnj
  have q0 : quadric0 (testPt i j iota) = 0 := by
    rw [q0_sum, s0, tp_i, tp_j i j iota hij]
    linear_combination hiota
  have q1 : quadric1 lam (testPt i j iota) = 0 := by
    rw [q1_sum, s1, tp_i, tp_j i j iota hij]
    linear_combination hl + lam j * hiota
  have hp : IsProjectivePoint (testPt i j iota) := by
    refine ⟨i, ?_⟩
    rw [tp_i]
    exact one_ne_zero
  obtain ⟨a, b, hab⟩ := hs (testPt i j iota) ⟨hp, q0, q1⟩
  apply hab
  show (2 * testPt i j iota a) * (2 * lam b * testPt i j iota b) -
    (2 * testPt i j iota b) * (2 * lam a * testPt i j iota a) = 0
  have cls : ∀ c : Fin 5, testPt i j iota c = 0 ∨ lam c = lam i := by
    intro c
    by_cases hci : c = i
    · exact Or.inr (by rw [hci])
    · by_cases hcj : c = j
      · exact Or.inr (by rw [hcj, hl])
      · exact Or.inl (tp_o i j iota c hci hcj)
  rcases cls a with ha | ha
  · rw [ha]
    ring
  · rcases cls b with hb | hb
    · rw [hb]
      ring
    · rw [ha, hb]
      ring

theorem slq (i : Fin 5) : smoothLamQ i = ((i : ℕ) : ℚ) := by
  rcases five i with rfl | rfl | rfl | rfl | rfl
  · show (0 : ℚ) = ((0 : ℕ) : ℚ)
    norm_num
  · show (1 : ℚ) = ((1 : ℕ) : ℚ)
    norm_num
  · show (2 : ℚ) = ((2 : ℕ) : ℚ)
    norm_num
  · show (3 : ℚ) = ((3 : ℕ) : ℚ)
    norm_num
  · show (4 : ℚ) = ((4 : ℕ) : ℚ)
    norm_num

theorem main' : 
    (∀ (K : Type) [Field K] (lam : Vec5 K),
      HasFiveDistinctDiscRoots lam ↔ PairwiseDistinct lam) ∧
    (∀ (K : Type) [Field K] (lam : Vec5 K),
      (2 : K) ≠ 0 -> HasFiveDistinctDiscRoots lam -> IsSmoothBaseLocus lam) ∧
    (∀ (K : Type) [Field K] (lam : Vec5 K) (iota : K),
      (2 : K) ≠ 0 -> iota * iota = -1 ->
      (IsSmoothBaseLocus lam ↔ HasFiveDistinctDiscRoots lam) ∧
      (IsSmoothBaseLocus lam ↔ PairwiseDistinct lam)) ∧
    ((HasFiveDistinctDiscRoots smoothLamQ ∧ IsSmoothBaseLocus smoothLamQ) ∧
      (∀ (K : Type) [Field K] (iota : K),
        (2 : K) ≠ 0 -> iota * iota = -1 -> ¬ IsSmoothBaseLocus (singularLam K)))
    := by
  refine ⟨fun K _ lam => ⟨pd_of_has5 lam, has5_of_pd lam⟩,
    fun K _ lam h2 h => smooth_of_pd lam h2 (pd_of_has5 lam h),
    fun K _ lam iota h2 hiota =>
      ⟨⟨fun h => has5_of_pd lam (pd_of_smooth lam iota hiota h),
          fun h => smooth_of_pd lam h2 (pd_of_has5 lam h)⟩,
        ⟨pd_of_smooth lam iota hiota, smooth_of_pd lam h2⟩⟩, ?_⟩
  have pdQ : PairwiseDistinct smoothLamQ := by
    intro i j hij h
    rw [slq, slq] at h
    exact hij (Fin.ext (Nat.cast_injective h))
  refine ⟨⟨has5_of_pd _ pdQ, smooth_of_pd _ (by norm_num) pdQ⟩, ?_⟩
  intro K _ iota _ hiota hs
  exact pd_of_smooth _ iota hiota hs 0 1 (by decide) rfl

end OMA.MO181472

theorem OMA.solution : type_of% @OMA.S_mo_181472.main := by
  exact OMA.MO181472.main'
