import OMAStatements.S_mo_365706
import Mathlib

namespace OMA.MO365706

open OMA.S_mo_365706

theorem count (n m : ℕ) (edges : Fin n → Fin n → Finset (Fin m)) :
    ∑ z, thirdDegree edges z = ∑ x, ∑ y, (edges x y).card := by
  unfold thirdDegree
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Finset.sum_boole, Finset.filter_univ_mem]
  rfl

theorem big (n m : ℕ) (hn : 0 < n) (hm : n ^ 4 < m) (edges : Fin n → Fin n → Finset (Fin m)) (d e : ℕ)
    (h1 : ∀ x, ∑ y, (edges x y).card = d) (h3 : ∀ z, thirdDegree edges z = e) (hd : 0 < d) :
    n ^ 3 < d := by
  have hme : m * e = n * d := by
    have a1 : ∑ z : Fin m, thirdDegree edges z = m * e := by
      rw [Finset.sum_congr rfl (fun z _ => h3 z)]
      simp
    have a2 : ∑ x : Fin n, ∑ y, (edges x y).card = n * d := by
      rw [Finset.sum_congr rfl (fun x _ => h1 x)]
      simp
    rw [← a1, ← a2, count]
  have he : 0 < e := by
    rcases Nat.eq_zero_or_pos e with h0 | h0
    · rw [h0, mul_zero] at hme
      have : 0 < n * d := Nat.mul_pos hn hd
      omega
    · exact h0
  have h5 : m ≤ m * e := Nat.le_mul_of_pos_right m he
  by_contra hcon
  push_neg at hcon
  have h6 : n * d ≤ n * n ^ 3 := Nat.mul_le_mul_left n hcon
  have h7 : n * n ^ 3 = n ^ 4 := by ring
  omega

theorem hall1 (n m : ℕ) (edges : Fin n → Fin n → Finset (Fin m)) (d : ℕ)
    (h1 : ∀ x, ∑ y, (edges x y).card = d) (h2 : ∀ y, ∑ x, (edges x y).card = d) (hd : n ^ 3 < d)
    (S : Finset (Fin n)) :
    S.card ≤ (S.biUnion (fun x => Finset.univ.filter (fun y => n ≤ (edges x y).card))).card := by
  obtain ⟨T, hT⟩ : ∃ T : Finset (Fin n),
      T = S.biUnion (fun x => Finset.univ.filter (fun y => n ≤ (edges x y).card)) := ⟨_, rfl⟩
  rw [← hT]
  have hsplit : ∀ x : Fin n, ∑ y ∈ T, (edges x y).card + ∑ y ∈ Tᶜ, (edges x y).card = d := by
    intro x
    rw [Finset.sum_add_sum_compl]
    exact h1 x
  have htot : ∑ x ∈ S, (∑ y ∈ T, (edges x y).card + ∑ y ∈ Tᶜ, (edges x y).card) = S.card * d := by
    rw [Finset.sum_congr rfl (fun x _ => hsplit x)]
    simp
  rw [Finset.sum_add_distrib] at htot
  have hA : ∑ x ∈ S, ∑ y ∈ T, (edges x y).card ≤ T.card * d := by
    rw [Finset.sum_comm]
    calc ∑ y ∈ T, ∑ x ∈ S, (edges x y).card ≤ ∑ y ∈ T, d := by
          refine Finset.sum_le_sum (fun y _ => ?_)
          rw [← h2 y]
          exact Finset.sum_le_sum_of_subset (Finset.subset_univ S)
      _ = T.card * d := by simp
  have hB : ∑ x ∈ S, ∑ y ∈ Tᶜ, (edges x y).card ≤ n * (n * (n - 1)) := by
    calc ∑ x ∈ S, ∑ y ∈ Tᶜ, (edges x y).card ≤ ∑ x ∈ S, ∑ y ∈ Tᶜ, (n - 1) := by
          refine Finset.sum_le_sum (fun x hx => Finset.sum_le_sum (fun y hy => ?_))
          have hy' : y ∉ T := Finset.mem_compl.mp hy
          have hlt : ¬ n ≤ (edges x y).card := by
            intro hge
            apply hy'
            rw [hT]
            exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hge⟩⟩
          omega
      _ = S.card * (Tᶜ.card * (n - 1)) := by simp
      _ ≤ n * (n * (n - 1)) := by
          have c1 : S.card ≤ n := by
            have := Finset.card_le_univ S
            simpa using this
          have c2 : Tᶜ.card ≤ n := by
            have := Finset.card_le_univ Tᶜ
            simpa using this
          exact Nat.mul_le_mul c1 (Nat.mul_le_mul_right (n - 1) c2)
  have hC : n * (n * (n - 1)) < d := by
    have c3 : n * (n * (n - 1)) ≤ n * (n * n) :=
      Nat.mul_le_mul_left n (Nat.mul_le_mul_left n (Nat.sub_le n 1))
    have c4 : n * (n * n) = n ^ 3 := by ring
    omega
  by_contra hlt
  push_neg at hlt
  have h5 : (T.card + 1) * d ≤ S.card * d := Nat.mul_le_mul_right d hlt
  rw [Nat.add_mul, one_mul] at h5
  omega

theorem main' (n m : ℕ) (hn : 0 < n) (hm : n ^ 4 < m) (edges : Fin n → Fin n → Finset (Fin m)) (d e : ℕ)
    (h1 : ∀ x, ∑ y, (edges x y).card = d) (h2 : ∀ y, ∑ x, (edges x y).card = d)
    (h3 : ∀ z, thirdDegree edges z = e) :
    (0 < d ↔ ∃ (v : Fin n → Fin n) (w : Fin n → Fin m),
      Function.Injective v ∧ Function.Injective w ∧ ∀ x, w x ∈ edges x (v x)) := by
  constructor
  · intro hd
    have hbig := big n m hn hm edges d e h1 h3 hd
    obtain ⟨v, hv, hv2⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
      (fun x : Fin n => Finset.univ.filter (fun y => n ≤ (edges x y).card))).mp
      (fun S => hall1 n m edges d h1 h2 hbig S)
    have hv3 : ∀ x, n ≤ (edges x (v x)).card := fun x => (Finset.mem_filter.mp (hv2 x)).2
    obtain ⟨w, hw, hw2⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
      (fun x : Fin n => edges x (v x))).mp (by
        intro S
        rcases S.eq_empty_or_nonempty with rfl | ⟨x0, hx0⟩
        · simp
        · have c1 : S.card ≤ n := by
            have := Finset.card_le_univ S
            simpa using this
          have c2 : (edges x0 (v x0)).card ≤ (S.biUnion (fun x : Fin n => edges x (v x))).card :=
            Finset.card_le_card (Finset.subset_biUnion_of_mem (fun x : Fin n => edges x (v x)) hx0)
          have c3 := hv3 x0
          omega)
    exact ⟨v, w, hv, hw, hw2⟩
  · rintro ⟨v, w, _, _, hw2⟩
    have hmem := hw2 ⟨0, hn⟩
    have hpos : 0 < (edges ⟨0, hn⟩ (v ⟨0, hn⟩)).card := Finset.card_pos.mpr ⟨_, hmem⟩
    have hle : (edges ⟨0, hn⟩ (v ⟨0, hn⟩)).card ≤ ∑ y, (edges ⟨0, hn⟩ y).card :=
      Finset.single_le_sum (f := fun y => (edges ⟨0, hn⟩ y).card) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ (v ⟨0, hn⟩))
    rw [h1] at hle
    omega

end OMA.MO365706

theorem OMA.solution : type_of% @OMA.S_mo_365706.main := by
  intro n m hn hm edges d e h1 h2 h3
  exact OMA.MO365706.main' n m hn hm edges d e h1 h2 h3
