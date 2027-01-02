import OMAStatements.S_mo_182948_c2

open OMA.S_mo_182948_c2
open scoped Classical
variable {a : ℕ}

private theorem advance (k : ℕ) (t : List (Fin a) → Bool) (x : Fin a) (w : List (Fin a)) :
    hit k t (x :: w) ↔ hit k t w ∨
      ((x :: w).take k).length = k ∧ t ((x :: w).take k) = true := by
  simp only [List.length_take, List.length_cons, min_eq_left_iff]
  constructor
  · rintro ⟨_ | i, h, e⟩
    · exact Or.inr ⟨by simp at h; omega, e⟩
    · exact Or.inl ⟨i, by simp at h; omega, e⟩
  · rintro (⟨i,h,e⟩ | ⟨h,e⟩)
    · exact ⟨i+1, by simp; omega, e⟩
    · exact ⟨0, by simp; omega, e⟩

private theorem rec_eq (b k : ℕ) (t : List (Fin a) → Bool) (n : ℕ) (w : List (Fin a)) :
    countDP b k t n (fun y => w.count y) (w.take k) (decide (hit k t w)) =
    ∑ f : Fin n → Fin a,
      let l := (List.ofFn f).reverse ++ w
      if balanced b l ∧ hit k t l then 1 else 0 := by
  induction n generalizing w with
  | zero => simp [countDP, balanced]
  | succ n ih =>
    rw [countDP, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Fin a)),
      Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro x _
    have hp : (x :: w.take k).take k = (x :: w).take k := by
      cases k with
      | zero => simp
      | succ k => simp [List.take_take]
    have hb : (decide (hit k t w) || (decide (((x :: w).take k).length = k) &&
        t ((x :: w).take k))) = decide (hit k t (x :: w)) := by
      apply Bool.eq_iff_iff.mpr
      simp [advance]
    dsimp only
    rw [hp, hb]
    simpa [List.count_cons, List.ofFn_succ, Fin.consEquiv] using ih (x :: w)

private theorem formula (b k : ℕ) (hk : 0 < k) (t : List (Fin a) → Bool) :
    mass a b (hit k t) = ways b k t := by
  have h : ¬ hit k t [] := by simp [hit, hk.ne']
  simpa [mass, ways, h, Finset.sum_boole] using (rec_eq b k t (a*b) []).symm

private theorem witness (a b : ℕ) :
    ∃ w : List (Fin a), w.length = a*b ∧ balanced b w := by
  induction b with
  | zero => exact ⟨[], by simp, by simp [balanced]⟩
  | succ b ih =>
    obtain ⟨w, hw, hb⟩ := ih
    refine ⟨w ++ List.finRange a, by simp [hw, Nat.mul_succ], ?_⟩
    intro x
    rw [List.count_append, hb x, List.count_eq_one_of_mem (List.nodup_finRange a)
      (List.mem_finRange x)]

private theorem positive (a b : ℕ) : 0 < mass a b (fun _ => True) := by
  obtain ⟨w, hw, hb⟩ := witness a b
  have ex : ∃ f : Fin (a*b) → Fin a, List.ofFn f = w.reverse := by
    have he : w.reverse.length = a*b := by simp [hw]
    rw [← he]
    exact ⟨_, List.ofFn_get _⟩
  obtain ⟨f,hf⟩ := ex
  unfold mass
  exact Finset.card_pos.mpr ⟨f, by simp [hf, hb]⟩

theorem OMA.solution : type_of% @OMA.S_mo_182948_c2.main := by
  intro a b ha hb
  have hz : mass a b (fun _ => True) = ways (a := a) b 1 (fun _ => true) := by
    rw [← formula b 1 (by decide)]
    unfold mass
    congr 1
    ext f
    have h : hit 1 (fun _ => true) (List.ofFn f).reverse :=
      ⟨0, by simp only [List.length_reverse, List.length_ofFn, zero_add]; exact Nat.mul_pos ha hb, rfl⟩
    simp [h]
  dsimp only
  refine ⟨positive a b, hz, ?_, ?_⟩
  · rw [hz, formula b a ha]
  · rw [hz, formula b (2*a) (by omega)]
