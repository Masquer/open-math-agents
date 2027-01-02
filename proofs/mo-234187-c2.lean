import OMAStatements.S_mo_234187_c2

open OMA.S_mo_234187_c2

namespace TranslationExample

noncomputable section

def T (u : ℝ) : SL :=
  ⟨!![1, (u : ℂ); 0, 1], by simp [Matrix.det_fin_two]⟩

lemma T_zero : T 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [T]

lemma T_add (u v : ℝ) : T u * T v = T (u + v) := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [T, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

lemma T_inv (u : ℝ) : (T u)⁻¹ = T (-u) := by
  apply inv_eq_of_mul_eq_one_right
  rw [T_add, add_neg_cancel, T_zero]

lemma upper (u : ℝ) : ‖T u 0 1‖ = |u| := by
  change ‖(u : ℂ)‖ = |u|
  rw [Complex.norm_real, Real.norm_eq_abs]

lemma T_ne {u : ℝ} (h : 0 < u) : T u ≠ 1 := by
  intro he
  have hh := upper u
  rw [he, abs_of_pos h] at hh
  simp at hh
  linarith

lemma size_T (u : ℝ) : frobSq (T u) = 2 + u ^ 2 := by
  simp [frobSq, Fin.sum_univ_two, T, Complex.norm_real, Real.norm_eq_abs]
  ring

def gens (t : ℚ) (i : Fin 2) : SL := if i = 0 then T 1 else T (2 + (t : ℝ))

def groupAt (t : ℚ) := Subgroup.closure (Set.range (gens t))

lemma in_group (t : ℚ) (i : Fin 2) : gens t i ∈ groupAt t :=
  Subgroup.subset_closure (Set.mem_range_self i)

lemma small_mem (t : ℚ) : T (t : ℝ) ∈ groupAt t := by
  have h := (groupAt t).mul_mem (in_group t 1)
    ((groupAt t).inv_mem ((groupAt t).mul_mem (in_group t 0) (in_group t 0)))
  norm_num [gens, T_add, T_inv] at h
  convert h using 2

lemma grid {t : ℚ} {d : ℕ} (hd : 0 < d) (ht : t = 0 ∨ (t : ℝ) = 1 / d)
    {x : SL} (hx : x ∈ groupAt t) : ∃ z : ℤ, x = T ((z : ℝ) / d) := by
  have hd' : (d : ℝ) ≠ 0 := by positivity
  refine Subgroup.closure_induction (k := Set.range (gens t))
    (p := fun y _ => ∃ z : ℤ, y = T ((z : ℝ) / d)) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨i, rfl⟩
    unfold gens
    split
    · exact ⟨d, by simp [hd']⟩
    · rcases ht with h | h
      · refine ⟨2 * (d : ℤ), ?_⟩
        rw [h]
        congr 1
        push_cast
        field_simp
        ring
      · refine ⟨2 * (d : ℤ) + 1, ?_⟩
        rw [h]
        congr 1
        push_cast
        field_simp
  · exact ⟨0, by simp [T_zero]⟩
  · rintro _ _ _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, by rw [T_add, Int.cast_add, add_div]⟩
  · rintro _ _ ⟨a, rfl⟩
    exact ⟨-a, by rw [T_inv, Int.cast_neg, neg_div]⟩

lemma grid_gap {t : ℚ} {d : ℕ} (hd : 0 < d) (ht : t = 0 ∨ (t : ℝ) = 1 / d)
    {x : SL} (hx : x ∈ groupAt t) (hne : x ≠ 1) : 1 / (d : ℝ) ≤ ‖x 0 1‖ := by
  obtain ⟨z, rfl⟩ := grid hd ht hx
  have hz : z ≠ 0 := by
    rintro rfl
    simp [T_zero] at hne
  rw [upper, abs_div, abs_of_pos (show (0 : ℝ) < d by positivity)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Int.one_le_abs hz

lemma is_discrete {t : ℚ} {d : ℕ} (hd : 0 < d) (ht : t = 0 ∨ (t : ℝ) = 1 / d) :
    DiscreteTopology (groupAt t) := by
  rw [discreteTopology_iff_isOpen_singleton_one]
  have eq : ({1} : Set (groupAt t)) =
      {x | ‖(x.val : SL) 0 1‖ < 1 / (d : ℝ)} := by
    ext x
    change x = 1 ↔ ‖(x.val : SL) 0 1‖ < 1 / (d : ℝ)
    constructor
    · rintro rfl
      simp
      positivity
    · intro h
      by_contra hn
      exact (not_lt_of_ge (grid_gap hd ht x.property (fun e => hn (Subtype.ext e)))) h
  rw [eq]
  apply isOpen_lt _ continuous_const
  fun_prop

def sample (q : ℚ) : Sample := ((1,0), (q,0), (0,0), (1,0))

def input (m : ℕ) (t : ℚ) (r : ℕ) (i : Fin 2) : Sample :=
  if i = 0 then sample 1 else sample (2 + if r < m then 0 else t)

lemma sample_ok (p : ℕ) (q u : ℚ) (h : |(q : ℝ) - (u : ℝ)| ≤ 1 / ((p : ℝ) + 1)) :
    Approx p (sample q) (T (u : ℝ)) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [sample, entry, value, T]
  all_goals first | positivity | simpa [← Real.norm_eq_abs, ← Complex.norm_real] using h

lemma input_ok (m : ℕ) (t : ℚ) (ht : |(t : ℝ)| ≤ 1 / ((m : ℝ) + 1)) :
    Names (input m t) (gens t) := by
  intro r i
  unfold input gens
  split
  · rw [← Rat.cast_one (α := ℝ)]
    apply sample_ok r 1 1
    rw [sub_self, abs_zero]
    positivity
  · rw [show (2 : ℝ) + t = ((2 + t : ℚ) : ℝ) by push_cast; rfl]
    apply sample_ok
    split
    · rename_i h
      push_cast
      simp only [add_zero, sub_add_cancel_left, abs_neg]
      exact ht.trans (one_div_le_one_div_of_le (by positivity) (by gcongr))
    · rw [sub_self, abs_zero]
      positivity

lemma same_read (A : Machine) (m : ℕ) (t : ℚ) :
    run A (input m t) 0 7 m = run A (input 0 0) 0 7 m := by
  have h : ∀ r ∈ List.range m, input m t r = input 0 0 r := by
    intro r hr
    funext i
    simp [input, List.mem_range.mp hr]
  unfold run
  congr 4
  apply List.map_congr_left
  intro r hr
  rw [h r hr]

lemma nonempty_first {t : ℚ} {L : ℕ → List SL} (h : OrderedLayers (groupAt t) L) :
    L 0 ≠ [] := by
  have h1 : T 1 ∈ groupAt t := in_group t 0
  obtain ⟨j, hj⟩ := (h.1 (T 1)).mpr ⟨h1, T_ne one_pos⟩
  exact h.2.2.1 0 j (Nat.zero_le _) (List.ne_nil_of_mem hj)

lemma short_first {t : ℚ} {d : ℕ} (hd : 0 < d) (ht : (t : ℝ) = 1 / d)
    {L : ℕ → List SL} (h : OrderedLayers (groupAt t) L)
    {y : SL} (hy : y ∈ L 0) : ‖y 0 1‖ ≤ 1 / (d : ℝ) := by
  have pos : (0 : ℝ) < t := by rw [ht]; positivity
  obtain ⟨j, hj⟩ := (h.1 _).mpr ⟨small_mem t, T_ne pos⟩
  have hle := (h.2.2.2 0 j y hy _ hj).mp (Nat.zero_le _)
  obtain ⟨z, rfl⟩ := grid hd (Or.inr ht) ((h.1 _).mp ⟨0, hy⟩).1
  rw [size_T, size_T] at hle
  rw [upper, ← ht]
  exact abs_le.mpr (abs_le_of_sq_le_sq' (by linarith) pos.le)

lemma incompatible {x y : SL} {s : Sample} (hx : 1 ≤ ‖x 0 1‖)
    (hy : ‖y 0 1‖ ≤ 1 / 2) (a : Approx 7 s x) (b : Approx 7 s y) : False := by
  have ha := norm_sub_norm_le (x 0 1) (value (entry s 0 1))
  rw [norm_sub_rev] at ha
  have hb := norm_sub_norm_le (value (entry s 0 1)) (y 0 1)
  have ax := a 0 1
  have by' := b 0 1
  norm_num at ax by'
  linarith

end

end TranslationExample

open TranslationExample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_234187_c2.main) := by
  rintro ⟨A, _, works⟩
  obtain ⟨L, hL, hA⟩ := works 2 (gens 0)
    (is_discrete (d := 1) one_pos (Or.inl rfl))
    (input 0 0) (input_ok 0 0 (by norm_num))
  obtain ⟨m, out, hm⟩ := (hA 0 7).1 (nonempty_first hL)
  have rep := (hA 0 7).2 m out hm
  obtain ⟨x, xs, ex⟩ := List.ne_nil_iff_exists_cons.mp (nonempty_first hL)
  have hx : x ∈ L 0 := by simp [ex]
  obtain ⟨hxG, hx1⟩ := (hL.1 x).mp ⟨0, hx⟩
  have big : 1 ≤ ‖x 0 1‖ := by
    simpa using grid_gap (d := 1) one_pos (Or.inl rfl) hxG hx1
  rw [ex] at rep
  obtain ⟨c, cs, ⟨s, hs, hsx⟩, _, rfl⟩ := List.forall₂_cons_right_iff.mp rep
  -- 读取 m 项后已作答。选择细网格，使前 m 项仍是合法的输入近似。
  let d := m + 2
  let t : ℚ := 1 / (d : ℚ)
  have hd : 0 < d := by unfold d; omega
  have ht : (t : ℝ) = 1 / d := by simp [t]
  have close : |(t : ℝ)| ≤ 1 / ((m : ℝ) + 1) := by
    rw [ht, abs_of_pos (by positivity)]
    apply one_div_le_one_div_of_le (by positivity)
    unfold d
    push_cast
    linarith
  obtain ⟨K, hK, hB⟩ := works 2 (gens t) (is_discrete hd (Or.inr ht))
    (input m t) (input_ok m t close)
  have rep' := (hB 0 7).2 m (c :: cs) ((same_read A m t).trans hm)
  obtain ⟨y, ys, ⟨s', hs', hsy⟩, _, ey⟩ := List.forall₂_cons_left_iff.mp rep'
  have hy : y ∈ K 0 := by simp [ey]
  have tiny : ‖y 0 1‖ ≤ 1 / 2 := by
    apply (short_first hd ht hK hy).trans
    apply one_div_le_one_div_of_le (by norm_num)
    unfold d
    push_cast
    simp
  have eq : s' = s := Encodable.encode_injective (hs'.trans hs.symm)
  subst s'
  exact incompatible big tiny hsx hsy
