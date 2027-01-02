import OMAStatements.S_oeis_a191790_c3

/-!
The second recurrence for the path count follows by differentiating the
first-order equation for `G`. The path-count identity and first-order
equation are from `oeis-a191790-c2`.
-/

namespace OMA.P_oeis_a191790_c3

open OMA.S_oeis_a191790_c3 PowerSeries

lemma W_nil (h : ℕ) : IsLeftFactor h [] := by simp [IsLeftFactor]

lemma W_U (h : ℕ) (p : List Step) : IsLeftFactor h (Step.U :: p) ↔ IsLeftFactor (h + 1) p := by
  simp [IsLeftFactor]

lemma W_D0 (p : List Step) : ¬ IsLeftFactor 0 (Step.D :: p) := by simp [IsLeftFactor]

lemma W_D (h : ℕ) (p : List Step) : IsLeftFactor (h + 1) (Step.D :: p) ↔ IsLeftFactor h p := by
  simp [IsLeftFactor]

/-- All step lists of length `n`. -/
def ws : ℕ → List (List Step)
  | 0 => [[]]
  | (n + 1) => (ws n).map (List.cons Step.U) ++ (ws n).map (List.cons Step.D)

lemma mem_ws : ∀ (n : ℕ) (p : List Step), p ∈ ws n ↔ p.length = n
  | 0, p => by cases p <;> simp [ws]
  | (n + 1), [] => by simp [ws]
  | (n + 1), (x :: q) => by
    have ih := mem_ws n q
    cases x <;> simp [ws, ih]

theorem nodup_ws : ∀ n, (ws n).Nodup
  | 0 => by simp [ws]
  | (n + 1) => by
    have h0 := nodup_ws n
    simp only [ws]
    refine List.Nodup.append (h0.map List.cons_injective) (h0.map List.cons_injective) ?_
    simp [List.disjoint_left]


/-- Having gone up `k` steps from the axis, the rest of a pyramid: U^m D^(m+k). -/
def Asc (k : ℕ) (p : List Step) : Prop :=
  ∃ m : ℕ, p.take (2 * m + k) = List.replicate m Step.U ++ List.replicate (m + k) Step.D

/-- The last `r` steps of a pyramid: D^r. -/
def Desc (r : ℕ) (p : List Step) : Prop := p.take r = List.replicate r Step.D

lemma pyr_D (p : List Step) : ¬ IsPyr (Step.D :: p) := by
  rintro ⟨j, hj, h⟩
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, List.take_succ_cons, List.replicate_succ,
    List.cons_append] at h
  simp at h

lemma pyr_U (p : List Step) : IsPyr (Step.U :: p) ↔ Asc 1 p := by
  constructor
  · rintro ⟨j, hj, h⟩
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, List.take_succ_cons, List.replicate_succ,
      List.cons_append, List.cons_inj_right] at h
    exact ⟨m, h⟩
  · rintro ⟨m, h⟩
    refine ⟨m + 1, by omega, ?_⟩
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, List.take_succ_cons, List.replicate_succ,
      List.cons_append, h]

lemma asc_U (k : ℕ) (p : List Step) : Asc (k + 1) (Step.U :: p) ↔ Asc (k + 1 + 1) p := by
  constructor
  · rintro ⟨m, h⟩
    rcases m with _ | m
    · rw [show 2 * 0 + (k + 1) = k + 1 by ring, List.take_succ_cons] at h
      simp [List.replicate_succ] at h
    · rw [show 2 * (m + 1) + (k + 1) = (2 * m + (k + 1 + 1)) + 1 by ring, List.take_succ_cons,
        List.replicate_succ, List.cons_append, List.cons_inj_right] at h
      exact ⟨m, by rw [h, show m + 1 + (k + 1) = m + (k + 1 + 1) by ring]⟩
  · rintro ⟨m, h⟩
    refine ⟨m + 1, ?_⟩
    rw [show 2 * (m + 1) + (k + 1) = (2 * m + (k + 1 + 1)) + 1 by ring, List.take_succ_cons,
      List.replicate_succ, List.cons_append, h, show m + 1 + (k + 1) = m + (k + 1 + 1) by ring]

lemma asc_D (k : ℕ) (p : List Step) : Asc (k + 1) (Step.D :: p) ↔ Desc k p := by
  constructor
  · rintro ⟨m, h⟩
    rcases m with _ | m
    · rw [show 2 * 0 + (k + 1) = k + 1 by ring, List.take_succ_cons] at h
      simp only [List.replicate_zero, List.nil_append, List.replicate_succ,
        List.cons_inj_right] at h
      exact h
    · rw [show 2 * (m + 1) + (k + 1) = (2 * m + 1 + (k + 1)) + 1 by ring, List.take_succ_cons,
        List.replicate_succ, List.cons_append] at h
      simp at h
  · intro h
    refine ⟨0, ?_⟩
    rw [show 2 * 0 + (k + 1) = k + 1 by ring, List.take_succ_cons, h]
    simp [List.replicate_succ]

lemma asc_nil (k : ℕ) : ¬ Asc (k + 1) [] := by
  rintro ⟨m, h⟩
  have := congrArg List.length h
  simp at this

lemma desc_D (r : ℕ) (p : List Step) : Desc (r + 1) (Step.D :: p) ↔ Desc r p := by
  simp [Desc, List.replicate_succ]

lemma desc_U (r : ℕ) (p : List Step) : ¬ Desc (r + 1) (Step.U :: p) := by
  simp [Desc, List.replicate_succ]

lemma desc_zero (p : List Step) : Desc 0 p := by simp [Desc]

lemma desc_nil (r : ℕ) : ¬ Desc (r + 1) [] := by simp [Desc, List.replicate_succ]

lemma bp_nil (h : ℕ) : basePyramids h [] = 0 := by simp [basePyramids]

open Classical in
lemma bp_U0 (p : List Step) :
    basePyramids 0 (Step.U :: p) = (if Asc 1 p then 1 else 0) + basePyramids 1 p := by
  simp [basePyramids, pyr_U]

lemma bp_U (h : ℕ) (p : List Step) :
    basePyramids (h + 1) (Step.U :: p) = basePyramids (h + 1 + 1) p := by
  simp [basePyramids]

lemma bp_D (h : ℕ) (p : List Step) : basePyramids (h + 1) (Step.D :: p) = basePyramids h p := by
  simp [basePyramids]

lemma bp_le : ∀ (p : List Step) (h : ℕ), basePyramids h p ≤ p.length
  | [], h => by simp [basePyramids]
  | Step.U :: p, h => by
    have := bp_le p (h + 1)
    simp only [basePyramids, List.length_cons]
    split_ifs <;> omega
  | Step.D :: p, h => by
    have := bp_le p (h - 1)
    simp only [basePyramids, List.length_cons]
    omega

open Classical in
/-- The number of left factors of length `L` from height `h`. -/
noncomputable def g (L h : ℕ) : ℕ := ((ws L).map (fun p => if IsLeftFactor h p then 1 else 0)).sum

open Classical in
/-- Left factors of length `L` from height `k + 1` that finish a pyramid begun on the axis. -/
noncomputable def NA (L k : ℕ) : ℕ :=
  ((ws L).map (fun p => if IsLeftFactor (k + 1) p ∧ Asc (k + 1) p then 1 else 0)).sum

open Classical in
/-- Left factors of length `L` from height `r` that begin with D^r. -/
noncomputable def ND (L r : ℕ) : ℕ :=
  ((ws L).map (fun p => if IsLeftFactor r p ∧ Desc r p then 1 else 0)).sum

open Classical in
/-- The base pyramids of all left factors of length `L` from height `h`. -/
noncomputable def T (L h : ℕ) : ℕ :=
  ((ws L).map (fun p => if IsLeftFactor h p then basePyramids h p else 0)).sum

lemma g_zero (h : ℕ) : g 0 h = 1 := by
  classical
  simp [g, ws, W_nil]

lemma g_succ0 (L : ℕ) : g (L + 1) 0 = g L 1 := by
  classical
  simp [g, ws, List.map_append, List.sum_append, Function.comp_def, W_U, W_D0]

lemma g_succ (L h : ℕ) : g (L + 1) (h + 1) = g L (h + 2) + g L h := by
  classical
  simp [g, ws, List.map_append, List.sum_append, Function.comp_def, W_U, W_D]


lemma NA_zero (k : ℕ) : NA 0 k = 0 := by
  classical
  simp [NA, ws, asc_nil]

lemma NA_succ (L k : ℕ) : NA (L + 1) k = NA L (k + 1) + ND L k := by
  classical
  simp [NA, ND, ws, List.map_append, List.sum_append, Function.comp_def, W_U, W_D, asc_U, asc_D]

lemma ND_zero (L : ℕ) : ND L 0 = g L 0 := by
  classical
  simp [ND, g, desc_zero]

lemma ND_nil (r : ℕ) : ND 0 (r + 1) = 0 := by
  classical
  simp [ND, ws, desc_nil]

lemma ND_succ (L r : ℕ) : ND (L + 1) (r + 1) = ND L r := by
  classical
  simp [ND, ws, List.map_append, List.sum_append, Function.comp_def, W_D, desc_D, desc_U]

lemma T_zero (h : ℕ) : T 0 h = 0 := by
  classical
  simp [T, ws, bp_nil]

lemma T_succ0 (L : ℕ) : T (L + 1) 0 = NA L 0 + T L 1 := by
  classical
  simp only [T, NA, ws, List.map_append, List.sum_append, List.map_map, Function.comp_def, W_U,
    W_D0, if_false, bp_U0, zero_add]
  simp only [List.map_const', List.sum_replicate, smul_zero, add_zero]
  rw [← List.sum_map_add]
  congr 1
  apply List.map_congr_left
  intro p _
  by_cases h1 : IsLeftFactor 1 p <;> by_cases h2 : Asc 1 p <;> simp [h1, h2]

lemma T_succ (L h : ℕ) : T (L + 1) (h + 1) = T L (h + 2) + T L h := by
  classical
  simp [T, ws, List.map_append, List.sum_append, Function.comp_def, W_U, W_D, bp_U, bp_D]

/-- The generating functions by length. -/
noncomputable def Φ (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => (g m h : ℚ)
noncomputable def Ξ (r : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => (ND m r : ℚ)
noncomputable def Λ (k : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => (NA m k : ℚ)
noncomputable def Θ (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => (T m h : ℚ)

lemma Φ_zero : Φ 0 = 1 + X * Φ 1 := by
  ext n
  rcases n with _ | m
  · simp [Φ, g_zero]
  · rw [map_add, coeff_succ_X_mul]
    simp [Φ, g_succ0]

lemma Φ_succ (h : ℕ) : Φ (h + 1) = 1 + X * (Φ (h + 2) + Φ h) := by
  ext n
  rcases n with _ | m
  · simp [Φ, g_zero]
  · rw [map_add, coeff_succ_X_mul]
    simp [Φ, g_succ]


lemma Ξ_eq (r : ℕ) : Ξ r = X ^ r * Φ 0 := by
  induction r with
  | zero => ext n; simp [Ξ, Φ, ND_zero]
  | succ r ih =>
    have : Ξ (r + 1) = X * Ξ r := by
      ext n
      rcases n with _ | m
      · simp [Ξ, ND_nil]
      · rw [coeff_succ_X_mul]
        simp [Ξ, ND_succ]
    rw [this, ih]; ring

lemma Λ_rec (k : ℕ) : Λ k = X * (Λ (k + 1) + Ξ k) := by
  ext n
  rcases n with _ | m
  · simp [Λ, NA_zero]
  · rw [coeff_succ_X_mul]
    simp [Λ, Ξ, NA_succ]

lemma Θ_zero : Θ 0 = X * (Λ 0 + Θ 1) := by
  ext n
  rcases n with _ | m
  · simp [Θ, T_zero]
  · rw [coeff_succ_X_mul]
    simp [Θ, Λ, T_succ0]

lemma Θ_succ (h : ℕ) : Θ (h + 1) = X * (Θ (h + 2) + Θ h) := by
  ext n
  rcases n with _ | m
  · simp [Θ, T_zero]
  · rw [coeff_succ_X_mul]
    simp [Θ, T_succ]

lemma uniq1 (D : ℕ → ℚ⟦X⟧) (h0 : D 0 = X * D 1) (hs : ∀ h, D (h + 1) = X * (D (h + 2) + D h)) :
    ∀ h, D h = 0 := by
  have hd : ∀ n : ℕ, ∀ h, X ^ n ∣ D h := by
    intro n
    induction n with
    | zero => exact fun h => by simp
    | succ n ih =>
      have xs : ∀ Y : ℚ⟦X⟧, X ^ n ∣ Y → X ^ (n + 1) ∣ X * Y := fun Y hY => by
        rw [pow_succ, mul_comm (X ^ n) X]; exact mul_dvd_mul_left _ hY
      intro h
      rcases h with _ | h
      · rw [h0]; exact xs _ (ih 1)
      · rw [hs h]; exact xs _ (dvd_add (ih (h + 2)) (ih h))
  intro h
  ext n
  have := (X_pow_dvd_iff.1 (hd (n + 1) h)) n (by omega)
  simpa using this

lemma uniq2 (D : ℕ → ℚ⟦X⟧) (hs : ∀ k, D k = X * D (k + 1)) : ∀ k, D k = 0 := by
  have hd : ∀ n : ℕ, ∀ k, X ^ n ∣ D k := by
    intro n
    induction n with
    | zero => exact fun k => by simp
    | succ n ih =>
      intro k
      rw [hs k, pow_succ, mul_comm (X ^ n) X]
      exact mul_dvd_mul_left _ (ih (k + 1))
  intro k
  ext n
  have := (X_pow_dvd_iff.1 (hd (n + 1) k)) n (by omega)
  simpa using this

lemma S_sq : S ^ 2 = R := by
  rw [S, sq, ← coe_substAlgHom (.of_constantCoeff_zero' (by simp [R])),
    ← map_mul, ← binomialSeries_add, show (1 / 2 + 1 / 2 : ℚ) = (1 : ℕ) by norm_num,
    binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X]
  ring

lemma S_const : constantCoeff S = 1 := by
  have hR : constantCoeff (R - 1) = 0 := by simp [R]
  have hf : constantCoeff (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1) = 0 := by
    simp [binomialSeries_constantCoeff]
  have h := constantCoeff_subst_eq_zero hR _ hf
  rw [S, show PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) =
      1 + (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1) by ring,
    ← coe_substAlgHom (.of_constantCoeff_zero' hR), map_add, map_one, coe_substAlgHom, map_add,
    map_one, add_eq_left]
  exact h

/-- The root (1 - S)/(2x) of x t^2 - t + x. -/
noncomputable def lam : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => coeff (n + 1) (PowerSeries.C (1 / 2 : ℚ) * (1 - S))

lemma X_lam : X * lam = PowerSeries.C (1 / 2 : ℚ) * (1 - S) := by
  ext n
  rcases n with _ | n
  · simp [S_const]
  · rw [coeff_succ_X_mul]
    simp [lam]

lemma S_eq : S = 1 - 2 * X * lam := by
  rw [mul_assoc, X_lam, ← mul_assoc, ← map_ofNat PowerSeries.C 2, ← map_mul]
  norm_num

lemma quad : X * lam ^ 2 - lam + X = 0 := by
  have h := S_sq
  rw [S_eq, R] at h
  have h4 : X * (4 * (X * lam ^ 2 - lam + X)) = 0 := by
    linear_combination h
  rcases mul_eq_zero.1 h4 with h' | h'
  · exact absurd h' X_ne_zero
  · rcases mul_eq_zero.1 h' with h'' | h''
    · exact absurd h'' (by
        intro e
        have := congrArg constantCoeff e
        rw [← map_ofNat PowerSeries.C 4, constantCoeff_C, map_zero] at this
        norm_num at this)
    · exact h''

noncomputable def A : ℚ⟦X⟧ := (1 - 2 * X : ℚ⟦X⟧)⁻¹
noncomputable def K1 : ℚ⟦X⟧ := (1 - X * lam)⁻¹
noncomputable def K0 : ℚ⟦X⟧ := (1 - X ^ 2 : ℚ⟦X⟧)⁻¹

lemma hA : A * (1 - 2 * X) = 1 := PowerSeries.inv_mul_cancel _ (by simp)
lemma hK1 : K1 * (1 - X * lam) = 1 := PowerSeries.inv_mul_cancel _ (by simp)
lemma hK0 : K0 * (1 - X ^ 2) = 1 := PowerSeries.inv_mul_cancel _ (by simp)

noncomputable def B : ℚ⟦X⟧ := -(X * A) * K1

lemma hB : B * (1 - X * lam) = -(X * A) := by
  unfold B; linear_combination (-(X * A)) * hK1

/-- The candidate solutions. -/
noncomputable def Ψ (h : ℕ) : ℚ⟦X⟧ := A + B * lam ^ h
noncomputable def Λc (k : ℕ) : ℚ⟦X⟧ := (A + B) * X ^ (k + 1) * K0
noncomputable def τ : ℚ⟦X⟧ := X ^ 2 * (A + B) * K0 * K1
noncomputable def Θc (h : ℕ) : ℚ⟦X⟧ := τ * lam ^ h

lemma Φ_eq (h : ℕ) : Φ h = Ψ h := by
  have := uniq1 (fun h => Φ h - Ψ h)
    (by
      have e1 := Φ_zero
      have e2 : Ψ 0 = 1 + X * Ψ 1 := by
        simp only [Ψ, pow_zero, pow_one, mul_one]
        linear_combination hB + hA
      linear_combination e1 - e2)
    (fun h => by
      have e1 := Φ_succ h
      have e2 : Ψ (h + 1) = 1 + X * (Ψ (h + 2) + Ψ h) := by
        simp only [Ψ]
        linear_combination hA + (-(B * lam ^ h)) * quad
      linear_combination e1 - e2)
  exact sub_eq_zero.1 (this h)

lemma Φ0 : Φ 0 = A + B := by rw [Φ_eq]; simp [Ψ]

lemma Λ_eq (k : ℕ) : Λ k = Λc k := by
  have := uniq2 (fun k => Λ k - Λc k) (fun k => by
    have e1 := Λ_rec k
    rw [Ξ_eq, Φ0] at e1
    have e2 : Λc k = X * (Λc (k + 1) + X ^ k * (A + B)) := by
      simp only [Λc]
      linear_combination (A + B) * X ^ (k + 1) * hK0
    linear_combination e1 - e2)
  exact sub_eq_zero.1 (this k)

lemma Θ_eq (h : ℕ) : Θ h = Θc h := by
  have := uniq1 (fun h => Θ h - Θc h)
    (by
      have e1 := Θ_zero
      rw [Λ_eq] at e1
      have e2 : Θc 0 = X * (Λc 0 + Θc 1) := by
        simp only [Θc, Λc, τ, pow_zero, pow_one, mul_one, zero_add]
        linear_combination X ^ 2 * (A + B) * K0 * hK1
      linear_combination e1 - e2)
    (fun h => by
      have e1 := Θ_succ h
      have e2 : Θc (h + 1) = X * (Θc (h + 2) + Θc h) := by
        simp only [Θc]
        linear_combination (-(τ * lam ^ h)) * quad
      linear_combination e1 - e2)
  exact sub_eq_zero.1 (this h)

lemma ht : τ * ((1 - X ^ 2) * (1 - X * lam)) = X ^ 2 * (A + B) := by
  unfold τ
  linear_combination X ^ 2 * (A + B) * K1 * (1 - X * lam) * hK0 + X ^ 2 * (A + B) * hK1

lemma G_eq : G = X * τ := by
  have hQ : (2 - 4 * X - 2 * X ^ 2 + 4 * X ^ 3 : ℚ⟦X⟧) *
      (2 - 4 * X - 2 * X ^ 2 + 4 * X ^ 3 : ℚ⟦X⟧)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp [← map_ofNat PowerSeries.C])
  have hne : ((X - 1) * (X + 1) * (2 * X - 1) * (lam * X - 1) ^ 2 : ℚ⟦X⟧) ≠ 0 := by
    intro e
    have := congrArg constantCoeff e
    simp at this
  have hq := quad
  have key : ((X - 1) * (X + 1) * (2 * X - 1) * (lam * X - 1) ^ 2) *
      (X * τ * (2 - 4 * X - 2 * X ^ 2 + 4 * X ^ 3) - (-1 + X + 2 * X ^ 2 + (1 - X) * S)) = 0 := by
    rw [S_eq]
    linear_combination (2*X*(X - 1)*(X + 1)*(2*X - 1)^2*(lam*X - 1)) * ht + (-2*X^3*(X - 1)*(X + 1)*(2*X - 1)^2) * hB + (-2*X^3*(X - 1)*(X + 1)*(2*X - 1)*(lam*X + X - 1)) * hA + (-2*X*(X - 1)*(X + 1)*(2*X - 1)*(lam*X^2 - lam*X + X^2 - X + 1)) * hq
  have k2 := (mul_eq_zero.1 key).resolve_left hne
  have k3 : X * τ * (2 - 4 * X - 2 * X ^ 2 + 4 * X ^ 3) = -1 + X + 2 * X ^ 2 + (1 - X) * S := by
    linear_combination k2
  rw [G, ← k3, mul_assoc, hQ, mul_one]

lemma a_eq_T (n : ℕ) : a n = T n 0 := by
  classical
  let Tt : Finset (List Step × ℕ) :=
    ((ws n).toFinset ×ˢ Finset.range n).filter
      (fun q => IsLeftFactor 0 q.1 ∧ q.2 < basePyramids 0 q.1)
  have e : {q : List Step × ℕ // q.1.length = n ∧ IsLeftFactor 0 q.1 ∧
      q.2 < basePyramids 0 q.1} ≃ {q // q ∈ Tt} :=
    Equiv.subtypeEquivRight (fun q => by
      simp only [Tt, Finset.mem_filter, Finset.mem_product, List.mem_toFinset, mem_ws,
        Finset.mem_range]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨⟨h1, by have := bp_le q.1 0; omega⟩, h2, h3⟩
      · rintro ⟨⟨h1, _⟩, h2, h3⟩
        exact ⟨h1, h2, h3⟩)
  rw [a, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_filter,
    Finset.sum_product, T, ← List.sum_toFinset _ (nodup_ws _)]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  rw [List.mem_toFinset, mem_ws] at hp
  by_cases hW : IsLeftFactor 0 p
  · have hf := bp_le p 0
    have hr : (Finset.range n).filter (fun i => i < basePyramids 0 p) =
        Finset.range (basePyramids 0 p) := by
      ext i; simp; omega
    simp only [hW, true_and, if_true]
    rw [← Finset.card_filter, hr, Finset.card_range]
  · simp [hW]

lemma a_eq_coeff (n : ℕ) : (a n : ℚ) = coeff (n + 1) G := by
  have h := congrArg (coeff n) (Θ_eq 0)
  simp only [Θ, Θc, coeff_mk, pow_zero, mul_one] at h
  rw [a_eq_T, h, G_eq, coeff_succ_X_mul]

/-- The former edition's numbers. -/
noncomputable def pa (n : ℕ) : ℚ := coeff (n + 1) G

lemma first_ode :
    (4*X - 4*X^2 - 20*X^3 + 20*X^4 + 16*X^5 - 16*X^6)*d⁄dX ℚ G
      + (-4*X - 4*X^3 + 24*X^4 - 16*X^5)*G = 12*X^3 := by
  have hS : S^2 = 1 - 4*X^2 := by
    rw [S, ← coe_substAlgHom (.of_constantCoeff_zero' (by simp [R])), ← map_pow, sq (PowerSeries.binomialSeries ℚ _), ← PowerSeries.binomialSeries_add, show (1/2+1/2:ℚ) = (1:ℕ) by norm_num, PowerSeries.binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X, R]
    ring
  have hG : G * (2 - 4 * X - 2 * X ^ 2 + 4 * X ^ 3) =
      -1 + X + 2 * X ^ 2 + (1 - X) * S :=
    (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).1 rfl
  have h1 := congrArg (d⁄dX ℚ) hS
  have h2 := congrArg (d⁄dX ℚ) hG
  simp [← map_ofNat C, Derivation.leibniz] at h1 h2
  simp only [map_ofNat] at h1 h2
  exact mul_left_cancel₀ (fun h => by simpa [← map_ofNat C] using congrArg (coeff 0) h : (1 - 2*X : ℚ⟦X⟧) ≠ 0) (by
    linear_combination X*((2 - 2*X - 8*X^2 + 8*X^3)*h2 - (-2 - 8*X + 16*X^2)*hG + (1 - X)^2*(S*h1 - 2*d⁄dX ℚ S*hS)))

theorem pa_rec : ∀ n : ℕ, 5 ≤ n →
    ((n : ℚ) + 1) * pa n + (-(n : ℚ) - 1) * pa (n - 1) + (-5 * (n : ℚ) + 5) * pa (n - 2)
      + (5 * (n : ℚ) - 11) * pa (n - 3) + (4 * (n : ℚ) - 6) * pa (n - 4)
      + (-4 * (n : ℚ) + 12) * pa (n - 5) = 0 := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := congrArg (coeff (m+6)) first_ode
  simp [pa, ← map_ofNat C, add_mul, sub_mul, mul_assoc, coeff_C_mul, coeff_derivative,
    coeff_X_pow_mul', add_assoc] at h ⊢
  linear_combination h/4

lemma second_ode :
    (-4*X^2 + 20*X^4 - 16*X^6) * d⁄dX ℚ (d⁄dX ℚ G)
      + (8*X + 8*X^2 + 8*X^3 - 8*X^4 - 64*X^5) * d⁄dX ℚ G
      + (-8*X - 8*X^2 - 8*X^3 - 32*X^4) * G = 0 := by
  have h := congrArg (d⁄dX ℚ) first_ode
  simp [← map_ofNat C, Derivation.leibniz, nsmul_eq_mul] at h
  simp only [map_ofNat] at h
  refine mul_left_cancel₀ (a := (X - 1 : ℚ⟦X⟧)) (fun e => ?_) ?_
  · simpa using congrArg (coeff 0) e
  · linear_combination X * h - 3 * first_ode

theorem pa_rec₂ : ∀ n : ℕ, 4 ≤ n →
    (-((n : ℚ) + 1) * ((n : ℚ) - 2)) * pa n
      + 2 * ((n : ℚ) - 1) * pa (n - 1)
      + (5 * (n : ℚ) - 3) * ((n : ℚ) - 2) * pa (n - 2)
      + 2 * (-(n : ℚ) + 1) * pa (n - 3)
      - 4 * ((n : ℚ) - 1) * ((n : ℚ) - 2) * pa (n - 4) = 0 := by
  intro n hn
  by_cases h4 : n = 4
  · subst n
    have h := congrArg (coeff 5) second_ode
    simp [pa, ← map_ofNat C, add_mul, sub_mul, mul_assoc, coeff_C_mul, coeff_derivative,
      coeff_X_pow_mul', add_assoc] at h ⊢
    norm_num at h ⊢
    linear_combination h/4
  · have h5 : 5 ≤ n := by omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h5
    have h := congrArg (coeff (m+6)) second_ode
    simp [pa, ← map_ofNat C, add_mul, sub_mul, mul_assoc, coeff_C_mul, coeff_derivative,
      coeff_X_pow_mul', add_assoc] at h ⊢
    linear_combination h/4

end OMA.P_oeis_a191790_c3

open OMA.P_oeis_a191790_c3 in
theorem OMA.solution : type_of% @OMA.S_oeis_a191790_c3.main := by
  refine ⟨a_eq_coeff, ?_, ?_⟩
  · intro n hn
    simp only [a_eq_coeff]
    exact pa_rec n hn
  · intro n hn
    simp only [a_eq_coeff]
    exact pa_rec₂ n hn
