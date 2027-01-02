import OMAStatements.S_mo_407275_c2
import Mathlib

namespace MO407275

open MvPolynomial OMA.S_mo_407275_c2

lemma key : X 2 * P = (X 0 * X 2 + 1) ^ 3 - (X 1 * X 2 + 1) ^ 2 - X 2 := by
  unfold P; ring

lemma ev (v : Fin 3 → ℂ) : eval v P =
    v 0 ^ 3 * v 2 ^ 2 + 3 * v 0 ^ 2 * v 2 + 3 * v 0 - v 1 ^ 2 * v 2 - 2 * v 1 - 1 := by
  simp [P]

lemma evz (v : Fin 3 → ℂ) : v 2 * eval v P = (v 0 * v 2 + 1) ^ 3 - (v 1 * v 2 + 1) ^ 2 - v 2 := by
  rw [ev]; ring

lemma d0 (v : Fin 3 → ℂ) : eval v (pderiv 0 P) = 3 * (v 0 * v 2 + 1) ^ 2 := by
  have h3 : (3 : MvPolynomial (Fin 3) ℂ) = C 3 := (map_ofNat C 3).symm
  have h2 : (2 : MvPolynomial (Fin 3) ℂ) = C 2 := (map_ofNat C 2).symm
  rw [P, h3, h2]
  simp [pderiv_X, Pi.single_apply, Derivation.leibniz_pow]
  ring

lemma d1 (v : Fin 3 → ℂ) : eval v (pderiv 1 P) = -(2 * (v 1 * v 2 + 1)) := by
  have h3 : (3 : MvPolynomial (Fin 3) ℂ) = C 3 := (map_ofNat C 3).symm
  have h2 : (2 : MvPolynomial (Fin 3) ℂ) = C 2 := (map_ofNat C 2).symm
  rw [P, h3, h2]
  simp [pderiv_X, Pi.single_apply, Derivation.leibniz_pow]
  ring

lemma smooth (v : Fin 3 → ℂ) (h : eval v P = 0) : ∃ i, eval v (pderiv i P) ≠ 0 := by
  by_contra H
  push Not at H
  have h0 := H 0
  have h1 := H 1
  rw [d0] at h0
  rw [d1] at h1
  have a : v 0 * v 2 + 1 = 0 := by simpa using h0
  have b : v 1 * v 2 + 1 = 0 := by simpa using h1
  have c := evz v
  rw [h, a, b] at c
  have z : v 2 = 0 := by linear_combination c
  rw [z] at a
  simp at a

lemma bij : Set.BijOn (fun v : Fin 3 → ℂ => (v 0 * v 2 + 1, v 1 * v 2 + 1))
      {v | v ∈ S ∧ v 2 ≠ 0} {p : ℂ × ℂ | p.1 ^ 3 ≠ p.2 ^ 2} := by
  have hz : ∀ v : Fin 3 → ℂ, eval v P = 0 → v 2 = (v 0 * v 2 + 1) ^ 3 - (v 1 * v 2 + 1) ^ 2 := by
    intro v hv
    have := evz v
    rw [hv] at this
    linear_combination this
  refine ⟨?_, ?_, ?_⟩
  · rintro v ⟨hv, h2⟩ h
    apply h2
    rw [hz v hv]
    exact sub_eq_zero.2 h
  · rintro v ⟨hv, h2⟩ w ⟨hw, h2'⟩ h
    obtain ⟨ha, hb⟩ := Prod.ext_iff.1 h
    simp only at ha hb
    have e2 : v 2 = w 2 := by rw [hz v hv, hz w hw, ha, hb]
    rw [e2] at ha hb
    have e0 : v 0 = w 0 := mul_right_cancel₀ h2' (add_right_cancel ha)
    have e1 : v 1 = w 1 := mul_right_cancel₀ h2' (add_right_cancel hb)
    ext i; fin_cases i <;> assumption
  · rintro ⟨a, b⟩ h
    have h' : a ^ 3 - b ^ 2 ≠ 0 := sub_ne_zero.2 h
    have ea : (a - 1) / (a ^ 3 - b ^ 2) * (a ^ 3 - b ^ 2) + 1 = a := by
      rw [div_mul_cancel₀ _ h']; ring
    have eb : (b - 1) / (a ^ 3 - b ^ 2) * (a ^ 3 - b ^ 2) + 1 = b := by
      rw [div_mul_cancel₀ _ h']; ring
    refine ⟨![(a - 1) / (a ^ 3 - b ^ 2), (b - 1) / (a ^ 3 - b ^ 2), a ^ 3 - b ^ 2], ⟨?_, by simpa using h'⟩, ?_⟩
    · have := evz ![(a - 1) / (a ^ 3 - b ^ 2), (b - 1) / (a ^ 3 - b ^ 2), a ^ 3 - b ^ 2]
      simp only [Matrix.cons_val] at this
      rw [ea, eb, sub_self] at this
      exact (mul_eq_zero.1 this).resolve_left h'
    · simp only [Matrix.cons_val]
      rw [ea, eb]

lemma closed : IsClosed S := by
  have : Continuous fun v : Fin 3 → ℂ => eval v P := by
    simp only [ev]; fun_prop
  exact isClosed_singleton.preimage this

lemma slice (x y : ℂ) : ![x, y, 0] ∈ S ↔ 3 * x - 2 * y = 1 := by
  change eval ![x, y, 0] P = 0 ↔ _
  rw [ev]
  simp only [Matrix.cons_val]
  constructor <;> intro h <;> linear_combination h

lemma noncompact : ¬ IsCompact S := by
  intro h
  have h1 := h.image (continuous_apply (0 : Fin 3))
  have h2 : (fun v : Fin 3 → ℂ => v 0) '' S = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro x
    exact ⟨![x, (3 * x - 1) / 2, 0], (slice _ _).2 (by ring), by simp⟩
  rw [h2] at h1
  exact noncompact_univ ℂ h1

/-- the inverse chart -/
noncomputable def g (a b : ℂ) : Fin 3 → ℂ := ![(a - 1) / (a ^ 3 - b ^ 2), (b - 1) / (a ^ 3 - b ^ 2), a ^ 3 - b ^ 2]

lemma g_mem {a b : ℂ} (h' : a ^ 3 - b ^ 2 ≠ 0) : g a b ∈ S := by
  have ea : (a - 1) / (a ^ 3 - b ^ 2) * (a ^ 3 - b ^ 2) + 1 = a := by
    rw [div_mul_cancel₀ _ h']; ring
  have eb : (b - 1) / (a ^ 3 - b ^ 2) * (a ^ 3 - b ^ 2) + 1 = b := by
    rw [div_mul_cancel₀ _ h']; ring
  have := evz (g a b)
  simp only [g, Matrix.cons_val] at this
  rw [ea, eb, sub_self] at this
  exact (mul_eq_zero.1 this).resolve_left h'

/-- the part `z ≠ 0` is joined to `(0, -1, 1)` along a complex line in the chart -/
lemma joined_open {v : Fin 3 → ℂ} (hv : v ∈ S) (h2 : v 2 ≠ 0) : JoinedIn S v ![0, -1, 1] := by
  set a := v 0 * v 2 + 1 with ha
  set b := v 1 * v 2 + 1 with hb
  have hc : a ^ 3 - b ^ 2 = v 2 := by
    have := evz v
    rw [show eval v P = 0 from hv] at this
    linear_combination -this
  let q : Polynomial ℂ := (Polynomial.C a + Polynomial.X * Polynomial.C (1 - a)) ^ 3 -
    (Polynomial.C b + Polynomial.X * Polynomial.C (-b)) ^ 2
  have hq : ∀ t, q.eval t = (a + t * (1 - a)) ^ 3 - (b + t * (-b)) ^ 2 := by intro t; simp [q]; ring
  have q0 : q.eval 0 ≠ 0 := by rw [hq]; simpa [hc] using h2
  have q1 : q.eval 1 ≠ 0 := by rw [hq]; simp
  have hne : q ≠ 0 := by intro h; rw [h] at q0; simp at q0
  have hfin : {t | q.IsRoot t}.Finite := Polynomial.finite_setOfPred_isRoot hne
  have hpc : IsPathConnected {t | q.IsRoot t}ᶜ :=
    hfin.countable.isPathConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)
  have hcont : ContinuousOn (fun t => g (a + t * (1 - a)) (b + t * (-b))) {t | q.IsRoot t}ᶜ := by
    have hn : ∀ t ∈ {t | q.IsRoot t}ᶜ, (a + t * (1 - a)) ^ 3 - (b + t * (-b)) ^ 2 ≠ 0 := by
      intro t ht; rw [← hq]; exact ht
    rw [continuousOn_pi]
    intro i
    fin_cases i
    · exact ContinuousOn.div (by fun_prop) (by fun_prop) hn
    · exact ContinuousOn.div (by fun_prop) (by fun_prop) hn
    · exact (Continuous.continuousOn (by fun_prop :
        Continuous fun t : ℂ => (a + t * (1 - a)) ^ 3 - (b + t * (-b)) ^ 2))
  have hj := (hpc.image' hcont).joinedIn _ (Set.mem_image_of_mem _ (show (0 : ℂ) ∈ {t | q.IsRoot t}ᶜ from q0))
    _ (Set.mem_image_of_mem _ (show (1 : ℂ) ∈ {t | q.IsRoot t}ᶜ from q1))
  have e0 : g (a + 0 * (1 - a)) (b + 0 * (-b)) = v := by
    rw [zero_mul, zero_mul, add_zero, add_zero, g, hc]
    ext i
    fin_cases i
    · simp [ha, h2]
    · simp [hb, h2]
    · rfl
  have e1 : g (a + 1 * (1 - a)) (b + 1 * (-b)) = ![0, -1, 1] := by
    have h3 : a + 1 * (1 - a) = 1 := by ring
    have h4 : b + 1 * (-b) = 0 := by ring
    rw [h3, h4, g]; simp
  simp only [e0, e1] at hj
  refine hj.mono ?_
  rintro _ ⟨t, ht, rfl⟩
  exact g_mem (by rw [← hq]; exact ht)

/-- the line `z = 0` is joined to `(0, -1, 1)` -/
lemma joined_line {v : Fin 3 → ℂ} (hv : v ∈ S) (h2 : v 2 = 0) : JoinedIn S v ![0, -1, 1] := by
  have hv' : v = ![v 0, v 1, 0] := by ext i; fin_cases i <;> simp [h2]
  have hl : 3 * v 0 - 2 * v 1 = 1 := (slice _ _).1 (hv' ▸ hv)
  have h1 : v 1 = (3 * v 0 - 1) / 2 := by linear_combination -hl / 2
  have j1 : JoinedIn S v ![0, -1 / 2, 0] := by
    refine JoinedIn.ofLine (f := fun t : ℝ => ![(1 - t) * v 0, (3 * ((1 - t) * v 0) - 1) / 2, 0]) ?_ ?_ ?_ ?_
    · refine Continuous.continuousOn (continuous_pi fun i => ?_)
      fin_cases i <;> simp <;> fun_prop
    · rw [hv', h1]; simp
    · simp
    · rintro _ ⟨t, -, rfl⟩
      exact (slice _ _).2 (by ring)
  have j2 : JoinedIn S ![0, -1 / 2, 0] ![0, -1, 1] := by
    have hn : ∀ t ∈ unitInterval, (1 + (t : ℂ)) ≠ 0 := by
      intro t ht h
      have h3 : (1 + t : ℝ) = 0 := by exact_mod_cast h
      linarith [ht.1]
    refine JoinedIn.ofLine (f := fun t : ℝ => ![0, -(1 + (t : ℂ)) / 2, 4 * t / (1 + (t : ℂ)) ^ 2]) ?_ ?_ ?_ ?_
    · rw [continuousOn_pi]
      intro i
      fin_cases i
      · exact continuousOn_const
      · exact Continuous.continuousOn (by simp; fun_prop)
      · exact ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => pow_ne_zero 2 (hn t ht)
    · simp
    · norm_num
    · rintro _ ⟨t, ht, rfl⟩
      change eval _ P = 0
      have := hn t ht
      rw [ev]
      simp only [Matrix.cons_val]
      field_simp
      ring
  exact j1.trans j2

lemma pconn : IsPathConnected S := by
  refine ⟨![0, -1, 1], ?_, fun {v} hv => ?_⟩
  · change eval _ P = 0
    rw [ev]; simp; norm_num
  · by_cases h : v 2 = 0
    · exact (joined_line hv h).symm
    · exact (joined_open hv h).symm

end MO407275

theorem OMA.solution : type_of% @OMA.S_mo_407275_c2.main :=
  ⟨⟨MO407275.pconn, MO407275.closed, MO407275.noncompact⟩, MO407275.smooth, MO407275.key, MO407275.slice,
    MO407275.bij⟩
