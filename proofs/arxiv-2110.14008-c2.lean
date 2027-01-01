import OMAStatements.S_arxiv_2110_14008_c2
import Mathlib

namespace P211014008
open OMA.S_arxiv_2110_14008_c2 Filter Topology

variable {V : Type} [Fintype V] [DecidableEq V] (C : ParticleChain V)

lemma pn (t : ℕ) : ∀ s u, 0 ≤ (C.P ^ t) s u := by
  induction t with
  | zero => intro s u; rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ t ih =>
    intro s u
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (ih s x) (C.nonneg x u)

lemma prow (t : ℕ) : ∀ s, ∑ u, (C.P ^ t) s u = 1 := by
  induction t with
  | zero => intro s; simp [Matrix.one_apply]
  | succ t ih =>
    intro s
    simp_rw [pow_succ, Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, C.row, mul_one]
    exact ih s

lemma pstep (t : ℕ) : ∀ u, (C.P ^ t) ∅ u ≠ 0 → u.card ≤ t := by
  induction t with
  | zero =>
    intro u h
    rw [pow_zero, Matrix.one_apply] at h
    split_ifs at h with h1
    · simp [← h1]
    · exact absurd rfl h
  | succ t ih =>
    intro u h
    rw [pow_succ, Matrix.mul_apply] at h
    obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h1 := ih x (left_ne_zero_of_mul hx)
    have h2 := C.step x u (right_ne_zero_of_mul hx)
    omega

lemma le_dist (t : ℕ) (s : Finset V) : (∑ u, |(C.P ^ t) s u - C.π u|) / 2 ≤ C.dist t :=
  le_ciSup (f := fun s => (∑ u, |(C.P ^ t) s u - C.π u|) / 2) (Set.finite_range _).bddAbove s

lemma dist_nonneg (t : ℕ) : 0 ≤ C.dist t :=
  le_trans (by positivity) (le_dist C t ∅)

lemma dist_succ (t : ℕ) : C.dist (t + 1) ≤ C.dist t := by
  refine ciSup_le fun s => le_trans ?_ (le_dist C t s)
  have h : ∀ u, |(C.P ^ (t + 1)) s u - C.π u| ≤ ∑ x, |(C.P ^ t) s x - C.π x| * C.P x u := by
    intro u
    have : (C.P ^ (t + 1)) s u - C.π u = ∑ x, ((C.P ^ t) s x - C.π x) * C.P x u := by
      rw [pow_succ, Matrix.mul_apply, ← C.stationary u, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by rw [sub_mul]
    rw [this]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [abs_mul, abs_of_nonneg (C.nonneg x u)]
  have h2 : ∑ u, |(C.P ^ (t + 1)) s u - C.π u| ≤ ∑ x, |(C.P ^ t) s x - C.π x| := by
    refine (Finset.sum_le_sum fun u _ => h u).trans ?_
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, C.row, mul_one]
    exact le_rfl
  linarith

lemma dist_anti : Antitone C.dist := antitone_nat_of_succ_le (dist_succ C)

/-- Started empty, the chain cannot have charged the states with more than `t` particles. -/
lemma low (t : ℕ) : ∑ s with t < s.card, C.π s ≤ C.dist t := by
  refine le_trans ?_ (le_dist C t ∅)
  have h0 : ∑ u, ((C.P ^ t) ∅ u - C.π u) = 0 := by
    rw [Finset.sum_sub_distrib, prow, C.π_sum, sub_self]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : Finset V => t < s.card)] at h0
  have h1 : ∑ u with t < u.card, ((C.P ^ t) ∅ u - C.π u) = - ∑ u with t < u.card, C.π u := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u hu => ?_
    have : (C.P ^ t) ∅ u = 0 := by
      by_contra h
      have := pstep C t u h
      have := (Finset.mem_filter.1 hu).2
      omega
    rw [this, zero_sub]
  have h2 := Finset.abs_sum_le_sum_abs (fun u => (C.P ^ t) ∅ u - C.π u)
    (Finset.univ.filter fun u : Finset V => t < u.card)
  have h3 := Finset.abs_sum_le_sum_abs (fun u => (C.P ^ t) ∅ u - C.π u)
    (Finset.univ.filter fun u : Finset V => ¬ t < u.card)
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : Finset V => t < s.card)]
  have h4 := neg_abs_le (∑ u with t < u.card, ((C.P ^ t) ∅ u - C.π u))
  have h5 := le_abs_self (∑ u with ¬ t < u.card, ((C.P ^ t) ∅ u - C.π u))
  linarith

lemma part1 [Nonempty V] (t : ℕ) :
    ((∑ s, C.π s * (s.card : ℝ)) - t) / Fintype.card V ≤ C.dist t := by
  have hV : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  refine le_trans ?_ (low C t)
  rw [div_le_iff₀ hV, Finset.sum_filter, Finset.sum_mul, sub_le_iff_le_add]
  have : (t : ℝ) = ∑ s, C.π s * t := by rw [← Finset.sum_mul, C.π_sum, one_mul]
  rw [this, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  have h1 : (s.card : ℝ) ≤ Fintype.card V := by exact_mod_cast s.card_le_univ
  have h2 := C.π_nonneg s
  have h3 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  split_ifs with h
  · nlinarith [mul_nonneg h2 h3, mul_le_mul_of_nonneg_left h1 h2]
  · have h4 : (s.card : ℝ) ≤ t := by exact_mod_cast not_lt.1 h
    nlinarith [mul_le_mul_of_nonneg_left h4 h2]

/-- Before time `(1 - δ) ζ |V|` the distance is close to one. -/
lemma low2 {ζ δ : ℝ} (t : ℕ) (ht : (t : ℝ) < (ζ - δ) * Fintype.card V) :
    1 - ∑ s with δ * Fintype.card V < |(s.card : ℝ) - ζ * Fintype.card V|, C.π s ≤ C.dist t := by
  refine le_trans ?_ (low C t)
  rw [sub_le_iff_le_add, ← C.π_sum, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  have h2 := C.π_nonneg s
  split_ifs with h h' h' <;> try linarith
  exfalso
  have h4 : (s.card : ℝ) ≤ t := by exact_mod_cast not_lt.1 h
  have := neg_abs_le ((s.card : ℝ) - ζ * Fintype.card V)
  nlinarith

end P211014008

open P211014008 OMA.S_arxiv_2110_14008_c2 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2110_14008_c2.main := by
  refine ⟨fun V _ _ _ C t => part1 C t, fun V _ _ C ζ hζ hV hc => ⟨fun h δ hδ => ?_, fun h ε h0 h1 => ?_⟩⟩
  · rw [Metric.tendsto_atTop']
    intro e he
    have h2 := h (min (e / 2) (1 / 2)) (by positivity) ((min_le_right _ _).trans_lt (by norm_num))
    have h3 := (h2.eventually (Ioo_mem_nhds (show (0 : ℝ) < 1 by norm_num)
      (show (1 : ℝ) < 1 + δ by linarith))).and (hV.eventually_gt_atTop 0)
    obtain ⟨N, hN⟩ := eventually_atTop.1 h3
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨⟨h4, h5⟩, h6⟩ := hN n hn.le
    have hp : 0 < ζ * Fintype.card (V n) := mul_pos hζ (by exact_mod_cast h6)
    rw [div_lt_iff₀ hp] at h5
    have hne : {t | (C n).dist t ≤ min (e / 2) (1 / 2)}.Nonempty := by
      by_contra hE
      rw [Set.not_nonempty_iff_eq_empty] at hE
      rw [ParticleChain.tmix, hE, Nat.sInf_empty] at h4
      simp at h4
    have h7 : (C n).dist ((C n).tmix (min (e / 2) (1 / 2))) ≤ min (e / 2) (1 / 2) := Nat.sInf_mem hne
    have h8 : (C n).tmix (min (e / 2) (1 / 2)) ≤ ⌈(1 + δ) * (ζ * Fintype.card (V n))⌉₊ := by
      exact_mod_cast h5.le.trans (Nat.le_ceil _)
    have h9 := (dist_anti (C n) h8).trans (h7.trans (min_le_left _ _))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (dist_nonneg _ _)]
    linarith
  · rw [Metric.tendsto_atTop']
    intro e he
    have hp : Tendsto (fun n => ζ * (Fintype.card (V n) : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hV).const_mul_atTop hζ
    have a1 := (h (e / 4) (by positivity)).eventually (gt_mem_nhds h0)
    have a2 := (hc (ζ * (e / 4)) (by positivity)).eventually (gt_mem_nhds (sub_pos.2 h1))
    have a3 := hp.eventually_gt_atTop (4 / e)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (a1.and (a2.and a3))
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨b1, b2, b3⟩ := hN n hn.le
    have hpos : 0 < ζ * (Fintype.card (V n) : ℝ) := lt_trans (by positivity) b3
    rw [div_lt_iff₀ he] at b3
    have c1 : (C n).tmix ε ≤ ⌈(1 + e / 4) * (ζ * Fintype.card (V n))⌉₊ := Nat.sInf_le b1.le
    have c2 : (((C n).tmix ε : ℕ) : ℝ) < (1 + e / 4) * (ζ * Fintype.card (V n)) + 1 :=
      lt_of_le_of_lt (by exact_mod_cast c1) (Nat.ceil_lt_add_one (by positivity))
    have c3 : (C n).dist ((C n).tmix ε) ≤ ε := Nat.sInf_mem (s := {t | (C n).dist t ≤ ε}) ⟨_, b1.le⟩
    have c4 : (1 - e / 4) * (ζ * Fintype.card (V n)) ≤ ((C n).tmix ε : ℝ) := by
      by_contra hlt
      have := low2 (C n) (ζ := ζ) (δ := ζ * (e / 4)) ((C n).tmix ε) (by linarith)
      linarith
    rw [Real.dist_eq, abs_lt]
    constructor
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ hpos]; nlinarith
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ hpos]; nlinarith
