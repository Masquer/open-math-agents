import OMAStatements.S_arxiv_2203_14627_c2
import Mathlib

namespace P2203
open OMA.S_arxiv_2203_14627_c2

variable {d : ℕ} (M : E d →L[ℝ] E d) (b : E d)

lemma avg {x : ℕ → E d} {k m : ℕ} {p q : E d} (h : IsAverage (fun x => M x + b) x k m p q) :
    q = M p + b ∧ ‖q - p‖ ≤ ‖M (x k) + b - x k‖ := by
  obtain ⟨α, h1, h2, rfl, rfl⟩ := h
  constructor
  · simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, h1, one_smul, map_sum, map_smul]
  · have := h2 (fun i => if i = 0 then 1 else 0) (by simp)
    simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_range, Nat.succ_pos, if_true,
      Nat.sub_zero, smul_sub, Finset.sum_sub_distrib] at this
    exact this

lemma proj (r v : E d) (β : ℝ) : ‖r + (inner ℝ v (-r) / ‖v‖ ^ 2) • v‖ ≤ ‖r + β • v‖ := by
  by_cases hv : v = 0
  · simp [hv]
  have hn : 0 < ‖v‖ ^ 2 := by positivity
  apply le_of_sq_le_sq _ (norm_nonneg _)
  have e : ∀ t : ℝ, ‖r + t • v‖ ^ 2 = ‖r‖ ^ 2 + 2 * t * inner ℝ v r + t ^ 2 * ‖v‖ ^ 2 := by
    intro t
    rw [norm_add_sq_real, norm_smul, inner_smul_right, real_inner_comm, mul_pow, Real.norm_eq_abs, sq_abs]; ring
  rw [e, e, inner_neg_right]
  set s := inner ℝ v r
  have : ‖r‖ ^ 2 + 2 * β * s + β ^ 2 * ‖v‖ ^ 2 - (‖r‖ ^ 2 + 2 * (-s / ‖v‖ ^ 2) * s + (-s / ‖v‖ ^ 2) ^ 2 * ‖v‖ ^ 2) =
      (β * ‖v‖ ^ 2 + s) ^ 2 / ‖v‖ ^ 2 := by field_simp; ring
  have p : 0 ≤ (β * ‖v‖ ^ 2 + s) ^ 2 / ‖v‖ ^ 2 := by positivity
  linarith

lemma resid (p : E d) (β : ℝ) :
    M (p + β • (M p + b - p)) + b - (p + β • (M p + b - p)) =
      (M p + b - p) + β • (M (M p + b - p) - (M p + b - p)) := by
  rw [map_add, map_smul, smul_sub β (M (M p + b - p))]; abel

lemma opt {x : ℕ → E d} {k m : ℕ} {p q : E d} (h : IsAverage (fun x => M x + b) x k m p q) (β : ℝ) :
    ‖M (p + optDamping (fun x => M x + b) p q • (q - p)) + b - (p + optDamping (fun x => M x + b) p q • (q - p))‖ ≤
        ‖M (p + β • (q - p)) + b - (p + β • (q - p))‖ := by
  obtain ⟨rfl, -⟩ := avg M b h
  rw [resid, resid]
  have e : (p - (M p + b)) - ((M p + b) - (M (M p + b) + b)) = M (M p + b - p) - (M p + b - p) := by
    rw [map_sub, map_add]; abel
  have e' : p - (M p + b) = -(M p + b - p) := by abel
  unfold optDamping
  simp only []
  rw [e, e']
  exact proj _ _ β

variable {κ : ℝ}

lemma aa (hM : ‖M‖ ≤ κ) {x : ℕ → E d} {k m : ℕ} {p q : E d} (h : IsAverage (fun x => M x + b) x k m p q) :
    ‖M q + b - q‖ ≤ κ * ‖M (x k) + b - x k‖ := by
  obtain ⟨hq, hr⟩ := avg M b h
  have : M q + b - q = M (q - p) := by rw [map_sub]; nth_rewrite 2 [hq]; abel
  rw [this]
  exact (M.le_of_opNorm_le hM _).trans (mul_le_mul_of_nonneg_left hr ((norm_nonneg _).trans hM))

lemma add_step (hM : ‖M‖ ≤ κ) {m n : ℕ → ℕ} {w : ℕ → ℝ} {x : ℕ → E d} (hw : ∀ k, 0 ≤ w k ∧ w k ≤ 1)
    (h : IsAdditive (fun x => M x + b) m n w x) (k : ℕ) :
    ‖M (x (k + 1)) + b - x (k + 1)‖ ≤ κ * ‖M (x k) + b - x k‖ := by
  obtain ⟨p, q, p', q', h1, h2, h3⟩ := h k
  have a1 := aa M b hM h1
  have a2 := opt M b h2 1
  rw [show p' + (1 : ℝ) • (q' - p') = q' by rw [one_smul]; exact add_sub_cancel _ _] at a2
  replace a2 := a2.trans (aa M b hM h2)
  set z := p' + optDamping (fun x => M x + b) p' q' • (q' - p')
  obtain ⟨w0, w1⟩ := hw k
  have e : M (x (k + 1)) + b - x (k + 1) = (1 - w k) • (M q + b - q) + w k • (M z + b - z) := by
    rw [h3, map_add, map_smul, map_smul]; module
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg w0, Real.norm_of_nonneg (by linarith : 0 ≤ 1 - w k)]
  nlinarith [mul_le_mul_of_nonneg_left a1 (by linarith : 0 ≤ 1 - w k), mul_le_mul_of_nonneg_left a2 w0]

lemma add_rate (hM : ‖M‖ ≤ κ) {m n : ℕ → ℕ} {w : ℕ → ℝ} {x : ℕ → E d} (hw : ∀ k, 0 ≤ w k ∧ w k ≤ 1)
    (h : IsAdditive (fun x => M x + b) m n w x) (k : ℕ) :
    ‖M (x k) + b - x k‖ ≤ κ ^ k * ‖M (x 0) + b - x 0‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine (add_step M b hM hw h k).trans ?_
    rw [pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left ih ((norm_nonneg _).trans hM)

lemma dist_fix (hM : ‖M‖ ≤ κ) (h1 : κ < 1) {x z : E d} (hz : M z + b = z) :
    ‖x - z‖ ≤ ‖M x + b - x‖ / (1 - κ) := by
  rw [le_div_iff₀ (by linarith)]
  have e : x - z = M (x - z) - (M x + b - x) := by
    rw [map_sub]; nth_rewrite 1 [← hz]; abel
  have a := M.le_of_opNorm_le hM (x - z)
  have b' : ‖x - z‖ ≤ ‖M (x - z)‖ + ‖M x + b - x‖ := by
    nth_rewrite 1 [e]; exact norm_sub_le _ _
  nlinarith

end P2203

open OMA.S_arxiv_2203_14627_c2 P2203 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2203_14627_c2.main := by
  intro d M b κ hM h1
  have h0 : 0 ≤ κ := (norm_nonneg _).trans hM
  refine ⟨fun x k m p q h β => opt M b h β, ?_, ?_, ?_⟩
  · have hc : ContractingWith ⟨κ, h0⟩ (fun x => M x + b) := by
      refine ⟨by exact_mod_cast h1, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
      rw [dist_add_right, dist_eq_norm, dist_eq_norm, ← map_sub]
      exact M.le_of_opNorm_le hM _
    exact ⟨_, hc.fixedPoint_isFixedPt, fun y hy => hc.fixedPoint_unique hy⟩
  · intro m n w x hw hx k
    have r := add_rate M b hM hw hx k
    refine ⟨r, fun z hz => (dist_fix M b hM h1 hz).trans ?_⟩
    exact div_le_div_of_nonneg_right r (by linarith)
  · intro J l m n w x y hw h k
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨⟨p, hp⟩, hy, hx⟩ := h k
      have a := add_rate M b hM (hw k) hy J
      have c := aa M b hM hp
      rw [hx]
      calc _ ≤ κ ^ J * ‖M (y k 0) + b - y k 0‖ := a
        _ ≤ κ ^ J * (κ * ‖M (x k) + b - x k‖) := mul_le_mul_of_nonneg_left c (pow_nonneg h0 _)
        _ ≤ κ ^ J * (κ * (κ ^ ((J + 1) * k) * ‖M (x 0) + b - x 0‖)) := by gcongr
        _ = _ := by ring
