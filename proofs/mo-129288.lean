import OMAStatements.S_mo_129288
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_129288.main := by
  rintro Γ _ ⟨v, hv⟩
  let f : ℕ → ℝ := fun n => if Even n then 3 else 1
  let g : ℕ → ℝ := fun _ => 1
  have hf : ∀ n, 0 < f n := by
    intro n
    simp only [f]
    split_ifs <;> norm_num
  have hg : ∀ n, 0 < g n := fun n => one_pos
  have h2n : Filter.Tendsto (fun n : ℕ => 2 * n) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun n => by dsimp only [id]; omega) Filter.tendsto_id
  have h2n1 : Filter.Tendsto (fun n : ℕ => 2 * n + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun n => by dsimp only [id]; omega) Filter.tendsto_id
  have hno : ∀ c : ℝ, ¬ Filter.Tendsto (fun n => f n / g n) Filter.atTop (nhds c) := by
    intro c hc
    have h1 := hc.comp h2n
    have h2 := hc.comp h2n1
    have e1 : ((fun n => f n / g n) ∘ fun n : ℕ => 2 * n) = fun _ => (3 : ℝ) := by
      funext n
      simp [f, g]
    have e2 : ((fun n => f n / g n) ∘ fun n : ℕ => 2 * n + 1) = fun _ => (1 : ℝ) := by
      funext n
      simp [f, g]
    rw [e1] at h1
    rw [e2] at h2
    have c3 := tendsto_nhds_unique h1 tendsto_const_nhds
    have c1 := tendsto_nhds_unique h2 tendsto_const_nhds
    linarith
  have hno' : ¬ Filter.Tendsto (fun n => g n / f n) Filter.atTop (nhds 0) := by
    intro hc
    have h1 := hc.comp h2n1
    have e2 : ((fun n => g n / f n) ∘ fun n : ℕ => 2 * n + 1) = fun _ => (1 : ℝ) := by
      funext n
      simp [f, g]
    rw [e2] at h1
    have h01 := tendsto_nhds_unique h1 tendsto_const_nhds
    norm_num at h01
  obtain ⟨heq, hlt⟩ := hv f g hf hg
  obtain ⟨-, hlt'⟩ := hv g f hg hf
  rcases lt_trichotomy (v f) (v g) with h | h | h
  · exact hno 0 (hlt.mp h)
  · obtain ⟨c, -, hc⟩ := heq.mp h
    exact hno c hc
  · exact hno' (hlt'.mp h)
