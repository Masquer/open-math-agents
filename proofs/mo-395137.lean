import OMAStatements.S_mo_395137
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_395137.main := by
  intro u hT hB hG hH hpos hpde
  have h0 : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by norm_num
  have hz : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, deriv (fun y => u 1 y) x = 0 := by
    intro x hx
    have he : (fun y => u 1 y) =ᶠ[nhds x] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using hT y hy
    rw [he.deriv_eq]
    exact deriv_const x 0
  have hH1 : deriv (fun x => deriv (fun y => u 1 y) x) 0 = 0 := by
    have he : (fun x => deriv (fun y => u 1 y) x) =ᶠ[nhds 0] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds h0] with x hx using hz x hx
    rw [he.deriv_eq]
    exact deriv_const 0 0
  have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (1 : ℝ) (Set.Iio 1) := Ioo_mem_nhdsLT one_pos
  have hHt0 : Filter.Tendsto (fun t => deriv (fun x => deriv (fun y => u t y) x) 0) (nhds 1)
      (nhds (deriv (fun x => deriv (fun y => u 1 y) x) 0)) := hH.tendsto 1
  rw [hH1] at hHt0
  have hneg : Filter.Tendsto (fun t => -deriv (fun x => deriv (fun y => u t y) x) 0)
      (nhdsWithin 1 (Set.Iio 1)) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h := (hHt0.neg).mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
      rwa [neg_zero] at h
    · filter_upwards [hmem] with t ht using hpos t ht 0 h0
  have hlog : Filter.Tendsto (fun t => Real.log (-deriv (fun x => deriv (fun y => u t y) x) 0))
      (nhdsWithin 1 (Set.Iio 1)) Filter.atBot := Real.tendsto_log_nhdsGT_zero.comp hneg
  have hlog2 : Filter.Tendsto (fun t => 2 * deriv (fun s => u s 0) t)
      (nhdsWithin 1 (Set.Iio 1)) Filter.atBot := by
    refine hlog.congr' ?_
    filter_upwards [hmem] with t ht using (hpde t ht 0 h0).symm
  have hG2 : Filter.Tendsto (fun t => 2 * deriv (fun s => u s 0) t)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (2 * deriv (fun s => u s 0) 1)) :=
    ((continuous_const.mul hG).tendsto 1).mono_left nhdsWithin_le_nhds
  exact not_tendsto_nhds_of_tendsto_atBot hlog2 _ hG2
