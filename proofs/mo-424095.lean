import OMAStatements.S_mo_424095
import Mathlib

namespace OMA.MO424095

open OMA.S_mo_424095

open OMA.S_mo_424095

open scoped ComplexConjugate

noncomputable def N (z : ℂ) : ℝ := (Real.sqrt (1 + ‖z‖ ^ 2))⁻¹

theorem N_pos (z : ℂ) : 0 < N z := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))

theorem N_sq (z : ℂ) : N z ^ 2 * (1 + ‖z‖ ^ 2) = 1 := by
  unfold N
  rw [inv_pow, Real.sq_sqrt (by positivity)]
  exact inv_mul_cancel₀ (by positivity)

theorem cont_N : Continuous N := by
  have h1 : Continuous fun z : ℂ => Real.sqrt (1 + ‖z‖ ^ 2) := by fun_prop
  exact h1.inv₀ (fun z => (Real.sqrt_pos.mpr (by positivity)).ne')

theorem unit_mul_conj {w : ℂ} (h : ‖w‖ = 1) : w * conj w = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h]
  norm_num

theorem core_sphere (z w : ℂ) (hw : ‖w‖ = 1) :
    ‖((N z : ℝ) : ℂ) * (z * conj w)‖ ^ 2 + ‖((N z : ℝ) : ℂ) * w‖ ^ 2 = 1 := by
  have h1 : ‖((N z : ℝ) : ℂ) * (z * conj w)‖ = N z * ‖z‖ := by
    rw [norm_mul, norm_mul, Complex.norm_of_nonneg (N_pos z).le, Complex.norm_conj, hw, mul_one]
  have h2 : ‖((N z : ℝ) : ℂ) * w‖ = N z := by
    rw [norm_mul, Complex.norm_of_nonneg (N_pos z).le, hw, mul_one]
  rw [h1, h2]
  linear_combination N_sq z

theorem core_glue (z w x y : ℂ) (hz : ‖z‖ = 1) (hx : x = z * conj w) (hy : y = z) :
    (((N z : ℝ) : ℂ) * (z * conj w), ((N z : ℝ) : ℂ) * w) =
      (((N y : ℝ) : ℂ) * x, ((N y : ℝ) : ℂ) * (y * conj x)) := by
  subst hy
  subst hx
  have h1 : y * conj y = 1 := unit_mul_conj hz
  have h2 : y * conj (y * conj w) = w := by
    rw [map_mul, Complex.conj_conj, ← mul_assoc, h1, one_mul]
  rw [h2]

theorem core_inj (z w z' w' : ℂ) (hw : ‖w‖ = 1) (hw' : ‖w'‖ = 1)
    (e1 : ((N z : ℝ) : ℂ) * (z * conj w) = ((N z' : ℝ) : ℂ) * (z' * conj w'))
    (e2 : ((N z : ℝ) : ℂ) * w = ((N z' : ℝ) : ℂ) * w') : z = z' ∧ w = w' := by
  have hn : N z = N z' := by
    have h := congrArg norm e2
    rw [norm_mul, norm_mul, hw, hw', mul_one, mul_one, Complex.norm_of_nonneg (N_pos z).le,
      Complex.norm_of_nonneg (N_pos z').le] at h
    exact h
  have hne : ((N z' : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (N_pos z').ne'
  rw [hn] at e1 e2
  have hw2 : w = w' := mul_left_cancel₀ hne e2
  subst hw2
  have h3 : z * conj w = z' * conj w := mul_left_cancel₀ hne e1
  have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; exact one_ne_zero)
  have hc : conj w ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hw0
  exact ⟨mul_right_cancel₀ hc h3, rfl⟩

theorem core_mix (z w x y : ℂ) (hz : ‖z‖ ≤ 1) (hw : ‖w‖ = 1) (hx : ‖x‖ = 1) (hy : ‖y‖ ≤ 1)
    (e1 : ((N z : ℝ) : ℂ) * (z * conj w) = ((N y : ℝ) : ℂ) * x)
    (e2 : ((N z : ℝ) : ℂ) * w = ((N y : ℝ) : ℂ) * (y * conj x)) :
    ‖z‖ = 1 ∧ x = z * conj w ∧ y = z := by
  have n1 : N z * ‖z‖ = N y := by
    have h := congrArg norm e1
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, hw, hx, mul_one, mul_one,
      Complex.norm_of_nonneg (N_pos z).le, Complex.norm_of_nonneg (N_pos y).le] at h
    exact h
  have n2 : N z = N y * ‖y‖ := by
    have h := congrArg norm e2
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, hw, hx, mul_one, mul_one,
      Complex.norm_of_nonneg (N_pos z).le, Complex.norm_of_nonneg (N_pos y).le] at h
    exact h
  have hzy : ‖z‖ * ‖y‖ = 1 := by
    have h : N z * (‖z‖ * ‖y‖) = N z * 1 := by
      rw [mul_one, ← mul_assoc, n1]
      exact n2.symm
    exact mul_left_cancel₀ (N_pos z).ne' h
  have hz1 : ‖z‖ = 1 :=
    le_antisymm hz (by nlinarith [mul_nonneg (norm_nonneg z) (sub_nonneg.mpr hy)])
  have hNN : N y = N z := by rw [← n1, hz1, mul_one]
  have hne : ((N z : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (N_pos z).ne'
  rw [hNN] at e1 e2
  have hx' : z * conj w = x := mul_left_cancel₀ hne e1
  have hw2 : w = y * conj x := mul_left_cancel₀ hne e2
  have hyz : y = z := by
    calc y = y * (x * conj x) := by rw [unit_mul_conj hx, mul_one]
      _ = (y * conj x) * x := by ring
      _ = w * x := by rw [← hw2]
      _ = w * (z * conj w) := by rw [← hx']
      _ = z * (w * conj w) := by ring
      _ = z := by rw [unit_mul_conj hw, mul_one]
  exact ⟨hz1, hx'.symm, hyz⟩

theorem core_surj (a b : ℂ) (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) (hab : ‖a‖ ≤ ‖b‖) :
    ∃ z w : ℂ, ‖z‖ ≤ 1 ∧ ‖w‖ = 1 ∧ ((N z : ℝ) : ℂ) * (z * conj w) = a ∧
      ((N z : ℝ) : ℂ) * w = b := by
  have hr : 0 < ‖b‖ := by
    by_contra hneg
    have hb0 : ‖b‖ = 0 := le_antisymm (not_lt.mp hneg) (norm_nonneg b)
    have ha0 : ‖a‖ = 0 := le_antisymm (hab.trans hb0.le) (norm_nonneg a)
    rw [ha0, hb0] at h
    norm_num at h
  have hrc : ((‖b‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w = b / ((‖b‖ : ℝ) : ℂ) := ⟨_, rfl⟩
  have hwn : ‖w‖ = 1 := by
    rw [hw, norm_div, Complex.norm_of_nonneg hr.le, div_self hr.ne']
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z = a * w / ((‖b‖ : ℝ) : ℂ) := ⟨_, rfl⟩
  have hzn : ‖z‖ = ‖a‖ / ‖b‖ := by
    rw [hz, norm_div, norm_mul, hwn, mul_one, Complex.norm_of_nonneg hr.le]
  have h1 : ‖z‖ ^ 2 * ‖b‖ ^ 2 = ‖a‖ ^ 2 := by
    rw [hzn, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hr.ne')]
  have hK : ‖b‖ ^ 2 * (1 + ‖z‖ ^ 2) = 1 := by linear_combination h1 + h
  have hKpos : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
  have hsq : N z ^ 2 = ‖b‖ ^ 2 := mul_right_cancel₀ hKpos.ne' ((N_sq z).trans hK.symm)
  have h5 : (N z - ‖b‖) * (N z + ‖b‖) = 0 := by linear_combination hsq
  have hNz : N z = ‖b‖ := by
    rcases mul_eq_zero.mp h5 with h6 | h6
    · linarith
    · linarith [N_pos z]
  refine ⟨z, w, ?_, hwn, ?_, ?_⟩
  · rw [hzn]
    exact (div_le_one hr).mpr hab
  · rw [hNz, hz]
    have e : ((‖b‖ : ℝ) : ℂ) * (a * w / ((‖b‖ : ℝ) : ℂ) * conj w) = a * (w * conj w) := by
      field_simp
    rw [e, unit_mul_conj hwn, mul_one]
  · rw [hNz, hw]
    field_simp

noncomputable def g : TwoSolidTori → ℂ × ℂ
  | .inl p => (((N (p.1 : ℂ) : ℝ) : ℂ) * ((p.1 : ℂ) * conj (p.2 : ℂ)),
      ((N (p.1 : ℂ) : ℝ) : ℂ) * (p.2 : ℂ))
  | .inr q => (((N (q.2 : ℂ) : ℝ) : ℂ) * (q.1 : ℂ),
      ((N (q.2 : ℂ) : ℝ) : ℂ) * ((q.2 : ℂ) * conj (q.1 : ℂ)))

theorem cont_g : Continuous g := by
  refine continuous_sum_dom.mpr ⟨?_, ?_⟩
  · have hc : Continuous fun p : Disc × Circle1 => ((N (p.1 : ℂ) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (cont_N.comp (continuous_subtype_val.comp continuous_fst))
    have hz : Continuous fun p : Disc × Circle1 => (p.1 : ℂ) :=
      continuous_subtype_val.comp continuous_fst
    have hw : Continuous fun p : Disc × Circle1 => (p.2 : ℂ) :=
      continuous_subtype_val.comp continuous_snd
    exact (hc.mul (hz.mul (Complex.continuous_conj.comp hw))).prodMk (hc.mul hw)
  · have hc : Continuous fun q : Circle1 × Disc => ((N (q.2 : ℂ) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (cont_N.comp (continuous_subtype_val.comp continuous_snd))
    have hx : Continuous fun q : Circle1 × Disc => (q.1 : ℂ) :=
      continuous_subtype_val.comp continuous_fst
    have hy : Continuous fun q : Circle1 × Disc => (q.2 : ℂ) :=
      continuous_subtype_val.comp continuous_snd
    exact (hc.mul hx).prodMk (hc.mul (hy.mul (Complex.continuous_conj.comp hx)))

theorem g_mem (t : TwoSolidTori) : ‖(g t).1‖ ^ 2 + ‖(g t).2‖ ^ 2 = 1 := by
  rcases t with ⟨z, w⟩ | ⟨x, y⟩
  · exact core_sphere (z : ℂ) (w : ℂ) (mem_sphere_zero_iff_norm.mp w.2)
  · have h := core_sphere (y : ℂ) (x : ℂ) (mem_sphere_zero_iff_norm.mp x.2)
    rw [add_comm] at h
    exact h

noncomputable def G (t : TwoSolidTori) : RoundThreeSphere := ⟨g t, g_mem t⟩

theorem G_glue : ∀ s t : TwoSolidTori, SurgeryGlue s t → G s = G t := by
  intro s t h
  rcases s with ⟨z, w⟩ | q1
  · rcases t with p2 | ⟨x, y⟩
    · exact False.elim h
    · have h' : ‖(z : ℂ)‖ = 1 ∧ (x : ℂ) = (z : ℂ) * conj (w : ℂ) ∧ (y : ℂ) = (z : ℂ) := h
      exact Subtype.ext (core_glue (z : ℂ) (w : ℂ) (x : ℂ) (y : ℂ) h'.1 h'.2.1 h'.2.2)
  · rcases t with p2 | q2
    · exact False.elim h
    · exact False.elim h

theorem G_inj : ∀ s t : TwoSolidTori, G s = G t →
    Quot.mk SurgeryGlue s = Quot.mk SurgeryGlue t := by
  intro s t h
  have h' : g s = g t := congrArg Subtype.val h
  have e1 := congrArg Prod.fst h'
  have e2 := congrArg Prod.snd h'
  rcases s with ⟨z, w⟩ | ⟨x, y⟩
  · rcases t with ⟨z', w'⟩ | ⟨x', y'⟩
    · obtain ⟨hz, hw⟩ := core_inj (z : ℂ) (w : ℂ) (z' : ℂ) (w' : ℂ)
        (mem_sphere_zero_iff_norm.mp w.2) (mem_sphere_zero_iff_norm.mp w'.2) e1 e2
      have ez : z = z' := Subtype.ext hz
      have ew : w = w' := Subtype.ext hw
      rw [ez, ew]
    · have hm := core_mix (z : ℂ) (w : ℂ) (x' : ℂ) (y' : ℂ)
        (mem_closedBall_zero_iff.mp z.2) (mem_sphere_zero_iff_norm.mp w.2)
        (mem_sphere_zero_iff_norm.mp x'.2) (mem_closedBall_zero_iff.mp y'.2) e1 e2
      exact Quot.sound (show ‖(z : ℂ)‖ = 1 ∧ (x' : ℂ) = (z : ℂ) * conj (w : ℂ) ∧
        (y' : ℂ) = (z : ℂ) from hm)
  · rcases t with ⟨z', w'⟩ | ⟨x', y'⟩
    · have hm := core_mix (z' : ℂ) (w' : ℂ) (x : ℂ) (y : ℂ)
        (mem_closedBall_zero_iff.mp z'.2) (mem_sphere_zero_iff_norm.mp w'.2)
        (mem_sphere_zero_iff_norm.mp x.2) (mem_closedBall_zero_iff.mp y.2) e1.symm e2.symm
      have hq : Quot.mk SurgeryGlue (Sum.inl (z', w')) = Quot.mk SurgeryGlue (Sum.inr (x, y)) :=
        Quot.sound (show ‖(z' : ℂ)‖ = 1 ∧ (x : ℂ) = (z' : ℂ) * conj (w' : ℂ) ∧
          (y : ℂ) = (z' : ℂ) from hm)
      exact hq.symm
    · obtain ⟨hy, hx⟩ := core_inj (y : ℂ) (x : ℂ) (y' : ℂ) (x' : ℂ)
        (mem_sphere_zero_iff_norm.mp x.2) (mem_sphere_zero_iff_norm.mp x'.2) e2 e1
      have ex : x = x' := Subtype.ext hx
      have ey : y = y' := Subtype.ext hy
      rw [ex, ey]

theorem G_surj : ∀ p : RoundThreeSphere, ∃ t : TwoSolidTori, G t = p := by
  rintro ⟨⟨a, b⟩, h⟩
  rcases le_total ‖a‖ ‖b‖ with hab | hba
  · obtain ⟨z, w, hz, hw, e1, e2⟩ := core_surj a b h hab
    exact ⟨Sum.inl (⟨z, mem_closedBall_zero_iff.mpr hz⟩, ⟨w, mem_sphere_zero_iff_norm.mpr hw⟩),
      Subtype.ext (Prod.ext e1 e2)⟩
  · have h2 : ‖b‖ ^ 2 + ‖a‖ ^ 2 = 1 := by
      rw [add_comm]
      exact h
    obtain ⟨z, w, hz, hw, e1, e2⟩ := core_surj b a h2 hba
    exact ⟨Sum.inr (⟨w, mem_sphere_zero_iff_norm.mpr hw⟩, ⟨z, mem_closedBall_zero_iff.mpr hz⟩),
      Subtype.ext (Prod.ext e2 e1)⟩

noncomputable def F : SurgeredManifold → RoundThreeSphere := Quot.lift G G_glue

theorem main' : 
    Nonempty (SurgeredManifold ≃ₜ RoundThreeSphere)
    := by
  have hFc : Continuous F := continuous_quot_lift G_glue (cont_g.subtype_mk g_mem)
  have hFi : Function.Injective F := by
    rintro ⟨s⟩ ⟨t⟩ h
    exact G_inj s t h
  have hFs : Function.Surjective F := by
    intro p
    obtain ⟨t, ht⟩ := G_surj p
    exact ⟨Quot.mk _ t, ht⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨hFi, hFs⟩) hFc⟩

end OMA.MO424095

theorem OMA.solution : type_of% @OMA.S_mo_424095.main := by
  exact OMA.MO424095.main'
