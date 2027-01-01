import OMAStatements.S_mo_396173_c2
import Mathlib

namespace CT396173
open OMA.S_mo_396173_c2

lemma circle_lpc : LocallyPathConnectedSpace Circle :=
  (Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.isQuotientMap Circle.isCoveringMap_exp.continuous
    Circle.exp_surjective).locallyPathConnectedSpace

lemma circle_not_sc : ¬ SimplyConnectedSpace Circle := by
  intro h
  have := circle_lpc
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (ContinuousMap.id Circle) 1 0 (by simp)
  have hF' : ∀ z, Circle.exp (F z) = z := fun z => congrFun hF z
  let g : ℝ → ℝ := fun t => F (Circle.exp t) - F (Circle.exp (t + Real.pi))
  have hg : Continuous g := by fun_prop
  have h2 : g Real.pi = - g 0 := by
    have : Circle.exp (Real.pi + Real.pi) = Circle.exp 0 := by
      rw [← two_mul, Circle.exp_two_pi, Circle.exp_zero]
    simp only [g, this, zero_add]; ring
  have h3 : ∃ t, g t = 0 := by
    rcases le_total (g 0) 0 with h0 | h0
    · obtain ⟨t, -, ht⟩ := intermediate_value_Icc Real.pi_pos.le hg.continuousOn ⟨h0, by rw [h2]; linarith⟩
      exact ⟨t, ht⟩
    · obtain ⟨t, -, ht⟩ := intermediate_value_Icc' Real.pi_pos.le hg.continuousOn ⟨by rw [h2]; linarith, h0⟩
      exact ⟨t, ht⟩
  obtain ⟨t, ht⟩ := h3
  have h4 : Circle.exp t = Circle.exp (t + Real.pi) := by
    rw [← hF' (Circle.exp t), ← hF' (Circle.exp (t + Real.pi)), sub_eq_zero.1 ht]
  rw [Circle.exp_add] at h4
  have h5 : Circle.exp Real.pi = 1 := by simpa using h4.symm
  have h6 := congrArg (fun z : Circle => (z : ℂ)) h5
  simp [Circle.coe_exp, Complex.exp_pi_mul_I] at h6
  norm_num at h6

/-- A space that retracts onto a circle is not simply connected. -/
lemma retract_not_sc {X : Type} [TopologicalSpace X] (c : Circle → X) (r : X → Circle) (hc : Continuous c)
    (hr : Continuous r) (h : ∀ z, r (c z) = z) : ¬ SimplyConnectedSpace X := by
  intro hX
  apply circle_not_sc
  rw [simply_connected_iff_paths_homotopic']
  refine ⟨?_, ?_⟩
  · have : Function.Surjective r := fun z => ⟨c z, h z⟩
    exact this.pathConnectedSpace hr
  · intro x y p q
    have h1 := (SimplyConnectedSpace.paths_homotopic (p.map hc) (q.map hc)).map ⟨r, hr⟩
    have e : ∀ p : Path x y, ((p.map hc).map hr).cast (h x).symm (h y).symm = p := by
      intro p; ext t; simp [h]
    obtain ⟨H⟩ := h1
    rw [← e p, ← e q]
    exact ⟨H.cast (by ext; rfl) (by ext; rfl)⟩

lemma comp_not {X : Type} [TopologicalSpace X] (x : X) (c : Circle → X) (r : X → Circle) (hc : Continuous c)
    (hr : Continuous r) (h1 : c 1 = x) (a : Circle) (h : ∀ z, r (c z) = z * a)
    (Y : Type) [TopologicalSpace Y] [SimplyConnectedSpace Y] : IsEmpty (Y ≃ₜ connectedComponent x) := by
  refine ⟨fun e => ?_⟩
  have hs : SimplyConnectedSpace (connectedComponent x) := e.symm.toHomotopyEquiv.simplyConnectedSpace
  have hm : ∀ z, c z ∈ connectedComponent x := by
    intro z
    have := (isPreconnected_range hc).subset_connectedComponent (x := x) ⟨1, h1⟩
    exact this ⟨z, rfl⟩
  refine retract_not_sc (fun z => (⟨c z, hm z⟩ : connectedComponent x)) (fun y => r y * a⁻¹)
    (hc.subtype_mk hm) ((hr.comp continuous_subtype_val).mul continuous_const) (fun z => ?_) hs
  simp [h]

section
variable {n : ℕ} {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ℝ}

/-- Rotation of a configuration. -/
def rot (z : Circle) (p : Config G w) : Config G w :=
  ⟨fun i => z * p.1 i, fun i j hij => by rw [← mul_sub, norm_mul, Circle.norm_coe, one_mul]; exact p.2 i j hij⟩

lemma rot_cont {A : Type} [TopologicalSpace A] {f : A → Circle} {g : A → Config G w} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun a => rot (f a) (g a) := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  exact ((continuous_subtype_val (p := fun z : ℂ => z ∈ Submonoid.unitSphere ℂ)).comp hf).mul ((continuous_apply i).comp (continuous_subtype_val.comp hg))

/-- Direction of the bar {v, u}. -/
noncomputable def dir {v u : Fin n} (h : G.Adj v u) (hw : 0 < w s(v, u)) (p : Config G w) : Circle :=
  ⟨(p.1 u - p.1 v) / (w s(v, u) : ℂ), by
    have h1 := p.2 v u h
    have h2 : ‖p.1 v - p.1 u‖ = w s(v, u) := by
      rwa [sq_eq_sq₀ (norm_nonneg _) hw.le] at h1
    rw [Submonoid.unitSphere, Submonoid.mem_mk]
    simp [norm_sub_rev (p.1 u), h2, abs_of_pos hw, hw.ne']⟩

lemma dir_coe {v u : Fin n} (h : G.Adj v u) (hw : 0 < w s(v, u)) (p : Config G w) :
    (dir h hw p : ℂ) = (p.1 u - p.1 v) / (w s(v, u) : ℂ) := rfl

lemma dir_cont {v u : Fin n} (h : G.Adj v u) (hw : 0 < w s(v, u)) : Continuous (dir h hw : Config G w → Circle) := by
  refine Continuous.subtype_mk ?_ _
  have : ∀ i, Continuous fun p : Config G w => p.1 i := fun i => (continuous_apply i).comp continuous_subtype_val
  exact ((this u).sub (this v)).div_const _

lemma dir_rot {v u : Fin n} (h : G.Adj v u) (hw : 0 < w s(v, u)) (z : Circle) (p : Config G w) :
    dir h hw (rot z p) = z * dir h hw p := by
  apply Circle.ext
  rw [Circle.coe_mul, dir_coe, dir_coe]
  simp only [rot]; ring

lemma rot_rot (z z' : Circle) (p : Config G w) : rot z (rot z' p) = rot (z * z') p := by
  apply Subtype.ext; funext i; simp [rot, mul_assoc]

lemma rot_one (p : Config G w) : rot 1 p = p := by
  apply Subtype.ext; funext i; simp [rot]

lemma rot_inv {v u : Fin n} (h : G.Adj v u) (hw : 0 < w s(v, u)) (p : Config G w) (hp : p.1 v = 0) :
    (rot (dir h hw p)⁻¹ p).1 u = (w s(v, u) : ℂ) := by
  have hwc : (w s(v, u) : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  have h1 := dir_coe h hw p
  rw [hp, sub_zero] at h1
  have h2 : p.1 u = (dir h hw p : ℂ) * w s(v, u) := by rw [h1]; field_simp
  simp only [rot]
  rw [h2, ← mul_assoc, ← Circle.coe_mul]; simp

end

end CT396173

open OMA.S_mo_396173_c2 CT396173 in
theorem OMA.solution : type_of% @OMA.S_mo_396173_c2.main := by
  intro n G w hw v u h
  have hw0 : 0 < w s(v, u) := hw _ h
  have hwc : (w s(v, u) : ℂ) ≠ 0 := by exact_mod_cast hw0.ne'
  refine ⟨?_, ?_⟩
  · let H : Pinned G w v ≃ₜ Circle × BarPinned G w v u :=
      { toFun := fun p => (dir h hw0 p.1, ⟨rot (dir h hw0 p.1)⁻¹ p.1, by simp [rot, p.2], rot_inv h hw0 p.1 p.2⟩)
        invFun := fun q => ⟨rot q.1 q.2.1, by simp [rot, q.2.2.1]⟩
        left_inv := by
          intro p; apply Subtype.ext
          simp only [rot_rot, mul_inv_cancel, rot_one]
        right_inv := by
          rintro ⟨z, q⟩
          have hq : dir h hw0 q.1 = 1 := by
            apply Circle.ext
            rw [dir_coe, q.2.1, q.2.2, sub_zero, div_self hwc]; simp
          have hz : dir h hw0 (rot z q.1) = z := by rw [dir_rot, hq, mul_one]
          refine Prod.ext hz (Subtype.ext ?_)
          simp only [hz, rot_rot, inv_mul_cancel, rot_one]
        continuous_toFun := by
          have h1 : Continuous fun p : Pinned G w v => dir h hw0 p.1 := (dir_cont h hw0).comp continuous_subtype_val
          exact h1.prodMk ((rot_cont h1.inv continuous_subtype_val).subtype_mk (fun p => ⟨by simp [rot, p.2], rot_inv h hw0 p.1 p.2⟩))
        continuous_invFun :=
          (rot_cont continuous_fst (continuous_subtype_val.comp continuous_snd)).subtype_mk
            (fun q => by simp [rot, q.2.2.1]) }
    refine ⟨H, fun p i => ?_⟩
    have := congrArg (fun q : Pinned G w v => q.1.1 i) (H.symm_apply_apply p)
    exact this.symm
  · intro Y _ _
    refine ⟨fun p => ?_, fun p => ?_⟩
    · exact comp_not p (fun z => rot z p) (dir h hw0) (rot_cont continuous_id continuous_const) (dir_cont h hw0)
        (rot_one p) (dir h hw0 p) (fun z => dir_rot h hw0 z p) Y
    · refine comp_not p (fun z => (⟨rot z p.1, by simp [rot, p.2]⟩ : Pinned G w v)) (fun q => dir h hw0 q.1)
        ((rot_cont continuous_id continuous_const).subtype_mk (fun z => by simp [rot, p.2])) ((dir_cont h hw0).comp continuous_subtype_val)
        (Subtype.ext (rot_one p.1)) (dir h hw0 p.1) (fun z => dir_rot h hw0 z p.1) Y
