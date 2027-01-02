import OMAStatements.S_mo_386964

-- Reduction mo-386964.R1 of Involutions on $D^4$ with a fixed arc
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_386964_R1

open OMA.S_mo_386964 Set Filter Topology
open scoped ContDiff

/- The two candidates are s and d ∘ s. Their product is d on the disk.
If both candidates are smoothly standard, we can choose positive conjugators.
The parity of the product then vanishes as soon as the character is unchanged
by taking the mirror. We obtain that invariance by a smooth compression into
a small ball and a test on two disjoint supports.

P denotes positive disk diffeomorphisms. The determinant at the origin suffices
by the inverse rule and connectedness, proved below. C records additivity and
independence of the extension off the disk. I describes a smooth isotopy.
The conditions are written out in each problem so it can be used independently.
-/

-- A detected positive deck transformation with a commuting symmetry.
-- The local model is the common chart at a transverse meeting of the branch
-- surface and the fixed circle downstairs. For a candidate, lift a strong
-- inversion of P(-2,3,7) together with time reversal of the one-roll spin.
-- On the torus collar, simultaneous negation of longitude and meridian
-- conjugates the longitudinal roll to its inverse.
-- See Faber, Murphy and Tange, arXiv:2612.46484, Lemma 2.1 and Corollary 5.3,
-- and Kang, Park and Taniguchi, arXiv:2611.37808, Theorem 1.6.
-- The deck construction, commuting lift and transport to the disk are inputs.
-- Thanks to @qadmium for the board discussion of the Lin–Mukherjee invariant.
def H1 : Prop :=
  let P := (fun f : E → E => SmoothSelfMap f ∧
    (∃ g : E → E, SmoothSelfMap g ∧ InvOn g f disk disk) ∧
    0 < (fderiv ℝ f 0).toLinearMap.det)
  let C := (fun χ : (E → E) → ZMod 2 =>
    (∀ f g, EqOn f g disk → χ f = χ g) ∧
    ∀ f g, P f → P g → χ (f ∘ g) = χ f + χ g)
  let I := (fun F : ℝ → E → E =>
    (∀ t ∈ Icc (0 : ℝ) 1, P (F t)) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × E => F z.1 z.2) (Icc (0 : ℝ) 1 ×ˢ disk))
  ∃ d s : E → E, SmoothSelfMap d ∧ SmoothSelfMap s ∧
    LeftInvOn d d disk ∧ LeftInvOn s s disk ∧ EqOn (d ∘ s) (s ∘ d) disk ∧
    (∀ᶠ x in 𝓝 (0 : E), s x = standard x ∧
      ∀ i : Fin 4, d x i = if i = 2 ∨ i = 3 then -x i else x i) ∧
    ∃ χ, C χ ∧ (∀ F, I F → χ (F 0) = χ (F 1)) ∧ χ d ≠ 0

-- Test on a map supported near e₀/2 and its copy near -e₀/2.
-- This is a parity question about the action of reflection on disk mapping
-- classes. It requires only the mod-two consequence of inversion. The general
-- inversion question appears in Konno, Lin, Mukherjee and Muñoz-Echániz,
-- arXiv:2610.21083, Remark 3.5. The parity assertion is an open input here.
def H2 : Prop :=
  let P := (fun f : E → E => SmoothSelfMap f ∧
    (∃ g : E → E, SmoothSelfMap g ∧ InvOn g f disk disk) ∧
    0 < (fderiv ℝ f 0).toLinearMap.det)
  let C := (fun χ : (E → E) → ZMod 2 =>
    (∀ f g, EqOn f g disk → χ f = χ g) ∧
    ∀ f g, P f → P g → χ (f ∘ g) = χ f + χ g)
  let I := (fun F : ℝ → E → E =>
    (∀ t ∈ Icc (0 : ℝ) 1, P (F t)) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × E => F z.1 z.2) (Icc (0 : ℝ) 1 ×ˢ disk))
  let L := (fun f : E → E => ∀ x ∈ disk, f x ≠ x →
    ‖x - ((1 / 2 : ℝ) • (PiLp.single 2 0 1 : E))‖ < 1 / 4)
  ∀ χ, C χ → (∀ F, I F → χ (F 0) = χ (F 1)) →
    ∀ u, P u → L u → χ (u ∘ (standard ∘ u ∘ standard)) = 0

-- Straighten the boundary and a collar by an isotopy. The natural route is
-- connectedness of the positive diffeomorphism group of the three-sphere
-- followed by isotopy extension. The support compression is proved below.
def H3 : Prop :=
  let P := (fun f : E → E => SmoothSelfMap f ∧
    (∃ g : E → E, SmoothSelfMap g ∧ InvOn g f disk disk) ∧
    0 < (fderiv ℝ f 0).toLinearMap.det)
  let I := (fun F : ℝ → E → E =>
    (∀ t ∈ Icc (0 : ℝ) 1, P (F t)) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × E => F z.1 z.2) (Icc (0 : ℝ) 1 ×ˢ disk))
  ∀ f, P f → ∃ F, I F ∧ EqOn (F 0) f disk ∧
    ∃ a : ℝ, a < 1 ∧ ∀ x ∈ disk, a < ‖x‖ → F 1 x = x

-- The fixed-set part of Smith theory with the local dimension prescribed.
-- Compare Boyle, Chen and Conway, arXiv:2512.22724, Theorem 10.1(1).
def H4 : Prop :=
  ∀ f : E → E, SmoothSelfMap f → LeftInvOn f f disk →
    (∃ j : Fin 4, ∀ᶠ x in 𝓝 (0 : E), ∀ i : Fin 4,
      f x i = if i = j then x i else -x i) → FixedArc f

lemma std_app (x : E) (i : Fin 4) :
    standard x i = if i = 3 then x i else -x i := rfl

lemma std_sq (x : E) : standard (standard x) = x := by
  ext i
  by_cases h : i = 3 <;> simp [std_app, h]

lemma std_norm (x : E) : ‖standard x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i = 3 <;> simp [std_app, hi]

-- One positive direction and three negative directions give determinant -1.
lemma diag_line (j : Fin 4) :
    ∃ t : E →L[ℝ] E, (∀ (x : E) (i : Fin 4), t x i = if i = j then x i else -x i) ∧
      t.toLinearMap.det = -1 := by
  let t : E →ₗ[ℝ] E :=
    { toFun := fun x => WithLp.toLp 2 (fun i : Fin 4 => if i = j then x i else - x i)
      map_add' := by
        intro x y
        ext i
        change (if i = j then x i + y i else -(x i + y i)) =
          (if i = j then x i else -x i) + (if i = j then y i else -y i)
        split <;> ring
      map_smul' := by
        intro r x
        ext i
        change (if i = j then r * x i else -(r * x i)) = r * (if i = j then x i else -x i)
        split <;> ring }
  refine ⟨t.toContinuousLinearMap, fun _ _ => rfl, ?_⟩
  change LinearMap.det t = -1
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have hm : LinearMap.toMatrix b b t =
      Matrix.diagonal (fun i : Fin 4 => if i = j then (1 : ℝ) else -1) := by
    ext i k
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
    change (EuclideanSpace.basisFun (Fin 4) ℝ).repr
      (t ((EuclideanSpace.basisFun (Fin 4) ℝ) k)) i = _
    rw [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
    have app (x : E) : t x i = if i = j then x i else -x i := rfl
    rw [app, PiLp.single_apply]
    by_cases h : i = k <;> simp [h]
  rw [← LinearMap.det_toMatrix b, hm, Matrix.det_diagonal,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  have eq : (∏ i ∈ (Finset.univ : Finset (Fin 4)).erase j,
      if i = j then (1 : ℝ) else -1) = ∏ _i ∈ (Finset.univ : Finset (Fin 4)).erase j, (-1 : ℝ) := by
    exact Finset.prod_congr rfl (fun _ hi => if_neg (Finset.mem_erase.mp hi).1)
  rw [eq, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j)]
  norm_num

lemma std_smooth : SmoothSelfMap standard := by
  refine ⟨?_, univ, isOpen_univ, subset_univ _, ?_⟩
  · intro x hx
    simpa [disk, Metric.mem_closedBall, std_norm] using hx
  · obtain ⟨t,ht,-⟩ := diag_line 3
    have he : standard = ⇑t := by
      ext x i
      exact (ht x i).symm
    rw [he]
    exact t.contDiff.contDiffOn

lemma std_det (x : E) : (fderiv ℝ standard x).toLinearMap.det = -1 := by
  obtain ⟨t,ht,hd⟩ := diag_line 3
  have he : standard = ⇑t := by
    ext y i
    exact (ht y i).symm
  rw [he, ContinuousLinearMap.fderiv, hd]

lemma germ_det {f : E → E} {j : Fin 4}
    (h : ∀ᶠ x in 𝓝 (0 : E), ∀ i : Fin 4, f x i = if i = j then x i else -x i) :
    (fderiv ℝ f 0).toLinearMap.det = -1 := by
  obtain ⟨t, ht, hd⟩ := diag_line j
  have he : f =ᶠ[𝓝 (0 : E)] ⇑t := by
    filter_upwards [h] with x hx
    ext i
    rw [hx, ht]
  rw [he.fderiv_eq, ContinuousLinearMap.fderiv, hd]

lemma compose_disk {f g : E → E} (hf : SmoothSelfMap f) (hg : SmoothSelfMap g) :
    SmoothSelfMap (f ∘ g) := by
  obtain ⟨mf, U, ou, su, df⟩ := hf
  obtain ⟨mg, V, ov, sv, dg⟩ := hg
  have op : IsOpen (V ∩ g ⁻¹' U) := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    exact inter_mem (ov.mem_nhds hx.1) ((dg.continuousOn.continuousAt
      (ov.mem_nhds hx.1)) (ou.mem_nhds hx.2))
  exact ⟨mf.comp mg, _, op, fun _ h => ⟨sv h, su (mg h)⟩,
    df.comp (dg.mono inter_subset_left) (fun _ h => h.2)⟩

lemma reg_disk {f : E → E} (hf : SmoothSelfMap f) {x : E} (hx : x ∈ disk) :
    DifferentiableAt ℝ f x := by
  obtain ⟨_, U, ou, su, df⟩ := hf
  exact (df.contDiffAt (ou.mem_nhds (su hx))).differentiableAt (by simp)

lemma prod_det {f g : E → E} (hf : SmoothSelfMap f) (hg : SmoothSelfMap g)
    {x : E} (hx : x ∈ disk) :
    (fderiv ℝ (f ∘ g) x).toLinearMap.det =
      (fderiv ℝ f (g x)).toLinearMap.det * (fderiv ℝ g x).toLinearMap.det := by
  rw [fderiv_comp x (reg_disk hf (hg.1 hx)) (reg_disk hg hx)]
  exact LinearMap.det_comp _ _

lemma dz : (0 : E) ∈ disk := Metric.mem_closedBall_self (by norm_num)

lemma dcont {f : E → E} (hf : SmoothSelfMap f) :
    ContinuousOn (fun x => (fderiv ℝ f x).toLinearMap.det) disk := by
  obtain ⟨_, U, ou, su, df⟩ := hf
  exact ContinuousLinearMap.continuous_det.comp_continuousOn
    ((df.continuousOn_fderiv_of_isOpen ou (by simp)).mono su)

lemma ddiff : UniqueDiffOn ℝ disk := by
  apply uniqueDiffOn_convex (convex_closedBall (0 : E) 1)
  exact ⟨0, mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds _ (by norm_num))⟩

-- Differentiate the inverse identity on the closed ball using its unique derivative.
lemma det_one {f g : E → E} (hf : SmoothSelfMap f) (hg : SmoothSelfMap g)
    (hi : LeftInvOn g f disk) {x : E} (hx : x ∈ disk) :
    (fderiv ℝ g (f x)).toLinearMap.det * (fderiv ℝ f x).toLinearMap.det = 1 := by
  rw [← prod_det hg hf hx]
  have he : fderiv ℝ (g ∘ f) x = fderiv ℝ id x := by
    rw [← (reg_disk (compose_disk hg hf) hx).fderivWithin (ddiff x hx),
      ← (differentiableAt_id (𝕜 := ℝ) (x := x)).fderivWithin (ddiff x hx)]
    exact fderivWithin_congr' (fun _ hy => hi hy) hx
  rw [he, fderiv_id]
  exact LinearMap.det_id

lemma nonzero_det {f g : E → E} (hf : SmoothSelfMap f) (hg : SmoothSelfMap g)
    (hi : LeftInvOn g f disk) {x : E} (hx : x ∈ disk) :
    (fderiv ℝ f x).toLinearMap.det ≠ 0 := by
  intro e
  have h := det_one hf hg hi hx
  rw [e, mul_zero] at h
  exact zero_ne_one h

lemma negative_all {f g : E → E} (hf : SmoothSelfMap f) (hg : SmoothSelfMap g)
    (hi : LeftInvOn g f disk) (h : (fderiv ℝ f 0).toLinearMap.det < 0) :
    ∀ x ∈ disk, (fderiv ℝ f x).toLinearMap.det < 0 := by
  intro x hx
  by_contra! hn
  obtain ⟨y,hy,he⟩ := (convex_closedBall (0 : E) 1).isPreconnected.intermediate_value
    dz hx (dcont hf) (show (0 : ℝ) ∈ Icc _ _ from ⟨h.le, hn⟩)
  exact nonzero_det hf hg hi hy he

lemma positive_all {f g : E → E} (hf : SmoothSelfMap f) (hg : SmoothSelfMap g)
    (hi : LeftInvOn g f disk) (h : 0 < (fderiv ℝ f 0).toLinearMap.det) :
    ∀ x ∈ disk, 0 < (fderiv ℝ f x).toLinearMap.det := by
  intro x hx
  by_contra! hn
  obtain ⟨y,hy,he⟩ := (convex_closedBall (0 : E) 1).isPreconnected.intermediate_value
    hx dz (dcont hf) (show (0 : ℝ) ∈ Icc _ _ from ⟨hn, h.le⟩)
  exact nonzero_det hf hg hi hy he

lemma id_smooth : SmoothSelfMap (@id E) :=
  ⟨mapsTo_id _, univ, isOpen_univ, subset_univ _, contDiff_id.contDiffOn⟩

lemma comp_inv {a b c d : E → E} (ha : SmoothSelfMap a) (hd : SmoothSelfMap d)
    (hab : InvOn b a disk disk) (hcd : InvOn d c disk disk) :
    InvOn (b ∘ d) (c ∘ a) disk disk := by
  constructor
  · intro x hx
    simp only [Function.comp_apply, hcd.1 (ha.1 hx), hab.1 hx]
  · intro x hx
    simp only [Function.comp_apply, hab.2 (hd.1 hx), hcd.2 hx]

lemma std_inv : InvOn standard standard disk disk := ⟨fun x _ => std_sq x, fun x _ => std_sq x⟩

lemma inverse_pos {f g : E → E} (hf : SmoothSelfMap f) (hg : SmoothSelfMap g)
    (hi : InvOn g f disk disk) (h : 0 < (fderiv ℝ f 0).toLinearMap.det) :
    0 < (fderiv ℝ g 0).toLinearMap.det := by
  have p := positive_all hf hg hi.1 h (g 0) (hg.1 dz)
  have e := det_one hg hf hi.2 dz
  exact pos_of_mul_pos_right (by rw [e]; norm_num) p.le

-- Postcomposing the conjugator with the model corrects its orientation if needed.
lemma orient_conj {f : E → E} (hc : SmoothlyStandard f) :
    ∃ h k : E → E, SmoothSelfMap h ∧ SmoothSelfMap k ∧ InvOn k h disk disk ∧
      0 < (fderiv ℝ h 0).toLinearMap.det ∧ ∀ x ∈ disk, h (f x) = standard (h x) := by
  obtain ⟨h,k,hh,hk,hi,he⟩ := hc
  rcases lt_or_gt_of_ne (nonzero_det hh hk hi.1 dz) with hn | hp
  · refine ⟨standard ∘ h, k ∘ standard, compose_disk std_smooth hh,
      compose_disk hk std_smooth, comp_inv hh std_smooth hi std_inv, ?_, ?_⟩
    · rw [prod_det std_smooth hh dz, std_det]
      linarith
    · intro x hx
      simp only [Function.comp_apply, he x hx]
  · exact ⟨h,k,hh,hk,hi,hp,he⟩

lemma positive_comp {f g : E → E}
    (hf : (fun f : E → E => SmoothSelfMap f ∧
    (∃ g : E → E, SmoothSelfMap g ∧ InvOn g f disk disk) ∧
    0 < (fderiv ℝ f 0).toLinearMap.det) f)
    (hg : (fun f : E → E => SmoothSelfMap f ∧
    (∃ g : E → E, SmoothSelfMap g ∧ InvOn g f disk disk) ∧
    0 < (fderiv ℝ f 0).toLinearMap.det) g) :
    (fun f : E → E => SmoothSelfMap f ∧
    (∃ g : E → E, SmoothSelfMap g ∧ InvOn g f disk disk) ∧
    0 < (fderiv ℝ f 0).toLinearMap.det) (f ∘ g) := by
  obtain ⟨sf, ⟨a, sa, ia⟩, pf⟩ := hf
  obtain ⟨sg, ⟨b, sb, ib⟩, pg⟩ := hg
  refine ⟨compose_disk sf sg, ⟨b ∘ a, compose_disk sb sa, comp_inv sg sa ib ia⟩, ?_⟩
  rw [prod_det sf sg dz]
  exact mul_pos (positive_all sf sa ia.1 pf _ (sg.1 dz)) pg

lemma positive_mirror {f : E → E}
    (hf : (fun f : E → E => SmoothSelfMap f ∧
    (∃ g : E → E, SmoothSelfMap g ∧ InvOn g f disk disk) ∧
    0 < (fderiv ℝ f 0).toLinearMap.det) f) :
    (fun f : E → E => SmoothSelfMap f ∧
    (∃ g : E → E, SmoothSelfMap g ∧ InvOn g f disk disk) ∧
    0 < (fderiv ℝ f 0).toLinearMap.det) (standard ∘ f ∘ standard) := by
  obtain ⟨sf, ⟨a, sa, ia⟩, pf⟩ := hf
  refine ⟨compose_disk std_smooth (compose_disk sf std_smooth),
    ⟨(standard ∘ a) ∘ standard, compose_disk (compose_disk std_smooth sa) std_smooth,
     comp_inv (compose_disk sf std_smooth) std_smooth (comp_inv std_smooth sa std_inv ia)
        std_inv⟩, ?_⟩
  rw [prod_det std_smooth (compose_disk sf std_smooth) dz,
    prod_det sf std_smooth dz, std_det, std_det]
  have ps := positive_all sf sa ia.1 pf _ (std_smooth.1 dz)
  linarith

-- The collar lets both the map and its inverse extend smoothly by the identity.
lemma extend_by_id {f : E → E} (hf : SmoothSelfMap f) {r : ℝ} (hr : r < 1)
    (hfix : ∀ x ∈ disk, r < ‖x‖ → f x = x) :
    ∃ g : E → E, ContDiff ℝ ∞ g ∧ EqOn g f disk ∧ ∀ x, r < ‖x‖ → g x = x := by
  classical
  let g := fun x => if x ∈ disk then f x else x
  have eq : EqOn g f disk := fun x hx => if_pos hx
  have outside (x : E) (h : r < ‖x‖) : g x = x := by
    by_cases hx : x ∈ disk
    · exact (eq hx).trans (hfix x hx h)
    · exact if_neg hx
  refine ⟨g, contDiff_iff_contDiffAt.mpr ?_, eq, outside⟩
  intro x
  rcases lt_or_ge r ‖x‖ with h|h
  · have e : g =ᶠ[𝓝 x] id := by
      filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds h)] with y hy
      exact outside y hy
    exact contDiffAt_id.congr_of_eventuallyEq e
  · have hb : x ∈ Metric.ball (0 : E) 1 := by simpa using lt_of_le_of_lt h hr
    have hx : x ∈ disk := Metric.ball_subset_closedBall hb
    obtain ⟨_,U,ho,hu,hd⟩ := hf
    have e : g =ᶠ[𝓝 x] f := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hb] with y hy
      exact eq (Metric.ball_subset_closedBall hy)
    exact (hd.contDiffAt (ho.mem_nhds (hu hx))).congr_of_eventuallyEq e

lemma extend_inverse {f k g l : E → E} {r : ℝ} (hr : r < 1)
    (hf : SmoothSelfMap f) (hi : LeftInvOn k f disk)
    (eg : EqOn g f disk) (el : EqOn l k disk)
    (og : ∀ x, r < ‖x‖ → g x = x) (ol : ∀ x, r < ‖x‖ → l x = x) :
    Function.LeftInverse l g := by
  intro x
  by_cases hx : x ∈ disk
  · rw [eg hx, el (hf.1 hx), hi hx]
  · have h : r < ‖x‖ := hr.trans (by simpa [disk, Metric.mem_closedBall] using hx)
    rw [og x h, ol x h]

lemma affine_inverse (c : E) {r : ℝ} (hr : 0 < r) (x : E) :
    c + r • (r⁻¹ • (x - c)) = x := by
  rw [smul_inv_smul₀ hr.ne', add_sub_cancel]

lemma shrink_inverse {g l : E → E} (hi : Function.LeftInverse l g)
    (c : E) {r : ℝ} (hr : 0 < r) :
    Function.LeftInverse (fun x => c + r • l (r⁻¹ • (x - c)))
      (fun x => c + r • g (r⁻¹ • (x - c))) := by
  intro x
  dsimp
  rw [add_sub_cancel_left, inv_smul_smul₀ hr.ne', hi _, affine_inverse c hr]

lemma shrink_map {f g : E → E} {a : ℝ} (ha : a < 1)
    (hf : SmoothSelfMap f) (sg : ContDiff ℝ ∞ g)
    (eg : EqOn g f disk) (og : ∀ x, a < ‖x‖ → g x = x)
    (c : E) {r : ℝ} (hr : 0 < r) (hcr : ‖c‖ + r ≤ 1) :
    SmoothSelfMap (fun x => c + r • g (r⁻¹ • (x - c))) := by
  refine ⟨?_, univ, isOpen_univ, subset_univ _, ?_⟩
  · intro x hx
    dsimp
    by_cases h : r⁻¹ • (x - c) ∈ disk
    · rw [eg h]
      have h' := hf.1 h
      simp only [disk, Metric.mem_closedBall, dist_zero_right] at h' ⊢
      apply le_trans (norm_add_le _ _)
      rw [norm_smul, Real.norm_of_nonneg hr.le]
      nlinarith
    · have hh : 1 < ‖r⁻¹ • (x - c)‖ := by simpa [disk, Metric.mem_closedBall] using h
      rw [og _ (ha.trans hh), affine_inverse c hr]
      exact hx
  · apply ContDiff.contDiffOn
    fun_prop

-- The opposite pole stays in the region where the compressed map is the identity.
lemma shrink_pos {g : E → E} {a : ℝ} (ha : a < 1) (og : ∀ x, a < ‖x‖ → g x = x)
    {e : E} (he : ‖e‖ = 1) {b r : ℝ} (hb : 0 ≤ b) (hr : 0 < r) (hr' : r ≤ 1)
    {v w : E → E} (hv : SmoothSelfMap v) (hw : SmoothSelfMap w)
    (hi : LeftInvOn w v disk)
    (ev : ∀ x, v x = b • e + r • g (r⁻¹ • (x - b • e))) :
    0 < (fderiv ℝ v 0).toLinearMap.det := by
  have h : a < ‖r⁻¹ • (-e - b • e)‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr).le]
    have eq : -e - b • e = -(1 + b) • e := by module
    rw [eq, norm_smul, he, norm_neg, Real.norm_of_nonneg (by linarith : 0 ≤ 1+b), mul_one]
    rw [inv_mul_eq_div, lt_div_iff₀ hr]
    nlinarith
  have heq : v =ᶠ[𝓝 (-e)] id := by
    have ct : Continuous (fun x : E => ‖r⁻¹ • (x - b • e)‖) := by fun_prop
    filter_upwards [(ct.continuousAt (x := -e)).eventually (lt_mem_nhds h)] with y hy
    rw [ev y, og _ hy, affine_inverse _ hr, id]
  rcases lt_or_gt_of_ne (nonzero_det hv hw hi dz) with hn|hp
  · have hmem : -e ∈ disk := by simp [disk, Metric.mem_closedBall, he]
    have neg := negative_all hv hw hi hn _ hmem
    rw [heq.fderiv_eq, fderiv_id] at neg
    change (LinearMap.id : E →ₗ[ℝ] E).det < 0 at neg
    rw [LinearMap.det_id] at neg
    norm_num at neg
  · exact hp

-- Move the center to e₀/2 while shrinking the radius from 1 to 1/8.
-- The radius stays positive, including at the final time.
lemma to_small_ball :
  let P := (fun f : E → E => SmoothSelfMap f ∧
    (∃ g : E → E, SmoothSelfMap g ∧ InvOn g f disk disk) ∧
    0 < (fderiv ℝ f 0).toLinearMap.det)
  let I := (fun F : ℝ → E → E =>
    (∀ t ∈ Icc (0 : ℝ) 1, P (F t)) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × E => F z.1 z.2) (Icc (0 : ℝ) 1 ×ˢ disk))
  let L := (fun f : E → E => ∀ x ∈ disk, f x ≠ x →
    ‖x - ((1 / 2 : ℝ) • (PiLp.single 2 0 1 : E))‖ < 1 / 4)
  ∀ f, P f → (∃ a : ℝ, a < 1 ∧ ∀ x ∈ disk, a < ‖x‖ → f x = x) →
    ∃ F, I F ∧ EqOn (F 0) f disk ∧ L (F 1) := by
  intro P I L f hp h
  obtain ⟨hf, ⟨k, hk, hi⟩, -⟩ := hp
  obtain ⟨a, ha, hfix⟩ := h
  have kfix : ∀ x ∈ disk, a < ‖x‖ → k x = x := by
    intro x hx hax
    exact (congrArg k (hfix x hx hax)).symm.trans (hi.1 hx)
  obtain ⟨g,sg,eg,og⟩ := extend_by_id hf ha hfix
  obtain ⟨l,sl,el,ol⟩ := extend_by_id hk ha kfix
  have gl := extend_inverse ha hf hi.1 eg el og ol
  have lg := extend_inverse ha hk hi.2 el eg ol og
  let e : E := PiLp.single 2 0 1
  have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  let r := fun t : ℝ => 1 - 7 * t / 8
  let c := fun t : ℝ => (t / 2) • e
  let A := fun (u : E → E) (t : ℝ) (x : E) =>
    c t + r t • u ((r t)⁻¹ • (x - c t))
  have pos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 < r t := by
    dsimp [r]
    linarith [ht.2]
  refine ⟨A g, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro t ht
    have hb : 0 ≤ t / 2 := by linarith [ht.1]
    have hcr : ‖c t‖ + r t ≤ 1 := by
      dsimp [c, r]
      rw [norm_smul, he, Real.norm_of_nonneg hb]
      linarith [ht.1]
    have s1 : SmoothSelfMap (A g t) := shrink_map ha hf sg eg og (c t) (pos t ht) hcr
    have s2 : SmoothSelfMap (A l t) := shrink_map ha hk sl el ol (c t) (pos t ht) hcr
    have i1 : InvOn (A l t) (A g t) disk disk :=
      ⟨fun x _ => shrink_inverse gl (c t) (pos t ht) x,
       fun x _ => shrink_inverse lg (c t) (pos t ht) x⟩
    exact ⟨s1, ⟨_,s2,i1⟩, shrink_pos ha og he hb (pos t ht)
      (by dsimp [r]; linarith [ht.1]) s1 s2 i1.1 (fun _ => rfl)⟩
  · let U := Icc (0 : ℝ) 1 ×ˢ disk
    have cr : ContDiffOn ℝ ∞ (fun z : ℝ × E => r z.1) U := by unfold r; fun_prop
    have cc : ContDiffOn ℝ ∞ (fun z : ℝ × E => c z.1) U := by unfold c; fun_prop
    have cinv := cr.inv (fun z hz => (pos z.1 hz.1).ne')
    exact cc.add (cr.smul (sg.comp_contDiffOn
      (cinv.smul (contDiff_snd.contDiffOn.sub cc))))
  · intro x hx
    simpa [A, r, c] using eg hx
  · intro x _ hne
    have hy : ‖(r 1)⁻¹ • (x - c 1)‖ ≤ a := by
      by_contra! h
      exact hne ((congrArg (fun z => c 1 + r 1 • z) (og _ h)).trans
        (affine_inverse _ (pos 1 ⟨by norm_num, le_rfl⟩) x))
    change ‖x - c 1‖ < 1 / 4
    rw [norm_smul, show r 1 = 1 / 8 by norm_num [r]] at hy
    norm_num at hy
    linarith

lemma mirror_family :
  let P := (fun f : E → E => SmoothSelfMap f ∧
    (∃ g : E → E, SmoothSelfMap g ∧ InvOn g f disk disk) ∧
    0 < (fderiv ℝ f 0).toLinearMap.det)
  let I := (fun F : ℝ → E → E =>
    (∀ t ∈ Icc (0 : ℝ) 1, P (F t)) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × E => F z.1 z.2) (Icc (0 : ℝ) 1 ×ˢ disk))
  ∀ F, I F → I (fun t => standard ∘ F t ∘ standard) := by
  intro P I F hF
  refine ⟨fun t ht => positive_mirror (hF.1 t ht), ?_⟩
  let A := Icc (0 : ℝ) 1 ×ˢ disk
  let m := fun z : ℝ × E => (z.1, standard z.2)
  have mm : MapsTo m A A := fun _ hz => ⟨hz.1, std_smooth.1 hz.2⟩
  obtain ⟨t,ht,-⟩ := diag_line 3
  have eq : standard = ⇑t := by
    ext x i
    exact (ht x i).symm
  have smooth : ContDiff ℝ ∞ standard := eq.symm ▸ t.contDiff
  have md : ContDiff ℝ ∞ m := contDiff_fst.prodMk (smooth.comp contDiff_snd)
  exact smooth.comp_contDiffOn (hF.2.comp md.contDiffOn mm)

-- First straighten the collar, then compress. Both paths can be mirrored.
-- The value on the disjoint pair is the sum of the two values at the endpoint.
lemma mirror_character
    (hloc :
      let P := (fun f : E → E => SmoothSelfMap f ∧
        (∃ g : E → E, SmoothSelfMap g ∧ InvOn g f disk disk) ∧
        0 < (fderiv ℝ f 0).toLinearMap.det)
      let C := (fun χ : (E → E) → ZMod 2 =>
        (∀ f g, EqOn f g disk → χ f = χ g) ∧
        ∀ f g, P f → P g → χ (f ∘ g) = χ f + χ g)
      let I := (fun F : ℝ → E → E =>
        (∀ t ∈ Icc (0 : ℝ) 1, P (F t)) ∧
        ContDiffOn ℝ ∞ (fun z : ℝ × E => F z.1 z.2) (Icc (0 : ℝ) 1 ×ˢ disk))
      let L := (fun f : E → E => ∀ x ∈ disk, f x ≠ x →
        ‖x - ((1 / 2 : ℝ) • (PiLp.single 2 0 1 : E))‖ < 1 / 4)
      ∀ χ, C χ → (∀ F, I F → χ (F 0) = χ (F 1)) →
        ∀ u, P u → L u → χ (u ∘ (standard ∘ u ∘ standard)) = 0)
    (hgen :
      let P := (fun f : E → E => SmoothSelfMap f ∧
        (∃ g : E → E, SmoothSelfMap g ∧ InvOn g f disk disk) ∧
        0 < (fderiv ℝ f 0).toLinearMap.det)
      let I := (fun F : ℝ → E → E =>
        (∀ t ∈ Icc (0 : ℝ) 1, P (F t)) ∧
        ContDiffOn ℝ ∞ (fun z : ℝ × E => F z.1 z.2) (Icc (0 : ℝ) 1 ×ˢ disk))
      ∀ f, P f → ∃ F, I F ∧ EqOn (F 0) f disk ∧
        ∃ a : ℝ, a < 1 ∧ ∀ x ∈ disk, a < ‖x‖ → F 1 x = x) :
  let P := (fun f : E → E => SmoothSelfMap f ∧
    (∃ g : E → E, SmoothSelfMap g ∧ InvOn g f disk disk) ∧
    0 < (fderiv ℝ f 0).toLinearMap.det)
  let C := (fun χ : (E → E) → ZMod 2 =>
    (∀ f g, EqOn f g disk → χ f = χ g) ∧
    ∀ f g, P f → P g → χ (f ∘ g) = χ f + χ g)
  let I := (fun F : ℝ → E → E =>
    (∀ t ∈ Icc (0 : ℝ) 1, P (F t)) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × E => F z.1 z.2) (Icc (0 : ℝ) 1 ×ˢ disk))
  ∀ χ, C χ → (∀ F, I F → χ (F 0) = χ (F 1)) →
    ∀ f, P f → χ (standard ∘ f ∘ standard) = χ f := by
  intro P C I χ hχ hiso f hf
  obtain ⟨F, hF, h0, h1⟩ := hgen f hf
  have p := hF.1 1 (right_mem_Icc.mpr (by norm_num))
  obtain ⟨G,hG,hg0,hg1⟩ := to_small_ball (F 1) p h1
  have q := hG.1 1 (right_mem_Icc.mpr (by norm_num))
  have z := hloc χ hχ hiso (G 1) q hg1
  rw [hχ.2 _ _ q (positive_mirror q)] at z
  have dbl : χ (G 1) + χ (G 1) = 0 := by
    rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  have he : EqOn (standard ∘ F 0 ∘ standard) (standard ∘ f ∘ standard) disk :=
    fun _ hx => congrArg standard (h0 (std_smooth.1 hx))
  have he' : EqOn (standard ∘ G 0 ∘ standard) (standard ∘ F 1 ∘ standard) disk :=
    fun _ hx => congrArg standard (hg0 (std_smooth.1 hx))
  calc
    _ = χ (standard ∘ F 0 ∘ standard) := (hχ.1 _ _ he).symm
    _ = χ (standard ∘ F 1 ∘ standard) := hiso _ (mirror_family F hF)
    _ = χ (standard ∘ G 0 ∘ standard) := (hχ.1 _ _ he').symm
    _ = χ (standard ∘ G 1 ∘ standard) := hiso _ (mirror_family G hG)
    _ = χ (G 1) := add_left_cancel (z.trans dbl.symm)
    _ = χ (G 0) := (hiso G hG).symm
    _ = χ (F 1) := hχ.1 _ _ hg0
    _ = χ (F 0) := (hiso F hF).symm
    _ = χ f := hχ.1 _ _ h0

-- If a = k ∘ standard ∘ h and b = v ∘ standard ∘ u on the disk,
-- then a ∘ b = k ∘ mirror(h ∘ v) ∘ u there. The two inverse pairs
-- cancel after applying the character.
lemma parity_pair :
  let P := (fun f : E → E => SmoothSelfMap f ∧
    (∃ g : E → E, SmoothSelfMap g ∧ InvOn g f disk disk) ∧
    0 < (fderiv ℝ f 0).toLinearMap.det)
  let C := (fun χ : (E → E) → ZMod 2 =>
    (∀ f g, EqOn f g disk → χ f = χ g) ∧
    ∀ f g, P f → P g → χ (f ∘ g) = χ f + χ g)
  ∀ χ, C χ → (∀ f, P f → χ (standard ∘ f ∘ standard) = χ f) →
  ∀ a b : E → E, SmoothSelfMap a → SmoothSelfMap b →
    SmoothlyStandard a → SmoothlyStandard b → χ (a ∘ b) = 0 := by
  intro P C χ hχ hm a b ha hb sa sb
  obtain ⟨h,k,hh,hk,hi,ph,eh⟩ := orient_conj sa
  obtain ⟨u,v,hu,hv,ui,pu,eu⟩ := orient_conj sb
  have hh' : P h := ⟨hh, ⟨k,hk,hi⟩, ph⟩
  have hk' : P k := ⟨hk, ⟨h,hh,hi.symm⟩, inverse_pos hh hk hi ph⟩
  have hu' : P u := ⟨hu, ⟨v,hv,ui⟩, pu⟩
  have hv' : P v := ⟨hv, ⟨u,hu,ui.symm⟩, inverse_pos hu hv ui pu⟩
  have hone : χ id = 0 := by
    have hi' : P id :=
      ⟨id_smooth, ⟨id,id_smooth, ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩, by
        rw [fderiv_id]
        change 0 < (LinearMap.id : E →ₗ[ℝ] E).det
        rw [LinearMap.det_id]
        norm_num⟩
    have e : χ id + χ id = χ id + 0 :=
      (hχ.2 id id hi' hi').symm.trans (add_zero _).symm
    exact add_left_cancel e
  have hkh : χ k + χ h = 0 :=
    (hχ.2 k h hk' hh').symm.trans ((hχ.1 _ id (fun _ hx => hi.1 hx)).trans hone)
  have hvu : χ v + χ u = 0 :=
    (hχ.2 v u hv' hu').symm.trans ((hχ.1 _ id (fun _ hx => ui.1 hx)).trans hone)
  have eq : EqOn (a ∘ b) (k ∘ ((standard ∘ (h ∘ v) ∘ standard) ∘ u)) disk := by
    intro x hx
    simp only [Function.comp_apply]
    rw [← eu x hx, ui.1 (hb.1 hx), ← eh (b x) (hb.1 hx), hi.1 (ha.1 (hb.1 hx))]
  have hh_v : P (h ∘ v) := positive_comp hh' hv'
  have hmir : P (standard ∘ (h ∘ v) ∘ standard) := positive_mirror hh_v
  rw [hχ.1 _ _ eq, hχ.2 _ _ hk' (positive_comp hmir hu'), hχ.2 _ _ hmir hu',
    hm _ hh_v, hχ.2 _ _ hh' hv']
  calc
    _ = (χ k + χ h) + (χ v + χ u) := by abel
    _ = 0 := by rw [hkh, hvu, add_zero]

lemma compose_involutions {d s : E → E}
    (hs : SmoothSelfMap s)
    (id' : LeftInvOn d d disk) (is' : LeftInvOn s s disk)
    (hc : EqOn (d ∘ s) (s ∘ d) disk) :
    LeftInvOn (d ∘ s) (d ∘ s) disk := by
  intro x hx
  have e : d (s (s x)) = s (d (s x)) := hc (hs.1 hx)
  simp only [Function.comp_apply]
  rw [← e, is' hx, id' hx]

-- The other lift has its positive line in direction 2 instead of direction 3.
lemma lift_germ {d s : E → E} (hs : SmoothSelfMap s)
    (hl : ∀ᶠ x in 𝓝 (0 : E), s x = standard x ∧
      ∀ i : Fin 4, d x i = if i = 2 ∨ i = 3 then -x i else x i) :
    ∀ᶠ x in 𝓝 (0 : E), ∀ i : Fin 4,
      (d ∘ s) x i = if i = 2 then x i else -x i := by
  have s0 : s 0 = 0 := by
    rw [hl.self_of_nhds.1]
    ext i
    simp [std_app]
  have l := (reg_disk hs dz).continuousAt.tendsto
  rw [s0] at l
  filter_upwards [hl,l.eventually hl] with x h h'
  intro i
  rw [Function.comp_apply, h'.2 i, h.1, std_app]
  by_cases h₂ : i = 2
  · subst i
    simp [show (2 : Fin 4) ≠ 3 by decide]
  · by_cases h₃ : i = 3 <;> simp [h₂, h₃]

lemma from_germ
    (harc :
      ∀ f : E → E, SmoothSelfMap f → LeftInvOn f f disk →
        (∃ j : Fin 4, ∀ᶠ x in 𝓝 (0 : E), ∀ i : Fin 4,
          f x i = if i = j then x i else -x i) → FixedArc f)
    {f : E → E} (hf : SmoothSelfMap f) (hi : LeftInvOn f f disk) {j : Fin 4}
    (hl : ∀ᶠ x in 𝓝 (0 : E), ∀ i : Fin 4, f x i = if i = j then x i else -x i)
    (hne : ¬ SmoothlyStandard f) :
    ∃ a : E → E, SmoothSelfMap a ∧ (∀ x ∈ disk, a (a x) = x) ∧
      (∀ x ∈ Metric.ball (0 : E) 1, LinearMap.det (fderiv ℝ a x).toLinearMap < 0) ∧
      FixedArc a ∧ ¬ SmoothlyStandard a := by
  refine ⟨f, hf, fun _ hx => hi hx, ?_, harc f hf hi ⟨j, hl⟩, hne⟩
  intro x hx
  apply negative_all hf hf hi _ x (Metric.ball_subset_closedBall hx)
  rw [germ_det hl]
  norm_num

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_386964.main := by
  intro h1 h2 h3 h4
  obtain ⟨d,s,hd,hs,di,si,dc,hl,χ,hχ,hiso,hodd⟩ := h1
  have hmir := mirror_character h2 h3 χ hχ hiso
  have ls : ∀ᶠ x in 𝓝 (0 : E), ∀ i : Fin 4,
      s x i = if i = 3 then x i else -x i := by
    filter_upwards [hl] with x hx
    intro i
    rw [hx.1, std_app]
  have hds := compose_disk hd hs
  by_cases h : SmoothlyStandard s
  · refine from_germ h4 hds (compose_involutions hs di si dc) (lift_germ hs hl) ?_
    intro he
    have hz := parity_pair χ hχ hmir (d ∘ s) s hds hs he h
    have eq : EqOn ((d ∘ s) ∘ s) d disk := by
      intro x hx
      simp only [Function.comp_apply, si hx]
    exact hodd ((hχ.1 _ _ eq).symm.trans hz)
  · exact from_germ h4 hs si ls h

end OMA.R_mo_386964_R1
