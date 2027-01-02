import OMAStatements.S_mo_207060_c2

namespace OMA.S_mo_207060_c2

variable {K : Set Point} {F : Frame} {t : ℝ}

private theorem symDot (p q : Point) : dot p q = dot q p := by
  unfold dot
  ring

-- Cofactor expansion of the product of the two scalar triple products.
set_option maxHeartbeats 1200000 in
private theorem resolve (F : Frame) (t : ℝ) (p q : Point) :
    dot p q = dot (F.e t) p * dot (F.e t) q + dot (F.f t) p * dot (F.f t) q +
      dot (F.n t) p * dot (F.n t) q := by
  have h : dot (F.n t) p * dot (F.n t) q =
      (dot (F.e t) (F.e t) * dot (F.f t) (F.f t) - dot (F.e t) (F.f t)^2) * dot p q
      - dot (F.f t) (F.f t) * dot (F.e t) p * dot (F.e t) q
      - dot (F.e t) (F.e t) * dot (F.f t) p * dot (F.f t) q
      + dot (F.e t) (F.f t) * (dot (F.e t) p * dot (F.f t) q +
        dot (F.f t) p * dot (F.e t) q) := by
    rw [F.handed]
    unfold dot
    ring
  rw [h, F.ee, F.ff, F.ef]
  ring

private theorem dotSub (u p q : Point) : dot u (p-q) = dot u p - dot u q := by
  simp only [dot, Prod.fst_sub, Prod.snd_sub]
  ring

private theorem rigid (K : Set Point) (F : Frame) (g : Motion) (t : ℝ) (p q : Point) :
    sqDist (place K F g t p) (place K F g t q) = sqDist p q := by
  unfold sqDist
  rw [resolve F t (p-q) (p-q)]
  simp only [dotSub]
  conv_lhs => unfold dot
  simp only [place, Prod.fst_sub, Prod.snd_sub, rx, ry]
  linear_combination ((dot (F.e t) p - dot (F.e t) q)^2 +
    (dot (F.f t) p - dot (F.f t) q)^2) * Real.sin_sq_add_cos_sq (g.angle t)

private theorem sep {p q : Point} (h : sqDist p q = 0) : p = q := by
  simp only [sqDist, dot, Prod.fst_sub, Prod.snd_sub] at h
  have a := sq_nonneg (p.1 - q.1)
  have b := sq_nonneg (p.2.1 - q.2.1)
  have c := sq_nonneg (p.2.2 - q.2.2)
  exact Prod.ext (by nlinarith) (Prod.ext (by nlinarith) (by nlinarith))

private theorem coords {u : ℝ → Point} {d : Point} (h : HasDerivAt u d t) :
    HasDerivAt (fun s => (u s).1) d.1 t ∧
    HasDerivAt (fun s => (u s).2.1) d.2.1 t ∧
    HasDerivAt (fun s => (u s).2.2) d.2.2 t := by
  have h₂ := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t h
  exact ⟨(ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t h,
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h₂,
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h₂⟩

private theorem dotD {u v : ℝ → Point} {a b : Point}
    (h : HasDerivAt u a t) (k : HasDerivAt v b t) :
    HasDerivAt (fun s => dot (u s) (v s)) (dot a (v t) + dot (u t) b) t := by
  obtain ⟨h₁,h₂,h₃⟩ := coords h
  obtain ⟨k₁,k₂,k₃⟩ := coords k
  apply (((h₁.fun_mul k₁).add (h₂.fun_mul k₂)).add (h₃.fun_mul k₃)).congr_deriv
  unfold dot
  ring

private theorem projD {u : ℝ → Point} {a : Point} (h : HasDerivAt u a t) (p : Point) :
    HasDerivAt (fun s => dot (u s) p) (dot a p) t := by
  apply (dotD h (hasDerivAt_const t p)).congr_deriv
  simp [dot]

private theorem perpD {u v : ℝ → Point} {a b : Point} {r : ℝ}
    (h : HasDerivAt u a t) (k : HasDerivAt v b t) (hc : ∀ s, dot (u s) (v s) = r) :
    dot (v t) a + dot (u t) b = 0 := by
  rw [symDot (v t) a]
  have d := dotD h k
  simp_rw [hc] at d
  exact d.unique (hasDerivAt_const t r)

private theorem movingBasis (F : Frame) (t : ℝ) (p : Point) :
    dot (F.de t) p = spin F t * dot (F.f t) p + dot (F.de t) (F.n t) * dot (F.n t) p ∧
    dot (F.df t) p = -spin F t * dot (F.e t) p + dot (F.df t) (F.n t) * dot (F.n t) p := by
  have he : dot (F.e t) (F.de t) = 0 := by
    linarith [perpD (F.he t) (F.he t) F.ee]
  have hf : dot (F.f t) (F.df t) = 0 := by
    linarith [perpD (F.hf t) (F.hf t) F.ff]
  have hef : dot (F.e t) (F.df t) = -dot (F.f t) (F.de t) := by
    linarith [perpD (F.he t) (F.hf t) F.ef]
  unfold spin
  rw [resolve F t (F.de t) p, resolve F t (F.df t) p, he, hf, hef,
    symDot (F.n t) (F.de t), symDot (F.n t) (F.df t), symDot (F.f t) (F.de t)]
  simp

private theorem primitiveD {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (fun x => ∫ s in (0 : ℝ)..x, f s) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt

private theorem spinC (F : Frame) : Continuous (spin F) := by
  have hf : Continuous F.f := continuous_iff_continuousAt.mpr fun s => (F.hf s).continuousAt
  have hd := F.cde
  unfold spin dot
  fun_prop

private theorem yawD (F : Frame) (t : ℝ) : HasDerivAt (yaw F) (spin F t) t :=
  primitiveD (spinC F) t

private theorem speeds (hl : Differentiable ℝ (level K F)) :
    Continuous (vx K F) ∧ Continuous (vy K F) := by
  have ha : Continuous (yaw F) := continuous_iff_continuousAt.mpr fun s => (yawD F s).continuousAt
  have hn := F.hn.continuous
  have he := F.cde
  have hf := F.cdf
  have hc := hl.continuous
  unfold vx vy rx ry dot
  constructor <;> fun_prop

private theorem above (hk : IsCompact K) (F : Frame) (t : ℝ) {p : Point} (hp : p ∈ K) :
    0 ≤ dot (F.n t) p - level K F t := by
  have h : Continuous (fun x => dot (F.n t) x) := by unfold dot; fun_prop
  exact sub_nonneg.mpr (csInf_le (hk.image h).bddBelow ⟨p,hp,rfl⟩)

private theorem vertical (hk : IsCompact K) (hl : Differentiable ℝ (level K F))
    {p : Point} (hp : p ∈ face K F t) :
    HasDerivAt (fun s => dot (F.n s) p - level K F s) 0 t := by
  have d := (projD (F.hn t).hasDerivAt p).sub (hl t).hasDerivAt
  have hmin : IsLocalMin (fun s => dot (F.n s) p - level K F s) t := by
    apply Filter.Eventually.of_forall
    intro s
    change dot (F.n t) p - level K F t ≤ dot (F.n s) p - level K F s
    rw [hp.2, sub_self]
    exact above hk F s hp.1
  exact d.congr_deriv (hmin.hasDerivAt_eq_zero d)

private noncomputable def tiltX (K : Set Point) (F : Frame) (g : Motion) (t : ℝ) : ℝ :=
  level K F t * rx (g.angle t) (dot (F.de t) (F.n t)) (dot (F.df t) (F.n t))

private noncomputable def tiltY (K : Set Point) (F : Frame) (g : Motion) (t : ℝ) : ℝ :=
  level K F t * ry (g.angle t) (dot (F.de t) (F.n t)) (dot (F.df t) (F.n t))

-- The two horizontal components are affine in the contact coordinates.
private theorem horizontal {g : Motion} {a b d : ℝ} {p : Point}
    (ha : HasDerivAt g.angle a t) (hb : HasDerivAt g.u b t) (hd : HasDerivAt g.v d t)
    (hp : p ∈ face K F t) :
    HasDerivAt (fun s => (place K F g s p).1)
      (b + tiltX K F g t - (a - spin F t) * ((place K F g t p).2.1 - g.v t)) t ∧
    HasDerivAt (fun s => (place K F g s p).2.1)
      (d + tiltY K F g t + (a - spin F t) * ((place K F g t p).1 - g.u t)) t := by
  have x := projD (F.he t) p
  have y := projD (F.hf t) p
  obtain ⟨ex,ey⟩ := movingBasis F t p
  constructor
  · apply (hb.add ((ha.cos.fun_mul x).sub (ha.sin.fun_mul y))).congr_deriv
    simp only [place, tiltX, ry, rx, ex, ey, hp.2]
    ring
  · apply (hd.add ((ha.sin.fun_mul x).add (ha.cos.fun_mul y))).congr_deriv
    simp only [place, tiltY, ry, rx, ex, ey, hp.2]
    ring

private theorem rollsByIntegral (hk : IsCompact K) (hl : Differentiable ℝ (level K F)) :
    Rolls K F (integrateRoll K F) := by
  have ha : ∀ s, HasDerivAt (integrateRoll K F).angle (spin F s) s := yawD F
  have hu : ∀ s, HasDerivAt (integrateRoll K F).u (vx K F s) s := primitiveD (speeds hl).1
  have hv : ∀ s, HasDerivAt (integrateRoll K F).v (vy K F s) s := primitiveD (speeds hl).2
  refine ⟨?_, ?_, ?_, fun s => (ha s).differentiableAt,
    fun s => (hu s).differentiableAt, fun s => (hv s).differentiableAt, ?_⟩
  · simp [integrateRoll, yaw]
  · simp [integrateRoll]
  · simp [integrateRoll]
  intro s p hp
  obtain ⟨hx, hy⟩ := horizontal (ha s) (hu s) (hv s) hp
  apply (hx.prodMk (hy.prodMk (vertical hk hl hp))).congr_deriv
  simp [tiltX, tiltY, integrateRoll, vx, vy]

-- At a contact, recover the derivative of the support level from the
-- vertical component of the velocity of that fixed material point.
private theorem levelNecessary {g : Motion} (hg : Rolls K F g)
    (hpair : ∀ s, ∃ p q : Point, p ≠ q ∧ face K F s = {p,q}) :
    Differentiable ℝ (level K F) := by
  intro s
  obtain ⟨p, q, _, he⟩ := hpair s
  have hp : p ∈ face K F s := by rw [he]; simp
  obtain ⟨_, _, _, _, _, _, hs⟩ := hg
  have dz : HasDerivAt (fun r => dot (F.n r) p - level K F r) 0 s :=
    (coords (hs s p hp)).2.2
  have d := (projD (F.hn s).hasDerivAt p).sub dz
  have ident : level K F = (fun r => dot (F.n r) p) -
      (fun r => dot (F.n r) p - level K F r) := by
    funext r
    exact (sub_sub_cancel (dot (F.n r) p) (level K F r)).symm
  rw [ident]
  exact d.differentiableAt

private theorem forced {g : Motion} (hg : Rolls K F g) {p : Point} (hp : p ∈ face K F t) :
    deriv g.u t + tiltX K F g t -
      (deriv g.angle t - spin F t) * ((place K F g t p).2.1 - g.v t) = 0 ∧
    deriv g.v t + tiltY K F g t +
      (deriv g.angle t - spin F t) * ((place K F g t p).1 - g.u t) = 0 := by
  obtain ⟨_, _, _, ha, hu, hv, hs⟩ := hg
  obtain ⟨hx,hy⟩ := horizontal (ha t).hasDerivAt (hu t).hasDerivAt (hv t).hasDerivAt hp
  obtain ⟨zx,zy,_⟩ := coords (hs t p hp)
  exact ⟨hx.unique zx, hy.unique zy⟩

private theorem injectPlace (K : Set Point) (F : Frame) (g : Motion) (t : ℝ) :
    Function.Injective (place K F g t) := by
  intro p q heq
  apply sep
  rw [← rigid K F g t p q, heq]
  simp [sqDist, dot]

private theorem angleRate {g : Motion} (hg : Rolls K F g)
    (hpair : ∃ p q : Point, p ≠ q ∧ face K F t = {p, q}) :
    deriv g.angle t = spin F t := by
  obtain ⟨p,q,hne,hface⟩ := hpair
  have hp : p ∈ face K F t := by rw [hface]; simp
  have hq : q ∈ face K F t := by rw [hface]; simp
  obtain ⟨xp,yp⟩ := forced hg hp
  obtain ⟨xq,yq⟩ := forced hg hq
  by_contra h
  have hd := sub_ne_zero.mpr h
  apply hne
  apply injectPlace K F g t
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · apply mul_left_cancel₀ hd
    linear_combination yp - yq
  · apply mul_left_cancel₀ hd
    linear_combination xq - xp
  · simp only [place, hp.2, hq.2]

private theorem fromRate {f g : ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Continuous g)
    (h₀ : f 0 = 0) (h : ∀ s, deriv f s = g s) :
    f = fun x => ∫ s in (0 : ℝ)..x, g s := by
  have d : ∀ x, HasDerivAt (fun y => f y - ∫ s in (0 : ℝ)..y, g s) 0 x := by
    intro x
    apply ((hf x).hasDerivAt.sub (primitiveD hg x)).congr_deriv
    rw [h, sub_self]
  funext x
  have k := is_const_of_deriv_eq_zero (fun y => (d y).differentiableAt)
    (fun y => (d y).deriv) x 0
  simpa [h₀, sub_eq_zero] using k

private theorem uniqueness (hl : Differentiable ℝ (level K F))
    (hpair : ∀ s, ∃ p q : Point, p ≠ q ∧ face K F s = {p,q})
    {g : Motion} (hg : Rolls K F g) : g = integrateRoll K F := by
  obtain ⟨ha₀,hu₀,hv₀,ha,hu,hv,_⟩ := id hg
  have ha' : ∀ s, deriv g.angle s = spin F s := fun s => angleRate hg (hpair s)
  have ea : g.angle = yaw F := fromRate ha (spinC F) ha₀ ha'
  have trans : ∀ s, deriv g.u s = vx K F s ∧ deriv g.v s = vy K F s := by
    intro s
    obtain ⟨p, q, _, he⟩ := hpair s
    have hp : p ∈ face K F s := by rw [he]; simp
    obtain ⟨hx,hy⟩ := forced hg hp
    rw [ha' s] at hx hy
    simp only [sub_self, zero_mul, sub_zero, add_zero, tiltX, tiltY, ea] at hx hy
    unfold vx vy
    rw [neg_mul, neg_mul]
    exact ⟨eq_neg_of_add_eq_zero_left hx, eq_neg_of_add_eq_zero_left hy⟩
  have eu : g.u = (integrateRoll K F).u := fromRate hu (speeds hl).1 hu₀ fun s => (trans s).1
  have ev : g.v = (integrateRoll K F).v := fromRate hv (speeds hl).2 hv₀ fun s => (trans s).2
  change g.angle = (integrateRoll K F).angle at ea
  change Motion.mk g.angle g.u g.v = integrateRoll K F
  rw [ea, eu, ev]

private theorem tracks (K : Set Point) (F : Frame) (g : Motion) (t : ℝ) :
    ground K F g t = place K F g t '' face K F t := by
  ext r
  constructor
  · rintro ⟨⟨p,hp,rfl⟩,hz⟩
    exact ⟨p, ⟨hp, sub_eq_zero.mp hz⟩, rfl⟩
  · rintro ⟨p,⟨hp,he⟩,rfl⟩
    exact ⟨⟨p,hp,rfl⟩, sub_eq_zero.mpr he⟩

end OMA.S_mo_207060_c2

open OMA.S_mo_207060_c2

theorem OMA.solution : type_of% @OMA.S_mo_207060_c2.main := by
  intro K c F hk hpair
  refine ⟨⟨?_, fun hl => ⟨_, rollsByIntegral hk hl⟩⟩, rollsByIntegral hk,
    rigid K F (integrateRoll K F),
    fun t _ hp => above hk F t hp, ?_⟩
  · rintro ⟨g,hg⟩
    exact levelNecessary hg hpair
  intro g hg
  have h := uniqueness (levelNecessary hg hpair) hpair hg
  subst g
  refine ⟨rfl, rfl, fun t => ⟨tracks K F _ t, ?_⟩⟩
  obtain ⟨p,q,hne,he⟩ := hpair t
  let f := place K F (integrateRoll K F) t
  refine ⟨f p, f q, (injectPlace K F (integrateRoll K F) t).ne hne, ?_⟩
  rw [tracks, he, Set.image_insert_eq, Set.image_singleton]
