import OMAStatements.S_mo_440773_c2
import Mathlib

namespace P440773
open OMA.S_mo_440773_c2 Matrix

abbrev SL := SpecialLinearGroup (Fin 2) ℂ

lemma sqrt_ex (c : ℂ) : ∃ s : ℂ, s ^ 2 = c := ⟨_, Complex.cpow_nat_inv_pow c two_ne_zero⟩

/-- the knot relation for a pair -/
def R {G : Type} [Group G] (x y : G) : Prop := x⁻¹ * y * x * y⁻¹ * x = y * (x⁻¹ * y * x * y⁻¹)

lemma R_conj {G : Type} [Group G] (g : G) {x y : G} (h : R x y) : R (g * x * g⁻¹) (g * y * g⁻¹) := by
  have := congrArg (fun t => g * t * g⁻¹) h
  unfold R
  convert this using 1 <;> group

lemma ext4 {A B : SL} (h1 : A.1 0 0 = B.1 0 0) (h2 : A.1 0 1 = B.1 0 1) (h3 : A.1 1 0 = B.1 1 0)
    (h4 : A.1 1 1 = B.1 1 1) : A = B := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

lemma me (A B : SL) (i j : Fin 2) : (A * B).1 i j = A.1 i 0 * B.1 0 j + A.1 i 1 * B.1 1 j := by
  show (A.1 * B.1) i j = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

lemma i00 (A : SL) : (A⁻¹).1 0 0 = A.1 1 1 := by rw [SpecialLinearGroup.SL2_inv_expl]; simp
lemma i01 (A : SL) : (A⁻¹).1 0 1 = -A.1 0 1 := by rw [SpecialLinearGroup.SL2_inv_expl]; simp
lemma i10 (A : SL) : (A⁻¹).1 1 0 = -A.1 1 0 := by rw [SpecialLinearGroup.SL2_inv_expl]; simp
lemma i11 (A : SL) : (A⁻¹).1 1 1 = A.1 0 0 := by rw [SpecialLinearGroup.SL2_inv_expl]; simp

lemma tr_conj (W A : SL) : (W * A * W⁻¹).1.trace = A.1.trace := by
  have hd := W.2
  rw [det_fin_two] at hd
  rw [trace_fin_two, trace_fin_two]
  simp only [me, i00, i01, i10, i11]
  linear_combination (A.1 0 0 + A.1 1 1) * hd

lemma R_b {G : Type} [Group G] {x y : G} (h : R x y) :
    y = (x⁻¹ * y * x * y⁻¹) * x * (x⁻¹ * y * x * y⁻¹)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq]; exact h.symm

def mk2 (p q r s : ℂ) (h : p * s - q * r = 1) : SL := ⟨!![p, q; r, s], by rw [det_fin_two]; simpa using h⟩

lemma m00 (p q r s : ℂ) (h) : (mk2 p q r s h).1 0 0 = p := rfl
lemma m01 (p q r s : ℂ) (h) : (mk2 p q r s h).1 0 1 = q := rfl
lemma m10 (p q r s : ℂ) (h) : (mk2 p q r s h).1 1 0 = r := rfl
lemma m11 (p q r s : ℂ) (h) : (mk2 p q r s h).1 1 1 = s := rfl

lemma jordan (A : SL) (ht : A.1.trace = 2) (hA : A ≠ 1) : ∃ Q : SL, A * Q = Q * U := by
  have hd := A.2
  rw [det_fin_two] at hd
  rw [trace_fin_two] at ht
  by_cases hr : A.1 1 0 = 0
  · have h1 : A.1 0 0 = 1 := by
      have : (A.1 0 0 - 1) ^ 2 = 0 := by
        linear_combination (-1 : ℂ) * hd + A.1 0 0 * ht - A.1 0 1 * hr
      have := pow_eq_zero_iff (two_ne_zero) |>.1 this
      linear_combination this
    have h2 : A.1 1 1 = 1 := by linear_combination ht - h1
    have hq : A.1 0 1 ≠ 0 := fun h => hA (ext4 (by simp [h1]) (by simp [h]) (by simp [hr]) (by simp [h2]))
    obtain ⟨s, hs⟩ := sqrt_ex (A.1 0 1)
    have hs0 : s ≠ 0 := by rintro rfl; simp at hs; exact hq hs.symm
    refine ⟨mk2 (A.1 0 1 / s) 0 0 (1 / s) (by field_simp; rw [← hs]; ring), ?_⟩
    apply ext4 <;> (simp only [me, m00, m01, m10, m11]; simp [U, h1, h2, hr]) <;> ring
  · obtain ⟨s, hs⟩ := sqrt_ex (-A.1 1 0)
    have hs0 : s ≠ 0 := by rintro rfl; simp at hs; exact hr hs
    refine ⟨mk2 ((A.1 0 0 - 1) / s) (1 / s) (A.1 1 0 / s) 0 (by field_simp; linear_combination -hs), ?_⟩
    apply ext4 <;> (simp only [me, m00, m01, m10, m11]; simp [U]) <;> field_simp
    · linear_combination -hd + A.1 0 0 * ht
    · ring
    · linear_combination ht

lemma upper (B : SL) (ht : B.1.trace = 2) (h : R U B) :
    ∃ T : SL, T * U * T⁻¹ = U ∧ (T * B * T⁻¹ = U ∨ ∃ z : ℂ, z ^ 2 - z + 1 = 0 ∧ T * B * T⁻¹ = L z) := by
  have hd := B.2
  rw [det_fin_two] at hd
  rw [trace_fin_two] at ht
  by_cases hr : B.1 1 0 = 0
  · have h1 : B.1 0 0 = 1 := by
      have : (B.1 0 0 - 1) ^ 2 = 0 := by
        linear_combination (-1 : ℂ) * hd + B.1 0 0 * ht - B.1 0 1 * hr
      have := pow_eq_zero_iff (two_ne_zero) |>.1 this
      linear_combination this
    have h2 : B.1 1 1 = 1 := by linear_combination ht - h1
    have hc : U * B = B * U := by
      apply ext4 <;> (simp only [me, i00, i01, i10, i11]; simp [U, h1, h2, hr]) <;> ring
    refine ⟨1, by simp, Or.inl ?_⟩
    have e : U⁻¹ * B * U * B⁻¹ = 1 := by rw [mul_assoc U⁻¹, ← hc]; group
    unfold R at h
    rw [e] at h
    simpa using h.symm
  · set z := B.1 1 0 with hz
    let T : SL := ⟨!![1, -(B.1 0 0 - 1) / z; 0, 1], by simp⟩
    have hTU : T * U * T⁻¹ = U := by
      rw [mul_inv_eq_iff_eq_mul]
      apply ext4 <;> (simp only [me, i00, i01, i10, i11]; simp [T, U]) <;> ring
    have hTB : T * B * T⁻¹ = L z := by
      rw [mul_inv_eq_iff_eq_mul]
      apply ext4 <;> (simp only [me, i00, i01, i10, i11]; simp [T, L, ← hz]) <;> field_simp
      · ring
      · linear_combination -hd + ht
      · linear_combination ht
    refine ⟨T, hTU, Or.inr ⟨z, ?_, hTB⟩⟩
    have h' := R_conj T h
    rw [hTU, hTB] at h'
    have h2 := congrArg (fun M : SL => M.1 0 1) h'
    (simp only [me, i00, i01, i10, i11] at h2; simp [U, L] at h2)
    linear_combination h2

lemma Lrel (z : ℂ) (hz : z ^ 2 - z + 1 = 0) : R U (L z) := by
  unfold R
  apply ext4 <;> (simp only [me, i00, i01, i10, i11]; simp [U, L])
  · linear_combination hz
  · right; linear_combination hz
  · ring

/-- the representation given by a pair satisfying the relation -/
lemma mkrep (x y : PSL) (h : R x y) : ∃ ρ : Knot →* PSL, ρ a = x ∧ ρ b = y := by
  have hr : ∀ r ∈ ({w * FreeGroup.of 0 * (FreeGroup.of 1 * w)⁻¹} : Set (FreeGroup (Fin 2))),
      FreeGroup.lift ![x, y] r = 1 := by
    rintro _ rfl
    unfold R at h
    simp only [w, map_mul, map_inv, FreeGroup.lift_apply_of, cons_val_zero, cons_val_one]
    rw [h]; group
  exact ⟨PresentedGroup.toGroup hr, by simp [a], by simp [b]⟩

lemma rel (ρ : Knot →* PSL) : R (ρ a) (ρ b) := by
  let φ : FreeGroup (Fin 2) →* PSL := ρ.comp (PresentedGroup.mk _)
  have h : φ (w * FreeGroup.of 0 * (FreeGroup.of 1 * w)⁻¹) = 1 := by
    have h0 : (PresentedGroup.mk ({w * FreeGroup.of 0 * (FreeGroup.of 1 * w)⁻¹} : Set (FreeGroup (Fin 2))))
      (w * FreeGroup.of 0 * (FreeGroup.of 1 * w)⁻¹) = 1 :=
      PresentedGroup.one_of_mem (Set.mem_singleton _)
    exact (congrArg ρ h0).trans (map_one ρ)
  have hw : φ w = (ρ a)⁻¹ * ρ b * ρ a * (ρ b)⁻¹ := by
    show φ ((FreeGroup.of 0)⁻¹ * FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹) = _
    simp only [map_mul, map_inv]
    rfl
  rw [map_mul, map_inv, mul_inv_eq_one, map_mul, map_mul, hw] at h
  exact h

lemma cls_eq {A B : SL} (h : cls A = cls B) : A.1 = B.1 ∨ A.1 = -B.1 := by
  have h1 : A⁻¹ * B ∈ Subgroup.center SL := (QuotientGroup.eq (s := Subgroup.center SL)).1 h
  obtain ⟨r, hr, hr'⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 h1
  have h2 : B.1 = A.1 * (scalar (Fin 2)) r := by
    rw [hr']
    have : B = A * (A⁻¹ * B) := by group
    exact congrArg (fun M : SL => M.1) this
  have hr2 : r ^ 2 = 1 := by simpa using hr
  rcases (by simpa using hr2 : r = 1 ∨ r = -1) with rfl | rfl
  · left; rw [h2]; simp
  · right; rw [h2]; ext i j; simp

lemma lift (A : SL) (ht : A.1.trace = 2) (y : PSL) (h : R (cls A) y) :
    ∃ B : SL, cls B = y ∧ B.1.trace = 2 ∧ R A B := by
  obtain ⟨B, rfl⟩ := QuotientGroup.mk'_surjective _ y
  change R (cls A) (cls B) at h
  have h1 : cls (A⁻¹ * B * A * B⁻¹ * A) = cls (B * (A⁻¹ * B * A * B⁻¹)) := by
    simpa [R] using h
  have tr : ∀ B : SL, R A B → B.1.trace = 2 := fun B h =>
    (congrArg (fun M : SL => M.1.trace) (R_b h)).trans ((tr_conj _ _).trans ht)
  rcases cls_eq h1 with h2 | h2
  · have h3 : R A B := Subtype.ext h2
    exact ⟨B, rfl, tr _ h3, h3⟩
  · have hneg : cls (-B) = cls B := by
      refine QuotientGroup.eq.2 (Matrix.SpecialLinearGroup.mem_center_iff.2 ⟨-1, by rw [Fintype.card_fin]; norm_num, ?_⟩)
      have : (-B)⁻¹ * B = -1 := by rw [inv_neg, neg_mul, inv_mul_cancel]
      rw [this]; ext i j; fin_cases i <;> fin_cases j <;> simp
    have h3 : R A (-B) := by
      unfold R
      apply Subtype.ext
      have e1 : A⁻¹ * -B * A * (-B)⁻¹ = A⁻¹ * B * A * B⁻¹ := by
        rw [inv_neg]; simp only [mul_neg, neg_mul, neg_neg]
      rw [e1, h2]; simp
    exact ⟨-B, hneg, tr _ h3, h3⟩

lemma ext_rep {ρ σ : Knot →* PSL} (h1 : ρ a = σ a) (h2 : ρ b = σ b) : ρ = σ := by
  apply PresentedGroup.ext
  intro x
  fin_cases x
  · exact h1
  · exact h2

lemma classify (ρ : Knot →* PSL) (h : IsBoundaryParabolic ρ) : ρ = 1 ∨
      ∃ g, conj g ρ a = cls U ∧
        (conj g ρ b = cls U ∨ ∃ z : ℂ, z ^ 2 - z + 1 = 0 ∧ conj g ρ b = cls (L z)) := by
  obtain ⟨A, ht, hA⟩ := h
  have hrel := rel ρ
  by_cases h1 : A = 1
  · left
    have ha : ρ a = 1 := by rw [← hA, h1, map_one]
    have hb : ρ b = 1 := by
      unfold R at hrel
      rw [ha] at hrel
      simpa using hrel.symm
    exact ext_rep (by simpa using ha) (by simpa using hb)
  · right
    rw [← hA] at hrel
    obtain ⟨B, hB, hBt, hR⟩ := lift A ht _ hrel
    obtain ⟨Q, hQ⟩ := jordan A ht h1
    have hU : Q⁻¹ * A * Q⁻¹⁻¹ = U := by rw [inv_inv, mul_assoc, hQ]; group
    have hR' := R_conj Q⁻¹ hR
    rw [hU] at hR'
    have hBt' : (Q⁻¹ * B * Q⁻¹⁻¹).1.trace = 2 := (tr_conj _ _).trans hBt
    obtain ⟨T, hT1, hT2⟩ := upper _ hBt' hR'
    refine ⟨cls (T * Q⁻¹), ?_, ?_⟩
    · show cls (T * Q⁻¹) * ρ a * (cls (T * Q⁻¹))⁻¹ = cls U
      rw [← hA, ← hT1, ← hU, ← map_inv, ← map_mul, ← map_mul]
      congr 1; group
    · have e : conj (cls (T * Q⁻¹)) ρ b = cls (T * (Q⁻¹ * B * Q⁻¹⁻¹) * T⁻¹) := by
        show cls (T * Q⁻¹) * ρ b * (cls (T * Q⁻¹))⁻¹ = _
        rw [← hB, ← map_inv, ← map_mul, ← map_mul]
        congr 1; group
      rw [e]
      rcases hT2 with h | ⟨z, hz, h⟩
      · left; rw [h]
      · right; exact ⟨z, hz, by rw [h]⟩

lemma bp {ρ : Knot →* PSL} (h : ρ a = cls U) : IsBoundaryParabolic ρ :=
  ⟨U, by simp [U, trace_fin_two]; norm_num, h.symm⟩

lemma R_cls {A B : SL} (h : R A B) : R (cls A) (cls B) := by
  have := congrArg cls h
  simpa [R] using this

lemma nonab (z : ℂ) (hz : z ^ 2 - z + 1 = 0) : cls U * cls (L z) ≠ cls (L z) * cls U := by
  intro h
  rw [← map_mul, ← map_mul] at h
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  rcases cls_eq h with h | h
  · have := congrFun (congrFun h 0) 0
    (simp only [me, i00, i01, i10, i11] at this; simp [U, L] at this)
    exact hz0 this
  · have := congrFun (congrFun h 0) 1
    rw [Matrix.neg_apply] at this
    (simp only [me, i00, i01, i10, i11] at this; simp [U, L] at this)
    norm_num [← sub_eq_zero] at this

lemma roots : ∃ z₁ z₂ : ℂ, z₁ ^ 2 - z₁ + 1 = 0 ∧ z₂ ^ 2 - z₂ + 1 = 0 ∧
    ∀ z : ℂ, z ^ 2 - z + 1 = 0 → z = z₁ ∨ z = z₂ := by
  obtain ⟨s, hs⟩ := sqrt_ex (-3 : ℂ)
  refine ⟨(1 + s) / 2, (1 - s) / 2, by linear_combination (1 / 4 : ℂ) * hs,
    by linear_combination (1 / 4 : ℂ) * hs, fun z hz => ?_⟩
  have : (z - (1 + s) / 2) * (z - (1 - s) / 2) = 0 := by linear_combination hz + (-1 / 4 : ℂ) * hs
  rcases mul_eq_zero.1 this with h | h
  · left; linear_combination h
  · right; linear_combination h

lemma values (vol : (Knot →* PSL) → ℝ) (hv : ∀ g ρ, vol (conj g ρ) = vol ρ) :
    {v | ∃ ρ, IsBoundaryParabolic ρ ∧ vol ρ = v}.Finite ∧
      {v | ∃ ρ, IsBoundaryParabolic ρ ∧ vol ρ = v}.ncard ≤ 4 := by
  obtain ⟨z₁, z₂, h1, h2, h12⟩ := roots
  obtain ⟨σ, hσa, hσb⟩ := mkrep (cls U) (cls U) (by unfold R; group)
  obtain ⟨σ₁, ha1, hb1⟩ := mkrep _ _ (R_cls (Lrel z₁ h1))
  obtain ⟨σ₂, ha2, hb2⟩ := mkrep _ _ (R_cls (Lrel z₂ h2))
  have hsub : {v | ∃ ρ, IsBoundaryParabolic ρ ∧ vol ρ = v} ⊆
      (({vol 1, vol σ, vol σ₁, vol σ₂} : Finset ℝ) : Set ℝ) := by
    rintro _ ⟨ρ, hρ, rfl⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases classify ρ hρ with rfl | ⟨g, hga, hgb | ⟨z, hz, hgb⟩⟩
    · left; rfl
    · right; left
      rw [← hv g ρ, ext_rep (hga.trans hσa.symm) (hgb.trans hσb.symm)]
    · right; right
      rcases h12 z hz with rfl | rfl
      · left; rw [← hv g ρ, ext_rep (hga.trans ha1.symm) (hgb.trans hb1.symm)]
      · right; rw [← hv g ρ, ext_rep (hga.trans ha2.symm) (hgb.trans hb2.symm)]
  refine ⟨(Finset.finite_toSet _).subset hsub, ?_⟩
  refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  exact Finset.card_le_four

end P440773

theorem OMA.solution : type_of% @OMA.S_mo_440773_c2.main := by
  refine ⟨P440773.classify, ?_, fun z hz => ?_, P440773.values⟩
  · obtain ⟨σ, h1, h2⟩ := P440773.mkrep (OMA.S_mo_440773_c2.cls OMA.S_mo_440773_c2.U)
      (OMA.S_mo_440773_c2.cls OMA.S_mo_440773_c2.U) (by unfold P440773.R; group)
    exact ⟨σ, P440773.bp h1, h1, h2⟩
  · obtain ⟨σ, h1, h2⟩ := P440773.mkrep _ _ (P440773.R_cls (P440773.Lrel z hz))
    exact ⟨σ, P440773.bp h1, h1, h2, by rw [h1, h2]; exact P440773.nonab z hz⟩
