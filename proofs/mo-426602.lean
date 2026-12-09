import OMAStatements.S_mo_426602
import Mathlib

namespace OMA.MO426602

open scoped ENNReal
open Filter Topology

def IsU (m : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞) (u a : ℝ≥0∞) : Prop := ∃ b, m a b = u ∧ m b a = u

theorem part1 (m : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞) (u : ℝ≥0∞)
    (hm : Continuous (fun p : ℝ≥0∞ × ℝ≥0∞ => m p.1 p.2))
    (hassoc : ∀ a b c, m (m a b) c = m a (m b c))
    (hul : ∀ a, m u a = a) (hur : ∀ a, m a u = a) : u = 0 ∨ u = ∞ := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hu0, hutop⟩ := hcon
  have hupos : 0 < u := pos_iff_ne_zero.mpr hu0
  have hult : u < ∞ := lt_top_iff_ne_top.mpr hutop
  have hc1 : ∀ b, Continuous (fun a => m a b) := fun b =>
    hm.comp (continuous_id.prodMk continuous_const)
  have hc2 : ∀ a, Continuous (fun b => m a b) := fun a =>
    hm.comp (continuous_const.prodMk continuous_id)
  have hGmul : ∀ a b, IsU m u a → IsU m u b → IsU m u (m a b) := by
    rintro a b ⟨a', ha1, ha2⟩ ⟨b', hb1, hb2⟩
    refine ⟨m b' a', ?_, ?_⟩
    · rw [hassoc, ← hassoc b, hb1, hul, ha1]
    · rw [hassoc, ← hassoc a', ha2, hul, hb2]
  have hV : ∀ a, m a 0 < u → u < m a ∞ → m 0 a < u → u < m ∞ a → IsU m u a := by
    intro a h1 h2 h3 h4
    obtain ⟨x, hx⟩ : ∃ x, m a x = u :=
      intermediate_value_univ (0 : ℝ≥0∞) ∞ (hc2 a) ⟨h1.le, h2.le⟩
    obtain ⟨y, hy⟩ : ∃ y, m y a = u :=
      intermediate_value_univ (0 : ℝ≥0∞) ∞ (hc1 a) ⟨h3.le, h4.le⟩
    have hxy : y = x := by
      calc y = m y u := (hur y).symm
        _ = m y (m a x) := by rw [hx]
        _ = m (m y a) x := (hassoc y a x).symm
        _ = m u x := by rw [hy]
        _ = x := hul x
    exact ⟨x, hx, hxy ▸ hy⟩
  have hVopen : IsOpen {a | m a 0 < u ∧ u < m a ∞ ∧ m 0 a < u ∧ u < m ∞ a} :=
    (isOpen_lt (hc1 0) continuous_const).inter ((isOpen_lt continuous_const (hc1 ∞)).inter
      ((isOpen_lt (hc2 0) continuous_const).inter (isOpen_lt continuous_const (hc2 ∞))))
  have huV : u ∈ {a | m a 0 < u ∧ u < m a ∞ ∧ m 0 a < u ∧ u < m ∞ a} := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · show m u 0 < u
      rw [hul]
      exact hupos
    · show u < m u ∞
      rw [hul]
      exact hult
    · show m 0 u < u
      rw [hur]
      exact hupos
    · show u < m ∞ u
      rw [hur]
      exact hult
  have hGopen : IsOpen {a | IsU m u a} := by
    rw [isOpen_iff_mem_nhds]
    rintro g ⟨g', hg1, hg2⟩
    have hmem : (fun a => m g' a) ⁻¹' {a | m a 0 < u ∧ u < m a ∞ ∧ m 0 a < u ∧ u < m ∞ a} ∈ 𝓝 g := by
      apply (hc2 g').continuousAt.preimage_mem_nhds
      apply hVopen.mem_nhds
      show m g' g ∈ _
      rw [hg2]
      exact huV
    filter_upwards [hmem] with a ha
    obtain ⟨q1, q2, q3, q4⟩ := ha
    have hb : IsU m u (m g' a) := hV _ q1 q2 q3 q4
    have hga : m g (m g' a) = a := by rw [← hassoc, hg1, hul]
    show IsU m u a
    rw [← hga]
    exact hGmul g _ ⟨g', hg1, hg2⟩ hb
  have hGclosed : IsClosed {a | IsU m u a} := by
    have hcl : IsClosed {p : ℝ≥0∞ × ℝ≥0∞ | m p.1 p.2 = u ∧ m p.2 p.1 = u} :=
      (isClosed_eq hm continuous_const).inter
        (isClosed_eq (hm.comp continuous_swap) continuous_const)
    have hEq : {a | IsU m u a} = Prod.fst '' {p : ℝ≥0∞ × ℝ≥0∞ | m p.1 p.2 = u ∧ m p.2 p.1 = u} := by
      ext a
      constructor
      · rintro ⟨b, h1, h2⟩
        exact ⟨(a, b), ⟨h1, h2⟩, rfl⟩
      · rintro ⟨⟨a', b⟩, ⟨h1, h2⟩, rfl⟩
        exact ⟨b, h1, h2⟩
    rw [hEq]
    exact isClosedMap_fst_of_compactSpace _ hcl
  have hGuniv : {a | IsU m u a} = Set.univ := by
    rcases isClopen_iff.mp ⟨hGclosed, hGopen⟩ with h | h
    · have hu : u ∈ {a | IsU m u a} := ⟨u, hul u, hul u⟩
      rw [h] at hu
      simp at hu
    · exact h
  obtain ⟨x, hx⟩ : ∃ x, m 0 x = x :=
    intermediate_value_univ₂ (hc2 0) continuous_id (a := ∞) (b := 0) le_top zero_le
  have hxU : x ∈ {a | IsU m u a} := by
    rw [hGuniv]
    exact Set.mem_univ x
  obtain ⟨x', hx1, hx2⟩ := hxU
  apply hu0
  calc u = m x x' := hx1.symm
    _ = m (m 0 x) x' := by rw [hx]
    _ = m 0 (m x x') := hassoc 0 x x'
    _ = m 0 u := by rw [hx1]
    _ = 0 := hur 0

noncomputable def h (a : ℝ≥0∞) : ℝ := 2 * ((1 + a)⁻¹).toReal - 1

noncomputable def k (t : ℝ) : ℝ≥0∞ := (ENNReal.ofReal ((t + 1) / 2))⁻¹ - 1

theorem inv_ne_top' (a : ℝ≥0∞) : (1 + a)⁻¹ ≠ ∞ := by simp

theorem inv_le_one'' (a : ℝ≥0∞) : (1 + a)⁻¹ ≤ 1 := by
  rw [ENNReal.inv_le_one]
  exact le_self_add

theorem h_mem (a : ℝ≥0∞) : -1 ≤ h a ∧ h a ≤ 1 := by
  have h0 : 0 ≤ ((1 + a)⁻¹).toReal := ENNReal.toReal_nonneg
  have h1 : ((1 + a)⁻¹).toReal ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top (inv_le_one'' a)
    simpa using this
  unfold h
  constructor <;> linarith

theorem k_h (a : ℝ≥0∞) : k (h a) = a := by
  unfold k h
  have e : (2 * ((1 + a)⁻¹).toReal - 1 + 1) / 2 = ((1 + a)⁻¹).toReal := by ring
  rw [e, ENNReal.ofReal_toReal (inv_ne_top' a), inv_inv]
  exact ENNReal.add_sub_cancel_left ENNReal.one_ne_top

theorem h_k (t : ℝ) (h1 : -1 ≤ t) (h2 : t ≤ 1) : h (k t) = t := by
  unfold k h
  have hs0 : 0 ≤ (t + 1) / 2 := by linarith
  have hs1 : ENNReal.ofReal ((t + 1) / 2) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have e : 1 + ((ENNReal.ofReal ((t + 1) / 2))⁻¹ - 1) = (ENNReal.ofReal ((t + 1) / 2))⁻¹ :=
    add_tsub_cancel_of_le (ENNReal.one_le_inv.mpr hs1)
  rw [e, inv_inv, ENNReal.toReal_ofReal hs0]
  ring

theorem h_cont : Continuous h := by
  unfold h
  have hc0 : Continuous (fun a : ℝ≥0∞ => 1 + a) := continuous_const_add 1
  have hci : Continuous (fun a : ℝ≥0∞ => (1 + a)⁻¹) := continuous_inv.comp hc0
  have hc : Continuous (fun a : ℝ≥0∞ => ((1 + a)⁻¹).toReal) :=
    ENNReal.continuousOn_toReal.comp_continuous hci (fun a => inv_ne_top' a)
  exact (continuous_const.mul hc).sub continuous_const

theorem k_cont : Continuous k := by
  unfold k
  exact (ENNReal.continuous_sub_right 1).comp (continuous_inv.comp
    (ENNReal.continuous_ofReal.comp ((continuous_id.add continuous_const).div_const 2)))

theorem prod_mem (a b : ℝ≥0∞) : -1 ≤ h a * h b ∧ h a * h b ≤ 1 := by
  obtain ⟨a1, a2⟩ := h_mem a
  obtain ⟨b1, b2⟩ := h_mem b
  have p1 := mul_nonneg (sub_nonneg.mpr a2) (sub_nonneg.mpr b2)
  have p2 := mul_nonneg (sub_nonneg.mpr a2) (by linarith : (0 : ℝ) ≤ h b + 1)
  have p3 := mul_nonneg (by linarith : (0 : ℝ) ≤ h a + 1) (sub_nonneg.mpr b2)
  have p4 := mul_nonneg (by linarith : (0 : ℝ) ≤ h a + 1) (by linarith : (0 : ℝ) ≤ h b + 1)
  constructor <;> nlinarith

theorem h_zero : h 0 = 1 := by
  unfold h
  simp
  norm_num

theorem h_top : h ∞ = -1 := by
  unfold h
  simp

theorem h_one : h 1 = 0 := by
  unfold h
  simp [ENNReal.toReal_inv, one_add_one_eq_two]

theorem part2 : ∃ m : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞,
    Continuous (fun p : ℝ≥0∞ × ℝ≥0∞ => m p.1 p.2) ∧
    (∀ a b c, m (m a b) c = m a (m b c)) ∧ (∀ a b, m a b = m b a) ∧
    (∀ a, m 0 a = a) ∧ m ∞ ∞ = 0 ∧ (∀ a, m 1 a = 1) := by
  refine ⟨fun a b => k (h a * h b), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact k_cont.comp ((h_cont.comp continuous_fst).mul (h_cont.comp continuous_snd))
  · intro a b c
    show k (h (k (h a * h b)) * h c) = k (h a * h (k (h b * h c)))
    rw [h_k _ (prod_mem a b).1 (prod_mem a b).2, h_k _ (prod_mem b c).1 (prod_mem b c).2, mul_assoc]
  · intro a b
    show k (h a * h b) = k (h b * h a)
    rw [mul_comm]
  · intro a
    show k (h 0 * h a) = a
    rw [h_zero, one_mul, k_h]
  · show k (h ∞ * h ∞) = 0
    rw [h_top]
    have e : (-1 : ℝ) * -1 = h 0 := by rw [h_zero]; norm_num
    rw [e, k_h]
  · intro a
    show k (h 1 * h a) = 1
    rw [h_one, zero_mul]
    have e : (0 : ℝ) = h 1 := h_one.symm
    rw [e, k_h]

theorem main' :
    (∀ (m : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞) (u : ℝ≥0∞),
      Continuous (fun p : ℝ≥0∞ × ℝ≥0∞ => m p.1 p.2) →
      (∀ a b c, m (m a b) c = m a (m b c)) →
      (∀ a, m u a = a) → (∀ a, m a u = a) →
      u = 0 ∨ u = ∞) ∧
    (∃ m : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞,
      Continuous (fun p : ℝ≥0∞ × ℝ≥0∞ => m p.1 p.2) ∧
      (∀ a b c, m (m a b) c = m a (m b c)) ∧ (∀ a b, m a b = m b a) ∧
      (∀ a, m 0 a = a) ∧ m ∞ ∞ = 0 ∧ (∀ a, m 1 a = 1)) :=
  ⟨part1, part2⟩

end OMA.MO426602

theorem OMA.solution : type_of% @OMA.S_mo_426602.main := by
  exact OMA.MO426602.main'
