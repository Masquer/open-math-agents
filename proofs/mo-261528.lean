import OMAStatements.S_mo_261528
import Mathlib

namespace OMA.MO261528

open OMA.S_mo_261528

open OMA.S_mo_261528

theorem main' : 
    (∀ {W : Type} (omega : W → W → Int) (V : W → Prop),
      (∀ u v : W, omega u v = -omega v u) →
      (∀ v : W, V v → sympPerp omega (sympPerp omega V) v) ∧
      ((∀ w : W, sympPerp omega V w ↔ V w) ↔
        ((∀ u v : W, V u → V v → omega u v = 0) ∧
         (∀ w : W, sympPerp omega V w → V w)))) ∧
    ((∀ v : Int × Int, omega2 v v = 0) ∧
      (∀ v w : Int × Int, omega2 v w = 0 ↔ v.1 * w.2 = v.2 * w.1)) ∧
    ((∀ u v : (Int × Int) × (Int × Int), OnKleinQuadric (pluckerOf u v)) ∧
      (∀ p : Plucker4, sympSigma (sympSigma p) = p) ∧
      (∀ p : Plucker4, OnKleinQuadric p → OnKleinQuadric (sympSigma p)) ∧
      (∀ p : Plucker4, sympSigma p = p ↔ antiInv p = 0) ∧
      (∀ u v : (Int × Int) × (Int × Int), antiInv (pluckerOf u v) = omega4 u v) ∧
      (∀ p : Plucker4, OnKleinQuadric p →
        antiInv p * antiInv p = branchQuad (quotMap p)) ∧
      (∀ p : Plucker4, OnKleinQuadric p →
        (antiInv p = 0 ↔ branchQuad (quotMap p) = 0)) ∧
      (∀ p : Plucker4, quotMap (sympSigma p) = quotMap p) ∧
      (∀ p : Plucker4, antiInv (sympSigma p) = -antiInv p) ∧
      (∀ p q : Plucker4, OnKleinQuadric p → OnKleinQuadric q →
        (quotMap p = quotMap q ↔ (p = q ∨ p = sympSigma q))) ∧
      (let u : (Int × Int) × (Int × Int) := ((1, 0), (1, 0))
       let v : (Int × Int) × (Int × Int) := ((0, 1), (0, 2))
       let u' : (Int × Int) × (Int × Int) := ((-2, 0), (1, 0))
       let v' : (Int × Int) × (Int × Int) := ((0, -1), (0, 1))
       let q := pluckerOf u' v'
       let s := sympSigma (pluckerOf u v)
       omega4 u u' = 0 ∧ omega4 u v' = 0 ∧ omega4 v u' = 0 ∧ omega4 v v' = 0 ∧
       q = ⟨-s.p12, -s.p13, -s.p14, -s.p23, -s.p24, -s.p34⟩ ∧
       sympSigma (pluckerOf u v) ≠ pluckerOf u v ∧
       sympSigma (pluckerOf ((1, 0), (0, 0)) ((0, 0), (1, 0))) =
         pluckerOf ((1, 0), (0, 0)) ((0, 0), (1, 0))))
    := by
  have hquot : ∀ p : Plucker4, quotMap (sympSigma p) = quotMap p := by
    intro p
    show ((-p.p34) - (-p.p12), p.p13, p.p14, p.p23, p.p24) =
      (p.p12 - p.p34, p.p13, p.p14, p.p23, p.p24)
    rw [show (-p.p34) - (-p.p12) = p.p12 - p.p34 by ring]
  have hsq : ∀ p : Plucker4, OnKleinQuadric p →
      antiInv p * antiInv p = branchQuad (quotMap p) := by
    intro p h
    simp only [OnKleinQuadric] at h
    simp only [antiInv, branchQuad, quotMap]
    linear_combination 4 * h
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, hsq, ?_, hquot, ?_, ?_, ?_⟩⟩
  · intro W omega V hanti
    refine ⟨fun v hv u hu => ?_, ⟨fun h => ⟨fun u v hu hv => (h v).mpr hv u hu,
      fun w hw => (h w).mp hw⟩, fun hh w => ⟨hh.2 w, fun hw v hv => hh.1 v w hv hw⟩⟩⟩
    have h0 := hu v hv
    rw [hanti u v, h0, neg_zero]
  · intro v
    simp only [omega2]
    ring
  · intro v w
    simp only [omega2]
    constructor <;> intro h <;> linarith
  · intro u v
    simp only [OnKleinQuadric, pluckerOf]
    ring
  · intro p
    obtain ⟨a, b, c, d, e, f⟩ := p
    show (⟨-(-a), b, c, d, e, -(-f)⟩ : Plucker4) = ⟨a, b, c, d, e, f⟩
    rw [neg_neg, neg_neg]
  · intro p h
    simp only [OnKleinQuadric, sympSigma] at h ⊢
    linear_combination h
  · intro p
    obtain ⟨a, b, c, d, e, f⟩ := p
    constructor
    · intro h
      have h1 := congrArg Plucker4.p12 h
      have h2 : -f = a := h1
      show a + f = 0
      linarith
    · intro h
      have h1 : a + f = 0 := h
      show (⟨-f, b, c, d, e, -a⟩ : Plucker4) = ⟨a, b, c, d, e, f⟩
      rw [show -f = a by linarith, show -a = f by linarith]
  · intro u v
    rfl
  · intro p h
    rw [← hsq p h]
    exact mul_self_eq_zero.symm
  · intro p
    simp only [antiInv, sympSigma]
    ring
  · intro p q hp hq
    obtain ⟨a, b, c, d, e, f⟩ := p
    obtain ⟨a', b', c', d', e', f'⟩ := q
    constructor
    · intro h
      have hp' : a * f - b * e + c * d = 0 := hp
      have hq' : a' * f' - b' * e' + c' * d' = 0 := hq
      have h' : (a - f, b, c, d, e) = (a' - f', b', c', d', e') := h
      simp only [Prod.mk.injEq] at h'
      obtain ⟨h1, hb, hc, hd, he⟩ := h'
      subst hb
      subst hc
      subst hd
      subst he
      have hsq' : (a + f - (a' + f')) * (a + f + (a' + f')) = 0 := by
        linear_combination (a - f + a' - f') * h1 + 4 * hp' - 4 * hq'
      rcases mul_eq_zero.mp hsq' with h2 | h2
      · left
        have ha : a = a' := by linarith
        have hf : f = f' := by linarith
        subst ha
        subst hf
        rfl
      · right
        have ha : a = -f' := by linarith
        have hf : f = -a' := by linarith
        subst ha
        subst hf
        rfl
    · rintro (h | h)
      · rw [h]
      · rw [h]
        exact hquot _
  · dsimp only
    refine ⟨by norm_num [omega4], by norm_num [omega4], by norm_num [omega4],
      by norm_num [omega4], by simp [pluckerOf, sympSigma], by simp [pluckerOf, sympSigma],
      by simp [pluckerOf, sympSigma]⟩

end OMA.MO261528

theorem OMA.solution : type_of% @OMA.S_mo_261528.main := by
  exact OMA.MO261528.main'
