import OMAStatements.S_mo_118616_c2
import Mathlib

namespace OMA.MO118616C2

open OMA.S_mo_118616_c2

open OMA.S_mo_118616_c2

def toInt : ZMod 0 → ℤ := fun i => i

def toZ : ℤ → ZMod 0 := fun k => k

def stepF : DihedralGroup 0 → ℂ
  | DihedralGroup.r i => if 0 ≤ toInt i then 1 else 0
  | DihedralGroup.sr i => if toInt i ≤ 0 then 1 else 0

theorem toInt_add (i j : ZMod 0) : toInt (i + j) = toInt i + toInt j := rfl

theorem toInt_sub (i j : ZMod 0) : toInt (j - i) = toInt j - toInt i := rfl

theorem bnd (j : ZMod 0) : ∃ B : ℤ, toInt j ≤ B ∧ -B ≤ toInt j :=
  ⟨|toInt j|, le_abs_self _, neg_abs_le _⟩

def box (B : ℤ) : Set (DihedralGroup 0) :=
  (fun k : ℤ => DihedralGroup.r (toZ k)) '' Set.Icc (-B) B ∪
    (fun k : ℤ => DihedralGroup.sr (toZ k)) '' Set.Icc (-B) B

theorem box_finite (B : ℤ) : (box B).Finite :=
  ((Set.finite_Icc _ _).image _).union ((Set.finite_Icc _ _).image _)

theorem mem_of_small (h : DihedralGroup 0 → ℂ) (B : ℤ) (hz : ∀ x, x ∉ box B → h x = 0) :
    Memℓp h 2 := by
  apply memℓp_gen
  apply summable_of_hasFiniteSupport
  apply (box_finite B).subset
  intro x hx
  by_contra hnot
  have h0 : ‖h x‖ ^ (2 : ENNReal).toReal = 0 := by
    rw [hz x hnot, norm_zero]
    exact Real.zero_rpow (by norm_num)
  exact (Function.mem_support.1 hx) h0

theorem right_ok (g : DihedralGroup 0) : Memℓp (rightReg g stepF - stepF) 2 := by
  rcases g with j | j
  · obtain ⟨B, hj1, hj2⟩ := bnd j
    refine mem_of_small _ B (fun x hx => ?_)
    rcases x with i | i
    · have hi : ¬ (-B ≤ toInt i ∧ toInt i ≤ B) :=
        fun h => hx (Or.inl ⟨toInt i, ⟨h.1, h.2⟩, rfl⟩)
      show stepF (DihedralGroup.r i * DihedralGroup.r j) - stepF (DihedralGroup.r i) = 0
      rw [DihedralGroup.r_mul_r]
      show (if 0 ≤ toInt (i + j) then (1 : ℂ) else 0) - (if 0 ≤ toInt i then 1 else 0) = 0
      rw [toInt_add]
      split_ifs <;> first | (exfalso; omega) | simp
    · have hi : ¬ (-B ≤ toInt i ∧ toInt i ≤ B) :=
        fun h => hx (Or.inr ⟨toInt i, ⟨h.1, h.2⟩, rfl⟩)
      show stepF (DihedralGroup.sr i * DihedralGroup.r j) - stepF (DihedralGroup.sr i) = 0
      rw [DihedralGroup.sr_mul_r]
      show (if toInt (i + j) ≤ 0 then (1 : ℂ) else 0) - (if toInt i ≤ 0 then 1 else 0) = 0
      rw [toInt_add]
      split_ifs <;> first | (exfalso; omega) | simp
  · obtain ⟨B, hj1, hj2⟩ := bnd j
    refine mem_of_small _ B (fun x hx => ?_)
    rcases x with i | i
    · have hi : ¬ (-B ≤ toInt i ∧ toInt i ≤ B) :=
        fun h => hx (Or.inl ⟨toInt i, ⟨h.1, h.2⟩, rfl⟩)
      show stepF (DihedralGroup.r i * DihedralGroup.sr j) - stepF (DihedralGroup.r i) = 0
      rw [DihedralGroup.r_mul_sr]
      show (if toInt (j - i) ≤ 0 then (1 : ℂ) else 0) - (if 0 ≤ toInt i then 1 else 0) = 0
      rw [toInt_sub]
      split_ifs <;> first | (exfalso; omega) | simp
    · have hi : ¬ (-B ≤ toInt i ∧ toInt i ≤ B) :=
        fun h => hx (Or.inr ⟨toInt i, ⟨h.1, h.2⟩, rfl⟩)
      show stepF (DihedralGroup.sr i * DihedralGroup.sr j) - stepF (DihedralGroup.sr i) = 0
      rw [DihedralGroup.sr_mul_sr]
      show (if 0 ≤ toInt (j - i) then (1 : ℂ) else 0) - (if toInt i ≤ 0 then 1 else 0) = 0
      rw [toInt_sub]
      split_ifs <;> first | (exfalso; omega) | simp

theorem left_val (n : ℕ) :
    (leftReg (DihedralGroup.sr (toZ 0)) stepF - stepF) (DihedralGroup.r (toZ ((n : ℤ) + 1))) = -1 := by
  show stepF (DihedralGroup.sr (toZ 0) * DihedralGroup.r (toZ ((n : ℤ) + 1))) -
    stepF (DihedralGroup.r (toZ ((n : ℤ) + 1))) = -1
  rw [DihedralGroup.sr_mul_r]
  show (if toInt (toZ 0 + toZ ((n : ℤ) + 1)) ≤ 0 then (1 : ℂ) else 0) -
    (if 0 ≤ toInt (toZ ((n : ℤ) + 1)) then 1 else 0) = -1
  rw [toInt_add]
  have e1 : toInt (toZ 0) = 0 := rfl
  have e2 : toInt (toZ ((n : ℤ) + 1)) = (n : ℤ) + 1 := rfl
  rw [e1, e2]
  split_ifs <;> first | (exfalso; omega) | simp

theorem left_bad : ¬ Memℓp (leftReg (DihedralGroup.sr (toZ 0)) stepF - stepF) 2 := by
  intro hm
  have hs := hm.summable (by norm_num)
  have he : Function.Injective (fun n : ℕ => DihedralGroup.r (toZ ((n : ℤ) + 1))) := by
    intro a b hab
    have h2 : (a : ℤ) + 1 = (b : ℤ) + 1 := DihedralGroup.r.inj hab
    omega
  have hs2 := hs.comp_injective he
  have hc : (fun n : ℕ => (1 : ℝ)) = ((fun x : DihedralGroup 0 =>
      ‖(leftReg (DihedralGroup.sr (toZ 0)) stepF - stepF) x‖ ^ (2 : ENNReal).toReal) ∘
      fun n : ℕ => DihedralGroup.r (toZ ((n : ℤ) + 1))) := by
    funext n
    show (1 : ℝ) = ‖(leftReg (DihedralGroup.sr (toZ 0)) stepF - stepF)
      (DihedralGroup.r (toZ ((n : ℤ) + 1)))‖ ^ (2 : ENNReal).toReal
    rw [left_val n, norm_neg, norm_one, Real.one_rpow]
  rw [← hc] at hs2
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hs2.tendsto_atTop_zero)

theorem main' : ¬ (
    ∀ (G : Type) [Group G] (f : G → ℂ),
    (∀ g : G, Memℓp (rightReg g f - f) 2) → ∀ g : G, Memℓp (leftReg g f - f) 2
   ) := by
  intro h
  exact left_bad (h (DihedralGroup 0) stepF right_ok (DihedralGroup.sr (toZ 0)))

end OMA.MO118616C2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_118616_c2.main) := by
  exact OMA.MO118616C2.main'
