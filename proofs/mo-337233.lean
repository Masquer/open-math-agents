import OMAStatements.S_mo_337233
import Mathlib

namespace OMA.MO337233

open OMA.S_mo_337233

open OMA.S_mo_337233

instance instMatLie (n : ℕ) : LieRing (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) :=
  instMatLieRing n

def mE : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  Matrix.fromBlocks !![0, 0; 1, 0] !![1, 0; 0, -1] !![1, 0; 0, 1] !![0, -1; 0, 0]

def mF : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  Matrix.fromBlocks !![0, 1; 0, 0] !![1, 0; 0, 3] !![3, 0; 0, -1] !![0, 0; -1, 0]

def mH : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  Matrix.fromBlocks !![1, 0; 0, -1] !![0, 2; 2, 0] !![0, 2; 2, 0] !![-1, 0; 0, 1]

theorem comb (a b c a' b' c' : ℂ) :
    (a • mE + b • mF + c • mH) * (a' • mE + b' • mF + c' • mH) -
      (a' • mE + b' • mF + c' • mH) * (a • mE + b • mF + c • mH) =
    (2 * (c * a' - a * c')) • mE + (-2 * (c * b' - b * c')) • mF + (a * b' - b * a') • mH := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [mE, mF, mH, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two] <;> ring

def sl2L : LieSubalgebra ℂ (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) where
  toSubmodule := Submodule.span ℂ {mE, mF, mH}
  lie_mem' := by
    intro x y hx hy
    obtain ⟨a, b, c, rfl⟩ := Submodule.mem_span_triple.mp hx
    obtain ⟨a', b', c', rfl⟩ := Submodule.mem_span_triple.mp hy
    exact Submodule.mem_span_triple.mpr
      ⟨2 * (c * a' - a * c'), -2 * (c * b' - b * c'), a * b' - b * a', (comb a b c a' b' c').symm⟩

theorem mem_sl2L (x : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) :
    x ∈ sl2L ↔ x ∈ Submodule.span ℂ {mE, mF, mH} := Iff.rfl

theorem spE : mE ∈ LieAlgebra.Symplectic.sp (Fin 2) ℂ := by
  show mE ∈ skewAdjointMatricesSubmodule (Matrix.J (Fin 2) ℂ)
  rw [mem_skewAdjointMatricesSubmodule]
  show Matrix.transpose mE * Matrix.J (Fin 2) ℂ = Matrix.J (Fin 2) ℂ * (-mE)
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [mE, Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]

theorem spF : mF ∈ LieAlgebra.Symplectic.sp (Fin 2) ℂ := by
  show mF ∈ skewAdjointMatricesSubmodule (Matrix.J (Fin 2) ℂ)
  rw [mem_skewAdjointMatricesSubmodule]
  show Matrix.transpose mF * Matrix.J (Fin 2) ℂ = Matrix.J (Fin 2) ℂ * (-mF)
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [mF, Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]

theorem spH : mH ∈ LieAlgebra.Symplectic.sp (Fin 2) ℂ := by
  show mH ∈ skewAdjointMatricesSubmodule (Matrix.J (Fin 2) ℂ)
  rw [mem_skewAdjointMatricesSubmodule]
  show Matrix.transpose mH * Matrix.J (Fin 2) ℂ = Matrix.J (Fin 2) ℂ * (-mH)
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [mH, Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]

theorem L_le_sp : sl2L ≤ LieAlgebra.Symplectic.sp (Fin 2) ℂ := by
  intro x hx
  have h : Submodule.span ℂ {mE, mF, mH} ≤ (LieAlgebra.Symplectic.sp (Fin 2) ℂ).toSubmodule := by
    rw [Submodule.span_le]
    intro y hy
    rcases hy with rfl | rfl | rfl
    · exact spE
    · exact spF
    · exact spH
  exact h ((mem_sl2L x).mp hx)

theorem trE : Matrix.trace (centerGen 2 * mE) = 0 := by
  simp [centerGen, mE, Matrix.fromBlocks_multiply, Matrix.trace, Fintype.sum_sum_type, Fin.sum_univ_two]

theorem trF : Matrix.trace (centerGen 2 * mF) = 0 := by
  simp [centerGen, mF, Matrix.fromBlocks_multiply, Matrix.trace, Fintype.sum_sum_type, Fin.sum_univ_two]

theorem trH : Matrix.trace (centerGen 2 * mH) = 0 := by
  simp [centerGen, mH, Matrix.fromBlocks_multiply, Matrix.trace, Fintype.sum_sum_type, Fin.sum_univ_two]

theorem tr_all : ∀ X ∈ sl2L, Matrix.trace (centerGen 2 * X) = 0 := by
  intro X hX
  obtain ⟨a, b, c, rfl⟩ := Submodule.mem_span_triple.mp ((mem_sl2L X).mp hX)
  rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
    trE, trF, trH]
  simp

theorem mulE (u : Fin 2 ⊕ Fin 2 → ℂ) : Matrix.mulVec mE u =
    Sum.elim ![u (Sum.inr 0), u (Sum.inl 0) - u (Sum.inr 1)]
      ![u (Sum.inl 0) - u (Sum.inr 1), u (Sum.inl 1)] := by
  funext i
  rcases i with i | i <;> fin_cases i <;>
    simp [mE, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two] <;> ring

theorem mulF (u : Fin 2 ⊕ Fin 2 → ℂ) : Matrix.mulVec mF u =
    Sum.elim ![u (Sum.inl 1) + u (Sum.inr 0), 3 * u (Sum.inr 1)]
      ![3 * u (Sum.inl 0), -u (Sum.inl 1) - u (Sum.inr 0)] := by
  funext i
  rcases i with i | i <;> fin_cases i
  all_goals simp [mF, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]
  ring

def w3 : Fin 2 ⊕ Fin 2 → ℂ := Sum.elim ![1, 0] ![0, 1]
def w1 : Fin 2 ⊕ Fin 2 → ℂ := Sum.elim ![0, 1] ![1, 0]
def wm1 : Fin 2 ⊕ Fin 2 → ℂ := Sum.elim ![1, 0] ![0, -1]
def wm3 : Fin 2 ⊕ Fin 2 → ℂ := Sum.elim ![0, 1] ![-1, 0]

theorem E3 (u : Fin 2 ⊕ Fin 2 → ℂ) : Matrix.mulVec mE (Matrix.mulVec mE (Matrix.mulVec mE u)) =
    (u (Sum.inr 0) - u (Sum.inl 1)) • w3 := by
  rw [mulE, mulE, mulE]
  funext i
  rcases i with i | i <;> fin_cases i <;> simp [w3]

theorem E2 (u : Fin 2 ⊕ Fin 2 → ℂ) (h : u (Sum.inr 0) = u (Sum.inl 1)) :
    Matrix.mulVec mE (Matrix.mulVec mE u) = (u (Sum.inl 0) - u (Sum.inr 1)) • w3 := by
  rw [mulE, mulE]
  funext i
  rcases i with i | i <;> fin_cases i <;> simp [w3, h]

theorem E1 (u : Fin 2 ⊕ Fin 2 → ℂ) (h : u (Sum.inr 0) = u (Sum.inl 1))
    (h2 : u (Sum.inl 0) = u (Sum.inr 1)) : Matrix.mulVec mE u = u (Sum.inl 1) • w3 := by
  rw [mulE]
  funext i
  rcases i with i | i <;> fin_cases i <;> simp [w3, h, h2]

theorem E0 (u : Fin 2 ⊕ Fin 2 → ℂ) (h : u (Sum.inr 0) = u (Sum.inl 1))
    (h2 : u (Sum.inl 0) = u (Sum.inr 1)) (h3 : u (Sum.inl 1) = 0) : u = u (Sum.inl 0) • w3 := by
  funext i
  rcases i with i | i <;> fin_cases i <;> simp [w3, h, h2, h3]

theorem F3 : Matrix.mulVec mF w3 = (3 : ℂ) • w1 := by
  rw [mulF]
  funext i
  rcases i with i | i <;> fin_cases i <;> simp [w3, w1]

theorem F1 : Matrix.mulVec mF w1 = (2 : ℂ) • wm1 := by
  rw [mulF]
  funext i
  rcases i with i | i <;> fin_cases i <;> simp [w1, wm1] <;> norm_num

theorem Fm1 : Matrix.mulVec mF wm1 = (-3 : ℂ) • wm3 := by
  rw [mulF]
  funext i
  rcases i with i | i <;> fin_cases i <;> simp [wm1, wm3]

theorem decomp (u : Fin 2 ⊕ Fin 2 → ℂ) : u =
    ((u (Sum.inl 0) + u (Sum.inr 1)) / 2) • w3 + ((u (Sum.inl 1) + u (Sum.inr 0)) / 2) • w1 +
      ((u (Sum.inl 0) - u (Sum.inr 1)) / 2) • wm1 + ((u (Sum.inl 1) - u (Sum.inr 0)) / 2) • wm3 := by
  funext i
  rcases i with i | i <;> fin_cases i <;> simp [w3, w1, wm1, wm3] <;> ring

theorem top_mem (W : Submodule ℂ (Fin 2 ⊕ Fin 2 → ℂ))
    (hE : ∀ u ∈ W, Matrix.mulVec mE u ∈ W) (v : Fin 2 ⊕ Fin 2 → ℂ) (hv : v ∈ W) (hv0 : v ≠ 0) :
    w3 ∈ W := by
  by_cases h1 : v (Sum.inr 0) - v (Sum.inl 1) = 0
  · have h1' : v (Sum.inr 0) = v (Sum.inl 1) := sub_eq_zero.mp h1
    by_cases h2 : v (Sum.inl 0) - v (Sum.inr 1) = 0
    · have h2' : v (Sum.inl 0) = v (Sum.inr 1) := sub_eq_zero.mp h2
      by_cases h3 : v (Sum.inl 1) = 0
      · have h4 := E0 v h1' h2' h3
        have h5 : v (Sum.inl 0) ≠ 0 := by
          intro h0
          apply hv0
          rw [h4, h0, zero_smul]
        rw [h4] at hv
        exact (Submodule.smul_mem_iff W h5).mp hv
      · have h4 := hE v hv
        rw [E1 v h1' h2'] at h4
        exact (Submodule.smul_mem_iff W h3).mp h4
    · have h4 := hE _ (hE v hv)
      rw [E2 v h1'] at h4
      exact (Submodule.smul_mem_iff W h2).mp h4
  · have h4 := hE _ (hE _ (hE v hv))
    rw [E3 v] at h4
    exact (Submodule.smul_mem_iff W h1).mp h4

theorem irr : IsIrreducibleAction sl2L := by
  intro W hW
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff W).mp hbot
    have memE : mE ∈ sl2L := (mem_sl2L mE).mpr (Submodule.subset_span (by simp))
    have memF : mF ∈ sl2L := (mem_sl2L mF).mpr (Submodule.subset_span (by simp))
    have hE : ∀ u ∈ W, Matrix.mulVec mE u ∈ W := fun u hu => hW mE memE u hu
    have hF : ∀ u ∈ W, Matrix.mulVec mF u ∈ W := fun u hu => hW mF memF u hu
    have h3 : w3 ∈ W := top_mem W hE v hv hv0
    have h1 : w1 ∈ W := by
      have h := hF w3 h3
      rw [F3] at h
      exact (Submodule.smul_mem_iff W (by norm_num)).mp h
    have hm1 : wm1 ∈ W := by
      have h := hF w1 h1
      rw [F1] at h
      exact (Submodule.smul_mem_iff W (by norm_num)).mp h
    have hm3 : wm3 ∈ W := by
      have h := hF wm1 hm1
      rw [Fm1] at h
      exact (Submodule.smul_mem_iff W (by norm_num)).mp h
    rw [Submodule.eq_top_iff']
    intro u
    rw [decomp u]
    exact W.add_mem (W.add_mem (W.add_mem (W.smul_mem _ h3) (W.smul_mem _ h1))
      (W.smul_mem _ hm1)) (W.smul_mem _ hm3)

theorem main' : 
    ∃ (n : ℕ) (L : LieSubalgebra ℂ (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)),
      0 < n ∧
      L ≤ LieAlgebra.Symplectic.sp (Fin n) ℂ ∧
      (∀ X ∈ L, Matrix.trace (centerGen n * X) = 0) ∧
      IsIrreducibleAction L
    := by
  exact ⟨2, sl2L, two_pos, L_le_sp, tr_all, irr⟩

end OMA.MO337233

theorem OMA.solution : type_of% @OMA.S_mo_337233.main := by
  exact OMA.MO337233.main'
