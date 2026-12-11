import OMAStatements.S_mo_207825
import Mathlib

namespace OMA.MO207825

open OMA.S_mo_207825

open OMA.S_mo_207825

theorem two (k : Fin 2) : k = 0 ∨ k = 1 := by
  revert k
  decide

def mk {F : Type} (p q r s : F) : Mat2 F :=
  fun i j => if i = 0 then (if j = 0 then p else q) else (if j = 0 then r else s)

theorem mat_ext {F : Type} (A B : Mat2 F) (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  funext i j
  rcases two i with hi | hi
  · rcases two j with hj | hj
    · rw [hi, hj]
      exact h00
    · rw [hi, hj]
      exact h01
  · rcases two j with hj | hj
    · rw [hi, hj]
      exact h10
    · rw [hi, hj]
      exact h11

theorem mk_congr {F : Type} {p q r s p' q' r' s' : F} (h1 : p = p') (h2 : q = q') (h3 : r = r')
    (h4 : s = s') : mk p q r s = mk p' q' r' s' := by
  rw [h1, h2, h3, h4]

theorem entries {F : Type} (inO : F → Prop) (p q r s : F) (hp : inO p) (hq : inO q) (hr : inO r)
    (hs : inO s) : ∀ i j : Fin 2, inO (mk p q r s i j) := by
  intro i j
  rcases two i with hi | hi
  · rcases two j with hj | hj
    · rw [hi, hj]
      exact hp
    · rw [hi, hj]
      exact hq
  · rcases two j with hj | hj
    · rw [hi, hj]
      exact hr
    · rw [hi, hj]
      exact hs

theorem w0_eq {F : Type} [Field F] : slW0 (F := F) = mk 0 (-1) 1 0 :=
  mat_ext _ _ rfl rfl rfl rfl

theorem w0i_eq {F : Type} [Field F] : slW0Inv (F := F) = mk 0 1 (-1) 0 :=
  mat_ext _ _ rfl rfl rfl rfl

theorem up_eq {F : Type} [Field F] (u : F) : slUpper u = mk 1 u 0 1 :=
  mat_ext _ _ rfl rfl rfl rfl

theorem lo_eq {F : Type} [Field F] (y : F) : slLower y = mk 1 0 y 1 :=
  mat_ext _ _ rfl rfl rfl rfl

theorem di_eq {F : Type} [Field F] (a : F) : slDiag a = mk a 0 0 a⁻¹ :=
  mat_ext _ _ rfl rfl rfl rfl

theorem id_eq {F : Type} [Field F] : matId (F := F) = mk 1 0 0 1 :=
  mat_ext _ _ rfl rfl rfl rfl

theorem kk_eq {F : Type} [Field F] (x : F) : iwasawaK x = mk 0 (-1) 1 x⁻¹ :=
  mat_ext _ _ rfl rfl rfl rfl

theorem mul_mk {F : Type} [Field F] (p q r s p' q' r' s' : F) :
    matMul (mk p q r s) (mk p' q' r' s') =
      mk (p * p' + q * r') (p * q' + q * s') (r * p' + s * r') (r * q' + s * s') :=
  mat_ext _ _ rfl rfl rfl rfl

theorem det_mk {F : Type} [Field F] (p q r s : F) : matDet (mk p q r s) = p * s - q * r :=
  rfl

theorem borel_eq {F : Type} [Field F] (a u : F) :
    slBorel a u = matMul (mk a 0 0 a⁻¹) (mk 1 u 0 1) := by
  show matMul (slDiag a) (slUpper u) = _
  rw [di_eq, up_eq]

theorem id_mk {F : Type} [Field F] (p q r s : F) : matMul matId (mk p q r s) = mk p q r s := by
  rw [id_eq, mul_mk]
  apply mk_congr
  · ring
  · ring
  · ring
  · ring

theorem id_lo {F : Type} [Field F] (x : F) : matMul matId (slLower x) = slLower x := by
  rw [lo_eq, id_mk]

theorem id_kk {F : Type} [Field F] (x : F) : matMul matId (iwasawaK x) = iwasawaK x := by
  rw [kk_eq, id_mk]

theorem det_w0 {F : Type} [Field F] : matDet (slW0 (F := F)) = 1 := by
  rw [w0_eq, det_mk]
  ring

theorem det_up {F : Type} [Field F] (u : F) : matDet (slUpper u) = 1 := by
  rw [up_eq, det_mk]
  ring

theorem det_lo {F : Type} [Field F] (y : F) : matDet (slLower y) = 1 := by
  rw [lo_eq, det_mk]
  ring

theorem det_kk {F : Type} [Field F] (x : F) : matDet (iwasawaK x) = 1 := by
  rw [kk_eq, det_mk]
  ring

theorem det_diag {F : Type} [Field F] (a b : F) (hab : a * b = 1) : matDet (mk a 0 0 b) = 1 := by
  rw [det_mk]
  linear_combination hab

theorem w_winv {F : Type} [Field F] : matMul (slW0 (F := F)) slW0Inv = matId := by
  simp only [w0_eq, w0i_eq, id_eq, mul_mk]
  apply mk_congr
  · ring
  · ring
  · ring
  · ring

theorem winv_w {F : Type} [Field F] : matMul slW0Inv (slW0 (F := F)) = matId := by
  simp only [w0_eq, w0i_eq, id_eq, mul_mk]
  apply mk_congr
  · ring
  · ring
  · ring
  · ring

theorem a7 {F : Type} [Field F] (a b u y : F) (hab : a * b = 1) (hy : y = -(b ^ 2) * u) :
    matMul (matMul slW0 (slUpper u)) (mk a 0 0 b) =
      matMul (matMul (mk b 0 0 a) (slLower y)) slW0 := by
  subst hy
  simp only [w0_eq, up_eq, lo_eq, mul_mk]
  apply mk_congr
  · ring
  · ring
  · ring
  · linear_combination (-(u * b)) * hab

theorem a8 {F : Type} [Field F] (a b u y : F) (hab : a * b = 1) (hy : y = -(b ^ 2) * u) :
    matMul (matMul (mk b 0 0 a) (slLower y)) (mk a 0 0 b) = slLower (-u) := by
  subst hy
  simp only [lo_eq, mul_mk]
  apply mk_congr
  · linear_combination hab
  · ring
  · linear_combination (-(u * (a * b + 1))) * hab
  · linear_combination hab

theorem a9 {F : Type} [Field F] (u : F) :
    matMul (matMul slW0 (slUpper u)) slW0Inv = slLower (-u) := by
  simp only [w0_eq, up_eq, w0i_eq, lo_eq, mul_mk]
  apply mk_congr
  · ring
  · ring
  · ring
  · ring

theorem a10 {F : Type} [Field F] (a b u y : F) (hab : a * b = 1) (hy : y = -(b ^ 2) * u) :
    -(a ^ 2) * y = u := by
  subst hy
  linear_combination (u * (a * b + 1)) * hab

theorem b1 {F : Type} [Field F] (x b : F) (hxb : x * b = 1) :
    matDet (matMul (mk b 0 0 x) (mk 1 x 0 1)) = 1 := by
  rw [mul_mk, det_mk]
  linear_combination hxb

theorem b1' {F : Type} [Field F] (x : F) (hx : x ≠ 0) : matDet (slBorel x⁻¹ x) = 1 := by
  rw [borel_eq, inv_inv]
  exact b1 x x⁻¹ (mul_inv_cancel₀ hx)

theorem b3 {F : Type} [Field F] (x b : F) (hxb : x * b = 1) :
    mk 1 0 x 1 = matMul (matMul (mk b 0 0 x) (mk 1 x 0 1)) (mk 0 (-1) 1 b) := by
  simp only [mul_mk]
  apply mk_congr
  · linear_combination (-1 : F) * hxb
  · linear_combination (-b) * hxb
  · ring
  · linear_combination (-1 : F) * hxb

theorem b3' {F : Type} [Field F] (x : F) (hx : x ≠ 0) :
    slLower x = matMul (slBorel x⁻¹ x) (iwasawaK x) := by
  rw [lo_eq, borel_eq, kk_eq, inv_inv]
  exact b3 x x⁻¹ (mul_inv_cancel₀ hx)

theorem lo_entries {F : Type} [Field F] (inO : F → Prop) (x : F) (h1 : inO 1) (h0 : inO 0)
    (hx : inO x) : ∀ i j : Fin 2, inO (slLower x i j) := by
  rw [lo_eq]
  exact entries inO 1 0 x 1 h1 h0 hx h1

theorem kk_entries {F : Type} [Field F] (inO : F → Prop) (x : F) (h0 : inO 0) (hm1 : inO (-1))
    (h1 : inO 1) (hxi : inO x⁻¹) : ∀ i j : Fin 2, inO (iwasawaK x i j) := by
  rw [kk_eq]
  exact entries inO 0 (-1) 1 x⁻¹ h0 hm1 h1 hxi

theorem geo {F : Type} [Field F] (c z : F) (m : ℕ) :
    1 + (∑ k ∈ Finset.range m, (1 - c) * z ^ (k + 1)) - c * z ^ (m + 1) =
      (1 - c * z) * ∑ k ∈ Finset.range (m + 1), z ^ k := by
  induction m with
  | zero =>
    simp only [Finset.sum_range_zero, Finset.sum_range_succ]
    ring
  | succ m ih =>
    rw [Finset.sum_range_succ] at ih
    simp only [Finset.sum_range_succ]
    linear_combination ih

theorem geo2 {F : Type} [Field F] (z : F) (m : ℕ) :
    (1 - z) * ∑ k ∈ Finset.range m, z ^ k = 1 - z ^ m := by
  induction m with
  | zero =>
    rw [Finset.sum_range_zero]
    ring
  | succ m ih =>
    rw [Finset.sum_range_succ]
    linear_combination ih

theorem c2 {F : Type} [Field F] (c z : F) (m : ℕ) :
    (1 - z) * (1 + (∑ k ∈ Finset.range m, (1 - c) * z ^ (k + 1)) - c * z ^ (m + 1)) =
      (1 - c * z) * (1 - z ^ (m + 1)) := by
  rw [geo]
  linear_combination (1 - c * z) * geo2 z (m + 1)

theorem crystal {F : Type} [Field F] (α β : F) (h : α * β = 1) (N : ℕ) :
    α ^ N * ∑ k ∈ Finset.range (N + 1), (β ^ 2) ^ k =
      ∑ k ∈ Finset.range (N + 1), α ^ (N - k) * β ^ k := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have e : α ^ N = α ^ (N - k) * α ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hk']
  have e2 : α ^ k * β ^ k = 1 := by
    rw [← mul_pow, h, one_pow]
  rw [e]
  linear_combination (α ^ (N - k) * β ^ k) * e2

theorem c3 {F : Type} [Field F] (c α β : F) (h : α * β = 1) (N : ℕ) :
    α ^ N * (1 + (∑ k ∈ Finset.range N, (1 - c) * (β ^ 2) ^ (k + 1)) - c * (β ^ 2) ^ (N + 1)) =
      (1 - c * β ^ 2) * ∑ k ∈ Finset.range (N + 1), α ^ (N - k) * β ^ k := by
  rw [geo, ← crystal α β h N]
  ring

theorem main' : 
    ∀ (F : Type) [Field F],
      (∀ (a u : F), a ≠ 0 →
        let y := -(a⁻¹ ^ 2) * u
        matDet (slW0 (F := F)) = 1 ∧
        matDet (slUpper u) = 1 ∧
        matDet (slLower y) = 1 ∧
        matDet (slDiag a) = 1 ∧
        matMul (slW0 (F := F)) slW0Inv = matId ∧
        matMul slW0Inv (slW0 (F := F)) = matId ∧
        matMul (matMul slW0 (slUpper u)) (slDiag a) =
          matMul (matMul (slDiag a⁻¹) (slLower y)) slW0 ∧
        matMul (matMul (slDiag a⁻¹) (slLower y)) (slDiag a) = slLower (-u) ∧
        matMul (matMul slW0 (slUpper u)) slW0Inv = slLower (-u) ∧
        -(a ^ 2) * y = u) ∧
      (∀ (x : F), x ≠ 0 →
        matDet (slBorel x⁻¹ x) = 1 ∧
        matDet (iwasawaK x) = 1 ∧
        slLower x = matMul (slBorel x⁻¹ x) (iwasawaK x) ∧
        ∀ (inO : F → Prop) (χ : F → F) (f0 : Mat2 F → F),
          inO 0 → inO 1 → inO (-1) →
          (∀ a u g, a ≠ 0 → f0 (matMul (slBorel a u) g) = χ a * f0 g) →
          (∀ g k, matDet k = 1 → (∀ i j, inO (k i j)) → f0 (matMul g k) = f0 g) →
          (inO x → f0 (slLower x) = f0 matId) ∧
          (inO x⁻¹ → f0 (slLower x) = χ x⁻¹ * f0 matId)) ∧
      (∀ (q z : F) (n : Nat),
        shellWhittaker q z n = (1 - q⁻¹ * z) * (∑ k ∈ Finset.range (2 * n + 1), z ^ k) ∧
        (1 - z) * shellWhittaker q z n = (1 - q⁻¹ * z) * (1 - z ^ (2 * n + 1)) ∧
        ∀ (α : F), α ≠ 0 →
          α ^ (2 * n) * shellWhittaker q ((α⁻¹) ^ 2) n =
            (1 - q⁻¹ * (α⁻¹) ^ 2) * sl2CrystalSum α n)
    := by
  intro F _
  refine ⟨?_, ?_, ?_⟩
  · intro a u ha y
    have hab : a * a⁻¹ = 1 := mul_inv_cancel₀ ha
    rw [di_eq a, di_eq a⁻¹, inv_inv]
    exact ⟨det_w0, det_up u, det_lo y, det_diag a a⁻¹ hab, w_winv, winv_w,
      a7 a a⁻¹ u y hab rfl, a8 a a⁻¹ u y hab rfl, a9 u, a10 a a⁻¹ u y hab rfl⟩
  · intro x hx
    refine ⟨b1' x hx, det_kk x, b3' x hx, ?_⟩
    intro inO χ f0 h0 h1 hm1 hB hK
    constructor
    · intro hxO
      have h := hK matId (slLower x) (det_lo x) (lo_entries inO x h1 h0 hxO)
      rw [id_lo] at h
      exact h
    · intro hxi
      have h2 := hK matId (iwasawaK x) (det_kk x) (kk_entries inO x h0 hm1 h1 hxi)
      rw [id_kk] at h2
      rw [b3' x hx, hB x⁻¹ x (iwasawaK x) (inv_ne_zero hx), h2]
  · intro q z n
    exact ⟨geo q⁻¹ z (2 * n), c2 q⁻¹ z (2 * n),
      fun α hα => c3 q⁻¹ α α⁻¹ (mul_inv_cancel₀ hα) (2 * n)⟩

end OMA.MO207825

theorem OMA.solution : type_of% @OMA.S_mo_207825.main := by
  exact OMA.MO207825.main'
