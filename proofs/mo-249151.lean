import OMAStatements.S_mo_249151
import Mathlib

namespace OMA.MO249151

open OMA.S_mo_249151

open OMA.S_mo_249151

open scoped ContDiff
open Collar

theorem D_congr {n : ℕ} {U : Set (V n)} (hU : IsOpen U) {f f' : V n → ℝ}
    (h : ∀ y ∈ U, f y = f' y) {x : V n} (hx : x ∈ U) (v : V n) : D f x v = D f' x v := by
  unfold D
  apply Filter.EventuallyEq.deriv_eq
  have hc : Continuous (fun t : ℝ => x + t • v) := by fun_prop
  have h0 : (fun t : ℝ => x + t • v) 0 ∈ U := by simpa using hx
  have hm : (fun t : ℝ => x + t • v) ⁻¹' U ∈ nhds (0 : ℝ) := (hU.preimage hc).mem_nhds h0
  filter_upwards [hm] with t ht
  exact h _ ht

theorem mean_eq_rate {n : ℕ} {U : Set (V n)} (hU : IsOpen U) (b : Field n)
    (hg : gaussian U b) {x : V n} (hx : x ∈ U) : mean b x = rate b x := by
  have hz : ∀ i j : Fin n, D (fun y => b y (E j) N) x (E i) = 0 := by
    intro i j
    have h1 := D_congr hU (f := fun y => b y (E j) N) (f' := fun _ => (0 : ℝ))
      (fun y hy => (hg y hy).2 j) hx (E i)
    rw [h1]
    simp [D]
  have hA : (fun i j : Fin n => (D (fun y => b y (E i) (E j)) x N
      - D (fun y => b y (E j) N) x (E i) - D (fun y => b y (E i) N) x (E j)) / 2)
      = (fun i j : Fin n => D (fun y => b y (E i) (E j)) x N / 2) := by
    funext i j
    rw [hz i j, hz j i]
    ring
  unfold mean rate
  rw [hA]

theorem mean_congr {n : ℕ} {U : Set (V n)} (hU : IsOpen U) (b b' : Field n)
    (h : ∀ y ∈ U, ∀ u w, b y u w = b' y u w) {x : V n} (hx : x ∈ U) :
    mean b x = mean b' x := by
  have hgram : gram b x = gram b' x := by
    ext i j
    simp only [gram, Matrix.of_apply]
    exact h x hx _ _
  have hD : ∀ (u w v : V n), D (fun y => b y u w) x v = D (fun y => b' y u w) x v :=
    fun u w v => D_congr hU (fun y hy => h y hy u w) hx v
  have hA : (fun i j : Fin n => (D (fun y => b y (E i) (E j)) x N
      - D (fun y => b y (E j) N) x (E i) - D (fun y => b y (E i) N) x (E j)) / 2)
      = (fun i j : Fin n => (D (fun y => b' y (E i) (E j)) x N
      - D (fun y => b' y (E j) N) x (E i) - D (fun y => b' y (E i) N) x (E j)) / 2) := by
    funext i j
    simp only [hD]
  unfold mean
  rw [hA]
  unfold meanTrace
  rw [hgram]

theorem inner_deriv {n : ℕ} (B : V n →ₗ[ℝ] V n →ₗ[ℝ] ℝ) (hs : ∀ u w, B u w = B w u)
    (a w : V n) : deriv (fun r : ℝ => B (a + r • w) (a + r • w) / 2) 0 = B a w := by
  have e : (fun r : ℝ => B (a + r • w) (a + r • w) / 2)
      = fun r : ℝ => (B a a + 2 * B a w * r + B w w * (r * r)) / 2 := by
    funext r
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [hs w a]
    ring
  rw [e]
  have hd : HasDerivAt (fun r : ℝ => (B a a + 2 * B a w * r + B w w * (r * r)) / 2)
      ((0 + 2 * B a w * 1 + B w w * (1 * 0 + 0 * 1)) / 2) 0 :=
    (((hasDerivAt_const (0 : ℝ) (B a a)).add
      ((hasDerivAt_id' (0 : ℝ)).const_mul (2 * B a w))).add
      (((hasDerivAt_id' (0 : ℝ)).mul (hasDerivAt_id' (0 : ℝ))).const_mul (B w w))).div_const 2
  rw [hd.deriv]
  ring

theorem fund_eq {n : ℕ} (F : V n → V n → ℝ) (x : V n) (B : V n →ₗ[ℝ] V n →ₗ[ℝ] ℝ)
    (hs : ∀ u w, B u w = B w u) (hp : ∀ u, u ≠ 0 → 0 < B u u)
    (hF : ∀ v, F x v = Real.sqrt (B v v)) (v u w : V n) :
    fundamental F x v u w = B u w := by
  have hnn : ∀ z, 0 ≤ B z z := by
    intro z
    by_cases hz : z = 0
    · rw [hz]
      simp
    · exact (hp z hz).le
  have hsq : ∀ z, F x z ^ 2 = B z z := by
    intro z
    rw [hF z, Real.sq_sqrt (hnn z)]
  have h1 : (fun s : ℝ => deriv (fun r : ℝ => F x ((v + s • u) + r • w) ^ 2 / 2) 0)
      = fun s : ℝ => B v w + s * B u w := by
    funext s
    have e : (fun r : ℝ => F x ((v + s • u) + r • w) ^ 2 / 2)
        = fun r : ℝ => B ((v + s • u) + r • w) ((v + s • u) + r • w) / 2 := by
      funext r
      rw [hsq]
    rw [e, inner_deriv B hs (v + s • u) w]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  unfold fundamental
  rw [h1]
  have hd : HasDerivAt (fun s : ℝ => B v w + s * B u w) (0 + 1 * B u w) 0 :=
    (hasDerivAt_const (0 : ℝ) (B v w)).add ((hasDerivAt_id' (0 : ℝ)).mul_const (B u w))
  rw [hd.deriv]
  ring

theorem main' : 
    ∀ n : ℕ, 0 < n →
    ∃ H : (V n → V n → ℝ) → V n → ℝ,
    ∀ U : Set (V n), IsOpen U → ∀ F : V n → V n → ℝ,
    (Finsler U F → gaussian U (osc F) → ∀ x ∈ U,
      H F x = rate (osc F) x ∧ H F x = mean (osc F) x) ∧
    (∀ g : V n → V n →ₗ[ℝ] V n →ₗ[ℝ] ℝ, Riemannian U g →
      (∀ x ∈ U, ∀ v, F x v = Real.sqrt (g x v v)) →
      let b : Field n := fun x u w => g x u w
      (∀ x ∈ U, ∀ v u w, fundamental F x v u w = b x u w) ∧
      (gaussian U (osc F) ↔ gaussian U b) ∧
      (gaussian U b → ∀ x ∈ U, H F x = mean b x))
    := by
  intro n _
  refine ⟨fun F x => mean (osc F) x, ?_⟩
  intro U hU F
  refine ⟨?_, ?_⟩
  · intro _ hg x hx
    exact ⟨mean_eq_rate hU (osc F) hg hx, rfl⟩
  · intro g hR hF b
    have hfund : ∀ x ∈ U, ∀ v u w, fundamental F x v u w = b x u w := by
      intro x hx v u w
      exact fund_eq F x (g x) (hR.2 x hx).1 (hR.2 x hx).2 (hF x hx) v u w
    have hosc : ∀ x ∈ U, ∀ u w, osc F x u w = b x u w := fun x hx u w => hfund x hx N u w
    refine ⟨hfund, ⟨fun h x hx => ⟨(hosc x hx N N).symm.trans (h x hx).1,
      fun i => (hosc x hx (E i) N).symm.trans ((h x hx).2 i)⟩,
      fun h x hx => ⟨(hosc x hx N N).trans (h x hx).1,
      fun i => (hosc x hx (E i) N).trans ((h x hx).2 i)⟩⟩, ?_⟩
    intro _ x hx
    exact mean_congr hU (osc F) b hosc hx

end OMA.MO249151

theorem OMA.solution : type_of% @OMA.S_mo_249151.main := by
  exact OMA.MO249151.main'
