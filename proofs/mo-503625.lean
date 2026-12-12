import OMAStatements.S_mo_503625
import Mathlib

namespace OMA.MO503625

open OMA.S_mo_503625

open OMA.S_mo_503625

theorem vext (u v : Vec3) (h1 : u.vx = v.vx) (h2 : u.vy = v.vy) (h3 : u.vz = v.vz) : u = v := by
  cases u
  cases v
  cases h1
  cases h2
  cases h3
  rfl

theorem f1 (x : Int) (c : Vec3) : stdToFrame x (frameToStd x c) = c := by
  apply vext <;> simp only [stdToFrame, frameToStd, add3, smul3, X1, X2, X3] <;> ring

theorem f2 (x : Int) (v : Vec3) : frameToStd x (stdToFrame x v) = v := by
  apply vext <;> simp only [stdToFrame, frameToStd, add3, smul3, X1, X2, X3] <;> ring

theorem a1 (x : Int) : alphaForm x X1 = 0 ∧ alphaForm x (X2 x) = 0 ∧ alphaForm x X3 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [alphaForm, X1]
    ring
  · simp only [alphaForm, X2]
    ring
  · simp only [alphaForm, X3]
    ring

theorem a2 (x f g df2 dg1 : Int) : alphaForm x (heisBracket x f g df2 dg1) = f * g := by
  simp only [alphaForm, heisBracket, add3, smul3, X1, X2, X3]
  ring

theorem a3 (x f g df2 dg1 : Int) (hf : f ≠ 0) (hg : g ≠ 0) :
    heisBracket x f g df2 dg1 ≠ ⟨0, 0, 0⟩ := by
  intro h
  have t := a2 x f g df2 dg1
  rw [h] at t
  have h0 : alphaForm x ⟨0, 0, 0⟩ = 0 := by
    simp only [alphaForm]
    ring
  rw [h0] at t
  exact mul_ne_zero hf hg t.symm

theorem c1 (x y z : Int) : prodChartInv x y (z - y * y) = (x, y, z) := by
  show (x, y, z - y * y + y * y) = (x, y, z)
  have e : z - y * y + y * y = z := by ring
  rw [e]

theorem c2 (u v w : Int) : prodChart u v (w + v * v) = (u, v, w) := by
  show (u, v, w + v * v - v * v) = (u, v, w)
  have e : w + v * v - v * v = w := by ring
  rw [e]

theorem main' : 
    ((∀ x : Int, ∀ c : Vec3, stdToFrame x (frameToStd x c) = c) ∧
     (∀ x : Int, ∀ v : Vec3, frameToStd x (stdToFrame x v) = v)) ∧
    ((∀ x : Int, alphaForm x X1 = 0 ∧ alphaForm x (X2 x) = 0 ∧ alphaForm x X3 = 1) ∧
     (∀ x f g df2 dg1 : Int, alphaForm x (heisBracket x f g df2 dg1) = f * g) ∧
     (∀ x f g df2 dg1 : Int, f ≠ 0 → g ≠ 0 → heisBracket x f g df2 dg1 ≠ ⟨0, 0, 0⟩)) ∧
    ((∀ x y z : Int,
       let p := prodChart x y z
       prodChartInv p.1 p.2.1 p.2.2 = (x, y, z)) ∧
     (∀ u v w : Int,
       let q := prodChartInv u v w
       prodChart q.1 q.2.1 q.2.2 = (u, v, w)) ∧
     (∀ u v w : Int,
       dProdChartInv u v w 0 = X1 ∧
       dProdChartInv u v w 1 = Y2 (prodChartInv u v w).2.1 ∧
       dProdChartInv u v w 2 = X3))
    := by
  refine ⟨⟨f1, f2⟩, ⟨a1, a2, a3⟩, ⟨?_, ?_, ?_⟩⟩
  · intro x y z
    exact c1 x y z
  · intro u v w
    exact c2 u v w
  · intro u v w
    exact ⟨rfl, rfl, rfl⟩

end OMA.MO503625

theorem OMA.solution : type_of% @OMA.S_mo_503625.main := by
  exact OMA.MO503625.main'
