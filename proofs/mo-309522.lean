import OMAStatements.S_mo_309522
import Mathlib

open OMA.S_mo_309522 in
theorem OMA.solution : type_of% @OMA.S_mo_309522.main := by
  intro d W hW k f hf x
  intro V
  have hWi : ∀ i : Fin d, ContDiff ℝ 2 (fun y => W y i) := fun i => by
    first
      | exact contDiff_euclidean.mp hW i
      | exact ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i).contDiff (n := 2)).comp hW
  have hB : ∀ l : Fin d, ContDiff ℝ 1 (fun y => pd l (fun z => W z l) y) := fun l =>
    ((hWi l).fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hWd : ∀ i : Fin d, DifferentiableAt ℝ (fun y => W y i) x := fun i => by
    first
      | exact ((hWi i).differentiable (by norm_num)).differentiableAt
      | exact ((hWi i).differentiable two_ne_zero).differentiableAt
      | exact ((hWi i).differentiable one_le_two).differentiableAt
  have hfd : DifferentiableAt ℝ f x := by
    first
      | exact (hf.differentiable (by norm_num)).differentiableAt
      | exact (hf.differentiable one_ne_zero).differentiableAt
      | exact (hf.differentiable le_rfl).differentiableAt
  have hBd : ∀ l : Fin d, DifferentiableAt ℝ (fun y => pd l (fun z => W z l) y) x := fun l => by
    first
      | exact ((hB l).differentiable (by norm_num)).differentiableAt
      | exact ((hB l).differentiable one_ne_zero).differentiableAt
      | exact ((hB l).differentiable le_rfl).differentiableAt
  have hAd : DifferentiableAt ℝ (fun y => ∑ i, (W y i) ^ 2) x := by
    first
      | exact DifferentiableAt.fun_sum (fun i _ => (hWd i).pow 2)
      | exact DifferentiableAt.fun_sum (fun i _ => (hWd i).fun_pow 2)
      | exact DifferentiableAt.sum (fun i _ => (hWd i).pow 2)
  have hs : HasFDerivAt (fun y => ∑ l, pd l (fun z => W z l) y)
      (∑ l, fderiv ℝ (fun y => pd l (fun z => W z l) y) x) x := by
    first
      | exact HasFDerivAt.fun_sum (fun l _ => (hBd l).hasFDerivAt)
      | exact HasFDerivAt.sum (fun l _ => (hBd l).hasFDerivAt)
  have hVd : DifferentiableAt ℝ V x := (hAd.hasFDerivAt.sub hs).differentiableAt
  have hVf : DifferentiableAt ℝ (fun y => V y * f y) x := hVd.mul hfd
  have mul_rule : ∀ (g h : EuclideanSpace ℝ (Fin d) → ℝ), DifferentiableAt ℝ g x →
      DifferentiableAt ℝ h x →
      pd k (fun y => g y * h y) x = g x * pd k h x + pd k g x * h x := by
    intro g h hg hh
    have key : fderiv ℝ (fun y => g y * h y) x = g x • fderiv ℝ h x + h x • fderiv ℝ g x :=
      (hg.hasFDerivAt.mul hh.hasFDerivAt).fderiv
    show fderiv ℝ (fun y => g y * h y) x (EuclideanSpace.single k 1) =
      g x * fderiv ℝ h x (EuclideanSpace.single k 1) +
        fderiv ℝ g x (EuclideanSpace.single k 1) * h x
    rw [key]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  have hV' : pd k V x = pd k (fun y => ∑ i, (W y i) ^ 2) x -
      ∑ l, pd k (fun y => pd l (fun z => W z l) y) x := by
    have key : fderiv ℝ V x = fderiv ℝ (fun y => ∑ i, (W y i) ^ 2) x -
        ∑ l, fderiv ℝ (fun y => pd l (fun z => W z l) y) x :=
      (hAd.hasFDerivAt.sub hs).fderiv
    show fderiv ℝ V x (EuclideanSpace.single k 1) =
      fderiv ℝ (fun y => ∑ i, (W y i) ^ 2) x (EuclideanSpace.single k 1) -
        ∑ l, fderiv ℝ (fun y => pd l (fun z => W z l) y) x (EuclideanSpace.single k 1)
    rw [key, ContinuousLinearMap.sub_apply, ContinuousLinearMap.sum_apply]
  have e1 : pd k (fun y => W y k * f y) x =
      W x k * pd k f x + pd k (fun y => W y k) x * f x :=
    mul_rule (fun y => W y k) f (hWd k) hfd
  have e2 : pd k (fun y => V y * f y) x = V x * pd k f x + pd k V x * f x :=
    mul_rule V f hVd hfd
  have e3 : pd k (fun y => W y k * (V y * f y)) x =
      W x k * pd k (fun y => V y * f y) x + pd k (fun y => W y k) x * (V x * f x) :=
    mul_rule (fun y => W y k) (fun y => V y * f y) (hWd k) hVf
  rw [e3, e1, e2, hV']
  ring
