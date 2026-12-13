import OMAStatements.S_mo_260421
import Mathlib

namespace OMA.MO260421

open OMA.S_mo_260421

open OMA.S_mo_260421

theorem main' : 
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (H : V → V → ℂ),
      (∀ (a : ℂ) (u v : V), H (a • u) v = a * H u v) →
      (∀ (u₁ u₂ v : V), H (u₁ + u₂) v = H u₁ v + H u₂ v) →
      (∀ (u v : V), H v u = star (H u v)) →
      let E : V → V → ℝ := fun u v => (H u v).im
      (∀ u : V, E u u = 0) ∧
      (∀ u v : V, E v u = -E u v) ∧
      (∀ (r : ℝ) (u v : V), E ((r : ℂ) • u) v = r * E u v) ∧
      (∀ (u₁ u₂ v : V), E (u₁ + u₂) v = E u₁ v + E u₂ v) ∧
      (∀ (r : ℝ) (u v : V), E u ((r : ℂ) • v) = r * E u v) ∧
      (∀ (u v₁ v₂ : V), E u (v₁ + v₂) = E u v₁ + E u v₂) ∧
      (∀ u v : V, H u v = (E (Complex.I • u) v : ℂ) + Complex.I * (E u v : ℂ))
    := by
  intro V _ _ H hsm hadd hsym
  have hanti : ∀ u v : V, (H v u).im = -(H u v).im := by
    intro u v
    rw [hsym u v]
    exact Complex.conj_im _
  have hre : ∀ (r : ℝ) (u v : V), (H ((r : ℂ) • u) v).im = r * (H u v).im := by
    intro r u v
    rw [hsm, Complex.im_ofReal_mul]
  have haddim : ∀ u₁ u₂ v : V, (H (u₁ + u₂) v).im = (H u₁ v).im + (H u₂ v).im := by
    intro u₁ u₂ v
    rw [hadd, Complex.add_im]
  show (∀ u : V, (H u u).im = 0) ∧ (∀ u v : V, (H v u).im = -(H u v).im) ∧
    (∀ (r : ℝ) (u v : V), (H ((r : ℂ) • u) v).im = r * (H u v).im) ∧
    (∀ (u₁ u₂ v : V), (H (u₁ + u₂) v).im = (H u₁ v).im + (H u₂ v).im) ∧
    (∀ (r : ℝ) (u v : V), (H u ((r : ℂ) • v)).im = r * (H u v).im) ∧
    (∀ (u v₁ v₂ : V), (H u (v₁ + v₂)).im = (H u v₁).im + (H u v₂).im) ∧
    (∀ u v : V, H u v = (((H (Complex.I • u) v).im : ℝ) : ℂ) + Complex.I * (((H u v).im : ℝ) : ℂ))
  refine ⟨?_, hanti, hre, haddim, ?_, ?_, ?_⟩
  · intro u
    have h := hanti u u
    linarith
  · intro r u v
    rw [hanti ((r : ℂ) • v) u, hre, hanti u v]
    ring
  · intro u v₁ v₂
    rw [hanti (v₁ + v₂) u, haddim, hanti u v₁, hanti u v₂]
    ring
  · intro u v
    rw [hsm, Complex.I_mul_im, mul_comm Complex.I]
    exact (Complex.re_add_im (H u v)).symm

end OMA.MO260421

theorem OMA.solution : type_of% @OMA.S_mo_260421.main := by
  exact OMA.MO260421.main'
