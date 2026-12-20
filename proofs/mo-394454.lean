import OMAStatements.S_mo_394454
import Mathlib

namespace OMA.MO394454

open OMA.S_mo_394454

open OMA.S_mo_394454

theorem main' : 
    ∀ (B : Type) (I : B → Type) (coeff mult : ∀ b, I b → Int),
    (∀ b, TraitData (I b) (coeff b) (mult b)) →
    ∃ d : B → Int, ∀ b i, coeff b i = d b * mult b i
    := by
  intro B I coeff mult hT
  have key : ∀ b, ∃ d : Int, ∀ i, coeff b i = d * mult b i := by
    intro b
    obtain ⟨m, h, edge, -, ⟨i0, hmin⟩, hconn, Scalar, z, Pic, H, K, zero, ell, pow, cl, res, zeroK, PicF, ofK, toF, hq, hpow, hofK, hell, hker, triv, hcl, ⟨hres, hinj⟩, R, ord, val, hval, hfin⟩ := hT b
    obtain ⟨v, hv1, hv2, hv3⟩ := hq (h i0) hmin
    have hconst : ∀ j, v j = v i0 := by
      intro j
      exact hconn i0 (fun k => v k = v i0) rfl (fun j k hjk hj => (hv1 j k hjk).symm.trans hj) j
    have hne : ∀ i, v i ≠ z := by
      intro i hi
      rw [hconst i] at hi
      exact lt_irrefl _ ((hv2 i0).mp hi)
    obtain ⟨x, hx⟩ := hpow (hv3 hne)
    have h1 : ofK (res x) = toF zero := by rw [hofK, hx, hell]
    have h2 : res x = res triv := by rw [hker _ h1, hres]
    have h3 : ell = zero := by rw [← hx, hinj _ _ h2, hcl]
    obtain ⟨u, hu⟩ := hfin h3
    exact ⟨ord u, fun i => by rw [hu i, hval]⟩
  choose d hd using key
  exact ⟨d, hd⟩

end OMA.MO394454

theorem OMA.solution : type_of% @OMA.S_mo_394454.main := by
  exact OMA.MO394454.main'
