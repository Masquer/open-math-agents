import OMAStatements.S_mo_424658
import Mathlib

namespace OMA.MO424658

open OMA.S_mo_424658

open OMA.S_mo_424658

theorem main' : 
    ∀ {G : Type*} [Group G],
      (MulAut.conj (G := G)).ker = Subgroup.center G ∧
      (∃ Φ : (G ⧸ Subgroup.center G) →* MulAut G,
        Function.Injective Φ ∧ Φ.range = (MulAut.conj (G := G)).range) ∧
      (MulAut.conj (G := G)).range.Normal
    := by
  intro G _
  have hker : (MulAut.conj (G := G)).ker = Subgroup.center G := by
    ext g
    rw [MonoidHom.mem_ker, Subgroup.mem_center_iff]
    constructor
    · intro h x
      have h1 : MulAut.conj g x = x := by rw [h, MulAut.one_apply]
      rw [MulAut.conj_apply] at h1
      exact (mul_inv_eq_iff_eq_mul.mp h1).symm
    · intro h
      ext x
      rw [MulAut.conj_apply]
      show g * x * g⁻¹ = x
      rw [mul_inv_eq_iff_eq_mul]
      exact (h x).symm
  refine ⟨hker, ?_, ?_⟩
  · refine ⟨QuotientGroup.lift (Subgroup.center G) MulAut.conj (le_of_eq hker.symm), ?_, ?_⟩
    · rw [injective_iff_map_eq_one]
      intro q hq
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      rw [QuotientGroup.lift_mk] at hq
      have hg : g ∈ (MulAut.conj (G := G)).ker := MonoidHom.mem_ker.mpr hq
      rw [hker] at hg
      exact (QuotientGroup.eq_one_iff g).mpr hg
    · ext φ
      constructor
      · rintro ⟨q, rfl⟩
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
        exact ⟨g, by rw [QuotientGroup.lift_mk]⟩
      · rintro ⟨g, rfl⟩
        exact ⟨(g : G ⧸ Subgroup.center G), by rw [QuotientGroup.lift_mk]⟩
  · constructor
    rintro _ ⟨g, rfl⟩ ψ
    refine ⟨ψ g, ?_⟩
    ext x
    simp

end OMA.MO424658

theorem OMA.solution : type_of% @OMA.S_mo_424658.main := by
  exact OMA.MO424658.main'
