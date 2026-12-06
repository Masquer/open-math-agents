import OMAStatements.S_mo_351377
import Mathlib

open OMA.S_mo_351377 in
theorem OMA.solution : type_of% @OMA.S_mo_351377.main := by
  intro G H M _ _ _ _ π hπ
  constructor
  · intro hP z hz k hk
    obtain ⟨w, hw, a, ha⟩ := hP z hz
    have hw1 : w 1 = 0 := by
      have h := hw 1 1
      rw [mul_one, MonoidHom.id_apply, one_smul] at h
      exact left_eq_add.mp h
    rw [ha k, hk, hw1, one_smul, sub_self, add_zero]
  · intro hQ z hz
    have key : ∀ g1 g2 : G, π g1 = π g2 → z g1 = z g2 := by
      intro g1 g2 h
      have hk : π (g2⁻¹ * g1) = 1 := by
        rw [map_mul, map_inv, h, inv_mul_cancel]
      have h2 := hz g2 (g2⁻¹ * g1)
      rw [mul_inv_cancel_left] at h2
      rw [h2, hQ z hz _ hk, smul_zero, add_zero]
    refine ⟨fun h => z (Function.surjInv hπ h), ?_, 0, ?_⟩
    · intro h h'
      have e : π (Function.surjInv hπ (h * h')) =
          π (Function.surjInv hπ h * Function.surjInv hπ h') := by
        rw [map_mul, Function.surjInv_eq hπ, Function.surjInv_eq hπ, Function.surjInv_eq hπ]
      show z (Function.surjInv hπ (h * h')) =
        z (Function.surjInv hπ h) + (MonoidHom.id H) h • z (Function.surjInv hπ h')
      rw [key _ _ e, hz (Function.surjInv hπ h) (Function.surjInv hπ h'),
        Function.surjInv_eq hπ, MonoidHom.id_apply]
    · intro g
      rw [smul_zero, sub_zero, add_zero]
      exact key _ _ (Function.surjInv_eq hπ (π g)).symm
