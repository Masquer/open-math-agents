import OMAStatements.S_mo_355788
import Mathlib

namespace OMA.MO355788

open OMA.S_mo_355788

open OMA.S_mo_355788

theorem main' : 
    ∀ {F π : Type} [Group F] [Group π] (φ : F →* π),
      Function.Surjective φ →
      ∃! ρ : π →* MulAut (Abelianization φ.ker),
        ∀ (x : F) (k : φ.ker),
          ρ (φ x) (Abelianization.of k) =
            Abelianization.of
              ⟨x * k.1 * x⁻¹, by
                rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, k.2, mul_one, mul_inv_cancel]⟩
    := by
  intro F π _ _ φ hφ
  have hext : ∀ a b : MulAut (Abelianization φ.ker),
      (∀ k : φ.ker, a (Abelianization.of k) = b (Abelianization.of k)) → a = b := by
    intro a b h
    refine MulEquiv.ext fun t => ?_
    exact DFunLike.congr_fun (Abelianization.hom_ext a.toMonoidHom b.toMonoidHom (MonoidHom.ext h)) t
  let r : F → MulAut (Abelianization φ.ker) := fun x => MulEquiv.abelianizationCongr (MulAut.conjNormal x)
  have hr : ∀ (x : F) (k : φ.ker),
      r x (Abelianization.of k) = Abelianization.of (MulAut.conjNormal x k) :=
    fun _ _ => rfl
  have hmul : ∀ x y : F, r (x * y) = r x * r y := by
    intro x y
    refine hext _ _ fun k => ?_
    rw [MulAut.mul_apply, hr, hr, hr, map_mul, MulAut.mul_apply]
  have hone : ∀ z : F, z ∈ φ.ker → r z = 1 := by
    intro z hz
    refine hext _ _ fun k => ?_
    have hc : MulAut.conjNormal z k = (⟨z, hz⟩ : φ.ker) * k * (⟨z, hz⟩ : φ.ker)⁻¹ :=
      Subtype.ext (MulAut.conjNormal_apply z k)
    rw [hr, hc, map_mul, map_mul, map_inv, mul_inv_cancel_comm, MulAut.one_apply]
  have hker : ∀ x x' : F, φ x = φ x' → r x = r x' := by
    intro x x' h
    have hz : x⁻¹ * x' ∈ φ.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, h, inv_mul_cancel]
    have hx : r x' = r (x * (x⁻¹ * x')) := by rw [mul_inv_cancel_left]
    rw [hx, hmul, hone _ hz, mul_one]
  have hg : ∀ y : π, φ (hφ y).choose = y := fun y => (hφ y).choose_spec
  refine ⟨MonoidHom.mk' (fun y => r (hφ y).choose) fun a b => ?_, fun x k => ?_, fun ρ' hρ' => ?_⟩
  · show r (hφ (a * b)).choose = r (hφ a).choose * r (hφ b).choose
    rw [← hmul]
    exact hker _ _ (by rw [hg, map_mul, hg, hg])
  · have h1 : r (hφ (φ x)).choose = r x := hker _ _ (hg (φ x))
    show r (hφ (φ x)).choose (Abelianization.of k) = _
    rw [h1, hr]
    exact congrArg Abelianization.of (Subtype.ext (MulAut.conjNormal_apply x k))
  · refine MonoidHom.ext fun y => ?_
    obtain ⟨x, rfl⟩ := hφ y
    refine hext _ _ fun k => (hρ' x k).trans ?_
    symm
    have h1 : r (hφ (φ x)).choose = r x := hker _ _ (hg (φ x))
    show r (hφ (φ x)).choose (Abelianization.of k) = _
    rw [h1, hr]
    exact congrArg Abelianization.of (Subtype.ext (MulAut.conjNormal_apply x k))

end OMA.MO355788

theorem OMA.solution : type_of% @OMA.S_mo_355788.main := by
  exact OMA.MO355788.main'
