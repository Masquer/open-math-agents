import OMAStatements.S_mo_403687_c2
import Mathlib

namespace MO403687C2

open OMA.S_mo_403687_c2

lemma singer_apply (K L : Type) [Field K] [Field L] [Algebra K L] (u : Lˣ) (x : L) :
    singer K L u x = (u : L) * x := rfl

lemma singer_inj (K L : Type) [Field K] [Field L] [Algebra K L] :
    Function.Injective (singer K L) := by
  intro u v h
  have := congrArg (fun g : L ≃ₗ[K] L => g 1) h
  simp only [singer_apply, mul_one] at this
  exact Units.ext this

lemma part1 (K L : Type) [Field K] [Field L] [Algebra K L] [Finite L] :
    (∀ x y : L, x ≠ 0 → y ≠ 0 → ∃ g ∈ (singer K L).range, g x = y) ∧
      Nat.card (singer K L).range = Nat.card L - 1 := by
  refine ⟨?_, ?_⟩
  · intro x y hx hy
    refine ⟨singer K L (Units.mk0 (y / x) (div_ne_zero hy hx)), ⟨_, rfl⟩, ?_⟩
    rw [singer_apply, Units.val_mk0, div_mul_cancel₀ y hx]
  · rw [← Nat.card_units]
    exact Nat.card_congr (MonoidHom.ofInjective (singer_inj K L)).toEquiv.symm

lemma part2 (K V : Type) [Field K] [AddCommGroup V] [Module K V] [Finite V] [Nontrivial V]
    (G : Subgroup (V ≃ₗ[K] V))
    (hG : ∀ x y : V, x ≠ 0 → y ≠ 0 → ∃ g ∈ G, g x = y) : (Nat.card V - 1) ∣ Nat.card G := by
  have hfin : Finite (V ≃ₗ[K] V) :=
    Finite.of_injective (fun g : V ≃ₗ[K] V => (g : V → V)) DFunLike.coe_injective
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have horb : MulAction.orbit G v = ({0}ᶜ : Set V) := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨g, rfl⟩
      change (g : V ≃ₗ[K] V) v ≠ 0
      exact (LinearEquiv.map_ne_zero_iff _).mpr hv
    · intro hx
      obtain ⟨g, hg, hgx⟩ := hG v x hv hx
      exact ⟨⟨g, hg⟩, hgx⟩
  have hcard : (MulAction.orbit G v).ncard = Nat.card V - 1 := by
    rw [horb]
    have := Set.ncard_add_ncard_compl ({0} : Set V)
    rw [Set.ncard_singleton] at this
    omega
  rw [← hcard, ← MulAction.index_stabilizer]
  exact Subgroup.index_dvd_card _

end MO403687C2

theorem OMA.solution : type_of% @OMA.S_mo_403687_c2.main :=
  ⟨fun K L _ _ _ _ => MO403687C2.part1 K L, fun K V _ _ _ _ _ G hG => MO403687C2.part2 K V G hG⟩
