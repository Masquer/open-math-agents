import OMAStatements.S_arxiv_2604_10914_c2
import Mathlib

open scoped MatrixGroups

namespace L10914

open OMA.S_arxiv_2604_10914_c2 ModularForm

lemma constTerm_sub {k : ℤ} (f g : ModularForm 𝒮ℒ k) :
    constTerm (f - g) = constTerm f - constTerm g := by
  unfold constTerm
  rw [FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL, map_sub]

lemma constTerm_cusp {k : ℤ} (F : CuspForm 𝒮ℒ k) : constTerm (CuspForm.toModularFormₗ F) = 0 :=
  (isCuspForm_iff_coeffZero_eq_zero _).mp (CuspForm.isCuspForm_toModularFormₗ F)

lemma exists_cusp {k : ℤ} (f g : ModularForm 𝒮ℒ k) (h : constTerm f = constTerm g) :
    ∃ G : CuspForm 𝒮ℒ k, CuspForm.toModularFormₗ G = f - g := by
  have : IsCuspForm (f - g) := by
    rw [isCuspForm_iff_coeffZero_eq_zero]
    have := constTerm_sub f g
    unfold constTerm at this h
    rw [this, h, sub_self]
  exact this

lemma rank_cusp (k : ℕ) (hk : 12 ≤ k) (hk4 : k % 4 = 0) :
    Module.rank ℂ (CuspForm 𝒮ℒ (k : ℤ)) = (((k - 12) / 12 + 1 : ℕ) : Cardinal) := by
  rw [CuspForm.discriminantEquiv.rank_eq]
  have hsub : ((k : ℤ) - 12 : ℤ) = ((k - 12 : ℕ) : ℤ) := by omega
  rw [hsub]
  have heven : Even (k - 12) := ⟨(k - 12) / 2, by omega⟩
  rw [ModularForm.dimension_level_one (k - 12) heven]
  have hnot2 : ¬ (k - 12 ≡ 2 [MOD 12]) := by
    rw [Nat.ModEq]
    omega
  rw [if_neg hnot2]

end L10914

open OMA.S_arxiv_2604_10914_c2 L10914 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2604_10914_c2.main := by
  intro d hd8 hdmod
  set k : ℕ := d / 2 with hk
  have hk4 : k % 4 = 0 := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro hd f g h
    have hr : Module.rank ℂ (CuspForm 𝒮ℒ (k : ℤ)) = 0 :=
      CuspForm.rank_eq_zero_of_weight_lt_twelve (by omega)
    have : Subsingleton (CuspForm 𝒮ℒ (k : ℤ)) := rank_zero_iff.mp hr
    obtain ⟨G, hG⟩ := exists_cusp f g h
    rw [Subsingleton.elim G 0, map_zero] at hG
    exact sub_eq_zero.mp hG.symm
  · intro hd1 hd2
    have hr : Module.rank ℂ (CuspForm 𝒮ℒ (k : ℤ)) = 1 := by
      rw [rank_cusp k (by omega) hk4]
      have : (k - 12) / 12 + 1 = 1 := by omega
      rw [this]; simp
    obtain ⟨F, hF0, hF⟩ := rank_eq_one_iff.mp hr
    refine ⟨F, hF0, fun f g => ⟨fun h => ?_, fun ⟨c, hc⟩ => ?_⟩⟩
    · obtain ⟨G, hG⟩ := exists_cusp g f h
      obtain ⟨c, hc⟩ := hF G
      refine ⟨c, ?_⟩
      rw [← map_smul, hc, hG]; abel
    · rw [hc, show f + c • CuspForm.toModularFormₗ F = f - (-(c • CuspForm.toModularFormₗ F)) by abel,
        constTerm_sub, ← map_smul, ← map_neg, constTerm_cusp, sub_zero]
  · intro hd
    have hr : 1 < Module.rank ℂ (CuspForm 𝒮ℒ (k : ℤ)) := by
      rw [rank_cusp k (by omega) hk4]
      have : 1 < (k - 12) / 12 + 1 := by omega
      exact_mod_cast this
    obtain ⟨F, hF⟩ := rank_pos_iff_exists_ne_zero.mp (zero_lt_one.trans hr)
    obtain ⟨G, hG⟩ := exists_linearIndependent_pair_of_one_lt_rank hr hF
    exact ⟨F, G, hG⟩
