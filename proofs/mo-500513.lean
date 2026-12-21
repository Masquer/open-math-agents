import OMAStatements.S_mo_500513
import Mathlib

namespace OMA.MO500513

open OMA.S_mo_500513

open OMA.S_mo_500513

open Topology
theorem main' : 
    (∀ (p : Ambient) (a : ℂ), shift a p = p → a = 0) ∧
    (∀ p : Ambient, p.1 ∈ Set.range nu → ∃! t : Y, ∃ a, shift a (graph t) = p) ∧
    (∀ Z : Set Y, Z.Finite ∨ Z = Set.univ →
      (∃ T : Set (ℂ × ℂ), T.Finite ∧ saturation Z = {p | p.1 ∈ T}) ∨
      saturation Z = {p | p.1 ∈ Set.range nu}) ∧
    (∃ g, sections 1 Set.univ g ∧ g ≠ 0) ∧
    (∀ g, sections (-1) Set.univ g → g = 0) ∧
    (∀ W : Set Y, IsOpen W → ∀ f, along 1 W f ↔ along (-1) W f)
    := by
  have hN : ∀ s t : ℂ, s ≠ 1 → t ≠ 1 → OMA.S_mo_500513.nu s = OMA.S_mo_500513.nu t → s = t := by
    intro s t hs ht h
    have h1 : s * (s - 1) = t * (t - 1) := congrArg Prod.fst h
    have h2 : s * (s * (s - 1)) = t * (t * (t - 1)) := congrArg Prod.snd h
    by_cases h0 : t * (t - 1) = 0
    · have ht0 : t = 0 := (mul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr ht)
      rw [h0] at h1
      have hs0 : s = 0 := (mul_eq_zero.mp h1).resolve_right (sub_ne_zero.mpr hs)
      rw [hs0, ht0]
    · rw [h1] at h2
      exact mul_right_cancel₀ h0 h2
  have hsat : ∀ Z : Set OMA.S_mo_500513.Y, OMA.S_mo_500513.saturation Z = {p | p.1 ∈ (fun t : OMA.S_mo_500513.Y => OMA.S_mo_500513.nu t.val) '' Z} := by
    intro Z
    ext p
    constructor
    · rintro ⟨t, htZ, a, rfl⟩
      exact ⟨t, htZ, rfl⟩
    · rintro ⟨t, htZ, ht⟩
      refine ⟨t, htZ, p.2 - t.val, ?_⟩
      show ((OMA.S_mo_500513.nu t.val, t.val + (p.2 - t.val)) : OMA.S_mo_500513.Ambient) = p
      refine Prod.ext ht ?_
      show t.val + (p.2 - t.val) = p.2
      ring
  have hflip : ∀ (ε : ℂ) (W : Set OMA.S_mo_500513.Y) (f : OMA.S_mo_500513.Y → ℂ), OMA.S_mo_500513.along ε W f → OMA.S_mo_500513.along (-ε) W f := by
    intro ε W f h t htW
    obtain ⟨U, hU, h01, htU, g, ⟨hlc, hg⟩, hfg⟩ := h t htW
    by_cases ht0 : (t : ℂ) = 0
    · have h0U : (0 : ℂ) ∈ U := by
        rw [← ht0]
        exact htU
      have h1U : (1 : ℂ) ∈ U := h01.mp h0U
      have ho1 : IsOpen {s : ℂ | ‖s‖ < 1/2} := isOpen_lt continuous_norm continuous_const
      have ho2 : IsOpen {s : ℂ | 1/2 < ‖s‖} := isOpen_lt continuous_const continuous_norm
      have n0 : ‖(0 : ℂ)‖ < 1/2 := by norm_num
      have n1 : ¬ ‖(1 : ℂ)‖ < 1/2 := by norm_num
      have n1b : (1/2 : ℝ) < ‖(1 : ℂ)‖ := by norm_num
      have nt : ‖(t : ℂ)‖ < 1/2 := by
        rw [ht0]
        exact n0
      refine ⟨U ∩ ({s : ℂ | ‖s‖ < 1/2} ∪ {s : ℂ | 1/2 < ‖s‖}), hU.inter (ho1.union ho2), iff_of_true ⟨h0U, Or.inl n0⟩ ⟨h1U, Or.inr n1b⟩, ⟨htU, Or.inl nt⟩, fun s => if ‖s‖ < 1/2 then g s else -g s, ⟨?_, ?_⟩, ?_⟩
      · rintro s ⟨hsU, hs | hs⟩
        · have hs2 : ‖s‖ < 1/2 := hs
          have e1 : ∀ᶠ s2 in 𝓝 s, ‖s2‖ < 1/2 := ho1.mem_nhds hs
          filter_upwards [hlc s hsU, e1] with s2 k1 k2
          show (if ‖s2‖ < 1/2 then g s2 else -g s2) = (if ‖s‖ < 1/2 then g s else -g s)
          rw [if_pos k2, if_pos hs2, k1]
        · have hs2 : 1/2 < ‖s‖ := hs
          have e1 : ∀ᶠ s2 in 𝓝 s, 1/2 < ‖s2‖ := ho2.mem_nhds hs
          filter_upwards [hlc s hsU, e1] with s2 k1 k2
          show (if ‖s2‖ < 1/2 then g s2 else -g s2) = (if ‖s‖ < 1/2 then g s else -g s)
          rw [if_neg (not_lt.mpr k2.le), if_neg (not_lt.mpr hs2.le), k1]
      · intro _
        show (if ‖(1 : ℂ)‖ < 1/2 then g 1 else -g 1) = -ε * (if ‖(0 : ℂ)‖ < 1/2 then g 0 else -g 0)
        rw [if_neg n1, if_pos n0, hg h0U]
        ring
      · have e2 : ∀ᶠ (s : OMA.S_mo_500513.Y) in 𝓝 t, ‖(s : ℂ)‖ < 1/2 := (ho1.preimage continuous_subtype_val).mem_nhds nt
        filter_upwards [hfg, e2] with s k1 k2
        show f s = (if ‖(s : ℂ)‖ < 1/2 then g s else -g s)
        rw [if_pos k2]
        exact k1
    · exact ⟨U ∩ {s : ℂ | s ≠ 0 ∧ s ≠ 1}, hU.inter (isOpen_ne.inter isOpen_ne), iff_of_false (fun k => k.2.1 rfl) (fun k => k.2.2 rfl), ⟨htU, ht0, t.property⟩, g, ⟨fun s hs => hlc s hs.1, fun k => (k.2.1 rfl).elim⟩, hfg⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p a h
    have h2 : p.2 + a = p.2 := congrArg Prod.snd h
    linear_combination h2
  · rintro ⟨x, z⟩ ⟨t0, ht0⟩
    have ht0b : OMA.S_mo_500513.nu t0 = x := ht0
    have hex : ∃ t : OMA.S_mo_500513.Y, OMA.S_mo_500513.nu t.val = x := by
      by_cases h1 : t0 = 1
      · refine ⟨⟨0, zero_ne_one⟩, ?_⟩
        rw [← ht0b, h1]
        simp [OMA.S_mo_500513.nu]
      · exact ⟨⟨t0, h1⟩, ht0b⟩
    obtain ⟨t, ht⟩ := hex
    refine ⟨t, ⟨z - t.val, ?_⟩, ?_⟩
    · show ((OMA.S_mo_500513.nu t.val, t.val + (z - t.val)) : OMA.S_mo_500513.Ambient) = (x, z)
      rw [ht]
      congr 1
      ring
    · rintro t2 ⟨a, ha⟩
      have h3 : OMA.S_mo_500513.nu t2.val = x := congrArg Prod.fst ha
      exact Subtype.ext (hN t2.val t.val t2.property t.property (h3.trans ht.symm))
  · intro Z hZ
    rw [hsat Z]
    rcases hZ with hfin | rfl
    · exact Or.inl ⟨(fun t : OMA.S_mo_500513.Y => OMA.S_mo_500513.nu t.val) '' Z, hfin.image _, rfl⟩
    · right
      ext p
      constructor
      · rintro ⟨t, -, ht⟩
        exact ⟨t.val, ht⟩
      · rintro ⟨t0, ht0⟩
        by_cases h1 : t0 = 1
        · refine ⟨⟨0, zero_ne_one⟩, Set.mem_univ _, ?_⟩
          show OMA.S_mo_500513.nu 0 = p.1
          rw [← ht0, h1]
          simp [OMA.S_mo_500513.nu]
        · exact ⟨⟨t0, h1⟩, Set.mem_univ _, ht0⟩
  · refine ⟨fun _ => 1, ⟨fun t _ => Filter.Eventually.of_forall (fun s => rfl), fun _ => (one_mul _).symm⟩, ?_⟩
    intro h
    have h2 := congrFun h 0
    exact one_ne_zero h2
  · rintro g ⟨hlc, h01⟩
    have hL : IsLocallyConstant g := (IsLocallyConstant.iff_eventually_eq g).mpr (fun x => hlc x (Set.mem_univ x))
    have hc : ∀ x, g x = g 0 := fun x => hL.apply_eq_of_preconnectedSpace x 0
    have h1 := h01 (Set.mem_univ 0)
    rw [hc 1] at h1
    have h0 : g 0 = 0 := by linear_combination (1/2 : ℂ) * h1
    funext x
    exact (hc x).trans h0
  · intro W _ f
    exact ⟨hflip 1 W f, fun h => by
      have h2 := hflip (-1) W f h
      rwa [neg_neg] at h2⟩

end OMA.MO500513

theorem OMA.solution : type_of% @OMA.S_mo_500513.main := by
  exact OMA.MO500513.main'
