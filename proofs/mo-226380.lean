import OMAStatements.S_mo_226380
import Mathlib

namespace OMA.MO226380

open OMA.S_mo_226380

open OMA.S_mo_226380

open OMA.S_mo_226380
theorem main' : 
    ∀ (X : Type) [TopologicalSpace X] [PathConnectedSpace X]
    (p : ℕ) (ι : Type) [Fintype ι] (dim : ι → ℕ) (point : ι → X),
    boundaries X p ≤ LinearMap.ker (boundary X p) ∧
    ((∃ c, represents X p (eulerCycle X p dim point) c) ↔
      (∑ i, (-1 : ZMod p) ^ dim i) = 0) ∧
    (∀ c, represents X p (eulerCycle X p dim point) c →
      ∀ d, represents X p (eulerCycle X p dim point) d ↔
        ∃! h, represents X p 0 h ∧ h + c = d)
    := by
  intro X _ _ p ι _ dim point
  have hb : ∀ g : C(unitInterval, X), boundary X p (Finsupp.single g 1) = Finsupp.single (g 1) 1 - Finsupp.single (g 0) 1 := by
    intro g
    unfold boundary
    rw [Finsupp.linearCombination_single, one_smul]
  have hface : ∀ s : C(Triangle, X), boundary X p (faces X p s) = 0 := by
    intro s
    have h1 : (s.comp edge12) 1 = (s.comp edge02) 1 := rfl
    have h2 : (s.comp edge12) 0 = (s.comp edge01) 1 := rfl
    have h3 : (s.comp edge02) 0 = (s.comp edge01) 0 := rfl
    unfold faces
    rw [map_add, map_sub, hb, hb, hb, h1, h2, h3]
    abel
  obtain ⟨aug, haug1⟩ : ∃ aug : (X →₀ ZMod p) →ₗ[ZMod p] ZMod p, ∀ (x : X) (k : ZMod p), aug (Finsupp.single x k) = k := ⟨Finsupp.linearCombination (ZMod p) (fun _ => (1 : ZMod p)), fun x k => by rw [Finsupp.linearCombination_single, smul_eq_mul, mul_one]⟩
  have haug : ∀ γ : Chains X p, aug (boundary X p γ) = 0 := by
    intro γ
    have h : aug.comp (boundary X p) = 0 := by
      apply Finsupp.lhom_ext
      intro g k
      have e : (Finsupp.single g k : Chains X p) = k • Finsupp.single g 1 := by rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [LinearMap.zero_apply, LinearMap.comp_apply, e, map_smul, hb, map_smul, map_sub, haug1, haug1, sub_self, smul_zero]
    exact LinearMap.congr_fun h γ
  have heul : aug (eulerCycle X p dim point) = ∑ i, (-1 : ZMod p) ^ dim i := by
    unfold eulerCycle
    rw [map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_smul, haug1, smul_eq_mul, mul_one]
  have hrI : ∀ (z : X →₀ ZMod p) (c : Classes X p) (γ : Chains X p), (boundaries X p).mkQ γ = c → boundary X p γ = z → represents X p z c := fun z c γ h1 h2 => Exists.intro γ (And.intro h1 h2)
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨s, rfl⟩
    exact LinearMap.mem_ker.mpr (hface s)
  · rintro ⟨c, γ, -, hγ⟩
    have h0 := haug γ
    rw [hγ, heul] at h0
    exact h0
  · intro hsum
    obtain ⟨x0⟩ := (PathConnectedSpace.nonempty : Nonempty X)
    obtain ⟨pth⟩ : Nonempty (∀ i, Path x0 (point i)) := ⟨fun i => (PathConnectedSpace.joined x0 (point i)).somePath⟩
    have e : ∀ i, boundary X p ((-1 : ZMod p) ^ dim i • Finsupp.single (pth i).toContinuousMap 1) = (-1 : ZMod p) ^ dim i • Finsupp.single (point i) 1 - (-1 : ZMod p) ^ dim i • Finsupp.single x0 1 := by
      intro i
      have e1 : (pth i).toContinuousMap 1 = point i := (pth i).target
      have e0 : (pth i).toContinuousMap 0 = x0 := (pth i).source
      rw [map_smul, hb, e1, e0, smul_sub]
    have hbd : boundary X p (∑ i, (-1 : ZMod p) ^ dim i • Finsupp.single (pth i).toContinuousMap 1) = eulerCycle X p dim point := by
      rw [map_sum]
      refine (Finset.sum_congr rfl (fun i _ => e i)).trans ?_
      rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, zero_smul, sub_zero]
      rfl
    exact ⟨_, hrI _ _ _ rfl hbd⟩
  · rintro c ⟨γc, rfl, hγc⟩ d
    constructor
    · rintro ⟨γd, rfl, hγd⟩
      refine ExistsUnique.intro ((boundaries X p).mkQ (γd - γc)) ⟨hrI 0 _ (γd - γc) rfl (by rw [map_sub, hγd, hγc, sub_self]), ?_⟩ ?_
      · rw [← map_add, sub_add_cancel]
      · rintro h ⟨-, hh⟩
        rw [map_sub]
        exact eq_sub_of_add_eq hh
    · rintro ⟨h, ⟨⟨γh, rfl, hγh⟩, hh⟩, -⟩
      refine hrI _ _ (γh + γc) ?_ ?_
      · rw [map_add]
        exact hh
      · rw [map_add, hγh, hγc, zero_add]

end OMA.MO226380

theorem OMA.solution : type_of% @OMA.S_mo_226380.main := by
  exact OMA.MO226380.main'
