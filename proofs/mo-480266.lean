import OMAStatements.S_mo_480266
import Mathlib

namespace OMA.MO480266

open OMA.S_mo_480266

open OMA.S_mo_480266

theorem ld_symm {X Y : LogModel} (m : CrepantBirMorphism X Y) (v : X.vals) :
    Y.ld (m.valEquiv.symm v) = X.ld v := by
  rw [m.crepant, Equiv.apply_symm_apply]

theorem center_symm {X Y : LogModel} (m : CrepantBirMorphism X Y) (v : X.vals) :
    m.π '' Y.center (m.valEquiv.symm v) = X.center v := by
  rw [m.center_image, Equiv.apply_symm_apply]

theorem mem_nklt (X : LogModel) (x : X.pts) :
    x ∈ nkltLocus X ↔ ∃ v : X.vals, X.ld v ≤ 0 ∧ x ∈ X.center v := by
  unfold nkltLocus
  simp only [Set.mem_iUnion, exists_prop]

theorem mem_other (X : LogModel) (vS : X.vals) (x : X.pts) :
    x ∈ otherNkltLocus X vS ↔ ∃ v : X.vals, v ≠ vS ∧ X.ld v ≤ 0 ∧ x ∈ X.center v := by
  unfold otherNkltLocus
  simp only [Set.mem_iUnion, exists_prop]

theorem part1 (X Y : LogModel) (m : CrepantBirMorphism X Y) :
    m.π '' nkltLocus Y = nkltLocus X := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨w, hw, hyw⟩ := (mem_nklt Y y).mp hy
    refine (mem_nklt X _).mpr ⟨m.valEquiv w, ?_, ?_⟩
    · rw [← m.crepant]
      exact hw
    · rw [← m.center_image]
      exact ⟨y, hyw, rfl⟩
  · intro hx
    obtain ⟨v, hv, hxv⟩ := (mem_nklt X x).mp hx
    rw [← center_symm m v] at hxv
    obtain ⟨y, hy, rfl⟩ := hxv
    exact ⟨y, (mem_nklt Y y).mpr ⟨m.valEquiv.symm v, (ld_symm m v).le.trans hv, hy⟩, rfl⟩

theorem part2 (X Y : LogModel) (m : CrepantBirMorphism X Y) (vS : X.vals)
    (h : IsPLTAlong X vS) : IsPLTAlong Y (m.valEquiv.symm vS) := by
  intro w hw hne
  obtain ⟨y, hy1, hy2⟩ := hne
  rw [m.crepant]
  apply h (m.valEquiv w)
  · intro he
    apply hw
    rw [← he, Equiv.symm_apply_apply]
  · refine ⟨m.π y, ?_, ?_⟩
    · rw [← m.center_image]
      exact ⟨y, hy1, rfl⟩
    · rw [← center_symm m vS]
      exact ⟨y, hy2, rfl⟩

theorem part3 (X Y : LogModel) (m : CrepantBirMorphism X Y) (vS : X.vals)
    (hconn : NkltFiberConnected m) (h0 : X.ld vS = 0)
    (hcl : @IsClosed Y.pts Y.instTop (otherNkltLocus Y (m.valEquiv.symm vS)))
    (v : X.vals) (x : X.pts) (hv : v ≠ vS) (hld : X.ld v ≤ 0) (hxv : x ∈ X.center v)
    (hxS : x ∈ X.center vS) :
    ∃ w : Y.vals, w ≠ m.valEquiv.symm vS ∧ Y.ld w ≤ 0 ∧
      ∃ y : Y.pts, y ∈ Y.center w ∧ y ∈ Y.center (m.valEquiv.symm vS) ∧ m.π y = x := by
  rw [← center_symm m v] at hxv
  rw [← center_symm m vS] at hxS
  obtain ⟨y1, hy1, hy1x⟩ := hxv
  obtain ⟨y2, hy2, hy2x⟩ := hxS
  have hS0 : Y.ld (m.valEquiv.symm vS) ≤ 0 := le_of_eq ((ld_symm m vS).trans h0)
  have hv0 : Y.ld (m.valEquiv.symm v) ≤ 0 := (ld_symm m v).le.trans hld
  have hne : m.valEquiv.symm v ≠ m.valEquiv.symm vS :=
    fun he => hv (m.valEquiv.symm.injective he)
  have hsub : nkltLocus Y ∩ m.π ⁻¹' {x} ⊆
      Y.center (m.valEquiv.symm vS) ∪ otherNkltLocus Y (m.valEquiv.symm vS) := by
    intro y hy
    obtain ⟨w, hw, hyw⟩ := (mem_nklt Y y).mp hy.1
    by_cases hws : w = m.valEquiv.symm vS
    · rw [hws] at hyw
      exact Or.inl hyw
    · exact Or.inr ((mem_other Y _ y).mpr ⟨w, hws, hw, hyw⟩)
  have hne1 : ((nkltLocus Y ∩ m.π ⁻¹' {x}) ∩ Y.center (m.valEquiv.symm vS)).Nonempty :=
    ⟨y2, ⟨(mem_nklt Y y2).mpr ⟨_, hS0, hy2⟩, hy2x⟩, hy2⟩
  have hne2 : ((nkltLocus Y ∩ m.π ⁻¹' {x}) ∩ otherNkltLocus Y (m.valEquiv.symm vS)).Nonempty :=
    ⟨y1, ⟨(mem_nklt Y y1).mpr ⟨_, hv0, hy1⟩, hy1x⟩, (mem_other Y _ y1).mpr ⟨_, hne, hv0, hy1⟩⟩
  obtain ⟨y, hyF, hyS, hyO⟩ := (@isPreconnected_closed_iff Y.pts Y.instTop _).mp (hconn x) _ _
    (Y.center_closed _) hcl hsub hne1 hne2
  obtain ⟨w, hw1, hw2, hw3⟩ := (mem_other Y _ y).mp hyO
  exact ⟨w, hw1, hw2, y, hw3, hyS, hyF.2⟩

theorem meet_down (X Y : LogModel) (m : CrepantBirMorphism X Y) (vS : X.vals)
    (h : HasNkltMeeting Y (m.valEquiv.symm vS)) : HasNkltMeeting X vS := by
  obtain ⟨w, hw, hld, y, hy1, hy2⟩ := h
  refine ⟨m.valEquiv w, ?_, ?_, m.π y, ?_, ?_⟩
  · intro he
    apply hw
    rw [← he, Equiv.symm_apply_apply]
  · rw [← m.crepant]
    exact hld
  · rw [← m.center_image]
    exact ⟨y, hy1, rfl⟩
  · rw [← center_symm m vS]
    exact ⟨y, hy2, rfl⟩

theorem plt_iff (X : LogModel) (vS : X.vals) : IsPLTAlong X vS ↔ ¬ HasNkltMeeting X vS := by
  constructor
  · rintro h ⟨v, hv, hld, hne⟩
    exact absurd (h v hv hne) (not_lt.mpr hld)
  · intro h v hv hne
    by_contra hc
    exact h ⟨v, hv, not_lt.mp hc, hne⟩

theorem part4 (X Y : LogModel) (m : CrepantBirMorphism X Y) (vS : X.vals)
    (hconn : NkltFiberConnected m) (h0 : X.ld vS = 0)
    (hcl : @IsClosed Y.pts Y.instTop (otherNkltLocus Y (m.valEquiv.symm vS))) :
    (HasNkltMeeting X vS ↔ HasNkltMeeting Y (m.valEquiv.symm vS)) ∧
      (IsPLTAlong X vS ↔ IsPLTAlong Y (m.valEquiv.symm vS)) := by
  have hm : HasNkltMeeting X vS ↔ HasNkltMeeting Y (m.valEquiv.symm vS) := by
    constructor
    · rintro ⟨v, hv, hld, x, hx1, hx2⟩
      obtain ⟨w, hw1, hw2, y, hy1, hy2, -⟩ := part3 X Y m vS hconn h0 hcl v x hv hld hx1 hx2
      exact ⟨w, hw1, hw2, y, hy1, hy2⟩
    · exact meet_down X Y m vS
  refine ⟨hm, ?_⟩
  rw [plt_iff, plt_iff, hm]

theorem least_iff (X : LogModel) (vS : X.vals) (hlc : ∀ v : X.vals, 0 ≤ X.ld v) :
    IsLeast (ldMeeting X vS) 0 ↔ HasNkltMeeting X vS := by
  constructor
  · rintro ⟨⟨v, hv, hne, hld⟩, -⟩
    exact ⟨v, hv, le_of_eq hld, hne⟩
  · rintro ⟨v, hv, hld, hne⟩
    refine ⟨⟨v, hv, hne, le_antisymm hld (hlc v)⟩, ?_⟩
    rintro q ⟨w, -, -, rfl⟩
    exact hlc w

theorem part5 (X Y : LogModel) (m : CrepantBirMorphism X Y) (vS : X.vals)
    (hconn : NkltFiberConnected m) (h0 : X.ld vS = 0)
    (hcl : @IsClosed Y.pts Y.instTop (otherNkltLocus Y (m.valEquiv.symm vS)))
    (hlc : ∀ v : X.vals, 0 ≤ X.ld v) :
    (IsLeast (ldMeeting X vS) 0 ↔ IsLeast (ldMeeting Y (m.valEquiv.symm vS)) 0) := by
  have hlcY : ∀ w : Y.vals, 0 ≤ Y.ld w := by
    intro w
    rw [m.crepant]
    exact hlc _
  rw [least_iff X vS hlc, least_iff Y _ hlcY]
  exact (part4 X Y m vS hconn h0 hcl).1

theorem tf : (true : Bool) ≠ false := by decide

theorem disc_not_conn : ¬ NkltFiberConnected discMor := by
  intro h
  have hd : @DiscreteTopology discY.pts discY.instTop := discreteTopology_bot Bool
  have hf : (false : discY.pts) ∈ nkltLocus discY ∩ discMor.π ⁻¹' {()} :=
    ⟨(mem_nklt discY false).mpr ⟨false, le_refl _, rfl⟩, rfl⟩
  have ht : (true : discY.pts) ∈ nkltLocus discY ∩ discMor.π ⁻¹' {()} :=
    ⟨(mem_nklt discY true).mpr ⟨true, le_refl _, rfl⟩, rfl⟩
  have hsub : nkltLocus discY ∩ discMor.π ⁻¹' {()} ⊆ ({false} : Set discY.pts) ∪ {true} := by
    intro b _
    cases b
    · exact Or.inl rfl
    · exact Or.inr rfl
  obtain ⟨y, -, hy1, hy2⟩ := h () {false} {true}
    (@isOpen_discrete discY.pts discY.instTop hd _) (@isOpen_discrete discY.pts discY.instTop hd _)
    hsub ⟨false, hf, rfl⟩ ⟨true, ht, rfl⟩
  have e1 : y = false := hy1
  have e2 : y = true := hy2
  exact tf (e2.symm.trans e1)

theorem part6 : discX.ld false = 0 ∧
      @IsClosed discY.pts discY.instTop (otherNkltLocus discY (discMor.valEquiv.symm false)) ∧
      ¬ NkltFiberConnected discMor ∧
      HasNkltMeeting discX false ∧
      ¬ IsPLTAlong discX false ∧
      ¬ HasNkltMeeting discY (discMor.valEquiv.symm false) ∧
      IsPLTAlong discY (discMor.valEquiv.symm false) := by
  refine ⟨rfl, @isClosed_discrete discY.pts discY.instTop (discreteTopology_bot Bool) _, disc_not_conn,
    ⟨true, tf, le_refl _, (), trivial, trivial⟩, ?_, ?_, ?_⟩
  · intro h
    exact lt_irrefl (0 : ℚ) (h true tf ⟨(), trivial, trivial⟩)
  · rintro ⟨v, hv, -, y, hy1, hy2⟩
    have e1 : y = v := hy1
    have e2 : y = false := hy2
    exact hv (e1.symm.trans e2)
  · intro v hv hne
    obtain ⟨y, hy1, hy2⟩ := hne
    have e1 : y = v := hy1
    have e2 : y = false := hy2
    exact (hv (e1.symm.trans e2)).elim

theorem main' : 
    (∀ (X Y : LogModel) (m : CrepantBirMorphism X Y),
      m.π '' nkltLocus Y = nkltLocus X) ∧
    (∀ (X Y : LogModel) (m : CrepantBirMorphism X Y) (vS : X.vals),
      IsPLTAlong X vS → IsPLTAlong Y (m.valEquiv.symm vS)) ∧
    (∀ (X Y : LogModel) (m : CrepantBirMorphism X Y) (vS : X.vals),
      NkltFiberConnected m →
      X.ld vS = 0 →
      @IsClosed Y.pts Y.instTop (otherNkltLocus Y (m.valEquiv.symm vS)) →
      ∀ (v : X.vals) (x : X.pts), v ≠ vS → X.ld v ≤ 0 → x ∈ X.center v → x ∈ X.center vS →
        ∃ w : Y.vals, w ≠ m.valEquiv.symm vS ∧ Y.ld w ≤ 0 ∧
          ∃ y : Y.pts, y ∈ Y.center w ∧ y ∈ Y.center (m.valEquiv.symm vS) ∧ m.π y = x) ∧
    (∀ (X Y : LogModel) (m : CrepantBirMorphism X Y) (vS : X.vals),
      NkltFiberConnected m →
      X.ld vS = 0 →
      @IsClosed Y.pts Y.instTop (otherNkltLocus Y (m.valEquiv.symm vS)) →
      (HasNkltMeeting X vS ↔ HasNkltMeeting Y (m.valEquiv.symm vS)) ∧
      (IsPLTAlong X vS ↔ IsPLTAlong Y (m.valEquiv.symm vS))) ∧
    (∀ (X Y : LogModel) (m : CrepantBirMorphism X Y) (vS : X.vals),
      NkltFiberConnected m →
      X.ld vS = 0 →
      @IsClosed Y.pts Y.instTop (otherNkltLocus Y (m.valEquiv.symm vS)) →
      (∀ v : X.vals, 0 ≤ X.ld v) →
      (IsLeast (ldMeeting X vS) 0 ↔ IsLeast (ldMeeting Y (m.valEquiv.symm vS)) 0)) ∧
    (discX.ld false = 0 ∧
      @IsClosed discY.pts discY.instTop (otherNkltLocus discY (discMor.valEquiv.symm false)) ∧
      ¬ NkltFiberConnected discMor ∧
      HasNkltMeeting discX false ∧
      ¬ IsPLTAlong discX false ∧
      ¬ HasNkltMeeting discY (discMor.valEquiv.symm false) ∧
      IsPLTAlong discY (discMor.valEquiv.symm false))
    := by
  exact ⟨part1, part2, part3, part4, part5, part6⟩

end OMA.MO480266

theorem OMA.solution : type_of% @OMA.S_mo_480266.main := by
  exact OMA.MO480266.main'
