import OMAStatements.S_mo_489206
import Mathlib

namespace OMA.MO489206

open OMA.S_mo_489206

open OMA.S_mo_489206

open OMA.S_mo_489206
theorem main' : 
    ∀ {n : ℕ} (R : Type) [CommRing R] (a : Fin n → ℕ),
    (∀ U : Diagram R a, QuiverGrass R a U ↔ ArrayLocus R a (ambient R a U)) ∧
    (∀ W, ArrayLocus R a W → ∃! U : Diagram R a, QuiverGrass R a U ∧ ambient R a U = W)
    := by
  intro n R _ a
  have hproj : ∀ i : Node n, ∃ P : V R a →ₗ[R] block R a i, ∀ y : block R a i, P y.1 = y := by
    intro i
    refine ⟨{ toFun := fun x => ⟨fun t => if i.l ≤ t ∧ t ≤ i.r then x t else 0, fun t ht => if_neg ht⟩, map_add' := ?_, map_smul' := ?_ }, ?_⟩
    · intro x y
      apply Subtype.ext
      funext t
      show (if i.l ≤ t ∧ t ≤ i.r then (x + y) t else 0) = (if i.l ≤ t ∧ t ≤ i.r then x t else 0) + (if i.l ≤ t ∧ t ≤ i.r then y t else 0)
      split_ifs
      · rfl
      · exact (add_zero 0).symm
    · intro c x
      apply Subtype.ext
      funext t
      show (if i.l ≤ t ∧ t ≤ i.r then (c • x) t else 0) = c • (if i.l ≤ t ∧ t ≤ i.r then x t else 0)
      split_ifs
      · rfl
      · exact (smul_zero c).symm
    · intro y
      apply Subtype.ext
      funext t
      show (if i.l ≤ t ∧ t ≤ i.r then y.1 t else 0) = y.1 t
      split_ifs with h
      · rfl
      · exact (y.2 t h).symm
  have hF1 : ∀ (i : Node n) (d : ℕ) (U : Submodule R (block R a i)), Frame R d U → Frame R d (U.map (block R a i).subtype) := by
    intro i d U hU
    obtain ⟨P, hP⟩ := hproj i
    obtain ⟨u, q, hqu, hmem⟩ := hU
    refine Exists.intro ((block R a i).subtype.comp u) (Exists.intro (q.comp P) (And.intro ?_ ?_))
    · intro x
      show q (P (u x).1) = x
      rw [hP, hqu]
    · intro y
      constructor
      · intro hy
        obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hy
        obtain ⟨x, hx⟩ := (hmem z).mp hz
        exact ⟨x, congrArg Subtype.val hx⟩
      · rintro ⟨x, rfl⟩
        exact Submodule.mem_map.mpr ⟨u x, (hmem _).mpr ⟨x, rfl⟩, rfl⟩
  have hF2 : ∀ (i : Node n) (d : ℕ) (U : Submodule R (block R a i)), Frame R d (U.map (block R a i).subtype) → Frame R d U := by
    intro i d U hU
    obtain ⟨P, hP⟩ := hproj i
    obtain ⟨u, q, hqu, hmem⟩ := hU
    have hu : ∀ x, ∃ z ∈ U, (z : V R a) = u x := fun x => Submodule.mem_map.mp ((hmem (u x)).mpr ⟨x, rfl⟩)
    refine Exists.intro (P.comp u) (Exists.intro (q.comp (block R a i).subtype) (And.intro ?_ ?_))
    · intro x
      obtain ⟨z, -, hz⟩ := hu x
      show q ((P (u x)).1) = x
      rw [← hz, hP, hz, hqu]
    · intro y
      constructor
      · intro hy
        obtain ⟨x, hx⟩ := (hmem y.1).mp (Submodule.mem_map.mpr ⟨y, hy, rfl⟩)
        refine ⟨x, ?_⟩
        show P (u x) = y
        rw [hx, hP]
      · rintro ⟨x, rfl⟩
        obtain ⟨z, hz, hzx⟩ := hu x
        have e : P (u x) = z := by rw [← hzx, hP]
        show P (u x) ∈ U
        rw [e]
        exact hz
  have hC1 : ∀ U : Diagram R a, QuiverGrass R a U ↔ ArrayLocus R a (ambient R a U) := by
    intro U
    constructor
    · rintro ⟨hfr, harr⟩
      refine And.intro (fun i => hF1 i _ (U i) (hfr i)) (And.intro ?_ (And.intro ?_ ?_))
      · intro i j h y hy
        obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hy
        exact Submodule.mem_map.mpr ⟨arrowMap R a h z, harr i j h z hz, rfl⟩
      · intro i _ y hy t ht
        obtain ⟨z, -, rfl⟩ := Submodule.mem_map.mp hy
        exact z.2 t (fun hc => absurd hc.2 (not_le.mpr ht))
      · intro i _ y hy t ht
        obtain ⟨z, -, rfl⟩ := Submodule.mem_map.mp hy
        exact z.2 t (fun hc => absurd hc.1 (not_le.mpr ht))
    · rintro ⟨hfr, harr, -, -⟩
      refine And.intro (fun i => hF2 i _ (U i) (hfr i)) ?_
      intro i j h x hx
      have h1 : (x : V R a) ∈ ambient R a U j := harr i j h (Submodule.mem_map.mpr ⟨x, hx, rfl⟩)
      obtain ⟨z, hz, hzx⟩ := Submodule.mem_map.mp h1
      have e : arrowMap R a h x = z := Subtype.ext hzx.symm
      rw [e]
      exact hz
  refine ⟨hC1, ?_⟩
  intro W hW
  have hWb : ∀ i, W i ≤ block R a i := by
    have hW2 := hW
    obtain ⟨-, harr, hleft, hright⟩ := hW2
    intro i x hx t ht
    have hn : 0 < n := Fin.pos i.l
    have hlr : i.l.val < i.r.val := Fin.lt_def.mp i.lt
    have hrn : i.r.val < n := i.r.isLt
    by_cases h1 : i.l ≤ t
    · have h2 : i.r < t := lt_of_not_ge (fun h => ht ⟨h1, h⟩)
      have hj : (⟨0, hn⟩ : Fin n) < i.r := Fin.lt_def.mpr (by show 0 < i.r.val; omega)
      exact hleft ⟨⟨0, hn⟩, i.r, hj⟩ rfl x (harr i ⟨⟨0, hn⟩, i.r, hj⟩ (And.intro (Fin.le_def.mpr (Nat.zero_le _)) le_rfl) hx) t h2
    · have h2 : t < i.l := lt_of_not_ge h1
      have hn1 : n - 1 < n := by omega
      have hj : i.l < (⟨n - 1, hn1⟩ : Fin n) := Fin.lt_def.mpr (by show i.l.val < n - 1; omega)
      have hrj : i.r ≤ (⟨n - 1, hn1⟩ : Fin n) := Fin.le_def.mpr (by show i.r.val ≤ n - 1; omega)
      have hend : (⟨n - 1, hn1⟩ : Fin n).val + 1 = n := by show n - 1 + 1 = n; omega
      exact hright ⟨i.l, ⟨n - 1, hn1⟩, hj⟩ hend x (harr i ⟨i.l, ⟨n - 1, hn1⟩, hj⟩ (And.intro le_rfl hrj) hx) t h2
  have hmc : ∀ i, ((W i).comap (block R a i).subtype).map (block R a i).subtype = W i := by
    intro i
    rw [Submodule.map_comap_eq, Submodule.range_subtype]
    exact inf_eq_right.mpr (hWb i)
  have hamb : ambient R a (fun i => (W i).comap (block R a i).subtype) = W := funext hmc
  refine ExistsUnique.intro (fun i => (W i).comap (block R a i).subtype) ⟨?_, hamb⟩ ?_
  · refine (hC1 _).mpr ?_
    rw [hamb]
    exact hW
  · rintro U2 ⟨-, hU2⟩
    funext i
    have e : (U2 i).map (block R a i).subtype = W i := congrFun hU2 i
    rw [← e]
    exact (Submodule.comap_map_eq_of_injective (block R a i).injective_subtype (U2 i)).symm

end OMA.MO489206

theorem OMA.solution : type_of% @OMA.S_mo_489206.main := by
  exact OMA.MO489206.main'
