import OMAStatements.S_mo_161559
import Mathlib

namespace OMA.MO161559

open OMA.S_mo_161559

open OMA.S_mo_161559

open Steel

theorem Iio_iSup_countable {ι : Type} [Countable ι] (f : ι → Ordinal.{0})
    (h : ∀ i, (Set.Iio (f i)).Countable) : (Set.Iio (⨆ i, Order.succ (f i))).Countable := by
  have hs : Set.Iio (⨆ i, Order.succ (f i)) ⊆ ⋃ i, (Set.Iio (f i) ∪ {f i}) := by
    intro x hx
    rw [Set.mem_Iio, Ordinal.lt_iSup_iff] at hx
    obtain ⟨i, hi⟩ := hx
    rw [Order.lt_succ_iff] at hi
    rw [Set.mem_iUnion]
    refine ⟨i, ?_⟩
    rcases hi.lt_or_eq with h1 | h1
    · left; exact h1
    · right; exact h1
  exact (Set.countable_iUnion (fun i => (h i).union (Set.countable_singleton _))).mono hs

theorem rank_countable {r : ℕ → ℕ → Prop} {a : ℕ} (h : Acc r a) : (Set.Iio h.rank).Countable := by
  induction h with
  | intro a h ih =>
    rw [Acc.rank_eq]
    exact Iio_iSup_countable (fun b : {b // r b a} => (h b.1 b.2).rank) (fun b => ih b.1 b.2)

theorem delta_countable (k : ℕ) : (Set.Iio (delta k)).Countable := by
  unfold delta
  exact Iio_iSup_countable (fun i : Codes k × ℕ => position k i.1 i.2) (fun i => rank_countable _)

theorem step_countable (P : Preds) (u : Z) (hu : (u : Set Z).Countable) :
    (step P u : Set Z).Countable := by
  unfold step
  rw [ZFSet.coe_range]
  have h1 : ((insert u u : Z) : Set Z).Countable := by
    have hsub : ((insert u u : Z) : Set Z) ⊆ {u} ∪ (u : Set Z) := by
      intro x hx
      rw [SetLike.mem_coe, ZFSet.mem_insert_iff] at hx
      rcases hx with h | h
      · left; exact h
      · right; exact h
    exact ((Set.countable_singleton u).union hu).mono hsub
  have h2 : Countable ↥(insert u u : Z) := h1.to_subtype
  exact Set.countable_range _

theorem J_countable (E : O → Preds) (a : O) (ha : (Set.Iio a).Countable) :
    (J E a : Set Z).Countable := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    have hc : Countable (Set.Iio a) := ha.to_subtype
    have hs : (J E a : Set Z) ⊆
        ⋃ b : Set.Iio a, ((step (E b.val) (J E b.val) : Z) : Set Z) := by
      intro x hx
      rw [SetLike.mem_coe, J, ZFSet.mem_iUnion] at hx
      obtain ⟨b, hb⟩ := hx
      exact Set.mem_iUnion.mpr ⟨b, hb⟩
    have hall : ∀ b : Set.Iio a, ((step (E b.val) (J E b.val) : Z) : Set Z).Countable := by
      intro b
      apply step_countable
      apply ih b.val b.property
      have hsub : Set.Iio b.val ⊆ Set.Iio a := by
        intro c hc'
        exact lt_trans (Set.mem_Iio.mp hc') (Set.mem_Iio.mp b.property)
      exact ha.mono hsub
    exact (Set.countable_iUnion hall).mono hs

theorem graph_injective : Function.Injective graph := by
  intro x y h
  funext i
  have h1 : ZFSet.pair (Ordinal.toZFSet i) (Ordinal.toZFSet (x i)) ∈ graph y := by
    rw [← h]
    unfold graph
    exact ZFSet.mem_range_self i
  unfold graph at h1
  rw [ZFSet.mem_range] at h1
  obtain ⟨j, hj⟩ := h1
  rw [ZFSet.pair_inj] at hj
  have e1 : (j : Ordinal.{0}) = (i : Ordinal.{0}) := Ordinal.toZFSet_injective hj.1
  have e2 : ((y j : ℕ) : Ordinal.{0}) = ((x i : ℕ) : Ordinal.{0}) := Ordinal.toZFSet_injective hj.2
  have e3 : j = i := by exact_mod_cast e1
  have e4 : y j = x i := by exact_mod_cast e2
  rw [← e4, e3]

theorem project_triv (k : ℕ) : ∀ (b : Bool) (r : List RealCode),
    project (MatrixCode.eq (Term.num 0) (Term.num 0)) [] k b r := by
  induction k with
  | zero =>
    intro b r
    cases b <;> simp [project, MatrixCode.holds]
  | succ k ih =>
    intro b r
    cases b
    · simp only [project]
      exact ⟨fun _ => 0, ih true _⟩
    · simp only [project]
      intro x
      exact ih false _

theorem no_ext (n : ℕ) (E : O → Preds) (bold : Bool) : ¬ extension n E bold := by
  rintro ⟨P, hP⟩
  have hpc : pointclass (n+2) (decide (n % 2 = 1)) bold Set.univ := by
    refine ⟨MatrixCode.eq (Term.num 0) (Term.num 0), [], Or.inr rfl, ?_⟩
    intro x
    exact ⟨fun _ => project_triv _ _ _, fun _ => Set.mem_univ x⟩
  obtain ⟨p, m, r, _, _, hx⟩ := (hP Set.univ).mp hpc
  have hmem : ∀ x : RealCode, graph x ∈ J E (delta (n+2)) :=
    fun x => ((hx x).mp (Set.mem_univ x)).1
  have hu := J_countable E (delta (n+2)) (delta_countable (n+2))
  have hcs : Countable ↥((J E (delta (n+2)) : Z) : Set Z) := hu.to_subtype
  have hc : Countable (ℕ → ℕ) :=
    Function.Injective.countable
      (f := fun x : ℕ → ℕ => (⟨graph x, hmem x⟩ : ↥((J E (delta (n+2)) : Z) : Set Z)))
      (fun x y h => graph_injective (Subtype.ext_iff.mp h))
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → ℕ)
  obtain ⟨k, hk⟩ := hf (fun i => f i i + 1)
  have h2 : f k k = f k k + 1 := congrFun hk k
  omega

theorem main' : 
    ∀ (n : ℕ) (E : Steel.O → Steel.Preds),
    (¬ Steel.extension n E false) ∧ (¬ Steel.extension n E true)
    := by
  intro n E
  exact ⟨no_ext n E false, no_ext n E true⟩

end OMA.MO161559

theorem OMA.solution : type_of% @OMA.S_mo_161559.main := by
  exact OMA.MO161559.main'
