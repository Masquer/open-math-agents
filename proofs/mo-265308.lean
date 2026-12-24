import OMAStatements.S_mo_265308
import Mathlib

namespace OMA.MO265308

open OMA.S_mo_265308

open OMA.S_mo_265308

theorem leavesList_nil {L : Type} : leavesList ([] : List (Child L)) = 0 := rfl

theorem leavesList_cons {L : Type} (c : Child L) (cs : List (Child L)) :
    leavesList (c :: cs) = c.leaves + leavesList cs := rfl

theorem leaves_leaf {L : Type} : (Child.leaf : Child L).leaves = 1 := rfl

theorem leaves_edge {L : Type} (t : L) (ds : List (Child L)) :
    (Child.edge t ds).leaves = leavesList ds := rfl

theorem leavesList_append {L : Type} : ∀ (a b : List (Child L)),
    leavesList (a ++ b) = leavesList a + leavesList b
  | [], b => by rw [List.nil_append, leavesList_nil, Nat.zero_add]
  | c :: a, b => by
    rw [List.cons_append, leavesList_cons, leavesList_cons, leavesList_append a b, Nat.add_assoc]

theorem listRel_leaves {L : Type} (S : EdgeScale L) (b : Bool) {cs₁ cs₂ : List (Child L)}
    (h : ListRel S b cs₁ cs₂) : leavesList cs₁ = leavesList cs₂ := by
  induction h with
  | refl cs => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | append _ _ ih1 ih2 => rw [leavesList_append, leavesList_append, ih1, ih2]
  | edge_congr t _ ih =>
    rw [leavesList_cons, leavesList_cons, leaves_edge, leaves_edge, ih]
  | contract_zero ds => rw [leavesList_cons, leaves_edge, leavesList_nil, Nat.add_zero]
  | elim_unary_leaf t => rfl
  | elim_unary_edge t₁ t₂ ds => rfl
  | prune_stump t _ => rfl

theorem treeRel_leaves {L : Type} (S : EdgeScale L) (b : Bool) {T₁ T₂ : PTree L}
    (h : TreeRel S b T₁ T₂) : T₁.leaves = T₂.leaves := by
  induction h with
  | refl T => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | node_congr h => exact listRel_leaves S b h
  | elim_root_leaf => rfl
  | elim_root_edge t ds =>
    show leavesList [Child.edge t ds] = leavesList ds
    rw [leavesList_cons, leaves_edge, leavesList_nil, Nat.add_zero]

theorem normList_nil {L : Type} (S : EdgeScale L) : normList S ([] : List (Child L)) = [] := rfl

theorem normList_cons {L : Type} (S : EdgeScale L) (c : Child L) (cs : List (Child L)) :
    normList S (c :: cs) = normChild S c ++ normList S cs := rfl

theorem normList_single {L : Type} (S : EdgeScale L) (c : Child L) :
    normList S [c] = normChild S c := by
  rw [normList_cons, normList_nil, List.append_nil]

theorem normChild_leaf {L : Type} (S : EdgeScale L) :
    normChild S (Child.leaf : Child L) = [Child.leaf] := rfl

theorem normList_append {L : Type} (S : EdgeScale L) : ∀ (a b : List (Child L)),
    normList S (a ++ b) = normList S a ++ normList S b
  | [], b => by rw [List.nil_append, normList_nil, List.nil_append]
  | c :: a, b => by
    rw [List.cons_append, normList_cons, normList_cons, normList_append S a b, List.append_assoc]

theorem nc0 {L : Type} (S : EdgeScale L) (t : L) (ds : List (Child L))
    (h : normList S ds = []) : normChild S (.edge t ds) = [] := by
  simp only [normChild, h]

theorem nc1l {L : Type} (S : EdgeScale L) (t : L) (ds : List (Child L))
    (h : normList S ds = [Child.leaf]) : normChild S (.edge t ds) = [Child.leaf] := by
  simp only [normChild, h]

theorem nc1e {L : Type} (S : EdgeScale L) (t : L) (ds : List (Child L)) (t₂ : L)
    (es : List (Child L)) (h : normList S ds = [Child.edge t₂ es]) :
    normChild S (.edge t ds) = [Child.edge (S.max t t₂) es] := by
  simp only [normChild, h]

theorem nc2z {L : Type} (S : EdgeScale L) (t : L) (ds : List (Child L)) (d₁ d₂ : Child L)
    (r : List (Child L)) (h : normList S ds = d₁ :: d₂ :: r) (ht : t = S.zero) :
    normChild S (.edge t ds) = d₁ :: d₂ :: r := by
  simp only [normChild, h]
  split
  · rfl
  · rename_i hne _
    exact absurd ht hne

theorem nc2n {L : Type} (S : EdgeScale L) (t : L) (ds : List (Child L)) (d₁ d₂ : Child L)
    (r : List (Child L)) (h : normList S ds = d₁ :: d₂ :: r) (ht : t ≠ S.zero) :
    normChild S (.edge t ds) = [Child.edge t (d₁ :: d₂ :: r)] := by
  simp only [normChild, h]
  split
  · rename_i he _
    exact absurd he ht
  · rfl

theorem normChild_congr {L : Type} (S : EdgeScale L) (t : L) (ds₁ ds₂ : List (Child L))
    (h : normList S ds₁ = normList S ds₂) :
    normChild S (.edge t ds₁) = normChild S (.edge t ds₂) := by
  simp only [normChild, h]

theorem nz0 {L : Type} (S : EdgeScale L) (cs : List (Child L)) (h : normList S cs = []) :
    normalize S (.node cs) = .node [] := by
  simp only [OMA.S_mo_265308.normalize, h]

theorem nz1l {L : Type} (S : EdgeScale L) (cs : List (Child L))
    (h : normList S cs = [Child.leaf]) : normalize S (.node cs) = .leaf := by
  simp only [OMA.S_mo_265308.normalize, h]

theorem nz1e {L : Type} (S : EdgeScale L) (cs : List (Child L)) (t : L) (es : List (Child L))
    (h : normList S cs = [Child.edge t es]) : normalize S (.node cs) = .node es := by
  simp only [OMA.S_mo_265308.normalize, h]

theorem nz2 {L : Type} (S : EdgeScale L) (cs : List (Child L)) (c₁ c₂ : Child L)
    (r : List (Child L)) (h : normList S cs = c₁ :: c₂ :: r) :
    normalize S (.node cs) = .node (c₁ :: c₂ :: r) := by
  simp only [OMA.S_mo_265308.normalize, h]

theorem normalize_node_congr {L : Type} (S : EdgeScale L) (cs₁ cs₂ : List (Child L))
    (h : normList S cs₁ = normList S cs₂) :
    normalize S (.node cs₁) = normalize S (.node cs₂) := by
  simp only [OMA.S_mo_265308.normalize, h]

mutual
theorem rel_normChild {L : Type} (S : EdgeScale L) :
    ∀ c : Child L, ListRel S true [c] (normChild S c)
  | .leaf => ListRel.refl _
  | .edge t ds => by
    have ih := rel_normList S ds
    have h1 : ListRel S true [Child.edge t ds] [Child.edge t (normList S ds)] :=
      ListRel.edge_congr t ih
    rcases hn : normList S ds with _ | ⟨d, _ | ⟨d₂, r⟩⟩
    · rw [nc0 S t ds hn]
      rw [hn] at h1
      exact ListRel.trans h1 (ListRel.prune_stump t rfl)
    · cases d with
      | leaf =>
        rw [nc1l S t ds hn]
        rw [hn] at h1
        exact ListRel.trans h1 (ListRel.elim_unary_leaf t)
      | edge t₂ es =>
        rw [nc1e S t ds t₂ es hn]
        rw [hn] at h1
        exact ListRel.trans h1 (ListRel.elim_unary_edge t t₂ es)
    · by_cases ht : t = S.zero
      · rw [nc2z S t ds _ _ _ hn ht]
        rw [hn] at h1
        have h2 : ListRel S true [Child.edge t (d :: d₂ :: r)] (d :: d₂ :: r) := by
          rw [ht]
          exact ListRel.contract_zero _
        exact ListRel.trans h1 h2
      · rw [nc2n S t ds _ _ _ hn ht]
        rw [hn] at h1
        exact h1
theorem rel_normList {L : Type} (S : EdgeScale L) :
    ∀ cs : List (Child L), ListRel S true cs (normList S cs)
  | [] => ListRel.refl _
  | c :: cs => ListRel.append (rel_normChild S c) (rel_normList S cs)
end

theorem norm_contract {L : Type} (S : EdgeScale L) (ds : List (Child L)) :
    normChild S (.edge S.zero ds) = normList S ds := by
  rcases hn : normList S ds with _ | ⟨d, _ | ⟨d₂, r⟩⟩
  · exact nc0 S _ ds hn
  · cases d with
    | leaf => exact nc1l S _ ds hn
    | edge t₂ es => rw [nc1e S _ ds t₂ es hn, S.max_zero_left]
  · exact nc2z S _ ds _ _ _ hn rfl

theorem norm_unary {L : Type} (S : EdgeScale L) (t₁ t₂ : L) (ds : List (Child L)) :
    normChild S (.edge t₁ [Child.edge t₂ ds]) = normChild S (.edge (S.max t₁ t₂) ds) := by
  rcases hn : normList S ds with _ | ⟨d, _ | ⟨d₂, r⟩⟩
  · have h2 : normList S [Child.edge t₂ ds] = [] := by rw [normList_single, nc0 S t₂ ds hn]
    rw [nc0 S t₁ _ h2, nc0 S _ ds hn]
  · cases d with
    | leaf =>
      have h2 : normList S [Child.edge t₂ ds] = [Child.leaf] := by
        rw [normList_single, nc1l S t₂ ds hn]
      rw [nc1l S t₁ _ h2, nc1l S _ ds hn]
    | edge t₃ es =>
      have h2 : normList S [Child.edge t₂ ds] = [Child.edge (S.max t₂ t₃) es] := by
        rw [normList_single, nc1e S t₂ ds t₃ es hn]
      rw [nc1e S t₁ _ _ _ h2, nc1e S _ ds t₃ es hn, S.max_assoc]
  · by_cases ht₂ : t₂ = S.zero
    · have h2 : normList S [Child.edge t₂ ds] = d :: d₂ :: r := by
        rw [normList_single, nc2z S t₂ ds _ _ _ hn ht₂]
      by_cases ht₁ : t₁ = S.zero
      · have hm : S.max t₁ t₂ = S.zero := by rw [ht₁, ht₂, S.max_zero_left]
        rw [nc2z S t₁ _ _ _ _ h2 ht₁, nc2z S _ ds _ _ _ hn hm]
      · have hm : S.max t₁ t₂ = t₁ := by rw [ht₂, S.max_zero_right]
        rw [nc2n S t₁ _ _ _ _ h2 ht₁, hm, nc2n S _ ds _ _ _ hn ht₁]
    · have h2 : normList S [Child.edge t₂ ds] = [Child.edge t₂ (d :: d₂ :: r)] := by
        rw [normList_single, nc2n S t₂ ds _ _ _ hn ht₂]
      have hm : S.max t₁ t₂ ≠ S.zero := fun h0 => ht₂ (S.max_eq_zero t₁ t₂ h0).2
      rw [nc1e S t₁ _ _ _ h2, nc2n S _ ds _ _ _ hn hm]

theorem normList_congr {L : Type} (S : EdgeScale L) {cs₁ cs₂ : List (Child L)}
    (h : ListRel S true cs₁ cs₂) : normList S cs₁ = normList S cs₂ := by
  induction h with
  | refl cs => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | append _ _ ih1 ih2 => rw [normList_append, normList_append, ih1, ih2]
  | edge_congr t _ ih =>
    rw [normList_single, normList_single]
    exact normChild_congr S t _ _ ih
  | contract_zero ds =>
    rw [normList_single]
    exact norm_contract S ds
  | elim_unary_leaf t =>
    rw [normList_single, normList_single, normChild_leaf]
    exact nc1l S t _ (by rw [normList_single, normChild_leaf])
  | elim_unary_edge t₁ t₂ ds =>
    rw [normList_single, normList_single]
    exact norm_unary S t₁ t₂ ds
  | prune_stump t _ =>
    rw [normList_single, normList_nil]
    exact nc0 S t _ (normList_nil S)

theorem norm_root_edge {L : Type} (S : EdgeScale L) (t : L) (ds : List (Child L)) :
    normalize S (.node [Child.edge t ds]) = normalize S (.node ds) := by
  rcases hn : normList S ds with _ | ⟨d, _ | ⟨d₂, r⟩⟩
  · have h2 : normList S [Child.edge t ds] = [] := by rw [normList_single, nc0 S t ds hn]
    rw [nz0 S _ h2, nz0 S ds hn]
  · cases d with
    | leaf =>
      have h2 : normList S [Child.edge t ds] = [Child.leaf] := by
        rw [normList_single, nc1l S t ds hn]
      rw [nz1l S _ h2, nz1l S ds hn]
    | edge t₃ es =>
      have h2 : normList S [Child.edge t ds] = [Child.edge (S.max t t₃) es] := by
        rw [normList_single, nc1e S t ds t₃ es hn]
      rw [nz1e S _ _ _ h2, nz1e S ds _ _ hn]
  · by_cases ht : t = S.zero
    · have h2 : normList S [Child.edge t ds] = d :: d₂ :: r := by
        rw [normList_single, nc2z S t ds _ _ _ hn ht]
      rw [nz2 S _ _ _ _ h2, nz2 S ds _ _ _ hn]
    · have h2 : normList S [Child.edge t ds] = [Child.edge t (d :: d₂ :: r)] := by
        rw [normList_single, nc2n S t ds _ _ _ hn ht]
      rw [nz1e S _ _ _ h2, nz2 S ds _ _ _ hn]

theorem normalize_congr {L : Type} (S : EdgeScale L) {T₁ T₂ : PTree L}
    (h : TreeRel S true T₁ T₂) : normalize S T₁ = normalize S T₂ := by
  induction h with
  | refl T => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | node_congr h => exact normalize_node_congr S _ _ (normList_congr S h)
  | elim_root_leaf =>
    exact nz1l S _ (by rw [normList_single, normChild_leaf])
  | elim_root_edge t ds => exact norm_root_edge S t ds

theorem rel_normalize {L : Type} (S : EdgeScale L) (T : PTree L) :
    TreeRel S true T (normalize S T) := by
  cases T with
  | leaf => exact TreeRel.refl _
  | node cs =>
    have h : TreeRel S true (.node cs) (.node (normList S cs)) :=
      TreeRel.node_congr (rel_normList S cs)
    rcases hn : normList S cs with _ | ⟨d, _ | ⟨d₂, r⟩⟩
    · rw [nz0 S cs hn]
      rw [hn] at h
      exact h
    · cases d with
      | leaf =>
        rw [nz1l S cs hn]
        rw [hn] at h
        exact TreeRel.trans h TreeRel.elim_root_leaf
      | edge t es =>
        rw [nz1e S cs t es hn]
        rw [hn] at h
        exact TreeRel.trans h (TreeRel.elim_root_edge t es)
    · rw [nz2 S cs _ _ _ hn]
      rw [hn] at h
      exact h

theorem red_append {L : Type} (S : EdgeScale L) : ∀ (a b : List (Child L)),
    IsReducedList S a → IsReducedList S b → IsReducedList S (a ++ b)
  | [], _, _, hb => hb
  | c :: a, b, ha, hb => by
    have ha' : IsReducedChild S c ∧ IsReducedList S a := ha
    show IsReducedChild S c ∧ IsReducedList S (a ++ b)
    exact ⟨ha'.1, red_append S a b ha'.2 hb⟩

mutual
theorem red_normChild {L : Type} (S : EdgeScale L) :
    ∀ c : Child L, IsReducedList S (normChild S c)
  | .leaf => by
    show IsReducedChild S (Child.leaf : Child L) ∧ IsReducedList S []
    exact ⟨trivial, trivial⟩
  | .edge t ds => by
    have ih := red_normList S ds
    rcases hn : normList S ds with _ | ⟨d, _ | ⟨d₂, r⟩⟩
    · rw [nc0 S t ds hn]
      trivial
    · rw [hn] at ih
      cases d with
      | leaf =>
        rw [nc1l S t ds hn]
        exact ih
      | edge t₂ es =>
        rw [nc1e S t ds t₂ es hn]
        have ih' : (t₂ ≠ S.zero ∧ es.length ≥ 2 ∧ IsReducedList S es) ∧ True := ih
        show (S.max t t₂ ≠ S.zero ∧ es.length ≥ 2 ∧ IsReducedList S es) ∧ True
        exact ⟨⟨fun h0 => ih'.1.1 (S.max_eq_zero t t₂ h0).2, ih'.1.2⟩, trivial⟩
    · rw [hn] at ih
      by_cases ht : t = S.zero
      · rw [nc2z S t ds _ _ _ hn ht]
        exact ih
      · rw [nc2n S t ds _ _ _ hn ht]
        show (t ≠ S.zero ∧ (d :: d₂ :: r).length ≥ 2 ∧ IsReducedList S (d :: d₂ :: r)) ∧ True
        exact ⟨⟨ht, Nat.le_add_left 2 r.length, ih⟩, trivial⟩
theorem red_normList {L : Type} (S : EdgeScale L) :
    ∀ cs : List (Child L), IsReducedList S (normList S cs)
  | [] => trivial
  | c :: cs => red_append S _ _ (red_normChild S c) (red_normList S cs)
end

theorem reduced_normalize {L : Type} (S : EdgeScale L) (T : PTree L) :
    IsReduced S (normalize S T) := by
  cases T with
  | leaf => trivial
  | node cs =>
    have ih := red_normList S cs
    rcases hn : normList S cs with _ | ⟨d, _ | ⟨d₂, r⟩⟩
    · rw [nz0 S cs hn]
      trivial
    · rw [hn] at ih
      cases d with
      | leaf =>
        rw [nz1l S cs hn]
        trivial
      | edge t es =>
        rw [nz1e S cs t es hn]
        have ih' : (t ≠ S.zero ∧ es.length ≥ 2 ∧ IsReducedList S es) ∧ True := ih
        cases es with
        | nil => exact absurd ih'.1.2.1 (by simp)
        | cons e es' => exact ⟨ih'.1.2.1, ih'.1.2.2⟩
    · rw [hn] at ih
      rw [nz2 S cs _ _ _ hn]
      exact ⟨Nat.le_add_left 2 r.length, ih⟩

theorem part1 {L : Type} (S : EdgeScale L) (T₁ T₂ : PTree L) :
    TreeRel S true T₁ (normalize S T₁) ∧
    IsReduced S (normalize S T₁) ∧
    (TreeRel S true T₁ T₂ ↔ normalize S T₁ = normalize S T₂) ∧
    (TreeRel S true T₁ T₂ → T₁.leaves = T₂.leaves) := by
  refine ⟨rel_normalize S T₁, reduced_normalize S T₁, ⟨normalize_congr S, fun h => ?_⟩,
    treeRel_leaves S true⟩
  have h1 := rel_normalize S T₁
  rw [h] at h1
  exact TreeRel.trans h1 (TreeRel.symm (rel_normalize S T₂))

theorem leavesList_single_edge {L : Type} (t : L) (ds : List (Child L)) :
    leavesList [Child.edge t ds] = leavesList ds := by
  rw [leavesList_cons, leaves_edge, leavesList_nil, Nat.add_zero]

theorem graftList_cons {L : Type} (S : EdgeScale L) (ds : List (Child L)) (c : Child L)
    (cs : List (Child L)) (i : Nat) :
    graftList S ds (c :: cs) i =
      if i < c.leaves then c.graft S ds i :: cs else c :: graftList S ds cs (i - c.leaves) := rfl

theorem graftList_cons_lt {L : Type} (S : EdgeScale L) (ds : List (Child L)) (c : Child L)
    (cs : List (Child L)) (i : Nat) (h : i < c.leaves) :
    graftList S ds (c :: cs) i = c.graft S ds i :: cs := by
  rw [graftList_cons, if_pos h]

theorem graftList_cons_ge {L : Type} (S : EdgeScale L) (ds : List (Child L)) (c : Child L)
    (cs : List (Child L)) (i : Nat) (h : ¬ i < c.leaves) :
    graftList S ds (c :: cs) i = c :: graftList S ds cs (i - c.leaves) := by
  rw [graftList_cons, if_neg h]

theorem graftList_single_edge {L : Type} (S : EdgeScale L) (ds : List (Child L)) (t : L)
    (cs : List (Child L)) (i : Nat) (h : i < leavesList cs) :
    graftList S ds [Child.edge t cs] i = [Child.edge t (graftList S ds cs i)] :=
  graftList_cons_lt S ds (Child.edge t cs) [] i h

mutual
theorem leaves_graft_child {L : Type} (S : EdgeScale L) (ds : List (Child L)) :
    ∀ (c : Child L) (i : Nat), i < c.leaves →
      (c.graft S ds i).leaves + 1 = c.leaves + leavesList ds
  | .leaf, 0, _ => by
    show leavesList ds + 1 = 1 + leavesList ds
    omega
  | .leaf, k + 1, h => by
    have h' : k + 1 < 1 := h
    omega
  | .edge _ cs, i, h => by
    show leavesList (graftList S ds cs i) + 1 = leavesList cs + leavesList ds
    exact leaves_graft_list S ds cs i h
theorem leaves_graft_list {L : Type} (S : EdgeScale L) (ds : List (Child L)) :
    ∀ (cs : List (Child L)) (i : Nat), i < leavesList cs →
      leavesList (graftList S ds cs i) + 1 = leavesList cs + leavesList ds
  | [], i, h => by
    have h' : i < 0 := h
    omega
  | c :: cs, i, h => by
    rw [leavesList_cons] at h
    by_cases hi : i < c.leaves
    · rw [graftList_cons_lt S ds c cs i hi, leavesList_cons, leavesList_cons]
      have e := leaves_graft_child S ds c i hi
      omega
    · rw [graftList_cons_ge S ds c cs i hi, leavesList_cons, leavesList_cons]
      have e := leaves_graft_list S ds cs (i - c.leaves) (by omega)
      omega
end

theorem graftList_append_lt {L : Type} (S : EdgeScale L) (ds : List (Child L)) :
    ∀ (pre post : List (Child L)) (i : Nat), i < leavesList pre →
      graftList S ds (pre ++ post) i = graftList S ds pre i ++ post
  | [], _, i, h => absurd h (Nat.not_lt_zero i)
  | c :: pre, post, i, h => by
    rw [leavesList_cons] at h
    show graftList S ds (c :: (pre ++ post)) i = graftList S ds (c :: pre) i ++ post
    by_cases hi : i < c.leaves
    · rw [graftList_cons_lt S ds c (pre ++ post) i hi, graftList_cons_lt S ds c pre i hi,
        List.cons_append]
    · rw [graftList_cons_ge S ds c (pre ++ post) i hi, graftList_cons_ge S ds c pre i hi,
        List.cons_append, graftList_append_lt S ds pre post (i - c.leaves) (by omega)]

theorem graftList_append_ge {L : Type} (S : EdgeScale L) (ds : List (Child L)) :
    ∀ (pre post : List (Child L)) (i : Nat), ¬ i < leavesList pre →
      graftList S ds (pre ++ post) i = pre ++ graftList S ds post (i - leavesList pre)
  | [], post, i, _ => by
    show graftList S ds post i = graftList S ds post (i - 0)
    rw [Nat.sub_zero]
  | c :: pre, post, i, h => by
    rw [leavesList_cons] at h
    have hi : ¬ i < c.leaves := by omega
    show graftList S ds (c :: (pre ++ post)) i =
      c :: (pre ++ graftList S ds post (i - leavesList (c :: pre)))
    rw [graftList_cons_ge S ds c (pre ++ post) i hi,
      graftList_append_ge S ds pre post (i - c.leaves) (by omega), leavesList_cons, Nat.sub_sub]

theorem graft_congr_left {L : Type} (S : EdgeScale L) (ds : List (Child L))
    {cs₁ cs₂ : List (Child L)} (h : ListRel S true cs₁ cs₂) :
    ∀ i, i < leavesList cs₁ → ListRel S true (graftList S ds cs₁ i) (graftList S ds cs₂ i) := by
  induction h with
  | refl cs => exact fun _ _ => ListRel.refl _
  | symm h ih =>
    intro i hi
    rw [← listRel_leaves S true h] at hi
    exact ListRel.symm (ih i hi)
  | trans h1 _ ih1 ih2 =>
    intro i hi
    exact ListRel.trans (ih1 i hi) (ih2 i (by rw [← listRel_leaves S true h1]; exact hi))
  | @append pre₁ pre₂ post₁ post₂ h1 h2 ih1 ih2 =>
    intro i hi
    rw [leavesList_append] at hi
    have e1 := listRel_leaves S true h1
    by_cases hlt : i < leavesList pre₁
    · rw [graftList_append_lt S ds pre₁ post₁ i hlt,
        graftList_append_lt S ds pre₂ post₂ i (by rw [← e1]; exact hlt)]
      exact ListRel.append (ih1 i hlt) h2
    · rw [graftList_append_ge S ds pre₁ post₁ i hlt,
        graftList_append_ge S ds pre₂ post₂ i (by rw [← e1]; exact hlt), ← e1]
      exact ListRel.append h1 (ih2 _ (by omega))
  | @edge_congr t ds₁ ds₂ h ih =>
    intro i hi
    rw [leavesList_single_edge] at hi
    rw [graftList_single_edge S ds t ds₁ i hi,
      graftList_single_edge S ds t ds₂ i (by rw [← listRel_leaves S true h]; exact hi)]
    exact ListRel.edge_congr t (ih i hi)
  | contract_zero ds0 =>
    intro i hi
    rw [leavesList_single_edge] at hi
    rw [graftList_single_edge S ds _ ds0 i hi]
    exact ListRel.contract_zero _
  | elim_unary_leaf t =>
    intro i hi
    have hi0 : i = 0 := by
      have h' : i < 1 := hi
      omega
    subst hi0
    show ListRel S true [Child.edge t [Child.edge S.one ds]] [Child.edge S.one ds]
    have h2 := ListRel.elim_unary_edge (S := S) (pruneStumps := true) t S.one ds
    rw [S.max_one_right] at h2
    exact h2
  | elim_unary_edge t₁ t₂ ds0 =>
    intro i hi
    have hi' : i < leavesList ds0 := by
      rw [leavesList_single_edge, leavesList_single_edge] at hi
      exact hi
    rw [graftList_single_edge S ds t₁ [Child.edge t₂ ds0] i
        (by rw [leavesList_single_edge]; exact hi'),
      graftList_single_edge S ds t₂ ds0 i hi',
      graftList_single_edge S ds (S.max t₁ t₂) ds0 i hi']
    exact ListRel.elim_unary_edge t₁ t₂ _
  | prune_stump t _ =>
    intro i hi
    rw [leavesList_single_edge, leavesList_nil] at hi
    exact absurd hi (Nat.not_lt_zero i)

theorem graft_left {L : Type} (S : EdgeScale L) (T₂ : PTree L) {T₁ T₁' : PTree L}
    (h : TreeRel S true T₁ T₁') :
    ∀ i, i < T₁.leaves → TreeRel S true (T₁.graft S i T₂) (T₁'.graft S i T₂) := by
  induction h with
  | refl T => exact fun _ _ => TreeRel.refl _
  | symm h ih =>
    intro i hi
    rw [← treeRel_leaves S true h] at hi
    exact TreeRel.symm (ih i hi)
  | trans h1 _ ih1 ih2 =>
    intro i hi
    exact TreeRel.trans (ih1 i hi) (ih2 i (by rw [← treeRel_leaves S true h1]; exact hi))
  | @node_congr cs₁ cs₂ h =>
    intro i hi
    cases T₂ with
    | leaf => exact TreeRel.node_congr h
    | node ds => exact TreeRel.node_congr (graft_congr_left S ds h i hi)
  | elim_root_leaf =>
    intro i hi
    have hi0 : i = 0 := by
      have h' : i < 1 := hi
      omega
    subst hi0
    cases T₂ with
    | leaf => exact TreeRel.elim_root_leaf
    | node ds => exact TreeRel.elim_root_edge S.one ds
  | elim_root_edge t ds0 =>
    intro i hi
    cases T₂ with
    | leaf => exact TreeRel.elim_root_edge t ds0
    | node ds =>
      have hi' : i < leavesList ds0 := by
        have h' : i < leavesList [Child.edge t ds0] := hi
        rw [leavesList_single_edge] at h'
        exact h'
      show TreeRel S true (PTree.node (graftList S ds [Child.edge t ds0] i))
        (PTree.node (graftList S ds ds0 i))
      rw [graftList_single_edge S ds t ds0 i hi']
      exact TreeRel.elim_root_edge t _

mutual
theorem graft_right_child {L : Type} (S : EdgeScale L) (ds ds' : List (Child L))
    (h : ListRel S true [Child.edge S.one ds] [Child.edge S.one ds']) :
    ∀ (c : Child L) (i : Nat), ListRel S true [c.graft S ds i] [c.graft S ds' i]
  | .leaf, 0 => h
  | .leaf, _ + 1 => ListRel.refl _
  | .edge t cs, i => ListRel.edge_congr t (graft_right_list S ds ds' h cs i)
theorem graft_right_list {L : Type} (S : EdgeScale L) (ds ds' : List (Child L))
    (h : ListRel S true [Child.edge S.one ds] [Child.edge S.one ds']) :
    ∀ (cs : List (Child L)) (i : Nat),
      ListRel S true (graftList S ds cs i) (graftList S ds' cs i)
  | [], _ => ListRel.refl _
  | c :: cs, i => by
    by_cases hi : i < c.leaves
    · rw [graftList_cons_lt S ds c cs i hi, graftList_cons_lt S ds' c cs i hi]
      exact ListRel.append (graft_right_child S ds ds' h c i) (ListRel.refl cs)
    · rw [graftList_cons_ge S ds c cs i hi, graftList_cons_ge S ds' c cs i hi]
      exact ListRel.append (ListRel.refl [c]) (graft_right_list S ds ds' h cs (i - c.leaves))
end

mutual
theorem graft_leaf_child {L : Type} (S : EdgeScale L) :
    ∀ (c : Child L) (i : Nat), ListRel S true [c.graft S [Child.leaf] i] [c]
  | .leaf, 0 => ListRel.elim_unary_leaf S.one
  | .leaf, _ + 1 => ListRel.refl _
  | .edge t cs, i => ListRel.edge_congr t (graft_leaf_list S cs i)
theorem graft_leaf_list {L : Type} (S : EdgeScale L) :
    ∀ (cs : List (Child L)) (i : Nat), ListRel S true (graftList S [Child.leaf] cs i) cs
  | [], _ => ListRel.refl _
  | c :: cs, i => by
    by_cases hi : i < c.leaves
    · rw [graftList_cons_lt S [Child.leaf] c cs i hi]
      exact ListRel.append (graft_leaf_child S c i) (ListRel.refl cs)
    · rw [graftList_cons_ge S [Child.leaf] c cs i hi]
      exact ListRel.append (ListRel.refl [c]) (graft_leaf_list S cs (i - c.leaves))
end

theorem graft_right {L : Type} (S : EdgeScale L) (cs : List (Child L)) (i : Nat)
    {T₂ T₂' : PTree L} (h : TreeRel S true T₂ T₂') :
    TreeRel S true ((PTree.node cs).graft S i T₂) ((PTree.node cs).graft S i T₂') := by
  induction h with
  | refl T => exact TreeRel.refl _
  | symm _ ih => exact TreeRel.symm ih
  | trans _ _ ih1 ih2 => exact TreeRel.trans ih1 ih2
  | node_congr h =>
    exact TreeRel.node_congr (graft_right_list S _ _ (ListRel.edge_congr S.one h) cs i)
  | elim_root_leaf => exact TreeRel.node_congr (graft_leaf_list S cs i)
  | elim_root_edge t ds0 =>
    have h2 := ListRel.elim_unary_edge (S := S) (pruneStumps := true) S.one t ds0
    rw [S.max_one_left] at h2
    exact TreeRel.node_congr (graft_right_list S _ _ h2 cs i)

theorem part2a {L : Type} (S : EdgeScale L) (T₁ T₁' T₂ T₂' : PTree L) (i : Nat)
    (hi : i < T₁.leaves) (h1 : TreeRel S true T₁ T₁') (h2 : TreeRel S true T₂ T₂') :
    TreeRel S true (T₁.graft S i T₂) (T₁'.graft S i T₂') := by
  refine TreeRel.trans (graft_left S T₂ h1 i hi) ?_
  cases T₁' with
  | leaf =>
    cases i with
    | zero => exact h2
    | succ k => exact TreeRel.refl _
  | node cs => exact graft_right S cs i h2

theorem graft_leaf_right {L : Type} (S : EdgeScale L) (T : PTree L) (i : Nat) :
    T.graft S i .leaf = T := by
  cases T with
  | leaf => cases i <;> rfl
  | node cs => rfl

mutual
theorem assoc_child {L : Type} (S : EdgeScale L) (ds es : List (Child L)) (j : Nat)
    (hj : j < leavesList ds) :
    ∀ (c : Child L) (i : Nat), i < c.leaves →
      (c.graft S ds i).graft S es (i + j) = c.graft S (graftList S es ds j) i
  | .leaf, 0, _ =>
    congrArg (fun n => (Child.edge S.one ds).graft S es n) (Nat.zero_add j)
  | .leaf, k + 1, h => by
    have h' : k + 1 < 1 := h
    omega
  | .edge t cs, i, h => by
    show Child.edge t (graftList S es (graftList S ds cs i) (i + j)) =
      Child.edge t (graftList S (graftList S es ds j) cs i)
    rw [assoc_list S ds es j hj cs i h]
theorem assoc_list {L : Type} (S : EdgeScale L) (ds es : List (Child L)) (j : Nat)
    (hj : j < leavesList ds) :
    ∀ (cs : List (Child L)) (i : Nat), i < leavesList cs →
      graftList S es (graftList S ds cs i) (i + j) = graftList S (graftList S es ds j) cs i
  | [], i, h => by
    have h' : i < 0 := h
    omega
  | c :: cs, i, h => by
    rw [leavesList_cons] at h
    by_cases hi : i < c.leaves
    · have e := leaves_graft_child S ds c i hi
      rw [graftList_cons_lt S ds c cs i hi, graftList_cons_lt S (graftList S es ds j) c cs i hi,
        graftList_cons_lt S es (c.graft S ds i) cs (i + j) (by omega),
        assoc_child S ds es j hj c i hi]
    · have e : i + j - c.leaves = (i - c.leaves) + j := by omega
      rw [graftList_cons_ge S ds c cs i hi, graftList_cons_ge S (graftList S es ds j) c cs i hi,
        graftList_cons_ge S es c (graftList S ds cs (i - c.leaves)) (i + j) (by omega),
        e, assoc_list S ds es j hj cs (i - c.leaves) (by omega)]
end

mutual
theorem par_child {L : Type} (S : EdgeScale L) (ds es : List (Child L)) :
    ∀ (c : Child L) (i j : Nat), i < j → j < c.leaves →
      (c.graft S ds i).graft S es (j + leavesList ds - 1) = (c.graft S es j).graft S ds i
  | .leaf, i, j, hij, h => by
    have h' : j < 1 := h
    omega
  | .edge t cs, i, j, hij, h => by
    show Child.edge t (graftList S es (graftList S ds cs i) (j + leavesList ds - 1)) =
      Child.edge t (graftList S ds (graftList S es cs j) i)
    rw [par_list S ds es cs i j hij h]
theorem par_list {L : Type} (S : EdgeScale L) (ds es : List (Child L)) :
    ∀ (cs : List (Child L)) (i j : Nat), i < j → j < leavesList cs →
      graftList S es (graftList S ds cs i) (j + leavesList ds - 1) =
        graftList S ds (graftList S es cs j) i
  | [], _, j, _, h => by
    have h' : j < 0 := h
    omega
  | c :: cs, i, j, hij, h => by
    rw [leavesList_cons] at h
    by_cases hj : j < c.leaves
    · have hi : i < c.leaves := by omega
      have e1 := leaves_graft_child S ds c i hi
      have e2 := leaves_graft_child S es c j hj
      rw [graftList_cons_lt S ds c cs i hi, graftList_cons_lt S es c cs j hj,
        graftList_cons_lt S es (c.graft S ds i) cs (j + leavesList ds - 1) (by omega),
        graftList_cons_lt S ds (c.graft S es j) cs i (by omega),
        par_child S ds es c i j hij hj]
    · by_cases hi : i < c.leaves
      · have e1 := leaves_graft_child S ds c i hi
        have e : j + leavesList ds - 1 - (c.graft S ds i).leaves = j - c.leaves := by omega
        rw [graftList_cons_lt S ds c cs i hi, graftList_cons_ge S es c cs j hj,
          graftList_cons_ge S es (c.graft S ds i) cs (j + leavesList ds - 1) (by omega),
          graftList_cons_lt S ds c (graftList S es cs (j - c.leaves)) i hi, e]
      · have e : j + leavesList ds - 1 - c.leaves = (j - c.leaves) + leavesList ds - 1 := by
          omega
        rw [graftList_cons_ge S ds c cs i hi, graftList_cons_ge S es c cs j hj,
          graftList_cons_ge S es c (graftList S ds cs (i - c.leaves)) (j + leavesList ds - 1)
            (by omega),
          graftList_cons_ge S ds c (graftList S es cs (j - c.leaves)) i hi, e,
          par_list S ds es cs (i - c.leaves) (j - c.leaves) (by omega) (by omega)]
end

theorem part2d {L : Type} (S : EdgeScale L) (T₁ T₂ T₃ : PTree L) (i j : Nat)
    (hi : i < T₁.leaves) (hj : j < T₂.leaves) :
    TreeRel S true ((T₁.graft S i T₂).graft S (i + j) T₃) (T₁.graft S i (T₂.graft S j T₃)) := by
  cases T₁ with
  | leaf =>
    have hi0 : i = 0 := by
      have h' : i < 1 := hi
      omega
    subst hi0
    rw [Nat.zero_add]
    exact TreeRel.refl _
  | node cs =>
    cases T₂ with
    | leaf =>
      have hj0 : j = 0 := by
        have h' : j < 1 := hj
        omega
      subst hj0
      exact TreeRel.refl _
    | node ds =>
      cases T₃ with
      | leaf => exact TreeRel.refl _
      | node es =>
        have e := assoc_list S ds es j hj cs i hi
        show TreeRel S true (PTree.node (graftList S es (graftList S ds cs i) (i + j)))
          (PTree.node (graftList S (graftList S es ds j) cs i))
        rw [e]
        exact TreeRel.refl _

theorem part2e {L : Type} (S : EdgeScale L) (T₁ T₂ T₃ : PTree L) (i j : Nat)
    (hij : i < j) (hj : j < T₁.leaves) :
    TreeRel S true ((T₁.graft S i T₂).graft S (j + T₂.leaves - 1) T₃)
      ((T₁.graft S j T₃).graft S i T₂) := by
  cases T₁ with
  | leaf =>
    have h' : j < 1 := hj
    omega
  | node cs =>
    cases T₂ with
    | leaf =>
      have e : j + (PTree.leaf : PTree L).leaves - 1 = j := Nat.add_sub_cancel j 1
      rw [graft_leaf_right S ((PTree.node cs).graft S j T₃) i, e]
      exact TreeRel.refl _
    | node ds =>
      cases T₃ with
      | leaf => exact TreeRel.refl _
      | node es =>
        have e := par_list S ds es cs i j hij hj
        show TreeRel S true
          (PTree.node (graftList S es (graftList S ds cs i) (j + leavesList ds - 1)))
          (PTree.node (graftList S ds (graftList S es cs j) i))
        rw [e]
        exact TreeRel.refl _

mutual
theorem norm_zero_child {L : Type} (S : EdgeScale L) :
    ∀ c : Child L, c.leaves = 0 → normChild S c = []
  | .leaf, h => by
    have h' : (1 : Nat) = 0 := h
    omega
  | .edge t ds, h => nc0 S t ds (norm_zero_list S ds h)
theorem norm_zero_list {L : Type} (S : EdgeScale L) :
    ∀ cs : List (Child L), leavesList cs = 0 → normList S cs = []
  | [], _ => rfl
  | c :: cs, h => by
    rw [leavesList_cons] at h
    have e1 := norm_zero_child S c (by omega)
    have e2 := norm_zero_list S cs (by omega)
    rw [normList_cons, e1, e2, List.nil_append]
end

theorem part2f {L : Type} (S : EdgeScale L) (T : PTree L) (h : T.leaves = 0) :
    TreeRel S true T stump := by
  cases T with
  | leaf =>
    have h' : (1 : Nat) = 0 := h
    omega
  | node cs =>
    have h1 := rel_normalize S (PTree.node cs)
    rw [nz0 S cs (norm_zero_list S cs h)] at h1
    exact h1

theorem part2g {L : Type} (S : EdgeScale L) :
    TreeRel S true ((corolla 2).graft S 0 stump) .leaf ∧
    TreeRel S true ((corolla 2).graft S 1 stump) .leaf := by
  have h0 : ListRel S true ([Child.edge S.one []] ++ [Child.leaf]) ([] ++ [Child.leaf]) :=
    ListRel.append (ListRel.prune_stump S.one rfl) (ListRel.refl _)
  have h1 : ListRel S true ([Child.leaf] ++ [Child.edge S.one []]) ([Child.leaf] ++ []) :=
    ListRel.append (ListRel.refl _) (ListRel.prune_stump S.one rfl)
  exact ⟨TreeRel.trans (TreeRel.node_congr h0) TreeRel.elim_root_leaf,
    TreeRel.trans (TreeRel.node_congr h1) TreeRel.elim_root_leaf⟩

def capf {L : Type} (S : EdgeScale L) (t : L) (n : Nat) : Nat :=
  if n = 0 then (@ite Nat (t = S.zero) (S.decEq t S.zero) 0 1) else n

theorem capf_pos {L : Type} (S : EdgeScale L) (t : L) (n : Nat) (h : n ≠ 0) : capf S t n = n := by
  unfold capf
  rw [if_neg h]

theorem capf_z {L : Type} (S : EdgeScale L) (t : L) (h : t = S.zero) : capf S t 0 = 0 := by
  unfold capf
  rw [if_pos (rfl : (0 : Nat) = 0), if_pos h]

theorem capf_nz {L : Type} (S : EdgeScale L) (t : L) (h : t ≠ S.zero) : capf S t 0 = 1 := by
  unfold capf
  rw [if_pos (rfl : (0 : Nat) = 0), if_neg h]

theorem capf_zero {L : Type} (S : EdgeScale L) (n : Nat) : capf S S.zero n = n := by
  by_cases hn : n = 0
  · subst hn
    exact capf_z S S.zero rfl
  · exact capf_pos S S.zero n hn

theorem capf_max {L : Type} (S : EdgeScale L) (t₁ t₂ : L) (n : Nat) :
    capf S t₁ (capf S t₂ n) = capf S (S.max t₁ t₂) n := by
  by_cases hn : n = 0
  · subst hn
    by_cases h2 : t₂ = S.zero
    · rw [capf_z S t₂ h2, h2, S.max_zero_right]
    · rw [capf_nz S t₂ h2, capf_pos S t₁ 1 Nat.one_ne_zero,
        capf_nz S (S.max t₁ t₂) (fun h0 => h2 (S.max_eq_zero t₁ t₂ h0).2)]
  · rw [capf_pos S t₂ n hn, capf_pos S t₁ n hn, capf_pos S (S.max t₁ t₂) n hn]

mutual
def endsChild {L : Type} (S : EdgeScale L) : Child L → Nat
  | .leaf => 1
  | .edge t ds => capf S t (endsList S ds)
def endsList {L : Type} (S : EdgeScale L) : List (Child L) → Nat
  | [] => 0
  | c :: cs => endsChild S c + endsList S cs
end

def endsTree {L : Type} (S : EdgeScale L) : PTree L → Nat
  | .leaf => 0
  | .node cs => endsList S cs - 1

theorem endsList_cons {L : Type} (S : EdgeScale L) (c : Child L) (cs : List (Child L)) :
    endsList S (c :: cs) = endsChild S c + endsList S cs := rfl

theorem endsList_single_edge {L : Type} (S : EdgeScale L) (t : L) (ds : List (Child L)) :
    endsList S [Child.edge t ds] = capf S t (endsList S ds) :=
  Nat.add_zero (capf S t (endsList S ds))

theorem endsList_append {L : Type} (S : EdgeScale L) : ∀ (a b : List (Child L)),
    endsList S (a ++ b) = endsList S a + endsList S b
  | [], b => (Nat.zero_add (endsList S b)).symm
  | c :: a, b => by
    show endsList S (c :: (a ++ b)) = endsList S (c :: a) + endsList S b
    rw [endsList_cons, endsList_cons, endsList_append S a b, Nat.add_assoc]

theorem ends_listRel {L : Type} (S : EdgeScale L) {cs₁ cs₂ : List (Child L)}
    (h : ListRel S false cs₁ cs₂) : endsList S cs₁ = endsList S cs₂ := by
  induction h with
  | refl cs => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | append _ _ ih1 ih2 => rw [endsList_append, endsList_append, ih1, ih2]
  | edge_congr t _ ih => rw [endsList_single_edge, endsList_single_edge, ih]
  | contract_zero ds =>
    rw [endsList_single_edge]
    exact capf_zero S (endsList S ds)
  | elim_unary_leaf t =>
    rw [endsList_single_edge]
    exact capf_pos S t _ Nat.one_ne_zero
  | elim_unary_edge t₁ t₂ ds =>
    rw [endsList_single_edge, endsList_single_edge, endsList_single_edge]
    exact capf_max S t₁ t₂ _
  | prune_stump t h => exact Bool.noConfusion h

theorem ends_treeRel {L : Type} (S : EdgeScale L) {T₁ T₂ : PTree L}
    (h : TreeRel S false T₁ T₂) : endsTree S T₁ = endsTree S T₂ := by
  induction h with
  | refl T => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | node_congr h =>
    show endsList S _ - 1 = endsList S _ - 1
    rw [ends_listRel S h]
  | elim_root_leaf => rfl
  | elim_root_edge t ds =>
    show endsList S [Child.edge t ds] - 1 = endsList S ds - 1
    rw [endsList_single_edge]
    by_cases hn : endsList S ds = 0
    · by_cases ht : t = S.zero
      · have e := capf_z S t ht
        rw [hn]
        omega
      · have e := capf_nz S t ht
        rw [hn]
        omega
    · rw [capf_pos S t _ hn]

theorem part3 {L : Type} (S : EdgeScale L) :
    ¬ TreeRel S false ((corolla 2).graft S 0 stump) .leaf ∧
    ¬ TreeRel S false ((corolla 2).graft S 1 stump) .leaf := by
  have hne : S.one ≠ S.zero := fun h => S.zero_ne_one h.symm
  have c1 : capf S S.one 0 = 1 := capf_nz S S.one hne
  have e3 : endsTree S (PTree.leaf : PTree L) = 0 := rfl
  constructor
  · intro h
    have e := ends_treeRel S h
    have e2 : endsTree S ((corolla 2).graft S 0 stump) = capf S S.one 0 + (1 + 0) - 1 := rfl
    omega
  · intro h
    have e := ends_treeRel S h
    have e2 : endsTree S ((corolla 2).graft S 1 stump) = 1 + (capf S S.one 0 + 0) - 1 := rfl
    omega

mutual
theorem red_leaves_child {L : Type} (S : EdgeScale L) :
    ∀ c : Child L, IsReducedChild S c → 1 ≤ c.leaves
  | .leaf, _ => Nat.le_refl 1
  | .edge t ds, h => by
    have h' : t ≠ S.zero ∧ ds.length ≥ 2 ∧ IsReducedList S ds := h
    have h1 := red_leaves_list S ds h'.2.2
    have h2 := h'.2.1
    show 1 ≤ leavesList ds
    omega
theorem red_leaves_list {L : Type} (S : EdgeScale L) :
    ∀ cs : List (Child L), IsReducedList S cs → cs.length ≤ leavesList cs
  | [], _ => Nat.le_refl 0
  | c :: cs, h => by
    have h' : IsReducedChild S c ∧ IsReducedList S cs := h
    have h1 := red_leaves_child S c h'.1
    have h2 := red_leaves_list S cs h'.2
    rw [leavesList_cons, List.length_cons]
    omega
end

theorem red_child_one {L : Type} (S : EdgeScale L) (c : Child L) (h : IsReducedChild S c)
    (h1 : c.leaves = 1) : c = Child.leaf := by
  cases c with
  | leaf => rfl
  | edge t ds =>
    have h' : t ≠ S.zero ∧ ds.length ≥ 2 ∧ IsReducedList S ds := h
    have h2 := red_leaves_list S ds h'.2.2
    have h3 : leavesList ds = 1 := h1
    have h4 := h'.2.1
    omega

theorem part4a {L : Type} (S : EdgeScale L) (T : PTree L) (h : T.leaves = 1) :
    TreeRel S true T .leaf := by
  have h1 := rel_normalize S T
  have h2 := reduced_normalize S T
  have h3 := treeRel_leaves S true h1
  rw [h] at h3
  generalize normalize S T = T' at h1 h2 h3
  cases T' with
  | leaf => exact h1
  | node cs =>
    cases cs with
    | nil =>
      have h4 : (1 : Nat) = 0 := h3
      omega
    | cons c cs' =>
      have h2' : (c :: cs').length ≥ 2 ∧ IsReducedList S (c :: cs') := h2
      have h5 := red_leaves_list S (c :: cs') h2'.2
      have h6 := h2'.1
      have h7 : 1 = leavesList (c :: cs') := h3
      omega

theorem part4b {L : Type} (S : EdgeScale L) (T : PTree L) (h : T.leaves = 2) :
    TreeRel S true T (corolla 2) := by
  have h1 := rel_normalize S T
  have h2 := reduced_normalize S T
  have h3 := treeRel_leaves S true h1
  rw [h] at h3
  generalize normalize S T = T' at h1 h2 h3
  cases T' with
  | leaf =>
    have h4 : (2 : Nat) = 1 := h3
    omega
  | node cs =>
    cases cs with
    | nil =>
      have h4 : (2 : Nat) = 0 := h3
      omega
    | cons c cs' =>
      have h2' : (c :: cs').length ≥ 2 ∧ IsReducedList S (c :: cs') := h2
      cases cs' with
      | nil =>
        have h6 : (2 : Nat) ≤ 1 := h2'.1
        omega
      | cons c₂ cs'' =>
        have hr : IsReducedChild S c ∧ IsReducedChild S c₂ ∧ IsReducedList S cs'' := h2'.2
        have a1 := red_leaves_child S c hr.1
        have a2 := red_leaves_child S c₂ hr.2.1
        have a3 := red_leaves_list S cs'' hr.2.2
        have h7 : 2 = c.leaves + (c₂.leaves + leavesList cs'') := h3
        have hc : c = Child.leaf := red_child_one S c hr.1 (by omega)
        have hc₂ : c₂ = Child.leaf := red_child_one S c₂ hr.2.1 (by omega)
        have hl : cs''.length = 0 := by omega
        cases cs'' with
        | nil =>
          subst hc
          subst hc₂
          exact h1
        | cons c₃ cs3 => exact absurd hl (Nat.succ_ne_zero _)

theorem part4c {L : Type} (S : EdgeScale L) :
    TreeRel S true (leftAssoc S.zero) (corolla 3) ∧
    TreeRel S true (rightAssoc S.zero) (corolla 3) := by
  have h0 : ListRel S true ([Child.edge S.zero [Child.leaf, Child.leaf]] ++ [Child.leaf])
      ([Child.leaf, Child.leaf] ++ [Child.leaf]) :=
    ListRel.append (ListRel.contract_zero _) (ListRel.refl _)
  have h1 : ListRel S true ([Child.leaf] ++ [Child.edge S.zero [Child.leaf, Child.leaf]])
      ([Child.leaf] ++ [Child.leaf, Child.leaf]) :=
    ListRel.append (ListRel.refl _) (ListRel.contract_zero _)
  exact ⟨TreeRel.node_congr h0, TreeRel.node_congr h1⟩

mutual
theorem norm_red_child {L : Type} (S : EdgeScale L) :
    ∀ c : Child L, IsReducedChild S c → normChild S c = [c]
  | .leaf, _ => rfl
  | .edge t ds, h => by
    have h' : t ≠ S.zero ∧ ds.length ≥ 2 ∧ IsReducedList S ds := h
    have e := norm_red_list S ds h'.2.2
    cases ds with
    | nil =>
      have h2 : (2 : Nat) ≤ 0 := h'.2.1
      omega
    | cons d ds' =>
      cases ds' with
      | nil =>
        have h2 : (2 : Nat) ≤ 1 := h'.2.1
        omega
      | cons d₂ r => exact nc2n S t _ d d₂ r e h'.1
theorem norm_red_list {L : Type} (S : EdgeScale L) :
    ∀ cs : List (Child L), IsReducedList S cs → normList S cs = cs
  | [], _ => rfl
  | c :: cs, h => by
    have h' : IsReducedChild S c ∧ IsReducedList S cs := h
    rw [normList_cons, norm_red_child S c h'.1, norm_red_list S cs h'.2, List.singleton_append]
end

theorem norm_red {L : Type} (S : EdgeScale L) (T : PTree L) (h : IsReduced S T) :
    normalize S T = T := by
  cases T with
  | leaf => rfl
  | node cs =>
    cases cs with
    | nil => rfl
    | cons c cs' =>
      have h' : (c :: cs').length ≥ 2 ∧ IsReducedList S (c :: cs') := h
      have e := norm_red_list S (c :: cs') h'.2
      cases cs' with
      | nil =>
        have h2 : (2 : Nat) ≤ 1 := h'.1
        omega
      | cons c₂ r => exact nz2 S _ c c₂ r e

theorem red_rel_eq {L : Type} (S : EdgeScale L) (T₁ T₂ : PTree L) (h1 : IsReduced S T₁)
    (h2 : IsReduced S T₂) (h : TreeRel S true T₁ T₂) : T₁ = T₂ := by
  have e := normalize_congr S h
  rw [norm_red S T₁ h1, norm_red S T₂ h2] at e
  exact e

theorem red_leafc {L : Type} (S : EdgeScale L) : IsReducedChild S (Child.leaf : Child L) :=
  trivial

theorem red_edge2 {L : Type} (S : EdgeScale L) (t : L) (ht : t ≠ S.zero) (a b : Child L)
    (ha : IsReducedChild S a) (hb : IsReducedChild S b) :
    IsReducedChild S (Child.edge t [a, b]) := by
  show t ≠ S.zero ∧ [a, b].length ≥ 2 ∧ IsReducedChild S a ∧ IsReducedChild S b ∧ True
  exact ⟨ht, Nat.le_refl 2, ha, hb, trivial⟩

theorem red_node2 {L : Type} (S : EdgeScale L) (a b : Child L)
    (ha : IsReducedChild S a) (hb : IsReducedChild S b) : IsReduced S (PTree.node [a, b]) := by
  show [a, b].length ≥ 2 ∧ IsReducedChild S a ∧ IsReducedChild S b ∧ True
  exact ⟨Nat.le_refl 2, ha, hb, trivial⟩

theorem part4d {L : Type} (S : EdgeScale L) :
    ¬ TreeRel S true (leftAssoc S.one) (rightAssoc S.one) := by
  intro h
  have hne : S.one ≠ S.zero := fun h0 => S.zero_ne_one h0.symm
  have l := red_leafc S
  have b := red_edge2 S S.one hne _ _ l l
  have r1 : IsReduced S (leftAssoc S.one) := red_node2 S _ _ b l
  have r2 : IsReduced S (rightAssoc S.one) := red_node2 S _ _ l b
  have e := red_rel_eq S _ _ r1 r2 h
  have e1 := PTree.node.inj e
  have e2 := (List.cons.inj e1).1
  cases e2

theorem part4e {L : Type} (S : EdgeScale L) (t : L) (i : Nat) (hi : i < 3) :
    TreeRel S true ((leftAssoc t).graft S i stump) (corolla 2) ∧
    TreeRel S true ((rightAssoc t).graft S i stump) (corolla 2) := by
  have e0 : leavesList ([] : List (Child L)) = 0 := rfl
  constructor
  · apply part4b
    have e3 : leavesList [Child.edge t [Child.leaf, Child.leaf], (Child.leaf : Child L)] = 3 :=
      rfl
    have e := leaves_graft_list S [] [Child.edge t [Child.leaf, Child.leaf], Child.leaf] i
      (by rw [e3]; exact hi)
    show leavesList (graftList S [] [Child.edge t [Child.leaf, Child.leaf], Child.leaf] i) = 2
    omega
  · apply part4b
    have e3 : leavesList [(Child.leaf : Child L), Child.edge t [Child.leaf, Child.leaf]] = 3 :=
      rfl
    have e := leaves_graft_list S [] [Child.leaf, Child.edge t [Child.leaf, Child.leaf]] i
      (by rw [e3]; exact hi)
    show leavesList (graftList S [] [Child.leaf, Child.edge t [Child.leaf, Child.leaf]] i) = 2
    omega

def pentN {L : Type} (S : EdgeScale L) : Nat → PTree L
  | 0 => .node [.edge S.one [.edge S.one [.leaf, .leaf], .leaf], .leaf]
  | 1 => .node [.edge S.one [.leaf, .edge S.one [.leaf, .leaf]], .leaf]
  | 2 => .node [.edge S.one [.leaf, .leaf], .edge S.one [.leaf, .leaf]]
  | 3 => .node [.leaf, .edge S.one [.edge S.one [.leaf, .leaf], .leaf]]
  | _ => .node [.leaf, .edge S.one [.leaf, .edge S.one [.leaf, .leaf]]]

def code {L : Type} : PTree L → Nat
  | .node [.edge _ [.edge _ _, _], _] => 0
  | .node [.edge _ [.leaf, _], .leaf] => 1
  | .node [.edge _ _, .edge _ _] => 2
  | .node [.leaf, .edge _ [.edge _ _, _]] => 3
  | .node [.leaf, .edge _ [.leaf, _]] => 4
  | _ => 5

theorem pentN_leaves {L : Type} (S : EdgeScale L) : ∀ n, (pentN S n).leaves = 4
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | _ + 4 => rfl

theorem pentN_code {L : Type} (S : EdgeScale L) : ∀ n, n < 5 → code (pentN S n) = n
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | n + 5, h => absurd h (Nat.not_lt.mpr (Nat.le_add_left 5 n))

theorem pentN_red {L : Type} (S : EdgeScale L) (n : Nat) : IsReduced S (pentN S n) := by
  have hne : S.one ≠ S.zero := fun h0 => S.zero_ne_one h0.symm
  have l := red_leafc S
  have b := red_edge2 S S.one hne _ _ l l
  match n with
  | 0 => exact red_node2 S _ _ (red_edge2 S S.one hne _ _ b l) l
  | 1 => exact red_node2 S _ _ (red_edge2 S S.one hne _ _ l b) l
  | 2 => exact red_node2 S _ _ b b
  | 3 => exact red_node2 S _ _ l (red_edge2 S S.one hne _ _ b l)
  | _ + 4 => exact red_node2 S _ _ l (red_edge2 S S.one hne _ _ l b)

theorem part4f {L : Type} (S : EdgeScale L) :
    ∃ v : Fin 5 → PTree L,
      (∀ k, (v k).leaves = 4) ∧ (∀ k₁ k₂, k₁ ≠ k₂ → ¬ TreeRel S true (v k₁) (v k₂)) := by
  refine ⟨fun k => pentN S k.val, fun k => pentN_leaves S k.val, fun k₁ k₂ hne h => ?_⟩
  have e := red_rel_eq S _ _ (pentN_red S k₁.val) (pentN_red S k₂.val) h
  have e2 := congrArg code e
  rw [pentN_code S k₁.val k₁.isLt, pentN_code S k₂.val k₂.isLt] at e2
  exact hne (Fin.ext e2)

theorem part4g {L : Type} (S : EdgeScale L) (t₁ t₂ : L) :
    TreeRel S true
      ((PTree.node [.edge t₁ [.leaf, .edge t₂ [.leaf, .leaf]], .leaf]).graft S 0 stump)
      (leftAssoc (S.max t₁ t₂)) := by
  have h0 : ListRel S true ([Child.edge S.one []] ++ [Child.edge t₂ [Child.leaf, Child.leaf]])
      ([] ++ [Child.edge t₂ [Child.leaf, Child.leaf]]) :=
    ListRel.append (ListRel.prune_stump S.one rfl) (ListRel.refl _)
  have h1 : ListRel S true
      [Child.edge t₁ [Child.edge S.one [], Child.edge t₂ [Child.leaf, Child.leaf]]]
      [Child.edge t₁ [Child.edge t₂ [Child.leaf, Child.leaf]]] :=
    ListRel.edge_congr t₁ h0
  have h2 : ListRel S true [Child.edge t₁ [Child.edge t₂ [Child.leaf, Child.leaf]]]
      [Child.edge (S.max t₁ t₂) [Child.leaf, Child.leaf]] :=
    ListRel.elim_unary_edge t₁ t₂ _
  have h3 : ListRel S true
      ([Child.edge t₁ [Child.edge S.one [], Child.edge t₂ [Child.leaf, Child.leaf]]] ++
        [Child.leaf])
      ([Child.edge (S.max t₁ t₂) [Child.leaf, Child.leaf]] ++ [Child.leaf]) :=
    ListRel.append (ListRel.trans h1 h2) (ListRel.refl _)
  exact TreeRel.node_congr h3

mutual
theorem zs_child {L : Type} (S : EdgeScale L) :
    ∀ c : Child L, ListRel S true [c.zeroScale S] (List.replicate c.leaves Child.leaf)
  | .leaf => ListRel.refl _
  | .edge _ ds => ListRel.trans (ListRel.contract_zero _) (zs_list S ds)
theorem zs_list {L : Type} (S : EdgeScale L) :
    ∀ cs : List (Child L),
      ListRel S true (zeroScaleList S cs) (List.replicate (leavesList cs) Child.leaf)
  | [] => ListRel.refl _
  | c :: cs => by
    rw [leavesList_cons, List.replicate_add]
    exact ListRel.append (zs_child S c) (zs_list S cs)
end

theorem part5a {L : Type} (S : EdgeScale L) (T : PTree L) :
    TreeRel S true (T.zeroScale S) (stdCorolla T.leaves) := by
  cases T with
  | leaf => exact TreeRel.refl _
  | node cs =>
    refine TreeRel.trans (TreeRel.node_congr (zs_list S cs)) ?_
    show TreeRel S true (PTree.node (List.replicate (leavesList cs) Child.leaf))
      (stdCorolla (leavesList cs))
    generalize leavesList cs = n
    match n with
    | 0 => exact TreeRel.refl _
    | 1 => exact TreeRel.elim_root_leaf
    | n + 2 => exact TreeRel.refl _

def scale3 : EdgeScale (Fin 3) where
  zero := 0
  one := 2
  max := fun a b => Max.max a b
  decEq := inferInstance
  zero_ne_one := by decide
  max_zero_left := by decide
  max_zero_right := by decide
  max_one_left := by decide
  max_one_right := by decide
  max_assoc := by decide
  max_eq_zero := by decide

theorem main' : 
    (∀ {L : Type} (S : EdgeScale L) (T₁ T₂ : PTree L),
        TreeRel S true T₁ (normalize S T₁) ∧
        IsReduced S (normalize S T₁) ∧
        (TreeRel S true T₁ T₂ ↔ normalize S T₁ = normalize S T₂) ∧
        (TreeRel S true T₁ T₂ → T₁.leaves = T₂.leaves)) ∧
    (∀ {L : Type} (S : EdgeScale L),
        (∀ (T₁ T₁' T₂ T₂' : PTree L) (i : Nat), i < T₁.leaves →
          TreeRel S true T₁ T₁' → TreeRel S true T₂ T₂' →
          TreeRel S true (T₁.graft S i T₂) (T₁'.graft S i T₂')) ∧
        (∀ T : PTree L, PTree.graft S .leaf 0 T = T) ∧
        (∀ (T : PTree L) (i : Nat), T.graft S i .leaf = T) ∧
        (∀ (T₁ T₂ T₃ : PTree L) (i j : Nat), i < T₁.leaves → j < T₂.leaves →
          TreeRel S true ((T₁.graft S i T₂).graft S (i + j) T₃)
            (T₁.graft S i (T₂.graft S j T₃))) ∧
        (∀ (T₁ T₂ T₃ : PTree L) (i j : Nat), i < j → j < T₁.leaves →
          TreeRel S true ((T₁.graft S i T₂).graft S (j + T₂.leaves - 1) T₃)
            ((T₁.graft S j T₃).graft S i T₂)) ∧
        (∀ T : PTree L, T.leaves = 0 → TreeRel S true T stump) ∧
        TreeRel S true ((corolla 2).graft S 0 stump) .leaf ∧
        TreeRel S true ((corolla 2).graft S 1 stump) .leaf) ∧
    (∀ {L : Type} (S : EdgeScale L),
        ¬ TreeRel S false ((corolla 2).graft S 0 stump) .leaf ∧
        ¬ TreeRel S false ((corolla 2).graft S 1 stump) .leaf) ∧
    (∀ {L : Type} (S : EdgeScale L),
        (∀ T : PTree L, T.leaves = 1 → TreeRel S true T .leaf) ∧
        (∀ T : PTree L, T.leaves = 2 → TreeRel S true T (corolla 2)) ∧
        TreeRel S true (leftAssoc S.zero) (corolla 3) ∧
        TreeRel S true (rightAssoc S.zero) (corolla 3) ∧
        ¬ TreeRel S true (leftAssoc S.one) (rightAssoc S.one) ∧
        (∀ t : L, ∀ i < 3,
          TreeRel S true ((leftAssoc t).graft S i stump) (corolla 2) ∧
          TreeRel S true ((rightAssoc t).graft S i stump) (corolla 2)) ∧
        (∃ v : Fin 5 → PTree L,
          (∀ k, (v k).leaves = 4) ∧
          (∀ k₁ k₂, k₁ ≠ k₂ → ¬ TreeRel S true (v k₁) (v k₂))) ∧
        (∀ t₁ t₂ : L,
          TreeRel S true
            ((PTree.node [.edge t₁ [.leaf, .edge t₂ [.leaf, .leaf]], .leaf]).graft S 0 stump)
            (leftAssoc (S.max t₁ t₂)))) ∧
    ((∀ {L : Type} (S : EdgeScale L) (T : PTree L),
        TreeRel S true (T.zeroScale S) (stdCorolla T.leaves)) ∧
     (∃ (S : EdgeScale (Fin 3)) (mid : Fin 3),
        mid ≠ S.zero ∧ mid ≠ S.one ∧
        S.max S.zero mid = mid ∧ S.max mid S.one = S.one))
    := by
  exact ⟨fun S T₁ T₂ => part1 S T₁ T₂,
    fun S => ⟨part2a S, fun _ => rfl, graft_leaf_right S, part2d S, part2e S, part2f S,
      (part2g S).1, (part2g S).2⟩,
    fun S => part3 S,
    fun S => ⟨part4a S, part4b S, (part4c S).1, (part4c S).2, part4d S,
      fun t i hi => part4e S t i hi, part4f S, part4g S⟩,
    fun S T => part5a S T, scale3, 1, by decide, by decide, by decide, by decide⟩

end OMA.MO265308

theorem OMA.solution : type_of% @OMA.S_mo_265308.main := by
  exact OMA.MO265308.main'
