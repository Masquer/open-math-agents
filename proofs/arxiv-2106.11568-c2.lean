import OMAStatements.S_arxiv_2106_11568_c2
import Mathlib

open OMA.S_arxiv_2106_11568_c2

namespace AsmDppW

abbrev Srt (r : List ℕ) : Prop := r.Pairwise (fun x y => y ≤ x)

theorem G1 {r : List ℕ} (h : Srt r) {i j : ℕ} (hij : i ≤ j) (hj : j < r.length) :
    r.getD j 0 ≤ r.getD i 0 := by
  rcases hij.eq_or_lt with rfl | hlt
  · exact le_rfl
  · rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (hlt.trans hj)]
    exact List.pairwise_iff_getElem.mp h i j _ hj hlt

theorem count_split (r : List ℕ) (k i : ℕ) :
    r.count k = (r.take i).count k + (r.drop i).count k := by
  rw [← List.count_append, List.take_append_drop]

theorem G2 {r : List ℕ} (h : Srt r) {i k : ℕ} (hi : i < r.length) (hk : k < r.getD i 0) :
    r.count k + (i + 1) ≤ r.length := by
  have h0 : (r.take (i+1)).count k = 0 := by
    rw [List.count_eq_zero]
    intro hm
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hm
    rw [List.getElem_take] at he
    have hj' : j < i + 1 := by simp at hj; omega
    have := G1 h (i := j) (j := i) (by omega) hi
    rw [List.getD_eq_getElem r 0 (by omega : j < r.length), he] at this
    omega
  have h1 : (r.drop (i+1)).count k ≤ (r.drop (i+1)).length := List.count_le_length
  rw [count_split r k (i+1), h0]
  simp at h1; omega

theorem G3 {r : List ℕ} (h : Srt r) {i k : ℕ} (hi : i < r.length) (hk : r.getD i 0 < k) :
    r.count k ≤ i := by
  have h0 : (r.drop i).count k = 0 := by
    rw [List.count_eq_zero]
    intro hm
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hm
    rw [List.getElem_drop] at he
    have hj' : i + j < r.length := by simp at hj; omega
    have := G1 h (i := i) (j := i + j) (by omega) hj'
    rw [List.getD_eq_getElem r 0 hj', he] at this
    omega
  have h1 : (r.take i).count k ≤ (r.take i).length := List.count_le_length
  rw [count_split r k i, h0]
  simp at h1; omega

theorem G4 {r : List ℕ} {a b k : ℕ} (hb : b ≤ r.length)
    (h : ∀ p, a ≤ p → p < b → r.getD p 0 = k) : b - a ≤ r.count k := by
  have hs : ((r.drop a).take (b - a)).Sublist r :=
    (List.take_sublist _ _).trans (List.drop_sublist _ _)
  have h1 := hs.count_le k
  have h2 : ((r.drop a).take (b - a)).count k = ((r.drop a).take (b - a)).length := by
    rw [List.count_eq_length]
    intro x hx
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hx
    rw [List.getElem_take, List.getElem_drop] at he
    have hj' : j < b - a := by simp at hj; omega
    have := h (a + j) (by omega) (by omega)
    rw [List.getD_eq_getElem r 0 (by omega : a + j < r.length), he] at this
    exact this.symm
  rw [h2] at h1
  simp at h1; omega

abbrev R0 (r s : List ℕ) : Prop := s.getD 0 0 ≤ r.length

theorem mem_getD {r : List ℕ} {x : ℕ} (hx : x ∈ r) : ∃ i < r.length, r.getD i 0 = x := by
  obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hx
  exact ⟨j, hj, by rw [List.getD_eq_getElem _ _ hj, he]⟩

theorem cut_spec (w : List ℕ) (hw : ∀ x ∈ w, 0 < x) : ∀ p, ∃ r rs, cut p w = r :: rs ∧
    r ++ rs.flatten = w ∧ (∀ i < r.length, p + i < r.getD i 0) ∧ (∀ s ∈ rs, s ≠ []) ∧
    NoSpecial rs ∧ (∀ s ∈ rs.head?, s.getD 0 0 ≤ p + r.length) ∧ rs.IsChain R0 := by
  induction w with
  | nil => intro p; exact ⟨[], [], by simp [cut, NoSpecial]⟩
  | cons x w ih =>
    intro p
    have hx : 0 < x := hw x (by simp)
    have ih := ih (fun y hy => hw y (by simp [hy]))
    by_cases hp : p < x
    · obtain ⟨r, rs, h1, h2, h3, h4, h5, h6, h7⟩ := ih (p+1)
      refine ⟨x :: r, rs, by simp [cut, hp, h1, consFirst], by simp [h2], ?_, h4, h5, ?_, h7⟩
      · intro i hi
        cases i with
        | zero => simpa using hp
        | succ i =>
          have := h3 i (by simpa using hi)
          simp only [List.getD_cons_succ]; omega
      · intro s hs; have := h6 s hs; simp only [List.length_cons]; omega
    · obtain ⟨r, rs, h1, h2, h3, h4, h5, h6, h7⟩ := ih 1
      refine ⟨[], (x :: r) :: rs, by simp [cut, hp, h1, consFirst], by simp [h2], by simp, ?_, ?_, ?_, ?_⟩
      · intro s hs
        rcases List.mem_cons.mp hs with rfl | hs
        · simp
        · exact h4 s hs
      · intro s hs
        rcases List.mem_cons.mp hs with rfl | hs
        · intro i hi
          cases i with
          | zero => simpa using hx
          | succ i =>
            have := h3 i (by simpa using hi)
            simp only [List.getD_cons_succ]; omega
        · exact h5 s hs
      · intro s hs
        simp at hs; subst hs; simp; omega
      · rw [List.isChain_cons]
        refine ⟨?_, h7⟩
        intro s hs; have := h6 s hs; simp only [R0, List.length_cons]; omega

theorem cut_unique (rs : List (List ℕ)) : ∀ (r : List ℕ) (p : ℕ),
    (∀ i < r.length, p + i < r.getD i 0) → (∀ s ∈ rs, s ≠ []) →
    NoSpecial rs → (∀ s ∈ rs.head?, s.getD 0 0 ≤ p + r.length) → rs.IsChain R0 →
    cut p (r ++ rs.flatten) = r :: rs := by
  induction rs with
  | nil =>
    intro r
    induction r with
    | nil => intro p _ _ _ _ _; simp [cut]
    | cons x r ih =>
      intro p h3 h4 h5 h6 h7
      have hp : p < x := by simpa using h3 0 (by simp)
      have := ih (p+1) (fun i hi => by
        have := h3 (i+1) (by simpa using hi)
        simp only [List.getD_cons_succ] at this; omega) h4 h5 (by simp) h7
      simp only [List.cons_append, cut, hp, if_true, this, consFirst]
  | cons s rs IH =>
    intro r
    induction r with
    | nil =>
      intro p h3 h4 h5 h6 h7
      have hs : s ≠ [] := h4 s (by simp)
      obtain ⟨x, s', rfl⟩ := List.exists_cons_of_ne_nil hs
      have hx : ¬ p < x := by have := h6 (x :: s') (by simp); simp at this; omega
      rw [List.isChain_cons] at h7
      have := IH s' 1 (fun i hi => by
        have := h5 (x :: s') (by simp) (i+1) (by simpa using hi)
        simp only [List.getD_cons_succ] at this; omega) (fun t ht => h4 t (by simp [ht]))
        (fun t ht => h5 t (by simp [ht])) (fun t ht => by
          have := h7.1 t ht; simp only [R0, List.length_cons] at this; omega) h7.2
      simp only [List.nil_append, List.flatten_cons, List.cons_append, cut, hx, if_false, this, consFirst]
    | cons x r ih =>
      intro p h3 h4 h5 h6 h7
      have hp : p < x := by simpa using h3 0 (by simp)
      have := ih (p+1) (fun i hi => by
        have := h3 (i+1) (by simpa using hi)
        simp only [List.getD_cons_succ] at this; omega) h4 h5 (fun t ht => by
          have := h6 t ht; simp only [List.length_cons] at this; omega) h7
      simp only [List.cons_append, cut, hp, if_true, this, consFirst]

def toD (w : List ℕ) : List (List ℕ) := if w = [] then [] else cut 0 w

theorem toD_spec (w : List ℕ) (hw : ∀ x ∈ w, 0 < x) :
    (toD w).flatten = w ∧ (∀ r ∈ toD w, r ≠ []) ∧ NoSpecial (toD w) ∧ (toD w).IsChain R0 := by
  unfold toD
  split_ifs with h
  · subst h; simp [NoSpecial]
  obtain ⟨r, rs, h1, h2, h3, h4, h5, h6, h7⟩ := cut_spec w hw 0
  have hr : r ≠ [] := by
    rintro rfl
    cases rs with
    | nil => simp at h2; first | exact h h2 | exact h h2.symm | exact h rfl
    | cons s rs =>
      have a := h6 s (by simp)
      have b := h5 s (by simp) 0 (List.length_pos_iff.mpr (h4 s (by simp)))
      simp only [List.length_nil] at a; omega
  rw [h1]
  refine ⟨by simpa using h2, ?_, ?_, ?_⟩
  · intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact hr
    · exact h4 s hs
  · intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · intro i hi; have := h3 i hi; omega
    · exact h5 s hs
  · rw [List.isChain_cons]
    exact ⟨fun s hs => by have := h6 s hs; simp only [R0]; omega, h7⟩

theorem toD_unique (D : List (List ℕ)) (h1 : ∀ r ∈ D, r ≠ []) (h2 : NoSpecial D)
    (h3 : D.IsChain R0) : toD D.flatten = D := by
  cases D with
  | nil => simp [toD]
  | cons r rs =>
    have hr := h1 r (by simp)
    rw [List.isChain_cons] at h3
    have : (r :: rs).flatten ≠ [] := by simp [hr]
    unfold toD
    rw [if_neg this, List.flatten_cons]
    exact cut_unique rs r 0 (fun i hi => by have := h2 r (by simp) i hi; omega)
      (fun s hs => h1 s (by simp [hs])) (fun s hs => h2 s (by simp [hs]))
      (fun s hs => by have := h3.1 s hs; simp only [R0] at this; omega) h3.2

theorem chain0 {D : List (List ℕ)} (h : IsDPP D) : D.IsChain R0 := h.2.imp fun _ _ h => h.1

theorem IsDPP.tail {r : List ℕ} {D : List (List ℕ)} (h : IsDPP (r :: D)) : IsDPP D :=
  ⟨fun s hs => h.1 s (by simp [hs]), (List.isChain_cons.mp h.2).2⟩

theorem last_ge {r : List ℕ} {D : List (List ℕ)} (hn : NoSpecial D) (hr : r ∈ D) (h : Srt r)
    {i : ℕ} (hi : i < r.length) : r.length ≤ r.getD i 0 := by
  have h1 := hn r hr (r.length - 1) (by omega)
  have h2 := G1 h (i := i) (j := r.length - 1) (by omega) (by omega)
  omega

theorem flat_sorted (D : List (List ℕ)) (h : IsDPP D) (hn : NoSpecial D) : Srt D.flatten := by
  induction D with
  | nil => simp
  | cons r D ih =>
    have ih := ih (IsDPP.tail h) (fun s hs => hn s (by simp [hs]))
    have hr := h.1 r (by simp)
    rw [List.flatten_cons]; unfold Srt; rw [List.pairwise_append]
    refine ⟨hr.2.2.1, ih, ?_⟩
    intro a ha b hb
    obtain ⟨i, hi, rfl⟩ := mem_getD ha
    refine le_trans ?_ (last_ge hn (by simp) hr.2.2.1 hi)
    cases D with
    | nil => simp at hb
    | cons s D =>
      have hs := h.1 s (by simp)
      have hc := (List.isChain_cons.mp h.2).1 s (by simp)
      refine le_trans ?_ hc.1
      obtain ⟨j, hj, rfl⟩ := mem_getD hb
      have := G1 ih (i := 0) (j := j) (by omega) hj
      have hpos := List.length_pos_iff.mpr hs.1
      rwa [List.flatten_cons, List.getD_append _ _ _ _ hpos] at this

theorem counts (D : List (List ℕ)) (h : IsDPP D) (hn : NoSpecial D) (k : ℕ) (hk : 0 < k) :
    D.flatten.count k < k := by
  induction D with
  | nil => simpa using hk
  | cons r D ih =>
    have hn' : NoSpecial D := fun s hs => hn s (by simp [hs])
    have ih := ih (IsDPP.tail h) hn'
    have hr := h.1 r (by simp)
    have hrpos := List.length_pos_iff.mpr hr.1
    rw [List.flatten_cons, List.count_append]
    by_cases hm : k ∈ r
    swap
    · rw [List.count_eq_zero.mpr hm]; omega
    obtain ⟨i, hi, hik⟩ := mem_getD hm
    have hL := last_ge hn (by simp) hr.2.2.1 hi
    rw [hik] at hL
    have hcr : r.count k < k := by
      by_cases h0 : k < r.getD 0 0
      · have := G2 hr.2.2.1 hrpos h0; omega
      · have := hr.2.2.2
        have h3 : r.count k ≤ r.length := List.count_le_length
        omega
    by_cases hm2 : k ∈ D.flatten
    swap
    · rw [List.count_eq_zero.mpr hm2]; omega
    cases D with
    | nil => simp at hm2
    | cons s D =>
      have hs := h.1 s (by simp)
      have hc := (List.isChain_cons.mp h.2).1 s (by simp)
      have hspos := List.length_pos_iff.mpr hs.1
      have hsort := flat_sorted _ (IsDPP.tail h) hn'
      have hks : k ≤ s.getD 0 0 := by
        obtain ⟨j, hj, rfl⟩ := mem_getD hm2
        have := G1 hsort (i := 0) (j := j) (by omega) hj
        rwa [List.flatten_cons, List.getD_append _ _ _ _ hspos] at this
      have hc1 := hc.1
      have hz : D.flatten.count k = 0 := by
        rw [List.count_eq_zero]
        intro hmD
        cases D with
        | nil => simp at hmD
        | cons t D =>
          have ht := h.1 t (by simp)
          have hc' := (List.isChain_cons.mp (IsDPP.tail h).2).1 t (by simp)
          have hsort' := flat_sorted _ (IsDPP.tail (IsDPP.tail h))
            (fun s hs => hn' s (by simp only [List.mem_cons] at hs ⊢; tauto))
          obtain ⟨j, hj, hjk⟩ := mem_getD hmD
          have := G1 hsort' (i := 0) (j := j) (by omega) hj
          rw [List.flatten_cons, List.getD_append _ _ _ _ (List.length_pos_iff.mpr ht.1),
            ← List.flatten_cons, hjk] at this
          have := hc'.1
          have := hs.2.2.2
          omega
      rw [List.flatten_cons, List.count_append, hz]
      have hb : s.count k ≤ s.length := List.count_le_length
      have hb0 : 0 < s.count k := by
        by_contra hb0
        have hz' : s.count k = 0 := by omega
        have : (s :: D).flatten.count k = 0 := by
          rw [List.flatten_cons, List.count_append, hz, hz']
        exact List.count_eq_zero.mp this hm2
      have e : k ≤ s.getD (s.count k - 1) 0 := by
        by_contra hlt
        have := G3 hs.2.2.1 (i := s.count k - 1) (k := k) (by omega) (by omega)
        omega
      have hcc := hc.2 (s.count k - 1) (by omega)
      have hss := hs.2.2.2
      have := G2 hr.2.2.1 (i := s.count k - 1 + 1) (k := k) (by omega) (by omega)
      omega

theorem conv (D : List (List ℕ)) (h1 : ∀ r ∈ D, r ≠ []) (hn : NoSpecial D) (h3 : D.IsChain R0)
    (hs : Srt D.flatten) (hc : ∀ k, 0 < k → D.flatten.count k < k)
    (hp : ∀ x ∈ D.flatten, 0 < x) : IsDPP D := by
  induction D with
  | nil => exact ⟨by simp, by simp⟩
  | cons r D ih =>
    have hs0 := hs
    rw [List.flatten_cons] at hs; unfold Srt at hs; rw [List.pairwise_append] at hs
    rw [List.isChain_cons] at h3
    have ihD := ih (fun s hs => h1 s (by simp [hs])) (fun s hs => hn s (by simp [hs])) h3.2 hs.2.1
      (fun k hk => by
        have := hc k hk; rw [List.flatten_cons, List.count_append] at this; omega)
      (fun x hx => hp x (by rw [List.flatten_cons]; simp only [List.mem_append]; exact Or.inr hx))
    have hr := h1 r (by simp)
    have hrpos := List.length_pos_iff.mpr hr
    have hlen : r.length < r.getD 0 0 := by
      by_contra hlt
      have := G4 (r := r) (a := 0) (b := r.length) (k := r.length) le_rfl (fun p _ hpp => by
        have a := last_ge hn (by simp) hs.1 hpp
        have b := G1 hs.1 (i := 0) (j := p) (by omega) hpp
        omega)
      have h2 := hc r.length hrpos
      rw [List.flatten_cons, List.count_append] at h2
      omega
    refine ⟨?_, ?_⟩
    · intro s hsm
      rcases List.mem_cons.mp hsm with rfl | hsm
      · exact ⟨hr, fun x hx => hp x (by simp [hx]), hs.1, hlen⟩
      · exact ihD.1 s hsm
    · rw [List.isChain_cons]
      refine ⟨?_, ihD.2⟩
      intro s hsh
      have hsR := h3.1 s hsh
      refine ⟨hsR, ?_⟩
      cases D with
      | nil => simp at hsh
      | cons t D =>
      simp at hsh; subst hsh
      have hsD := ihD.1 t (by simp)
      intro p hpl
      by_contra hlt
      simp only [R0] at hsR
      have hl := hsD.2.2.2
      have a := G4 (r := r) (a := p + 1) (b := r.length) (k := r.length) le_rfl (fun q hq hq' => by
        have a := last_ge hn (by simp) hs.1 hq'
        have b := G1 hs.1 (i := p+1) (j := q) (by omega) hq'
        have c := G1 hsD.2.2.1 (i := 0) (j := p) (by omega) hpl
        omega)
      have b := G4 (r := t) (a := 0) (b := p + 1) (k := r.length) (by omega) (fun q hq hq' => by
        have a := last_ge hn (by simp) hs.1 (i := p + 1) (by omega)
        have b := G1 hsD.2.2.1 (i := q) (j := p) (by omega) hpl
        have c := G1 hsD.2.2.1 (i := 0) (j := q) (by omega) (by omega)
        omega)
      have h2 := hc r.length hrpos
      rw [List.flatten_cons, List.count_append, List.flatten_cons, List.count_append] at h2
      omega

/-! Permutations -/

def code {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin n) : ℕ :=
  (Finset.univ.filter fun i => i < k ∧ σ k < σ i).card

theorem code_lt {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin n) : code σ k < k.val + 1 := by
  have : code σ k ≤ (Finset.Iio k).card := Finset.card_le_card (by intro i; simp; tauto)
  simpa [Nat.lt_succ_iff] using this

theorem code_aux {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (m : Fin n) (h : ∀ k, m < k → σ k = τ k)
    (hlt : σ m < τ m) : code τ m < code σ m := by
  have e1 : code τ m = (Finset.univ.filter fun v => τ m < v ∧ ∀ k, m < k → τ k ≠ v).card := by
    unfold code
    refine Finset.card_bij (fun i _ => τ i) ?_ (fun _ _ _ _ h => τ.injective h) ?_
    · intro i hi; simp at hi ⊢
      exact ⟨hi.2, fun k hk he => by subst he; exact absurd hi.1 (not_lt.mpr hk.le)⟩
    · intro v hv; simp at hv
      refine ⟨τ.symm v, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
      refine ⟨?_, hv.1⟩
      rcases lt_trichotomy (τ.symm v) m with h1 | h1 | h1
      · exact h1
      · rw [← h1] at hv; simp at hv
      · exact absurd (by simp) (hv.2 _ h1)
  have e2 : code σ m = (Finset.univ.filter fun v => σ m < v ∧ ∀ k, m < k → σ k ≠ v).card := by
    unfold code
    refine Finset.card_bij (fun i _ => σ i) ?_ (fun _ _ _ _ h => σ.injective h) ?_
    · intro i hi; simp at hi ⊢
      exact ⟨hi.2, fun k hk he => by subst he; exact absurd hi.1 (not_lt.mpr hk.le)⟩
    · intro v hv; simp at hv
      refine ⟨σ.symm v, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
      refine ⟨?_, hv.1⟩
      rcases lt_trichotomy (σ.symm v) m with h1 | h1 | h1
      · exact h1
      · rw [← h1] at hv; simp at hv
      · exact absurd (by simp) (hv.2 _ h1)
  rw [e1, e2]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨τ m, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hlt, fun k hk he => ?_⟩
    rw [h k hk] at he
    exact hk.ne' (τ.injective he)
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact ⟨hlt.trans hv.1, fun k hk => by rw [h k hk]; exact hv.2 k hk⟩

theorem code_inj {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (h : ∀ k, code σ k = code τ k) : σ = τ := by
  by_contra hne
  have hex : (Finset.univ.filter fun k => σ k ≠ τ k).Nonempty := by
    by_contra hh
    apply hne
    ext k
    by_contra hk
    exact hh ⟨k, by simp; intro h; exact hk (by rw [h])⟩
  obtain ⟨m, hm, hmax⟩ := Finset.exists_maximal hex
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm hmax
  have hk : ∀ k, m < k → σ k = τ k := by
    intro k hk
    by_contra hkk
    exact absurd (hmax hkk hk.le) (not_le.mpr hk)
  rcases lt_or_gt_of_ne hm with h1 | h1
  · have := code_aux σ τ m hk h1; rw [h] at this; omega
  · have := code_aux τ σ m (fun k h' => (hk k h').symm) h1; rw [h] at this; omega

theorem code_surj {n : ℕ} (c : Fin n → ℕ) (hc : ∀ k, c k < k.val + 1) :
    ∃ σ : Equiv.Perm (Fin n), ∀ k, code σ k = c k := by
  let F : Equiv.Perm (Fin n) → (∀ k : Fin n, Fin (k.val + 1)) := fun σ k => ⟨code σ k, code_lt σ k⟩
  have hF : Function.Injective F := fun σ τ h => code_inj σ τ fun k => by
    have := congrFun h k
    simpa [F] using this
  have hcard : Fintype.card (Equiv.Perm (Fin n)) = Fintype.card (∀ k : Fin n, Fin (k.val + 1)) := by
    rw [Fintype.card_perm, Fintype.card_pi]
    simp only [Fintype.card_fin]
    rw [Fin.prod_univ_eq_prod_range (fun i => i + 1) n, Finset.prod_range_add_one_eq_factorial]
  obtain ⟨σ, hσ⟩ := ((Fintype.bijective_iff_injective_and_card F).mpr ⟨hF, hcard⟩).2
    (fun k => ⟨c k, hc k⟩)
  exact ⟨σ, fun k => by have := congrFun hσ k; simpa [F] using this⟩

def Pm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => if σ i = j then 1 else 0

theorem rowInv_Pm {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    rowInv (Pm σ) k = code σ k := by
  unfold rowInv code
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (σ i), Finset.sum_eq_single (σ k)]
  · simp [Pm]
  · intro j' _ hj'; simp [Pm, hj'.symm]
  · simp
  · intro j _ hj; simp [Pm, hj.symm]
  · simp

theorem Pm_asm {n : ℕ} (σ : Equiv.Perm (Fin n)) : IsASM (Pm σ) ∧ ∀ i j, Pm σ i j ≠ -1 := by
  refine ⟨⟨fun i => ⟨fun j => ?_, ?_, ?_⟩, fun j => ⟨fun i => ?_, ?_, ?_⟩⟩, fun i j => ?_⟩
  · dsimp only [Pm]; split_ifs <;> simp
  · simp [Pm]
  · intro j j' hjj h1 h2
    exfalso
    have a : σ i = j := by by_contra h; exact h1 (by simp [Pm, h])
    have b : σ i = j' := by
      by_contra h; rw [← h2] at h1; exact h1 (by simp [Pm, h])
    exact hjj.ne (a.symm.trans b)
  · dsimp only [Pm]; split_ifs <;> simp
  · have : ∀ i, Pm σ i j = if i = σ.symm j then 1 else 0 := fun i => by
      simp [Pm, Equiv.eq_symm_apply]
    simp [this]
  · intro i i' hii h1 h2
    exfalso
    have a : σ i = j := by by_contra h; exact h1 (by simp [Pm, h])
    have b : σ i' = j := by
      by_contra h; rw [← h2] at h1; exact h1 (by simp [Pm, h])
    exact hii.ne (σ.injective (a.trans b.symm))
  · unfold Pm; split_ifs <;> simp

theorem line01 {n : ℕ} {v : Fin n → ℤ} (h : AltLine v) (h' : ∀ j, v j ≠ -1) :
    ∃ j, v j = 1 ∧ ∀ j', j' ≠ j → v j' = 0 := by
  have h01 : ∀ j, v j = 0 ∨ v j = 1 := fun j => by have := h.1 j; have := h' j; tauto
  have hnn : ∀ j, 0 ≤ v j := fun j => by rcases h01 j with h | h <;> omega
  have : ∃ j, v j = 1 := by
    by_contra hh
    push Not at hh
    have : ∑ j, v j = 0 := Finset.sum_eq_zero fun j _ => (h01 j).resolve_right (hh j)
    rw [h.2.1] at this; omega
  obtain ⟨j, hj⟩ := this
  refine ⟨j, hj, fun j' hne => ?_⟩
  have h2 := h.2.1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hj] at h2
  have h3 : v j' ≤ ∑ x ∈ Finset.univ.erase j, v x :=
    Finset.single_le_sum (fun i _ => hnn i) (by simp [hne])
  have := hnn j'
  omega

theorem asm_perm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (h : IsASM A) (h' : ∀ i j, A i j ≠ -1) :
    ∃ σ, A = Pm σ := by
  choose f hf using fun i => line01 (h.1 i) (h' i)
  have hinj : Function.Injective f := by
    intro a b hab
    obtain ⟨i, _, hi⟩ := line01 (h.2 (f a)) (fun i => h' i _)
    have ha : a = i := by
      by_contra hne; have := hi a hne; have := (hf a).1; simp_all
    have hb : b = i := by
      by_contra hne; have := hi b hne; have := (hf b).1; rw [← hab] at this; simp_all
    rw [ha, hb]
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), ?_⟩
  ext i j
  simp only [Pm, Equiv.ofBijective_apply]
  split_ifs with hij
  · rw [← hij]; exact (hf i).1
  · exact (hf i).2 j (Ne.symm hij)

/-! The word -/

theorem word_mem {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} {x : ℕ} (hx : x ∈ word A) :
    0 < x ∧ x ≤ n := by
  unfold word at hx
  simp only [List.mem_flatMap, List.mem_replicate] at hx
  obtain ⟨k, _, _, rfl⟩ := hx
  have := k.isLt
  omega

theorem word_sorted {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Srt (word A) := by
  unfold Srt word
  rw [List.pairwise_flatMap]
  refine ⟨fun k _ => List.pairwise_replicate.mpr (Or.inr le_rfl), ?_⟩
  rw [List.pairwise_reverse]
  refine (List.pairwise_lt_finRange n).imp ?_
  intro a b hab x hx y hy
  rw [List.mem_replicate] at hx hy
  have : a.val < b.val := hab
  omega

theorem word_count {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (k : Fin n) :
    (word A).count (k.val + 1) = (rowInv A k).toNat := by
  unfold word
  rw [List.count_flatMap, List.map_reverse, List.sum_reverse, ← List.ofFn_eq_map, List.sum_ofFn,
    Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    have : b.val + 1 ≠ k.val + 1 := fun h => hb (Fin.ext (by omega))
    simp only [Function.comp, List.count_replicate, beq_iff_eq, this, if_false]
  · simp

theorem word_length {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    (word A).length = ∑ k, (rowInv A k).toNat := by
  unfold word
  rw [List.length_flatMap, List.map_reverse, List.sum_reverse, ← List.ofFn_eq_map, List.sum_ofFn]
  simp

theorem dppOf_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : dppOf A = toD (word A) := rfl

theorem good {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsDPP (dppOf (Pm σ)) ∧ (∀ r ∈ dppOf (Pm σ), ∀ x ∈ r, x ≤ n) ∧ NoSpecial (dppOf (Pm σ)) := by
  obtain ⟨h1, h2, h3, h4⟩ := toD_spec (word (Pm σ)) (fun x hx => (word_mem hx).1)
  rw [dppOf_eq]
  refine ⟨conv _ h2 h3 h4 (by rw [h1]; exact word_sorted _) ?_
    (by rw [h1]; exact fun x hx => (word_mem hx).1), ?_, h3⟩
  · intro k hk
    rw [h1]
    by_cases hkn : k ≤ n
    · have := word_count (Pm σ) ⟨k - 1, by omega⟩
      have hl := code_lt σ ⟨k - 1, by omega⟩
      rw [rowInv_Pm] at this
      simp only [Int.toNat_natCast] at this hl
      rw [show k - 1 + 1 = k by omega] at this hl
      omega
    · rw [List.count_eq_zero.mpr (fun h => hkn (word_mem h).2)]; exact hk
  · intro r hr x hx
    have : x ∈ (toD (word (Pm σ))).flatten := List.mem_flatten.mpr ⟨r, hr, hx⟩
    rw [h1] at this
    exact (word_mem this).2

theorem flat_word {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : (dppOf A).flatten = word A :=
  (toD_spec (word A) (fun _ hx => (word_mem hx).1)).1

end AsmDppW

open AsmDppW

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_11568_c2.main := by
  intro n
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rintro A ⟨h, h'⟩
    obtain ⟨σ, rfl⟩ := asm_perm A h h'
    exact good σ
  · rintro A ⟨h, h'⟩ B ⟨g, g'⟩ hAB
    obtain ⟨σ, rfl⟩ := asm_perm A h h'
    obtain ⟨τ, rfl⟩ := asm_perm B g g'
    have hw : word (Pm σ) = word (Pm τ) := by rw [← flat_word, ← flat_word]; exact congrArg _ hAB
    congr 1
    refine code_inj σ τ fun k => ?_
    have h1 := word_count (Pm σ) k
    have h2 := word_count (Pm τ) k
    rw [rowInv_Pm, Int.toNat_natCast] at h1 h2
    rw [← h1, ← h2, hw]
  · rintro D ⟨h1, h2, h3⟩
    obtain ⟨σ, hσ⟩ := code_surj (fun k : Fin n => D.flatten.count (k.val + 1))
      (fun k => counts D h1 h3 _ (by omega))
    refine ⟨Pm σ, Pm_asm σ, ?_⟩
    have hmem : ∀ x ∈ D.flatten, 0 < x ∧ x ≤ n := by
      intro x hx
      obtain ⟨r, hr, hx⟩ := List.mem_flatten.mp hx
      exact ⟨(h1.1 r hr).2.1 x hx, h2 r hr x hx⟩
    have hw : word (Pm σ) = D.flatten := by
      have hperm : (word (Pm σ)).Perm D.flatten := by
        rw [List.perm_iff_count]
        intro v
        by_cases hv : 0 < v ∧ v ≤ n
        · have := word_count (Pm σ) ⟨v - 1, by omega⟩
          have h' := hσ ⟨v - 1, by omega⟩
          rw [rowInv_Pm, Int.toNat_natCast, h'] at this
          simp only [show v - 1 + 1 = v by omega] at this
          exact this
        · rw [List.count_eq_zero.mpr (fun h => hv (word_mem h)),
            List.count_eq_zero.mpr (fun h => hv (hmem _ h))]
      exact hperm.eq_of_pairwise (fun a b _ _ h h' => le_antisymm h' h) (word_sorted _)
        (flat_sorted D h1 h3)
    rw [dppOf_eq, hw]
    exact toD_unique D (fun r hr => (h1.1 r hr).1) h3 (chain0 h1)
  · intro A h h'
    obtain ⟨σ, rfl⟩ := asm_perm A h h'
    rw [flat_word]
    refine ⟨fun k => ?_, ?_⟩
    · rw [word_count, rowInv_Pm]; simp
    · rw [word_length]; push_cast
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [rowInv_Pm]; simp
