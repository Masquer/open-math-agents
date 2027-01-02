import OMAStatements.S_arxiv_2607_06247_c2
import Mathlib

namespace OMA.ARXIV260706247C2

open OMA.S_arxiv_2607_06247_c2

open OMA.S_arxiv_2607_06247_c2

theorem cz_node_ne (p q : Cat) : Cat.node p q ≠ Cat.e := fun hh => Cat.noConfusion hh

theorem cz_plus_e (u : Cat) : plus u Cat.e = u := by
  induction u with
  | e => rfl
  | node a b _ ihb =>
    show Cat.node a (plus b Cat.e) = Cat.node a b
    rw [ihb]

theorem cz_plus_assoc (a b c : Cat) : plus (plus a b) c = plus a (plus b c) := by
  induction a with
  | e => rfl
  | node p q _ ihq =>
    show Cat.node p (plus (plus q b) c) = Cat.node p (plus q (plus b c))
    rw [ihq]

theorem cz_size_plus (a b : Cat) : size (plus a b) = size a + size b := by
  induction a with
  | e =>
    show size b = 0 + size b
    omega
  | node p q _ ihq =>
    show 1 + size p + size (plus q b) = 1 + size p + size q + size b
    rw [ihq]
    omega

theorem cz_plus_node (q y : Cat) (hy : y ≠ Cat.e) : ∃ c d, plus q y = Cat.node c d := by
  cases q with
  | e =>
    cases y with
    | e => exact absurd rfl hy
    | node c d => exact ⟨c, d, rfl⟩
  | node a b => exact ⟨a, plus b y, rfl⟩

theorem cz_minus_e (u : Cat) : minus u Cat.e = u := by
  induction u with
  | e => rfl
  | node a b iha ihb =>
    cases b with
    | e =>
      show Cat.node (minus a Cat.e) Cat.e = Cat.node a Cat.e
      rw [iha]
    | node p q =>
      show Cat.node a (minus (Cat.node p q) Cat.e) = Cat.node a (Cat.node p q)
      rw [ihb]

theorem cz_minus_node (p q v : Cat) : ∃ x y, minus (Cat.node p q) v = Cat.node x y := by
  cases q with
  | e => exact ⟨minus p v, Cat.e, rfl⟩
  | node a b => exact ⟨p, minus (Cat.node a b) v, rfl⟩

theorem cz_minus_assoc (u v w : Cat) : minus (minus u v) w = minus u (minus v w) := by
  induction u with
  | e => rfl
  | node a b iha ihb =>
    cases b with
    | e =>
      show Cat.node (minus (minus a v) w) Cat.e = Cat.node (minus a (minus v w)) Cat.e
      rw [iha]
    | node p q =>
      obtain ⟨x, y, hxy⟩ := cz_minus_node p q v
      show minus (Cat.node a (minus (Cat.node p q) v)) w =
        Cat.node a (minus (Cat.node p q) (minus v w))
      rw [← ihb, hxy]
      rfl

theorem cz_size_minus (u v : Cat) : size (minus u v) = size u + size v := by
  induction u with
  | e =>
    show size v = 0 + size v
    omega
  | node a b iha ihb =>
    cases b with
    | e =>
      show 1 + size (minus a v) + 0 = 1 + size a + 0 + size v
      rw [iha]
      omega
    | node p q =>
      show 1 + size a + size (minus (Cat.node p q) v) = 1 + size a + size (Cat.node p q) + size v
      rw [ihb]
      omega

theorem cz_minus_plus (x y z : Cat) (hy : y ≠ Cat.e) :
    minus (plus x y) z = plus x (minus y z) := by
  induction x with
  | e => rfl
  | node p q _ ihq =>
    obtain ⟨c, d, hcd⟩ := cz_plus_node q y hy
    show minus (Cat.node p (plus q y)) z = Cat.node p (plus q (minus y z))
    rw [← ihq, hcd]
    rfl

theorem cz_size_h (t : Cat) : size (h t) = size t := by
  induction t with
  | e => rfl
  | node u v ihu ihv =>
    have h1 : size (gamma (h u)) = size (h u) + 1 := by
      unfold gamma
      rw [cz_size_plus]
      rfl
    show size (minus (h v) (gamma (h u))) = 1 + size u + size v
    rw [cz_size_minus, h1, ihu, ihv]
    omega

theorem cz_h_ne (t : Cat) (ht : t ≠ Cat.e) : h t ≠ Cat.e := by
  intro heq
  have h1 := cz_size_h t
  rw [heq] at h1
  cases t with
  | e => exact ht rfl
  | node a b =>
    have h2 : size (Cat.node a b) = 1 + size a + size b := rfl
    have h3 : size Cat.e = 0 := rfl
    omega

theorem cz_h_plus (u v : Cat) : h (plus u v) = minus (h v) (h u) := by
  induction u with
  | e =>
    show h v = minus (h v) Cat.e
    rw [cz_minus_e]
  | node a b _ ihb =>
    show minus (h (plus b v)) (gamma (h a)) = minus (h v) (minus (h b) (gamma (h a)))
    rw [ihb, cz_minus_assoc]

theorem cz_h_minus (u v : Cat) : h (minus u v) = plus (h v) (h u) := by
  induction u with
  | e =>
    show h v = plus (h v) Cat.e
    rw [cz_plus_e]
  | node a b iha ihb =>
    cases b with
    | e =>
      show gamma (h (minus a v)) = plus (h v) (gamma (h a))
      rw [iha]
      unfold gamma
      rw [cz_plus_assoc]
    | node p q =>
      show minus (h (minus (Cat.node p q) v)) (gamma (h a)) =
        plus (h v) (minus (h (Cat.node p q)) (gamma (h a)))
      rw [ihb]
      exact cz_minus_plus _ _ _ (cz_h_ne _ (cz_node_ne p q))

theorem cz_h_h (t : Cat) : h (h t) = t := by
  induction t with
  | e => rfl
  | node u v ihu ihv =>
    show h (minus (h v) (gamma (h u))) = Cat.node u v
    rw [cz_h_minus]
    unfold gamma
    rw [cz_h_plus, ihu, ihv]
    rfl

theorem cz_h_pl (u v : Cat) : h (plus u (lam v)) = plus (h v) (lam (h u)) := by
  rw [cz_h_plus]
  show minus (plus (h v) (lam Cat.e)) (h u) = plus (h v) (lam (h u))
  rw [cz_minus_plus (h v) (lam Cat.e) (h u) (cz_node_ne Cat.e Cat.e)]
  rfl

theorem cz_plus_lam_ne (a b : Cat) : plus a (lam b) ≠ Cat.e := by
  cases a with
  | e => exact cz_node_ne b Cat.e
  | node p q => exact cz_node_ne p (plus q (lam b))

theorem cz_uniq (a : Cat) : ∀ (a' b b' : Cat),
    plus a (lam b) = plus a' (lam b') → a = a' ∧ b = b' := by
  induction a with
  | e =>
    intro a' b b' hh
    cases a' with
    | e =>
      have h1 : Cat.node b Cat.e = Cat.node b' Cat.e := hh
      injection h1 with h2 _
      exact ⟨rfl, h2⟩
    | node p q =>
      have h1 : Cat.node b Cat.e = Cat.node p (plus q (lam b')) := hh
      injection h1 with _ h3
      exact absurd h3.symm (cz_plus_lam_ne q b')
  | node p q _ ihq =>
    intro a' b b' hh
    cases a' with
    | e =>
      have h1 : Cat.node p (plus q (lam b)) = Cat.node b' Cat.e := hh
      injection h1 with _ h3
      exact absurd h3 (cz_plus_lam_ne q b)
    | node p' q' =>
      have h1 : Cat.node p (plus q (lam b)) = Cat.node p' (plus q' (lam b')) := hh
      injection h1 with h2 h3
      obtain ⟨h4, h5⟩ := ihq q' b b' h3
      exact ⟨by rw [h2, h4], h5⟩

theorem cz_last (t : Cat) : t ≠ Cat.e → ∃ a b, t = plus a (lam b) := by
  induction t with
  | e =>
    intro hne
    exact absurd rfl hne
  | node u v _ ihv =>
    intro _
    cases v with
    | e => exact ⟨Cat.e, u, rfl⟩
    | node p q =>
      obtain ⟨a, b, hab⟩ := ihv (cz_node_ne p q)
      refine ⟨Cat.node u a, b, ?_⟩
      show Cat.node u (Cat.node p q) = Cat.node u (plus a (lam b))
      rw [hab]

theorem cz_fix (t : Cat) : h t = t ↔ t = Cat.e ∨ ∃ u : Cat, t = plus u (lam (h u)) := by
  constructor
  · intro hfix
    by_cases hte : t = Cat.e
    · exact Or.inl hte
    · right
      obtain ⟨a, b, hab⟩ := cz_last t hte
      subst hab
      rw [cz_h_pl] at hfix
      obtain ⟨_, h2⟩ := cz_uniq _ _ _ _ hfix
      exact ⟨a, by rw [h2]⟩
  · rintro (rfl | ⟨u, rfl⟩)
    · rfl
    · rw [cz_h_pl, cz_h_h]

theorem cz_odd (t : Cat) (hfix : h t = t) (hne : t ≠ Cat.e) : Odd (size t) := by
  rcases (cz_fix t).1 hfix with hte | ⟨u, hu⟩
  · exact absurd hte hne
  · refine ⟨size u, ?_⟩
    have h1 : size (lam (h u)) = 1 + size (h u) + 0 := rfl
    rw [hu, cz_size_plus, h1, cz_size_h]
    omega

theorem cz_sub_plus (a b : Cat) : subtrees (plus a b) = subtrees a + subtrees b := by
  induction a with
  | e =>
    show subtrees b = 0 + subtrees b
    omega
  | node p q _ ihq =>
    show 1 + subtrees (plus q b) = 1 + subtrees q + subtrees b
    rw [ihq]
    omega

theorem cz_rpath_minus (a b : Cat) : rpath (minus a b) = rpath a + rpath b := by
  induction a with
  | e =>
    show rpath b = 0 + rpath b
    omega
  | node p q ihp ihq =>
    cases q with
    | e =>
      show 1 + rpath (minus p b) = 1 + rpath p + rpath b
      rw [ihp]
      omega
    | node c d =>
      obtain ⟨x, y, hxy⟩ := cz_minus_node c d b
      have h1 : rpath (minus (Cat.node p (Cat.node c d)) b) = rpath (minus (Cat.node c d) b) := by
        show rpath (Cat.node p (minus (Cat.node c d) b)) = rpath (minus (Cat.node c d) b)
        rw [hxy]
        rfl
      rw [h1, ihq]
      rfl

theorem cz_rpath_plus (x y : Cat) (hy : y ≠ Cat.e) : rpath (plus x y) = rpath y := by
  induction x with
  | e => rfl
  | node p q _ ihq =>
    obtain ⟨c, d, hcd⟩ := cz_plus_node q y hy
    show rpath (Cat.node p (plus q y)) = rpath y
    rw [← ihq, hcd]
    rfl

theorem cz_stat1 (t : Cat) : rpath (h t) = subtrees t := by
  induction t with
  | e => rfl
  | node u v _ ihv =>
    have h1 : rpath (gamma (h u)) = 1 := by
      unfold gamma
      rw [cz_rpath_plus (h u) (lam Cat.e) (cz_node_ne Cat.e Cat.e)]
      rfl
    show rpath (minus (h v) (gamma (h u))) = 1 + subtrees v
    rw [cz_rpath_minus, h1, ihv]
    omega

theorem cz_stat2 (t : Cat) : subtrees (h t) = rpath t := by
  have h1 := cz_stat1 (h t)
  rw [cz_h_h] at h1
  exact h1.symm

theorem cz_leaves_pos (t : Cat) : 1 ≤ leaves t := by
  induction t with
  | e => exact Nat.le_refl 1
  | node u v ihu ihv =>
    cases v with
    | e => exact ihu
    | node p q =>
      show 1 ≤ leaves u + leaves (Cat.node p q)
      omega

theorem cz_leaves_plus (a b : Cat) : a ≠ Cat.e → b ≠ Cat.e →
    leaves (plus a b) = leaves a + leaves b := by
  induction a with
  | e =>
    intro hne _
    exact absurd rfl hne
  | node p q _ ihq =>
    intro _ hb
    obtain ⟨c, d, hcd⟩ := cz_plus_node q b hb
    have h1 : leaves (plus (Cat.node p q) b) = leaves p + leaves (plus q b) := by
      show leaves (Cat.node p (plus q b)) = leaves p + leaves (plus q b)
      rw [hcd]
      rfl
    cases q with
    | e =>
      rw [h1]
      rfl
    | node x y =>
      rw [h1, ihq (cz_node_ne x y) hb]
      show leaves p + (leaves (Cat.node x y) + leaves b) =
        leaves p + leaves (Cat.node x y) + leaves b
      omega

theorem cz_internal_plus (a b : Cat) : a ≠ Cat.e → b ≠ Cat.e →
    internal (plus a b) + 1 = internal a + internal b := by
  induction a with
  | e =>
    intro hne _
    exact absurd rfl hne
  | node p q _ ihq =>
    intro _ hb
    obtain ⟨c, d, hcd⟩ := cz_plus_node q b hb
    have h1 : internal (plus (Cat.node p q) b) = internal p + internal (plus q b) := by
      show internal (Cat.node p (plus q b)) = internal p + internal (plus q b)
      rw [hcd]
      rfl
    cases q with
    | e =>
      rw [h1]
      show internal p + internal b + 1 = 1 + internal p + internal b
      omega
    | node x y =>
      have h2 := ihq (cz_node_ne x y) hb
      rw [h1]
      show internal p + internal (plus (Cat.node x y) b) + 1 =
        internal p + internal (Cat.node x y) + internal b
      omega

theorem cz_leaves_gamma (x : Cat) (hx : x ≠ Cat.e) : leaves (gamma x) = leaves x + 1 := by
  unfold gamma
  rw [cz_leaves_plus x (lam Cat.e) hx (cz_node_ne Cat.e Cat.e)]
  rfl

theorem cz_leaves_minus (a b : Cat) : a ≠ Cat.e → b ≠ Cat.e →
    leaves (minus a b) + 1 = leaves a + leaves b := by
  induction a with
  | e =>
    intro hne _
    exact absurd rfl hne
  | node p q ihp ihq =>
    intro _ hb
    cases q with
    | e =>
      show leaves (minus p b) + 1 = leaves p + leaves b
      by_cases hp : p = Cat.e
      · subst hp
        show leaves b + 1 = 1 + leaves b
        omega
      · exact ihp hp hb
    | node x y =>
      obtain ⟨c, d, hcd⟩ := cz_minus_node x y b
      have h1 : leaves (minus (Cat.node p (Cat.node x y)) b) =
          leaves p + leaves (minus (Cat.node x y) b) := by
        show leaves (Cat.node p (minus (Cat.node x y) b)) =
          leaves p + leaves (minus (Cat.node x y) b)
        rw [hcd]
        rfl
      have h2 := ihq (cz_node_ne x y) hb
      rw [h1]
      show leaves p + leaves (minus (Cat.node x y) b) + 1 =
        leaves p + leaves (Cat.node x y) + leaves b
      omega

theorem cz_leaves_h (t : Cat) : t ≠ Cat.e → leaves (h t) = internal t := by
  induction t with
  | e =>
    intro hne
    exact absurd rfl hne
  | node u v ihu ihv =>
    intro _
    have hg : gamma (h u) ≠ Cat.e := cz_plus_lam_ne (h u) Cat.e
    have hgl : leaves (gamma (h u)) = internal u + 1 := by
      by_cases hu : u = Cat.e
      · subst hu
        rfl
      · rw [cz_leaves_gamma (h u) (cz_h_ne u hu), ihu hu]
    cases v with
    | e =>
      show leaves (gamma (h u)) = 1 + internal u
      rw [hgl]
      omega
    | node p q =>
      have hv := cz_h_ne (Cat.node p q) (cz_node_ne p q)
      have h1 := cz_leaves_minus (h (Cat.node p q)) (gamma (h u)) hv hg
      have h2 := ihv (cz_node_ne p q)
      show leaves (minus (h (Cat.node p q)) (gamma (h u))) = internal u + internal (Cat.node p q)
      omega

theorem cz_internal_h (t : Cat) (ht : t ≠ Cat.e) : internal (h t) = leaves t := by
  have h1 := cz_leaves_h (h t) (cz_h_ne t ht)
  rw [cz_h_h] at h1
  exact h1.symm

theorem cz_rev_plus (a b : Cat) : rev (plus a b) = plus (rev b) (rev a) := by
  induction a with
  | e =>
    show rev b = plus (rev b) Cat.e
    rw [cz_plus_e]
  | node p q _ ihq =>
    show plus (rev (plus q b)) (lam (rev p)) = plus (rev b) (plus (rev q) (lam (rev p)))
    rw [ihq, cz_plus_assoc]

theorem cz_rev_rev (t : Cat) : rev (rev t) = t := by
  induction t with
  | e => rfl
  | node u v ihu ihv =>
    show rev (plus (rev v) (lam (rev u))) = Cat.node u v
    rw [cz_rev_plus, ihv]
    show plus (lam (rev (rev u))) v = Cat.node u v
    rw [ihu]
    rfl

theorem cz_corev_corev (t : Cat) : corev (corev t) = t := by
  induction t with
  | e => rfl
  | node u v ihu ihv =>
    show Cat.node (corev (corev u)) (corev (corev v)) = Cat.node u v
    rw [ihu, ihv]

theorem cz_corev_eq (s : Cat) : corev s = rev (h (rev s)) := by
  induction s with
  | e => rfl
  | node u v ihu ihv =>
    show Cat.node (corev v) (corev u) = rev (h (plus (rev v) (lam (rev u))))
    rw [cz_h_pl, cz_rev_plus, ← ihu]
    show Cat.node (corev v) (corev u) = plus (lam (rev (h (rev v)))) (corev u)
    rw [← ihv]
    rfl

theorem cz_h_eq (t : Cat) : h t = rev (corev (rev t)) := by
  rw [cz_corev_eq, cz_rev_rev, cz_rev_rev]

theorem cz_don (t : Cat) : donagheyM (rev (donagheyM (rev t))) = t := by
  show h (rev (rev (h (rev (rev t))))) = t
  rw [cz_rev_rev, cz_rev_rev, cz_h_h]

theorem main' : 
    ((∀ u v w : Cat, minus (minus u v) w = minus u (minus v w)) ∧
     (∀ u : Cat, minus u .e = u ∧ minus .e u = u) ∧
     (∀ u v : Cat, size (minus u v) = size u + size v)) ∧
    ((∀ t : Cat, size (h t) = size t) ∧
     (∀ t : Cat, h (h t) = t) ∧
     (∀ u v : Cat, h (plus u v) = minus (h v) (h u) ∧ h (minus u v) = plus (h v) (h u)) ∧
     (∀ u v : Cat, h (plus u (lam v)) = plus (h v) (lam (h u)))) ∧
    ((∀ t : Cat, h t = t ↔ t = .e ∨ ∃ u : Cat, t = plus u (lam (h u))) ∧
     (∀ u v : Cat, plus u (lam (h u)) = plus v (lam (h v)) → u = v) ∧
     (∀ t : Cat, h t = t → t ≠ .e → Odd (size t))) ∧
    ((∀ t : Cat, rpath (h t) = subtrees t ∧ subtrees (h t) = rpath t) ∧
     (∀ t : Cat, t ≠ .e → leaves (h t) = internal t ∧ internal (h t) = leaves t)) ∧
    ((∀ t : Cat, rev (rev t) = t ∧ corev (corev t) = t) ∧
     (∀ t : Cat, h t = rev (corev (rev t))) ∧
     (∀ t : Cat, donagheyM (rev (donagheyM (rev t))) = t))
    := by
  refine ⟨⟨cz_minus_assoc, fun u => ⟨cz_minus_e u, rfl⟩, cz_size_minus⟩,
    ⟨cz_size_h, cz_h_h, fun u v => ⟨cz_h_plus u v, cz_h_minus u v⟩, cz_h_pl⟩,
    ⟨cz_fix, fun u v hh => (cz_uniq u v (h u) (h v) hh).1, cz_odd⟩,
    ⟨fun t => ⟨cz_stat1 t, cz_stat2 t⟩, fun t ht => ⟨cz_leaves_h t ht, cz_internal_h t ht⟩⟩,
    ⟨fun t => ⟨cz_rev_rev t, cz_corev_corev t⟩, cz_h_eq, cz_don⟩⟩

end OMA.ARXIV260706247C2

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_06247_c2.main := by
  exact OMA.ARXIV260706247C2.main'
