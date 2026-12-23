import OMAStatements.S_arxiv_2207_08754
import Mathlib

namespace OMA.ARXIV220708754

open OMA.S_arxiv_2207_08754

open OMA.S_arxiv_2207_08754

theorem fst_pair (x y : Cantor) : fst (pair x y) = x := by
  funext n
  show (if (2 * n) % 2 = 0 then x ((2 * n) / 2) else y ((2 * n) / 2)) = x n
  have h1 : (2 * n) % 2 = 0 := by omega
  have h2 : (2 * n) / 2 = n := by omega
  rw [if_pos h1, h2]

theorem pair_eta (p : Cantor) : pair (fst p) (snd p) = p := by
  funext n
  show (if n % 2 = 0 then p (2 * (n / 2)) else p (2 * (n / 2) + 1)) = p n
  by_cases h : n % 2 = 0
  · rw [if_pos h]
    congr 1
    omega
  · rw [if_neg h]
    congr 1
    omega

theorem cont_fst : Continuous fst := continuous_pi fun n => continuous_apply (2 * n)

theorem cont_snd : Continuous snd := continuous_pi fun n => continuous_apply (2 * n + 1)

theorem cont_pair (f g : Cantor → Cantor) (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => pair (f x) (g x)) := by
  refine continuous_pi fun n => ?_
  by_cases h : n % 2 = 0
  · have e : (fun x => pair (f x) (g x) n) = fun x => f x (n / 2) := funext fun x => by
      show (if n % 2 = 0 then f x (n / 2) else g x (n / 2)) = f x (n / 2)
      rw [if_pos h]
    rw [e]
    exact (continuous_apply _).comp hf
  · have e : (fun x => pair (f x) (g x) n) = fun x => g x (n / 2) := funext fun x => by
      show (if n % 2 = 0 then f x (n / 2) else g x (n / 2)) = g x (n / 2)
      rw [if_neg h]
    rw [e]
    exact (continuous_apply _).comp hg

theorem cont_cons (b : Bool) : Continuous (cons b) := by
  refine continuous_pi fun n => ?_
  cases n with
  | zero => exact continuous_const
  | succ k => exact continuous_apply k

theorem mem_le0 {Γ : Set (Set Cantor)} {A : Set Cantor} (r : GammaRank Γ A) (x y : Cantor) :
    (fst (pair x y) ∈ A ∧ pair x y ∈ r.sqLeSet) ↔ (x ∈ A ∧ ((y ∈ A ∧ r.le x y) ∨ y ∉ A)) := by
  rw [fst_pair]
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    by_cases hy : y ∈ A
    · exact Or.inl ⟨hy, ((r.left_agree_le y hy x).mp h).2⟩
    · exact Or.inr hy
  · rintro ⟨hx, h | h⟩
    · exact ⟨hx, (r.left_agree_le y h.1 x).mpr ⟨hx, h.2⟩⟩
    · exact ⟨hx, r.overspill_le x hx y h⟩

theorem mem_lt0 {Γ : Set (Set Cantor)} {A : Set Cantor} (r : GammaRank Γ A) (x y : Cantor) :
    (fst (pair x y) ∈ A ∧ pair x y ∈ r.sqLtSet) ↔ (x ∈ A ∧ ((y ∈ A ∧ r.le x y ∧ ¬ r.le y x) ∨ y ∉ A)) := by
  rw [fst_pair]
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    by_cases hy : y ∈ A
    · exact Or.inl ⟨hy, ((r.left_agree_lt y hy x).mp h).2⟩
    · exact Or.inr hy
  · rintro ⟨hx, h | h⟩
    · exact ⟨hx, (r.left_agree_lt y h.1 x).mpr ⟨hx, h.2⟩⟩
    · exact ⟨hx, r.overspill_lt x hx y h⟩

theorem gamma_le0 {Γ : Set (Set Cantor)} (hΓ : IsPointclass Γ) {A : Set Cantor} (r : GammaRank Γ A) :
    {p : Cantor | fst p ∈ A ∧ p ∈ r.sqLeSet} ∈ Γ :=
  hΓ.inter_mem (hΓ.preimage_continuous cont_fst r.mem_A) r.sqLe_mem

theorem gamma_lt0 {Γ : Set (Set Cantor)} (hΓ : IsPointclass Γ) {A : Set Cantor} (r : GammaRank Γ A) :
    {p : Cantor | fst p ∈ A ∧ p ∈ r.sqLtSet} ∈ Γ :=
  hΓ.inter_mem (hΓ.preimage_continuous cont_fst r.mem_A) r.sqLt_mem

theorem le_of_not_lt' {Γ : Set (Set Cantor)} {A : Set Cantor} (r : GammaRank Γ A) (x y : Cantor)
    (hx : x ∈ A) (hy : y ∈ A) (h : ¬ (r.le y x ∧ ¬ r.le x y)) : r.le x y := by
  by_contra hn
  rcases r.pwo.total_on x hx y hy with h1 | h1
  · exact hn h1
  · exact h ⟨h1, hn⟩

theorem ext_wf {Γ : Set (Set Cantor)} {A : Set Cantor} (r : GammaRank Γ A) :
    WellFounded (fun a b : (Set.univ : Set Cantor) =>
      (pair b.1 a.1 ∉ {p : Cantor | fst p ∈ A ∧ p ∈ r.sqLtSet}) ∧
      ¬ (pair a.1 b.1 ∉ {p : Cantor | fst p ∈ A ∧ p ∈ r.sqLtSet})) := by
  have key : ∀ a b : (Set.univ : Set Cantor),
      ((pair b.1 a.1 ∉ {p : Cantor | fst p ∈ A ∧ p ∈ r.sqLtSet}) ∧
      ¬ (pair a.1 b.1 ∉ {p : Cantor | fst p ∈ A ∧ p ∈ r.sqLtSet})) →
      a.1 ∈ A ∧ (b.1 ∈ A → r.le a.1 b.1 ∧ ¬ r.le b.1 a.1) := by
    rintro a b ⟨_, h2⟩
    have h3 := (mem_lt0 r a.1 b.1).mp (not_not.mp h2)
    refine ⟨h3.1, fun hb => ?_⟩
    rcases h3.2 with h4 | h4
    · exact h4.2
    · exact absurd hb h4
  have hA : ∀ u : A, Acc (fun a b : (Set.univ : Set Cantor) =>
      (pair b.1 a.1 ∉ {p : Cantor | fst p ∈ A ∧ p ∈ r.sqLtSet}) ∧
      ¬ (pair a.1 b.1 ∉ {p : Cantor | fst p ∈ A ∧ p ∈ r.sqLtSet})) ⟨u.1, trivial⟩ := by
    intro u
    induction r.pwo.wf_strict.apply u with
    | intro u _ ih =>
      refine Acc.intro _ fun v hv => ?_
      have h := key v ⟨u.1, trivial⟩ hv
      exact ih ⟨v.1, h.1⟩ (h.2 u.2)
  refine WellFounded.intro fun b => Acc.intro _ fun v hv => ?_
  exact hA ⟨v.1, (key v b hv).1⟩

theorem part1 {Γ : Set (Set Cantor)} (hΓ : IsPointclass Γ) (A : Set Cantor) (r : GammaRank Γ A)
    (sqLe₀ sqLt₀ : Set Cantor) (extLe : Cantor → Cantor → Prop)
    (h1 : sqLe₀ = {p | fst p ∈ A ∧ p ∈ r.sqLeSet}) (h2 : sqLt₀ = {p | fst p ∈ A ∧ p ∈ r.sqLtSet})
    (h3 : extLe = fun x y => pair y x ∉ sqLt₀) :
      sqLe₀ ∈ Γ ∧ sqLt₀ ∈ Γ ∧
      (∀ x y : Cantor, pair x y ∈ sqLe₀ ↔
        (x ∈ A ∧ ((y ∈ A ∧ r.le x y) ∨ y ∉ A))) ∧
      (∀ x y : Cantor, pair x y ∈ sqLt₀ ↔
        (x ∈ A ∧ ((y ∈ A ∧ r.le x y ∧ ¬ r.le y x) ∨ y ∉ A))) ∧
      (∀ x y z : Cantor, pair x y ∈ sqLe₀ → pair y z ∈ sqLe₀ → pair x z ∈ sqLe₀) ∧
      (∀ x y z : Cantor, pair x y ∈ sqLt₀ → pair y z ∈ sqLt₀ → pair x z ∈ sqLt₀) ∧
      sqLt₀ ⊆ sqLe₀ ∧
      (∀ y ∈ A, ∀ x : Cantor, pair x y ∈ sqLe₀ ↔ (x ∈ A ∧ r.le x y)) ∧
      (∀ y ∈ A, ∀ x : Cantor, pair x y ∈ sqLt₀ ↔ (x ∈ A ∧ r.le x y ∧ ¬ r.le y x)) ∧
      (∀ x ∈ A, ∀ y ∉ A, pair x y ∈ sqLe₀ ∧ pair x y ∈ sqLt₀) ∧
      IsPrewellorderOn Set.univ extLe ∧
      (∀ x ∈ A, ∀ y ∈ A, extLe x y ↔ r.le x y) ∧
      (∀ x ∈ A, ∀ y ∉ A, extLe x y ∧ ¬ extLe y x) ∧
      (∀ x ∉ A, ∀ y ∉ A, extLe x y ∧ extLe y x) ∧
      {p : Cantor | ¬ extLe (fst p) (snd p)} ∈ Γ := by
  subst h1 h2 h3
  have hle : ∀ x y : Cantor, pair x y ∈ {p : Cantor | fst p ∈ A ∧ p ∈ r.sqLeSet} ↔
      (x ∈ A ∧ ((y ∈ A ∧ r.le x y) ∨ y ∉ A)) := fun x y => mem_le0 r x y
  have hlt : ∀ x y : Cantor, pair x y ∈ {p : Cantor | fst p ∈ A ∧ p ∈ r.sqLtSet} ↔
      (x ∈ A ∧ ((y ∈ A ∧ r.le x y ∧ ¬ r.le y x) ∨ y ∉ A)) := fun x y => mem_lt0 r x y
  have hext : ∀ x y : Cantor, (pair y x ∉ {p : Cantor | fst p ∈ A ∧ p ∈ r.sqLtSet}) ↔
      ¬ (y ∈ A ∧ ((x ∈ A ∧ r.le y x ∧ ¬ r.le x y) ∨ x ∉ A)) := fun x y => not_congr (hlt y x)
  refine ⟨gamma_le0 hΓ r, gamma_lt0 hΓ r, hle, hlt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y z hxy hyz
    rw [hle] at hxy hyz ⊢
    refine ⟨hxy.1, ?_⟩
    by_cases hz : z ∈ A
    · left
      rcases hyz.2 with h | h
      · rcases hxy.2 with h' | h'
        · exact ⟨hz, r.pwo.trans_on x hxy.1 y hyz.1 z hz h'.2 h.2⟩
        · exact absurd hyz.1 h'
      · exact absurd hz h
    · exact Or.inr hz
  · intro x y z hxy hyz
    rw [hlt] at hxy hyz ⊢
    refine ⟨hxy.1, ?_⟩
    by_cases hz : z ∈ A
    · left
      rcases hyz.2 with h | h
      · rcases hxy.2 with h' | h'
        · refine ⟨hz, r.pwo.trans_on x hxy.1 y hyz.1 z hz h'.2.1 h.2.1, fun hzx => ?_⟩
          exact h.2.2 (r.pwo.trans_on z hz x hxy.1 y hyz.1 hzx h'.2.1)
        · exact absurd hyz.1 h'
      · exact absurd hz h
    · exact Or.inr hz
  · intro p hp
    have e := pair_eta p
    rw [← e] at hp ⊢
    rw [hlt] at hp
    rw [hle]
    refine ⟨hp.1, ?_⟩
    rcases hp.2 with h | h
    · exact Or.inl ⟨h.1, h.2.1⟩
    · exact Or.inr h
  · intro y hy x
    rw [hle]
    constructor
    · rintro ⟨hx, h | h⟩
      · exact ⟨hx, h.2⟩
      · exact absurd hy h
    · rintro ⟨hx, h⟩
      exact ⟨hx, Or.inl ⟨hy, h⟩⟩
  · intro y hy x
    rw [hlt]
    constructor
    · rintro ⟨hx, h | h⟩
      · exact ⟨hx, h.2⟩
      · exact absurd hy h
    · rintro ⟨hx, h⟩
      exact ⟨hx, Or.inl ⟨hy, h⟩⟩
  · intro x hx y hy
    exact ⟨(hle x y).mpr ⟨hx, Or.inr hy⟩, (hlt x y).mpr ⟨hx, Or.inr hy⟩⟩
  · refine ⟨?_, ?_, ?_, ext_wf r⟩
    · intro x _
      show pair x x ∉ {p : Cantor | fst p ∈ A ∧ p ∈ r.sqLtSet}
      rw [hext]
      rintro ⟨hx, h | h⟩
      · exact h.2.2 h.2.1
      · exact h hx
    · intro x _ y _ z _ hxy hyz
      show pair z x ∉ {p : Cantor | fst p ∈ A ∧ p ∈ r.sqLtSet}
      have hxy' := (hext x y).mp hxy
      have hyz' := (hext y z).mp hyz
      rw [hext]
      rintro ⟨hz, h⟩
      by_cases hy : y ∈ A
      · rcases h with h | h
        · have h5 : r.le x y := le_of_not_lt' r x y h.1 hy (fun h6 => hxy' ⟨hy, Or.inl ⟨h.1, h6⟩⟩)
          have h7 : r.le y z := le_of_not_lt' r y z hy hz (fun h6 => hyz' ⟨hz, Or.inl ⟨hy, h6⟩⟩)
          exact h.2.2 (r.pwo.trans_on x h.1 y hy z hz h5 h7)
        · exact hxy' ⟨hy, Or.inr h⟩
      · exact hyz' ⟨hz, Or.inr hy⟩
    · intro x _ y _
      by_contra hcon
      rw [not_or] at hcon
      have h5 := (hlt y x).mp (not_not.mp hcon.1)
      have h6 := (hlt x y).mp (not_not.mp hcon.2)
      rcases h5.2 with h | h
      · rcases h6.2 with h' | h'
        · exact h.2.2 h'.2.1
        · exact h' h5.1
      · exact h h6.1
  · intro x hx y hy
    show pair y x ∉ {p : Cantor | fst p ∈ A ∧ p ∈ r.sqLtSet} ↔ r.le x y
    rw [hext]
    constructor
    · intro h
      exact le_of_not_lt' r x y hx hy (fun h6 => h ⟨hy, Or.inl ⟨hx, h6⟩⟩)
    · rintro h ⟨_, h' | h'⟩
      · exact h'.2.2 h
      · exact h' hx
  · intro x hx y hy
    refine ⟨?_, ?_⟩
    · show pair y x ∉ {p : Cantor | fst p ∈ A ∧ p ∈ r.sqLtSet}
      rw [hext]
      rintro ⟨h, _⟩
      exact hy h
    · show ¬ (pair x y ∉ {p : Cantor | fst p ∈ A ∧ p ∈ r.sqLtSet})
      rw [not_not, hlt]
      exact ⟨hx, Or.inr hy⟩
  · intro x hx y hy
    refine ⟨?_, ?_⟩
    · show pair y x ∉ {p : Cantor | fst p ∈ A ∧ p ∈ r.sqLtSet}
      rw [hext]
      rintro ⟨h, _⟩
      exact hy h
    · show pair x y ∉ {p : Cantor | fst p ∈ A ∧ p ∈ r.sqLtSet}
      rw [hext]
      rintro ⟨h, _⟩
      exact hx h
  · have e : {p : Cantor | ¬ (pair (snd p) (fst p) ∉ {p : Cantor | fst p ∈ A ∧ p ∈ r.sqLtSet})} =
        (fun p => pair (snd p) (fst p)) ⁻¹' {p : Cantor | fst p ∈ A ∧ p ∈ r.sqLtSet} :=
      Set.ext fun p => not_not
    show {p : Cantor | ¬ (pair (snd p) (fst p) ∉ {p : Cantor | fst p ∈ A ∧ p ∈ r.sqLtSet})} ∈ Γ
    rw [e]
    exact hΓ.preimage_continuous (cont_pair snd fst cont_snd cont_fst) (gamma_lt0 hΓ r)

theorem memC0 (A B : Set Cantor) (x : Cantor) :
    cons false x ∈ {x : Cantor | (x 0 = false ∧ tail x ∈ A) ∨ (x 0 = true ∧ tail x ∈ B)} ↔ x ∈ A := by
  constructor
  · rintro (⟨_, h⟩ | ⟨h, _⟩)
    · exact h
    · exact (Bool.false_ne_true h).elim
  · intro h
    exact Or.inl ⟨rfl, h⟩

theorem memC1 (A B : Set Cantor) (x : Cantor) :
    cons true x ∈ {x : Cantor | (x 0 = false ∧ tail x ∈ A) ∨ (x 0 = true ∧ tail x ∈ B)} ↔ x ∈ B := by
  constructor
  · rintro (⟨h, _⟩ | ⟨_, h⟩)
    · exact (Bool.false_ne_true h.symm).elim
    · exact h
  · intro h
    exact Or.inr ⟨rfl, h⟩

theorem part2 {Γ : Set (Set Cantor)} (hΓ : IsPointclass Γ) (hrank : HasRankProperty Γ) :
    HasReductionProperty Γ := by
  intro A hA B hB
  obtain ⟨r⟩ := hrank _ (hΓ.clopen_sum_mem hA hB)
  have hA' : ∀ x : Cantor, x ∈ (fun x => pair (cons false x) (cons true x)) ⁻¹'
      {p : Cantor | fst p ∈ {x : Cantor | (x 0 = false ∧ tail x ∈ A) ∨ (x 0 = true ∧ tail x ∈ B)} ∧ p ∈ r.sqLeSet}
      ↔ (x ∈ A ∧ ((x ∈ B ∧ r.le (cons false x) (cons true x)) ∨ x ∉ B)) := by
    intro x
    show (fst (pair (cons false x) (cons true x)) ∈ _ ∧ pair (cons false x) (cons true x) ∈ r.sqLeSet) ↔ _
    rw [mem_le0, memC0, memC1]
  have hB' : ∀ x : Cantor, x ∈ (fun x => pair (cons true x) (cons false x)) ⁻¹'
      {p : Cantor | fst p ∈ {x : Cantor | (x 0 = false ∧ tail x ∈ A) ∨ (x 0 = true ∧ tail x ∈ B)} ∧ p ∈ r.sqLtSet}
      ↔ (x ∈ B ∧ ((x ∈ A ∧ r.le (cons true x) (cons false x) ∧ ¬ r.le (cons false x) (cons true x)) ∨ x ∉ A)) := by
    intro x
    show (fst (pair (cons true x) (cons false x)) ∈ _ ∧ pair (cons true x) (cons false x) ∈ r.sqLtSet) ↔ _
    rw [mem_lt0, memC0, memC1]
  refine ⟨_, hΓ.preimage_continuous (cont_pair _ _ (cont_cons false) (cont_cons true)) (gamma_le0 hΓ r),
    _, hΓ.preimage_continuous (cont_pair _ _ (cont_cons true) (cont_cons false)) (gamma_lt0 hΓ r), ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact ((hA' x).mp hx).1
  · intro x hx
    exact ((hB' x).mp hx).1
  · rw [Set.disjoint_left]
    intro x hx hx'
    have h1 := (hA' x).mp hx
    have h2 := (hB' x).mp hx'
    rcases h1.2 with h | h
    · rcases h2.2 with h' | h'
      · exact h'.2.2 h.2
      · exact h' h1.1
    · exact h h2.1
  · ext x
    constructor
    · rintro (hx | hx)
      · exact Or.inl ((hA' x).mp hx).1
      · exact Or.inr ((hB' x).mp hx).1
    · intro hx
      by_cases ha : x ∈ A
      · by_cases hb : x ∈ B
        · by_cases hle : r.le (cons false x) (cons true x)
          · exact Or.inl ((hA' x).mpr ⟨ha, Or.inl ⟨hb, hle⟩⟩)
          · refine Or.inr ((hB' x).mpr ⟨hb, Or.inl ⟨ha, ?_, hle⟩⟩)
            rcases r.pwo.total_on _ ((memC0 A B x).mpr ha) _ ((memC1 A B x).mpr hb) with h | h
            · exact absurd h hle
            · exact h
        · exact Or.inl ((hA' x).mpr ⟨ha, Or.inr hb⟩)
      · rcases hx with hx | hx
        · exact absurd hx ha
        · exact Or.inr ((hB' x).mpr ⟨hx, Or.inr ha⟩)

theorem part3 {Γ : Set (Set Cantor)} (hΓ : IsPointclass Γ) (A : Set Cantor) (r : GammaRank Γ A)
    (hAc : Aᶜ ∉ Γ) : Order.IsSuccLimit (pwoLength A r.le r.pwo) := by
  rcases Ordinal.zero_or_succ_or_isSuccLimit (pwoLength A r.le r.pwo) with h0 | ⟨b, hb⟩ | hl
  · exfalso
    apply hAc
    have hempty : IsEmpty (Quotient (pwoSetoid A r.le r.pwo)) := Ordinal.type_eq_zero_iff_isEmpty.mp h0
    have e : Aᶜ = Set.univ := by
      ext x
      constructor
      · intro _
        trivial
      · intro _ hx
        exact hempty.false (Quotient.mk _ ⟨x, hx⟩)
    rw [e]
    exact hΓ.univ_mem
  · exfalso
    apply hAc
    have hb' : Order.succ b = Ordinal.type (pwoQuotLt A r.le r.pwo) := hb
    have hlt : b < Ordinal.type (pwoQuotLt A r.le r.pwo) := by
      rw [← hb']
      exact Order.lt_succ b
    have hq : ∀ q' : Quotient (pwoSetoid A r.le r.pwo),
        ¬ pwoQuotLt A r.le r.pwo (Ordinal.enum (pwoQuotLt A r.le r.pwo) ⟨b, hlt⟩) q' := by
      intro q'
      rw [← Ordinal.typein_le_typein, Ordinal.typein_enum, ← Order.lt_succ_iff, hb']
      exact Ordinal.typein_lt_type _ q'
    revert hq
    generalize Ordinal.enum (pwoQuotLt A r.le r.pwo) ⟨b, hlt⟩ = q
    intro hq
    induction q using Quotient.inductionOn with
    | h a =>
      have hmax : ∀ x (hx : x ∈ A), ¬ (r.le a.1 x ∧ ¬ r.le x a.1) :=
        fun x hx => hq (Quotient.mk _ ⟨x, hx⟩)
      have e : Aᶜ = (fun x => pair a.1 x) ⁻¹' {p : Cantor | fst p ∈ A ∧ p ∈ r.sqLtSet} := by
        ext x
        show x ∉ A ↔ (fst (pair a.1 x) ∈ A ∧ pair a.1 x ∈ r.sqLtSet)
        rw [mem_lt0]
        constructor
        · intro hx
          exact ⟨a.2, Or.inr hx⟩
        · rintro ⟨_, ⟨hx, h⟩ | hx⟩
          · exact absurd h (hmax x hx)
          · exact hx
      rw [e]
      exact hΓ.preimage_continuous (cont_pair _ _ continuous_const continuous_id) (gamma_lt0 hΓ r)
  · exact hl

theorem main' : 
    ∀ (Γ : Set (Set Cantor)), IsPointclass Γ →
    (∀ (A : Set Cantor) (r : GammaRank Γ A),
      let sqLe₀ : Set Cantor := {p | fst p ∈ A ∧ p ∈ r.sqLeSet}
      let sqLt₀ : Set Cantor := {p | fst p ∈ A ∧ p ∈ r.sqLtSet}
      let extLe : Cantor → Cantor → Prop := fun x y => pair y x ∉ sqLt₀
      sqLe₀ ∈ Γ ∧ sqLt₀ ∈ Γ ∧
      (∀ x y : Cantor, pair x y ∈ sqLe₀ ↔
        (x ∈ A ∧ ((y ∈ A ∧ r.le x y) ∨ y ∉ A))) ∧
      (∀ x y : Cantor, pair x y ∈ sqLt₀ ↔
        (x ∈ A ∧ ((y ∈ A ∧ r.le x y ∧ ¬ r.le y x) ∨ y ∉ A))) ∧
      (∀ x y z : Cantor, pair x y ∈ sqLe₀ → pair y z ∈ sqLe₀ → pair x z ∈ sqLe₀) ∧
      (∀ x y z : Cantor, pair x y ∈ sqLt₀ → pair y z ∈ sqLt₀ → pair x z ∈ sqLt₀) ∧
      sqLt₀ ⊆ sqLe₀ ∧
      (∀ y ∈ A, ∀ x : Cantor, pair x y ∈ sqLe₀ ↔ (x ∈ A ∧ r.le x y)) ∧
      (∀ y ∈ A, ∀ x : Cantor, pair x y ∈ sqLt₀ ↔ (x ∈ A ∧ r.le x y ∧ ¬ r.le y x)) ∧
      (∀ x ∈ A, ∀ y ∉ A, pair x y ∈ sqLe₀ ∧ pair x y ∈ sqLt₀) ∧
      IsPrewellorderOn Set.univ extLe ∧
      (∀ x ∈ A, ∀ y ∈ A, extLe x y ↔ r.le x y) ∧
      (∀ x ∈ A, ∀ y ∉ A, extLe x y ∧ ¬ extLe y x) ∧
      (∀ x ∉ A, ∀ y ∉ A, extLe x y ∧ extLe y x) ∧
      {p : Cantor | ¬ extLe (fst p) (snd p)} ∈ Γ) ∧
    (HasRankProperty Γ → HasReductionProperty Γ) ∧
    (∀ (A : Set Cantor) (r : GammaRank Γ A), Aᶜ ∉ Γ →
      Order.IsSuccLimit (pwoLength A r.le r.pwo))
    := by
  intro Γ hΓ
  refine ⟨fun A r => ?_, part2 hΓ, fun A r hAc => part3 hΓ A r hAc⟩
  intro sqLe₀ sqLt₀ extLe
  exact part1 hΓ A r sqLe₀ sqLt₀ extLe rfl rfl rfl

end OMA.ARXIV220708754

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_08754.main := by
  exact OMA.ARXIV220708754.main'
