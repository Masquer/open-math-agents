import OMAStatements.S_mo_267977
import Mathlib

namespace OMA.MO267977

open OMA.S_mo_267977

open OMA.S_mo_267977

theorem ideal_sub_nonunits {H : Type} [Monoid H] (I : Set H) (hI : IsIdeal H I)
    (hne : I ≠ Set.univ) : I ⊆ nonunits H := by
  intro x hx
  rw [mem_nonunits_iff]
  intro hu
  apply hne
  obtain ⟨u, rfl⟩ := hu
  have h1 : (1 : H) ∈ I := by
    have h := hI _ hx ((u⁻¹ : Hˣ) : H)
    rwa [Units.mul_inv] at h
  ext h
  simp only [Set.mem_univ, iff_true]
  have h2 := hI _ h1 h
  rwa [one_mul] at h2

theorem prime_eq {H : Type} [Monoid H] (k : ℕ) (hk : 1 ≤ k) (P : Set H)
    (hP : IsPrimeIdeal H P) (hsub : powSet H (nonunits H) k ⊆ P) : P = nonunits H := by
  obtain ⟨hI, hne, hmul⟩ := hP
  apply Set.Subset.antisymm (ideal_sub_nonunits P hI hne)
  intro x hx
  by_contra hxP
  have hpow : ∀ n : ℕ, x ^ (n + 1) ∉ P := by
    intro n
    induction n with
    | zero => simpa using hxP
    | succ n ih =>
      rw [pow_succ]
      exact hmul _ _ ih hxP
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  apply hpow m
  apply hsub
  show ∃ f : Fin (m + 1) → H, (∀ i, f i ∈ nonunits H) ∧ (List.ofFn f).prod = x ^ (m + 1)
  exact ⟨fun _ => x, fun _ => hx, by simp [pow_succ']⟩

theorem coheight_le_one (H : Type) [Monoid H] (k : ℕ) (hk : 1 ≤ k) : coheight H k ≤ 1 := by
  unfold coheight
  apply sSup_le
  rintro l ⟨n, rfl, p, hp0, hmono, hprime⟩
  by_contra hcon
  have hn : 2 ≤ n := by
    by_contra h
    apply hcon
    have h' : n ≤ 1 := by omega
    exact_mod_cast h'
  have hlt01 : (0 : Fin (n + 1)) < ⟨1, by omega⟩ := by simp [Fin.lt_def]
  have hlt02 : (0 : Fin (n + 1)) < ⟨2, by omega⟩ := by simp [Fin.lt_def]
  have hlt12 : (⟨1, by omega⟩ : Fin (n + 1)) < ⟨2, by omega⟩ := by simp [Fin.lt_def]
  have hp1 : IsPrimeIdeal H (p ⟨1, by omega⟩) := hprime ⟨0, by omega⟩
  have hp2 : IsPrimeIdeal H (p ⟨2, by omega⟩) := hprime ⟨1, by omega⟩
  have hsub1 : powSet H (nonunits H) k ⊆ p ⟨1, by omega⟩ := by
    rw [← hp0]
    exact (hmono hlt01).le
  have hsub2 : powSet H (nonunits H) k ⊆ p ⟨2, by omega⟩ := by
    rw [← hp0]
    exact (hmono hlt02).le
  have e1 := prime_eq k hk _ hp1 hsub1
  have e2 := prime_eq k hk _ hp2 hsub2
  have hlt := hmono hlt12
  rw [e1, e2] at hlt
  exact lt_irrefl _ hlt

theorem range_ordConnected (H : Type) [Monoid H] :
    Set.OrdConnected (Set.range (fun k : {k : ℕ // 1 ≤ k} => coheight H k)) := by
  refine ⟨?_⟩
  rintro x ⟨a, rfl⟩ y ⟨b, rfl⟩ z ⟨hxz, hzy⟩
  by_cases hza : z = coheight H a
  · exact ⟨a, hza.symm⟩
  by_cases hzb : z = coheight H b
  · exact ⟨b, hzb.symm⟩
  exfalso
  have hlt1 : coheight H a < z := lt_of_le_of_ne hxz (Ne.symm hza)
  have hlt2 : z < coheight H b := lt_of_le_of_ne hzy hzb
  have hb : coheight H b ≤ 1 := coheight_le_one H b b.property
  have hz1 : 1 ≤ z := Order.one_le_iff_ne_zero.mpr (lt_of_le_of_lt zero_le hlt1).ne'
  exact absurd (lt_of_le_of_lt hz1 hlt2) (not_lt.mpr hb)

theorem main' :
    (∀ (H : Type) [Monoid H] (k : ℕ), 1 ≤ k → coheight H k ≤ 1) ∧
    (∀ (H : Type) [Monoid H],
      Set.OrdConnected (Set.range (fun k : {k : ℕ // 1 ≤ k} => coheight H k))) :=
  ⟨fun H _ k hk => coheight_le_one H k hk, fun H _ => range_ordConnected H⟩

end OMA.MO267977

theorem OMA.solution : type_of% @OMA.S_mo_267977.main := by
  exact OMA.MO267977.main'
