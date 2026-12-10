import OMAStatements.S_oeis_a298674
import Mathlib

namespace OMA.OEISA298674

open OMA.S_oeis_a298674

open OMA.S_oeis_a298674

noncomputable def Fsum (h k n : ℕ) : ℤ :=
  ∑ d ∈ k.divisors, coefficient n d * coefficient (n + h) (k / d)

theorem sqfree_dvd_iff {δ k m m' : ℕ} (hδ : Squarefree δ) (hδk : δ ∣ k)
    (H : ∀ p : ℕ, p.Prime → p ∣ k → (p ∣ m ↔ p ∣ m')) : δ ∣ m ↔ δ ∣ m' := by
  have key : ∀ a b : ℕ, (∀ p : ℕ, p.Prime → p ∣ k → p ∣ a → p ∣ b) → δ ∣ a → δ ∣ b := by
    intro a b hab hda
    rw [← Nat.prod_primeFactors_of_squarefree hδ]
    apply Finset.prod_primes_dvd
    · intro p hp
      exact (Nat.prime_of_mem_primeFactors hp).prime
    · intro p hp
      have hpδ := Nat.dvd_of_mem_primeFactors hp
      exact hab p (Nat.prime_of_mem_primeFactors hp) (hpδ.trans hδk) (hpδ.trans hda)
  exact ⟨key m m' (fun p hp hpk => (H p hp hpk).mp), key m' m (fun p hp hpk => (H p hp hpk).mpr)⟩

theorem coeff_congr {k m m' d : ℕ} (hd : d ∣ k)
    (H : ∀ p : ℕ, p.Prime → p ∣ k → (p ∣ m ↔ p ∣ m')) :
    coefficient m d = coefficient m' d := by
  unfold coefficient
  rw [Finset.sum_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro δ hδ
  have hδd : δ ∣ d := Nat.dvd_of_mem_divisors hδ
  by_cases hsq : Squarefree δ
  · exact if_congr (sqfree_dvd_iff hsq (hδd.trans hd) H) rfl rfl
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
    simp

theorem F_congr {h h' k n n' : ℕ}
    (H1 : ∀ p : ℕ, p.Prime → p ∣ k → (p ∣ n ↔ p ∣ n'))
    (H2 : ∀ p : ℕ, p.Prime → p ∣ k → (p ∣ n + h ↔ p ∣ n' + h')) :
    Fsum h k n = Fsum h' k n' := by
  unfold Fsum
  apply Finset.sum_congr rfl
  intro d hd
  have hdk := Nat.dvd_of_mem_divisors hd
  rw [coeff_congr hdk H1, coeff_congr (Nat.div_dvd_of_dvd hdk) H2]

theorem icc_eq_range (f : ℕ → ℤ) (k : ℕ) (hk : 0 < k) (hf : f k = f 0) :
    ∑ n ∈ Finset.Icc 1 k, f n = ∑ n ∈ Finset.range k, f n := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have e1 : Finset.Icc 1 (j + 1) = Finset.Ico 1 (j + 1 + 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [e1, Finset.sum_Ico_succ_top (by omega : 1 ≤ j + 1), hf, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < j + 1), zero_add]
  exact add_comm _ _

theorem main' : ∀ h k e : ℕ, 0 < h → 0 < k → 0 < e →
    shiftedRowSum (h ^ e) k = shiftedRowSum h k := by
  intro h k e hh hk he
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  rcases Nat.eq_zero_or_pos e' with he' | he'
  · subst he'
    simp
  have key : ∀ g : ℕ, shiftedRowSum g k = ∑ n ∈ Finset.range k, Fsum g k n := by
    intro g
    show ∑ n ∈ Finset.Icc 1 k, Fsum g k n = _
    apply icc_eq_range _ k hk
    apply F_congr
    · intro p hp hpk
      simp [hpk]
    · intro p hp hpk
      rw [zero_add]
      exact Nat.dvd_add_right hpk
  rw [key, key]
  set P : ℕ := ∏ p ∈ k.primeFactors.filter (fun p => ¬ p ∣ h), p with hP
  set u : ℕ := h ^ e' + P with hu
  have hP1 : ∀ p : ℕ, p.Prime → p ∣ k → ¬ p ∣ h → p ∣ P := by
    intro p hp hpk hph
    apply Finset.dvd_prod_of_mem
    rw [Finset.mem_filter, Nat.mem_primeFactors]
    exact ⟨⟨hp, hpk, hk.ne'⟩, hph⟩
  have hP2 : ∀ p : ℕ, p.Prime → p ∣ h → ¬ p ∣ P := by
    intro p hp hph hpP
    rw [hP, Prime.dvd_finsetProd_iff hp.prime] at hpP
    obtain ⟨q, hq, hpq⟩ := hpP
    rw [Finset.mem_filter] at hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq.1
    have hpq' : p = q := (Nat.prime_dvd_prime_iff_eq hp hqp).mp hpq
    exact hq.2 (hpq' ▸ hph)
  have hu1 : ∀ p : ℕ, p.Prime → p ∣ k → ¬ p ∣ u := by
    intro p hp hpk hpu
    by_cases hph : p ∣ h
    · have h1 : p ∣ h ^ e' := dvd_pow hph he'.ne'
      exact hP2 p hp hph ((Nat.dvd_add_right h1).mp hpu)
    · have h1 : p ∣ P := hP1 p hp hpk hph
      have h2 : p ∣ h ^ e' := (Nat.dvd_add_left h1).mp hpu
      exact hph (hp.dvd_of_dvd_pow h2)
  have hcop : Nat.Coprime k u := by
    apply Nat.coprime_of_dvd
    intro p hp hpk hpu
    exact hu1 p hp hpk hpu
  have hinj : Set.InjOn (fun n => u * n % k) (Finset.range k : Set ℕ) := by
    intro a ha b hb hab
    have ha' : a < k := by simpa using ha
    have hb' : b < k := by simpa using hb
    have h1 : u * a ≡ u * b [MOD k] := hab
    have h2 : a ≡ b [MOD k] := Nat.ModEq.cancel_left_of_coprime hcop h1
    have h3 : a % k = b % k := h2
    rwa [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at h3
  have himg : (Finset.range k).image (fun n => u * n % k) = Finset.range k := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨n, -, rfl⟩ := hx
      exact Finset.mem_range.mpr (Nat.mod_lt _ hk)
    · exact (Finset.card_image_of_injOn hinj).ge
  have step : ∑ n ∈ Finset.range k, Fsum (h ^ (e' + 1)) k n =
      ∑ n ∈ Finset.range k, Fsum (h ^ (e' + 1)) k (u * n % k) := by
    have h1 := Finset.sum_image (f := fun x => Fsum (h ^ (e' + 1)) k x) hinj
    rw [himg] at h1
    exact h1
  rw [step]
  apply Finset.sum_congr rfl
  intro n _
  apply F_congr
  · intro p hp hpk
    rw [Nat.dvd_mod_iff hpk]
    constructor
    · intro hd
      rcases (Nat.Prime.dvd_mul hp).mp hd with h1 | h1
      · exact absurd h1 (hu1 p hp hpk)
      · exact h1
    · intro hd
      exact Dvd.dvd.mul_left hd u
  · intro p hp hpk
    have e1 : u * n + h ^ (e' + 1) = k * (u * n / k) + (u * n % k + h ^ (e' + 1)) := by
      have := Nat.div_add_mod (u * n) k
      linarith
    have e2 : u * n + h ^ (e' + 1) = h ^ e' * (n + h) + P * n := by
      rw [hu]
      ring
    have r1 : p ∣ u * n % k + h ^ (e' + 1) ↔ p ∣ u * n + h ^ (e' + 1) := by
      rw [e1]
      exact (Nat.dvd_add_right (Dvd.dvd.mul_right hpk _)).symm
    rw [r1, e2]
    by_cases hph : p ∣ h
    · have h1 : p ∣ h ^ e' * (n + h) := Dvd.dvd.mul_right (dvd_pow hph he'.ne') _
      rw [Nat.dvd_add_right h1, Nat.dvd_add_left hph]
      constructor
      · intro hd
        rcases (Nat.Prime.dvd_mul hp).mp hd with h2 | h2
        · exact absurd h2 (hP2 p hp hph)
        · exact h2
      · intro hd
        exact Dvd.dvd.mul_left hd P
    · have h1 : p ∣ P * n := Dvd.dvd.mul_right (hP1 p hp hpk hph) n
      rw [Nat.dvd_add_left h1]
      constructor
      · intro hd
        rcases (Nat.Prime.dvd_mul hp).mp hd with h2 | h2
        · exact absurd (hp.dvd_of_dvd_pow h2) hph
        · exact h2
      · intro hd
        exact Dvd.dvd.mul_left hd _

end OMA.OEISA298674

theorem OMA.solution : type_of% @OMA.S_oeis_a298674.main := by
  exact OMA.OEISA298674.main'
