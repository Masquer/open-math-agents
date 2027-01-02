import OMAStatements.S_mo_369751_c2
import Mathlib

namespace OMA.MO369751C2

open OMA.S_mo_369751_c2

open OMA.S_mo_369751_c2

theorem mo369_char {n d : ℕ} (hn : 0 < n) (h : IsUnitaryDiv n d) :
    d ≠ 0 ∧ ∀ p : ℕ, d.factorization p = 0 ∨ d.factorization p = n.factorization p := by
  obtain ⟨hdvd, hco⟩ := h
  have hd0 : d ≠ 0 := by
    rintro rfl
    have h0 := Nat.eq_zero_of_zero_dvd hdvd
    omega
  refine ⟨hd0, fun p => ?_⟩
  by_cases hp : p.Prime
  · have hle : d.factorization p ≤ n.factorization p :=
      (Nat.factorization_le_iff_dvd hd0 (by omega)).2 hdvd p
    have hdiv : (n / d).factorization p = n.factorization p - d.factorization p := by
      rw [Nat.factorization_div hdvd, Finsupp.tsub_apply]
    by_cases hpd : p ∣ d
    · right
      have hnd : ¬ p ∣ n / d := fun h2 => by
        have h3 := Nat.dvd_gcd hpd h2
        rw [Nat.Coprime.gcd_eq_one hco] at h3
        have h4 := Nat.le_of_dvd Nat.one_pos h3
        have h5 := hp.one_lt
        omega
      have h6 : (n / d).factorization p = 0 :=
        (Nat.factorization_eq_zero_iff (n / d) p).2 (Or.inr (Or.inl hnd))
      omega
    · left
      exact (Nat.factorization_eq_zero_iff d p).2 (Or.inr (Or.inl hpd))
  · left
    exact (Nat.factorization_eq_zero_iff d p).2 (Or.inl hp)

theorem mo369_conv {n d : ℕ} (hn : 0 < n) (hd0 : d ≠ 0)
    (h : ∀ p : ℕ, d.factorization p = 0 ∨ d.factorization p = n.factorization p) :
    IsUnitaryDiv n d := by
  have hdvd : d ∣ n := (Nat.factorization_le_iff_dvd hd0 (by omega)).1 (fun p => by
    have h1 := h p
    show d.factorization p ≤ n.factorization p
    omega)
  refine ⟨hdvd, Nat.coprime_of_dvd (fun p hp hpd hpq => ?_)⟩
  have h1 : 0 < d.factorization p := hp.factorization_pos_of_dvd hd0 hpd
  have hq0 : n / d ≠ 0 :=
    Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd hn hdvd) (Nat.pos_of_ne_zero hd0))
  have h2 : 0 < (n / d).factorization p := hp.factorization_pos_of_dvd hq0 hpq
  rw [Nat.factorization_div hdvd, Finsupp.tsub_apply] at h2
  have h3 := h p
  omega

theorem mo369_add {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    uAdd a b ≠ 0 ∧ ∀ p : ℕ, (uAdd a b).factorization p =
      a.factorization p + b.factorization p -
        2 * min (a.factorization p) (b.factorization p) := by
  have hg : Nat.gcd a b ≠ 0 := fun h => ha (Nat.eq_zero_of_gcd_eq_zero_left h)
  have hdvd : Nat.gcd a b ^ 2 ∣ a * b := by
    rw [sq]
    exact Nat.mul_dvd_mul (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)
  have hab : a * b ≠ 0 := Nat.mul_ne_zero ha hb
  refine ⟨?_, fun p => ?_⟩
  · unfold uAdd
    exact Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hab) hdvd)
      (Nat.pos_of_ne_zero (pow_ne_zero 2 hg)))
  · unfold uAdd
    have e1 : (a * b / Nat.gcd a b ^ 2).factorization p =
        (a * b).factorization p - (Nat.gcd a b ^ 2).factorization p := by
      rw [Nat.factorization_div hdvd, Finsupp.tsub_apply]
    have e2 : (a * b).factorization p = a.factorization p + b.factorization p := by
      rw [Nat.factorization_mul ha hb, Finsupp.add_apply]
    have e3 : (Nat.gcd a b ^ 2).factorization p = 2 * (Nat.gcd a b).factorization p := by
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    have e4 : (Nat.gcd a b).factorization p =
        min (a.factorization p) (b.factorization p) := by
      rw [Nat.factorization_gcd ha hb]
      rfl
    omega

theorem mo369_gcd {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Nat.gcd a b ≠ 0 ∧ ∀ p : ℕ, (Nat.gcd a b).factorization p =
      min (a.factorization p) (b.factorization p) := by
  refine ⟨fun h => ha (Nat.eq_zero_of_gcd_eq_zero_left h), fun p => ?_⟩
  rw [Nat.factorization_gcd ha hb]
  rfl

theorem main' : 
    ∀ n : ℕ, 0 < n →
      (∀ a b : ℕ, IsUnitaryDiv n a → IsUnitaryDiv n b →
        IsUnitaryDiv n (uAdd a b) ∧ IsUnitaryDiv n (uMul a b) ∧
        uAdd a b = Nat.lcm a b / Nat.gcd a b) ∧
      (IsUnitaryDiv n 1 ∧ IsUnitaryDiv n n) ∧
      (∀ a b c : ℕ, IsUnitaryDiv n a → IsUnitaryDiv n b → IsUnitaryDiv n c →
        uAdd a b = uAdd b a ∧
        uAdd (uAdd a b) c = uAdd a (uAdd b c) ∧
        uAdd a 1 = a ∧
        uAdd a a = 1 ∧
        uMul a b = uMul b a ∧
        uMul (uMul a b) c = uMul a (uMul b c) ∧
        uMul a n = a ∧
        uMul a a = a ∧
        uMul a (uAdd b c) = uAdd (uMul a b) (uMul a c)) ∧
      (∀ a b : ℕ, 0 < a → 0 < b →
        (rad (a * b)).primeFactors = a.primeFactors ∪ b.primeFactors ∧
        (Nat.gcd a b).primeFactors = a.primeFactors ∩ b.primeFactors)
    := by
  intro n hn
  refine ⟨fun a b ha hb => ?_, ⟨?_, ?_⟩, fun a b c ha hb hc => ?_, fun a b ha hb => ?_⟩
  · obtain ⟨ha0, hav⟩ := mo369_char hn ha
    obtain ⟨hb0, hbv⟩ := mo369_char hn hb
    obtain ⟨hs0, hsv⟩ := mo369_add ha0 hb0
    obtain ⟨hg0, hgv⟩ := mo369_gcd ha0 hb0
    refine ⟨mo369_conv hn hs0 (fun p => ?_), mo369_conv hn hg0 (fun p => ?_), ?_⟩
    · have h1 := hav p
      have h2 := hbv p
      rw [hsv p]
      omega
    · have h1 := hav p
      have h2 := hbv p
      show (Nat.gcd a b).factorization p = 0 ∨
        (Nat.gcd a b).factorization p = n.factorization p
      rw [hgv p]
      omega
    · unfold uAdd Nat.lcm
      rw [sq, Nat.div_div_eq_div_mul]
  · exact ⟨one_dvd n, by simp⟩
  · exact ⟨dvd_refl n, by rw [Nat.div_self hn]; exact Nat.coprime_one_right n⟩
  · obtain ⟨ha0, hav⟩ := mo369_char hn ha
    obtain ⟨hb0, hbv⟩ := mo369_char hn hb
    obtain ⟨hc0, hcv⟩ := mo369_char hn hc
    obtain ⟨hab0, habv⟩ := mo369_add ha0 hb0
    obtain ⟨hbc0, hbcv⟩ := mo369_add hb0 hc0
    obtain ⟨hl0, hlv⟩ := mo369_add hab0 hc0
    obtain ⟨hr0, hrv⟩ := mo369_add ha0 hbc0
    obtain ⟨gab0, gabv⟩ := mo369_gcd ha0 hb0
    obtain ⟨gac0, gacv⟩ := mo369_gcd ha0 hc0
    obtain ⟨gl0, glv⟩ := mo369_gcd ha0 hbc0
    obtain ⟨gr0, grv⟩ := mo369_add gab0 gac0
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold uAdd
      rw [Nat.mul_comm, Nat.gcd_comm]
    · exact Nat.eq_of_factorization_eq hl0 hr0 (fun p => by
        have h1 := hav p
        have h2 := hbv p
        have h3 := hcv p
        rw [hlv p, hrv p, habv p, hbcv p]
        omega)
    · simp [uAdd]
    · unfold uAdd
      rw [Nat.gcd_self, sq]
      exact Nat.div_self (Nat.mul_pos (Nat.pos_of_ne_zero ha0) (Nat.pos_of_ne_zero ha0))
    · exact Nat.gcd_comm a b
    · exact Nat.gcd_assoc a b c
    · exact Nat.gcd_eq_left ha.1
    · exact Nat.gcd_self a
    · show Nat.gcd a (uAdd b c) = uAdd (Nat.gcd a b) (Nat.gcd a c)
      exact Nat.eq_of_factorization_eq gl0 gr0 (fun p => by
        have h1 := hav p
        have h2 := hbv p
        have h3 := hcv p
        rw [glv p, grv p, hbcv p, gabv p, gacv p]
        omega)
  · constructor
    · unfold rad
      rw [Nat.primeFactors_prod_primeFactors, Nat.primeFactors_mul (by omega) (by omega)]
    · exact Nat.primeFactors_gcd (by omega) (by omega)

end OMA.MO369751C2

theorem OMA.solution : type_of% @OMA.S_mo_369751_c2.main := by
  exact OMA.MO369751C2.main'
