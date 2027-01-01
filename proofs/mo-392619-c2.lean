import OMAStatements.S_mo_392619_c2
import Mathlib

namespace RectGap
open OMA.S_mo_392619_c2
open scoped NumberTheorySymbols

lemma jac {k p : ℕ} (hk : 0 < k) (h : p ≡ 4 * k - 1 [MOD 4 * k]) :
    J(-(k : ℤ) | p) = -1 := by
  have h4 : p % 4 = 3 := by
    have := h.of_mul_right k
    rw [Nat.ModEq] at this; omega
  have hodd : Odd p := Nat.odd_iff.2 (by omega)
  have hm : p % (4 * k) = 4 * k - 1 := by
    rw [Nat.ModEq] at h; rw [h]; exact Nat.mod_eq_of_lt (by omega)
  have h1 : J((k : ℤ) | p) = 1 := by
    rw [jacobiSym.mod_right _ hodd, Int.natAbs_natCast, hm]
    have e : J((2 : ℤ) ^ 2 * k | 4 * k - 1) = 1 := by
      rw [jacobiSym.mod_left' (a₂ := 1), jacobiSym.one_left]
      refine Int.ModEq.symm ((Int.modEq_iff_dvd).2 ⟨1, ?_⟩)
      push_cast [Nat.cast_sub (by omega : 1 ≤ 4 * k)]
      ring
    rw [jacobiSym.mul_left, jacobiSym.sq_one', one_mul] at e
    · exact e
    · have : Nat.Coprime 2 (4 * k - 1) := by
        rw [Nat.coprime_two_left, Nat.odd_iff]; omega
      exact_mod_cast this
  rw [neg_eq_neg_one_mul, jacobiSym.mul_left, h1, mul_one, jacobiSym.at_neg_one hodd,
    ZMod.χ₄_nat_three_mod_four h4]

/-- a number congruent to `p` modulo `p ^ 2` is not of the form `n a ^ 2 + m b ^ 2` -/
lemma nonrep {n m p v : ℕ} (hn : 0 < n) (hp : p.Prime) (hpn : n < p)
    (hj : J(-((m * n : ℕ) : ℤ) | p) = -1) (hv : v ≡ p [MOD p ^ 2]) (a b : ℕ) :
    v ≠ n * a ^ 2 + m * b ^ 2 := by
  intro h
  have : Fact p.Prime := ⟨hp⟩
  have hpv : p ∣ v := by
    have h1 : v ≡ p [MOD p] := hv.of_dvd (dvd_pow_self p two_ne_zero)
    exact (Nat.modEq_zero_iff_dvd).1 (h1.trans (by simp [Nat.ModEq]))
  have hd : (p : ℤ) ∣ ((n * a : ℕ) : ℤ) ^ 2 - (-((m * n : ℕ) : ℤ)) * (b : ℤ) ^ 2 := by
    have : ((n * a : ℕ) : ℤ) ^ 2 - (-((m * n : ℕ) : ℤ)) * (b : ℤ) ^ 2 = ((n * v : ℕ) : ℤ) := by
      rw [h]; push_cast; ring
    rw [this]
    exact_mod_cast hpv.mul_left n
  obtain ⟨h1, h2⟩ := jacobiSym.prime_dvd_of_eq_neg_one hj hd
  have h1' : p ∣ n * a := by exact_mod_cast h1
  have h2' : p ∣ b := by exact_mod_cast h2
  have h3 : p ∣ a := (hp.dvd_mul.1 h1').resolve_left (fun h => by
    have := Nat.le_of_dvd hn h; omega)
  have h4 : p ^ 2 ∣ v := by
    rw [h]
    exact dvd_add ((pow_dvd_pow_of_dvd h3 2).mul_left n) ((pow_dvd_pow_of_dvd h2' 2).mul_left m)
  have h5 : p ^ 2 ∣ p := (Nat.modEq_zero_iff_dvd).1 (hv.symm.trans ((Nat.modEq_zero_iff_dvd).2 h4))
  have h6 := Nat.le_of_dvd hp.pos h5
  have := hp.two_le
  nlinarith

lemma gap {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (K : ℕ) :
    ∃ M : ℕ, n + m ≤ M ∧ ∀ i < K, ∀ a b : ℕ, M + i + 1 ≠ n * a ^ 2 + m * b ^ 2 := by
  have hk : 0 < m * n := Nat.mul_pos hm hn
  obtain ⟨φ, hφ, hP⟩ := Nat.exists_strictMono_subsequence
    (P := fun p => p.Prime ∧ p ≡ 4 * (m * n) - 1 [MOD 4 * (m * n)]) (fun N => by
      refine Nat.forall_exists_prime_gt_and_modEq N (by omega) ?_
      have := Nat.coprime_self_sub_right (m := 1) (n := 4 * (m * n)) (by omega)
      exact (this.2 (by simp)).symm)
  let p : ℕ → ℕ := fun i => φ (i + (K + n + m + 1))
  have hpb : ∀ i, i + (K + n + m + 1) ≤ p i := fun i => hφ.le_apply
  have hpinj : ∀ i j, i ≠ j → p i ≠ p j := fun i j h h' => h (by
    have := hφ.injective h'; omega)
  obtain ⟨k, hk'⟩ := Nat.chineseRemainderOfFinset (fun i => p i - (i + 1)) (fun i => p i ^ 2)
    (Finset.range (K + 1)) (fun i _ => by have := (hP (i + (K + n + m + 1))).1.pos; positivity)
    (fun i _ j _ hij => Nat.Coprime.pow 2 2 (((Nat.coprime_primes (hP _).1 (hP _).1)).2 (hpinj i j hij)))
  have hkey : ∀ i < K + 1, k + i + 1 ≡ p i [MOD p i ^ 2] := fun i hi => by
    have h1 := (hk' i (Finset.mem_range.2 hi)).add_right (i + 1)
    have h2 := hpb i
    rw [Nat.sub_add_cancel (by omega)] at h1
    exact h1
  refine ⟨k, ?_, fun i hi a b => nonrep hn (hP _).1 (show n < p i by have := hpb i; omega)
    (jac hk (hP _).2) (hkey i (by omega)) a b⟩
  have h1 := (hkey 0 (by omega)).of_dvd (dvd_pow_self (p 0) two_ne_zero)
  have h2 : p 0 ∣ k + 0 + 1 := (Nat.modEq_zero_iff_dvd).1 (h1.trans (by simp [Nat.ModEq]))
  have := Nat.le_of_dvd (by omega) h2
  have := hpb 0
  omega

lemma dsin (c x : ℝ) : deriv (deriv fun s => Real.sin (c * s)) x = -(c ^ 2 * Real.sin (c * x)) := by
  have h1 : (deriv fun s => Real.sin (c * s)) = fun s => Real.cos (c * s) * c := by
    ext s
    have h : HasDerivAt (fun s => c * s) c s := by simpa using (hasDerivAt_id s).const_mul c
    exact h.sin.deriv
  rw [h1]
  have h : HasDerivAt (fun s => c * s) c x := by simpa using (hasDerivAt_id x).const_mul c
  rw [(h.cos.mul_const c).deriv]; ring

lemma pde (A B : ℝ) (a b : ℕ) (x y : ℝ) :
    -(deriv (deriv fun s => mode A B a b s y) x + deriv (deriv fun t => mode A B a b x t) y)
      = eig A B a b * mode A B a b x y := by
  have e1 : (fun s => mode A B a b s y) =
      fun s => Real.sin (Real.pi * a / A * s) * Real.sin (Real.pi * b * y / B) := by
    ext s; rw [mode]; congr 2; ring
  have e2 : (fun t => mode A B a b x t) =
      fun t => Real.sin (Real.pi * a * x / A) * Real.sin (Real.pi * b / B * t) := by
    ext s; rw [mode]; congr 2; ring
  have d1 : ∀ (c k : ℝ) (x : ℝ), deriv (deriv fun s => Real.sin (c * s) * k) x
      = -(c ^ 2 * Real.sin (c * x)) * k := by
    intro c k x
    have : (deriv fun s => Real.sin (c * s) * k) = fun s => (deriv fun s => Real.sin (c * s)) s * k := by
      ext s; simp
    rw [this, deriv_mul_const_field, dsin]
  rw [e1, e2]
  simp_rw [mul_comm (Real.sin (Real.pi * a * x / A))]
  rw [d1, d1, mode, eig]
  have f1 : Real.pi * a / A * x = Real.pi * a * x / A := by ring
  have f2 : Real.pi * b / B * y = Real.pi * b * y / B := by ring
  rw [f1, f2]; ring

lemma sin_edge {A : ℝ} (hA : 0 < A) (a : ℕ) : Real.sin (Real.pi * a * A / A) = 0 := by
  rw [mul_div_assoc, div_self hA.ne', mul_one, mul_comm]; exact Real.sin_nat_mul_pi a

lemma sin_mid {A : ℝ} (hA : 0 < A) {a : ℕ} (ha : 0 < a) :
    ∃ x ∈ Set.Ioo 0 A, Real.sin (Real.pi * a * x / A) ≠ 0 := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  refine ⟨A / (2 * a), ⟨by positivity, ?_⟩, ?_⟩
  · rw [div_lt_iff₀ (by positivity)]; nlinarith
  · have : Real.pi * a * (A / (2 * a)) / A = Real.pi / 2 := by field_simp
    rw [this, Real.sin_pi_div_two]; exact one_ne_zero

lemma gaps {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (hq : ∃ q : ℚ, A ^ 2 / B ^ 2 = q) (N : ℝ) :
    ∃ s ∈ spectrum A B, ∃ t ∈ spectrum A B,
      s < t ∧ N < t - s ∧ ∀ r ∈ spectrum A B, ¬ (s < r ∧ r < t) := by
  classical
  obtain ⟨q, hq⟩ := hq
  have hq0 : 0 < q := by
    have : 0 < A ^ 2 / B ^ 2 := by positivity
    rw [hq] at this; exact_mod_cast this
  obtain ⟨m, n, hm, hn, hmn⟩ : ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ (n : ℝ) * A ^ 2 = m * B ^ 2 := by
    refine ⟨q.num.toNat, q.den, ?_, q.den_pos, ?_⟩
    · have := Rat.num_pos.2 hq0; omega
    · have h1 : ((q.num.toNat : ℕ) : ℝ) = (q.num : ℝ) := by
        have : ((q.num.toNat : ℕ) : ℤ) = q.num := Int.toNat_of_nonneg (Rat.num_pos.2 hq0).le
        exact_mod_cast this
      have h2 : (q : ℝ) = q.num / q.den := Rat.cast_def q
      have h3 : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
      rw [h2] at hq
      rw [h1]; field_simp at hq; linarith
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set c : ℝ := Real.pi ^ 2 / (n * A ^ 2) with hc
  have hc0 : 0 < c := by positivity
  have heig : ∀ a b : ℕ, eig A B a b = c * ((n * a ^ 2 + m * b ^ 2 : ℕ) : ℝ) := by
    intro a b
    have h1 : (a : ℝ) ^ 2 / A ^ 2 = n * a ^ 2 / (n * A ^ 2) := by field_simp
    have h2 : (b : ℝ) ^ 2 / B ^ 2 = m * b ^ 2 / (n * A ^ 2) := by rw [hmn]; field_simp
    rw [eig, h1, h2, hc]; push_cast; ring
  obtain ⟨K, hK⟩ := exists_nat_gt (N / c)
  obtain ⟨M, hM, hgap⟩ := gap hn hm K
  let F : ℕ → Prop := fun v => ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ v = n * a ^ 2 + m * b ^ 2
  have hF : ∀ v, F v → c * v ∈ spectrum A B := by
    rintro v ⟨a, b, ha, hb, rfl⟩; exact ⟨a, b, ha, hb, (heig a b).symm⟩
  have hF' : ∀ r ∈ spectrum A B, ∃ v, F v ∧ r = c * (v : ℝ) := by
    rintro r ⟨a, b, ha, hb, rfl⟩; exact ⟨_, ⟨a, b, ha, hb, rfl⟩, heig a b⟩
  have hFbase : F (n + m) := ⟨1, 1, one_pos, one_pos, by ring⟩
  have hex : ∃ v, M < v ∧ F v := by
    refine ⟨n * (M + 1) ^ 2 + m * 1 ^ 2, ?_, M + 1, 1, by omega, one_pos, rfl⟩
    have : 1 * (M + 1) ^ 2 ≤ n * (M + 1) ^ 2 := Nat.mul_le_mul_right _ hn
    nlinarith
  let t := Nat.find hex
  obtain ⟨ht1, ht2⟩ : M < t ∧ F t := Nat.find_spec hex
  let s := Nat.findGreatest F M
  have hs : F s := Nat.findGreatest_spec hM hFbase
  have hsM : s ≤ M := Nat.findGreatest_le M
  have htK : M + K < t := by
    by_contra hcon
    obtain ⟨a, b, _, _, hab⟩ := ht2
    exact hgap (t - M - 1) (by omega) a b (by rw [← hab]; omega)
  have hst : (s : ℝ) + K < t := by exact_mod_cast (by omega : s + K < t)
  have hKN : N < c * K := by rwa [div_lt_iff₀ hc0, mul_comm] at hK
  have hK0 : (0 : ℝ) ≤ K := by positivity
  refine ⟨c * s, hF s hs, c * t, hF t ht2, by nlinarith, by nlinarith, ?_⟩
  rintro r hr ⟨h1, h2⟩
  obtain ⟨v, hv, rfl⟩ := hF' r hr
  have h1' : s < v := by exact_mod_cast (mul_lt_mul_iff_right₀ hc0).1 h1
  have h2' : v < t := by exact_mod_cast (mul_lt_mul_iff_right₀ hc0).1 h2
  rcases le_or_gt v M with h | h
  · exact absurd (Nat.le_findGreatest h hv) (by show ¬ v ≤ s; omega)
  · exact Nat.find_min hex h2' ⟨h, hv⟩

end RectGap

open RectGap in
theorem OMA.solution : type_of% @OMA.S_mo_392619_c2.main := by
  intro A B hA hB
  refine ⟨fun a b ha hb => ⟨?_, ?_, pde A B a b⟩, fun hq N => gaps hA hB hq N⟩
  · rintro x y (rfl | rfl | rfl | rfl) <;> rw [OMA.S_mo_392619_c2.mode]
    · simp
    · rw [sin_edge hA, zero_mul]
    · simp
    · rw [sin_edge hB, mul_zero]
  · obtain ⟨x, hx, hx'⟩ := sin_mid hA ha
    obtain ⟨y, hy, hy'⟩ := sin_mid hB hb
    exact ⟨x, hx, y, hy, mul_ne_zero hx' hy'⟩
