import OMAReductions.R_oeis_a282013_R1

-- Reduction oeis-a282013.R1.H1.R2 of step oeis-a282013.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a282013_R1_H1_R2

/-
Two sieve estimates for positivity of A282013

Write x = t² and d = y − z. For the second square b² we need
48d = b² − 49t². The remaining condition on the sum is

    2n − 2t⁴ − d² = (y + z)² + 2w².

The set A in each hypothesis consists of distinct positive quotients m
of this difference by one of nine small norms c = i² + 2j². Its two
size tests ensure that a representation of m by u² + 2v² gives one
of cm with first coordinate at least |d| in absolute value. For c = 1
one can use the gap above twice the largest possible square. Otherwise
one can choose signs in the norm product. No representation of m is
assumed in the definition of A.

Call primes congruent to 5 or 7 modulo 8 inert. We require the odd part
of m to be 1 or 3 modulo 8 and first filter out odd valuations at inert
p with p⁴ ≤ 2n and p⁵ ≤ 32n. Both estimates count m without multiplicity.

* H1 is a lower bound after extending that filter to all p⁴ ≤ 2n.
* H2 bounds the sum of two counts. D detects a single inert prime divisor
  p above the fourth-root cutoff with p³ ≤ m. R detects products kpq
  with two distinct larger inert primes and a cofactor k with k³ < m.

In fact a survivor of the extended filter that still has an odd inert
valuation must have two such primes p < q. Either p works for D or
the cofactor works for R. The two bounds therefore give a survivor with
all inert valuations even. The descent below constructs its norm
representation. The exceptional inputs in H2 have explicit witnesses.
Scaling handles the multiples of 16.

The use of a sieve and switching is motivated by Bo He, The Strong
24-Conjecture, arXiv:2609.13338, on a different square restriction.
No estimate from that paper is assumed to apply here.
-/

open OMA.S_oeis_a282013

def H1 : Prop :=
  ∀ n : ℕ, ¬ 16 ∣ n →
    let A := {m : ℕ | 0 < m ∧ m ≤ 2*n ∧
      (∃ k r : ℕ, m = 2^k*r ∧ (r%8 = 1 ∨ r%8 = 3)) ∧
      (∃ t i j : ℕ, ∃ b d : ℤ, i^2 + 2*j^2 ∈ ([1,3,11,17,19,27,33,41,43] : List ℕ) ∧
        49*(t : ℤ)^2 + 48*d = b^2 ∧
        2*(n : ℤ) = 2*(t : ℤ)^4 + d^2 + ((i : ℤ)^2 + 2*j^2)*m ∧
        ((d^2 ≤ (i : ℤ)^2*m ∧ d^2 ≤ 2*(j : ℤ)^2*m) ∨
          (i = 1 ∧ j = 0 ∧ d^2 + 2*(Nat.sqrt (m / 2) : ℤ)^2 ≤ m))) ∧
      ∀ p : ℕ, p.Prime → p%8 = 5 ∨ p%8 = 7 → p^4 ≤ 2*n → p^5 ≤ 32*n →
        Even (m.factorization p)}
    5 * A.ncard < 8 * {m ∈ A | ∀ p : ℕ, p.Prime → p%8 = 5 ∨ p%8 = 7 →
      p^4 ≤ 2*n → Even (m.factorization p)}.ncard

def H2 : Prop :=
  ∀ n : ℕ, ¬ 16 ∣ n → n ∉
    ([47,79,151,159,206,236,281,311,383,463,533,599,869,1039,1961,3320,
       3743,5048,9343,10991,11071,13496,16703,26021,33848,72143,73247,74231,117791] : List ℕ) →
    let A := {m : ℕ | 0 < m ∧ m ≤ 2*n ∧
      (∃ k r : ℕ, m = 2^k*r ∧ (r%8 = 1 ∨ r%8 = 3)) ∧
      (∃ t i j : ℕ, ∃ b d : ℤ, i^2 + 2*j^2 ∈ ([1,3,11,17,19,27,33,41,43] : List ℕ) ∧
        49*(t : ℤ)^2 + 48*d = b^2 ∧
        2*(n : ℤ) = 2*(t : ℤ)^4 + d^2 + ((i : ℤ)^2 + 2*j^2)*m ∧
        ((d^2 ≤ (i : ℤ)^2*m ∧ d^2 ≤ 2*(j : ℤ)^2*m) ∨
          (i = 1 ∧ j = 0 ∧ d^2 + 2*(Nat.sqrt (m / 2) : ℤ)^2 ≤ m))) ∧
      ∀ p : ℕ, p.Prime → p%8 = 5 ∨ p%8 = 7 → p^4 ≤ 2*n → p^5 ≤ 32*n →
        Even (m.factorization p)}
    let D := {m ∈ A | ∃ p : ℕ, p.Prime ∧ (p%8 = 5 ∨ p%8 = 7) ∧
      2*n < p^4 ∧ p^3 ≤ m ∧ p ∣ m}
    let R := {m ∈ A | ∃ p q k : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧
      (p%8 = 5 ∨ p%8 = 7) ∧ (q%8 = 5 ∨ q%8 = 7) ∧ 2*n < p^4 ∧ m < p^3 ∧
      k^3 < m ∧ m = k*(p*q)}
    8 * (D.ncard + R.ncard) ≤ 5 * A.ncard

-- Reduce each coordinate to an interval of length k centered at zero.
lemma center (x k : ℤ) (hk : 0 < k) :
    ∃ u r : ℤ, x = u + k*r ∧ 4*u^2 ≤ k^2 := by
  have h0 := Int.emod_nonneg x hk.ne'
  have h1 := Int.emod_lt_of_pos x hk
  have h2 := Int.emod_add_mul_ediv x k
  by_cases h : 2 * (x % k) ≤ k
  · refine ⟨x % k, x / k, h2.symm, ?_⟩
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ k + 2 * (x % k) by omega)]
  · refine ⟨x % k - k, x / k + 1, by linear_combination -h2, ?_⟩
    nlinarith [mul_nonneg (show 0 ≤ 2 * (x % k) - k by omega)
      (show 0 ≤ 3 * k - 2 * (x % k) by omega)]

-- From a norm p k with 0 < k < p, descend on k by centering both coordinates.
lemma descend {p : ℕ} (hp : p.Prime) (k : ℕ) (h0 : 0 < k) (hk : k < p)
    (x y : ℤ) (h : x^2 + 2*y^2 = (p : ℤ)*k) : ∃ a b : ℤ, a^2 + 2*b^2 = p := by
  induction k using Nat.strong_induction_on generalizing x y with
  | h k ih =>
    by_cases hone : k = 1
    · exact ⟨x, y, by simpa [hone] using h⟩
    have kpos : 0 < (k : ℤ) := by exact_mod_cast h0
    obtain ⟨u,r,hx,hu⟩ := center x k kpos
    obtain ⟨v,s,hy,hv⟩ := center y k kpos
    subst x y
    let l : ℤ := p - 2 * (r*u + 2*s*v) - k * (r^2 + 2*s^2)
    have hl : u^2 + 2*v^2 = (k : ℤ)*l := by
      dsimp [l]
      linear_combination h
    have hl0 : 0 < l := by
      by_contra! hn
      have hn' := mul_nonpos_of_nonneg_of_nonpos kpos.le hn
      have hzu : u = 0 := by nlinarith [sq_nonneg v]
      have hzv : v = 0 := by nlinarith [sq_nonneg u]
      have hlz : l = 0 := (mul_eq_zero.mp (by rw [← hl, hzu, hzv]; norm_num :
        (k : ℤ)*l = 0)).resolve_left kpos.ne'
      have hd : (k : ℤ) ∣ p := by
        refine ⟨r^2+2*s^2, ?_⟩
        dsimp [l] at hlz
        rw [hzu, hzv] at hlz
        linear_combination hlz
      exact hone ((Nat.prime_def_lt.mp hp).2 k hk (by exact_mod_cast hd))
    have hlk : l < (k : ℤ) := by
      apply lt_of_mul_lt_mul_left _ kpos.le
      nlinarith
    have hll : (l.toNat : ℤ) = l := Int.toNat_of_nonneg hl0.le
    have hlt : l.toNat < k := by omega
    refine ih l.toNat hlt (by omega) (hlt.trans hk)
      (l + r*u + 2*s*v) (r*v-s*u) ?_
    rw [hll]
    have haux : (p : ℤ) = l + 2 * (r*u + 2*s*v) + k * (r^2 + 2*s^2) := by
      dsimp [l]
      ring
    linear_combination (r^2 + 2*s^2) * hl - l * haux

lemma prod_norm {a b : ℕ} (ha : ∃ u v : ℤ, u^2 + 2*v^2 = a)
    (hb : ∃ u v : ℤ, u^2 + 2*v^2 = b) :
    ∃ u v : ℤ, u^2 + 2*v^2 = ↑(a*b) := by
  obtain ⟨x,y,hx⟩ := ha
  obtain ⟨u,v,hu⟩ := hb
  refine ⟨x*u+2*y*v,x*v-y*u,?_⟩
  rw [Nat.cast_mul, ← hx, ← hu]
  ring

-- A root of minus two modulo p supplies the first multiple of p for descent.
lemma prime_norm {p : ℕ} (hp : p.Prime) (h5 : p % 8 ≠ 5) (h7 : p % 8 ≠ 7) :
    ∃ u v : ℤ, u^2 + 2*v^2 = p := by
  by_cases h2 : p = 2
  · exact ⟨0,1, by norm_num [h2]⟩
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  let : Fact p.Prime := ⟨hp⟩
  have h : IsSquare (-2 : ZMod p) := by
    rw [FiniteField.isSquare_neg_two_iff, ZMod.card]
    exact ⟨h5,h7⟩
  obtain ⟨x,hx⟩ := h
  have hd : p ∣ x.val^2 + 2 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, ZMod.natCast_zmod_val,
      Nat.cast_ofNat, sq, ← hx, neg_add_cancel]
  obtain ⟨k,hk⟩ := hd
  have hk0 : 0 < k := by by_contra! hh; rw [show k = 0 by omega, mul_zero] at hk; omega
  have hkp : k < p := by
    apply lt_of_mul_lt_mul_left _ hp.pos.le
    have hxx := x.val_lt
    nlinarith [Nat.mul_le_mul (show x.val+1 ≤ p by omega) (show x.val+1 ≤ p by omega)]
  refine descend hp k hk0 hkp (x.val : ℤ) 1 ?_
  rw [one_pow, mul_one]
  exact_mod_cast hk

-- Combine split prime powers and squares of the remaining primes.
lemma of_even_inert {n : ℕ}
    (h : ∀ p : ℕ, p.Prime → p % 8 = 5 ∨ p % 8 = 7 → Even (n.factorization p)) :
    ∃ u v : ℤ, u^2 + 2*v^2 = n := by
  by_cases hz : n = 0
  · exact ⟨0,0,by simp [hz]⟩
  have one : ∃ u v : ℤ, u^2 + 2*v^2 = ((1 : ℕ) : ℤ) := ⟨1,0,by norm_num⟩
  suffices hprod : ∃ u v : ℤ, u^2 + 2*v^2 =
      ((n.factorization.prod (fun p e => p^e) : ℕ) : ℤ) by
    rwa [Nat.prod_factorization_pow_eq_self hz] at hprod
  unfold Finsupp.prod
  apply Finset.prod_induction _ (fun m : ℕ => ∃ u v : ℤ, u^2 + 2*v^2 = m)
    (fun _ _ => prod_norm) one
  intro p hmem
  change ∃ u v : ℤ, u^2 + 2*v^2 = ((p^n.factorization p : ℕ) : ℤ)
  rw [Nat.support_factorization] at hmem
  have hp := Nat.prime_of_mem_primeFactors hmem
  by_cases hh : p % 8 = 5 ∨ p % 8 = 7
  · obtain ⟨e,he⟩ := h p hp hh
    refine ⟨(p : ℤ)^e, 0, ?_⟩
    rw [he, pow_add, Nat.cast_mul, Nat.cast_pow]
    ring
  · push Not at hh
    have hp' := prime_norm hp hh.1 hh.2
    generalize n.factorization p = e
    induction e with
    | zero => simpa using one
    | succ e ih =>
      rw [pow_succ]
      exact prod_norm ih hp'

-- All four coordinates lie in the finite interval from zero to n.
lemma positive {n : ℕ} (h : ∃ x y z w : ℕ, P n x y z w) : 0 < a n := by
  have f := Set.finite_Iic n
  have hf : {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite := by
    apply (f.prod (f.prod (f.prod f))).subset
    rintro ⟨x,y,z,w⟩ hp
    change P n x y z w at hp
    have e := hp.2.2
    change x ≤ n ∧ y ≤ n ∧ z ≤ n ∧ w ≤ n
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  obtain ⟨x,y,z,w,hp⟩ := h
  exact (Set.ncard_pos hf).2 ⟨(x,y,z,w),hp⟩

lemma scale {n : ℕ} (h : ∃ x y z w : ℕ, P n x y z w) :
    ∃ x y z w : ℕ, P (16*n) x y z w := by
  obtain ⟨x,y,z,w,⟨r,hr⟩,⟨s,hs⟩,hsum⟩ := h
  refine ⟨4*x,4*y,4*z,4*w,⟨2*r,by rw [hr]; ring⟩,⟨2*s,?_⟩,?_⟩
  · push_cast
    linear_combination 4*hs
  · linear_combination 16*hsum

lemma lift_all (h : ∀ n : ℕ, ¬ 16 ∣ n → ∃ x y z w : ℕ, P n x y z w) (n : ℕ) :
    ∃ x y z w : ℕ, P n x y z w := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 0
    · exact ⟨0,0,0,0,⟨0,rfl⟩,⟨0,by norm_num⟩,by simp [hz]⟩
    by_cases hd : 16 ∣ n
    · obtain ⟨m,rfl⟩ := hd
      exact scale (ih m (by omega))
    exact h n hd

-- The residual equation forces the parity needed to halve the sum and difference.
lemma recover {n t : ℕ} (d b s w : ℤ) (hb : 49*(t : ℤ)^2+48*d = b^2)
    (hs : d^2 ≤ s^2) (hm : 2*(n : ℤ) = 2*(t : ℤ)^4 + d^2 + s^2 + 2*w^2) :
    ∃ x y z w : ℕ, P n x y z w := by
  have hab := sq_abs s
  have hd : -|s| ≤ d ∧ d ≤ |s| := by
    constructor <;> nlinarith [abs_nonneg s]
  have he : Even ((|s|+d)^2) := by
    refine ⟨(n : ℤ) - (t : ℤ)^4 - w^2 + |s| * d, ?_⟩
    linear_combination hab - hm
  obtain ⟨y,hy⟩ := (Int.even_pow.mp he).1
  let z := |s| - y
  have hy' : (y.toNat : ℤ) = y := Int.toNat_of_nonneg (by omega)
  have hz' : (z.toNat : ℤ) = z := Int.toNat_of_nonneg (by dsimp [z]; omega)
  have hdiff : y-z = d := by dsimp [z]; omega
  have hsum : y+z = |s| := by dsimp [z]; ring
  refine ⟨t^2,y.toNat,z.toNat,w.natAbs,⟨t,sq t⟩,⟨b,?_⟩,?_⟩
  · push_cast
    rw [hy',hz',hdiff,hb,sq b]
  · apply Int.ofNat_inj.mp
    push_cast
    rw [hy',hz',sq_abs]
    have hv : (y+z)^2 = s^2 := by rw [hsum,hab]
    have hu : (y-z)^2 = d^2 := by rw [hdiff]
    linarith

-- Choosing signs makes the real part of the product large enough.
lemma rotate {m i j : ℕ} (hm : ∃ u v : ℤ, u^2+2*v^2 = m) :
    ∃ s w : ℤ, min ((i : ℤ)^2) (2*j^2 : ℤ) * m ≤ s^2 ∧
      s^2 + 2*w^2 = ((i : ℤ)^2+2*j^2)*m := by
  obtain ⟨u,v,hu⟩ := hm
  refine ⟨i*|u|+2*j*|v|,i*|v|-j*|u|,?_,?_⟩
  · rw [← hu, ← sq_abs u, ← sq_abs v]
    have h1 := mul_le_mul_of_nonneg_right (min_le_left ((i : ℤ)^2) (2*j^2 : ℤ)) (sq_nonneg |u|)
    have h2 := mul_le_mul_of_nonneg_right (min_le_right ((i : ℤ)^2) (2*j^2 : ℤ)) (sq_nonneg |v|)
    nlinarith [show 0 ≤ (i : ℤ)*j*|u| * |v| by positivity]
  · rw [← hu, ← sq_abs u, ← sq_abs v]
    ring

lemma mod_eight {p r : ℕ} (hp : p % 8 = 5 ∨ p % 8 = 7) (hr : r%8 = 1 ∨ r%8 = 3)
    (u v : ℤ) (he : (r : ℤ) = p*(u^2 + 2*v^2)) : False := by
  have h : ∀ a b x y : ZMod 8, (a = 5 ∨ a = 7) → (b = 1 ∨ b = 3) →
      b ≠ a*(x^2+2*y^2) := by decide +kernel
  apply h p r u v
  · rw [← ZMod.natCast_mod p 8]
    rcases hp with hp|hp <;> norm_num [hp]
  · rw [← ZMod.natCast_mod r 8]
    rcases hr with hr|hr <;> norm_num [hr]
  · have aux := congrArg (fun x : ℤ => (x : ZMod 8)) he
    push_cast at aux
    exact aux

-- A single odd inert valuation would contradict the odd part modulo eight.
lemma second_inert {m p : ℕ}
    (ho : ∃ k r : ℕ, m = 2^k*r ∧ (r%8 = 1 ∨ r%8 = 3))
    (hp : p.Prime) (hi : p%8 = 5 ∨ p%8 = 7) (he : ¬ Even (m.factorization p)) :
    ∃ q : ℕ, q.Prime ∧ (q%8 = 5 ∨ q%8 = 7) ∧ q ≠ p ∧ ¬ Even (m.factorization q) := by
  by_contra! h
  obtain ⟨k,r,hmr,hr⟩ := ho
  have hd : p ∣ m := Nat.dvd_of_factorization_pos (fun h0 => he (by simp [h0]))
  rw [hmr] at hd
  have hpr : p ∣ r := (hp.dvd_mul.mp hd).resolve_left (by
    intro hk
    have := (Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow hk)
    omega)
  obtain ⟨a,ha⟩ := hpr
  have ha0 : a ≠ 0 := by intro heq; rw [heq,mul_zero] at ha; omega
  have hf (q : ℕ) (hq : q%8 = 5 ∨ q%8 = 7) :
      m.factorization q = (if p = q then 1 else 0) + a.factorization q := by
    have hq' : 2 ≠ q := by omega
    rw [hmr,ha,Nat.factorization_mul (pow_ne_zero k (by decide)) (mul_ne_zero hp.ne_zero ha0),
      Nat.factorization_mul hp.ne_zero ha0, Nat.factorization_pow,
      Nat.prime_two.factorization, hp.factorization]
    simp [Finsupp.single_apply,hq']
  have hg : ∀ q : ℕ, q.Prime → q%8 = 5 ∨ q%8 = 7 → Even (a.factorization q) := by
    intro q hq hqi
    by_cases hqp : q = p
    · subst q
      rw [hf p hi, if_pos rfl, Nat.even_iff] at he
      rw [Nat.even_iff]
      omega
    · have hqe := h q hq hqi hqp
      simpa [hf q hqi, Ne.symm hqp] using hqe
  obtain ⟨u,v,hu⟩ := of_even_inert hg
  apply mod_eight hi hr u v
  rw [hu,ha,Nat.cast_mul]

-- Use the product bound or the gap above twice the preceding square.
lemma angle {m n t i j : ℕ} {b d : ℤ}
    (hb : 49*(t : ℤ)^2+48*d = b^2)
    (he : 2*(n : ℤ) = 2*(t : ℤ)^4 + d^2 + ((i : ℤ)^2 + 2*j^2)*m)
    (ha : (d^2 ≤ (i : ℤ)^2*m ∧ d^2 ≤ 2*(j : ℤ)^2*m) ∨
      (i = 1 ∧ j = 0 ∧ d^2 + 2*(Nat.sqrt (m / 2) : ℤ)^2 ≤ m))
    (hg : ∀ p : ℕ, p.Prime → p % 8 = 5 ∨ p % 8 = 7 → Even (m.factorization p)) :
    ∃ x y z w : ℕ, P n x y z w := by
  have hn := of_even_inert hg
  rcases ha with ⟨h1,h2⟩ | ⟨rfl,rfl,h3⟩
  · obtain ⟨s,w,hbnd,hm⟩ := rotate (i:=i) (j:=j) hn
    apply recover d b s w hb
    · apply le_trans _ hbnd
      rcases min_choice ((i : ℤ)^2) (2*(j : ℤ)^2) with h|h
      · rwa [h]
      · rwa [h]
    · linear_combination he - hm
  · obtain ⟨u,v,hm⟩ := hn
    have hv : 2*(v.natAbs : ℤ)^2 ≤ m := by
      rw [Int.natAbs_sq]
      nlinarith [sq_nonneg u]
    have hv' : 2*v.natAbs^2 ≤ m := by exact_mod_cast hv
    have hv'' : v.natAbs ≤ Nat.sqrt (m/2) := Nat.le_sqrt.mpr (by rw [← sq]; omega)
    have hs : |v| ≤ (Nat.sqrt (m/2) : ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hv''
    apply recover d b u v hb
    · nlinarith [sq_abs v,abs_nonneg v]
    · norm_num at he
      linarith

-- If every survivor failed, two large distinct inert factors would account for each one.
lemma isolate {n : ℕ} {A : Set ℕ} (hf : A.Finite)
    (hm : ∀ m ∈ A, ∃ k r : ℕ, m = 2^k*r ∧ (r%8 = 1 ∨ r%8 = 3))
    (hl : 5 * A.ncard < 8 * {m ∈ A | ∀ p : ℕ, p.Prime → p%8 = 5 ∨ p%8 = 7 →
      p^4 ≤ 2*n → Even (m.factorization p)}.ncard)
    (hu : 8 * {m ∈ A | ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧
      (p%8 = 5 ∨ p%8 = 7) ∧ (q%8 = 5 ∨ q%8 = 7) ∧ 2*n < p^4 ∧ 2*n < q^4 ∧
      p*q ∣ m}.ncard ≤ 5 * A.ncard) :
    ∃ m ∈ A, ∀ p : ℕ, p.Prime → p%8 = 5 ∨ p%8 = 7 → Even (m.factorization p) := by
  by_contra! h
  have hsub : {m ∈ A | ∀ p : ℕ, p.Prime → p%8 = 5 ∨ p%8 = 7 →
      p^4 ≤ 2*n → Even (m.factorization p)} ⊆
      {m ∈ A | ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧
      (p%8 = 5 ∨ p%8 = 7) ∧ (q%8 = 5 ∨ q%8 = 7) ∧ 2*n < p^4 ∧ 2*n < q^4 ∧
      p*q ∣ m} := by
    rintro m ⟨hmem,hsmall⟩
    obtain ⟨p,hp,hi,he⟩ := h m hmem
    obtain ⟨q,hq,hj,hqp,he'⟩ := second_inert (hm m hmem) hp hi he
    refine ⟨hmem,p,q,hp,hq,Ne.symm hqp,hi,hj,
      lt_of_not_ge (fun hle => he (hsmall p hp hi hle)),
      lt_of_not_ge (fun hle => he' (hsmall q hq hj hle)),?_⟩
    apply ((Nat.coprime_primes hp hq).mpr (Ne.symm hqp)).mul_dvd_of_dvd_of_dvd
    · exact Nat.dvd_of_factorization_pos (fun h0 => he (by simp [h0]))
    · exact Nat.dvd_of_factorization_pos (fun h0 => he' (by simp [h0]))
  have hcard := Set.ncard_le_ncard hsub (hf.subset (fun _ he => he.1))
  exact (not_lt_of_ge ((Nat.mul_le_mul_left 8 hcard).trans hu)) hl

lemma explicit_tuple {n : ℕ} (t y z w b : ℕ)
    (hb : 49*t^2 + 48*y = b^2 + 48*z) (hn : t^4 + y^2 + z^2 + w^2 = n) :
    ∃ x y z w : ℕ, P n x y z w := by
  refine ⟨t^2,y,z,w,⟨t,sq t⟩,⟨b,?_⟩,?_⟩
  · have h : 49*(t : ℤ)^2 + 48*y = (b : ℤ)^2 + 48*z := by exact_mod_cast hb
    push_cast
    linear_combination h
  · rw [← pow_mul]
    exact hn

-- These cases have direct witnesses without any counting estimate.
lemma exceptional {n : ℕ} (he : n ∈
    ([47,79,151,159,206,236,281,311,383,463,533,599,869,1039,1961,3320,
       3743,5048,9343,10991,11071,13496,16703,26021,33848,72143,73247,74231,117791] : List ℕ)) :
    ∃ x y z w : ℕ, P n x y z w := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact explicit_tuple 1 6 1 3 17 (by decide) (by decide)
  · exact explicit_tuple 1 7 2 5 17 (by decide) (by decide)
  · exact explicit_tuple 1 5 5 10 7 (by decide) (by decide)
  · exact explicit_tuple 1 11 6 1 17 (by decide) (by decide)
  · exact explicit_tuple 0 13 1 6 24 (by decide) (by decide)
  · exact explicit_tuple 0 10 10 6 0 (by decide) (by decide)
  · exact explicit_tuple 0 10 10 9 0 (by decide) (by decide)
  · exact explicit_tuple 1 6 7 15 1 (by decide) (by decide)
  · exact explicit_tuple 1 11 6 15 17 (by decide) (by decide)
  · exact explicit_tuple 3 6 15 11 3 (by decide) (by decide)
  · exact explicit_tuple 1 18 8 12 23 (by decide) (by decide)
  · exact explicit_tuple 1 11 6 21 17 (by decide) (by decide)
  · exact explicit_tuple 1 16 6 24 23 (by decide) (by decide)
  · exact explicit_tuple 1 22 23 5 1 (by decide) (by decide)
  · exact explicit_tuple 0 26 14 33 24 (by decide) (by decide)
  · exact explicit_tuple 2 18 8 54 26 (by decide) (by decide)
  · exact explicit_tuple 1 18 13 57 17 (by decide) (by decide)
  · exact explicit_tuple 2 26 0 66 38 (by decide) (by decide)
  · exact explicit_tuple 1 77 58 7 31 (by decide) (by decide)
  · exact explicit_tuple 1 51 17 90 41 (by decide) (by decide)
  · exact explicit_tuple 1 58 59 65 1 (by decide) (by decide)
  · exact explicit_tuple 2 50 24 102 38 (by decide) (by decide)
  · exact explicit_tuple 1 5 6 129 1 (by decide) (by decide)
  · exact explicit_tuple 0 71 44 138 36 (by decide) (by decide)
  · exact explicit_tuple 2 62 42 168 34 (by decide) (by decide)
  · exact explicit_tuple 1 23 18 267 17 (by decide) (by decide)
  · exact explicit_tuple 1 123 111 214 25 (by decide) (by decide)
  · exact explicit_tuple 1 54 5 267 49 (by decide) (by decide)
  · exact explicit_tuple 1 175 126 267 49 (by decide) (by decide)

-- Use the smaller prime p when p cubed is at most m. Otherwise switch to k.
lemma switch_divisor {n : ℕ} {A : Set ℕ} (hf : A.Finite) (hm : ∀ m ∈ A, 0 < m)
    (hu : let D := {m ∈ A | ∃ p : ℕ, p.Prime ∧ (p%8 = 5 ∨ p%8 = 7) ∧
      2*n < p^4 ∧ p^3 ≤ m ∧ p ∣ m}
    let R := {m ∈ A | ∃ p q k : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧
      (p%8 = 5 ∨ p%8 = 7) ∧ (q%8 = 5 ∨ q%8 = 7) ∧ 2*n < p^4 ∧ m < p^3 ∧
      k^3 < m ∧ m = k*(p*q)}
    8 * (D.ncard + R.ncard) ≤ 5 * A.ncard) :
    8 * {m ∈ A | ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧
      (p%8 = 5 ∨ p%8 = 7) ∧ (q%8 = 5 ∨ q%8 = 7) ∧ 2*n < p^4 ∧ 2*n < q^4 ∧
      p*q ∣ m}.ncard ≤ 5 * A.ncard := by
  let D := {m ∈ A | ∃ p : ℕ, p.Prime ∧ (p%8 = 5 ∨ p%8 = 7) ∧
      2*n < p^4 ∧ p^3 ≤ m ∧ p ∣ m}
  let R := {m ∈ A | ∃ p q k : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧
      (p%8 = 5 ∨ p%8 = 7) ∧ (q%8 = 5 ∨ q%8 = 7) ∧ 2*n < p^4 ∧ m < p^3 ∧
      k^3 < m ∧ m = k*(p*q)}
  change 8 * (D.ncard + R.ncard) ≤ 5 * A.ncard at hu
  have aux {m p q : ℕ} (ha : m ∈ A) (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
      (hi : p%8 = 5 ∨ p%8 = 7) (hj : q%8 = 5 ∨ q%8 = 7)
      (ht : 2*n < p^4) (hd : p*q ∣ m) : m ∈ D ∪ R := by
    by_cases hle : p^3 ≤ m
    · exact Or.inl ⟨ha,p,hp,hi,ht,hle,dvd_trans (dvd_mul_right p q) hd⟩
    obtain ⟨k,hk⟩ := hd
    rw [mul_comm] at hk
    have hk0 : 0 < k := by
      have := hm m ha
      by_contra! h0
      simp [show k = 0 by omega] at hk
      omega
    have hkp : k < p := by
      by_contra! h
      apply hle
      rw [hk]
      calc p^3 = p*(p*p) := by ring
           _ ≤ k*(p*q) := by gcongr
    refine Or.inr ⟨ha,p,q,k,hp,hq,hpq,hi,hj,ht,lt_of_not_ge hle,?_,hk⟩
    rw [hk]
    calc k^3 = k*(k*k) := by ring
         _ < k*(p*q) := by gcongr; omega
  have hs : {m ∈ A | ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧
      (p%8 = 5 ∨ p%8 = 7) ∧ (q%8 = 5 ∨ q%8 = 7) ∧ 2*n < p^4 ∧ 2*n < q^4 ∧
      p*q ∣ m} ⊆ D ∪ R := by
    rintro m ⟨h,p,q,hp,hq,hne,hi,hj,ht,ht',hd⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact aux h hp hq hlt hi hj ht hd
    · exact aux h hq hp hgt hj hi ht' (by rwa [mul_comm])
  have hf' : (D ∪ R).Finite := hf.subset (by
    rintro m (h | h) <;> exact h.1)
  have hcard := (Set.ncard_le_ncard hs hf').trans (Set.ncard_union_le D R)
  exact (Nat.mul_le_mul_left 8 hcard).trans hu

theorem main : H1 → H2 → OMA.R_oeis_a282013_R1.H1 := by
  intro h₁ h₂ n
  apply positive
  refine lift_all ?_ n
  intro r hr
  by_cases he : r ∈
    ([47,79,151,159,206,236,281,311,383,463,533,599,869,1039,1961,3320,
       3743,5048,9343,10991,11071,13496,16703,26021,33848,72143,73247,74231,117791] : List ℕ)
  · exact exceptional he
  have hl := h₁ r hr
  have hu := switch_divisor (n:=r) (A:=_) (by
      apply (Set.finite_Iic (2*r)).subset
      exact fun m h => h.2.1)
    (fun m h => h.1) (h₂ r hr he)
  have take := isolate (n:=r) (A:=_) (by
      apply (Set.finite_Iic (2*r)).subset
      exact fun m h => h.2.1)
    (fun m h => h.2.2.1) hl hu
  obtain ⟨m,hm,hg⟩ := take
  obtain ⟨t,i,j,b,d,_,hb,ht,hangle⟩ := hm.2.2.2.1
  exact angle hb ht hangle hg

end OMA.R_oeis_a282013_R1_H1_R2
