import OMAStatements.S_mo_258440_c2

open Finset

namespace BlockMoments

variable {V : Type} [DecidableEq V]

noncomputable def F (x : V → ℝ) (B : Finset V) (n : ℕ) : ℝ :=
  (n.factorial : ℝ) * ∑ T ∈ B.powersetCard n, ∏ i ∈ T, x i

lemma pick (x : V → ℝ) (B : Finset V) (n : ℕ) (i : V) (hi : i ∈ B) :
    (∑ T ∈ (B.powersetCard (n+1)).filter (i ∈ ·), ∏ j ∈ T, x j) =
    x i * ∑ T ∈ (B.erase i).powersetCard n, ∏ j ∈ T, x j := by
  rw [mul_sum]
  symm
  refine sum_bij' (fun T _ => insert i T) (fun T _ => T.erase i) ?_ ?_ ?_ ?_ ?_
  · intro T h
    obtain ⟨hT, hc⟩ := mem_powersetCard.mp h
    have hn := notMem_mono hT (notMem_erase i B)
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hi (hT.trans (erase_subset _ _)),
      by rw [card_insert_of_notMem hn, hc]⟩, mem_insert_self _ _⟩
  · intro T h
    obtain ⟨hT, hiT⟩ := mem_filter.mp h
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp hT
    exact mem_powersetCard.mpr ⟨erase_subset_erase i hs, by rw [card_erase_of_mem hiT, hc]; omega⟩
  · intro T h
    exact erase_insert (notMem_mono (mem_powersetCard.mp h).1 (notMem_erase i B))
  · intro T h
    exact insert_erase (mem_filter.mp h).2
  · intro T h
    exact (prod_insert (notMem_mono (mem_powersetCard.mp h).1 (notMem_erase i B))).symm

lemma step (x : V → ℝ) (B : Finset V) (n : ℕ) :
    F x B (n+1) = ∑ i ∈ B, x i * F x (B.erase i) n := by
  unfold F
  have h : (∑ i ∈ B, x i * ∑ T ∈ (B.erase i).powersetCard n, ∏ j ∈ T, x j) =
      ((n:ℝ)+1) * ∑ T ∈ B.powersetCard (n+1), ∏ j ∈ T, x j := by
    trans ∑ i ∈ B, ∑ T ∈ B.powersetCard (n+1), if i ∈ T then ∏ j ∈ T, x j else 0
    · exact sum_congr rfl fun i hi => by rw [← sum_filter, pick x B n i hi]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun T hT => ?_
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp hT
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hs, sum_const, nsmul_eq_mul, hc]
    push_cast
    rfl
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_comm _ (n.factorial : ℝ),
    mul_assoc, ← h, mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

lemma eraseF (x : V → ℝ) (B : Finset V) (n : ℕ) (i : V) (hi : i ∈ B) :
    F x B (n+1) - F x (B.erase i) (n+1) =
      ((n:ℝ)+1) * x i * F x (B.erase i) n := by
  have e : (B.powersetCard (n+1)).filter (i ∉ ·) = (B.erase i).powersetCard (n+1) := by
    ext T
    simp only [mem_filter, mem_powersetCard, subset_erase]
    tauto
  have h := sum_filter_add_sum_filter_not (B.powersetCard (n+1)) (i ∈ ·)
    (fun T => ∏ j ∈ T, x j)
  rw [pick x B n i hi, e] at h
  unfold F
  rw [← h, Nat.factorial_succ]
  push_cast
  ring

lemma recur (x : V → ℝ) (B : Finset V) (n : ℕ) :
    F x B (n+2) = (∑ i ∈ B, x i) * F x B (n+1) -
      ((n:ℝ)+1) * ∑ i ∈ B, x i ^ 2 * F x (B.erase i) n := by
  rw [step x B (n+1), sum_mul, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  linear_combination -x i * eraseF x B n i hi

/- F is the sum over ordered samples without replacement. Replacing it
by the ordinary power costs two degrees and one sum of squares. -/
def Estimate (n : ℕ) (C : ℝ) : Prop :=
  ∀ {V : Type} [DecidableEq V] (x : V → ℝ) (B : Finset V) (D : ℝ),
    0 < D → |∑ i ∈ B, x i| ≤ D → (∑ i ∈ B, x i ^ 2) ≤ D ^ 2 →
    |F x B n - (∑ i ∈ B, x i) ^ n| * D ^ 2 ≤ C * (∑ i ∈ B, x i ^ 2) * D ^ n

lemma bound {n : ℕ} {C : ℝ} (hc : 1 ≤ C) (he : Estimate n C)
    (x : V → ℝ) (B : Finset V) (D : ℝ)
    (hd : 0 < D) (hs : |∑ i ∈ B, x i| ≤ D) (hq : (∑ i ∈ B, x i ^ 2) ≤ D ^ 2) :
    |F x B n| ≤ (C+1) * D ^ n := by
  have hc' : 0 < C := by linarith
  have h := he x B D hd hs hq
  have h' : |F x B n - (∑ i ∈ B, x i) ^ n| ≤ C * D ^ n := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hd)
    calc
      _ ≤ _ := h
      _ ≤ C * D ^ 2 * D ^ n := by gcongr
      _ = _ := by ring
  calc
    _ ≤ |F x B n - (∑ i ∈ B, x i) ^ n| + |(∑ i ∈ B, x i) ^ n| := by simpa only [sub_zero] using abs_sub_le (F x B n) ((∑ i ∈ B, x i) ^ n) 0
    _ ≤ C * D ^ n + D ^ n := by rw [abs_pow]; gcongr
    _ = _ := by ring

lemma estimate (n : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ Estimate n C := by
  induction n using Nat.twoStepInduction with
  | zero =>
    refine ⟨1, le_rfl, ?_⟩
    intro V _ x B D hd hs hq
    simp [F]
    positivity
  | one =>
    refine ⟨1, le_rfl, ?_⟩
    intro V _ x B D hd hs hq
    rw [step x B 0]
    simp [F]
    positivity
  | more n ih ih' =>
    obtain ⟨C, hc, he⟩ := ih
    obtain ⟨E, hdE, he'⟩ := ih'
    have hc' : 0 < C := by linarith
    refine ⟨E + ((n:ℝ)+1) * (C+1) * 2^n, hdE.trans (le_add_of_nonneg_right (by positivity)), ?_⟩
    intro V _ x B D hd hs hq
    let S := ∑ i ∈ B, x i
    let Q := ∑ i ∈ B, x i ^ 2
    let L := ∑ i ∈ B, x i ^ 2 * F x (B.erase i) n
    have hL : |L| ≤ Q * ((C+1) * (2*D)^n) := by
      unfold L Q
      refine (abs_sum_le_sum_abs _ _).trans ?_
      rw [sum_mul]
      refine sum_le_sum fun i hi => ?_
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply bound hc he _ _ _ (by positivity)
      · have hxi : |x i| ≤ D := by
          have h := (single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg _) hi).trans hq
          exact le_of_sq_le_sq (by rwa [sq_abs]) hd.le
        rw [sum_erase_eq_sub hi]
        exact (abs_sub _ _).trans (by linarith)
      · have h := sum_le_sum_of_subset_of_nonneg (f := fun j => x j ^ 2)
          (erase_subset i B) (fun _ _ _ => sq_nonneg _)
        exact h.trans (hq.trans (by nlinarith))
    have hE := he' x B D hd hs hq
    change |F x B (n+1) - S ^ (n+1)| * D^2 ≤ E * Q * D ^ (n+1) at hE
    change |F x B (n+2) - S ^ (n+2)| * D^2 ≤ _ * Q * D ^ (n+2)
    rw [recur, pow_succ' S (n+1)]
    change |S * F x B (n+1) - ((n:ℝ)+1) * L - S * S^(n+1)| * D^2 ≤ _
    rw [sub_right_comm, ← mul_sub]
    calc
      _ ≤ (|S * (F x B (n+1) - S^(n+1))| + |((n:ℝ)+1) * L|) * D^2 := by
        gcongr
        exact abs_sub _ _
      _ = |S| * (|F x B (n+1) - S^(n+1)| * D^2) + ((n:ℝ)+1) * |L| * D^2 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ (n:ℝ)+1 by positivity)]
        ring
      _ ≤ D * (E * Q * D^(n+1)) + ((n:ℝ)+1) * (Q * ((C+1) * (2*D)^n)) * D^2 := by
        gcongr
      _ = _ := by rw [mul_pow]; ring

lemma lower {s : ℕ} {C : ℝ} (hc : 1 ≤ C) (he : Estimate (2*s) C)
    (x : V → ℝ) (B : Finset V) (M : ℝ) (hm : 1 ≤ M)
    (h : (∑ i ∈ B, x i ^ 2) ≤ (∑ i ∈ B, x i) + 2*M) :
    -((C+1) * (C*(C+4))^s * M^s) ≤ F x B (2*s) := by
  let S := ∑ i ∈ B, x i
  let Q := ∑ i ∈ B, x i ^ 2
  have hq : 0 ≤ Q := sum_nonneg fun _ _ => sq_nonneg _
  have hc' : 0 < C := by linarith
  have hm' : 0 < M := by linarith
  change Q ≤ S + 2*M at h
  have hqc : Q ≤ C*Q := le_mul_of_one_le_left hq hc
  by_cases hs : S^2 ≤ C*Q
  · have hQ : Q ≤ (C+4)*M := by
      have h' : 2*S ≤ Q+C := by
        by_contra! hn
        nlinarith [sq_nonneg (Q-C), mul_pos (sub_pos.mpr hn)
          (show 0 < 2*S + (Q+C) by linarith)]
      nlinarith
    let D := Real.sqrt (C*(C+4)*M)
    have hd : 0 < D := by unfold D; positivity
    have heq : D^2 = C*(C+4)*M := Real.sq_sqrt (by positivity)
    have ht : C*Q ≤ D^2 := by rw [heq, mul_assoc]; gcongr
    have hS : |S| ≤ D := le_of_sq_le_sq (by rw [sq_abs]; exact hs.trans ht) hd.le
    have hb := (abs_le.mp (bound hc he x B D hd hS (hqc.trans ht))).1
    rwa [pow_mul, heq, mul_pow (C*(C+4)) M, ← mul_assoc] at hb
  · have ht : C*Q < S^2 := lt_of_not_ge hs
    have hp : 0 < |S| := abs_pos.mpr (by intro h0; rw [h0] at ht; nlinarith)
    have heq : |S|^(2*s) = S^(2*s) := by rw [pow_mul, sq_abs, pow_mul]
    have hb := he x B |S| hp le_rfl (by rw [sq_abs]; exact hqc.trans ht.le)
    change |F x B (2*s) - S^(2*s)| * |S|^2 ≤ C*Q * |S|^(2*s) at hb
    have h1 : |F x B (2*s) - S^(2*s)| ≤ S^(2*s) := by
      apply le_of_mul_le_mul_right _ (sq_pos_of_pos hp)
      rw [← heq] at hb ⊢
      exact hb.trans (by rw [mul_comm (|S| ^ (2*s)), sq_abs]; gcongr)
    have := (abs_le.mp h1).1
    exact le_trans (neg_nonpos.mpr (by positivity)) (by linarith)

omit [DecidableEq V] in
lemma constantF {x : V → ℝ} {B : Finset V} {a : ℝ}
    (hx : ∀ i ∈ B, x i = a) (n : ℕ) :
    F x B n = (B.card.descFactorial n : ℝ) * a ^ n := by
  unfold F
  have e : ∀ T ∈ B.powersetCard n, (∏ i ∈ T, x i) = a ^ n := by
    intro T hT
    obtain ⟨ht, he⟩ := mem_powersetCard.mp hT
    rw [prod_congr rfl (g := fun _ => a) (fun i hi => hx i (ht hi)), prod_const, he]
  rw [sum_congr rfl e, sum_const, nsmul_eq_mul, card_powersetCard,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_assoc]

lemma countF {I : Type} (U : Finset V) (J : Finset I) (B : I → Finset V)
    {n l : ℕ} (hB : ∀ i ∈ J, B i ⊆ U)
    (h : ∀ T ∈ U.powersetCard n, (J.filter (fun i => T ⊆ B i)).card = l)
    (x : V → ℝ) :
    (∑ i ∈ J, F x (B i) n) = (l:ℝ) * F x U n := by
  unfold F
  rw [← mul_sum, mul_left_comm (l:ℝ)]
  congr 1
  trans ∑ i ∈ J, ∑ T ∈ U.powersetCard n, if T ⊆ B i then ∏ j ∈ T, x j else 0
  · refine sum_congr rfl fun i hi => ?_
    rw [← sum_filter]
    have e : (U.powersetCard n).filter (· ⊆ B i) = (B i).powersetCard n := by
      ext T
      simp only [mem_filter, mem_powersetCard]
      exact ⟨fun a => ⟨a.2, a.1.2⟩, fun a => ⟨⟨a.1.trans (hB i hi), a.2⟩, a.1⟩⟩
    rw [e]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun T hT => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, h T hT]

lemma desc (a n : ℕ) (h : n ≤ a) :
    (a:ℝ)^n ≤ ((n:ℝ)+1)^n * a.descFactorial n := by
  have ht : a ≤ (n+1) * (a+1-n) := by
    have : a+1-n+n = a+1 := by omega
    nlinarith [Nat.mul_le_mul_left n (show 1 ≤ a+1-n by omega)]
  norm_cast
  calc
    _ ≤ ((n+1) * (a+1-n))^n := Nat.pow_le_pow_left ht _
    _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial _ _)

variable {I : Type}

lemma countBound (U : Finset V) (J : Finset I) (B : I → Finset V)
    {n l k : ℕ} (hu : n ≤ U.card) (hB : ∀ i ∈ J, B i ⊆ U)
    (hk : ∀ i ∈ J, (B i).card ≤ k)
    (h : ∀ T ∈ U.powersetCard n, (J.filter (fun i => T ⊆ B i)).card = l) :
    (l:ℝ) * (U.card:ℝ)^n ≤ ((n:ℝ)+1)^n * (J.card:ℝ) * (k:ℝ)^n := by
  have hc := countF U J B hB h (fun _ => 1)
  have hc' (A : Finset V) : F (fun _ => 1) A n = (A.card.descFactorial n : ℝ) := by
    rw [constantF (a := 1) (fun _ _ => rfl), one_pow, mul_one]
  simp_rw [hc'] at hc
  calc
    _ ≤ (l:ℝ) * (((n:ℝ)+1)^n * U.card.descFactorial n) :=
      mul_le_mul_of_nonneg_left (desc _ _ hu) (by positivity)
    _ = ((n:ℝ)+1)^n * (∑ i ∈ J, ((B i).card.descFactorial n : ℝ)) := by
      rw [mul_left_comm, hc]
    _ ≤ ((n:ℝ)+1)^n * (∑ _i ∈ J, (k:ℝ)^n) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine sum_le_sum fun i hi => ?_
      exact_mod_cast ((B i).card.descFactorial_le_pow n).trans (Nat.pow_le_pow_left (hk i hi) n)
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_assoc]

/- Center the indicator of a largest block A on the whole point set.
On A all terms are ≥ 1/3. On any block the second moment is bounded
by the first moment plus twice the expected overlap with A at maximum size. -/
noncomputable def weight (A : Finset V) (p : ℝ) (j : V) : ℝ :=
  (if j ∈ A then 1 else 0) - p

lemma diag (A : Finset V) (p : ℝ) (hp : 3*p ≤ 2) (n : ℕ) (ha : n ≤ A.card) :
    (A.card:ℝ)^n ≤ (3*((n:ℝ)+1))^n * F (weight A p) A n := by
  rw [constantF (a := 1-p) (by intro i hi; simp [weight, hi]) n]
  calc
    _ ≤ _ := desc _ _ ha
    _ ≤ (((n:ℝ)+1)^n * A.card.descFactorial n) * (3*(1-p))^n :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))
    _ = _ := by rw [mul_pow, mul_pow]; ring

lemma total {s : ℕ} {C : ℝ} (hc : 1 ≤ C) (he : Estimate (2*s) C)
    (U A : Finset V) (ha : A ⊆ U) (hu : 0 < (U.card:ℝ))
    (p : ℝ) (hp : 0 ≤ p) (hp' : 3*p ≤ 2) (heq : p*U.card = A.card) :
    F (weight A p) U (2*s) ≤ (C+1)*(U.card:ℝ)^s := by
  have hz : (∑ j ∈ U, weight A p j) = 0 := by
    unfold weight
    rw [sum_sub_distrib, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr ha,
      sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_comm _ p, heq, sub_self]
  have hq : (∑ j ∈ U, weight A p j ^ 2) ≤ Real.sqrt (U.card:ℝ) ^ 2 := by
    rw [Real.sq_sqrt hu.le]
    calc
      _ ≤ ∑ _j ∈ U, (1:ℝ) := by
        refine sum_le_sum fun j _ => ?_
        unfold weight
        split <;> nlinarith
      _ = _ := by simp
  have hb := (abs_le.mp (bound hc he (weight A p) U (Real.sqrt U.card)
    (by positivity) (by rw [hz, abs_zero]; positivity) hq)).2
  rwa [pow_mul, Real.sq_sqrt hu.le] at hb

lemma other {s : ℕ} {C : ℝ} (hc : 1 ≤ C) (he : Estimate (2*s) C)
    (A D : Finset V) (hd : D.card ≤ A.card) (p : ℝ) (hp : 0 ≤ p)
    (hp' : 3*p ≤ 2) (hm : 1 ≤ p*A.card) :
    -((C+1) * (C*(C+4))^s * (p*A.card)^s) ≤ F (weight A p) D (2*s) := by
  apply lower hc he _ _ _ hm
  calc
    _ ≤ ∑ j ∈ D, (weight A p j + 2*p) := by
      refine sum_le_sum fun j _ => ?_
      unfold weight
      split <;> nlinarith
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul]
      have h : (D.card:ℝ) ≤ A.card := by exact_mod_cast hd
      nlinarith

lemma addLoss (J : Finset I) (f : I → ℝ) (L : ℝ) (hl : 0 ≤ L)
    (h : ∀ i ∈ J, -L ≤ f i) (a : I) (ha : a ∈ J) :
    f a ≤ (∑ i ∈ J, f i) + J.card * L := by
  have hh := single_le_sum (f := fun i => f i + L)
    (fun i hi => by linarith [h i hi]) ha
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at hh
  exact (le_add_of_nonneg_right hl).trans hh

/- The natural overlap scale is M = k²/u, where u is the number of
points and k the maximum block size. Counting handles M ≤ 1 on its own.
For M ≥ 1, the lower moment estimate costs only O_s(M^s) per block. -/
lemma combine (s : ℕ) (u k b l M H G P L : ℝ)
    (hu : 0 < u) (hb : 0 ≤ b) (hl : 1 ≤ l)
    (hm : 0 ≤ M) (hh : 0 < H) (hg : 0 < G) (hp : 0 < P) (hL : 0 < L)
    (heq : M*u = k^2)
    (hcount : l * u^(2*s) ≤ H * b * k^(2*s))
    (hdense : 1 ≤ M → k^(2*s) ≤ G * (l * (P*u^s) + b * (L*M^s))) :
    u^s ≤ (H + G*(P*H+L))*b := by
  have he : k^(2*s) = M^s * u^s := by rw [← mul_pow, heq, pow_mul]
  have h : l * u^s ≤ H*b*M^s := by
    rw [he, show 2*s = s+s by omega, pow_add, ← mul_assoc, ← mul_assoc] at hcount
    exact le_of_mul_le_mul_right hcount (by positivity)
  rcases le_total M 1 with hsmall | hbig
  · calc
      _ ≤ l * u^s := le_mul_of_one_le_left (by positivity) hl
      _ ≤ _ := h
      _ ≤ H*b := mul_le_of_le_one_right (by positivity) (pow_le_one₀ hm hsmall)
      _ ≤ _ := by rw [add_mul]; exact le_add_of_nonneg_right (by positivity)
  · apply le_of_mul_le_mul_right _ (show 0 < M^s by positivity)
    calc
      _ = k^(2*s) := by rw [he, mul_comm]
      _ ≤ _ := hdense hbig
      _ = G * (P * (l * u^s) + b * (L*M^s)) := by ring
      _ ≤ G * (P * (H*b*M^s) + b * (L*M^s)) := by gcongr
      _ = G*(P*H+L)*b*M^s := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left hh.le

lemma evenStrength (s : ℕ) (hs : 0 < s) :
    ∃ R : ℝ, 0 < R ∧ ∀ {V I : Type} [DecidableEq V]
      (U : Finset V) (J : Finset I) (B : I → Finset V) (l : ℕ),
      2*s ≤ U.card → 0 < l → (∀ i ∈ J, B i ⊆ U) →
      (∀ i ∈ J, 3 * (B i).card ≤ 2 * U.card) →
      (∀ T ∈ U.powersetCard (2*s), (J.filter (fun i => T ⊆ B i)).card = l) →
      (U.card:ℝ)^s ≤ R * J.card := by
  obtain ⟨C, hc, he⟩ := estimate (2*s)
  have hc' : 0 < C := by linarith
  let H := (((2*s:ℕ):ℝ)+1)^(2*s)
  let G := (3*(((2*s:ℕ):ℝ)+1))^(2*s)
  let P := C+1
  let L := (C+1)*(C*(C+4))^s
  have hh : 0 < H := by unfold H; positivity
  have hg : 0 < G := by unfold G; positivity
  have hp : 0 < P := by unfold P; positivity
  have hL : 0 < L := by unfold L; positivity
  refine ⟨H + G*(P*H+L), by positivity, ?_⟩
  intro V I _ U J B l hu hl hB hsize h
  obtain ⟨T, hT⟩ := powersetCard_nonempty.mpr hu
  obtain ⟨i, hi⟩ := card_pos.mp ((h T hT).symm ▸ hl :
    0 < (J.filter (fun i => T ⊆ B i)).card)
  obtain ⟨hiJ, hiT⟩ := mem_filter.mp hi
  obtain ⟨a, ha, hmax⟩ := J.exists_max_image (fun j => (B j).card) ⟨i, hiJ⟩
  let A := B a
  have hA : 2*s ≤ A.card := by
    rw [← (mem_powersetCard.mp hT).2]
    exact (card_le_card hiT).trans (hmax i hiJ)
  have hu' : 0 < (U.card:ℝ) := by exact_mod_cast (show 0 < U.card by omega)
  let p : ℝ := A.card / (U.card:ℝ)
  have hp0 : 0 ≤ p := by unfold p; positivity
  have hpU : p * U.card = A.card := div_mul_cancel₀ _ hu'.ne'
  have hp2 : 3*p ≤ 2 := by
    apply le_of_mul_le_mul_right _ hu'
    rw [mul_assoc, hpU]
    exact_mod_cast hsize a ha
  refine combine s U.card A.card J.card l (p*A.card) H G P L hu'
    (by positivity) (by exact_mod_cast hl) (by positivity) hh hg hp hL ?_
    (countBound U J B hu hB hmax h) ?_
  · rw [mul_right_comm, hpU, sq]
  intro hm
  let f := fun i => F (weight A p) (B i) (2*s)
  have hlower : ∀ i ∈ J, -(L*(p*A.card)^s) ≤ f i :=
    fun i hi => other hc he A (B i) (hmax i hi) p hp0 hp2 hm
  have hsum : (∑ i ∈ J, f i) ≤ l * (P*(U.card:ℝ)^s) := by
    unfold f
    rw [countF U J B hB h]
    exact mul_le_mul_of_nonneg_left (total hc he U A (hB a ha) hu' p hp0 hp2 hpU) (by positivity)
  apply (diag A p hp2 _ hA).trans
  apply mul_le_mul_of_nonneg_left _ hg.le
  exact (addLoss J f _ (by positivity) hlower a ha).trans (add_le_add_left hsum _)

end BlockMoments

/- Fix t - 2s points. In the blocks through them, delete these points.
Every remaining 2s-set now has the original index, and at least one
third of the original points remain. -/
theorem OMA.solution : type_of% @OMA.S_mo_258440_c2.main := by
  intro s
  by_cases hs : s = 0
  · subst s
    refine ⟨1, by norm_num, ?_⟩
    intro V _ _ 𝓑 t l _ ht hl _ h
    obtain ⟨T, hT⟩ := powersetCard_nonempty.mpr (show t ≤ (univ : Finset V).card by simpa)
    have hc := card_filter_le 𝓑 (fun B => T ⊆ B)
    rw [h T (mem_powersetCard.mp hT).2] at hc
    rw [Nat.choose_zero_right, Nat.cast_one, one_mul]
    exact_mod_cast (show 1 ≤ 𝓑.card by omega)
  obtain ⟨R, hR, hEven⟩ := BlockMoments.evenStrength s (Nat.pos_of_ne_zero hs)
  refine ⟨3^s*R, by positivity, ?_⟩
  intro V _ _ 𝓑 t l hst ht hl hsize h
  have ht' : t ≤ (univ : Finset V).card := by simpa
  obtain ⟨T, hT⟩ := powersetCard_nonempty.mpr ht'
  have hTc := (mem_powersetCard.mp hT).2
  have hpos : 0 < (𝓑.filter (fun B => T ⊆ B)).card := by rw [h T hTc]; exact hl
  obtain ⟨D, hD⟩ := card_pos.mp hpos
  obtain ⟨hD', hTD⟩ := mem_filter.mp hD
  have hcap := hsize D hD'
  have htd := card_le_card hTD
  obtain ⟨E, hE⟩ := powersetCard_nonempty.mpr (show t-2*s ≤ (univ : Finset V).card by omega)
  obtain ⟨heU, he⟩ := mem_powersetCard.mp hE
  let U := (univ : Finset V) \ E
  let J := 𝓑.filter (fun B => E ⊆ B)
  have hu : U.card = Fintype.card V - E.card := by
    unfold U
    rw [card_sdiff_of_subset heU, card_univ]
  have hv : Fintype.card V ≤ 3 * U.card := by omega
  have hres : (U.card:ℝ)^s ≤ R * J.card := by
    refine hEven U J (fun B => B \ E) l (by omega) hl ?_ ?_ ?_
    · intro B _
      exact sdiff_subset_sdiff (subset_univ B) (Subset.refl _)
    · intro B hB
      obtain ⟨hb, heb⟩ := mem_filter.mp hB
      have := hsize B hb
      have := card_le_card heb
      rw [card_sdiff_of_subset heb]
      omega
    · intro X hX
      obtain ⟨hx, hxc⟩ := mem_powersetCard.mp hX
      have hd : Disjoint X E := disjoint_of_subset_left hx disjoint_sdiff_self_left
      have hc : (X ∪ E).card = t := by rw [card_union_of_disjoint hd]; omega
      have eq : J.filter (fun B => X ⊆ B \ E) = 𝓑.filter (fun B => X ∪ E ⊆ B) := by
        ext B
        simp only [J, mem_filter, union_subset_iff]
        constructor
        · rintro ⟨⟨hb, heb⟩, hxb⟩
          exact ⟨hb, hxb.trans sdiff_subset, heb⟩
        · rintro ⟨hb, hxb, heb⟩
          exact ⟨⟨hb, heb⟩, fun i hi => mem_sdiff.mpr ⟨hxb hi, disjoint_left.mp hd hi⟩⟩
      rw [eq, h (X ∪ E) hc]
  calc
    _ ≤ (Fintype.card V:ℝ)^s := by exact_mod_cast Nat.choose_le_pow _ _
    _ ≤ (3*(U.card:ℝ))^s := by gcongr; exact_mod_cast hv
    _ = (3:ℝ)^s * (U.card:ℝ)^s := mul_pow _ _ _
    _ ≤ (3:ℝ)^s * (R * J.card) := by gcongr
    _ ≤ (3:ℝ)^s * R * 𝓑.card := by
      rw [← mul_assoc]
      gcongr
      exact filter_subset _ _
