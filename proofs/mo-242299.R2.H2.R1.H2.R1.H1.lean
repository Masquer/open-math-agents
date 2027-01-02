import OMAReductions.R_mo_242299_R2_H2_R1_H2_R1

/-!
# Subgroup intervals for finite non-simple groups of order `≤ 100` (`mo-242299.R2.H2.R1.H2.R1.H1`)

Source: https://mathoverflow.net/questions/242299

Since `N ⊴ G` satisfies `H < N ⊔ H < ⊤`, we have `N ≠ ⊥` and `N ≠ ⊤`, so both `|N| ≤ 50`
and `|G ⧸ N| ≤ 50`. By `@para1lel`'s `Erdos1160SimpleGroupsLe300.identify` (from PR #383380 /
`proofs/mo-242299.R2.H2.R1.H1.R1.H1.lean`), every group of order `< 60` is solvable, hence
`G` is solvable and `MO242Le100.solvable_le_100` (reusing `@cenyejinxi`'s `OMA242299` from
`proofs/mo-242299.R2.H1.R1.H1.lean`) finishes the proof.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/383380 (via LTS Wiki)
-- Credit: @para1lel for the small simple group and A5 lemmas below.
namespace Erdos1160SimpleGroupsLe300

open Subgroup Equiv

-- ============================================================================
-- Section 1: Core finite simple group lemmas
-- ============================================================================

private lemma action_injective_of_ne_top {S : Type*} [Group S] [IsSimpleGroup S]
    {M : Subgroup S} (hM : M ≠ ⊤) :
    Function.Injective (MulAction.toPermHom S (S ⧸ M)) := by
  rw [← MonoidHom.ker_eq_bot_iff]
  have hnorm : (MulAction.toPermHom S (S ⧸ M)).ker.Normal := MonoidHom.normal_ker _
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal _ hnorm with hbot | htop
  · exact hbot
  · exfalso
    apply hM
    rw [eq_top_iff]
    intro g _
    have hg : g ∈ (MulAction.toPermHom S (S ⧸ M)).ker := by rw [htop]; trivial
    rw [MonoidHom.mem_ker] at hg
    have h1 : (MulAction.toPermHom S (S ⧸ M) g) (QuotientGroup.mk (1 : S) : S ⧸ M) =
        (QuotientGroup.mk (1 : S) : S ⧸ M) := by
      rw [hg]; rfl
    change (QuotientGroup.mk (g * 1 : S) : S ⧸ M) = QuotientGroup.mk (1 : S) at h1
    rw [mul_one, QuotientGroup.eq] at h1
    simpa using M.inv_mem h1

private lemma two_lt_card_of_nonabelian {S : Type*} [Group S] [Finite S]
    (hnc : ¬ IsMulCommutative S) : 2 < Nat.card S := by
  by_contra hle
  push Not at hle
  have hpos : 0 < Nat.card S := Nat.card_pos
  interval_cases h : Nat.card S
  · have : Subsingleton S := Finite.card_le_one_iff_subsingleton.mp (by omega)
    exact hnc ⟨⟨fun a b => Subsingleton.elim _ _⟩⟩
  · have : Fact (Nat.Prime 2) := ⟨by decide⟩
    have hc : IsCyclic S := isCyclic_of_prime_card h
    exact hnc inferInstance

private lemma card_alternatingGroup_fin (n : ℕ) (hn : 2 ≤ n) :
    2 * Nat.card (alternatingGroup (Fin n)) = n.factorial := by
  have hsurj : Function.Surjective (Equiv.Perm.sign : Perm (Fin n) →* ℤˣ) := by
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, map_one _⟩
    · refine ⟨Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩, Equiv.Perm.sign_swap ?_⟩
      intro heq
      have h01 : (0 : ℕ) = 1 := congrArg Fin.val heq
      exact absurd h01 (by decide)
  have heq : alternatingGroup (Fin n) = Equiv.Perm.sign.ker := rfl
  have hidx : (alternatingGroup (Fin n)).index = 2 := by
    rw [Subgroup.index_eq_card, heq]
    have hq : Nat.card (Perm (Fin n) ⧸ (Equiv.Perm.sign : Perm (Fin n) →* ℤˣ).ker) = Nat.card ℤˣ :=
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ hsurj).toEquiv
    rw [hq, Nat.card_eq_fintype_card]
    decide
  have hmul := (alternatingGroup (Fin n)).card_mul_index
  have hperm : Nat.card (Perm (Fin n)) = n.factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  rw [hidx, hperm] at hmul
  linarith

private lemma embed_alternatingGroup_of_index {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) {M : Subgroup S} {k : ℕ} (hidx : M.index = k) (hk : 2 ≤ k) :
    ∃ ψ : S →* alternatingGroup (Fin k), Function.Injective ψ := by
  have hMne : M ≠ ⊤ := fun h => by rw [h, Subgroup.index_top] at hidx; omega
  have hinj := action_injective_of_ne_top hMne
  have hqcard : Nat.card (S ⧸ M) = k := by rw [← Subgroup.index_eq_card, hidx]
  let _ : Fintype (S ⧸ M) := Fintype.ofFinite (S ⧸ M)
  obtain ⟨e⟩ : Nonempty (S ⧸ M ≃ Fin k) :=
    Fintype.card_eq.mp (by rw [← Nat.card_eq_fintype_card, hqcard, Fintype.card_fin])
  let congrHom : Perm (S ⧸ M) →* Perm (Fin k) :=
    { toFun := e.permCongr
      map_one' := by ext x; simp
      map_mul' := fun a b => by ext x; simp }
  let ψ : S →* Perm (Fin k) := congrHom.comp (MulAction.toPermHom S (S ⧸ M))
  have hψinj : Function.Injective ψ := e.permCongr.injective.comp hinj
  have hsign : ∀ s : S, Equiv.Perm.sign (ψ s) = 1 := by
    let f : S →* ℤˣ := Equiv.Perm.sign.comp ψ
    have hnorm : f.ker.Normal := MonoidHom.normal_ker f
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal _ hnorm with hbot | htop
    · exfalso
      have hfinj : Function.Injective f := (MonoidHom.ker_eq_bot_iff f).mp hbot
      have hle : Nat.card S ≤ Nat.card ℤˣ := Nat.card_le_card_of_injective f hfinj
      have hz2 : Nat.card ℤˣ = 2 := by rw [Nat.card_eq_fintype_card]; decide
      have hgt := two_lt_card_of_nonabelian hnc
      omega
    · intro s
      have hs : s ∈ f.ker := by rw [htop]; trivial
      exact MonoidHom.mem_ker.mp hs
  refine ⟨ψ.codRestrict (alternatingGroup (Fin k))
    (fun s => Equiv.Perm.mem_alternatingGroup.mpr (hsign s)), ?_⟩
  intro a b hab
  exact hψinj (congrArg Subtype.val hab)

private lemma card_range_of_injective {G H : Type*} [Group G] [Group H]
    (f : G →* H) (hf : Function.Injective f) : Nat.card f.range = Nat.card G :=
  Nat.card_congr
    (Equiv.ofBijective (fun g : G => (⟨f g, ⟨g, rfl⟩⟩ : f.range))
      ⟨fun _ _ h => hf (congrArg Subtype.val h), fun ⟨_, g, hg⟩ => ⟨g, Subtype.ext hg⟩⟩).symm

private lemma two_mul_card_dvd_index_factorial {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) {M : Subgroup S} (hM : M ≠ ⊤) :
    2 * Nat.card S ∣ M.index.factorial := by
  have hk : 2 ≤ M.index := by
    have hpos : 0 < M.index := by
      have hm := M.card_mul_index
      have hS : 0 < Nat.card S := Nat.card_pos
      have hMpos : 0 < Nat.card M := Nat.card_pos
      nlinarith
    have hne1 : M.index ≠ 1 := fun h1 => hM (Subgroup.index_eq_one.mp h1)
    omega
  obtain ⟨ψ, hψinj⟩ := embed_alternatingGroup_of_index hnc rfl hk
  have hdvd : Nat.card S ∣ Nat.card (alternatingGroup (Fin M.index)) := by
    have hrange : Nat.card ψ.range = Nat.card S :=
      card_range_of_injective ψ hψinj
    rw [← hrange]
    exact Subgroup.card_subgroup_dvd_card _
  rw [← card_alternatingGroup_fin M.index hk]
  exact mul_dvd_mul_left 2 hdvd

private lemma not_prime_power_of_simple {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) {p k : ℕ} (hp : p.Prime) : Nat.card S ≠ p ^ k := by
  intro hcard
  have : Fact p.Prime := ⟨hp⟩
  have hpg : IsPGroup p S := IsPGroup.of_card hcard
  have hgt2 := two_lt_card_of_nonabelian hnc
  have : Nontrivial S := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have hzc : Nontrivial (Subgroup.center S) := hpg.center_nontrivial
  have hz_ne : Subgroup.center S ≠ ⊥ := by
    intro hbot
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, hab⟩ := hzc
    rw [hbot, Subgroup.mem_bot] at ha hb
    exact hab (Subtype.ext (ha.trans hb.symm))
  have hz_norm : (Subgroup.center S).Normal := inferInstance
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal _ hz_norm with hbot | htop
  · exact hz_ne hbot
  · apply hnc
    refine ⟨⟨fun a b => ?_⟩⟩
    have ha : a ∈ Subgroup.center S := by rw [htop]; trivial
    exact (Subgroup.mem_center_iff.mp ha b).symm

private lemma one_lt_card_sylow_of_simple {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) {p : ℕ} [Fact p.Prime] (hdvd : p ∣ Nat.card S) :
    1 < Nat.card (Sylow p S) := by
  by_contra hle
  push Not at hle
  have : Subsingleton (Sylow p S) := Finite.card_le_one_iff_subsingleton.mp hle
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p S))
  have hnorm : (P : Subgroup S).Normal := P.normal_of_subsingleton
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal _ hnorm with hbot | htop
  · have hPcard := P.card_eq_multiplicity
    rw [hbot, Subgroup.card_bot] at hPcard
    have hge : 1 ≤ (Nat.card S).factorization p :=
      (Fact.out : p.Prime).dvd_iff_one_le_factorization Nat.card_pos.ne' |>.mp hdvd
    have hpow : p ≤ p ^ (Nat.card S).factorization p :=
      Nat.le_self_pow (by omega) p
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    omega
  · have hPcard := P.card_eq_multiplicity
    rw [htop, Subgroup.card_top] at hPcard
    exact not_prime_power_of_simple hnc Fact.out hPcard

private lemma not_normalizer_le_centralizer_of_simple {S : Type*} [Group S] [Finite S]
    [IsSimpleGroup S] (hnc : ¬ IsMulCommutative S) {p : ℕ} [Fact p.Prime]
    (hdvd : p ∣ Nat.card S) (P : Sylow p S) :
    ¬ (Subgroup.normalizer (P : Set S) ≤ Subgroup.centralizer (P : Set S)) := by
  intro hle
  have hcomp := MonoidHom.ker_transferSylow_isComplement' P hle
  have hnorm : (MonoidHom.transferSylow P hle).ker.Normal := MonoidHom.normal_ker _
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal _ hnorm with hbot | htop
  · have hPtop : (P : Subgroup S) = ⊤ := by
      rw [hbot] at hcomp
      exact Subgroup.isComplement'_bot_left.mp hcomp
    have hPcard := P.card_eq_multiplicity
    rw [hPtop, Subgroup.card_top] at hPcard
    exact not_prime_power_of_simple hnc Fact.out hPcard
  · have hPbot : (P : Subgroup S) = ⊥ := by
      rw [htop] at hcomp
      exact Subgroup.isComplement'_top_left.mp hcomp
    have hPcard := P.card_eq_multiplicity
    rw [hPbot, Subgroup.card_bot] at hPcard
    have hge : 1 ≤ (Nat.card S).factorization p :=
      (Fact.out : p.Prime).dvd_iff_one_le_factorization Nat.card_pos.ne' |>.mp hdvd
    have hpow : p ≤ p ^ (Nat.card S).factorization p := Nat.le_self_pow (by omega) p
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    omega

private lemma minFac_sq_dvd_card_of_simple {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) : ((Nat.card S).minFac) ^ 2 ∣ Nat.card S := by
  have hgt2 := two_lt_card_of_nonabelian hnc
  set p := (Nat.card S).minFac with hp_def
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have : Fact p.Prime := ⟨hp⟩
  have hp_dvd : p ∣ Nat.card S := Nat.minFac_dvd (Nat.card S)
  by_contra hnsq
  have hfac1 : (Nat.card S).factorization p = 1 := by
    have hge : 1 ≤ (Nat.card S).factorization p :=
      (hp.dvd_iff_one_le_factorization Nat.card_pos.ne').mp hp_dvd
    have hlt : ¬ 2 ≤ (Nat.card S).factorization p := fun h2 =>
      hnsq ((hp.pow_dvd_iff_le_factorization Nat.card_pos.ne').mpr h2)
    omega
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p S))
  have hPcard : Nat.card P = p := by rw [P.card_eq_multiplicity, hfac1, pow_one]
  have hcyc : IsCyclic P := isCyclic_of_prime_card hPcard
  exact not_normalizer_le_centralizer_of_simple hnc hp_dvd P
    (hcyc.normalizer_le_centralizer hp_def.symm)

private lemma sylow_count_spec {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) {p : ℕ} [Fact p.Prime] (hdvd : p ∣ Nat.card S) :
    let n := Nat.card (Sylow p S)
    1 < n ∧ n ∣ (Nat.card S / p ^ (Nat.card S).factorization p) ∧
    n % p = 1 ∧ 2 * Nat.card S ∣ n.factorial := by
  dsimp only
  have hgt1 := one_lt_card_sylow_of_simple hnc hdvd
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p S))
  have hmod : Nat.card (Sylow p S) % p = 1 := by
    have hm := card_sylow_modEq_one p S
    rw [Nat.ModEq, Nat.mod_eq_of_lt (Fact.out : p.Prime).one_lt] at hm
    exact hm
  have hidx_dvd : Nat.card (Sylow p S) ∣ (Nat.card S / p ^ (Nat.card S).factorization p) := by
    have h1 := Sylow.card_dvd_index P
    have h2 := (P : Subgroup S).card_mul_index
    rw [P.card_eq_multiplicity] at h2
    have hpow_pos : 0 < p ^ (Nat.card S).factorization p :=
      pow_pos (Fact.out : p.Prime).pos _
    have hidx_eq : (P : Subgroup S).index = Nat.card S / p ^ (Nat.card S).factorization p := by
      have hmul := Nat.mul_div_cancel_left (P : Subgroup S).index hpow_pos
      rw [h2] at hmul
      exact hmul.symm
    rwa [hidx_eq] at h1
  have hfac_dvd : 2 * Nat.card S ∣ (Nat.card (Sylow p S)).factorial := by
    have heq : Nat.card (Sylow p S) = (Subgroup.normalizer (P : Set S)).index :=
      Sylow.card_eq_index_normalizer P
    have hne : Subgroup.normalizer (P : Set S) ≠ ⊤ := by
      intro htop
      rw [htop, Subgroup.index_top] at heq
      omega
    rw [heq]
    exact two_mul_card_dvd_index_factorial hnc hne
  exact ⟨hgt1, hidx_dvd, hmod, hfac_dvd⟩

-- ============================================================================
-- Section 2: Computable arithmetic sieve for s ≤ 300
-- ============================================================================

private def powValAux (fuel n p : ℕ) : ℕ :=
  match fuel with
  | 0 => 0
  | k + 1 =>
    if p ≤ 1 ∨ n = 0 then 0
    else if n % p = 0 then 1 + powValAux k (n / p) p else 0

private def powVal (n p : ℕ) : ℕ := powValAux 10 n p

private lemma powValAux_eq_factorization :
    ∀ (fuel n p : ℕ), p.Prime → n ≠ 0 → n.factorization p ≤ fuel →
      powValAux fuel n p = n.factorization p
  | 0, n, p, hp, hn, hle => by
    simp only [powValAux]
    omega
  | k + 1, n, p, hp, hn, hle => by
    simp only [powValAux]
    have hcond : ¬ (p ≤ 1 ∨ n = 0) := by have := hp.two_le; omega
    rw [if_neg hcond]
    by_cases hd : n % p = 0
    · rw [if_pos hd]
      have hpdvd : p ∣ n := Nat.dvd_of_mod_eq_zero hd
      have hdiv_ne : n / p ≠ 0 := by
        intro h0; have := Nat.eq_mul_of_div_eq_left hpdvd h0; omega
      have hmul : p * (n / p) = n := Nat.mul_div_cancel' hpdvd
      have hfac_eq : n.factorization p = 1 + (n / p).factorization p := by
        conv_lhs => rw [← hmul]
        rw [Nat.factorization_mul hp.ne_zero hdiv_ne, Finsupp.add_apply, hp.factorization_self]
      rw [hfac_eq, powValAux_eq_factorization k (n / p) p hp hdiv_ne (by omega)]
    · rw [if_neg hd]
      have hndvd : ¬ p ∣ n := fun h => hd (Nat.mod_eq_zero_of_dvd h)
      exact (Nat.factorization_eq_zero_of_not_dvd hndvd).symm

private lemma pow_powVal_eq_factorization (n p : ℕ) (hp : p.Prime) (hn : n ≠ 0) (hle : n ≤ 300) :
    powVal n p = n.factorization p := by
  apply powValAux_eq_factorization 10 n p hp hn
  by_contra hgt
  push Not at hgt
  have h11 : 11 ≤ n.factorization p := by omega
  have hdvd : p ^ 11 ∣ n := (hp.pow_dvd_iff_le_factorization hn).mpr h11
  have hle1 := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd
  have h2 : 2 ^ 11 ≤ p ^ 11 := Nat.pow_le_pow_left hp.two_le 11
  have h2048 : 2 ^ 11 = 2048 := by decide
  omega

private lemma factorization_eq_of_powVal {n p k : ℕ} (hp : p.Prime) (hn : n ≠ 0) (hle : n ≤ 300)
    (hk : powVal n p = k) : n.factorization p = k :=
  (pow_powVal_eq_factorization n p hp hn hle).symm.trans hk

private def factMod (c d : ℕ) : ℕ :=
  match c with
  | 0 => 1 % d
  | k + 1 => ((k + 1) * factMod k d) % d

private lemma factMod_eq (c d : ℕ) : factMod c d = c.factorial % d := by
  induction c with
  | zero => rfl
  | succ k ih =>
    simp only [factMod, Nat.factorial_succ, ih, Nat.mul_mod_mod]

private def primeOk (n p : ℕ) : Bool :=
  let m := n / p ^ powVal n p
  (List.range (m + 1)).any fun c =>
    (1 < c) && (m % c == 0) && (c % p == 1) && (factMod c (2 * n) == 0)

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73]

private def isCandOrder (n : ℕ) : Bool :=
  (4 ≤ n) &&
  (n % (n.minFac * n.minFac) == 0) &&
  (n != n.minFac ^ powVal n n.minFac) &&
  smallPrimes.all fun p =>
    if n % p == 0 then primeOk n p else true

private def allowedOrders : List ℕ :=
  [56, 60, 120, 132, 144, 168, 180, 240, 252, 264, 280, 288]

private lemma candOrders_le_300 :
    ∀ n : Fin 301, isCandOrder n.val = true → n.val ∈ allowedOrders := by
  decide +kernel

private lemma smallPrimes_prime : ∀ p ∈ smallPrimes, p.Prime := by decide

private lemma simple_card_mem_allowed {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hle : Nat.card S ≤ 300) :
    Nat.card S ∈ allowedOrders := by
  have hgt2 := two_lt_card_of_nonabelian hnc
  have hge4 : 4 ≤ Nat.card S := by
    by_contra hlt
    have h3 : Nat.card S = 3 := by omega
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    have hc : IsCyclic S := isCyclic_of_prime_card h3
    exact hnc inferInstance
  have hcand : isCandOrder (Nat.card S) = true := by
    unfold isCandOrder
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq, List.all_eq_true]
    refine ⟨⟨⟨hge4, ?_⟩, ?_⟩, ?_⟩
    · have hsq := minFac_sq_dvd_card_of_simple hnc
      rw [sq] at hsq
      exact Nat.mod_eq_zero_of_dvd hsq
    · exact not_prime_power_of_simple hnc (Nat.minFac_prime (by omega))
    · intro p hp_mem
      have hprime : p.Prime := smallPrimes_prime p hp_mem
      split_ifs with hpdvd0
      · have hpdvd : p ∣ Nat.card S := Nat.dvd_of_mod_eq_zero hpdvd0
        have : Fact p.Prime := ⟨hprime⟩
        obtain ⟨hgt1, hmdvd, hmod, hfac⟩ := sylow_count_spec hnc hpdvd
        unfold primeOk
        rw [List.any_eq_true]
        rw [pow_powVal_eq_factorization (Nat.card S) p hprime Nat.card_pos.ne' hle]
        refine ⟨Nat.card (Sylow p S), ?_, ?_⟩
        · rw [List.mem_range]
          have hmpos : 0 < Nat.card S / p ^ (Nat.card S).factorization p :=
            Nat.div_pos (Nat.le_of_dvd Nat.card_pos (Nat.ordProj_dvd _ _)) (pow_pos hprime.pos _)
          have hcle := Nat.le_of_dvd hmpos hmdvd
          omega
        · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
          exact ⟨⟨⟨hgt1, Nat.mod_eq_zero_of_dvd hmdvd⟩, hmod⟩, by
            rw [factMod_eq]; exact Nat.mod_eq_zero_of_dvd hfac⟩
      · rfl
  exact candOrders_le_300 ⟨Nat.card S, by omega⟩ hcand

private lemma card_lt_of_lt {G : Type*} [Group G] [Finite G] {H K : Subgroup G} (h : H < K) :
    Nat.card H < Nat.card K := by
  have hle := Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le h.le)
  by_contra hge
  exact h.ne (Subgroup.eq_of_le_of_card_ge h.le (by omega))

-- ============================================================================
-- Section 3: Reusable counting & Sylow intersection lemmas
-- ============================================================================

private lemma card_sUnion_sylow_disjoint {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {p q : ℕ} [Fact p.Prime] (hcard : ∀ P : Sylow p G, Nat.card P = q)
    (hdisj : ∀ P Q : Sylow p G, P ≠ Q → (P : Subgroup G) ⊓ (Q : Subgroup G) = ⊥) :
    (Finset.univ.biUnion fun P : Sylow p G =>
      @Finset.filter G (fun g => g ∈ (P : Subgroup G) ∧ g ≠ 1) (Classical.decPred _) Finset.univ).card =
      Nat.card (Sylow p G) * (q - 1) := by
  classical
  rw [Finset.card_biUnion]
  · have hsum : (∑ P : Sylow p G,
        (@Finset.filter G (fun g => g ∈ (P : Subgroup G) ∧ g ≠ 1) (Classical.decPred _) Finset.univ).card) =
        ∑ _P : Sylow p G, (q - 1) := by
      apply Finset.sum_congr rfl
      intro P _
      let sP : Finset G := @Finset.filter G (fun g => g ∈ (P : Subgroup G)) (Classical.decPred _) Finset.univ
      have hP : sP.card = q := by
        have := hcard P
        rw [Nat.card_eq_fintype_card] at this
        simpa [sP, Fintype.card_subtype] using this
      have h1 : (1 : G) ∈ sP := by simp [sP]
      have hsplit : @Finset.filter G (fun g => g ∈ (P : Subgroup G) ∧ g ≠ 1) (Classical.decPred _) Finset.univ =
          sP.erase 1 := by
        ext g; simp [sP, and_comm]
      rw [hsplit, Finset.card_erase_of_mem h1, hP]
    rw [hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
  · intro P _ Q _ hPQ
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro g hgP hgQ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hgP hgQ
    have hmem : g ∈ (P : Subgroup G) ⊓ (Q : Subgroup G) := ⟨hgP.1, hgQ.1⟩
    rw [hdisj P Q hPQ, Subgroup.mem_bot] at hmem
    exact hgP.2 hmem

private lemma sylow_prime_disjoint {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (hcard : ∀ P : Sylow p G, Nat.card P = p)
    (P Q : Sylow p G) (hPQ : P ≠ Q) : (P : Subgroup G) ⊓ (Q : Subgroup G) = ⊥ := by
  by_contra hne
  let I : Subgroup G := (P : Subgroup G) ⊓ (Q : Subgroup G)
  have hd : Nat.card I ∣ p := by
    rw [← hcard P]; exact Subgroup.card_dvd_of_le inf_le_left
  rcases (Nat.dvd_prime Fact.out).mp hd with h1 | hp
  · exact hne ((Subgroup.card_eq_one).mp h1)
  · have hPeq : I = (P : Subgroup G) :=
      Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hp, hcard P])
    have hQeq : I = (Q : Subgroup G) :=
      Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [hp, hcard Q])
    apply hPQ
    ext x
    have heq : (P : Subgroup G) = (Q : Subgroup G) := hPeq.symm.trans hQeq
    simp [heq]

private lemma card_sUnion_sylow_prime {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {p : ℕ} [Fact p.Prime] (hcard : ∀ P : Sylow p G, Nat.card P = p) :
    (Finset.univ.biUnion fun P : Sylow p G =>
      @Finset.filter G (fun g => g ∈ (P : Subgroup G) ∧ g ≠ 1) (Classical.decPred _) Finset.univ).card =
      Nat.card (Sylow p G) * (p - 1) :=
  card_sUnion_sylow_disjoint hcard (sylow_prime_disjoint hcard)

private lemma sylow_card_of_pow {G : Type*} [Group G] [Finite G] {p k : ℕ} [Fact p.Prime]
    (h1 : p ^ k ∣ Nat.card G) (h2 : ¬ p ^ (k + 1) ∣ Nat.card G) (P : Sylow p G) :
    Nat.card P = p ^ k := by
  have hp : p.Prime := Fact.out
  have hge : k ≤ (Nat.card G).factorization p :=
    (hp.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp h1
  have hlt : ¬ k + 1 ≤ (Nat.card G).factorization p := fun h =>
    h2 ((hp.pow_dvd_iff_le_factorization Nat.card_pos.ne').mpr h)
  have heq : (Nat.card G).factorization p = k := by omega
  rw [P.card_eq_multiplicity, heq]

private lemma card_subgroupOf_eq {G : Type*} [Group G] {H K : Subgroup G} (h : H ≤ K) :
    Nat.card (H.subgroupOf K) = Nat.card H :=
  Nat.card_congr
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun x => ⟨⟨x.1, h x.2⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private lemma card_sup_ge_of_inf {G : Type*} [Group G] [Finite G] (A B : Subgroup G) :
    Nat.card A * Nat.card B ≤ Nat.card (A ⊓ B : Subgroup G) * Nat.card (A ⊔ B : Subgroup G) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype B := Fintype.ofFinite B
  let f : A × B → G := fun x => x.1.1 * x.2.1
  have hfib : ∀ y ∈ Finset.image f Finset.univ,
      (Finset.univ.filter fun x : A × B => f x = y).card ≤ Nat.card (A ⊓ B : Subgroup G) := by
    intro y hy
    obtain ⟨⟨a0, b0⟩, _, rfl⟩ := Finset.mem_image.mp hy
    let g : {x : A × B // f x = a0.1 * b0.1} → (A ⊓ B : Subgroup G) := fun x =>
      ⟨a0.1⁻¹ * x.1.1.1, by
        have hrel : a0.1⁻¹ * x.1.1.1 = b0.1 * x.1.2.1⁻¹ := by
          have hx : x.1.1.1 * x.1.2.1 = a0.1 * b0.1 := x.2
          calc a0.1⁻¹ * x.1.1.1 = a0.1⁻¹ * (x.1.1.1 * x.1.2.1) * x.1.2.1⁻¹ := by group
            _ = a0.1⁻¹ * (a0.1 * b0.1) * x.1.2.1⁻¹ := by rw [hx]
            _ = b0.1 * x.1.2.1⁻¹ := by group
        refine ⟨A.mul_mem (A.inv_mem a0.2) x.1.1.2, ?_⟩
        rw [hrel]
        exact B.mul_mem b0.2 (B.inv_mem x.1.2.2)⟩
    have hginj : Function.Injective g := by
      intro ⟨⟨a1, b1⟩, h1⟩ ⟨⟨a2, b2⟩, h2⟩ heq
      have ha : a1.1 = a2.1 := by
        have := congrArg Subtype.val heq
        dsimp only [g] at this
        exact mul_left_cancel this
      have hb : b1.1 = b2.1 := by
        dsimp only [f] at h1 h2
        have hmul : a1.1 * b1.1 = a1.1 * b2.1 := by rw [h1, ← h2, ha]
        exact mul_left_cancel hmul
      exact Subtype.ext (Prod.ext (Subtype.ext ha) (Subtype.ext hb))
    have hcard_le := Fintype.card_le_of_injective g hginj
    rw [Fintype.card_subtype, ← Nat.card_eq_fintype_card] at hcard_le
    exact hcard_le
  have hsum := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (A × B))) (t := Finset.image f Finset.univ) (f := f)
    (fun x hx => Finset.mem_image.mpr ⟨x, hx, rfl⟩)
  have h1 : Nat.card A * Nat.card B ≤
      Nat.card (A ⊓ B : Subgroup G) * (Finset.image f Finset.univ).card := by
    have hle : (Finset.univ : Finset (A × B)).card ≤
        ∑ _y ∈ Finset.image f Finset.univ, Nat.card (A ⊓ B : Subgroup G) := by
      rw [hsum]
      exact Finset.sum_le_sum hfib
    rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_prod,
      ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at hle
    linarith
  have hsub : (Finset.image f Finset.univ).card ≤ Nat.card (A ⊔ B : Subgroup G) := by
    have hmem : ∀ y ∈ Finset.image f Finset.univ,
        y ∈ (Finset.univ.filter fun g : G => g ∈ (A ⊔ B : Subgroup G)) := by
      intro y hy
      obtain ⟨⟨a, b⟩, _, rfl⟩ := Finset.mem_image.mp hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have ha : A ≤ A ⊔ B := le_sup_left
      have hb : B ≤ A ⊔ B := le_sup_right
      exact (A ⊔ B).mul_mem (ha a.2) (hb b.2)
    calc (Finset.image f Finset.univ).card
        ≤ (Finset.univ.filter fun g : G => g ∈ (A ⊔ B : Subgroup G)).card :=
          Finset.card_le_card hmem
      _ = Nat.card (A ⊔ B : Subgroup G) := by
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact h1.trans (Nat.mul_le_mul_left _ hsub)

private lemma sylow_p2_inter_normalizer {S : Type*} [Group S] [Finite S]
    {p : ℕ} [Fact p.Prime] {P Q : Sylow p S} (hPQ : P ≠ Q)
    (hPcard : Nat.card P = p ^ 2) (hQcard : Nat.card Q = p ^ 2)
    (hne : (P : Subgroup S) ⊓ (Q : Subgroup S) ≠ ⊥) :
    let I : Subgroup S := (P : Subgroup S) ⊓ (Q : Subgroup S)
    Nat.card I = p ∧ p ^ 2 ∣ Nat.card (Subgroup.normalizer (I : Set S)) ∧
    p ^ 3 ≤ Nat.card (Subgroup.normalizer (I : Set S)) ∧
    (P : Subgroup S) ≤ Subgroup.normalizer (I : Set S) ∧
    (Q : Subgroup S) ≤ Subgroup.normalizer (I : Set S) := by
  dsimp only
  let I : Subgroup S := (P : Subgroup S) ⊓ (Q : Subgroup S)
  have hI_card : Nat.card I = p := by
    have hd : Nat.card I ∣ p ^ 2 := by rw [← hPcard]; exact Subgroup.card_dvd_of_le inf_le_left
    rcases (Nat.dvd_prime_pow Fact.out).mp hd with ⟨k, hk, hcardI⟩
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk_cases with rfl | rfl | rfl
    · exfalso; rw [pow_zero] at hcardI; exact hne ((Subgroup.card_eq_one).mp hcardI)
    · exact hcardI.trans (pow_one p)
    · exfalso
      have hPeq : I = (P : Subgroup S) :=
        Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hcardI, hPcard])
      have hQeq : I = (Q : Subgroup S) :=
        Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [hcardI, hQcard])
      apply hPQ
      ext x
      have heq : (P : Subgroup S) = (Q : Subgroup S) := hPeq.symm.trans hQeq
      simp [heq]
  have hPcomm : IsMulCommutative P := IsPGroup.isMulCommutative_of_card_eq_prime_sq hPcard
  have hQcomm : IsMulCommutative Q := IsPGroup.isMulCommutative_of_card_eq_prime_sq hQcard
  have hPleN : (P : Subgroup S) ≤ Subgroup.normalizer (I : Set S) := by
    intro x hx
    rw [Subgroup.mem_normalizer_iff]
    intro y
    have hcomm : ∀ z ∈ (P : Subgroup S), x * z = z * x := fun z hz =>
      congrArg Subtype.val (hPcomm.is_comm.comm ⟨x, hx⟩ ⟨z, hz⟩)
    constructor
    · intro hy
      have : x * y * x⁻¹ = y := by rw [hcomm y hy.1]; group
      rwa [this]
    · intro hy
      have hmemP : y ∈ (P : Subgroup S) := by
        have h1 : x * y * x⁻¹ ∈ (P : Subgroup S) := hy.1
        have h2 := (P : Subgroup S).mul_mem ((P : Subgroup S).mul_mem ((P : Subgroup S).inv_mem hx) h1) hx
        simpa [mul_assoc] using h2
      have : x * y * x⁻¹ = y := by rw [hcomm y hmemP]; group
      rwa [this] at hy
  have hQleN : (Q : Subgroup S) ≤ Subgroup.normalizer (I : Set S) := by
    intro x hx
    rw [Subgroup.mem_normalizer_iff]
    intro y
    have hcomm : ∀ z ∈ (Q : Subgroup S), x * z = z * x := fun z hz =>
      congrArg Subtype.val (hQcomm.is_comm.comm ⟨x, hx⟩ ⟨z, hz⟩)
    constructor
    · intro hy
      have : x * y * x⁻¹ = y := by rw [hcomm y hy.2]; group
      rwa [this]
    · intro hy
      have hmemQ : y ∈ (Q : Subgroup S) := by
        have h1 : x * y * x⁻¹ ∈ (Q : Subgroup S) := hy.2
        have h2 := (Q : Subgroup S).mul_mem ((Q : Subgroup S).mul_mem ((Q : Subgroup S).inv_mem hx) h1) hx
        simpa [mul_assoc] using h2
      have : x * y * x⁻¹ = y := by rw [hcomm y hmemQ]; group
      rwa [this] at hy
  let H : Subgroup S := (P : Subgroup S) ⊔ (Q : Subgroup S)
  have hsup_le : H ≤ Subgroup.normalizer (I : Set S) := sup_le hPleN hQleN
  have hge := card_sup_ge_of_inf (P : Subgroup S) (Q : Subgroup S)
  change Nat.card (P : Subgroup S) * Nat.card (Q : Subgroup S) ≤ Nat.card I * Nat.card H at hge
  rw [hPcard, hQcard, hI_card] at hge
  have hNge : p ^ 3 ≤ Nat.card (Subgroup.normalizer (I : Set S)) := by
    have hsup_le_N : Nat.card H ≤ Nat.card (Subgroup.normalizer (I : Set S)) :=
      Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le hsup_le)
    have hp_pos : 0 < p := (Fact.out : p.Prime).pos
    have h3 : p * p ^ 3 = p ^ 2 * p ^ 2 := by ring
    nlinarith
  have hdvd : p ^ 2 ∣ Nat.card (Subgroup.normalizer (I : Set S)) := by
    rw [← hPcard]; exact Subgroup.card_dvd_of_le hPleN
  exact ⟨hI_card, hdvd, hNge, hPleN, hQleN⟩

private lemma disjoint_p_q_elements {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {p q a b : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    (hpcard : ∀ P : Sylow p G, Nat.card P = p ^ a)
    (hqcard : ∀ Q : Sylow q G, Nat.card Q = q ^ b) :
    Disjoint
      (Finset.univ.biUnion fun P : Sylow p G =>
        @Finset.filter G (fun g => g ∈ (P : Subgroup G) ∧ g ≠ 1) (Classical.decPred _) Finset.univ)
      (Finset.univ.biUnion fun Q : Sylow q G =>
        @Finset.filter G (fun g => g ∈ (Q : Subgroup G) ∧ g ≠ 1) (Classical.decPred _) Finset.univ) := by
  classical
  rw [Finset.disjoint_left]
  intro g hgp hgq
  simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and] at hgp hgq
  obtain ⟨P, hP, hne⟩ := hgp
  obtain ⟨Q, hQ, _⟩ := hgq
  have hdp : orderOf g ∣ p ^ a := by
    have := orderOf_dvd_natCard (⟨g, hP⟩ : (P : Subgroup G))
    rwa [Subgroup.orderOf_mk, hpcard P] at this
  have hdq : orderOf g ∣ q ^ b := by
    have := orderOf_dvd_natCard (⟨g, hQ⟩ : (Q : Subgroup G))
    rwa [Subgroup.orderOf_mk, hqcard Q] at this
  have hcop : Nat.Coprime (p ^ a) (q ^ b) :=
    ((Nat.coprime_primes Fact.out Fact.out).mpr hpq).pow a b
  have ho1 : orderOf g = 1 :=
    Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdp hdq)
  exact hne (orderOf_eq_one_iff.mp ho1)

-- ============================================================================
-- Section 4: Eliminating the 10 non-simple candidate orders
-- ============================================================================

private lemma no_simple_56 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : Nat.card S = 56) : False := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨h7gt, h7dvd, h7mod, _⟩ := sylow_count_spec (p := 7) hnc (by rw [hcard]; decide)
  have h7card : ∀ P : Sylow 7 S, Nat.card P = 7 := fun P => by
    simpa using sylow_card_of_pow (p := 7) (k := 1) (by rw [hcard]; decide) (by rw [hcard]; decide) P
  have h2card : ∀ P : Sylow 2 S, Nat.card P = 8 := fun P => by
    simpa using sylow_card_of_pow (p := 2) (k := 3) (by rw [hcard]; decide) (by rw [hcard]; decide) P
  have h7eq : Nat.card (Sylow 7 S) = 8 := by
    have hfac7 : (Nat.card S).factorization 7 = 1 := by
      rw [hcard]; exact factorization_eq_of_powVal (by decide) (by decide) (by decide) (by decide)
    rw [hfac7, hcard] at h7dvd
    have hle := Nat.le_of_dvd (by decide) h7dvd
    interval_cases h : Nat.card (Sylow 7 S) <;> simp_all
  let S7 : Finset S := Finset.univ.biUnion fun P : Sylow 7 S =>
    @Finset.filter S (fun g => g ∈ (P : Subgroup S) ∧ g ≠ 1) (Classical.decPred _) Finset.univ
  have hc7 : S7.card = 48 := by rw [card_sUnion_sylow_prime h7card, h7eq]
  have h2gt := one_lt_card_sylow_of_simple (p := 2) hnc (by rw [hcard]; decide)
  have h2nontriv : Nontrivial (Sylow 2 S) := Finite.one_lt_card_iff_nontrivial.mp h2gt
  obtain ⟨P, Q, hPQ⟩ := h2nontriv
  have hne : ∃ g : S, g ∈ (Q : Subgroup S) ∧ g ∉ (P : Subgroup S) := by
    by_contra h
    push Not at h
    have hQleP : (Q : Subgroup S) ≤ (P : Subgroup S) := h
    have heq : (Q : Subgroup S) = (P : Subgroup S) :=
      Subgroup.eq_of_le_of_card_ge hQleP (by rw [h2card P, h2card Q])
    exact hPQ (Sylow.ext (by ext x; simp [heq]))
  obtain ⟨g0, hg0Q, hg0nP⟩ := hne
  let sP : Finset S := Finset.univ.filter fun g => g ∈ (P : Subgroup S)
  let sP' : Finset S := insert g0 sP
  have hcP : sP.card = 8 := by
    have := h2card P; rw [Nat.card_eq_fintype_card] at this
    simpa [sP, Fintype.card_subtype] using this
  have hcP' : sP'.card = 9 := by
    rw [Finset.card_insert_of_notMem (by simp [sP, hg0nP]), hcP]
  have hdisj : Disjoint S7 sP' := by
    rw [Finset.disjoint_left]
    intro g hg7 hgP
    simp only [S7, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and] at hg7
    obtain ⟨R, hR, hne1⟩ := hg7
    have hd7 : orderOf g ∣ 7 := by
      have := orderOf_dvd_natCard (⟨g, hR⟩ : (R : Subgroup S))
      rwa [Subgroup.orderOf_mk, h7card R] at this
    have hd8 : orderOf g ∣ 8 := by
      rcases Finset.mem_insert.mp hgP with rfl | hgP'
      · have := orderOf_dvd_natCard (⟨g, hg0Q⟩ : (Q : Subgroup S))
        rwa [Subgroup.orderOf_mk, h2card Q] at this
      · simp only [sP, Finset.mem_filter, Finset.mem_univ, true_and] at hgP'
        have := orderOf_dvd_natCard (⟨g, hgP'⟩ : (P : Subgroup S))
        rwa [Subgroup.orderOf_mk, h2card P] at this
    have ho1 : orderOf g = 1 := Nat.eq_one_of_dvd_one (by simpa using Nat.dvd_gcd hd7 hd8)
    exact hne1 (orderOf_eq_one_iff.mp ho1)
  have hle : (S7 ∪ sP').card ≤ Fintype.card S := Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint hdisj, hc7, hcP', ← Nat.card_eq_fintype_card, hcard] at hle
  omega
private lemma iso_A5_of_card_60 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : Nat.card S = 60) :
    Nonempty (S ≃* alternatingGroup (Fin 5)) := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h2card : ∀ P : Sylow 2 S, Nat.card P = 4 := fun P => by
    simpa using sylow_card_of_pow (p := 2) (k := 2) (by rw [hcard]; decide) (by rw [hcard]; decide) P
  have h5card : ∀ P : Sylow 5 S, Nat.card P = 5 := fun P => by
    simpa using sylow_card_of_pow (p := 5) (k := 1) (by rw [hcard]; decide) (by rw [hcard]; decide) P
  have hex5 : ∃ M : Subgroup S, M.index = 5 := by
    obtain ⟨h2gt, h2dvd, h2mod, h2fac⟩ := sylow_count_spec (p := 2) hnc (by rw [hcard]; decide)
    have hfac2 : (Nat.card S).factorization 2 = 2 := by
      rw [hcard]; exact factorization_eq_of_powVal (by decide) (by decide) (by decide) (by decide)
    rw [hfac2, hcard] at h2dvd; rw [hcard] at h2fac
    have h2cases : Nat.card (Sylow 2 S) = 5 ∨ Nat.card (Sylow 2 S) = 15 := by
      have hle := Nat.le_of_dvd (by decide) h2dvd
      have hc : Nat.card (Sylow 2 S) = 3 ∨ Nat.card (Sylow 2 S) = 5 ∨ Nat.card (Sylow 2 S) = 15 := by
        interval_cases h : Nat.card (Sylow 2 S) <;> omega
      rcases hc with h3 | h5 | h15
      · rw [h3] at h2fac; exact absurd h2fac (by decide)
      · exact Or.inl h5
      · exact Or.inr h15
    rcases h2cases with h5 | h15
    · obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 2 S))
      exact ⟨Subgroup.normalizer (P : Set S),
        by rw [← Sylow.card_eq_index_normalizer P, h5]⟩
    · by_cases hdisj2 : ∀ P Q : Sylow 2 S, P ≠ Q → (P : Subgroup S) ⊓ (Q : Subgroup S) = ⊥
      · exfalso
        obtain ⟨h5gt, h5dvd, h5mod, _⟩ := sylow_count_spec (p := 5) hnc (by rw [hcard]; decide)
        have hfac5 : (Nat.card S).factorization 5 = 1 := by
          rw [hcard]; exact factorization_eq_of_powVal (by decide) (by decide) (by decide) (by decide)
        rw [hfac5, hcard] at h5dvd
        have h5eq : Nat.card (Sylow 5 S) = 6 := by
          have hle := Nat.le_of_dvd (by decide) h5dvd
          interval_cases h : Nat.card (Sylow 5 S) <;> simp_all
        let S2 : Finset S := Finset.univ.biUnion fun P : Sylow 2 S =>
          @Finset.filter S (fun g => g ∈ (P : Subgroup S) ∧ g ≠ 1) (Classical.decPred _) Finset.univ
        let S5 : Finset S := Finset.univ.biUnion fun P : Sylow 5 S =>
          @Finset.filter S (fun g => g ∈ (P : Subgroup S) ∧ g ≠ 1) (Classical.decPred _) Finset.univ
        have hc2 : S2.card = 45 := by rw [card_sUnion_sylow_disjoint h2card hdisj2, h15]
        have hc5 : S5.card = 24 := by rw [card_sUnion_sylow_prime h5card, h5eq]
        have hdisj := disjoint_p_q_elements (p := 2) (q := 5) (a := 2) (b := 1) (by decide)
          (fun P => by rw [h2card P]; rfl) (fun Q => by rw [h5card Q]; rfl)
        have hle : (S2 ∪ S5).card ≤ Fintype.card S := Finset.card_le_univ _
        rw [Finset.card_union_of_disjoint hdisj, hc2, hc5, ← Nat.card_eq_fintype_card, hcard] at hle
        omega
      · push Not at hdisj2
        obtain ⟨P, Q, hPQ, hne⟩ := hdisj2
        obtain ⟨hIcard, h4dvd, h8le, _, _⟩ := sylow_p2_inter_normalizer hPQ (h2card P) (h2card Q) hne
        let I : Subgroup S := (P : Subgroup S) ⊓ (Q : Subgroup S)
        let N := Subgroup.normalizer (I : Set S)
        have hNdvd : Nat.card N ∣ 60 := by rw [← hcard]; exact Subgroup.card_subgroup_dvd_card N
        have hNne : N ≠ ⊤ := by
          intro htop
          have hInorm : I.Normal := Subgroup.normalizer_eq_top_iff.mp htop
          rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal _ hInorm with hbot | hItop
          · exact hne hbot
          · change Nat.card I = _ at hIcard; rw [hItop, Subgroup.card_top, hcard] at hIcard; omega
        have hNlt : Nat.card N < 60 := by
          by_contra hge'; exact hNne (Subgroup.eq_top_of_card_eq N (by
            have := Nat.le_of_dvd (by decide) hNdvd; omega))
        have hle60 : Nat.card N ≤ 60 := Nat.le_of_dvd (by decide) hNdvd
        have hNcases : Nat.card N = 12 ∨ Nat.card N = 20 := by
          obtain ⟨d, hd⟩ := h4dvd
          rw [hd] at hNdvd h8le hNlt
          have hd_dvd : d ∣ 15 := by obtain ⟨r, hr⟩ := hNdvd; exact ⟨r, by nlinarith⟩
          have hd_le : d ≤ 15 := Nat.le_of_dvd (by decide) hd_dvd
          have hd_cases : d = 3 ∨ d = 5 := by interval_cases d <;> omega
          rcases hd_cases with rfl | rfl <;> (rw [hd]; decide)
        have hNfac := two_mul_card_dvd_index_factorial hnc hNne
        have hm := N.card_mul_index; rw [hcard] at hm hNfac
        rcases hNcases with h12 | h20
        · rw [h12] at hm; exact ⟨N, by omega⟩
        · exfalso; rw [h20] at hm; rw [(by omega : N.index = 3)] at hNfac; exact absurd hNfac (by decide)
  obtain ⟨M, hidx5⟩ := hex5
  obtain ⟨ψ, hψinj⟩ := embed_alternatingGroup_of_index hnc hidx5 (by decide)
  have hA5 : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    have := card_alternatingGroup_fin 5 (by decide); change 2 * Nat.card (alternatingGroup (Fin 5)) = 120 at this; omega
  have hbij : Function.Bijective ψ :=
    (Fintype.bijective_iff_injective_and_card ψ).mpr
      ⟨hψinj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard, hA5]⟩
  exact ⟨MulEquiv.ofBijective ψ hbij⟩

lemma identify {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hnc : ¬ IsMulCommutative G) (hu : Nat.card G ≤ 100) :
    Nonempty (G ≃* alternatingGroup (Fin 5)) := by
  have h := simple_card_mem_allowed hnc (by omega)
  simp only [allowedOrders, List.mem_cons, List.not_mem_nil, or_false] at h
  have hn : Nat.card G ≠ 56 := no_simple_56 hnc
  apply iso_A5_of_card_60 hnc
  omega

end Erdos1160SimpleGroupsLe300


/-!
Part 1 of mo-242299 (|G| ≤ 100):
Explicit witness groups and exact elementary abelian 2-group / p^2 subspace counts.
-/

namespace MO242Le100

open Subgroup

lemma card_ne_elem {α : Type*} [Finite α] (a : α) :
    Nat.card {x : α // x ≠ a} = Nat.card α - 1 := by
  classical
  let : Fintype α := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq]

lemma card_bool_eq : Nat.card Bool = 2 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_bool]

lemma z2_add_self (e : ZMod 2) : e + e = 0 := by
  rcases e with ⟨v, hv⟩; interval_cases v <;> rfl

lemma z2_neg_self (e : ZMod 2) : -e = e := by
  rcases e with ⟨v, hv⟩
  interval_cases v
  · exact neg_zero
  · change -(1 : ZMod 2) = 1; decide

lemma z2_eq_zero_or_one (e : ZMod 2) : e = 0 ∨ e = 1 := by
  rcases e with ⟨v, hv⟩
  interval_cases v
  · exact Or.inl rfl
  · exact Or.inr rfl

def bToZ2 (b : Bool) : ZMod 2 := if b then 1 else 0

lemma bToZ2_xor (b₁ b₂ : Bool) : bToZ2 (xor b₁ b₂) = bToZ2 b₁ + bToZ2 b₂ := by
  cases b₁ <;> cases b₂ <;> decide

lemma bToZ2_neg (b : Bool) : -bToZ2 b = bToZ2 b := by
  cases b <;> decide

def z2ToB (e : ZMod 2) : Bool := e == 1

lemma bToZ2_z2ToB (e : ZMod 2) : bToZ2 (z2ToB e) = e := by
  rcases e with ⟨v, hv⟩; interval_cases v <;> rfl

section Witnesses

/-- Sign action of `Bool` (`false` = `+1`, `true` = `-1`) on an additive commutative group. -/
def bAct {A : Type*} [AddCommGroup A] (e : Bool) (a : A) : A :=
  if e then -a else a

@[simp] lemma bAct_false {A : Type*} [AddCommGroup A] (a : A) : bAct false a = a := rfl
@[simp] lemma bAct_true {A : Type*} [AddCommGroup A] (a : A) : bAct true a = -a := rfl

lemma bAct_add_right {A : Type*} [AddCommGroup A] (e : Bool) (a b : A) :
    bAct e (a + b) = bAct e a + bAct e b := by
  cases e <;> simp [add_comm]

lemma bAct_neg {A : Type*} [AddCommGroup A] (e : Bool) (a : A) :
    bAct e (-a) = -bAct e a := by
  cases e <;> simp

lemma bAct_xor {A : Type*} [AddCommGroup A] (e₁ e₂ : Bool) (a : A) :
    bAct (xor e₁ e₂) a = bAct e₁ (bAct e₂ a) := by
  cases e₁ <;> cases e₂ <;> simp

/-- Semidirect product `A ⋊ (Bool × E)` where `Bool` (`C_2`) acts by inversion on `A` and `E` acts trivially. -/
structure InvSemiProd (A E : Type) where
  a : A
  e : Bool
  v : E
deriving DecidableEq

lemma InvSemiProd.ext {A E : Type} {x y : InvSemiProd A E}
    (ha : x.a = y.a) (he : x.e = y.e) (hv : x.v = y.v) : x = y := by
  cases x; cases y; simp only at ha he hv; subst ha; subst he; subst hv; rfl

instance instFiniteInvSemiProd {A E : Type} [Finite A] [Finite E] :
    Finite (InvSemiProd A E) :=
  Finite.of_equiv (A × (Bool × E))
    { toFun := fun p => ⟨p.1, p.2.1, p.2.2⟩
      invFun := fun x => (x.a, (x.e, x.v))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

instance instGroupInvSemiProd {A E : Type} [AddCommGroup A] [AddCommGroup E] :
    Group (InvSemiProd A E) where
  mul x y := ⟨x.a + bAct x.e y.a, xor x.e y.e, x.v + y.v⟩
  one := ⟨0, false, 0⟩
  inv x := ⟨-bAct x.e x.a, x.e, -x.v⟩
  mul_assoc x y z := by
    apply InvSemiProd.ext
    · change x.a + bAct x.e y.a + bAct (xor x.e y.e) z.a = x.a + bAct x.e (y.a + bAct y.e z.a)
      rw [bAct_add_right, bAct_xor, add_assoc]
    · change xor (xor x.e y.e) z.e = xor x.e (xor y.e z.e)
      cases x.e <;> cases y.e <;> cases z.e <;> rfl
    · change x.v + y.v + z.v = x.v + (y.v + z.v)
      exact add_assoc _ _ _
  one_mul x := by
    apply InvSemiProd.ext
    · change 0 + bAct false x.a = x.a; simp
    · change xor false x.e = x.e; cases x.e <;> rfl
    · change 0 + x.v = x.v; exact zero_add _
  mul_one x := by
    apply InvSemiProd.ext
    · change x.a + bAct x.e 0 = x.a; cases x.e <;> simp
    · change xor x.e false = x.e; cases x.e <;> rfl
    · change x.v + 0 = x.v; exact add_zero _
  inv_mul_cancel x := by
    apply InvSemiProd.ext
    · change -bAct x.e x.a + bAct x.e x.a = 0; exact neg_add_cancel _
    · change xor x.e x.e = false; cases x.e <;> rfl
    · change -x.v + x.v = 0; exact neg_add_cancel _

@[simp] lemma InvSemiProd.one_a {A E : Type} [AddCommGroup A] [AddCommGroup E] :
    (1 : InvSemiProd A E).a = 0 := rfl
@[simp] lemma InvSemiProd.one_e {A E : Type} [AddCommGroup A] [AddCommGroup E] :
    (1 : InvSemiProd A E).e = false := rfl
@[simp] lemma InvSemiProd.one_v {A E : Type} [AddCommGroup A] [AddCommGroup E] :
    (1 : InvSemiProd A E).v = 0 := rfl
@[simp] lemma InvSemiProd.mul_a {A E : Type} [AddCommGroup A] [AddCommGroup E]
    (x y : InvSemiProd A E) : (x * y).a = x.a + bAct x.e y.a := rfl
@[simp] lemma InvSemiProd.mul_e {A E : Type} [AddCommGroup A] [AddCommGroup E]
    (x y : InvSemiProd A E) : (x * y).e = xor x.e y.e := rfl
@[simp] lemma InvSemiProd.mul_v {A E : Type} [AddCommGroup A] [AddCommGroup E]
    (x y : InvSemiProd A E) : (x * y).v = x.v + y.v := rfl
@[simp] lemma InvSemiProd.inv_a {A E : Type} [AddCommGroup A] [AddCommGroup E]
    (x : InvSemiProd A E) : (x⁻¹).a = -bAct x.e x.a := rfl
@[simp] lemma InvSemiProd.inv_e {A E : Type} [AddCommGroup A] [AddCommGroup E]
    (x : InvSemiProd A E) : (x⁻¹).e = x.e := rfl
@[simp] lemma InvSemiProd.inv_v {A E : Type} [AddCommGroup A] [AddCommGroup E]
    (x : InvSemiProd A E) : (x⁻¹).v = -x.v := rfl

lemma card_InvSemiProd (A E : Type) [AddCommGroup A] [AddCommGroup E] [Finite A] [Finite E] :
    Nat.card (InvSemiProd A E) = Nat.card A * (2 * Nat.card E) := by
  let f : InvSemiProd A E ≃ A × (Bool × E) :=
    { toFun := fun x => (x.a, (x.e, x.v))
      invFun := fun p => ⟨p.1, p.2.1, p.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr f, Nat.card_prod, Nat.card_prod, card_bool_eq]

def invSemiSubIn {A : Type} [AddCommGroup A] (W : AddSubgroup A) :
    Subgroup (InvSemiProd A PUnit) where
  carrier := {x | x.e = false ∧ x.a ∈ W}
  one_mem' := ⟨rfl, W.zero_mem⟩
  mul_mem' := by
    rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    exact ⟨by simp [hx1, hy1], by simpa [hx1] using W.add_mem hx2 hy2⟩
  inv_mem' := by
    rintro x ⟨hx1, hx2⟩
    exact ⟨by simp [hx1], by simpa [hx1] using W.neg_mem hx2⟩

def invSemiSubOut {A : Type} [AddCommGroup A] (W : AddSubgroup A) (q : A ⧸ W) :
    Subgroup (InvSemiProd A PUnit) where
  carrier := {x | (x.e = false ∧ x.a ∈ W) ∨ (x.e = true ∧ (x.a : A ⧸ W) = q)}
  one_mem' := Or.inl ⟨rfl, W.zero_mem⟩
  mul_mem' := by
    rintro x y (⟨hx1, hx2⟩ | ⟨hx1, hx2⟩) (⟨hy1, hy2⟩ | ⟨hy1, hy2⟩)
    · left; exact ⟨by simp [hx1, hy1], by simpa [hx1] using W.add_mem hx2 hy2⟩
    · right
      refine ⟨by simp [hx1, hy1], ?_⟩
      simp only [InvSemiProd.mul_a, hx1, bAct_false, QuotientAddGroup.mk_add,
        (QuotientAddGroup.eq_zero_iff x.a).mpr hx2, zero_add, hy2]
    · right
      refine ⟨by simp [hx1, hy1], ?_⟩
      simp only [InvSemiProd.mul_a, hx1, bAct_true, ← sub_eq_add_neg, QuotientAddGroup.mk_sub,
        (QuotientAddGroup.eq_zero_iff y.a).mpr hy2, sub_zero, hx2]
    · left
      refine ⟨by simp [hx1, hy1], ?_⟩
      simp only [InvSemiProd.mul_a, hx1, bAct_true, ← sub_eq_add_neg,
        ← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, hx2, hy2, sub_self]
  inv_mem' := by
    rintro x (⟨hx1, hx2⟩ | ⟨hx1, hx2⟩)
    · left; exact ⟨by simp [hx1], by simpa [hx1] using W.neg_mem hx2⟩
    · right; exact ⟨by simp [hx1], by simpa [hx1] using hx2⟩

lemma invSemi_card_subgroups_ge {A : Type} [AddCommGroup A] [Finite A]
    [Fintype (AddSubgroup A)] :
    (∑ W : AddSubgroup A, (1 + W.index)) ≤ Nat.card (Subgroup (InvSemiProd A PUnit)) := by
  classical
  let α := (W : AddSubgroup A) × Option (A ⧸ W)
  let f : α → Subgroup (InvSemiProd A PUnit) := fun ⟨W, o⟩ =>
    match o with
    | none => invSemiSubIn W
    | some q => invSemiSubOut W q
  have hf : Function.Injective f := by
    rintro ⟨W₁, o₁⟩ ⟨W₂, o₂⟩ he
    have hW : W₁ = W₂ := by
      ext a
      have hmem := SetLike.ext_iff.mp he ⟨a, false, ()⟩
      cases o₁ <;> cases o₂ <;> simpa [f, invSemiSubIn, invSemiSubOut] using hmem
    subst hW
    cases o₁ with
    | none =>
      cases o₂ with
      | none => rfl
      | some q₂ =>
        exfalso
        obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective q₂
        have hmem : (⟨a, true, ()⟩ : InvSemiProd A PUnit) ∈ f ⟨W₁, some (a : A ⧸ W₁)⟩ :=
          Or.inr ⟨rfl, rfl⟩
        rw [← he] at hmem
        exact Bool.noConfusion hmem.1
    | some q₁ =>
      cases o₂ with
      | none =>
        exfalso
        obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective q₁
        have hmem : (⟨a, true, ()⟩ : InvSemiProd A PUnit) ∈ f ⟨W₁, some (a : A ⧸ W₁)⟩ :=
          Or.inr ⟨rfl, rfl⟩
        rw [he] at hmem
        exact Bool.noConfusion hmem.1
      | some q₂ =>
        obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective q₁
        have hmem : (⟨a, true, ()⟩ : InvSemiProd A PUnit) ∈ f ⟨W₁, some (a : A ⧸ W₁)⟩ :=
          Or.inr ⟨rfl, rfl⟩
        rw [he] at hmem
        rcases hmem with ⟨h0, _⟩ | ⟨_, hq⟩
        · exact Bool.noConfusion h0
        · subst hq; rfl
  have hc := Nat.card_le_card_of_injective f hf
  have hα : Nat.card α = ∑ W : AddSubgroup A, (1 + W.index) := by
    let : ∀ W : AddSubgroup A, Fintype (A ⧸ W) := fun _ => Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun W _ => ?_
    rw [Fintype.card_option, add_comm, ← Nat.card_eq_fintype_card]
    rfl
  exact hα ▸ hc

def dqSubFull {q b : ℕ} (W : AddSubgroup (ZMod 2 × (Fin b → ZMod 2))) :
    Subgroup (InvSemiProd (ZMod q) (Fin b → ZMod 2)) where
  carrier := {x | (bToZ2 x.e, x.v) ∈ W}
  one_mem' := W.zero_mem
  mul_mem' := fun hx hy => by
    change (bToZ2 (xor _ _), _ + _) ∈ W
    rw [bToZ2_xor]
    exact W.add_mem hx hy
  inv_mem' := fun hx => by
    change (bToZ2 _, -_) ∈ W
    rw [← bToZ2_neg]
    exact W.neg_mem hx

def dqSubAvoid {q b : ℕ} (W : AddSubgroup (ZMod 2 × (Fin b → ZMod 2))) (c : ZMod q) :
    Subgroup (InvSemiProd (ZMod q) (Fin b → ZMod 2)) where
  carrier := {x | (bToZ2 x.e, x.v) ∈ W ∧ x.a = if x.e then c else 0}
  one_mem' := ⟨W.zero_mem, rfl⟩
  mul_mem' := by
    rintro ⟨xa, xe, xv⟩ ⟨ya, ye, yv⟩ ⟨hxW, hxa⟩ ⟨hyW, hya⟩
    refine ⟨by change (bToZ2 (xor xe ye), xv + yv) ∈ W; rw [bToZ2_xor]; exact W.add_mem hxW hyW, ?_⟩
    simp only [InvSemiProd.mul_a, InvSemiProd.mul_e] at hxa hya ⊢
    rw [hxa, hya]
    cases xe <;> cases ye <;> simp
  inv_mem' := by
    rintro ⟨xa, xe, xv⟩ ⟨hxW, hxa⟩
    refine ⟨by change (bToZ2 xe, -xv) ∈ W; rw [← bToZ2_neg]; exact W.neg_mem hxW, ?_⟩
    simp only [InvSemiProd.inv_a, InvSemiProd.inv_e] at hxa ⊢
    rw [hxa]
    cases xe <;> simp

lemma dqC2_card_subgroups_ge (q b : ℕ) [NeZero q] (hq : 2 ≤ q) :
    let E := ZMod 2 × (Fin b → ZMod 2)
    let E₀ : AddSubgroup E := (AddMonoidHom.fst (ZMod 2) (Fin b → ZMod 2)).ker
    2 * Nat.card {W : AddSubgroup E // W ≤ E₀} +
      (1 + q) * Nat.card {W : AddSubgroup E // ¬ W ≤ E₀} ≤
      Nat.card (Subgroup (InvSemiProd (ZMod q) (Fin b → ZMod 2))) := by
  classical
  intro E E₀
  have h10 : (1 : ZMod q) ≠ 0 := by
    intro h
    have := ZMod.val_one_eq_one_mod q
    rw [h, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at this
    omega
  let α := AddSubgroup E ⊕ {W : AddSubgroup E // W ≤ E₀} ⊕
    ({W : AddSubgroup E // ¬ W ≤ E₀} × ZMod q)
  let f : α → Subgroup (InvSemiProd (ZMod q) (Fin b → ZMod 2)) :=
    Sum.elim dqSubFull (Sum.elim (fun W => dqSubAvoid W.val 0) (fun p => dqSubAvoid p.1.val p.2))
  have hf : Function.Injective f := by
    have proj_full (W : AddSubgroup E) (p : E) :
        p ∈ W ↔ (⟨0, z2ToB p.1, p.2⟩ : InvSemiProd (ZMod q) (Fin b → ZMod 2)) ∈ dqSubFull W := by
      change p ∈ W ↔ (bToZ2 (z2ToB p.1), p.2) ∈ W
      rw [bToZ2_z2ToB]
    have proj_avoid (W : AddSubgroup E) (c : ZMod q) (p : E) :
        p ∈ W ↔ (⟨if z2ToB p.1 then c else 0, z2ToB p.1, p.2⟩ :
          InvSemiProd (ZMod q) (Fin b → ZMod 2)) ∈ dqSubAvoid W c := by
      change p ∈ W ↔ (bToZ2 (z2ToB p.1), p.2) ∈ W ∧ _
      rw [bToZ2_z2ToB]; simp
    have full_ne_avoid (W₁ W₂ : AddSubgroup E) (c : ZMod q) :
        dqSubFull (q := q) W₁ ≠ dqSubAvoid W₂ c := by
      intro he
      have hmem : (⟨1, false, 0⟩ : InvSemiProd (ZMod q) (Fin b → ZMod 2)) ∈ dqSubFull W₁ := W₁.zero_mem
      rw [he] at hmem
      exact h10 hmem.2
    have avoid_W {W₁ W₂ : AddSubgroup E} {c₁ c₂ : ZMod q}
        (he : dqSubAvoid (q := q) W₁ c₁ = dqSubAvoid W₂ c₂) : W₁ = W₂ := by
      ext p
      rw [proj_avoid W₁ c₁ p, proj_avoid W₂ c₂ p]
      constructor
      · intro hp
        have h1 : (⟨if z2ToB p.1 then c₁ else 0, z2ToB p.1, p.2⟩ :
            InvSemiProd (ZMod q) (Fin b → ZMod 2)) ∈ dqSubAvoid W₂ c₂ := he ▸ hp
        exact ⟨h1.1, rfl⟩
      · intro hp
        have h1 : (⟨if z2ToB p.1 then c₂ else 0, z2ToB p.1, p.2⟩ :
            InvSemiProd (ZMod q) (Fin b → ZMod 2)) ∈ dqSubAvoid W₁ c₁ := he.symm ▸ hp
        exact ⟨h1.1, rfl⟩
    intro x y he
    rcases x with W₁ | W₁ | ⟨W₁, c₁⟩ <;> rcases y with W₂ | W₂ | ⟨W₂, c₂⟩
    · have he' : dqSubFull (q := q) W₁ = dqSubFull W₂ := he
      congr 1; ext p; rw [proj_full, proj_full, he']
    · exact absurd he (full_ne_avoid _ _ _)
    · exact absurd he (full_ne_avoid _ _ _)
    · exact absurd he.symm (full_ne_avoid _ _ _)
    · congr 2; exact Subtype.ext (avoid_W he)
    · exfalso; exact W₂.property (avoid_W he ▸ W₁.property)
    · exact absurd he.symm (full_ne_avoid _ _ _)
    · exfalso; exact W₁.property ((avoid_W he).symm ▸ W₂.property)
    · have he' : dqSubAvoid (q := q) W₁.val c₁ = dqSubAvoid W₂.val c₂ := he
      have hW : W₁ = W₂ := Subtype.ext (avoid_W he')
      subst hW
      obtain ⟨p, hpW, hp0⟩ := SetLike.not_le_iff_exists.mp W₁.property
      have hp1 : p.1 = 1 := (z2_eq_zero_or_one p.1).resolve_left hp0
      have hmem : (⟨c₁, true, p.2⟩ : InvSemiProd (ZMod q) (Fin b → ZMod 2)) ∈ dqSubAvoid W₁.val c₁ := by
        refine ⟨?_, rfl⟩
        change (1, p.2) ∈ W₁.val
        have hp_eq : (1, p.2) = p := Prod.ext hp1.symm rfl
        rw [hp_eq]; exact hpW
      rw [he'] at hmem
      have hc : c₁ = c₂ := hmem.2
      subst hc; rfl
  have hle := Nat.card_le_card_of_injective f hf
  have hsplit : Nat.card (AddSubgroup E) =
      Nat.card {W : AddSubgroup E // W ≤ E₀} + Nat.card {W : AddSubgroup E // ¬ W ≤ E₀} := by
    let g : AddSubgroup E ≃ {W : AddSubgroup E // W ≤ E₀} ⊕ {W : AddSubgroup E // ¬ W ≤ E₀} :=
      { toFun := fun W => if h : W ≤ E₀ then Sum.inl ⟨W, h⟩ else Sum.inr ⟨W, h⟩
        invFun := Sum.elim Subtype.val Subtype.val
        left_inv := fun W => by by_cases h : W ≤ E₀ <;> simp [h]
        right_inv := fun s => by rcases s with ⟨W, h⟩ | ⟨W, h⟩ <;> simp [h] }
    rw [Nat.card_congr g, Nat.card_sum]
  have hα : Nat.card α = 2 * Nat.card {W : AddSubgroup E // W ≤ E₀} +
      (1 + q) * Nat.card {W : AddSubgroup E // ¬ W ≤ E₀} := by
    simp only [α, Nat.card_sum, Nat.card_prod, Nat.card_zmod, hsplit]
    ring
  exact hα ▸ hle

/-- Helper subgroups for `m = 36` witness `InvSemiProd (ZMod 3 × ZMod 3) (ZMod 2)`. -/
def sub36In (W : AddSubgroup (ZMod 3 × ZMod 3)) (b : Bool) :
    Subgroup (InvSemiProd (ZMod 3 × ZMod 3) (ZMod 2)) where
  carrier := {x | x.e = false ∧ x.a ∈ W ∧ (b = false → x.v = 0)}
  one_mem' := ⟨rfl, W.zero_mem, fun _ => rfl⟩
  mul_mem' := by
    rintro x y ⟨hx1, hx2, hx3⟩ ⟨hy1, hy2, hy3⟩
    exact ⟨by simp [hx1, hy1], by simpa [hx1] using W.add_mem hx2 hy2,
      fun hb => by simp [hx3 hb, hy3 hb]⟩
  inv_mem' := by
    rintro x ⟨hx1, hx2, hx3⟩
    exact ⟨by simp [hx1], by simpa [hx1] using W.neg_mem hx2, fun hb => by simp [hx3 hb]⟩

def sub36Out (W : AddSubgroup (ZMod 3 × ZMod 3)) (q : (ZMod 3 × ZMod 3) ⧸ W) (k : Fin 3) :
    Subgroup (InvSemiProd (ZMod 3 × ZMod 3) (ZMod 2)) where
  carrier := {x |
    match k with
    | ⟨0, _⟩ => (x.e = false ∧ x.v = 0 ∧ x.a ∈ W) ∨ (x.e = true ∧ x.v = 0 ∧ (x.a : (ZMod 3 × ZMod 3) ⧸ W) = q)
    | ⟨1, _⟩ => (x.e = false ∧ x.v = 0 ∧ x.a ∈ W) ∨ (x.e = true ∧ x.v = 1 ∧ (x.a : (ZMod 3 × ZMod 3) ⧸ W) = q)
    | ⟨2, _⟩ => (x.e = false ∧ x.a ∈ W) ∨ (x.e = true ∧ (x.a : (ZMod 3 × ZMod 3) ⧸ W) = q)}
  one_mem' := by fin_cases k <;> left <;> simp [W.zero_mem]
  mul_mem' := by
    intro x y hx hy
    fin_cases k
    · rcases hx with ⟨hx1, hx2, hx3⟩ | ⟨hx1, hx2, hx3⟩ <;>
      rcases hy with ⟨hy1, hy2, hy3⟩ | ⟨hy1, hy2, hy3⟩
      · left; exact ⟨by simp [hx1, hy1], by simp [hx2, hy2], by simpa [hx1] using W.add_mem hx3 hy3⟩
      · right; refine ⟨by simp [hx1, hy1], by simp [hx2, hy2], ?_⟩
        simp only [InvSemiProd.mul_a, hx1, bAct_false, QuotientAddGroup.mk_add,
          (QuotientAddGroup.eq_zero_iff _).mpr hx3, zero_add, hy3]
      · right; refine ⟨by simp [hx1, hy1], by simp [hx2, hy2], ?_⟩
        simp only [InvSemiProd.mul_a, hx1, bAct_true, ← sub_eq_add_neg, QuotientAddGroup.mk_sub,
          (QuotientAddGroup.eq_zero_iff _).mpr hy3, sub_zero, hx3]
      · left; refine ⟨by simp [hx1, hy1], by simp [hx2, hy2], ?_⟩
        rw [InvSemiProd.mul_a, hx1, bAct_true, ← sub_eq_add_neg,
          ← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, hx3, hy3, sub_self]
    · rcases hx with ⟨hx1, hx2, hx3⟩ | ⟨hx1, hx2, hx3⟩ <;>
      rcases hy with ⟨hy1, hy2, hy3⟩ | ⟨hy1, hy2, hy3⟩
      · left; exact ⟨by simp [hx1, hy1], by simp [hx2, hy2], by simpa [hx1] using W.add_mem hx3 hy3⟩
      · right; refine ⟨by simp [hx1, hy1], by simp [hx2, hy2], ?_⟩
        simp only [InvSemiProd.mul_a, hx1, bAct_false, QuotientAddGroup.mk_add,
          (QuotientAddGroup.eq_zero_iff _).mpr hx3, zero_add, hy3]
      · right; refine ⟨by simp [hx1, hy1], by simp [hx2, hy2], ?_⟩
        simp only [InvSemiProd.mul_a, hx1, bAct_true, ← sub_eq_add_neg, QuotientAddGroup.mk_sub,
          (QuotientAddGroup.eq_zero_iff _).mpr hy3, sub_zero, hx3]
      · left; refine ⟨by simp [hx1, hy1], by rw [InvSemiProd.mul_v, hx2, hy2]; exact z2_add_self 1, ?_⟩
        rw [InvSemiProd.mul_a, hx1, bAct_true, ← sub_eq_add_neg,
          ← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, hx3, hy3, sub_self]
    · rcases hx with ⟨hx1, hx3⟩ | ⟨hx1, hx3⟩ <;>
      rcases hy with ⟨hy1, hy3⟩ | ⟨hy1, hy3⟩
      · left; exact ⟨by simp [hx1, hy1], by simpa [hx1] using W.add_mem hx3 hy3⟩
      · right; refine ⟨by simp [hx1, hy1], ?_⟩
        simp only [InvSemiProd.mul_a, hx1, bAct_false, QuotientAddGroup.mk_add,
          (QuotientAddGroup.eq_zero_iff _).mpr hx3, zero_add, hy3]
      · right; refine ⟨by simp [hx1, hy1], ?_⟩
        simp only [InvSemiProd.mul_a, hx1, bAct_true, ← sub_eq_add_neg, QuotientAddGroup.mk_sub,
          (QuotientAddGroup.eq_zero_iff _).mpr hy3, sub_zero, hx3]
      · left; refine ⟨by simp [hx1, hy1], ?_⟩
        rw [InvSemiProd.mul_a, hx1, bAct_true, ← sub_eq_add_neg,
          ← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, hx3, hy3, sub_self]
  inv_mem' := by
    intro x hx
    fin_cases k
    · rcases hx with ⟨hx1, hx2, hx3⟩ | ⟨hx1, hx2, hx3⟩
      · left; exact ⟨by simp [hx1], by simp [hx2], by simpa [hx1] using W.neg_mem hx3⟩
      · right; exact ⟨by simp [hx1], by simp [hx2], by simpa [hx1] using hx3⟩
    · rcases hx with ⟨hx1, hx2, hx3⟩ | ⟨hx1, hx2, hx3⟩
      · left; exact ⟨by simp [hx1], by simp [hx2], by simpa [hx1] using W.neg_mem hx3⟩
      · right; exact ⟨by simp [hx1], by rw [InvSemiProd.inv_v, z2_neg_self, hx2], by simpa [hx1] using hx3⟩
    · rcases hx with ⟨hx1, hx3⟩ | ⟨hx1, hx3⟩
      · left; exact ⟨by simp [hx1], by simpa [hx1] using W.neg_mem hx3⟩
      · right; exact ⟨by simp [hx1], by simpa [hx1] using hx3⟩

lemma invSemi36_card_subgroups_ge [Fintype (AddSubgroup (ZMod 3 × ZMod 3))] :
    (∑ W : AddSubgroup (ZMod 3 × ZMod 3), (2 + 3 * W.index)) ≤
      Nat.card (Subgroup (InvSemiProd (ZMod 3 × ZMod 3) (ZMod 2))) := by
  classical
  let A := ZMod 3 × ZMod 3
  let α := (W : AddSubgroup A) × (Bool ⊕ (Fin 3 × (A ⧸ W)))
  let f : α → Subgroup (InvSemiProd A (ZMod 2)) := fun ⟨W, s⟩ =>
    match s with
    | Sum.inl b => sub36In W b
    | Sum.inr (k, q) => sub36Out W q k
  have hmem_in (W : AddSubgroup A) (b : Bool) (a : A) :
      (⟨a, false, 0⟩ : InvSemiProd A (ZMod 2)) ∈ sub36In W b ↔ a ∈ W := by
    change (false = false ∧ a ∈ W ∧ (b = false → (0 : ZMod 2) = 0)) ↔ a ∈ W; simp
  have hmem_out (W : AddSubgroup A) (q : A ⧸ W) (k : Fin 3) (a : A) :
      (⟨a, false, 0⟩ : InvSemiProd A (ZMod 2)) ∈ sub36Out W q k ↔ a ∈ W := by
    rcases k with ⟨_ | _ | _ | _, hk⟩
    · change ((false = false ∧ (0 : ZMod 2) = 0 ∧ a ∈ W) ∨ (false = true ∧ _)) ↔ a ∈ W; simp
    · change ((false = false ∧ (0 : ZMod 2) = 0 ∧ a ∈ W) ∨ (false = true ∧ _)) ↔ a ∈ W; simp
    · change ((false = false ∧ a ∈ W) ∨ (false = true ∧ _)) ↔ a ∈ W; simp
    · omega
  have hf : Function.Injective f := by
    rintro ⟨W₁, s₁⟩ ⟨W₂, s₂⟩ he
    have hW : W₁ = W₂ := by
      ext a
      have hm := SetLike.ext_iff.mp he ⟨a, false, 0⟩
      rcases s₁ with b₁ | ⟨k₁, q₁⟩ <;> rcases s₂ with b₂ | ⟨k₂, q₂⟩
      · simpa [f, hmem_in] using hm
      · simpa [f, hmem_in, hmem_out] using hm
      · simpa [f, hmem_in, hmem_out] using hm
      · simpa [f, hmem_out] using hm
    subst hW
    rcases s₁ with b₁ | ⟨k₁, q₁⟩ <;> rcases s₂ with b₂ | ⟨k₂, q₂⟩
    · have hm := SetLike.ext_iff.mp he ⟨0, false, 1⟩
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      cases b₁ <;> cases b₂
      · rfl
      · exfalso
        have htr : (⟨0, false, 1⟩ : InvSemiProd A (ZMod 2)) ∈ sub36In W₁ true := ⟨rfl, W₁.zero_mem, fun h => Bool.noConfusion h⟩
        have hfl : (⟨0, false, 1⟩ : InvSemiProd A (ZMod 2)) ∈ sub36In W₁ false := hm.mpr htr
        exact h10 (hfl.2.2 rfl)
      · exfalso
        have htr : (⟨0, false, 1⟩ : InvSemiProd A (ZMod 2)) ∈ sub36In W₁ true := ⟨rfl, W₁.zero_mem, fun h => Bool.noConfusion h⟩
        have hfl : (⟨0, false, 1⟩ : InvSemiProd A (ZMod 2)) ∈ sub36In W₁ false := hm.mp htr
        exact h10 (hfl.2.2 rfl)
      · rfl
    · exfalso
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective q₂
      have he' : sub36In W₁ b₁ = sub36Out W₁ (a : A ⧸ W₁) k₂ := he
      rcases k₂ with ⟨v₂, hk⟩
      interval_cases v₂
      · have h1 : (⟨a, true, 0⟩ : InvSemiProd A (ZMod 2)) ∈ sub36Out W₁ (a : A ⧸ W₁) ⟨0, hk⟩ := Or.inr ⟨rfl, rfl, rfl⟩
        exact Bool.noConfusion ((he' ▸ h1 : (⟨a, true, 0⟩ : InvSemiProd A (ZMod 2)) ∈ sub36In W₁ b₁).1)
      · have h1 : (⟨a, true, 1⟩ : InvSemiProd A (ZMod 2)) ∈ sub36Out W₁ (a : A ⧸ W₁) ⟨1, hk⟩ := Or.inr ⟨rfl, rfl, rfl⟩
        exact Bool.noConfusion ((he' ▸ h1 : (⟨a, true, 1⟩ : InvSemiProd A (ZMod 2)) ∈ sub36In W₁ b₁).1)
      · have h1 : (⟨a, true, 0⟩ : InvSemiProd A (ZMod 2)) ∈ sub36Out W₁ (a : A ⧸ W₁) ⟨2, hk⟩ := Or.inr ⟨rfl, rfl⟩
        exact Bool.noConfusion ((he' ▸ h1 : (⟨a, true, 0⟩ : InvSemiProd A (ZMod 2)) ∈ sub36In W₁ b₁).1)
    · exfalso
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective q₁
      have he' : sub36Out W₁ (a : A ⧸ W₁) k₁ = sub36In W₁ b₂ := he
      rcases k₁ with ⟨v₁, hk⟩
      interval_cases v₁
      · have h1 : (⟨a, true, 0⟩ : InvSemiProd A (ZMod 2)) ∈ sub36Out W₁ (a : A ⧸ W₁) ⟨0, hk⟩ := Or.inr ⟨rfl, rfl, rfl⟩
        exact Bool.noConfusion ((he'.symm ▸ h1 : (⟨a, true, 0⟩ : InvSemiProd A (ZMod 2)) ∈ sub36In W₁ b₂).1)
      · have h1 : (⟨a, true, 1⟩ : InvSemiProd A (ZMod 2)) ∈ sub36Out W₁ (a : A ⧸ W₁) ⟨1, hk⟩ := Or.inr ⟨rfl, rfl, rfl⟩
        exact Bool.noConfusion ((he'.symm ▸ h1 : (⟨a, true, 1⟩ : InvSemiProd A (ZMod 2)) ∈ sub36In W₁ b₂).1)
      · have h1 : (⟨a, true, 0⟩ : InvSemiProd A (ZMod 2)) ∈ sub36Out W₁ (a : A ⧸ W₁) ⟨2, hk⟩ := Or.inr ⟨rfl, rfl⟩
        exact Bool.noConfusion ((he'.symm ▸ h1 : (⟨a, true, 0⟩ : InvSemiProd A (ZMod 2)) ∈ sub36In W₁ b₂).1)
    · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective q₁
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      have he' : sub36Out W₁ (a : A ⧸ W₁) k₁ = sub36Out W₁ q₂ k₂ := he
      have hk : k₁ = k₂ := by
        rcases k₁ with ⟨v₁, hk1⟩
        rcases k₂ with ⟨v₂, hk2⟩
        interval_cases v₁ <;> interval_cases v₂ <;> try rfl
        all_goals exfalso
        · have h : (⟨a, true, 0⟩ : InvSemiProd A (ZMod 2)) ∈ sub36Out W₁ q₂ ⟨1, hk2⟩ := he' ▸ Or.inr ⟨rfl, rfl, rfl⟩
          rcases h with ⟨h0, _⟩ | ⟨_, hv, _⟩; exact Bool.noConfusion h0; exact h10 hv.symm
        · have h : (⟨0, false, 1⟩ : InvSemiProd A (ZMod 2)) ∈ sub36Out W₁ (a : A ⧸ W₁) ⟨0, hk1⟩ := he'.symm ▸ Or.inl ⟨rfl, W₁.zero_mem⟩
          rcases h with ⟨_, hv, _⟩ | ⟨h0, _⟩; exact h10 hv; exact Bool.noConfusion h0
        · have h : (⟨a, true, 1⟩ : InvSemiProd A (ZMod 2)) ∈ sub36Out W₁ q₂ ⟨0, hk2⟩ := he' ▸ Or.inr ⟨rfl, rfl, rfl⟩
          rcases h with ⟨h0, _⟩ | ⟨_, hv, _⟩; exact Bool.noConfusion h0; exact h10 hv
        · have h : (⟨0, false, 1⟩ : InvSemiProd A (ZMod 2)) ∈ sub36Out W₁ (a : A ⧸ W₁) ⟨1, hk1⟩ := he'.symm ▸ Or.inl ⟨rfl, W₁.zero_mem⟩
          rcases h with ⟨_, hv, _⟩ | ⟨h0, _⟩; exact h10 hv; exact Bool.noConfusion h0
        · have h : (⟨0, false, 1⟩ : InvSemiProd A (ZMod 2)) ∈ sub36Out W₁ q₂ ⟨0, hk2⟩ := he' ▸ Or.inl ⟨rfl, W₁.zero_mem⟩
          rcases h with ⟨_, hv, _⟩ | ⟨h0, _⟩; exact h10 hv; exact Bool.noConfusion h0
        · have h : (⟨0, false, 1⟩ : InvSemiProd A (ZMod 2)) ∈ sub36Out W₁ q₂ ⟨1, hk2⟩ := he' ▸ Or.inl ⟨rfl, W₁.zero_mem⟩
          rcases h with ⟨_, hv, _⟩ | ⟨h0, _⟩; exact h10 hv; exact Bool.noConfusion h0
      subst hk
      have hq : (a : A ⧸ W₁) = q₂ := by
        rcases k₁ with ⟨v₁, hk1⟩
        interval_cases v₁
        · have h : (⟨a, true, 0⟩ : InvSemiProd A (ZMod 2)) ∈ sub36Out W₁ q₂ ⟨0, hk1⟩ := he' ▸ Or.inr ⟨rfl, rfl, rfl⟩
          rcases h with ⟨h0, _⟩ | ⟨_, _, hq⟩; exact Bool.noConfusion h0; exact hq
        · have h : (⟨a, true, 1⟩ : InvSemiProd A (ZMod 2)) ∈ sub36Out W₁ q₂ ⟨1, hk1⟩ := he' ▸ Or.inr ⟨rfl, rfl, rfl⟩
          rcases h with ⟨h0, _⟩ | ⟨_, _, hq⟩; exact Bool.noConfusion h0; exact hq
        · have h : (⟨a, true, 0⟩ : InvSemiProd A (ZMod 2)) ∈ sub36Out W₁ q₂ ⟨2, hk1⟩ := he' ▸ Or.inr ⟨rfl, rfl⟩
          rcases h with ⟨h0, _⟩ | ⟨_, hq⟩; exact Bool.noConfusion h0; exact hq
      subst hq; rfl
  have hc := Nat.card_le_card_of_injective f hf
  have hα : Nat.card α = ∑ W : AddSubgroup A, (2 + 3 * W.index) := by
    let : ∀ W : AddSubgroup A, Fintype (A ⧸ W) := fun _ => Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun W _ => ?_
    rw [Fintype.card_sum, Fintype.card_bool, Fintype.card_prod, Fintype.card_fin,
      ← Nat.card_eq_fintype_card]
    rfl
  exact hα ▸ hc

lemma addOrderOf_eq_one_imp_zero {A : Type*} [AddGroup A] {x : A} (h : addOrderOf x = 1) : x = 0 := by
  have := addOrderOf_nsmul_eq_zero x
  rw [h, one_nsmul] at this
  exact this

lemma card_addSubgroup_zmod_pow_two (p : ℕ) [Fact p.Prime] :
    let V := ZMod p × ZMod p
    Nat.card {W : AddSubgroup V // W.index = p} = p + 1 ∧
    Nat.card (AddSubgroup V) = p + 3 := by
  classical
  intro V
  have hp : p.Prime := Fact.out
  have hcardV : Nat.card V = p ^ 2 := by rw [Nat.card_prod, Nat.card_zmod, pow_two]
  let lines := {W : AddSubgroup V // W.index = p}
  have hWcard (W : lines) : Nat.card W.val = p := by
    have h := W.val.card_mul_index
    rw [hcardV, W.property, pow_two] at h
    exact Nat.eq_of_mul_eq_mul_right hp.pos h
  let gen (v : {x : V // x ≠ 0}) : lines :=
    ⟨AddSubgroup.zmultiples v.val, by
      have hord : addOrderOf v.val = p := by
        have hd : addOrderOf v.val ∣ p := by
          rw [addOrderOf_dvd_iff_nsmul_eq_zero, ← Nat.cast_smul_eq_nsmul (ZMod p),
            ZMod.natCast_self, zero_smul]
        rcases hp.eq_one_or_self_of_dvd _ hd with h1 | hp'
        · exact absurd (addOrderOf_eq_one_imp_zero h1) v.property
        · exact hp'
      have hcard : Nat.card (AddSubgroup.zmultiples v.val) = p := by
        rw [Nat.card_zmultiples, hord]
      have hmul := (AddSubgroup.zmultiples v.val).card_mul_index
      rw [hcard, hcardV, pow_two] at hmul
      exact Nat.eq_of_mul_eq_mul_left hp.pos hmul⟩
  have hfib (W : lines) : Nat.card {v : {x : V // x ≠ 0} // gen v = W} = p - 1 := by
    have hmem (v : {x : V // x ≠ 0}) : gen v = W ↔ v.val ∈ W.val := by
      constructor
      · intro h; have hv : v.val ∈ (gen v).val := AddSubgroup.mem_zmultiples v.val; rwa [h] at hv
      · intro hv; apply Subtype.ext
        exact AddSubgroup.eq_of_le_of_card_ge (AddSubgroup.zmultiples_le.mpr hv)
          (by rw [hWcard (gen v), hWcard W])
    let e : {v : {x : V // x ≠ 0} // gen v = W} ≃ {w : W.val // w ≠ 0} :=
      { toFun := fun ⟨v, hv⟩ => ⟨⟨v.val, (hmem v).mp hv⟩, fun h => v.property (congrArg Subtype.val h)⟩
        invFun := fun ⟨w, hw⟩ => ⟨⟨w.val, fun h => hw (Subtype.ext h)⟩, (hmem _).mpr w.property⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [Nat.card_congr e, card_ne_elem, hWcard W]
  have htotal : Nat.card {x : V // x ≠ 0} = Nat.card lines * (p - 1) := by
    let : Fintype lines := Fintype.ofFinite _
    let e : {x : V // x ≠ 0} ≃ (W : lines) × {v : {x : V // x ≠ 0} // gen v = W} :=
      { toFun := fun v => ⟨gen v, ⟨v, rfl⟩⟩, invFun := fun q => q.2.val,
        left_inv := fun _ => rfl, right_inv := fun ⟨W, ⟨v, hv⟩⟩ => by subst hv; rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hsum : (∑ W : lines, Fintype.card {v : {x : V // x ≠ 0} // gen v = W}) =
        ∑ _W : lines, (p - 1) := Finset.sum_congr rfl fun W _ => by
      rw [← Nat.card_eq_fintype_card, hfib W]
    rw [hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
  have hnz : Nat.card {x : V // x ≠ 0} = (p + 1) * (p - 1) := by
    rw [card_ne_elem, hcardV]
    have hp1 : 1 ≤ p := hp.one_le
    zify [hp1, show 1 ≤ p ^ 2 from one_le_pow₀ hp1]
    ring
  have hlines : Nat.card lines = p + 1 :=
    Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hp.one_lt) (htotal.symm.trans hnz)
  refine ⟨hlines, ?_⟩
  let g : AddSubgroup V ≃ Bool ⊕ lines :=
    { toFun := fun W =>
        if h1 : W.index = 1 then Sum.inl true
        else if h2 : W.index = p then Sum.inr ⟨W, h2⟩
        else Sum.inl false
      invFun := fun s => match s with | Sum.inl true => ⊤ | Sum.inl false => ⊥ | Sum.inr W => W.val
      left_inv := fun W => by
        obtain ⟨k, hk, hki⟩ := (Nat.dvd_prime_pow hp).mp (hcardV ▸ W.index_dvd_card)
        have hk2 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        rcases hk2 with rfl | rfl | rfl
        · simp only [pow_zero] at hki
          simp [AddSubgroup.index_eq_one.mp hki]
        · simp only [pow_one] at hki
          simp [hki, hp.ne_one]
        · have hne1 : W.index ≠ 1 := by rw [hki]; have := hp.one_lt; nlinarith
          have hnep : W.index ≠ p := by rw [hki]; have := hp.one_lt; nlinarith
          simp only [hne1, hnep, ↓reduceDIte]
          have hcard1 : Nat.card W = 1 := by
            have hmul := W.card_mul_index; rw [hki, hcardV] at hmul
            exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos 2) (by simpa using hmul)
          exact (AddSubgroup.card_eq_one.mp hcard1).symm
      right_inv := fun s => by
        rcases s with b | ⟨W, hW⟩
        · cases b
          · have hbot : (⊥ : AddSubgroup V).index = p ^ 2 := by rw [AddSubgroup.index_bot, hcardV]
            have hne1 : (⊥ : AddSubgroup V).index ≠ 1 := by rw [hbot]; have := hp.one_lt; nlinarith
            have hnep : (⊥ : AddSubgroup V).index ≠ p := by rw [hbot]; have := hp.one_lt; nlinarith
            simp only [hne1, hnep, ↓reduceDIte]
          · simp [AddSubgroup.index_top]
        · simp [hW, hp.ne_one] }
  rw [Nat.card_congr g, Nat.card_sum, card_bool_eq, hlines]
  omega

lemma witness_pq_ge_4 (p q : ℕ) [NeZero p] [NeZero q] (hp : 2 ≤ p) (hq : 2 ≤ q) :
    ∃ (Γ : Type) (_ : Group Γ), Nat.card Γ = p * q ∧ 4 ≤ Nat.card (Subgroup Γ) := by
  let Γ := Multiplicative (ZMod p × ZMod q)
  have hcard : Nat.card Γ = p * q := by
    change Nat.card (ZMod p × ZMod q) = p * q
    rw [Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
  refine ⟨Γ, inferInstance, hcard, ?_⟩
  have hp1 : (1 : ZMod p) ≠ 0 := by
    intro h; have := ZMod.val_one_eq_one_mod p
    rw [h, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at this; omega
  have hq1 : (1 : ZMod q) ≠ 0 := by
    intro h; have := ZMod.val_one_eq_one_mod q
    rw [h, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at this; omega
  let f : Fin 4 → AddSubgroup (ZMod p × ZMod q) := fun i =>
    match i with
    | ⟨0, _⟩ => (⊥ : AddSubgroup (ZMod p)).prod ⊥
    | ⟨1, _⟩ => (⊤ : AddSubgroup (ZMod p)).prod ⊥
    | ⟨2, _⟩ => (⊥ : AddSubgroup (ZMod p)).prod ⊤
    | ⟨3, _⟩ => (⊤ : AddSubgroup (ZMod p)).prod ⊤
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals exfalso
    · have := SetLike.ext_iff.mp hij (1, 0); simp [f, AddSubgroup.mem_prod, hp1] at this
    · have := SetLike.ext_iff.mp hij (0, 1); simp [f, AddSubgroup.mem_prod, hq1] at this
    · have := SetLike.ext_iff.mp hij (1, 0); simp [f, hp1] at this
    · have := SetLike.ext_iff.mp hij (1, 0); simp [f, AddSubgroup.mem_prod, hp1] at this
    · have := SetLike.ext_iff.mp hij (1, 0); simp [f, AddSubgroup.mem_prod, hp1] at this
    · have := SetLike.ext_iff.mp hij (0, 1); simp [f, AddSubgroup.mem_prod, hq1] at this
    · have := SetLike.ext_iff.mp hij (0, 1); simp [f, AddSubgroup.mem_prod, hq1] at this
    · have := SetLike.ext_iff.mp hij (1, 0); simp [f, AddSubgroup.mem_prod, hp1] at this
    · have := SetLike.ext_iff.mp hij (1, 0); simp [f, AddSubgroup.mem_prod, hp1] at this
    · have := SetLike.ext_iff.mp hij (1, 0); simp [f, hp1] at this
    · have := SetLike.ext_iff.mp hij (0, 1); simp [f, AddSubgroup.mem_prod, hq1] at this
    · have := SetLike.ext_iff.mp hij (1, 0); simp [f, AddSubgroup.mem_prod, hp1] at this
  calc 4 = Nat.card (Fin 4) := (Nat.card_fin 4).symm
    _ ≤ Nat.card (AddSubgroup (ZMod p × ZMod q)) := Nat.card_le_card_of_injective f hf
    _ = Nat.card (Subgroup Γ) := Nat.card_congr AddSubgroup.toSubgroup.toEquiv

lemma witness_2p2 (p : ℕ) [Fact p.Prime] :
    ∃ (Γ : Type) (_ : Group Γ), Nat.card Γ = 2 * p ^ 2 ∧
      2 * p ^ 2 + 2 * p + 4 ≤ Nat.card (Subgroup Γ) := by
  classical
  have hp : p.Prime := Fact.out
  let A := ZMod p × ZMod p
  let : Fintype (AddSubgroup A) := Fintype.ofFinite _
  refine ⟨InvSemiProd A PUnit, inferInstance, ?_, ?_⟩
  · rw [card_InvSemiProd, Nat.card_prod, Nat.card_zmod, Nat.card_unique, mul_one, pow_two, mul_comm]
  · have hge := invSemi_card_subgroups_ge (A := A)
    have ⟨hlines, _⟩ := card_addSubgroup_zmod_pow_two p
    have hcardA : Nat.card A = p ^ 2 := by rw [Nat.card_prod, Nat.card_zmod, pow_two]
    have htop_ne_bot : (⊤ : AddSubgroup A) ≠ ⊥ := by
      intro h; have := congrArg (fun W : AddSubgroup A => Nat.card W) h
      rw [AddSubgroup.card_top, AddSubgroup.card_bot, hcardA] at this
      have := hp.one_lt; nlinarith
    have hdisj : Disjoint ((Finset.univ : Finset (AddSubgroup A)).filter (fun W => W.index = p))
        {⊤, ⊥} := by
      rw [Finset.disjoint_right]
      intro W hW hF
      have hWp : W.index = p := (Finset.mem_filter.mp hF).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hW
      rcases hW with rfl | rfl
      · rw [AddSubgroup.index_top] at hWp; exact hp.ne_one hWp.symm
      · rw [AddSubgroup.index_bot, hcardA] at hWp; have := hp.one_lt; nlinarith
    have hsum_le : (∑ W ∈ ((Finset.univ : Finset (AddSubgroup A)).filter (fun W => W.index = p) ∪ {⊤, ⊥}),
        (1 + W.index)) ≤ ∑ W : AddSubgroup A, (1 + W.index) :=
      Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    rw [Finset.sum_union hdisj, Finset.sum_pair htop_ne_bot, AddSubgroup.index_top,
      AddSubgroup.index_bot, hcardA] at hsum_le
    have hmid : (∑ W ∈ (Finset.univ : Finset (AddSubgroup A)).filter (fun W => W.index = p),
        (1 + W.index)) = (p + 1) * (1 + p) := by
      rw [Finset.sum_congr rfl (fun W hW => by rw [(Finset.mem_filter.mp hW).2])]
      rw [Finset.sum_const, smul_eq_mul]
      congr 1
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, hlines]
    rw [hmid] at hsum_le
    have halg : 2 * p ^ 2 + 2 * p + 4 = (p + 1) * (1 + p) + ((1 + 1) + (1 + p ^ 2)) := by ring
    omega

lemma witness_36 :
    ∃ (Γ : Type) (_ : Group Γ), Nat.card Γ = 36 ∧ 78 ≤ Nat.card (Subgroup Γ) := by
  classical
  let A := ZMod 3 × ZMod 3
  let : Fintype (AddSubgroup A) := Fintype.ofFinite _
  refine ⟨InvSemiProd A (ZMod 2), inferInstance, ?_, ?_⟩
  · rw [card_InvSemiProd, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
  · have hge := invSemi36_card_subgroups_ge
    have ⟨hlines, _⟩ := card_addSubgroup_zmod_pow_two 3
    have hcardA : Nat.card A = 9 := by rw [Nat.card_prod, Nat.card_zmod]
    have htop_ne_bot : (⊤ : AddSubgroup A) ≠ ⊥ := by
      intro h; have := congrArg (fun W : AddSubgroup A => Nat.card W) h
      rw [AddSubgroup.card_top, AddSubgroup.card_bot, hcardA] at this; omega
    have hdisj : Disjoint ((Finset.univ : Finset (AddSubgroup A)).filter (fun W => W.index = 3))
        {⊤, ⊥} := by
      rw [Finset.disjoint_right]
      intro W hW hF
      have hWp : W.index = 3 := (Finset.mem_filter.mp hF).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hW
      rcases hW with rfl | rfl
      · rw [AddSubgroup.index_top] at hWp; omega
      · rw [AddSubgroup.index_bot, hcardA] at hWp; omega
    have hsum_le : (∑ W ∈ ((Finset.univ : Finset (AddSubgroup A)).filter (fun W => W.index = 3) ∪ {⊤, ⊥}),
        (2 + 3 * W.index)) ≤ ∑ W : AddSubgroup A, (2 + 3 * W.index) :=
      Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    rw [Finset.sum_union hdisj, Finset.sum_pair htop_ne_bot, AddSubgroup.index_top,
      AddSubgroup.index_bot, hcardA] at hsum_le
    have hmid : (∑ W ∈ (Finset.univ : Finset (AddSubgroup A)).filter (fun W => W.index = 3),
        (2 + 3 * W.index)) = 4 * (2 + 3 * 3) := by
      rw [Finset.sum_congr rfl (fun W hW => by rw [(Finset.mem_filter.mp hW).2])]
      rw [Finset.sum_const, smul_eq_mul]
      congr 1
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, hlines]
    rw [hmid] at hsum_le
    exact le_trans (by omega : 78 ≤ ∑ W : AddSubgroup A, (2 + 3 * W.index)) hge

lemma witness_45 :
    ∃ (Γ : Type) (_ : Group Γ), Nat.card Γ = 45 ∧ 12 ≤ Nat.card (Subgroup Γ) := by
  let A := ZMod 3 × ZMod 3
  let Γ := Multiplicative (A × ZMod 5)
  have hcard : Nat.card Γ = 45 := by
    change Nat.card (A × ZMod 5) = 45
    rw [Nat.card_prod, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
  refine ⟨Γ, inferInstance, hcard, ?_⟩
  let f : AddSubgroup A × Bool → AddSubgroup (A × ZMod 5) := fun ⟨W, b⟩ =>
    W.prod (if b then ⊤ else ⊥)
  have hf : Function.Injective f := by
    rintro ⟨W₁, b₁⟩ ⟨W₂, b₂⟩ he
    have hW : W₁ = W₂ := by
      ext a
      have := SetLike.ext_iff.mp he (a, 0)
      cases b₁ <;> cases b₂ <;> simpa [f, AddSubgroup.mem_prod] using this
    have hb : b₁ = b₂ := by
      have := SetLike.ext_iff.mp he (0, 1)
      have h10 : (1 : ZMod 5) ≠ 0 := by decide
      cases b₁ <;> cases b₂ <;> simp [f, AddSubgroup.mem_prod, W₁.zero_mem, W₂.zero_mem, h10] at this ⊢
    exact Prod.ext hW hb
  have hle := Nat.card_le_card_of_injective f hf
  rw [Nat.card_prod, card_bool_eq, (card_addSubgroup_zmod_pow_two 3).2] at hle
  calc 12 ≤ Nat.card (AddSubgroup (A × ZMod 5)) := hle
    _ = Nat.card (Subgroup Γ) := Nat.card_congr AddSubgroup.toSubgroup.toEquiv

lemma witness_dihedral_general (q : ℕ) [NeZero q] (hq : 2 ≤ q) :
    ∃ (Γ : Type) (_ : Group Γ), Nat.card Γ = 2 * q ∧ q + 3 ≤ Nat.card (Subgroup Γ) := by
  classical
  let : Fintype (AddSubgroup (ZMod q)) := Fintype.ofFinite _
  refine ⟨InvSemiProd (ZMod q) PUnit, inferInstance, ?_, ?_⟩
  · rw [card_InvSemiProd, Nat.card_zmod, Nat.card_unique, mul_one, mul_comm]
  · have hge := invSemi_card_subgroups_ge (A := ZMod q)
    have hne : (⊤ : AddSubgroup (ZMod q)) ≠ ⊥ := by
      intro h; have := congrArg (fun W : AddSubgroup (ZMod q) => Nat.card W) h
      rw [AddSubgroup.card_top, AddSubgroup.card_bot, Nat.card_zmod] at this; omega
    have hle : (∑ W ∈ ({⊤, ⊥} : Finset (AddSubgroup (ZMod q))), (1 + W.index)) ≤
        ∑ W : AddSubgroup (ZMod q), (1 + W.index) :=
      Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    rw [Finset.sum_pair hne, AddSubgroup.index_top, AddSubgroup.index_bot, Nat.card_zmod] at hle
    omega

lemma witness_42 :
    ∃ (Γ : Type) (_ : Group Γ), Nat.card Γ = 42 ∧ 36 ≤ Nat.card (Subgroup Γ) := by
  classical
  let : Fintype (AddSubgroup (ZMod 21)) := Fintype.ofFinite _
  refine ⟨InvSemiProd (ZMod 21) PUnit, inferInstance, ?_, ?_⟩
  · rw [card_InvSemiProd, Nat.card_zmod, Nat.card_unique]
  · have hge := invSemi_card_subgroups_ge (A := ZMod 21)
    let W3 : AddSubgroup (ZMod 21) := AddSubgroup.zmultiples (3 : ZMod 21)
    let W7 : AddSubgroup (ZMod 21) := AddSubgroup.zmultiples (7 : ZMod 21)
    have hW3i : W3.index = 3 := by
      have ho : addOrderOf (3 : ZMod 21) = 7 := by
        have := ZMod.addOrderOf_coe 3 (by decide : 21 ≠ 0)
        norm_num at this; exact this
      have hc : Nat.card W3 = 7 := by rw [Nat.card_zmultiples, ho]
      have hm := W3.card_mul_index; rw [hc, Nat.card_zmod] at hm; omega
    have hW7i : W7.index = 7 := by
      have ho : addOrderOf (7 : ZMod 21) = 3 := by
        have := ZMod.addOrderOf_coe 7 (by decide : 21 ≠ 0)
        norm_num at this; exact this
      have hc : Nat.card W7 = 3 := by rw [Nat.card_zmultiples, ho]
      have hm := W7.card_mul_index; rw [hc, Nat.card_zmod] at hm; omega
    have htop : (⊤ : AddSubgroup (ZMod 21)).index = 1 := AddSubgroup.index_top
    have hbot : (⊥ : AddSubgroup (ZMod 21)).index = 21 := by rw [AddSubgroup.index_bot, Nat.card_zmod]
    have h12 : (⊤ : AddSubgroup (ZMod 21)) ≠ W3 := fun h => by rw [h, hW3i] at htop; omega
    have h13 : (⊤ : AddSubgroup (ZMod 21)) ≠ W7 := fun h => by rw [h, hW7i] at htop; omega
    have h14 : (⊤ : AddSubgroup (ZMod 21)) ≠ ⊥ := fun h => by rw [h, hbot] at htop; omega
    have h23 : W3 ≠ W7 := fun h => by rw [h, hW7i] at hW3i; omega
    have h24 : W3 ≠ ⊥ := fun h => by rw [h, hbot] at hW3i; omega
    have h34 : W7 ≠ ⊥ := fun h => by rw [h, hbot] at hW7i; omega
    have hle : (∑ W ∈ ({⊤, W3, W7, ⊥} : Finset (AddSubgroup (ZMod 21))), (1 + W.index)) ≤
        ∑ W : AddSubgroup (ZMod 21), (1 + W.index) :=
      Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      h12, h13, h14, h23, h24, h34, or_self, not_false_eq_true, Finset.sum_singleton,
      htop, hW3i, hW7i, hbot] at hle
    omega

lemma card_addSubgroup_fin1_zmod2 : Nat.card (AddSubgroup (Fin 1 → ZMod 2)) = 2 := by
  classical
  have hcard : Nat.card (Fin 1 → ZMod 2) = 2 := by simp
  let g : AddSubgroup (Fin 1 → ZMod 2) ≃ Bool :=
    { toFun := fun W => decide (W = ⊤)
      invFun := fun b => if b then ⊤ else ⊥
      left_inv := fun W => by
        have hd : Nat.card W ∣ 2 := ⟨W.index, (W.card_mul_index.trans hcard).symm⟩
        rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h2
        · have hb : W = ⊥ := AddSubgroup.card_eq_one.mp h1
          have hne : (⊥ : AddSubgroup (Fin 1 → ZMod 2)) ≠ ⊤ := by
            intro he; have := congrArg (fun U : AddSubgroup (Fin 1 → ZMod 2) => Nat.card U) he
            rw [AddSubgroup.card_bot, AddSubgroup.card_top, hcard] at this; omega
          simp [hb, hne]
        · have ht : W = ⊤ := AddSubgroup.eq_top_of_card_eq W (h2.trans hcard.symm)
          simp [ht]
      right_inv := fun b => by
        cases b
        · have hne : (⊥ : AddSubgroup (Fin 1 → ZMod 2)) ≠ ⊤ := by
            intro he; have := congrArg (fun U : AddSubgroup (Fin 1 → ZMod 2) => Nat.card U) he
            rw [AddSubgroup.card_bot, AddSubgroup.card_top, hcard] at this; omega
          simp [hne]
        · simp }
  rw [Nat.card_congr g, card_bool_eq]

def addSubgroupEquivOfAddEquiv {A B : Type*} [AddGroup A] [AddGroup B] (e : A ≃+ B) :
    AddSubgroup A ≃ AddSubgroup B where
  toFun := fun W => W.map e.toAddMonoidHom
  invFun := fun W => W.map e.symm.toAddMonoidHom
  left_inv := fun W => by
    ext x; simp only [AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom]
    exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, h⟩ => by rw [e.symm_apply_apply] at h; exact h ▸ ha,
      fun hx => ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩⟩
  right_inv := fun W => by
    ext y; simp only [AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom]
    exact ⟨fun ⟨_, ⟨b, hb, rfl⟩, h⟩ => by rw [e.apply_symm_apply] at h; exact h ▸ hb,
      fun hy => ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩⟩

lemma card_addSubgroup_fin2_zmod2 : Nat.card (AddSubgroup (Fin 2 → ZMod 2)) = 5 := by
  let e : (Fin 2 → ZMod 2) ≃+ ZMod 2 × ZMod 2 :=
    { toFun := fun v => (v 0, v 1)
      invFun := fun p i => if i = 0 then p.1 else p.2
      left_inv := fun v => by ext i; fin_cases i <;> rfl
      right_inv := fun p => rfl
      map_add' := fun _ _ => rfl }
  rw [Nat.card_congr (addSubgroupEquivOfAddEquiv e), (card_addSubgroup_zmod_pow_two 2).2]

lemma witness_4q (q : ℕ) [NeZero q] (hq : 2 ≤ q) :
    ∃ (Γ : Type) (_ : Group Γ), Nat.card Γ = 4 * q ∧ 3 * q + 7 ≤ Nat.card (Subgroup Γ) := by
  classical
  let E := ZMod 2 × (Fin 1 → ZMod 2)
  let E₀ : AddSubgroup E := (AddMonoidHom.fst (ZMod 2) (Fin 1 → ZMod 2)).ker
  refine ⟨InvSemiProd (ZMod q) (Fin 1 → ZMod 2), inferInstance, ?_, ?_⟩
  · rw [card_InvSemiProd, Nat.card_zmod, Nat.card_fun, Nat.card_zmod, Nat.card_fin]; ring
  · have hge := dqC2_card_subgroups_ge q 1 hq
    dsimp only at hge
    have heE : Nat.card (AddSubgroup E) = 5 := by
      let e : E ≃+ (Fin 2 → ZMod 2) :=
        { toFun := fun p i => if i = 0 then p.1 else p.2 0
          invFun := fun v => (v 0, fun _ => v 1)
          left_inv := fun ⟨a, b⟩ => Prod.ext rfl (funext fun i => by fin_cases i; rfl)
          right_inv := fun v => by ext i; fin_cases i <;> rfl
          map_add' := fun _ _ => by ext i; fin_cases i <;> rfl }
      rw [Nat.card_congr (addSubgroupEquivOfAddEquiv e), card_addSubgroup_fin2_zmod2]
    have heE0 : Nat.card {W : AddSubgroup E // W ≤ E₀} = 2 := by
      let e0 : E₀ ≃+ (Fin 1 → ZMod 2) :=
        { toFun := fun x => x.val.2
          invFun := fun v => ⟨(0, v), rfl⟩
          left_inv := fun ⟨⟨a, v⟩, ha⟩ => by have ha0 : a = 0 := ha; subst ha0; rfl
          right_inv := fun _ => rfl, map_add' := fun _ _ => rfl }
      let eS : {W : AddSubgroup E // W ≤ E₀} ≃ AddSubgroup E₀ :=
        { toFun := fun W => W.val.addSubgroupOf E₀
          invFun := fun U => ⟨U.map E₀.subtype, fun x ⟨y, _, hy⟩ => hy ▸ y.property⟩
          left_inv := fun ⟨W, hW⟩ => Subtype.ext (by
            ext x; simp only [AddSubgroup.mem_map, AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_subtype]
            exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ hy, fun hx => ⟨⟨x, hW hx⟩, hx, rfl⟩⟩)
          right_inv := fun U => by ext x; simp [AddSubgroup.mem_addSubgroupOf] }
      rw [Nat.card_congr eS, Nat.card_congr (addSubgroupEquivOfAddEquiv e0),
        card_addSubgroup_fin1_zmod2]
    have hsplit : Nat.card {W : AddSubgroup E // W ≤ E₀} +
        Nat.card {W : AddSubgroup E // ¬ W ≤ E₀} = Nat.card (AddSubgroup E) := by
      let g : AddSubgroup E ≃ {W : AddSubgroup E // W ≤ E₀} ⊕ {W : AddSubgroup E // ¬ W ≤ E₀} :=
        { toFun := fun W => if h : W ≤ E₀ then Sum.inl ⟨W, h⟩ else Sum.inr ⟨W, h⟩
          invFun := Sum.elim Subtype.val Subtype.val
          left_inv := fun W => by by_cases h : W ≤ E₀ <;> simp [h]
          right_inv := fun s => by rcases s with ⟨W, h⟩ | ⟨W, h⟩ <;> simp [h] }
      rw [Nat.card_congr g, Nat.card_sum]
    have hnot : Nat.card {W : AddSubgroup E // ¬ W ≤ E₀} = 3 := by omega
    change 2 * Nat.card {W : AddSubgroup E // W ≤ E₀} + (1 + q) * Nat.card {W : AddSubgroup E // ¬ W ≤ E₀} ≤ _ at hge
    rw [heE0, hnot] at hge
    omega

lemma witness_8q (q : ℕ) [NeZero q] (hq : 2 ≤ q)
    (h3 : Nat.card (AddSubgroup (Fin 3 → ZMod 2)) = 16) :
    ∃ (Γ : Type) (_ : Group Γ), Nat.card Γ = 8 * q ∧ 11 * q + 21 ≤ Nat.card (Subgroup Γ) := by
  classical
  let E := ZMod 2 × (Fin 2 → ZMod 2)
  let E₀ : AddSubgroup E := (AddMonoidHom.fst (ZMod 2) (Fin 2 → ZMod 2)).ker
  refine ⟨InvSemiProd (ZMod q) (Fin 2 → ZMod 2), inferInstance, ?_, ?_⟩
  · rw [card_InvSemiProd, Nat.card_zmod, Nat.card_fun, Nat.card_zmod, Nat.card_fin]; ring
  · have hge := dqC2_card_subgroups_ge q 2 hq
    dsimp only at hge
    have heE : Nat.card (AddSubgroup E) = 16 := by
      let e : E ≃+ (Fin 3 → ZMod 2) :=
        { toFun := fun p i => match i with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2 0 | ⟨2, _⟩ => p.2 1
          invFun := fun v => (v 0, ![v 1, v 2])
          left_inv := fun ⟨a, b⟩ => Prod.ext rfl (funext fun i => by fin_cases i <;> rfl)
          right_inv := fun v => by ext i; fin_cases i <;> rfl
          map_add' := fun _ _ => by ext i; fin_cases i <;> rfl }
      rw [Nat.card_congr (addSubgroupEquivOfAddEquiv e), h3]
    have heE0 : Nat.card {W : AddSubgroup E // W ≤ E₀} = 5 := by
      let e0 : E₀ ≃+ (Fin 2 → ZMod 2) :=
        { toFun := fun x => x.val.2
          invFun := fun v => ⟨(0, v), rfl⟩
          left_inv := fun ⟨⟨a, v⟩, ha⟩ => by have ha0 : a = 0 := ha; subst ha0; rfl
          right_inv := fun _ => rfl, map_add' := fun _ _ => rfl }
      let eS : {W : AddSubgroup E // W ≤ E₀} ≃ AddSubgroup E₀ :=
        { toFun := fun W => W.val.addSubgroupOf E₀
          invFun := fun U => ⟨U.map E₀.subtype, fun x ⟨y, _, hy⟩ => hy ▸ y.property⟩
          left_inv := fun ⟨W, hW⟩ => Subtype.ext (by
            ext x; simp only [AddSubgroup.mem_map, AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_subtype]
            exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ hy, fun hx => ⟨⟨x, hW hx⟩, hx, rfl⟩⟩)
          right_inv := fun U => by ext x; simp [AddSubgroup.mem_addSubgroupOf] }
      rw [Nat.card_congr eS, Nat.card_congr (addSubgroupEquivOfAddEquiv e0),
        card_addSubgroup_fin2_zmod2]
    have hsplit : Nat.card {W : AddSubgroup E // W ≤ E₀} +
        Nat.card {W : AddSubgroup E // ¬ W ≤ E₀} = Nat.card (AddSubgroup E) := by
      let g : AddSubgroup E ≃ {W : AddSubgroup E // W ≤ E₀} ⊕ {W : AddSubgroup E // ¬ W ≤ E₀} :=
        { toFun := fun W => if h : W ≤ E₀ then Sum.inl ⟨W, h⟩ else Sum.inr ⟨W, h⟩
          invFun := Sum.elim Subtype.val Subtype.val
          left_inv := fun W => by by_cases h : W ≤ E₀ <;> simp [h]
          right_inv := fun s => by rcases s with ⟨W, h⟩ | ⟨W, h⟩ <;> simp [h] }
      rw [Nat.card_congr g, Nat.card_sum]
    have hnot : Nat.card {W : AddSubgroup E // ¬ W ≤ E₀} = 11 := by omega
    change 2 * Nat.card {W : AddSubgroup E // W ≤ E₀} + (1 + q) * Nat.card {W : AddSubgroup E // ¬ W ≤ E₀} ≤ _ at hge
    rw [heE0, hnot] at hge
    omega

lemma witness_16q (q : ℕ) [NeZero q] (hq : 2 ≤ q)
    (h3 : Nat.card (AddSubgroup (Fin 3 → ZMod 2)) = 16)
    (h4 : Nat.card (AddSubgroup (Fin 4 → ZMod 2)) = 67) :
    ∃ (Γ : Type) (_ : Group Γ), Nat.card Γ = 16 * q ∧ 51 * q + 83 ≤ Nat.card (Subgroup Γ) := by
  classical
  let E := ZMod 2 × (Fin 3 → ZMod 2)
  let E₀ : AddSubgroup E := (AddMonoidHom.fst (ZMod 2) (Fin 3 → ZMod 2)).ker
  refine ⟨InvSemiProd (ZMod q) (Fin 3 → ZMod 2), inferInstance, ?_, ?_⟩
  · rw [card_InvSemiProd, Nat.card_zmod, Nat.card_fun, Nat.card_zmod, Nat.card_fin]; ring
  · have hge := dqC2_card_subgroups_ge q 3 hq
    dsimp only at hge
    have heE : Nat.card (AddSubgroup E) = 67 := by
      let e : E ≃+ (Fin 4 → ZMod 2) :=
        { toFun := fun p i => match i with
            | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2 0 | ⟨2, _⟩ => p.2 1 | ⟨3, _⟩ => p.2 2
          invFun := fun v => (v 0, ![v 1, v 2, v 3])
          left_inv := fun ⟨a, b⟩ => Prod.ext rfl (funext fun i => by fin_cases i <;> rfl)
          right_inv := fun v => by ext i; fin_cases i <;> rfl
          map_add' := fun _ _ => by ext i; fin_cases i <;> rfl }
      rw [Nat.card_congr (addSubgroupEquivOfAddEquiv e), h4]
    have heE0 : Nat.card {W : AddSubgroup E // W ≤ E₀} = 16 := by
      let e0 : E₀ ≃+ (Fin 3 → ZMod 2) :=
        { toFun := fun x => x.val.2
          invFun := fun v => ⟨(0, v), rfl⟩
          left_inv := fun ⟨⟨a, v⟩, ha⟩ => by have ha0 : a = 0 := ha; subst ha0; rfl
          right_inv := fun _ => rfl, map_add' := fun _ _ => rfl }
      let eS : {W : AddSubgroup E // W ≤ E₀} ≃ AddSubgroup E₀ :=
        { toFun := fun W => W.val.addSubgroupOf E₀
          invFun := fun U => ⟨U.map E₀.subtype, fun x ⟨y, _, hy⟩ => hy ▸ y.property⟩
          left_inv := fun ⟨W, hW⟩ => Subtype.ext (by
            ext x; simp only [AddSubgroup.mem_map, AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_subtype]
            exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ hy, fun hx => ⟨⟨x, hW hx⟩, hx, rfl⟩⟩)
          right_inv := fun U => by ext x; simp [AddSubgroup.mem_addSubgroupOf] }
      rw [Nat.card_congr eS, Nat.card_congr (addSubgroupEquivOfAddEquiv e0), h3]
    have hsplit : Nat.card {W : AddSubgroup E // W ≤ E₀} +
        Nat.card {W : AddSubgroup E // ¬ W ≤ E₀} = Nat.card (AddSubgroup E) := by
      let g : AddSubgroup E ≃ {W : AddSubgroup E // W ≤ E₀} ⊕ {W : AddSubgroup E // ¬ W ≤ E₀} :=
        { toFun := fun W => if h : W ≤ E₀ then Sum.inl ⟨W, h⟩ else Sum.inr ⟨W, h⟩
          invFun := Sum.elim Subtype.val Subtype.val
          left_inv := fun W => by by_cases h : W ≤ E₀ <;> simp [h]
          right_inv := fun s => by rcases s with ⟨W, h⟩ | ⟨W, h⟩ <;> simp [h] }
      rw [Nat.card_congr g, Nat.card_sum]
    have hnot : Nat.card {W : AddSubgroup E // ¬ W ≤ E₀} = 51 := by omega
    change 2 * Nat.card {W : AddSubgroup E // W ≤ E₀} + (1 + q) * Nat.card {W : AddSubgroup E // ¬ W ≤ E₀} ≤ _ at hge
    rw [heE0, hnot] at hge
    omega

end Witnesses

end MO242Le100


/-!
Part 2 of mo-242299 (|G| ≤ 100):
- Section 2: Prime-power index-preserving embedding (reusing OMA242299 by @cenyejinxi
  from proofs/mo-242299.R2.H1.R1.H1.lean + Sylow extension to arbitrary finite groups)
- Section 3: Core fiber-counting lemmas:
  1. `normal_prime_index_fiber_le_normalizer`
  2. `normal_prime_index_fiber_sylow`
  3. `normal_prime_index_fiber_zero_of_normal_not_normal`
  4. `normal_prime_index_interval_sum`
  5. `coprime_abelian_complements_card`
  6. `prime_order_normal_layer_fiber_bound`
-/

-- Source: proofs/mo-242299.R2.H1.R1.H1.lean (credit: @cenyejinxi)
namespace OMA242299

section Prod

variable {p : ℕ} {V : Type} [AddCommGroup V]

lemma prod_bot_inj {U U' : AddSubgroup V}
    (h : U.prod (⊥ : AddSubgroup (ZMod p)) = U'.prod ⊥) : U = U' := by
  ext w
  have := SetLike.ext_iff.mp h (w, 0)
  simpa [AddSubgroup.mem_prod] using this

lemma index_prod_bot (U : AddSubgroup V) :
    (U.prod (⊥ : AddSubgroup (ZMod p))).index = U.index * p := by
  rw [AddSubgroup.index_prod, AddSubgroup.index_bot, Nat.card_zmod]

end Prod

section Eside

variable {p : ℕ} {V : Type} [AddCommGroup V] [Module (ZMod p) V]

def shear (v : V) : V × ZMod p →+ V :=
  AddMonoidHom.fst V (ZMod p) -
    (LinearMap.toSpanSingleton (ZMod p) V v).toAddMonoidHom.comp (AddMonoidHom.snd V (ZMod p))

lemma shear_apply (v : V) (x : V × ZMod p) : shear v x = x.1 - x.2 • v := rfl

lemma shear_surjective (v : V) : Function.Surjective (shear (p := p) v) := fun w =>
  ⟨(w, 0), by simp [shear_apply]⟩

def Psi (U : AddSubgroup V) (v : V) : AddSubgroup (V × ZMod p) := U.comap (shear v)

lemma mem_Psi {U : AddSubgroup V} {v : V} {x : V × ZMod p} :
    x ∈ Psi U v ↔ x.1 - x.2 • v ∈ U := Iff.rfl

lemma index_Psi (U : AddSubgroup V) (v : V) : (Psi (p := p) U v).index = U.index :=
  AddSubgroup.index_comap_of_surjective U (shear_surjective v)

lemma Psi_inj {U U' : AddSubgroup V} {v v' : V} (h : Psi (p := p) U v = Psi U' v') :
    U = U' ∧ v - v' ∈ U' := by
  constructor
  · ext w
    have := SetLike.ext_iff.mp h (w, 0)
    simpa [mem_Psi] using this
  · have : ((v, 1) : V × ZMod p) ∈ Psi U v := by simp [mem_Psi]
    rw [h] at this
    simpa [mem_Psi] using this

lemma prod_ne_Psi [Fact p.Prime] (U U' : AddSubgroup V) (v : V) :
    U.prod (⊥ : AddSubgroup (ZMod p)) ≠ Psi U' v := by
  intro h
  have : ((v, 1) : V × ZMod p) ∈ Psi U' v := by simp [mem_Psi]
  rw [← h, AddSubgroup.mem_prod] at this
  exact one_ne_zero (AddSubgroup.mem_bot.mp this.2)

end Eside

section Gside

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G]

lemma exists_zpow_inv_mul_mem (M : Subgroup G) [M.Normal] (hM : M.index = p) {x : G}
    (hx : x ∉ M) (y : G) : ∃ i : ℤ, (x ^ i)⁻¹ * y ∈ M := by
  have hx1 : (x : G ⧸ M) ≠ 1 := fun h => hx ((QuotientGroup.eq_one_iff x).mp h)
  have hy : (y : G ⧸ M) ∈ Subgroup.zpowers (x : G ⧸ M) := mem_zpowers_of_prime_card hM hx1
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp hy
  refine ⟨i, ?_⟩
  rw [← QuotientGroup.eq, QuotientGroup.mk_zpow]
  exact hi

lemma le_of_common (M : Subgroup G) [M.Normal] (hM : M.index = p) {K₁ K₂ : Subgroup G} {x : G}
    (hx1 : x ∈ K₁) (hx2 : x ∈ K₂) (hxM : x ∉ M) (h : ∀ y ∈ K₁, y ∈ M → y ∈ K₂) : K₁ ≤ K₂ := by
  intro y hy
  obtain ⟨i, hi⟩ := exists_zpow_inv_mul_mem M hM hxM y
  have h1 : (x ^ i)⁻¹ * y ∈ K₂ := h _ (K₁.mul_mem (K₁.inv_mem (K₁.zpow_mem hx1 i)) hy) hi
  have h2 : y = x ^ i * ((x ^ i)⁻¹ * y) := by group
  rw [h2]
  exact K₂.mul_mem (K₂.zpow_mem hx2 i) h1

lemma relIndex_eq_index_of_not_le (M : Subgroup G) [M.Normal] (hM : M.index = p)
    (K : Subgroup G) (hK : ¬ K ≤ M) : K.relIndex M = K.index := by
  have hp : p.Prime := Fact.out
  have h1 : M.relIndex K = p := by
    have hd : M.relIndex K ∣ p := hM ▸ Subgroup.relIndex_dvd_index_of_normal M K
    rcases hp.eq_one_or_self_of_dvd _ hd with h | h
    · exact absurd (Subgroup.relIndex_eq_one.mp h) hK
    · exact h
  have h2 : (K ⊓ M).relIndex K * K.index = (K ⊓ M).index :=
    Subgroup.relIndex_mul_index inf_le_left
  have h3 : (K ⊓ M).relIndex M * M.index = (K ⊓ M).index :=
    Subgroup.relIndex_mul_index inf_le_right
  rw [Subgroup.inf_relIndex_left, h1] at h2
  rw [Subgroup.inf_relIndex_right, hM] at h3
  have h4 : p * K.index = p * K.relIndex M := by rw [h2, ← h3, mul_comm]
  exact (Nat.eq_of_mul_eq_mul_left hp.pos h4).symm

lemma exists_transfer {M : Type} [Group M] [Finite M] {V : Type} [AddCommGroup V] [Finite V]
    (K : Subgroup M) (U : AddSubgroup V) (h : U.index = K.index) :
    ∃ e : M → V, ∀ m₁ m₂ : M, e m₁ - e m₂ ∈ U → m₁⁻¹ * m₂ ∈ K := by
  obtain ⟨ι⟩ : Nonempty (M ⧸ K ≃ V ⧸ U) := Finite.card_eq.mp h.symm
  refine ⟨fun m => (ι (m : M ⧸ K)).out, fun m₁ m₂ hm => ?_⟩
  have h1 : (((ι (m₁ : M ⧸ K)).out : V) : V ⧸ U) = (((ι (m₂ : M ⧸ K)).out : V) : V ⧸ U) := by
    rw [QuotientAddGroup.eq]
    have := U.neg_mem hm
    rwa [neg_sub, sub_eq_neg_add] at this
  rw [QuotientAddGroup.out_eq', QuotientAddGroup.out_eq'] at h1
  exact QuotientGroup.eq.mp (ι.injective h1)

lemma exists_normal_index_prime [Finite G] (hG : IsPGroup p G) (H : Subgroup G) {k : ℕ}
    (hH : H.index = p ^ (k + 1)) : ∃ M : Subgroup G, M.Normal ∧ M.index = p ∧ H ≤ M := by
  have hp : p.Prime := Fact.out
  obtain ⟨N, hN⟩ := IsPGroup.iff_card.mp hG
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp (hG.to_subgroup H)
  have h1 : p ^ a * p ^ (k + 1) = p ^ N := by
    rw [← ha, ← hH, ← hN]
    exact H.card_mul_index
  have h2 : a + (k + 1) = N := Nat.pow_right_injective hp.two_le (by
    show p ^ (a + (k + 1)) = p ^ N
    rw [pow_add]
    exact h1)
  obtain ⟨M, hMc, hHM⟩ := Sylow.exists_subgroup_card_pow_prime_le p (m := N - 1)
    (by rw [hN]; exact pow_dvd_pow p (Nat.sub_le N 1)) H ha (by omega)
  have hMi : M.index = p := by
    have h3 := M.card_mul_index
    rw [hMc, hN] at h3
    have h4 : p ^ (N - 1) * p = p ^ N := by
      rw [← pow_succ]
      congr 1
      omega
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) (h3.trans h4.symm)
  refine ⟨M, Subgroup.normal_of_index_eq_minFac_card ?_, hMi, hHM⟩
  rw [hMi, hN, Nat.Prime.pow_minFac hp (by omega)]

lemma step {V : Type} [AddCommGroup V] [Module (ZMod p) V] [Finite V] [Finite G]
    (M : Subgroup G) [M.Normal] (hM : M.index = p) (H : Subgroup G)
    (f : {K : Subgroup M // H.subgroupOf M ≤ K} → AddSubgroup V) (hf : Function.Injective f)
    (hfi : ∀ K, (f K).index = K.val.index) :
    ∃ F : {K : Subgroup G // H ≤ K} → AddSubgroup (V × ZMod p),
      Function.Injective F ∧ ∀ K, (F K).index = K.val.index := by
  classical
  have hp : p.Prime := Fact.out
  obtain ⟨t, ht⟩ : ∃ t : G, t ∉ M := by
    by_contra hcon
    have h0 : M = ⊤ :=
      (Subgroup.eq_top_iff' M).mpr fun x => by_contra fun hx => hcon ⟨x, hx⟩
    rw [h0, Subgroup.index_top] at hM
    exact hp.one_lt.ne hM
  choose e he using fun K' : {K : Subgroup M // H.subgroupOf M ≤ K} =>
    exists_transfer K'.val (f K') (hfi K')
  have hc : ∀ K : Subgroup G, ¬ K ≤ M → ∃ m : M, t * (m : G) ∈ K := by
    intro K hK
    obtain ⟨x, hxK, hxM⟩ := SetLike.not_le_iff_exists.mp hK
    obtain ⟨i, hi⟩ := exists_zpow_inv_mul_mem M hM hxM t
    refine ⟨⟨t⁻¹ * x ^ i, ?_⟩, ?_⟩
    · have := M.inv_mem hi
      rwa [mul_inv_rev, inv_inv] at this
    · simpa using K.zpow_mem hxK i
  choose c hc' using hc
  let sub : {K : Subgroup G // H ≤ K} → {K : Subgroup M // H.subgroupOf M ≤ K} :=
    fun K => ⟨K.val.subgroupOf M, Subgroup.subgroupOf_mono M K.property⟩
  refine ⟨fun K => if h : K.val ≤ M then (f (sub K)).prod ⊥
    else Psi (f (sub K)) (e (sub K) (c K.val h)), ?_, ?_⟩
  · intro K₁ K₂ hK
    by_cases h1 : K₁.val ≤ M <;> by_cases h2 : K₂.val ≤ M
    · simp only [dif_pos h1, dif_pos h2] at hK
      have h3 : K₁.val.subgroupOf M = K₂.val.subgroupOf M :=
        congrArg Subtype.val (hf (prod_bot_inj hK))
      rw [Subgroup.subgroupOf_inj, inf_eq_left.mpr h1, inf_eq_left.mpr h2] at h3
      exact Subtype.ext h3
    · simp only [dif_pos h1, dif_neg h2] at hK
      exact absurd hK (prod_ne_Psi _ _ _)
    · simp only [dif_neg h1, dif_pos h2] at hK
      exact absurd hK.symm (prod_ne_Psi _ _ _)
    · simp only [dif_neg h1, dif_neg h2] at hK
      obtain ⟨hU, hv⟩ := Psi_inj hK
      have hs : sub K₁ = sub K₂ := hf hU
      rw [hs] at hv
      have hm : ((c K₁.val h1 : G))⁻¹ * (c K₂.val h2 : G) ∈ K₂.val := he (sub K₂) _ _ hv
      have hinf : K₁.val ⊓ M = K₂.val ⊓ M :=
        Subgroup.subgroupOf_inj.mp (congrArg Subtype.val hs)
      have hx1 : t * (c K₁.val h1 : G) ∈ K₁.val := hc' K₁.val h1
      have hx2 : t * (c K₁.val h1 : G) ∈ K₂.val := by
        have h6 := K₂.val.mul_mem (hc' K₂.val h2) (K₂.val.inv_mem hm)
        simpa [mul_assoc] using h6
      have hxM : t * (c K₁.val h1 : G) ∉ M := fun h =>
        ht (by simpa using M.mul_mem h (M.inv_mem (c K₁.val h1).2))
      apply Subtype.ext
      apply le_antisymm
      · refine le_of_common M hM hx1 hx2 hxM (fun y hy hyM => ?_)
        have h7 : y ∈ K₁.val ⊓ M := ⟨hy, hyM⟩
        rw [hinf] at h7
        exact h7.1
      · refine le_of_common M hM hx2 hx1 hxM (fun y hy hyM => ?_)
        have h7 : y ∈ K₂.val ⊓ M := ⟨hy, hyM⟩
        rw [← hinf] at h7
        exact h7.1
  · intro K
    by_cases h : K.val ≤ M
    · simp only [dif_pos h]
      rw [index_prod_bot, hfi, ← hM]
      exact Subgroup.relIndex_mul_index h
    · simp only [dif_neg h]
      rw [index_Psi, hfi]
      exact relIndex_eq_index_of_not_le M hM K.val h

theorem key (p : ℕ) [Fact p.Prime] (k : ℕ) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module (ZMod p) V), Nat.card V = p ^ k ∧
      ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G), IsPGroup p G → H.index = p ^ k →
        ∃ f : {K : Subgroup G // H ≤ K} → AddSubgroup V,
          Function.Injective f ∧ ∀ K, (f K).index = K.val.index := by
  have hp : p.Prime := Fact.out
  induction k with
  | zero =>
    refine ⟨PUnit, inferInstance, inferInstance, by simp, ?_⟩
    intro G _ _ H _ hH
    have hH' : H = ⊤ := Subgroup.index_eq_one.mp (by simpa using hH)
    have htop : ∀ K : {K : Subgroup G // H ≤ K}, K.val = ⊤ := fun K =>
      top_unique (hH' ▸ K.property)
    refine ⟨fun _ => ⊤, fun K₁ K₂ _ => Subtype.ext ((htop K₁).trans (htop K₂).symm), fun K => ?_⟩
    rw [htop K, Subgroup.index_top, AddSubgroup.index_top]
  | succ k ih =>
    obtain ⟨V, _, _, hV, ih⟩ := ih
    have : Finite V := Nat.finite_of_card_ne_zero (by rw [hV]; exact pow_ne_zero _ hp.ne_zero)
    refine ⟨V × ZMod p, inferInstance, inferInstance, ?_, ?_⟩
    · rw [Nat.card_prod, hV, Nat.card_zmod, pow_succ]
    intro G _ _ H hG hH
    obtain ⟨M, hMn, hMi, hHM⟩ := exists_normal_index_prime hG H hH
    have := hMn
    have hH' : (H.subgroupOf M).index = p ^ k := by
      have h1 : H.relIndex M * M.index = H.index := Subgroup.relIndex_mul_index hHM
      rw [hMi, hH, pow_succ] at h1
      exact Nat.eq_of_mul_eq_mul_right hp.pos h1
    obtain ⟨f, hf, hfi⟩ := ih M (H.subgroupOf M) (hG.to_subgroup M) hH'
    exact step M hMi H f hf hfi

end Gside

end OMA242299

namespace MO242Le100

open Subgroup

lemma card_ne_elem2 {α : Type*} [Finite α] (a : α) :
    Nat.card {x : α // x ≠ a} = Nat.card α - 1 := by
  classical
  let : Fintype α := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq]

lemma card_bool_eq2 : Nat.card Bool = 2 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_bool]

lemma z2_eq_zero_or_one2 (e : ZMod 2) : e = 0 ∨ e = 1 := by
  rcases e with ⟨v, hv⟩
  interval_cases v
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma z2_add_self2 (e : ZMod 2) : e + e = 0 := by
  fin_cases e <;> decide

lemma addOrderOf_eq_one_imp_zero2 {A : Type*} [AddGroup A] {x : A} (h : addOrderOf x = 1) : x = 0 := by
  have := addOrderOf_nsmul_eq_zero x
  rw [h, one_nsmul] at this
  exact this

lemma subgroup_eq_of_le_of_index_eq {G : Type*} [Group G] [Finite G] {H K : Subgroup G}
    (hle : H ≤ K) (hidx : K.index = H.index) : K = H := by
  have h1 := H.card_mul_index
  have h2 := K.card_mul_index
  rw [hidx] at h2
  have hpos : 0 < H.index := Nat.pos_of_ne_zero H.index_ne_zero_of_finite
  have hcard : Nat.card H = Nat.card K := Nat.eq_of_mul_eq_mul_right hpos (h1.trans h2.symm)
  exact (Subgroup.eq_of_le_of_card_ge hle hcard.ge).symm

lemma nat_card_eq_zero_of_isEmpty {α : Type*} [IsEmpty α] : Nat.card α = 0 := by
  let : Fintype α := Fintype.ofIsEmpty
  rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]

-- ============================================================================
-- Section 2: Prime-Power Index-Preserving Embedding for Arbitrary Finite Groups
-- ============================================================================

section PrimePower

/-- If `P` and `H` have coprime indices in a finite group `G`, then `P` acts transitively on `G / H`,
    and restricting `[H, G]` to `[H.subgroupOf P, P]` is injective and index-preserving. -/
lemma coprime_index_restrict {G : Type*} [Group G] [Finite G] (P H : Subgroup G)
    (hcop : Nat.Coprime P.index H.index) :
    (∀ g : G, ∃ x ∈ P, ∃ h ∈ H, x * h = g) ∧
    (∀ K : Subgroup G, H ≤ K → (K.subgroupOf P).index = K.index) ∧
    Function.Injective (fun K : {K : Subgroup G // H ≤ K} =>
      (⟨K.val.subgroupOf P, Subgroup.subgroupOf_mono P K.property⟩ :
        {L : Subgroup P // H.subgroupOf P ≤ L})) := by
  classical
  have hrel (K : Subgroup G) (hHK : H ≤ K) : (K.subgroupOf P).index = K.index := by
    let φK : P ⧸ K.subgroupOf P → G ⧸ K :=
      Quotient.lift (fun x : P => ((x : G) : G ⧸ K)) (fun a b hab => by
        have hab' : a⁻¹ * b ∈ K.subgroupOf P := (QuotientGroup.leftRel_apply (s := K.subgroupOf P)).mp hab
        exact QuotientGroup.eq.mpr hab')
    have hφK_inj : Function.Injective φK := by
      intro q₁ q₂ hq
      obtain ⟨a, rfl⟩ := Quotient.exists_rep q₁
      obtain ⟨b, rfl⟩ := Quotient.exists_rep q₂
      have hq' : ((a : G) : G ⧸ K) = ((b : G) : G ⧸ K) := hq
      have hmem : (a : G)⁻¹ * (b : G) ∈ K := QuotientGroup.eq.mp hq'
      exact QuotientGroup.eq.mpr (show a⁻¹ * b ∈ K.subgroupOf P from hmem)
    have hle : (K.subgroupOf P).index ≤ K.index := Nat.card_le_card_of_injective φK hφK_inj
    have h1 : K.relIndex P * P.index = (K ⊓ P).index := by
      rw [← Subgroup.inf_relIndex_right, Subgroup.relIndex_mul_index inf_le_right]
    have h2 : P.relIndex K * K.index = (K ⊓ P).index := by
      rw [← Subgroup.inf_relIndex_left, Subgroup.relIndex_mul_index inf_le_left]
    have hcopK : Nat.Coprime P.index K.index :=
      hcop.coprime_dvd_right (Subgroup.index_dvd_of_le hHK)
    have hd2 : K.index ∣ K.relIndex P := by
      have hdiv : K.index ∣ K.relIndex P * P.index := by
        rw [h1, ← h2]; exact dvd_mul_left _ _
      exact hcopK.symm.dvd_of_dvd_mul_right hdiv
    have hpos : 0 < K.relIndex P := Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite)
    exact le_antisymm hle (Nat.le_of_dvd hpos hd2)
  have htrans : ∀ g : G, ∃ x ∈ P, ∃ h ∈ H, x * h = g := by
    let φ : P ⧸ H.subgroupOf P → G ⧸ H :=
      Quotient.lift (fun x : P => ((x : G) : G ⧸ H)) (fun a b hab => by
        have hab' : a⁻¹ * b ∈ H.subgroupOf P := (QuotientGroup.leftRel_apply (s := H.subgroupOf P)).mp hab
        exact QuotientGroup.eq.mpr hab')
    have hφinj : Function.Injective φ := by
      intro q₁ q₂ hq
      obtain ⟨a, rfl⟩ := Quotient.exists_rep q₁
      obtain ⟨b, rfl⟩ := Quotient.exists_rep q₂
      have hq' : ((a : G) : G ⧸ H) = ((b : G) : G ⧸ H) := hq
      have hmem : (a : G)⁻¹ * (b : G) ∈ H := QuotientGroup.eq.mp hq'
      exact QuotientGroup.eq.mpr (show a⁻¹ * b ∈ H.subgroupOf P from hmem)
    let : Fintype (P ⧸ H.subgroupOf P) := Fintype.ofFinite _
    let : Fintype (G ⧸ H) := Fintype.ofFinite _
    have hcard : Fintype.card (P ⧸ H.subgroupOf P) = Fintype.card (G ⧸ H) := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
      exact hrel H le_rfl
    have hsurj : Function.Surjective φ :=
      ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφinj, hcard⟩).2
    intro g
    obtain ⟨q, hq⟩ := hsurj (g : G ⧸ H)
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    have hq' : ((x : G) : G ⧸ H) = (g : G ⧸ H) := hq
    have hmem : (x : G)⁻¹ * g ∈ H := QuotientGroup.eq.mp hq'
    exact ⟨x.val, x.property, (x : G)⁻¹ * g, hmem, mul_inv_cancel_left _ _⟩
  refine ⟨htrans, hrel, ?_⟩
  intro K₁ K₂ hK
  have hinf : K₁.val ⊓ P = K₂.val ⊓ P :=
    Subgroup.subgroupOf_inj.mp (congrArg Subtype.val hK)
  apply Subtype.ext
  ext g
  obtain ⟨x, hxP, h, hhH, rfl⟩ := htrans g
  have h1 : x * h ∈ K₁.val ↔ x ∈ K₁.val ⊓ P := by
    constructor
    · intro hxh
      exact ⟨by simpa using K₁.val.mul_mem hxh (K₁.val.inv_mem (K₁.property hhH)), hxP⟩
    · intro hxK
      exact K₁.val.mul_mem hxK.1 (K₁.property hhH)
  have h2 : x * h ∈ K₂.val ↔ x ∈ K₂.val ⊓ P := by
    constructor
    · intro hxh
      exact ⟨by simpa using K₂.val.mul_mem hxh (K₂.val.inv_mem (K₂.property hhH)), hxP⟩
    · intro hxK
      exact K₂.val.mul_mem hxK.1 (K₂.property hhH)
  rw [h1, h2, hinf]

theorem prime_power_embedding (p k : ℕ) [Fact p.Prime] {G : Type} [Group G] [Finite G]
    (H : Subgroup G) (hH : H.index = p ^ k) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module (ZMod p) V), Nat.card V = p ^ k ∧
      ∃ f : {K : Subgroup G // H ≤ K} → AddSubgroup V,
        Function.Injective f ∧ ∀ K, (f K).index = K.val.index := by
  have hp : p.Prime := Fact.out
  let P : Sylow p G := default
  have hcop : Nat.Coprime (P : Subgroup G).index H.index := by
    rw [hH]
    exact (hp.coprime_iff_not_dvd.mpr P.not_dvd_index).symm.pow_right k
  obtain ⟨_, hrel, hinj⟩ := coprime_index_restrict (P : Subgroup G) H hcop
  have hHP : (H.subgroupOf (P : Subgroup G)).index = p ^ k := (hrel H le_rfl).trans hH
  obtain ⟨V, _, _, hV, hall⟩ := OMA242299.key p k
  obtain ⟨fP, hfP, hfPi⟩ := hall (P : Subgroup G) (H.subgroupOf (P : Subgroup G)) P.isPGroup' hHP
  refine ⟨V, inferInstance, inferInstance, hV,
    fun K => fP ⟨K.val.subgroupOf (P : Subgroup G), Subgroup.subgroupOf_mono _ K.property⟩,
    hfP.comp hinj, fun K => (hfPi _).trans (hrel K.val K.property)⟩

theorem prime_power_comparison (p k : ℕ) [Fact p.Prime] {G : Type} [Group G] [Finite G]
    (H : Subgroup G) (hH : H.index = p ^ k) :
    ∃ (Γ : Type) (_ : Group Γ), Nat.card Γ = H.index ∧
      Nat.card {K : Subgroup G // H ≤ K} ≤ Nat.card (Subgroup Γ) := by
  have hp : p.Prime := Fact.out
  obtain ⟨V, _, _, hV, f, hf, _⟩ := prime_power_embedding p k H hH
  have : Finite V := Nat.finite_of_card_ne_zero (by rw [hV]; exact pow_ne_zero _ hp.ne_zero)
  refine ⟨Multiplicative V, inferInstance, ?_, ?_⟩
  · rw [hH, ← hV]; exact Nat.card_congr Multiplicative.toAdd
  · calc Nat.card {K : Subgroup G // H ≤ K} ≤ Nat.card (AddSubgroup V) :=
          Nat.card_le_card_of_injective f hf
      _ = Nat.card (Subgroup (Multiplicative V)) := Nat.card_congr AddSubgroup.toSubgroup.toEquiv

lemma card_interval_prime {G : Type*} [Group G] [Finite G] (H : Subgroup G) {p : ℕ}
    (hp : p.Prime) (hH : H.index = p) :
    Nat.card {K : Subgroup G // H ≤ K} = 2 := by
  classical
  have hne : H ≠ ⊤ := fun h => by rw [h, Subgroup.index_top] at hH; exact hp.ne_one hH.symm
  let g : {K : Subgroup G // H ≤ K} ≃ Bool :=
    { toFun := fun K => decide (K.val = ⊤)
      invFun := fun b => if b then ⟨⊤, le_top⟩ else ⟨H, le_rfl⟩
      left_inv := fun ⟨K, hHK⟩ => by
        have hd : K.index ∣ p := hH ▸ Subgroup.index_dvd_of_le hHK
        rcases hp.eq_one_or_self_of_dvd _ hd with h1 | hp'
        · have hK : K = ⊤ := Subgroup.index_eq_one.mp h1
          simp [hK]
        · have hK : K = H := subgroup_eq_of_le_of_index_eq hHK (hp'.trans hH.symm)
          simp [hK, hne]
      right_inv := fun b => by cases b <;> simp [hne] }
  rw [Nat.card_congr g, card_bool_eq2]

lemma card_addSubgroup_mod_p2 {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V]
    [Module (ZMod p) V] [Finite V] (hV : Nat.card V = p ^ 2) :
    Nat.card {W : AddSubgroup V // W.index = p} = p + 1 ∧
    Nat.card (AddSubgroup V) = p + 3 := by
  classical
  have hp : p.Prime := Fact.out
  let lines := {W : AddSubgroup V // W.index = p}
  have hWcard (W : lines) : Nat.card W.val = p := by
    have h := W.val.card_mul_index
    rw [hV, W.property, pow_two] at h
    exact Nat.eq_of_mul_eq_mul_right hp.pos h
  have hpV (v : V) : p • v = 0 := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]
  let gen (v : {x : V // x ≠ 0}) : lines :=
    ⟨AddSubgroup.zmultiples v.val, by
      have hord : addOrderOf v.val = p := by
        have hd : addOrderOf v.val ∣ p := addOrderOf_dvd_iff_nsmul_eq_zero.mpr (hpV v.val)
        rcases hp.eq_one_or_self_of_dvd _ hd with h1 | hp'
        · exact absurd (addOrderOf_eq_one_imp_zero2 h1) v.property
        · exact hp'
      have hcard : Nat.card (AddSubgroup.zmultiples v.val) = p := by
        rw [Nat.card_zmultiples, hord]
      have hmul := (AddSubgroup.zmultiples v.val).card_mul_index
      rw [hcard, hV, pow_two] at hmul
      exact Nat.eq_of_mul_eq_mul_left hp.pos hmul⟩
  have hfib (W : lines) : Nat.card {v : {x : V // x ≠ 0} // gen v = W} = p - 1 := by
    have hmem (v : {x : V // x ≠ 0}) : gen v = W ↔ v.val ∈ W.val := by
      constructor
      · intro h; have hv : v.val ∈ (gen v).val := AddSubgroup.mem_zmultiples v.val; rwa [h] at hv
      · intro hv; apply Subtype.ext
        exact AddSubgroup.eq_of_le_of_card_ge (AddSubgroup.zmultiples_le.mpr hv)
          (by rw [hWcard (gen v), hWcard W])
    let e : {v : {x : V // x ≠ 0} // gen v = W} ≃ {w : W.val // w ≠ 0} :=
      { toFun := fun ⟨v, hv⟩ => ⟨⟨v.val, (hmem v).mp hv⟩, fun h => v.property (congrArg Subtype.val h)⟩
        invFun := fun ⟨w, hw⟩ => ⟨⟨w.val, fun h => hw (Subtype.ext h)⟩, (hmem _).mpr w.property⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [Nat.card_congr e, card_ne_elem2, hWcard W]
  have htotal : Nat.card {x : V // x ≠ 0} = Nat.card lines * (p - 1) := by
    let : Fintype lines := Fintype.ofFinite _
    let : ∀ W : lines, Fintype {v : {x : V // x ≠ 0} // gen v = W} := fun _ => Fintype.ofFinite _
    let e : {x : V // x ≠ 0} ≃ (W : lines) × {v : {x : V // x ≠ 0} // gen v = W} :=
      { toFun := fun v => ⟨gen v, ⟨v, rfl⟩⟩, invFun := fun q => q.2.val,
        left_inv := fun _ => rfl, right_inv := fun ⟨W, ⟨v, hv⟩⟩ => by subst hv; rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hsum : (∑ W : lines, Fintype.card {v : {x : V // x ≠ 0} // gen v = W}) =
        ∑ _W : lines, (p - 1) := Finset.sum_congr rfl fun W _ => by
      rw [← Nat.card_eq_fintype_card, hfib W]
    rw [hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
  have hnz : Nat.card {x : V // x ≠ 0} = (p + 1) * (p - 1) := by
    rw [card_ne_elem2, hV]
    have hp1 : 1 ≤ p := hp.one_le
    zify [hp1, show 1 ≤ p ^ 2 from one_le_pow₀ hp1]
    ring
  have hlines : Nat.card lines = p + 1 :=
    Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hp.one_lt) (htotal.symm.trans hnz)
  refine ⟨hlines, ?_⟩
  let g : AddSubgroup V ≃ Bool ⊕ lines :=
    { toFun := fun W =>
        if h1 : W.index = 1 then Sum.inl true
        else if h2 : W.index = p then Sum.inr ⟨W, h2⟩
        else Sum.inl false
      invFun := fun s => match s with | Sum.inl true => ⊤ | Sum.inl false => ⊥ | Sum.inr W => W.val
      left_inv := fun W => by
        obtain ⟨k, hk, hki⟩ := (Nat.dvd_prime_pow hp).mp (hV ▸ W.index_dvd_card)
        have hk2 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        rcases hk2 with rfl | rfl | rfl
        · simp only [pow_zero] at hki; simp [AddSubgroup.index_eq_one.mp hki]
        · simp only [pow_one] at hki; simp [hki, hp.ne_one]
        · have hne1 : W.index ≠ 1 := by rw [hki]; have := hp.one_lt; nlinarith
          have hnep : W.index ≠ p := by rw [hki]; have := hp.one_lt; nlinarith
          simp only [hne1, hnep, ↓reduceDIte]
          have hcard1 : Nat.card W = 1 := by
            have hmul := W.card_mul_index; rw [hki, hV] at hmul
            exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos 2) (by simpa using hmul)
          exact (AddSubgroup.card_eq_one.mp hcard1).symm
      right_inv := fun s => by
        rcases s with b | ⟨W, hW⟩
        · cases b
          · have hbot : (⊥ : AddSubgroup V).index = p ^ 2 := by rw [AddSubgroup.index_bot, hV]
            have hne1 : (⊥ : AddSubgroup V).index ≠ 1 := by rw [hbot]; have := hp.one_lt; nlinarith
            have hnep : (⊥ : AddSubgroup V).index ≠ p := by rw [hbot]; have := hp.one_lt; nlinarith
            simp only [hne1, hnep, ↓reduceDIte]
          · simp [AddSubgroup.index_top]
        · simp [hW, hp.ne_one] }
  rw [Nat.card_congr g, Nat.card_sum, card_bool_eq2, hlines]
  omega

lemma card_interval_p2 {G : Type} [Group G] [Finite G] (H : Subgroup G) {p : ℕ}
    (hp : p.Prime) (hH : H.index = p ^ 2) :
    Nat.card {K : Subgroup G // H ≤ K ∧ K.index = p} ≤ p + 1 ∧
    Nat.card {K : Subgroup G // H ≤ K} ≤ p + 3 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨V, _, _, hV, f, hf, hfi⟩ := prime_power_embedding p 2 H hH
  have : Finite V := Nat.finite_of_card_ne_zero (by rw [hV]; exact pow_ne_zero _ hp.ne_zero)
  obtain ⟨hlines, hall⟩ := card_addSubgroup_mod_p2 (V := V) hV
  constructor
  · let f' : {K : Subgroup G // H ≤ K ∧ K.index = p} → {W : AddSubgroup V // W.index = p} :=
      fun K => ⟨f ⟨K.val, K.property.1⟩, (hfi _).trans K.property.2⟩
    have hf' : Function.Injective f' := fun K₁ K₂ h => by
      have h1 : (⟨K₁.val, K₁.property.1⟩ : {K : Subgroup G // H ≤ K}) = ⟨K₂.val, K₂.property.1⟩ :=
        hf (congrArg Subtype.val h)
      exact Subtype.ext (congrArg (fun x : {K : Subgroup G // H ≤ K} => x.val) h1)
    exact (Nat.card_le_card_of_injective f' hf').trans hlines.le
  · exact (Nat.card_le_card_of_injective f hf).trans hall.le

lemma zmod2_add_self_of_module {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (x : V) :
    x + x = 0 := by
  have : (2 : ℕ) • x = 0 := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod 2), ZMod.natCast_self, zero_smul]
  simpa [two_nsmul] using this

lemma card_addSubgroup_mod_2_card2 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Finite V] :
    Nat.card {W : AddSubgroup V // Nat.card W = 2} = Nat.card V - 1 := by
  classical
  have h2 := zmod2_add_self_of_module (V := V)
  let f : {x : V // x ≠ 0} → {W : AddSubgroup V // Nat.card W = 2} := fun x =>
    ⟨AddSubgroup.zmultiples x.val, by
      have ho : addOrderOf x.val = 2 := by
        have hd : addOrderOf x.val ∣ 2 := by
          rw [addOrderOf_dvd_iff_nsmul_eq_zero, two_nsmul]; exact h2 x.val
        rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h2'
        · exact absurd (addOrderOf_eq_one_imp_zero2 h1) x.property
        · exact h2'
      rw [Nat.card_zmultiples, ho]⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro x y hxy
      have hx : x.val ∈ (f y).val := hxy ▸ AddSubgroup.mem_zmultiples x.val
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
      have h2y : (2 : ℤ) • y.val = 0 := by rw [two_zsmul]; exact h2 y.val
      have hmod : k • y.val = (k % 2) • y.val := by
        have hdiv : 2 * (k / 2) + k % 2 = k := Int.mul_ediv_add_emod k 2
        calc k • y.val = (2 * (k / 2) + k % 2) • y.val := by rw [hdiv]
          _ = (k / 2) • ((2 : ℤ) • y.val) + (k % 2) • y.val := by rw [add_zsmul, mul_comm, mul_zsmul]
          _ = (k % 2) • y.val := by rw [h2y, smul_zero, zero_add]
      rw [hmod] at hk
      have hr : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases hr with hr | hr
      · rw [hr, zero_zsmul] at hk; exact absurd hk.symm x.property
      · rw [hr, one_zsmul] at hk; exact Subtype.ext hk.symm
    · rintro ⟨W, hW⟩
      have hne : W ≠ ⊥ := fun h => by rw [h, AddSubgroup.card_bot] at hW; omega
      obtain ⟨⟨x, hxW⟩, hx0⟩ := AddSubgroup.ne_bot_iff_exists_ne_zero.mp hne
      have hx0' : x ≠ 0 := fun h => hx0 (Subtype.ext h)
      refine ⟨⟨x, hx0'⟩, Subtype.ext ?_⟩
      exact AddSubgroup.eq_of_le_of_card_ge (AddSubgroup.zmultiples_le.mpr hxW)
        (by rw [(f ⟨x, hx0'⟩).property, hW])
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), card_ne_elem2]

lemma card_addSubgroup_mod_2_index2 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Finite V] :
    Nat.card {W : AddSubgroup V // W.index = 2} = Nat.card V - 1 := by
  classical
  let dual := {φ : V →+ ZMod 2 // φ ≠ 0}
  let kerMap : dual → {W : AddSubgroup V // W.index = 2} := fun φ =>
    ⟨φ.val.ker, by
      have hsurj : Function.Surjective φ.val := by
        intro c
        obtain ⟨v, hv⟩ : ∃ v : V, φ.val v ≠ 0 := by
          by_contra h; push Not at h; exact φ.property (AddMonoidHom.ext h)
        have hv1 : φ.val v = 1 := (z2_eq_zero_or_one2 (φ.val v)).resolve_left hv
        rcases z2_eq_zero_or_one2 c with rfl | rfl
        · exact ⟨0, map_zero _⟩
        · exact ⟨v, hv1⟩
      have heq := QuotientAddGroup.quotientKerEquivOfSurjective φ.val hsurj
      change Nat.card (V ⧸ φ.val.ker) = 2
      rw [Nat.card_congr heq.toEquiv, Nat.card_zmod]⟩
  have hbij : Function.Bijective kerMap := by
    constructor
    · intro φ₁ φ₂ he
      have hker : φ₁.val.ker = φ₂.val.ker := congrArg Subtype.val he
      apply Subtype.ext; ext v
      have hiff : φ₁.val v = 0 ↔ φ₂.val v = 0 := by
        change v ∈ φ₁.val.ker ↔ v ∈ φ₂.val.ker; rw [hker]
      rcases z2_eq_zero_or_one2 (φ₁.val v) with h1 | h1 <;>
      rcases z2_eq_zero_or_one2 (φ₂.val v) with h2 | h2 <;> simp_all
    · rintro ⟨W, hW⟩
      have : Finite (V ⧸ W) := Nat.finite_of_card_ne_zero (by change W.index ≠ 0; omega)
      have hcard : Nat.card (V ⧸ W) = 2 := hW
      have hne : ∃ x : V ⧸ W, x ≠ 0 := by
        by_contra h; push Not at h
        have : Subsingleton (V ⧸ W) := ⟨fun a b => by rw [h a, h b]⟩
        rw [Nat.card_unique] at hcard; omega
      obtain ⟨x, hx⟩ := hne
      have hall : ∀ y : V ⧸ W, y = 0 ∨ y = x := by
        intro y; by_contra hy; push Not at hy
        let g : Fin 3 → V ⧸ W := ![0, x, y]
        have hg : Function.Injective g := by
          intro i j hij
          fin_cases i <;> fin_cases j <;> simp [g, hx, hx.symm, hy.1, hy.1.symm, hy.2, hy.2.symm] at hij ⊢
        have := Nat.card_le_card_of_injective g hg
        rw [Nat.card_fin, hcard] at this; omega
      have hx2 : x + x = 0 := by
        rcases hall (x + x) with h | h
        · exact h
        · exact absurd (by simpa using congrArg (fun z => z - x) h) hx
      let e : V ⧸ W ≃+ ZMod 2 :=
        { toFun := fun y => if y = 0 then 0 else 1
          invFun := fun c => if c = 0 then 0 else x
          left_inv := fun y => by rcases hall y with rfl | rfl <;> simp [hx]
          right_inv := fun c => by rcases z2_eq_zero_or_one2 c with rfl | rfl <;> simp [hx]
          map_add' := fun a b => by
            rcases hall a with rfl | rfl <;> rcases hall b with rfl | rfl <;> simp [hx, hx2]
            exact (z2_add_self2 1).symm }
      let φ : V →+ ZMod 2 := e.toAddMonoidHom.comp (QuotientAddGroup.mk' W)
      have hker : φ.ker = W := by ext v; simp [φ]
      have hne0 : φ ≠ 0 := by
        intro h0; rw [h0, AddMonoidHom.ker_zero] at hker
        rw [← hker, AddSubgroup.index_top] at hW; omega
      exact ⟨⟨φ, hne0⟩, Subtype.ext hker⟩
  have : Finite (V →+ ZMod 2) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  rw [← Nat.card_congr (Equiv.ofBijective kerMap hbij), card_ne_elem2]
  have hhom : Nat.card (V →+ ZMod 2) = Nat.card V := by
    let eLin : (V →+ ZMod 2) ≃ (V →ₗ[ZMod 2] ZMod 2) :=
      { toFun := fun f =>
          { toFun := f, map_add' := f.map_add,
            map_smul' := fun c v => by rcases z2_eq_zero_or_one2 c with rfl | rfl <;> simp }
        invFun := fun f => f.toAddMonoidHom, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [Nat.card_congr eLin]
    let b := Module.Basis.ofVectorSpace (ZMod 2) V
    let e1 : (V →ₗ[ZMod 2] ZMod 2) ≃ (Module.Basis.ofVectorSpaceIndex (ZMod 2) V → ZMod 2) :=
      (b.constr (ZMod 2)).symm.toEquiv
    let e2 : V ≃ (Module.Basis.ofVectorSpaceIndex (ZMod 2) V → ZMod 2) := b.equivFun.toEquiv
    exact (Nat.card_congr e1).trans (Nat.card_congr e2).symm
  rw [hhom]

lemma card_interval_8 {G : Type} [Group G] [Finite G] (H : Subgroup G) (hH : H.index = 8) :
    Nat.card {K : Subgroup G // H ≤ K ∧ K.index = 2} ≤ 7 ∧
    Nat.card {K : Subgroup G // H ≤ K ∧ K.index = 4} ≤ 7 ∧
    Nat.card {K : Subgroup G // H ≤ K} ≤ 16 := by
  classical
  obtain ⟨V, _, _, hV, f, hf, hfi⟩ := prime_power_embedding 2 3 H (by norm_num; exact hH)
  have hV8 : Nat.card V = 8 := by norm_num at hV; exact hV
  have : Finite V := Nat.finite_of_card_ne_zero (by omega)
  have hi2 : Nat.card {W : AddSubgroup V // W.index = 2} = 7 := by
    rw [card_addSubgroup_mod_2_index2, hV8]
  have hi4 : Nat.card {W : AddSubgroup V // W.index = 4} = 7 := by
    let e : {W : AddSubgroup V // W.index = 4} ≃ {W : AddSubgroup V // Nat.card W = 2} :=
      { toFun := fun W => ⟨W.val, by have := W.val.card_mul_index; rw [hV8, W.property] at this; omega⟩
        invFun := fun W => ⟨W.val, by have := W.val.card_mul_index; rw [hV8, W.property] at this; omega⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [Nat.card_congr e, card_addSubgroup_mod_2_card2, hV8]
  have hall : Nat.card (AddSubgroup V) = 16 := by
    let g : AddSubgroup V ≃ Bool ⊕ {W : AddSubgroup V // W.index = 2} ⊕
        {W : AddSubgroup V // W.index = 4} :=
      { toFun := fun W =>
          if h1 : W.index = 1 then Sum.inl true
          else if h2 : W.index = 2 then Sum.inr (Sum.inl ⟨W, h2⟩)
          else if h4 : W.index = 4 then Sum.inr (Sum.inr ⟨W, h4⟩)
          else Sum.inl false
        invFun := fun s => match s with
          | Sum.inl true => ⊤ | Sum.inl false => ⊥
          | Sum.inr (Sum.inl W) => W.val | Sum.inr (Sum.inr W) => W.val
        left_inv := fun W => by
          have hd : W.index ∣ 2 ^ 3 := by rw [← hV]; exact W.index_dvd_card
          obtain ⟨k, hk, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
          interval_cases k
          · simp only [pow_zero] at he; simp [AddSubgroup.index_eq_one.mp he]
          · simp only [pow_one] at he; simp [he]
          · norm_num at he; simp [he]
          · norm_num at he
            have hc1 : Nat.card W = 1 := by have := W.card_mul_index; rw [he, hV8] at this; omega
            simp [he, (AddSubgroup.card_eq_one.mp hc1).symm]
        right_inv := fun s => by
          rcases s with b | ⟨W, hW⟩ | ⟨W, hW⟩
          · cases b
            · simp [AddSubgroup.index_bot, hV8]
            · simp [AddSubgroup.index_top]
          · simp [hW]
          · simp [hW] }
    rw [Nat.card_congr g, Nat.card_sum, Nat.card_sum, card_bool_eq2, hi2, hi4]
  refine ⟨?_, ?_, (Nat.card_le_card_of_injective f hf).trans hall.le⟩
  · let f' : {K : Subgroup G // H ≤ K ∧ K.index = 2} → {W : AddSubgroup V // W.index = 2} :=
      fun K => ⟨f ⟨K.val, K.property.1⟩, (hfi _).trans K.property.2⟩
    have hf' : Function.Injective f' := fun K₁ K₂ h => by
      have h1 : (⟨K₁.val, K₁.property.1⟩ : {K : Subgroup G // H ≤ K}) = ⟨K₂.val, K₂.property.1⟩ :=
        hf (congrArg Subtype.val h)
      exact Subtype.ext (congrArg (fun x : {K : Subgroup G // H ≤ K} => x.val) h1)
    exact (Nat.card_le_card_of_injective f' hf').trans hi2.le
  · let f' : {K : Subgroup G // H ≤ K ∧ K.index = 4} → {W : AddSubgroup V // W.index = 4} :=
      fun K => ⟨f ⟨K.val, K.property.1⟩, (hfi _).trans K.property.2⟩
    have hf' : Function.Injective f' := fun K₁ K₂ h => by
      have h1 : (⟨K₁.val, K₁.property.1⟩ : {K : Subgroup G // H ≤ K}) = ⟨K₂.val, K₂.property.1⟩ :=
        hf (congrArg Subtype.val h)
      exact Subtype.ext (congrArg (fun x : {K : Subgroup G // H ≤ K} => x.val) h1)
    exact (Nat.card_le_card_of_injective f' hf').trans hi4.le

lemma card_addSubgroup_mod_2_16 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    (hV : Nat.card V = 16) :
    Nat.card {W : AddSubgroup V // W.index = 2} = 15 ∧
    Nat.card {W : AddSubgroup V // W.index = 4} = 35 ∧
    Nat.card {W : AddSubgroup V // W.index = 8} = 15 ∧
    Nat.card (AddSubgroup V) = 67 := by
  classical
  have h2 := zmod2_add_self_of_module (V := V)
  have hi2 : Nat.card {W : AddSubgroup V // W.index = 2} = 15 := by
    rw [card_addSubgroup_mod_2_index2, hV]
  have hi8 : Nat.card {W : AddSubgroup V // W.index = 8} = 15 := by
    let e : {W : AddSubgroup V // W.index = 8} ≃ {W : AddSubgroup V // Nat.card W = 2} :=
      { toFun := fun W => ⟨W.val, by have := W.val.card_mul_index; rw [hV, W.property] at this; omega⟩
        invFun := fun W => ⟨W.val, by have := W.val.card_mul_index; rw [hV, W.property] at this; omega⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [Nat.card_congr e, card_addSubgroup_mod_2_card2, hV]
  have hi4 : Nat.card {W : AddSubgroup V // W.index = 4} = 35 := by
    let e4 : {W : AddSubgroup V // W.index = 4} ≃ {W : AddSubgroup V // Nat.card W = 4} :=
      { toFun := fun W => ⟨W.val, by have := W.val.card_mul_index; rw [hV, W.property] at this; omega⟩
        invFun := fun W => ⟨W.val, by have := W.val.card_mul_index; rw [hV, W.property] at this; omega⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [Nat.card_congr e4]
    let P := {p : V × V // p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ≠ p.2}
    let S4 := {W : AddSubgroup V // Nat.card W = 4}
    let span2 (p : P) : S4 :=
      ⟨AddSubgroup.closure {p.val.1, p.val.2}, by
        let s : Finset V := {0, p.val.1, p.val.2, p.val.1 + p.val.2}
        have hmem_iff (x : V) : x ∈ AddSubgroup.closure ({p.val.1, p.val.2} : Set V) ↔ x ∈ s := by
          have haab (u v : V) : u + (u + v) = v := by rw [← add_assoc, h2 u, zero_add]
          let W0 : AddSubgroup V :=
            { carrier := (s : Set V)
              zero_mem' := by simp [s]
              add_mem' := by
                intro a b ha hb
                simp only [Finset.mem_coe, s, Finset.mem_insert, Finset.mem_singleton] at ha hb ⊢
                rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
                all_goals simp [h2, haab, add_comm, add_left_comm]
              neg_mem' := by
                intro a ha
                have hneg : -a = a := (eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h2 a)).symm
                rw [hneg]; exact ha }
          have heq : AddSubgroup.closure ({p.val.1, p.val.2} : Set V) = W0 := by
            apply le_antisymm
            · rw [AddSubgroup.closure_le]
              rintro x (rfl | rfl) <;> simp [W0, s]
            · intro x hx
              simp only [W0, AddSubgroup.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
                Finset.mem_coe, s, Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl | rfl
              · exact AddSubgroup.zero_mem _
              · exact AddSubgroup.subset_closure (by simp)
              · exact AddSubgroup.subset_closure (by simp)
              · exact AddSubgroup.add_mem _ (AddSubgroup.subset_closure (by simp))
                  (AddSubgroup.subset_closure (by simp))
          rw [heq]; exact Iff.rfl
        have h12 : p.val.1 + p.val.2 ≠ 0 := fun h => p.property.2.2 (by
          have := congrArg (· + p.val.2) h; simpa [add_assoc, h2] using this)
        have h13 : p.val.1 + p.val.2 ≠ p.val.1 := fun h => p.property.2.1 (by simpa using h)
        have h23 : p.val.1 + p.val.2 ≠ p.val.2 := fun h => p.property.1 (by simpa using h)
        let e : AddSubgroup.closure ({p.val.1, p.val.2} : Set V) ≃ s :=
          { toFun := fun x => ⟨x.val, (hmem_iff x.val).mp x.property⟩
            invFun := fun x => ⟨x.val, (hmem_iff x.val).mpr x.property⟩
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
        simp [s, p.property.1.symm, p.property.2.1.symm, p.property.2.2, h12.symm, h13.symm, h23.symm]⟩
    have hfib (W : S4) : Nat.card {p : P // span2 p = W} = 6 := by
      have hiff (p : P) : span2 p = W ↔ p.val.1 ∈ W.val ∧ p.val.2 ∈ W.val := by
        constructor
        · intro h; rw [← h]
          exact ⟨AddSubgroup.subset_closure (by simp), AddSubgroup.subset_closure (by simp)⟩
        · rintro ⟨h1, h2'⟩; apply Subtype.ext
          have hle : (span2 p).val ≤ W.val := by
            change AddSubgroup.closure {p.val.1, p.val.2} ≤ W.val
            rw [AddSubgroup.closure_le]
            rintro x (rfl | rfl) <;> assumption
          exact AddSubgroup.eq_of_le_of_card_ge hle (by rw [(span2 p).property, W.property])
      let : Fintype {x : W.val // x ≠ 0} := Fintype.ofFinite _
      let : ∀ a : {x : W.val // x ≠ 0}, Fintype {b : {x : W.val // x ≠ 0} // b ≠ a} :=
        fun _ => Fintype.ofFinite _
      let e : {p : P // span2 p = W} ≃
          (a : {x : W.val // x ≠ 0}) × {b : {x : W.val // x ≠ 0} // b ≠ a} :=
        { toFun := fun ⟨p, hp⟩ =>
            ⟨⟨⟨p.val.1, ((hiff p).mp hp).1⟩, fun h => p.property.1 (congrArg Subtype.val h)⟩,
             ⟨⟨⟨p.val.2, ((hiff p).mp hp).2⟩, fun h => p.property.2.1 (congrArg Subtype.val h)⟩,
              fun h => p.property.2.2 (congrArg (Subtype.val ∘ Subtype.val) h).symm⟩⟩
          invFun := fun ⟨a, b⟩ =>
            ⟨⟨(a.val.val, b.val.val.val),
              fun h => a.property (Subtype.ext h),
              fun h => b.val.property (Subtype.ext h),
              fun h => b.property (Subtype.ext (Subtype.ext h.symm))⟩,
             (hiff _).mpr ⟨a.val.property, b.val.val.property⟩⟩
          left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl
          right_inv := fun ⟨⟨⟨_, _⟩, _⟩, ⟨⟨⟨_, _⟩, _⟩, _⟩⟩ => rfl }
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
      have hnzW : Nat.card {x : W.val // x ≠ 0} = 3 := by rw [card_ne_elem2, W.property]
      have hsum : (∑ a : {x : W.val // x ≠ 0}, Fintype.card {b : {x : W.val // x ≠ 0} // b ≠ a}) =
          ∑ _a : {x : W.val // x ≠ 0}, 2 := Finset.sum_congr rfl fun a _ => by
        rw [← Nat.card_eq_fintype_card, card_ne_elem2, hnzW]
      rw [hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card, hnzW]
    have hPcard : Nat.card P = 210 := by
      let : Fintype {x : V // x ≠ 0} := Fintype.ofFinite _
      let : ∀ a : {x : V // x ≠ 0}, Fintype {b : {x : V // x ≠ 0} // b ≠ a} :=
        fun _ => Fintype.ofFinite _
      let e2 : P ≃ (a : {x : V // x ≠ 0}) × {b : {x : V // x ≠ 0} // b ≠ a} :=
        { toFun := fun ⟨(a, b), h1, h2', h12⟩ => ⟨⟨a, h1⟩, ⟨⟨b, h2'⟩, fun h => h12 (congrArg Subtype.val h).symm⟩⟩
          invFun := fun ⟨a, b⟩ => ⟨(a.val, b.val.val), a.property, b.val.property,
            fun h => b.property (Subtype.ext h.symm)⟩
          left_inv := fun ⟨⟨_, _⟩, _, _, _⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, ⟨⟨_, _⟩, _⟩⟩ => rfl }
      rw [Nat.card_congr e2, Nat.card_eq_fintype_card, Fintype.card_sigma]
      have hnzV : Nat.card {x : V // x ≠ 0} = 15 := by rw [card_ne_elem2, hV]
      have hsum : (∑ a : {x : V // x ≠ 0}, Fintype.card {b : {x : V // x ≠ 0} // b ≠ a}) =
          ∑ _a : {x : V // x ≠ 0}, 14 := Finset.sum_congr rfl fun a _ => by
        rw [← Nat.card_eq_fintype_card, card_ne_elem2, hnzV]
      rw [hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card, hnzV]
    have htot : Nat.card P = Nat.card S4 * 6 := by
      let : Fintype S4 := Fintype.ofFinite _
      let : ∀ W : S4, Fintype {p : P // span2 p = W} := fun _ => Fintype.ofFinite _
      let e : P ≃ (W : S4) × {p : P // span2 p = W} :=
        { toFun := fun p => ⟨span2 p, ⟨p, rfl⟩⟩, invFun := fun q => q.2.val,
          left_inv := fun _ => rfl, right_inv := fun ⟨W, ⟨p, hp⟩⟩ => by subst hp; rfl }
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
      have hsum : (∑ W : S4, Fintype.card {p : P // span2 p = W}) = ∑ _W : S4, 6 :=
        Finset.sum_congr rfl fun W _ => by rw [← Nat.card_eq_fintype_card, hfib W]
      rw [hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
    change Nat.card S4 = 35
    omega
  refine ⟨hi2, hi4, hi8, ?_⟩
  let g : AddSubgroup V ≃ Bool ⊕ {W : AddSubgroup V // W.index = 2} ⊕
      {W : AddSubgroup V // W.index = 4} ⊕ {W : AddSubgroup V // W.index = 8} :=
    { toFun := fun W =>
        if h1 : W.index = 1 then Sum.inl true
        else if h2' : W.index = 2 then Sum.inr (Sum.inl ⟨W, h2'⟩)
        else if h4 : W.index = 4 then Sum.inr (Sum.inr (Sum.inl ⟨W, h4⟩))
        else if h8 : W.index = 8 then Sum.inr (Sum.inr (Sum.inr ⟨W, h8⟩))
        else Sum.inl false
      invFun := fun s => match s with
        | Sum.inl true => ⊤ | Sum.inl false => ⊥
        | Sum.inr (Sum.inl W) => W.val
        | Sum.inr (Sum.inr (Sum.inl W)) => W.val
        | Sum.inr (Sum.inr (Sum.inr W)) => W.val
      left_inv := fun W => by
        have hd : W.index ∣ 2 ^ 4 := by norm_num; rw [← hV]; exact W.index_dvd_card
        obtain ⟨k, hk, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
        interval_cases k
        · simp only [pow_zero] at he; simp [AddSubgroup.index_eq_one.mp he]
        · simp only [pow_one] at he; simp [he]
        · norm_num at he; simp [he]
        · norm_num at he; simp [he]
        · norm_num at he
          have hc1 : Nat.card W = 1 := by have := W.card_mul_index; rw [he, hV] at this; omega
          simp [he, (AddSubgroup.card_eq_one.mp hc1).symm]
      right_inv := fun s => by
        rcases s with b | ⟨W, hW⟩ | ⟨W, hW⟩ | ⟨W, hW⟩
        · cases b
          · simp [AddSubgroup.index_bot, hV]
          · simp [AddSubgroup.index_top]
        · simp [hW]
        · simp [hW]
        · simp [hW] }
  rw [Nat.card_congr g, Nat.card_sum, Nat.card_sum, Nat.card_sum, card_bool_eq2, hi2, hi4, hi8]

lemma card_interval_16 {G : Type} [Group G] [Finite G] (H : Subgroup G) (hH : H.index = 16) :
    Nat.card {K : Subgroup G // H ≤ K ∧ K.index = 2} ≤ 15 ∧
    Nat.card {K : Subgroup G // H ≤ K ∧ K.index = 4} ≤ 35 ∧
    Nat.card {K : Subgroup G // H ≤ K ∧ K.index = 8} ≤ 15 ∧
    Nat.card {K : Subgroup G // H ≤ K} ≤ 67 := by
  obtain ⟨V, _, _, hV, f, hf, hfi⟩ := prime_power_embedding 2 4 H (by norm_num; exact hH)
  have hV16 : Nat.card V = 16 := by norm_num at hV; exact hV
  have : Finite V := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨hi2, hi4, hi8, hall⟩ := card_addSubgroup_mod_2_16 (V := V) hV16
  refine ⟨?_, ?_, ?_, (Nat.card_le_card_of_injective f hf).trans hall.le⟩
  · let f' : {K : Subgroup G // H ≤ K ∧ K.index = 2} → {W : AddSubgroup V // W.index = 2} :=
      fun K => ⟨f ⟨K.val, K.property.1⟩, (hfi _).trans K.property.2⟩
    have hf' : Function.Injective f' := fun K₁ K₂ h =>
      Subtype.ext (congrArg (fun x : {K : Subgroup G // H ≤ K} => x.val) (hf (congrArg Subtype.val h) :
        (⟨K₁.val, K₁.property.1⟩ : {K : Subgroup G // H ≤ K}) = ⟨K₂.val, K₂.property.1⟩))
    exact (Nat.card_le_card_of_injective f' hf').trans hi2.le
  · let f' : {K : Subgroup G // H ≤ K ∧ K.index = 4} → {W : AddSubgroup V // W.index = 4} :=
      fun K => ⟨f ⟨K.val, K.property.1⟩, (hfi _).trans K.property.2⟩
    have hf' : Function.Injective f' := fun K₁ K₂ h =>
      Subtype.ext (congrArg (fun x : {K : Subgroup G // H ≤ K} => x.val) (hf (congrArg Subtype.val h) :
        (⟨K₁.val, K₁.property.1⟩ : {K : Subgroup G // H ≤ K}) = ⟨K₂.val, K₂.property.1⟩))
    exact (Nat.card_le_card_of_injective f' hf').trans hi4.le
  · let f' : {K : Subgroup G // H ≤ K ∧ K.index = 8} → {W : AddSubgroup V // W.index = 8} :=
      fun K => ⟨f ⟨K.val, K.property.1⟩, (hfi _).trans K.property.2⟩
    have hf' : Function.Injective f' := fun K₁ K₂ h =>
      Subtype.ext (congrArg (fun x : {K : Subgroup G // H ≤ K} => x.val) (hf (congrArg Subtype.val h) :
        (⟨K₁.val, K₁.property.1⟩ : {K : Subgroup G // H ≤ K}) = ⟨K₂.val, K₂.property.1⟩))
    exact (Nat.card_le_card_of_injective f' hf').trans hi8.le

end PrimePower

-- ============================================================================
-- Section 3: Core Fiber-Counting Lemmas
-- ============================================================================

section FiberCounting

/-- Helper: for `U ≤ K ≤ N` subgroups of `G` with `U.subgroupOf N` normal in `N`,
    the image of `K.subgroupOf N` in `N ⧸ (U.subgroupOf N)` has cardinality `U.relIndex K`. -/
lemma card_map_mk'_subgroupOf {G : Type*} [Group G] [Finite G]
    (U K N : Subgroup G) (_hUK : U ≤ K) (hKN : K ≤ N) [(U.subgroupOf N).Normal] :
    Nat.card ((K.subgroupOf N).map (QuotientGroup.mk' (U.subgroupOf N))) = U.relIndex K := by
  let UN := U.subgroupOf N
  let KN := K.subgroupOf N
  let π := QuotientGroup.mk' UN
  let f : KN →* N ⧸ UN := π.comp KN.subtype
  have hker : f.ker = UN.subgroupOf KN := by
    ext ⟨x, hx⟩
    change π x = 1 ↔ x ∈ UN
    exact QuotientGroup.eq_one_iff x
  have hrange : f.range = KN.map π := by
    ext q; simp [f, Subgroup.mem_map]
  have heq := QuotientGroup.quotientKerEquivRange f
  rw [hrange] at heq
  rw [← Nat.card_congr heq.toEquiv]
  let e : KN ≃* K :=
    { toFun := fun x => ⟨x.val.val, x.property⟩
      invFun := fun x => ⟨⟨x.val, hKN x.property⟩, x.property⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_mul' := fun _ _ => rfl }
  have hmap : (UN.subgroupOf KN).map e.toMonoidHom = U.subgroupOf K := by
    ext ⟨x, hx⟩
    constructor
    · rintro ⟨⟨⟨a, haN⟩, haK⟩, haU, hae⟩
      have hax : a = x := congrArg Subtype.val hae
      exact hax ▸ haU
    · intro hxU
      exact ⟨⟨⟨x, hKN hx⟩, hx⟩, hxU, rfl⟩
  change f.ker.index = (U.subgroupOf K).index
  rw [hker, ← hmap]
  exact (Subgroup.index_map_equiv _ e).symm

lemma le_normalizer_and_relIndex_of_inf_eq {G : Type*} [Group G] [Finite G]
    (M : Subgroup G) [M.Normal] {r : ℕ} (hr : r.Prime) (hM : M.index = r)
    {U K : Subgroup G} (hinf : K ⊓ M = U) (hnot : ¬ K ≤ M) :
    K ≤ Subgroup.normalizer (U : Set G) ∧ U.relIndex K = r := by
  constructor
  · rw [← hinf, Subgroup.le_normalizer_iff]
    intro k hk x hx
    exact ⟨K.mul_mem (K.mul_mem hk hx.1) (K.inv_mem hk),
      (inferInstance : M.Normal).conj_mem x hx.2 k⟩
  · have hd : M.relIndex K ∣ r := hM ▸ Subgroup.relIndex_dvd_index_of_normal M K
    rcases hr.eq_one_or_self_of_dvd _ hd with h1 | hr'
    · exact absurd (Subgroup.relIndex_eq_one.mp h1) hnot
    · rw [← hinf, Subgroup.inf_relIndex_left]; exact hr'

/-- Fundamental fiber bound #1: for `M ⊴ G` of prime index `r` and `U ≤ M`, the number of
    subgroups `K ≤ G` with `K ⊓ M = U` and `¬ K ≤ M` is at most `[N_M(U) : U]`. -/
lemma normal_prime_index_fiber_le_normalizer {G : Type*} [Group G] [Finite G]
    (M : Subgroup G) [M.Normal] {r : ℕ} (hr : r.Prime) (hM : M.index = r)
    (U : Subgroup G) (hUM : U ≤ M) :
    Nat.card {K : Subgroup G // K ⊓ M = U ∧ ¬ K ≤ M} ≤
      U.relIndex (Subgroup.normalizer (U : Set G) ⊓ M) := by
  classical
  let N := Subgroup.normalizer (U : Set G)
  have hUN : U ≤ N := Subgroup.le_normalizer
  let UN : Subgroup N := U.subgroupOf N
  have : UN.Normal := Subgroup.normal_in_normalizer
  let Q := N ⧸ UN
  let π := QuotientGroup.mk' UN
  let MQ : Subgroup Q := ((N ⊓ M).subgroupOf N).map π
  let S := {K : Subgroup G // K ⊓ M = U ∧ ¬ K ≤ M}
  by_cases hne : IsEmpty S
  · rw [nat_card_eq_zero_of_isEmpty]; exact Nat.zero_le _
  have : Nonempty S := not_isEmpty_iff.mp hne
  have hMQ_card : Nat.card MQ = U.relIndex (N ⊓ M) :=
    card_map_mk'_subgroupOf U (N ⊓ M) N (le_inf hUN hUM) inf_le_left
  have hMQ_idx : MQ.index = r := by
    obtain ⟨K₀, hK₀inf, hK₀not⟩ := ‹Nonempty S›
    have hK₀N := (le_normalizer_and_relIndex_of_inf_eq M hr hM hK₀inf hK₀not).1
    have hnotNM : ¬ N ≤ M := fun h => hK₀not (hK₀N.trans h)
    have hNM_idx : ((N ⊓ M).subgroupOf N).index = r := by
      have hd : M.relIndex N ∣ r := hM ▸ Subgroup.relIndex_dvd_index_of_normal M N
      rcases hr.eq_one_or_self_of_dvd _ hd with h1 | hr'
      · exact absurd (Subgroup.relIndex_eq_one.mp h1) hnotNM
      · change (M.subgroupOf N).index = r at hr'
        have hsub : (N ⊓ M).subgroupOf N = M.subgroupOf N := by ext x; simp
        rw [hsub]; exact hr'
    have hUNM : UN ≤ (N ⊓ M).subgroupOf N := Subgroup.subgroupOf_mono N (le_inf hUN hUM)
    have hcomap : MQ.comap π = (N ⊓ M).subgroupOf N := by
      rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr hUNM]
    rw [← hNM_idx, ← hcomap]
    exact (Subgroup.index_comap_of_surjective MQ (QuotientGroup.mk'_surjective UN)).symm
  let img (K : S) : Subgroup Q := (K.val.subgroupOf N).map π
  have hK_le (K : S) : K.val ≤ N := (le_normalizer_and_relIndex_of_inf_eq M hr hM K.property.1 K.property.2).1
  have hUK (K : S) : U ≤ K.val := K.property.1.symm.trans_le inf_le_left
  have hK_card (K : S) : Nat.card (img K) = r := by
    rw [card_map_mk'_subgroupOf U K.val N (hUK K) (hK_le K)]
    exact (le_normalizer_and_relIndex_of_inf_eq M hr hM K.property.1 K.property.2).2
  have himg_disj (K : S) : img K ⊓ MQ = ⊥ := by
    rw [eq_bot_iff]
    intro q ⟨hq1, hq2⟩
    obtain ⟨x, hxK, rfl⟩ := Subgroup.mem_map.mp hq1
    obtain ⟨y, hyNM, hyq⟩ := Subgroup.mem_map.mp hq2
    have hxy : x⁻¹ * y ∈ UN := QuotientGroup.eq.mp hyq.symm
    have hxM : x.val ∈ M := by
      have : x.val = y.val * (x.val⁻¹ * y.val)⁻¹ := by group
      rw [this]
      exact M.mul_mem hyNM.2 (M.inv_mem (hUM hxy))
    have hxU : x ∈ UN := by
      show x.val ∈ U; rw [← K.property.1]; exact ⟨hxK, hxM⟩
    exact (QuotientGroup.eq_one_iff x).mpr hxU
  have himg_inj : Function.Injective img := by
    intro K₁ K₂ he
    have hcomap1 : (img K₁).comap π = K₁.val.subgroupOf N := by
      rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk',
        sup_eq_left.mpr (Subgroup.subgroupOf_mono N (hUK K₁))]
    have hcomap2 : (img K₂).comap π = K₂.val.subgroupOf N := by
      rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk',
        sup_eq_left.mpr (Subgroup.subgroupOf_mono N (hUK K₂))]
    have hsub : K₁.val.subgroupOf N = K₂.val.subgroupOf N := by rw [← hcomap1, ← hcomap2, he]
    rw [Subgroup.subgroupOf_inj, inf_eq_left.mpr (hK_le K₁), inf_eq_left.mpr (hK_le K₂)] at hsub
    exact Subtype.ext hsub
  let : Fintype Q := Fintype.ofFinite _
  let : Fintype S := Fintype.ofFinite _
  let nonM (K : S) : Finset Q := Finset.univ.filter (fun q => q ∈ img K ∧ q ∉ MQ)
  have hnonM_card (K : S) : (nonM K).card = r - 1 := by
    have hset : nonM K = Finset.univ.filter (fun q => q ∈ img K ∧ q ≠ 1) := by
      ext q; simp only [nonM, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 (h ▸ MQ.one_mem)⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 (Subgroup.mem_bot.mp (himg_disj K ▸ ⟨h1, h⟩))⟩
    rw [hset]
    let e : {q : Q // q ∈ img K ∧ q ≠ 1} ≃ {x : img K // x ≠ 1} :=
      { toFun := fun q => ⟨⟨q.val, q.property.1⟩, fun h => q.property.2 (congrArg Subtype.val h)⟩
        invFun := fun x => ⟨x.val.val, x.val.property, fun h => x.property (Subtype.ext h)⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr e, card_ne_elem2, hK_card K]
  have hpair : Set.PairwiseDisjoint (Finset.univ : Finset S) nonM := by
    intro K₁ _ K₂ _ hne
    change Disjoint (nonM K₁) (nonM K₂)
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    simp only [nonM, Finset.mem_filter, Finset.mem_univ, true_and] at hq1 hq2
    have hq_ne1 : q ≠ 1 := fun h => hq1.2 (h ▸ MQ.one_mem)
    have hinf_card : Nat.card (img K₁ ⊓ img K₂ : Subgroup Q) ∣ r := by
      rw [← hK_card K₁]; exact Subgroup.card_dvd_of_le inf_le_left
    rcases hr.eq_one_or_self_of_dvd _ hinf_card with h1 | hr'
    · have hbot := Subgroup.card_eq_one.mp h1
      exact hq_ne1 (Subgroup.mem_bot.mp (hbot ▸ ⟨hq1.1, hq2.1⟩))
    · have he1 : img K₁ ⊓ img K₂ = img K₁ :=
        Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hr', hK_card K₁])
      have he2 : img K₁ ⊓ img K₂ = img K₂ :=
        Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [hr', hK_card K₂])
      exact hne (himg_inj (he1.symm.trans he2))
  have hbi : (Finset.univ.biUnion nonM) ⊆ Finset.univ.filter (fun q : Q => q ∉ MQ) := by
    intro q hq
    obtain ⟨K, _, hqK⟩ := Finset.mem_biUnion.mp hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hqK).2.2⟩
  have hcard_le := Finset.card_le_card hbi
  rw [Finset.card_biUnion hpair] at hcard_le
  have hlhs : ∑ K : S, (nonM K).card = Nat.card S * (r - 1) := by
    rw [Finset.sum_congr rfl (fun K _ => hnonM_card K), Finset.sum_const, Finset.card_univ,
      smul_eq_mul, ← Nat.card_eq_fintype_card]
  have hrhs : (Finset.univ.filter (fun q : Q => q ∉ MQ)).card = (r - 1) * Nat.card MQ := by
    have hcomp : (Finset.univ.filter (fun q : Q => q ∈ MQ)).card +
        (Finset.univ.filter (fun q : Q => q ∉ MQ)).card = Fintype.card Q :=
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Q)) (p := fun q => q ∈ MQ)
    have hMQc : (Finset.univ.filter (fun q : Q => q ∈ MQ)).card = Nat.card MQ := by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    have hQc : Fintype.card Q = Nat.card MQ * r := by
      rw [← Nat.card_eq_fintype_card, ← MQ.card_mul_index, hMQ_idx]
    rw [hMQc, hQc] at hcomp
    have hr1 : 1 ≤ r := hr.one_le
    zify [hr1] at hcomp ⊢
    linarith
  rw [hlhs, hrhs, hMQ_card] at hcard_le
  exact Nat.le_of_mul_le_mul_right (by linarith) (Nat.sub_pos_of_lt hr.one_lt)

/-- Fundamental fiber bound #2 (Sylow). -/
lemma normal_prime_index_fiber_sylow {G : Type*} [Group G] [Finite G]
    (M : Subgroup G) [M.Normal] {q : ℕ} (hq : q.Prime) (hM : M.index = q)
    (U : Subgroup G) (hUM : U ≤ M)
    (hndvd : ¬ q ∣ U.relIndex (Subgroup.normalizer (U : Set G) ⊓ M)) :
    Nat.card {K : Subgroup G // K ⊓ M = U ∧ ¬ K ≤ M} = 0 ∨
    ∃ n : ℕ, Nat.card {K : Subgroup G // K ⊓ M = U ∧ ¬ K ≤ M} ≤ n ∧
      n ∣ U.relIndex (Subgroup.normalizer (U : Set G) ⊓ M) ∧ n ≡ 1 [MOD q] := by
  classical
  let : Fact q.Prime := ⟨hq⟩
  let S := {K : Subgroup G // K ⊓ M = U ∧ ¬ K ≤ M}
  by_cases hne : IsEmpty S
  · exact Or.inl nat_card_eq_zero_of_isEmpty
  right
  have : Nonempty S := not_isEmpty_iff.mp hne
  let N := Subgroup.normalizer (U : Set G)
  have hUN : U ≤ N := Subgroup.le_normalizer
  let UN : Subgroup N := U.subgroupOf N
  have : UN.Normal := Subgroup.normal_in_normalizer
  let Q := N ⧸ UN
  let π := QuotientGroup.mk' UN
  let MQ : Subgroup Q := ((N ⊓ M).subgroupOf N).map π
  have hMQ_card : Nat.card MQ = U.relIndex (N ⊓ M) :=
    card_map_mk'_subgroupOf U (N ⊓ M) N (le_inf hUN hUM) inf_le_left
  have hMQ_idx : MQ.index = q := by
    obtain ⟨K₀, hK₀inf, hK₀not⟩ := ‹Nonempty S›
    have hK₀N := (le_normalizer_and_relIndex_of_inf_eq M hq hM hK₀inf hK₀not).1
    have hnotNM : ¬ N ≤ M := fun h => hK₀not (hK₀N.trans h)
    have hNM_idx : ((N ⊓ M).subgroupOf N).index = q := by
      have hd : M.relIndex N ∣ q := hM ▸ Subgroup.relIndex_dvd_index_of_normal M N
      rcases hq.eq_one_or_self_of_dvd _ hd with h1 | hq'
      · exact absurd (Subgroup.relIndex_eq_one.mp h1) hnotNM
      · change (M.subgroupOf N).index = q at hq'
        have hsub : (N ⊓ M).subgroupOf N = M.subgroupOf N := by ext x; simp
        rw [hsub]; exact hq'
    have hUNM : UN ≤ (N ⊓ M).subgroupOf N := Subgroup.subgroupOf_mono N (le_inf hUN hUM)
    have hcomap : MQ.comap π = (N ⊓ M).subgroupOf N := by
      rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr hUNM]
    rw [← hNM_idx, ← hcomap]
    exact (Subgroup.index_comap_of_surjective MQ (QuotientGroup.mk'_surjective UN)).symm
  have hQ_card : Nat.card Q = Nat.card MQ * q := by rw [← MQ.card_mul_index, hMQ_idx]
  have hK_le (K : S) : K.val ≤ N := (le_normalizer_and_relIndex_of_inf_eq M hq hM K.property.1 K.property.2).1
  have hUK (K : S) : U ≤ K.val := K.property.1.symm.trans_le inf_le_left
  let img (K : S) : Subgroup Q := (K.val.subgroupOf N).map π
  have hK_card (K : S) : Nat.card (img K) = q := by
    rw [card_map_mk'_subgroupOf U K.val N (hUK K) (hK_le K)]
    exact (le_normalizer_and_relIndex_of_inf_eq M hq hM K.property.1 K.property.2).2
  have himg_inj : Function.Injective img := by
    intro K₁ K₂ he
    have hcomap1 : (img K₁).comap π = K₁.val.subgroupOf N := by
      rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk',
        sup_eq_left.mpr (Subgroup.subgroupOf_mono N (hUK K₁))]
    have hcomap2 : (img K₂).comap π = K₂.val.subgroupOf N := by
      rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk',
        sup_eq_left.mpr (Subgroup.subgroupOf_mono N (hUK K₂))]
    have hsub : K₁.val.subgroupOf N = K₂.val.subgroupOf N := by rw [← hcomap1, ← hcomap2, he]
    rw [Subgroup.subgroupOf_inj, inf_eq_left.mpr (hK_le K₁), inf_eq_left.mpr (hK_le K₂)] at hsub
    exact Subtype.ext hsub
  have hMQ_ne0 : Nat.card MQ ≠ 0 := by rw [hMQ_card]; exact Subgroup.index_ne_zero_of_finite
  have hfac : (Nat.card Q).factorization q = 1 := by
    rw [hQ_card, Nat.factorization_mul hMQ_ne0 hq.ne_zero]
    simp only [Finsupp.coe_add, Pi.add_apply, hq.factorization_self]
    have h0 : (Nat.card MQ).factorization q = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (hMQ_card ▸ hndvd)
    omega
  let toSyl (K : S) : Sylow q Q :=
    Sylow.ofCard (img K) (by rw [hK_card K, hfac, pow_one])
  have htoSyl_inj : Function.Injective toSyl := fun K₁ K₂ h =>
    himg_inj (congrArg (fun P : Sylow q Q => (P : Subgroup Q)) h)
  refine ⟨Nat.card (Sylow q Q), Nat.card_le_card_of_injective toSyl htoSyl_inj, ?_, ?_⟩
  · have hmod : Nat.card (Sylow q Q) ≡ 1 [MOD q] := card_sylow_modEq_one q Q
    have hcop : Nat.Coprime (Nat.card (Sylow q Q)) q := by
      rw [Nat.coprime_comm, hq.coprime_iff_not_dvd]
      intro hd
      have h1 : 1 % q = 0 := by
        have := hmod.symm
        rw [Nat.ModEq, Nat.mod_eq_zero_of_dvd hd] at this
        exact this
      rw [Nat.mod_eq_of_lt hq.one_lt] at h1
      omega
    have hdvdQ : Nat.card (Sylow q Q) ∣ Nat.card Q := by
      obtain ⟨P₀⟩ := (inferInstance : Nonempty (Sylow q Q))
      exact P₀.card_eq_index_normalizer ▸ Subgroup.index_dvd_card _
    rw [hQ_card, hMQ_card] at hdvdQ
    exact hcop.dvd_of_dvd_mul_right hdvdQ
  · exact card_sylow_modEq_one q Q

/-- Fundamental fiber bound #3: `H ⊴ M` and `¬ H.Normal` implies fiber over `H` is empty. -/
lemma normal_prime_index_fiber_zero_of_normal_not_normal {G : Type*} [Group G] [Finite G]
    (M : Subgroup G) [M.Normal] {r : ℕ} (hr : r.Prime) (hM : M.index = r)
    (H : Subgroup G) (_hHM : H ≤ M) (hMN : M ≤ Subgroup.normalizer (H : Set G)) (hn : ¬ H.Normal) :
    Nat.card {K : Subgroup G // K ⊓ M = H ∧ ¬ K ≤ M} = 0 := by
  have : IsEmpty {K : Subgroup G // K ⊓ M = H ∧ ¬ K ≤ M} := ⟨fun ⟨K, hinf, hnot⟩ => by
    have hKN : K ≤ Subgroup.normalizer (H : Set G) :=
      (le_normalizer_and_relIndex_of_inf_eq M hr hM hinf hnot).1
    have hne : Subgroup.normalizer (H : Set G) ≠ M := fun h => hnot (h ▸ hKN)
    have hd : (Subgroup.normalizer (H : Set G)).index ∣ r := hM ▸ Subgroup.index_dvd_of_le hMN
    rcases hr.eq_one_or_self_of_dvd _ hd with h1 | hr'
    · exact hn (Subgroup.normalizer_eq_top_iff.mp (Subgroup.index_eq_one.mp h1))
    · exact hne (subgroup_eq_of_le_of_index_eq hMN (hr'.trans hM.symm))⟩
  exact nat_card_eq_zero_of_isEmpty

/-- Partitioning `[H, G]` by intersection with `M` (`H ≤ M`). -/
lemma normal_prime_index_interval_sum {G : Type*} [Group G] [Finite G]
    (M H : Subgroup G) (hHM : H ≤ M) [Fintype {U : Subgroup G // H ≤ U ∧ U ≤ M}] :
    Nat.card {K : Subgroup G // H ≤ K} =
      ∑ U : {U : Subgroup G // H ≤ U ∧ U ≤ M},
        (1 + Nat.card {K : Subgroup G // K ⊓ M = U.val ∧ ¬ K ≤ M}) := by
  classical
  let α := (U : {U : Subgroup G // H ≤ U ∧ U ≤ M}) ×
    Option {K : Subgroup G // K ⊓ M = U.val ∧ ¬ K ≤ M}
  let : ∀ U : {U : Subgroup G // H ≤ U ∧ U ≤ M},
      Fintype {K : Subgroup G // K ⊓ M = U.val ∧ ¬ K ≤ M} := fun _ => Fintype.ofFinite _
  let e : {K : Subgroup G // H ≤ K} ≃ α :=
    { toFun := fun K =>
        if h : K.val ≤ M then ⟨⟨K.val, K.property, h⟩, none⟩
        else ⟨⟨K.val ⊓ M, le_inf K.property hHM, inf_le_right⟩, some ⟨K.val, rfl, h⟩⟩
      invFun := fun ⟨U, o⟩ =>
        match o with
        | none => ⟨U.val, U.property.1⟩
        | some K => ⟨K.val, U.property.1.trans (K.property.1.symm.trans_le inf_le_left)⟩
      left_inv := fun K => by by_cases h : K.val ≤ M <;> simp [h]
      right_inv := fun ⟨U, o⟩ => by
        cases o with
        | none => simp [U.property.2]
        | some K =>
          rcases U with ⟨U, hU⟩
          rcases K with ⟨K, hinf, hnot⟩
          dsimp only at hinf
          subst hinf
          simp [hnot] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [Fintype.card_option, add_comm, ← Nat.card_eq_fintype_card]

/-- Helper for coprime averaging: 1-cocycle on `K` into abelian `A` with `gcd(|K|, |A|) = 1` is a coboundary. -/
lemma coprime_cocycle_is_coboundary {K A : Type*} [Group K] [CommGroup A] [Finite K] [Finite A]
    (act : K →* MulAut A) (hcop : Nat.Coprime (Nat.card K) (Nat.card A))
    (φ : K → A) (hcoc : ∀ x y : K, φ (x * y) = φ x * act x (φ y)) :
    ∃ a : A, (∀ x : K, φ x = a * (act x a)⁻¹) ∧ (∀ h : K, φ h = 1 → act h a = a) := by
  classical
  let : Fintype K := Fintype.ofFinite _
  let : Fintype A := Fintype.ofFinite _
  let P : A := ∏ y : K, φ y
  have hP (x : K) : act x P = (φ x)⁻¹ ^ Fintype.card K * P := by
    have h1 : act x P = ∏ y : K, act x (φ y) := map_prod (act x) φ Finset.univ
    have h2 : ∀ y : K, act x (φ y) = (φ x)⁻¹ * φ (x * y) := fun y => by
      rw [hcoc x y, inv_mul_cancel_left]
    rw [h1, Finset.prod_congr rfl (fun y _ => h2 y), Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ]
    congr 1
    exact Fintype.prod_equiv (Equiv.mulLeft x) _ _ (fun _ => rfl)
  have hu_ex : ∃ u : ℕ, (u * Nat.card K) % Nat.card A = 1 % Nat.card A := by
    have : NeZero (Nat.card A) := ⟨Nat.card_pos.ne'⟩
    have hunit : IsUnit ((Nat.card K : ℕ) : ZMod (Nat.card A)) :=
      (ZMod.isUnit_iff_coprime (Nat.card K) (Nat.card A)).mpr hcop
    let u : ℕ := ((hunit.unit⁻¹ : (ZMod (Nat.card A))ˣ) : ZMod (Nat.card A)).val
    refine ⟨u, ?_⟩
    have hmul : ((u * Nat.card K : ℕ) : ZMod (Nat.card A)) = (1 : ℕ) := by
      rw [Nat.cast_mul, Nat.cast_one]
      have hu_val : (u : ZMod (Nat.card A)) = ((hunit.unit⁻¹ : (ZMod (Nat.card A))ˣ) : ZMod (Nat.card A)) :=
        ZMod.natCast_zmod_val _
      calc (u : ZMod (Nat.card A)) * ((Nat.card K : ℕ) : ZMod (Nat.card A))
          = ((hunit.unit⁻¹ : (ZMod (Nat.card A))ˣ) : ZMod (Nat.card A)) *
              ((hunit.unit : (ZMod (Nat.card A))ˣ) : ZMod (Nat.card A)) := by
            rw [hu_val, hunit.unit_spec]
        _ = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hmul
  obtain ⟨u, hu⟩ := hu_ex
  have hpow_id (b : A) : b ^ (u * Nat.card K) = b := by
    have hord : b ^ Nat.card A = 1 := by rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one
    have hdiv := Nat.div_add_mod (u * Nat.card K) (Nat.card A)
    rw [← hdiv, pow_add, pow_mul, hord, one_pow, one_mul, hu]
    by_cases hA1 : Nat.card A = 1
    · have : Subsingleton A := Finite.card_le_one_iff_subsingleton.mp hA1.le
      exact Subsingleton.elim _ _
    · have hlt : 1 < Nat.card A := lt_of_le_of_ne Nat.card_pos (Ne.symm hA1)
      rw [Nat.mod_eq_of_lt hlt, pow_one]
  let a : A := P ^ u
  have hcob (x : K) : φ x = a * (act x a)⁻¹ := by
    have hax : act x a = ((φ x)⁻¹ ^ Fintype.card K) ^ u * a := by
      dsimp [a]
      rw [map_pow, hP x, mul_pow]
    have h1 : ((φ x)⁻¹ ^ Fintype.card K) ^ u = (φ x)⁻¹ := by
      rw [← pow_mul, mul_comm, ← Nat.card_eq_fintype_card, hpow_id]
    rw [hax, h1, mul_inv, inv_inv, mul_comm (φ x), ← mul_assoc, mul_inv_cancel, one_mul]
  refine ⟨a, hcob, fun h hh => ?_⟩
  have h1 := hcob h
  rw [hh] at h1
  have h2 := congrArg (· * act h a) h1
  simpa [mul_assoc] using h2

/-- Fundamental fiber bound #5 (coprime abelian complements). -/
lemma coprime_abelian_complements_card {E : Type*} [Group E] [Finite E]
    (A : Subgroup E) [A.Normal] [IsMulCommutative A] (H K₀ : Subgroup E)
    (_hHA : H ⊓ A = ⊥) (hcop : Nat.Coprime (Nat.card A) (Nat.card (E ⧸ A)))
    (hHK₀ : H ≤ K₀) (hK₀A : K₀ ⊓ A = ⊥) (hK₀top : K₀ ⊔ A = ⊤) :
    Nat.card {K : Subgroup E // H ≤ K ∧ K ⊓ A = ⊥ ∧ K ⊔ A = ⊤} *
      Nat.card (A ⊓ Subgroup.centralizer (K₀ : Set E) : Subgroup E) ≤
      Nat.card (A ⊓ Subgroup.centralizer (H : Set E) : Subgroup E) := by
  classical
  let : CommGroup A := { (inferInstance : Group A) with
    mul_comm := fun a b => isMulCommutative_iff.mp inferInstance a b }
  have hK₀card : Nat.card K₀ = Nat.card (E ⧸ A) := by
    let f : K₀ →* E ⧸ A := (QuotientGroup.mk' A).comp K₀.subtype
    have hinj : Function.Injective f := by
      rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
      intro ⟨x, hx⟩ hfx
      have hxA : x ∈ A := (QuotientGroup.eq_one_iff x).mp hfx
      exact Subgroup.mem_bot.mpr (Subtype.ext (Subgroup.mem_bot.mp (hK₀A ▸ ⟨hx, hxA⟩)))
    have hsurj : Function.Surjective f := by
      intro q
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective A q
      have hg : g ∈ K₀ ⊔ A := hK₀top ▸ Subgroup.mem_top g
      obtain ⟨k, hk, a, ha, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hg
      refine ⟨⟨k, hk⟩, ?_⟩
      show (k : E ⧸ A) = ((k * a : E) : E ⧸ A)
      rw [QuotientGroup.eq, inv_mul_cancel_left]
      exact ha
    exact Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)
  let act : K₀ →* MulAut A :=
    { toFun := fun k =>
        { toFun := fun a => ⟨(k : E) * a.val * (k : E)⁻¹,
            (inferInstance : A.Normal).conj_mem a.val a.property k.val⟩
          invFun := fun a => ⟨(k : E)⁻¹ * a.val * (k : E), by
            simpa using (inferInstance : A.Normal).conj_mem a.val a.property (k : E)⁻¹⟩
          left_inv := fun a => Subtype.ext (by group)
          right_inv := fun a => Subtype.ext (by group)
          map_mul' := fun a b => Subtype.ext (by change (k : E) * (a.val * b.val) * (k : E)⁻¹ =
            ((k : E) * a.val * (k : E)⁻¹) * ((k : E) * b.val * (k : E)⁻¹); group) }
      map_one' := by ext a; simp
      map_mul' := fun k₁ k₂ => by ext a; simp [mul_assoc] }
  let S := {K : Subgroup E // H ≤ K ∧ K ⊓ A = ⊥ ∧ K ⊔ A = ⊤}
  have hex_coc (K : S) (k : K₀) : ∃! a : A, (a : E) * (k : E) ∈ K.val := by
    have hk : (k : E) ∈ A ⊔ K.val := by rw [sup_comm, K.property.2.2]; exact Subgroup.mem_top _
    obtain ⟨a, ha, x, hx, hax⟩ := Subgroup.mem_sup_of_normal_left.mp hk
    refine ⟨⟨a⁻¹, A.inv_mem ha⟩, ?_, ?_⟩
    · show a⁻¹ * (k : E) ∈ K.val
      have : a⁻¹ * (k : E) = x := by rw [← hax]; group
      rw [this]; exact hx
    · rintro ⟨b, hb⟩ hbk
      apply Subtype.ext
      have hdiff : b * a ∈ K.val ⊓ A := by
        refine ⟨?_, A.mul_mem hb ha⟩
        have : b * a = (b * (k : E)) * (a⁻¹ * (k : E))⁻¹ := by group
        rw [this]
        have hx' : a⁻¹ * (k : E) ∈ K.val := by rw [← hax]; simpa using hx
        exact K.val.mul_mem hbk (K.val.inv_mem hx')
      exact eq_inv_of_mul_eq_one_left (Subgroup.mem_bot.mp (K.property.2.1 ▸ hdiff))
  choose φ hφ hφu using fun K : S => fun k : K₀ => hex_coc K k
  have hcoc (K : S) (x y : K₀) : φ K (x * y) = φ K x * act x (φ K y) := by
    symm
    apply hφu K (x * y) (φ K x * act x (φ K y))
    show ((φ K x * act x (φ K y) : A) : E) * ((x * y : K₀) : E) ∈ K.val
    have hmem : ((φ K x : E) * (x : E)) * ((φ K y : E) * (y : E)) ∈ K.val :=
      K.val.mul_mem (hφ K x) (hφ K y)
    have heq : ((φ K x * act x (φ K y) : A) : E) * ((x * y : K₀) : E) =
        ((φ K x : E) * (x : E)) * ((φ K y : E) * (y : E)) := by
      change ((φ K x : E) * ((x : E) * (φ K y : E) * (x : E)⁻¹)) * ((x : E) * (y : E)) = _
      group
    rw [heq]; exact hmem
  have hφH (K : S) (h : K₀) (hh : (h : E) ∈ H) : φ K h = 1 :=
    (hφu K h 1 (by show (1 : E) * (h : E) ∈ K.val; simpa using K.property.1 hh)).symm
  have hcop' : Nat.Coprime (Nat.card K₀) (Nat.card A) := hK₀card ▸ hcop.symm
  choose aK haK haKH using fun K : S => coprime_cocycle_is_coboundary act hcop' (φ K) (hcoc K)
  let CAH : Subgroup A := (A ⊓ Subgroup.centralizer (H : Set E)).subgroupOf A
  let CAK : Subgroup A := (A ⊓ Subgroup.centralizer (K₀ : Set E)).subgroupOf A
  have hCAK_le : CAK ≤ CAH := fun a ha => ⟨ha.1, fun h hh => ha.2 h (hHK₀ hh)⟩
  have haK_mem (K : S) : aK K ∈ CAH := by
    refine ⟨(aK K).property, ?_⟩
    intro h hh
    have hact := haKH K ⟨h, hHK₀ hh⟩ (hφH K ⟨h, hHK₀ hh⟩ hh)
    have hval := congrArg Subtype.val hact
    change h * (aK K : E) * h⁻¹ = (aK K : E) at hval
    have := congrArg (· * h) hval
    simpa [mul_assoc] using this
  let ψ : S → CAH ⧸ CAK.subgroupOf CAH := fun K => (⟨aK K, haK_mem K⟩ : CAH)
  have hψinj : Function.Injective ψ := by
    intro K₁ K₂ hK
    have hdiff : (⟨aK K₁, haK_mem K₁⟩ : CAH)⁻¹ * ⟨aK K₂, haK_mem K₂⟩ ∈ CAK.subgroupOf CAH :=
      QuotientGroup.eq.mp hK
    have hcent : ∀ k : K₀, act k ((aK K₁)⁻¹ * aK K₂) = (aK K₁)⁻¹ * aK K₂ := fun k => by
      apply Subtype.ext
      change (k : E) * ((aK K₁ : E)⁻¹ * (aK K₂ : E)) * (k : E)⁻¹ = (aK K₁ : E)⁻¹ * (aK K₂ : E)
      have hk : (k : E) * ((aK K₁ : E)⁻¹ * (aK K₂ : E)) = ((aK K₁ : E)⁻¹ * (aK K₂ : E)) * (k : E) :=
        hdiff.2 k.val k.property
      rw [hk]; group
    have hφeq : ∀ k : K₀, φ K₁ k = φ K₂ k := fun k => by
      rw [haK K₁ k, haK K₂ k]
      have h1 := hcent k
      rw [map_mul, map_inv] at h1
      calc aK K₁ * (act k (aK K₁))⁻¹
          = aK K₁ * ((act k (aK K₁))⁻¹ * act k (aK K₂)) * (act k (aK K₂))⁻¹ := by group
        _ = aK K₁ * ((aK K₁)⁻¹ * aK K₂) * (act k (aK K₂))⁻¹ := by rw [h1]
        _ = aK K₂ * (act k (aK K₂))⁻¹ := by group
    have hKeq : K₁.val = K₂.val := by
      have hle (X Y : S) (hxy : ∀ k : K₀, φ X k = φ Y k) : X.val ≤ Y.val := by
        intro g hg
        have hg' : g ∈ A ⊔ K₀ := by rw [sup_comm, hK₀top]; exact Subgroup.mem_top _
        obtain ⟨a, ha, k, hk, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hg'
        have haeq : (⟨a, ha⟩ : A) = φ X ⟨k, hk⟩ := hφu X ⟨k, hk⟩ ⟨a, ha⟩ hg
        have haval : a = (φ Y ⟨k, hk⟩ : E) := by
          rw [← hxy ⟨k, hk⟩, ← haeq]
        rw [haval]
        exact hφ Y ⟨k, hk⟩
      exact le_antisymm (hle K₁ K₂ hφeq) (hle K₂ K₁ (fun k => (hφeq k).symm))
    exact Subtype.ext hKeq
  have hle := Nat.card_le_card_of_injective ψ hψinj
  have hidx : Nat.card (CAH ⧸ CAK.subgroupOf CAH) * Nat.card (CAK.subgroupOf CAH) = Nat.card CAH := by
    rw [mul_comm]; exact Subgroup.card_mul_index (CAK.subgroupOf CAH)
  have hCAH_card : Nat.card CAH = Nat.card (A ⊓ Subgroup.centralizer (H : Set E) : Subgroup E) :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inf_le_left : A ⊓ Subgroup.centralizer (H : Set E) ≤ A)).toEquiv
  have hCAK_card : Nat.card (CAK.subgroupOf CAH) =
      Nat.card (A ⊓ Subgroup.centralizer (K₀ : Set E) : Subgroup E) := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hCAK_le).toEquiv]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe
      (inf_le_left : A ⊓ Subgroup.centralizer (K₀ : Set E) ≤ A)).toEquiv
  calc Nat.card S * Nat.card (A ⊓ Subgroup.centralizer (K₀ : Set E) : Subgroup E)
      = Nat.card S * Nat.card (CAK.subgroupOf CAH) := by rw [hCAK_card]
    _ ≤ Nat.card (CAH ⧸ CAK.subgroupOf CAH) * Nat.card (CAK.subgroupOf CAH) :=
        Nat.mul_le_mul_right _ hle
    _ = Nat.card CAH := hidx
    _ = Nat.card (A ⊓ Subgroup.centralizer (H : Set E) : Subgroup E) := hCAH_card

/-- Standalone helper: any group of prime order `r` is isomorphic to `Multiplicative (ZMod r)`
    and has `Nat.card (MulAut N) = r - 1`. -/
lemma mulEquiv_zmod_and_card_mulAut_of_prime {N : Type*} [Group N] [Finite N] {r : ℕ}
    (hr : r.Prime) (hN : Nat.card N = r) :
    Nonempty (N ≃* Multiplicative (ZMod r)) ∧ Nat.card (MulAut N) = r - 1 := by
  classical
  let : Fact r.Prime := ⟨hr⟩
  have : IsCyclic N := isCyclic_of_prime_card hN
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := N)
  have hord : orderOf g = r := by rw [← hN]; exact orderOf_eq_card_of_forall_mem_zpowers hg
  let eN : N ≃* Multiplicative (ZMod r) :=
    { toFun := fun x => Multiplicative.ofAdd ((Classical.choose (hg x) : ℤ) : ZMod r)
      invFun := fun y => g ^ (Multiplicative.toAdd y).val
      left_inv := fun x => by
        let k := Classical.choose (hg x)
        have hk : g ^ k = x := Classical.choose_spec (hg x)
        have hmod : ((k : ZMod r).val : ℤ) ≡ k [ZMOD r] := by
          rw [← ZMod.intCast_eq_intCast_iff]; simp
        obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hmod.symm
        have hpow : g ^ ((k : ZMod r).val : ℤ) = g ^ k := by
          have h1 : ((k : ZMod r).val : ℤ) = k + r * t := by linarith
          rw [h1, zpow_add, zpow_mul, zpow_natCast, ← hord, pow_orderOf_eq_one, one_zpow, mul_one]
        exact (zpow_natCast g (k : ZMod r).val).symm.trans (hpow.trans hk)
      right_inv := fun y => by
        let m := (Multiplicative.toAdd y).val
        let k := Classical.choose (hg (g ^ m))
        have hk : g ^ k = g ^ m := Classical.choose_spec (hg (g ^ m))
        have hdiv : (r : ℤ) ∣ k - (m : ℤ) := by
          rw [← hord, orderOf_dvd_iff_zpow_eq_one, zpow_sub, hk, zpow_natCast, mul_inv_cancel]
        have hcast : (k : ZMod r) = (m : ZMod r) := by
          rw [← Int.cast_natCast m, ZMod.intCast_eq_intCast_iff]
          exact Int.modEq_iff_dvd.mpr (by simpa [neg_sub] using hdiv.neg_right)
        change Multiplicative.ofAdd (k : ZMod r) = y
        rw [hcast]; simp [m]
      map_mul' := fun x y => by
        let kx := Classical.choose (hg x)
        let ky := Classical.choose (hg y)
        let kxy := Classical.choose (hg (x * y))
        have hkx : g ^ kx = x := Classical.choose_spec (hg x)
        have hky : g ^ ky = y := Classical.choose_spec (hg y)
        have hkxy : g ^ kxy = x * y := Classical.choose_spec (hg (x * y))
        have hdiv : (r : ℤ) ∣ kxy - (kx + ky) := by
          rw [← hord, orderOf_dvd_iff_zpow_eq_one, zpow_sub, zpow_add, hkx, hky, hkxy, mul_inv_cancel]
        have hcast : (kxy : ZMod r) = (kx : ZMod r) + (ky : ZMod r) := by
          have := (ZMod.intCast_eq_intCast_iff kxy (kx + ky) r).mpr
            (Int.modEq_iff_dvd.mpr (by simpa [neg_sub] using hdiv.neg_right))
          simpa using this
        change Multiplicative.ofAdd (kxy : ZMod r) =
          Multiplicative.ofAdd (kx : ZMod r) * Multiplicative.ofAdd (ky : ZMod r)
        rw [← ofAdd_add, hcast] }
  have heg : Multiplicative.toAdd (eN g) = 1 := by
    let m := (Multiplicative.toAdd (eN g)).val
    have hm : g ^ m = g := eN.symm_apply_apply g
    have hm_lt : m < r := ZMod.val_lt _
    have hm1 : m = 1 := by
      by_cases hm0 : m = 0
      · simp [hm0] at hm; rw [hm.symm, orderOf_one] at hord; exact absurd hord.symm hr.ne_one
      · have h1 : g ^ (m - 1) = 1 := by
          have hpow : g ^ (m - 1) * g = g := by
            rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0)]; exact hm
          exact mul_right_cancel (b := g) (by simpa using hpow)
        have hd : r ∣ m - 1 := hord ▸ orderOf_dvd_of_pow_eq_one h1
        have : m - 1 = 0 := Nat.eq_zero_of_dvd_of_lt hd (by omega)
        omega
    exact (ZMod.val_injective r) (by change m = ZMod.val 1; rw [hm1, ZMod.val_one])
  let eAut : MulAut N ≃ (ZMod r)ˣ :=
    { toFun := fun f =>
        have hf : f g ≠ 1 := fun h => by
          have hg1 : g = 1 := f.injective (h.trans (map_one f).symm)
          rw [hg1, orderOf_one] at hord; exact hr.ne_one hord.symm
        have hne : Multiplicative.toAdd (eN (f g)) ≠ 0 := fun h => hf (by
          apply eN.injective; rw [map_one]; exact Equiv.injective Multiplicative.toAdd h)
        Units.mk0 (Multiplicative.toAdd (eN (f g))) hne
      invFun := fun u =>
        let autZ : MulAut (Multiplicative (ZMod r)) :=
          { toFun := fun x => Multiplicative.ofAdd (u.val * Multiplicative.toAdd x)
            invFun := fun x => Multiplicative.ofAdd (u⁻¹.val * Multiplicative.toAdd x)
            left_inv := fun x => by simp only [toAdd_ofAdd, ofAdd_toAdd, ← mul_assoc, Units.inv_mul, one_mul]
            right_inv := fun x => by simp only [toAdd_ofAdd, ofAdd_toAdd, ← mul_assoc, Units.mul_inv, one_mul]
            map_mul' := fun x y => by simp [mul_add, ← ofAdd_add] }
        eN.trans (autZ.trans eN.symm)
      left_inv := fun f => by
        ext x
        obtain ⟨k, rfl⟩ := hg x
        change eN.symm (Multiplicative.ofAdd
          (Multiplicative.toAdd (eN (f g)) * Multiplicative.toAdd (eN (g ^ k)))) = f (g ^ k)
        rw [map_zpow, toAdd_zpow, heg, zsmul_eq_mul, mul_one, mul_comm,
          ← zsmul_eq_mul, ← toAdd_zpow, ← map_zpow, ofAdd_toAdd, eN.symm_apply_apply, ← map_zpow]
      right_inv := fun u => by
        apply Units.ext
        change Multiplicative.toAdd (eN (eN.symm (Multiplicative.ofAdd
          (u.val * Multiplicative.toAdd (eN g))))) = u.val
        rw [eN.apply_symm_apply, toAdd_ofAdd, heg, mul_one] }
  refine ⟨⟨eN⟩, ?_⟩
  rw [Nat.card_congr eAut, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_prime hr]

/-- For `N ⊴ G` of prime order `r`, `[G : C_G(N)] ∣ r - 1` and `C_G(N) ⊴ G`. -/
lemma centralizer_normal_and_index_dvd_pred {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] {r : ℕ} (hr : r.Prime) (hN : Nat.card N = r) :
    (Subgroup.centralizer (N : Set G)).Normal ∧
    (Subgroup.centralizer (N : Set G)).index ∣ r - 1 := by
  let act : G →* MulAut N :=
    { toFun := fun g =>
        { toFun := fun n => ⟨g * n.val * g⁻¹, (inferInstance : N.Normal).conj_mem n.val n.property g⟩
          invFun := fun n => ⟨g⁻¹ * n.val * g, by simpa using (inferInstance : N.Normal).conj_mem n.val n.property g⁻¹⟩
          left_inv := fun _ => Subtype.ext (by group)
          right_inv := fun _ => Subtype.ext (by group)
          map_mul' := fun a b => Subtype.ext (by change g * (a.val * b.val) * g⁻¹ =
            (g * a.val * g⁻¹) * (g * b.val * g⁻¹); group) }
      map_one' := by ext n; simp
      map_mul' := fun g₁ g₂ => by ext n; simp [mul_assoc] }
  have hker : act.ker = Subgroup.centralizer (N : Set G) := by
    ext g
    change act g = 1 ↔ ∀ n ∈ N, n * g = g * n
    constructor
    · intro h n hn
      have h1 := congrArg (fun f : MulAut N => (f ⟨n, hn⟩ : G)) h
      change g * n * g⁻¹ = n at h1
      have h2 := congrArg (· * g) h1
      simpa [mul_assoc] using h2.symm
    · intro h; ext ⟨n, hn⟩
      change g * n * g⁻¹ = n
      rw [← h n hn]; group
  refine ⟨hker ▸ MonoidHom.normal_ker act, ?_⟩
  have heq := QuotientGroup.quotientKerEquivRange act
  have hidx : (Subgroup.centralizer (N : Set G)).index = Nat.card act.range := by
    rw [← hker]; exact Nat.card_congr heq.toEquiv
  rw [hidx, ← (mulEquiv_zmod_and_card_mulAut_of_prime hr hN).2]
  exact Subgroup.card_subgroup_dvd_card act.range

open Classical in
/-- Fundamental fiber bound #6: prime-order normal layer `N ⊴ G` (`|N| = r`, `H ⊓ N = ⊥`). -/
lemma prime_order_normal_layer_fiber_bound {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] {r : ℕ} (hr : r.Prime) (hN : Nat.card N = r)
    (H : Subgroup G) (hHN : H ⊓ N = ⊥)
    (J : Subgroup (G ⧸ N)) (hHJ : H.map (QuotientGroup.mk' N) ≤ J) :
    Nat.card {K : Subgroup G // H ≤ K ∧ K.map (QuotientGroup.mk' N) = J ∧ N ≤ K} = 1 ∧
    Nat.card {K : Subgroup G // H ≤ K ∧ K.map (QuotientGroup.mk' N) = J ∧ ¬ N ≤ K} ≤
      (if J.comap (QuotientGroup.mk' N) ≤ Subgroup.centralizer (N : Set G) ∨
          ¬ H ≤ Subgroup.centralizer (N : Set G) then 1 else r) *
        r ^ ((H.map (QuotientGroup.mk' N)).relIndex J).factorization r := by
  classical
  let : Fact r.Prime := ⟨hr⟩
  let π := QuotientGroup.mk' N
  constructor
  · have hHle : H ≤ J.comap π := fun h hh => hHJ (Subgroup.mem_map_of_mem π hh)
    have hmap : (J.comap π).map π = J := Subgroup.map_comap_eq_self_of_surjective
      (QuotientGroup.mk'_surjective N) J
    have hNle : N ≤ J.comap π := fun n hn => by
      change (n : G ⧸ N) ∈ J; rw [(QuotientGroup.eq_one_iff n).mpr hn]; exact J.one_mem
    let x₀ : {K : Subgroup G // H ≤ K ∧ K.map π = J ∧ N ≤ K} := ⟨J.comap π, hHle, hmap, hNle⟩
    have : Unique {K : Subgroup G // H ≤ K ∧ K.map π = J ∧ N ≤ K} :=
      { default := x₀
        uniq := fun ⟨K, _, hKmap, hNK⟩ => Subtype.ext (by
          have := congrArg (Subgroup.comap π) hKmap
          rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr hNK] at this
          exact this) }
    exact Nat.card_unique
  · let S := {K : Subgroup G // H ≤ K ∧ K.map π = J ∧ ¬ N ≤ K}
    by_cases hne : IsEmpty S
    · rw [nat_card_eq_zero_of_isEmpty]; exact Nat.zero_le _
    have : Nonempty S := not_isEmpty_iff.mp hne
    obtain ⟨K₀, hHK₀, hK₀map, hK₀not⟩ := ‹Nonempty S›
    have hdisj (K : S) : K.val ⊓ N = ⊥ := by
      have hd : Nat.card (K.val ⊓ N : Subgroup G) ∣ r :=
        hN ▸ Subgroup.card_dvd_of_le inf_le_right
      rcases hr.eq_one_or_self_of_dvd _ hd with h1 | hr'
      · exact Subgroup.card_eq_one.mp h1
      · exfalso; apply K.property.2.2
        have hle : K.val ⊓ N ≤ N := inf_le_right
        have heq := Subgroup.eq_of_le_of_card_ge hle (by rw [hr', hN])
        exact heq.symm.trans_le inf_le_left
    obtain ⟨⟨eN⟩, hAut_card⟩ := mulEquiv_zmod_and_card_mulAut_of_prime hr hN
    let : CommGroup N := { (inferInstance : Group N) with
      mul_comm := fun a b => eN.injective (by rw [map_mul, map_mul, mul_comm]) }
    let E := J.comap π
    have hK₀E : K₀ ≤ E := fun x hx => by
      change π x ∈ J; rw [← hK₀map]; exact Subgroup.mem_map_of_mem π hx
    have hKE (K : S) : K.val ≤ E := fun x hx => by
      change π x ∈ J; rw [← K.property.2.1]; exact Subgroup.mem_map_of_mem π hx
    have hK₀supN : K₀ ⊔ N = E := by
      have := congrArg (Subgroup.comap π) hK₀map
      rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk'] at this; exact this
    have hKsupN (K : S) : K.val ⊔ N = E := by
      have := congrArg (Subgroup.comap π) K.property.2.1
      rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk'] at this; exact this
    let act : K₀ →* MulAut N :=
      { toFun := fun k =>
          { toFun := fun n => ⟨(k : G) * n.val * (k : G)⁻¹,
              (inferInstance : N.Normal).conj_mem n.val n.property k.val⟩
            invFun := fun n => ⟨(k : G)⁻¹ * n.val * (k : G), by
              simpa using (inferInstance : N.Normal).conj_mem n.val n.property (k : G)⁻¹⟩
            left_inv := fun _ => Subtype.ext (by group)
            right_inv := fun _ => Subtype.ext (by group)
            map_mul' := fun a b => Subtype.ext (by change (k : G) * (a.val * b.val) * (k : G)⁻¹ =
              ((k : G) * a.val * (k : G)⁻¹) * ((k : G) * b.val * (k : G)⁻¹); group) }
        map_one' := by ext n; simp
        map_mul' := fun k₁ k₂ => by ext n; change _ = _; simp [mul_assoc] }
    let Z1 := {φ : K₀ → N // (∀ x y, φ (x * y) = φ x * act x (φ y)) ∧
      (∀ h : K₀, (h : G) ∈ H → φ h = 1)}
    let : CommGroup Z1 :=
      { mul := fun φ₁ φ₂ => ⟨fun x => φ₁.val x * φ₂.val x,
          ⟨fun x y => by dsimp only; rw [φ₁.property.1 x y, φ₂.property.1 x y, map_mul]; ac_rfl,
           fun h hh => by dsimp only; rw [φ₁.property.2 h hh, φ₂.property.2 h hh, one_mul]⟩⟩
        one := ⟨fun _ => 1, ⟨fun _ _ => by simp, fun _ _ => rfl⟩⟩
        inv := fun φ => ⟨fun x => (φ.val x)⁻¹,
          ⟨fun x y => by dsimp only; rw [φ.property.1 x y, mul_inv, map_inv, mul_comm],
           fun h hh => by dsimp only; rw [φ.property.2 h hh, inv_one]⟩⟩
        mul_assoc := fun a b c => Subtype.ext (funext fun x => mul_assoc _ _ _)
        one_mul := fun a => Subtype.ext (funext fun x => one_mul _)
        mul_one := fun a => Subtype.ext (funext fun x => mul_one _)
        inv_mul_cancel := fun a => Subtype.ext (funext fun x => inv_mul_cancel _)
        mul_comm := fun a b => Subtype.ext (funext fun x => mul_comm _ _) }
    have hex_coc (K : S) (k : K₀) : ∃! n : N, (n : G) * (k : G) ∈ K.val := by
      have hk : (k : G) ∈ N ⊔ K.val := by rw [sup_comm, hKsupN K]; exact hK₀E k.property
      obtain ⟨n, hn, x, hx, hnx⟩ := Subgroup.mem_sup_of_normal_left.mp hk
      refine ⟨⟨n⁻¹, N.inv_mem hn⟩, ?_, ?_⟩
      · show n⁻¹ * (k : G) ∈ K.val
        have : n⁻¹ * (k : G) = x := by rw [← hnx]; group
        rw [this]; exact hx
      · rintro ⟨m, hm⟩ hmk
        apply Subtype.ext
        have hdiff : m * n ∈ K.val ⊓ N := by
          refine ⟨?_, N.mul_mem hm hn⟩
          have : m * n = (m * (k : G)) * (n⁻¹ * (k : G))⁻¹ := by group
          rw [this]
          have hx' : n⁻¹ * (k : G) ∈ K.val := by rw [← hnx]; simpa using hx
          exact K.val.mul_mem hmk (K.val.inv_mem hx')
        exact eq_inv_of_mul_eq_one_left (Subgroup.mem_bot.mp (hdisj K ▸ hdiff))
    choose φK hφK hφKu using fun K : S => fun k : K₀ => hex_coc K k
    let toZ1 (K : S) : Z1 :=
      ⟨φK K,
       ⟨fun x y => by
          symm
          apply hφKu K (x * y) (φK K x * act x (φK K y))
          show ((φK K x * act x (φK K y) : N) : G) * ((x * y : K₀) : G) ∈ K.val
          have hmem : ((φK K x : G) * (x : G)) * ((φK K y : G) * (y : G)) ∈ K.val :=
            K.val.mul_mem (hφK K x) (hφK K y)
          have heq : ((φK K x * act x (φK K y) : N) : G) * ((x * y : K₀) : G) =
              ((φK K x : G) * (x : G)) * ((φK K y : G) * (y : G)) := by
            change ((φK K x : G) * ((x : G) * (φK K y : G) * (x : G)⁻¹)) * ((x : G) * (y : G)) = _
            group
          rw [heq]; exact hmem,
        fun h hh => (hφKu K h 1 (by show (1 : G) * (h : G) ∈ K.val; simpa using K.property.1 hh)).symm⟩⟩
    have htoZ1_inj : Function.Injective toZ1 := by
      intro K₁ K₂ hK
      have hφeq : ∀ k : K₀, φK K₁ k = φK K₂ k := fun k => congrFun (congrArg Subtype.val hK) k
      have hle (X Y : S) (hxy : ∀ k : K₀, φK X k = φK Y k) : X.val ≤ Y.val := by
        intro g hg
        have hg' : g ∈ N ⊔ K₀ := by rw [sup_comm, hK₀supN]; exact hKE X hg
        obtain ⟨n, hn, k, hk, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hg'
        have hneq : (⟨n, hn⟩ : N) = φK X ⟨k, hk⟩ := hφKu X ⟨k, hk⟩ ⟨n, hn⟩ hg
        have hnval : n = (φK Y ⟨k, hk⟩ : G) := by rw [← hxy ⟨k, hk⟩, ← hneq]
        rw [hnval]; exact hφK Y ⟨k, hk⟩
      exact Subtype.ext (le_antisymm (hle K₁ K₂ hφeq) (hle K₂ K₁ (fun k => (hφeq k).symm)))
    let C := Subgroup.centralizer (N : Set G)
    let A : Subgroup K₀ := act.ker
    have hA_eq : ∀ k : K₀, k ∈ A ↔ (k : G) ∈ C := fun k => by
      change act k = 1 ↔ ∀ n ∈ N, n * (k : G) = (k : G) * n
      constructor
      · intro h n hn
        have h1 := congrArg (fun f : MulAut N => (f ⟨n, hn⟩ : G)) h
        change (k : G) * n * (k : G)⁻¹ = n at h1
        have h2 := congrArg (· * (k : G)) h1
        simpa [mul_assoc] using h2.symm
      · intro h; ext ⟨n, hn⟩
        change (k : G) * n * (k : G)⁻¹ = n
        rw [← h n hn]; group
    let res : Z1 →* (A →* N) :=
      { toFun := fun φ =>
          { toFun := fun a => φ.val a.val
            map_one' := by
              have h1 := φ.property.1 1 1
              simp only [mul_one, map_one, MulAut.one_apply] at h1
              exact mul_left_cancel (a := φ.val 1) (by simpa using h1.symm)
            map_mul' := fun a b => by
              have := φ.property.1 a.val b.val
              have ha : act a.val = 1 := a.property
              simpa [ha] using this }
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have hZ1_split : Nat.card Z1 = Nat.card res.ker * Nat.card res.range := by
      have heq := QuotientGroup.quotientKerEquivRange res
      rw [← Nat.card_congr heq.toEquiv]
      exact (Subgroup.card_mul_index res.ker).symm
    have hker_bound : Nat.card res.ker ≤ (if E ≤ C ∨ ¬ H ≤ C then 1 else r) := by
      have hcopQA : Nat.Coprime (Nat.card (K₀ ⧸ A)) (Nat.card N) := by
        have hdvd : Nat.card (K₀ ⧸ A) ∣ Nat.card (MulAut N) := by
          have heq := QuotientGroup.quotientKerEquivRange act
          rw [Nat.card_congr heq.toEquiv]
          exact Subgroup.card_subgroup_dvd_card act.range
        rw [hN, Nat.coprime_comm, hr.coprime_iff_not_dvd]
        intro hd
        have h1 : r ∣ r - 1 := hAut_card ▸ hd.trans hdvd
        have h2 := Nat.le_of_dvd (Nat.sub_pos_of_lt hr.one_lt) h1
        have := hr.two_le
        omega
      let actQ : K₀ ⧸ A →* MulAut N := QuotientGroup.lift A act (fun _ hx => hx)
      have hdesc (φ : res.ker) : ∃ n : N, (∀ x : K₀, φ.val.val x = n * (act x n)⁻¹) ∧
          (∀ h : K₀, (h : G) ∈ H → act h n = n) := by
        have hφA : ∀ a ∈ A, φ.val.val a = 1 := fun a ha => by
          have h0 : res φ.val = 1 := φ.property
          exact congrFun (congrArg DFunLike.coe h0) ⟨a, ha⟩
        have hwelldef : ∀ x y : K₀, (QuotientGroup.leftRel A) x y → φ.val.val x = φ.val.val y := by
          intro x y hxy
          have hxy' : x⁻¹ * y ∈ A := QuotientGroup.leftRel_apply.mp hxy
          have : y = x * (x⁻¹ * y) := by group
          rw [this, φ.val.property.1, hφA _ hxy', map_one, mul_one]
        let ψ : K₀ ⧸ A → N := Quotient.lift φ.val.val hwelldef
        have hψcoc : ∀ q₁ q₂ : K₀ ⧸ A, ψ (q₁ * q₂) = ψ q₁ * actQ q₁ (ψ q₂) := by
          intro q₁ q₂
          obtain ⟨x, rfl⟩ := Quotient.exists_rep q₁
          obtain ⟨y, rfl⟩ := Quotient.exists_rep q₂
          exact φ.val.property.1 x y
        obtain ⟨n, hn, hnh⟩ := coprime_cocycle_is_coboundary actQ hcopQA ψ hψcoc
        refine ⟨n, fun x => hn (x : K₀ ⧸ A), fun h hh => hnh (h : K₀ ⧸ A) (φ.val.property.2 h hh)⟩
      choose nOf hnOf hnH using hdesc
      by_cases htriv : E ≤ C ∨ ¬ H ≤ C
      · rw [if_pos htriv]
        have hsub : ∀ φ : res.ker, φ = 1 := fun φ => by
          apply Subtype.ext; apply Subtype.ext; ext x
          rw [hnOf φ x]
          rcases htriv with hEC | hnotHC
          · have hxA : x ∈ A := (hA_eq x).mpr (hEC (hK₀E x.property))
            have h1 : act x = 1 := hxA
            simp [h1]; rfl
          · obtain ⟨h, hhH, hhC⟩ := SetLike.not_le_iff_exists.mp hnotHC
            have hfix : act ⟨h, hHK₀ hhH⟩ (nOf φ) = nOf φ := hnH φ ⟨h, hHK₀ hhH⟩ hhH
            have hn1 : nOf φ = 1 := by
              by_contra hne1
              have hgen : Subgroup.zpowers (nOf φ) = ⊤ := by
                have hd : Nat.card (Subgroup.zpowers (nOf φ)) ∣ r :=
                  hN ▸ Subgroup.card_subgroup_dvd_card _
                rcases hr.eq_one_or_self_of_dvd _ hd with h1 | hr'
                · exact absurd (Subgroup.mem_bot.mp ((Subgroup.card_eq_one.mp h1) ▸
                    Subgroup.mem_zpowers (nOf φ))) hne1
                · exact Subgroup.eq_top_of_card_eq _ (hr'.trans hN.symm)
              have hall : act ⟨h, hHK₀ hhH⟩ = 1 := by
                ext m
                have hm : m ∈ Subgroup.zpowers (nOf φ) := hgen ▸ Subgroup.mem_top m
                obtain ⟨t, rfl⟩ := Subgroup.mem_zpowers_iff.mp hm
                rw [map_zpow, hfix]; rfl
              exact hhC ((hA_eq ⟨h, hHK₀ hhH⟩).mp hall)
            rw [hn1, map_one, inv_one, mul_one]; rfl
        have : Subsingleton res.ker := ⟨fun a b => (hsub a).trans (hsub b).symm⟩
        exact Nat.card_unique.le
      · rw [if_neg htriv]
        have hinj : Function.Injective nOf := fun φ₁ φ₂ he => by
          apply Subtype.ext; apply Subtype.ext; ext x
          rw [hnOf φ₁ x, hnOf φ₂ x, he]
        exact (Nat.card_le_card_of_injective nOf hinj).trans hN.le
    have hrange_bound : Nat.card res.range ≤ r ^ ((H.map π).relIndex J).factorization r := by
      let HA : Subgroup A := (H.subgroupOf K₀).subgroupOf A
      have hvan (ψ : res.range) : HA ≤ ψ.val.ker := by
        obtain ⟨φ, hφ⟩ := ψ.property
        intro a ha
        change ψ.val a = 1
        rw [← hφ]
        exact φ.property.2 a.val ha
      let D : Subgroup A := ⨅ ψ : res.range, ψ.val.ker
      have : D.Normal := Subgroup.normal_iInf_normal fun _ => MonoidHom.normal_ker _
      have hHAD : HA ≤ D := le_iInf hvan
      let ev : A →* (res.range → N) :=
        { toFun := fun a ψ => ψ.val a
          map_one' := funext fun ψ => map_one ψ.val
          map_mul' := fun a b => funext fun ψ => map_mul ψ.val a b }
      have hev_ker : ev.ker = D := by
        ext a; simp [ev, D, Subgroup.mem_iInf, funext_iff]
      let fD : A ⧸ D →* (res.range → N) :=
        QuotientGroup.lift D ev (fun a ha => by rw [← hev_ker] at ha; exact ha)
      have hfD_inj : Function.Injective fD := by
        rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
        intro q hq
        obtain ⟨a, rfl⟩ := Quotient.exists_rep q
        have ha : a ∈ ev.ker := hq
        rw [hev_ker] at ha
        exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff a).mpr ha)
      have : IsMulCommutative (A ⧸ D) :=
        ⟨⟨fun x y => hfD_inj (by rw [map_mul, map_mul, mul_comm])⟩⟩
      let : Fintype N := Fintype.ofFinite _
      have hpow_r (q : A ⧸ D) : q ^ r = 1 := by
        apply hfD_inj
        rw [map_pow, map_one]
        funext ψ
        change (fD q ψ) ^ r = 1
        rw [← hN, Nat.card_eq_fintype_card]; exact pow_card_eq_one
      let V := Additive (A ⧸ D)
      let : AddCommGroup V :=
        { (inferInstance : AddGroup V) with
          add_comm := fun x y => isMulCommutative_iff.mp
            (inferInstance : IsMulCommutative (A ⧸ D)) (Additive.toMul x) (Additive.toMul y) }
      have hVr (v : V) : r • v = 0 := hpow_r (Additive.toMul v)
      let : Module (ZMod r) V :=
        { smul := fun c v => c.val • v
          one_smul := fun v => by
            have : (1 : ZMod r).val = 1 :=
              (ZMod.val_one_eq_one_mod r).trans (Nat.mod_eq_of_lt hr.one_lt)
            change (1 : ZMod r).val • v = v; rw [this, one_nsmul]
          mul_smul := fun c d v => by
            change (c * d).val • v = c.val • (d.val • v)
            rw [← mul_nsmul', ZMod.val_mul]
            have hdiv := Nat.div_add_mod (c.val * d.val) r
            calc (c.val * d.val % r) • v
                = (r * (c.val * d.val / r)) • v + (c.val * d.val % r) • v := by
                  simp [mul_comm, mul_nsmul, hVr]
              _ = (r * (c.val * d.val / r) + c.val * d.val % r) • v := (add_nsmul _ _ _).symm
              _ = (c.val * d.val) • v := by rw [hdiv]
          smul_zero := fun c => nsmul_zero c.val
          smul_add := fun c v w => nsmul_add v w c.val
          add_smul := fun c d v => by
            change (c + d).val • v = c.val • v + d.val • v
            rw [← add_nsmul, ZMod.val_add]
            have hdiv := Nat.div_add_mod (c.val + d.val) r
            calc ((c.val + d.val) % r) • v
                = (r * ((c.val + d.val) / r)) • v + ((c.val + d.val) % r) • v := by
                  simp [mul_comm, mul_nsmul, hVr]
              _ = (r * ((c.val + d.val) / r) + (c.val + d.val) % r) • v := (add_nsmul _ _ _).symm
              _ = (c.val + d.val) • v := by rw [hdiv]
          zero_smul := fun v => by change (0 : ZMod r).val • v = 0; simp }
      let toDual (ψ : res.range) : V →ₗ[ZMod r] ZMod r :=
        let liftψ : A ⧸ D →* N := QuotientGroup.lift D ψ.val (fun a ha =>
          (Subgroup.mem_iInf.mp ha) ψ)
        let fAdd : V →+ ZMod r :=
          { toFun := fun v => Multiplicative.toAdd (eN (liftψ (Additive.toMul v)))
            map_zero' := by simp
            map_add' := fun v w => by
              change Multiplicative.toAdd (eN (liftψ (Additive.toMul v * Additive.toMul w))) = _
              rw [map_mul, map_mul, toAdd_mul] }
        { toFun := fAdd
          map_add' := fAdd.map_add
          map_smul' := fun c v => by
            change fAdd (c.val • v) = c * fAdd v
            rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val] }
      have htoDual_inj : Function.Injective toDual := by
        intro ψ₁ ψ₂ he
        apply Subtype.ext; apply MonoidHom.ext; intro a
        have h1 := congrArg (fun f : V →ₗ[ZMod r] ZMod r => f (Additive.ofMul (a : A ⧸ D))) he
        exact eN.injective (Equiv.injective Multiplicative.toAdd h1)
      have hdual_card : Nat.card (V →ₗ[ZMod r] ZMod r) = Nat.card (A ⧸ D) := by
        let b := Module.Basis.ofVectorSpace (ZMod r) V
        let e1 : (V →ₗ[ZMod r] ZMod r) ≃ (Module.Basis.ofVectorSpaceIndex (ZMod r) V → ZMod r) :=
          (b.constr (ZMod r)).symm.toEquiv
        let e2 : V ≃ (Module.Basis.ofVectorSpaceIndex (ZMod r) V → ZMod r) := b.equivFun.toEquiv
        exact ((Nat.card_congr e1).trans (Nat.card_congr e2).symm).trans
          (Nat.card_congr Additive.toMul)
      have : Finite (V →ₗ[ZMod r] ZMod r) :=
        Finite.of_injective DFunLike.coe DFunLike.coe_injective
      have hrange_le_AD : Nat.card res.range ≤ Nat.card (A ⧸ D) :=
        (Nat.card_le_card_of_injective toDual htoDual_inj).trans hdual_card.le
      have hAD_ppow : ∃ d : ℕ, Nat.card (A ⧸ D) = r ^ d := by
        apply IsPGroup.iff_card.mp
        intro q
        have hord : orderOf q ∣ r := orderOf_dvd_of_pow_eq_one (hpow_r q)
        rcases hr.eq_one_or_self_of_dvd _ hord with h1 | hr'
        · exact ⟨0, by rw [pow_zero, pow_one]; exact orderOf_eq_one_iff.mp h1⟩
        · exact ⟨1, by rw [pow_one]; exact hpow_r q⟩
      obtain ⟨d, hd⟩ := hAD_ppow
      have hAD_dvd_HA : Nat.card (A ⧸ D) ∣ HA.index := Subgroup.index_dvd_of_le hHAD
      have hHA_dvd_K₀ : HA.index ∣ (H.subgroupOf K₀).index := by
        have : A.Normal := MonoidHom.normal_ker act
        have h1 : HA.index = (H.subgroupOf K₀).relIndex A := rfl
        have h2 : (H.subgroupOf K₀).relIndex A = (H.subgroupOf K₀).relIndex ((H.subgroupOf K₀) ⊔ A) := by
          let H0 := H.subgroupOf K₀
          have hAle : A ≤ H0 ⊔ A := le_sup_right
          let φ : A ⧸ H0.subgroupOf A → (H0 ⊔ A : Subgroup K₀) ⧸ H0.subgroupOf (H0 ⊔ A) :=
            Quotient.lift (fun a : A => (⟨a.val, hAle a.property⟩ : (H0 ⊔ A : Subgroup K₀)))
              (fun a b hab => by
                have hab' : a⁻¹ * b ∈ H0.subgroupOf A := (QuotientGroup.leftRel_apply (s := H0.subgroupOf A)).mp hab
                exact QuotientGroup.eq.mpr hab')
          have hbij : Function.Bijective φ := by
            constructor
            · intro q₁ q₂ hq
              obtain ⟨a, rfl⟩ := Quotient.exists_rep q₁
              obtain ⟨b, rfl⟩ := Quotient.exists_rep q₂
              have hq' : ((⟨a.val, hAle a.property⟩ : (H0 ⊔ A : Subgroup K₀)) :
                  (H0 ⊔ A : Subgroup K₀) ⧸ H0.subgroupOf (H0 ⊔ A)) =
                  (⟨b.val, hAle b.property⟩ : (H0 ⊔ A : Subgroup K₀)) := hq
              have hmem : (⟨a.val, hAle a.property⟩ : (H0 ⊔ A : Subgroup K₀))⁻¹ *
                  ⟨b.val, hAle b.property⟩ ∈ H0.subgroupOf (H0 ⊔ A) := QuotientGroup.eq.mp hq'
              exact QuotientGroup.eq.mpr (show a⁻¹ * b ∈ H0.subgroupOf A from hmem)
            · intro q
              obtain ⟨⟨x, hx⟩, rfl⟩ := Quotient.exists_rep q
              obtain ⟨a, ha, h, hh, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp (sup_comm H0 A ▸ hx)
              refine ⟨(⟨a, ha⟩ : A), ?_⟩
              show ((⟨a, hAle ha⟩ : (H0 ⊔ A : Subgroup K₀)) :
                  (H0 ⊔ A : Subgroup K₀) ⧸ H0.subgroupOf (H0 ⊔ A)) =
                  ((⟨a * h, hx⟩ : (H0 ⊔ A : Subgroup K₀)) :
                    (H0 ⊔ A : Subgroup K₀) ⧸ H0.subgroupOf (H0 ⊔ A))
              exact QuotientGroup.eq.mpr (by simpa [Subgroup.mem_subgroupOf] using hh)
          exact Nat.card_congr (Equiv.ofBijective φ hbij)
        rw [h1, h2]
        have hmul := Subgroup.relIndex_mul_index (le_sup_left : H.subgroupOf K₀ ≤ H.subgroupOf K₀ ⊔ A)
        exact ⟨(H.subgroupOf K₀ ⊔ A).index, hmul.symm⟩
      have hK₀_rel : (H.subgroupOf K₀).index = (H.map π).relIndex J := by
        let f : K₀ →* J :=
          { toFun := fun k => ⟨π k.val, hK₀map ▸ Subgroup.mem_map_of_mem π k.property⟩
            map_one' := Subtype.ext (map_one π)
            map_mul' := fun a b => Subtype.ext (map_mul π a.val b.val) }
        have hbij : Function.Bijective f := by
          constructor
          · intro a b hab
            have h1 : π (a.val⁻¹ * b.val) = 1 := by
              rw [map_mul, map_inv]; exact inv_mul_eq_one.mpr (congrArg Subtype.val hab)
            have hN' : a.val⁻¹ * b.val ∈ N := (QuotientGroup.eq_one_iff _).mp h1
            have hK' : a.val⁻¹ * b.val ∈ K₀ := K₀.mul_mem (K₀.inv_mem a.property) b.property
            have hbot : a.val⁻¹ * b.val = 1 :=
              Subgroup.mem_bot.mp ((hdisj ⟨K₀, hHK₀, hK₀map, hK₀not⟩) ▸ ⟨hK', hN'⟩)
            exact Subtype.ext (inv_mul_eq_one.mp hbot)
          · rintro ⟨q, hq⟩
            rw [← hK₀map] at hq
            obtain ⟨k, hk, rfl⟩ := Subgroup.mem_map.mp hq
            exact ⟨⟨k, hk⟩, rfl⟩
        let e : K₀ ≃* J := MulEquiv.ofBijective f hbij
        have hmapH : (H.subgroupOf K₀).map e.toMonoidHom = (H.map π).subgroupOf J := by
          ext ⟨q, hq⟩
          simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, MulEquiv.coe_toMonoidHom, e,
            MulEquiv.ofBijective_apply, f, MonoidHom.coe_mk, OneHom.coe_mk]
          constructor
          · rintro ⟨⟨k, hk⟩, hkH, hke⟩
            have h1 : π k = q := congrArg Subtype.val hke
            exact h1 ▸ Subgroup.mem_map_of_mem π hkH
          · intro hqH
            obtain ⟨h, hhH, rfl⟩ := Subgroup.mem_map.mp hqH
            exact ⟨⟨h, hHK₀ hhH⟩, hhH, rfl⟩
        change (H.subgroupOf K₀).index = ((H.map π).subgroupOf J).index
        rw [← hmapH]
        exact (Subgroup.index_map_equiv _ e).symm
      have hdvd : r ^ d ∣ (H.map π).relIndex J := by
        rw [← hd, ← hK₀_rel]; exact hAD_dvd_HA.trans hHA_dvd_K₀
      have hne0 : (H.map π).relIndex J ≠ 0 := Subgroup.index_ne_zero_of_finite
      have hd_le : d ≤ ((H.map π).relIndex J).factorization r :=
        (hr.pow_dvd_iff_le_factorization hne0).mp hdvd
      calc Nat.card res.range ≤ Nat.card (A ⧸ D) := hrange_le_AD
        _ = r ^ d := hd
        _ ≤ r ^ ((H.map π).relIndex J).factorization r := Nat.pow_le_pow_right hr.pos hd_le
    calc Nat.card S ≤ Nat.card Z1 := Nat.card_le_card_of_injective toZ1 htoZ1_inj
      _ = Nat.card res.ker * Nat.card res.range := hZ1_split
      _ ≤ _ := Nat.mul_le_mul hker_bound hrange_bound

end FiberCounting

end MO242Le100


/-!
Part 3A of mo-242299 (|G| ≤ 100):
- Solvable group structural helpers & minimal-transitivity/normal-core reductions
- Section 4: Quotient partition & unified normal prime-order layer for `m = 2^a * q`
- Section 5A: Small-group subgroup bounds (`p*q`, `12`, `24`)
- Section 5B: Easy composite cases (`p*q`, `4*q`, `2*p^2`, `45`, `30`, `42`)
-/

namespace MO242Le100

open Subgroup

lemma nat_factorization_eq {n p k : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (hdvd : p ^ k ∣ n) (hndvd : ¬ p ^ (k + 1) ∣ n) : n.factorization p = k := by
  have hle : k ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hn).mp hdvd
  have hlt : n.factorization p < k + 1 := by
    by_contra h
    exact hndvd ((hp.pow_dvd_iff_le_factorization hn).mpr (by omega))
  omega

lemma card_int_units : Nat.card ℤˣ = 2 := by
  let e : ℤˣ ≃ Bool :=
    { toFun := fun u => u == 1
      invFun := fun b => if b then 1 else -1
      left_inv := fun u => by rcases Int.units_eq_one_or u with rfl | rfl <;> rfl
      right_inv := fun b => by cases b <;> rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

lemma orderOf_conj_eq {G : Type*} [Group G] (g x : G) : orderOf (g * x * g⁻¹) = orderOf x := by
  simpa [MulAut.conj_apply] using MulEquiv.orderOf_eq (MulAut.conj g) x

lemma nontrivial_of_index_gt_one {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) (h : 1 < H.index) : Nontrivial G := by
  by_contra hnot
  rw [not_nontrivial_iff_subsingleton] at hnot
  have hm := H.card_mul_index
  have h1 : Nat.card G = 1 := Nat.card_unique
  have hpos : 0 < Nat.card H := Nat.card_pos
  rw [h1] at hm; nlinarith

lemma finset_filter_union_not {α : Type*} [DecidableEq α] (s : Finset α) (p : α → Prop) [DecidablePred p] :
    s.filter p ∪ s.filter (fun x => ¬ p x) = s := by
  ext x; simp only [Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro h; by_cases hp : p x <;> [exact Or.inl ⟨h, hp⟩; exact Or.inr ⟨h, hp⟩]

lemma zmod5_units_sq_range :
    ∀ u : (ZMod 5)ˣ, (∃ v : (ZMod 5)ˣ, v ^ 2 = u) ↔ u = 1 ∨ u = -1 := by decide

lemma zmod5_units_pow4 (u : (ZMod 5)ˣ) : u ^ 4 = 1 := by revert u; decide

lemma zmod5_units_card_pm1 : Nat.card ({1, -1} : Set (ZMod 5)ˣ) = 2 := by
  rw [Nat.card_eq_fintype_card]; decide

-- ============================================================================
-- Section 3B: Solvable Structure & Reduction Helpers
-- ============================================================================

section SolvableStructure

/-- Every finite abelian group of order divisible by a prime `r` has a subgroup of index `r`. -/
lemma exists_subgroup_index_prime_of_comm.{u} {A : Type u} [CommGroup A] [Finite A] {r : ℕ}
    (hr : r.Prime) (hdvd : r ∣ Nat.card A) : ∃ K : Subgroup A, K.index = r := by
  classical
  suffices h : ∀ n (B : Type u) [CommGroup B] [Finite B], Nat.card B = n → r ∣ n →
      ∃ K : Subgroup B, K.index = r from h (Nat.card A) A rfl hdvd
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro B _ _ hB hrn
    let : Fact r.Prime := ⟨hr⟩
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := B) r (hB.symm ▸ hrn)
    let X := Subgroup.zpowers x
    have hXcard : Nat.card X = r := by rw [Nat.card_zpowers, hx]
    have hXmul := X.card_mul_index
    rw [hXcard, hB] at hXmul
    by_cases hrq : r ∣ X.index
    · have hlt : X.index < n := by
        have : 1 < r := hr.one_lt
        have hpos : 0 < X.index := Nat.pos_of_ne_zero X.index_ne_zero_of_finite
        nlinarith
      obtain ⟨Kbar, hKbar⟩ := ih X.index hlt (B ⧸ X) rfl hrq
      refine ⟨Kbar.comap (QuotientGroup.mk' X), ?_⟩
      rw [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective X), hKbar]
    · let m := X.index
      let φ : B →* B := powMonoidHom m
      have huniq_syl (P Q : Sylow r B) : Q = P := by
        obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq B Q P
        have : Q.toSubgroup.Normal := inferInstance
        exact (Sylow.smul_eq_iff_mem_normalizer.mpr (by
          change g ∈ Subgroup.normalizer ((Q : Subgroup B) : Set B)
          rw [Subgroup.normalizer_eq_top_iff.mpr inferInstance]; trivial)).symm
      let P : Sylow r B := default
      have hPX : (P : Subgroup B) = X := by
        have hPcard : Nat.card (P : Subgroup B) = r := by
          rw [P.card_eq_multiplicity, hB, ← hXmul,
            Nat.factorization_mul hr.ne_zero X.index_ne_zero_of_finite]
          simp [hr.factorization_self, Nat.factorization_eq_zero_of_not_dvd hrq]
        have hXp : IsPGroup r X := IsPGroup.iff_card.mpr ⟨1, by simpa using hXcard⟩
        obtain ⟨Q, hXQ⟩ := hXp.exists_le_sylow
        have hXle : X ≤ (P : Subgroup B) := huniq_syl P Q ▸ hXQ
        exact (Subgroup.eq_of_le_of_card_ge hXle (by rw [hXcard, hPcard])).symm
      have hφ_le : φ.range ≤ X := by
        rintro _ ⟨b, rfl⟩
        have hord : (b ^ m) ^ r = 1 := by
          let : Fintype B := Fintype.ofFinite _
          rw [← pow_mul, mul_comm, hXmul, ← hB, Nat.card_eq_fintype_card]
          exact pow_card_eq_one
        have hzp : IsPGroup r (Subgroup.zpowers (b ^ m)) := by
          intro ⟨y, hy⟩
          obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
          exact ⟨1, Subtype.ext (by
            simp only [pow_one, Subgroup.coe_pow, Subgroup.coe_one]
            rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hord, one_zpow])⟩
        obtain ⟨Q, hQ⟩ := hzp.exists_le_sylow
        exact hPX ▸ (huniq_syl P Q ▸ hQ) (Subgroup.mem_zpowers _)
      have hxm : φ x ≠ 1 := fun h => hrq (hx ▸ orderOf_dvd_of_pow_eq_one h)
      have hrange : φ.range = X := by
        have hd : Nat.card φ.range ∣ r := hXcard ▸ Subgroup.card_dvd_of_le hφ_le
        rcases hr.eq_one_or_self_of_dvd _ hd with h1 | hr'
        · exact absurd (Subgroup.mem_bot.mp ((Subgroup.card_eq_one.mp h1) ▸ ⟨x, rfl⟩)) hxm
        · exact Subgroup.eq_of_le_of_card_ge hφ_le (by rw [hr', hXcard])
      refine ⟨φ.ker, ?_⟩
      have heq := QuotientGroup.quotientKerEquivRange φ
      change Nat.card (B ⧸ φ.ker) = r
      rw [Nat.card_congr heq.toEquiv, hrange, hXcard]

/-- Every nontrivial finite solvable group has a normal subgroup of prime index. -/
lemma exists_normal_prime_index_of_solvable {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G] [Nontrivial G] :
    ∃ (M : Subgroup G) (_ : M.Normal) (r : ℕ), r.Prime ∧ M.index = r := by
  have hlt : commutator G < ⊤ := Group.IsSolvable.commutator_lt_top_of_nontrivial G
  let A := G ⧸ commutator G
  let : CommGroup A := Abelianization.commGroup G
  have hA_ne1 : Nat.card A ≠ 1 := by
    intro h1
    have hidx : (commutator G).index = 1 := h1
    exact hlt.ne (Subgroup.index_eq_one.mp hidx)
  obtain ⟨r, hr, hdvd⟩ := Nat.exists_prime_and_dvd hA_ne1
  obtain ⟨K, hK⟩ := exists_subgroup_index_prime_of_comm (A := A) hr hdvd
  let M := K.comap (QuotientGroup.mk' (commutator G))
  have : K.Normal := inferInstance
  have : M.Normal := Subgroup.Normal.comap inferInstance _
  refine ⟨M, inferInstance, r, hr, ?_⟩
  rw [Subgroup.index_comap_of_surjective K (QuotientGroup.mk'_surjective _), hK]

/-- If `H` is minimally transitive in `G` and `M ⊴ G` has prime index `r`, then `H ≤ M`. -/
lemma le_normal_prime_index_of_min_trans {G : Type*} [Group G] [Finite G]
    {H M : Subgroup G} [M.Normal] {r : ℕ} (hr : r.Prime) (hM : M.index = r)
    (hmin : ∀ P : Subgroup G, (∀ g : G, ∃ x ∈ P, ∃ h ∈ H, x * h = g) → P = ⊤) :
    H ≤ M := by
  by_contra hnot
  have hne : M ⊔ H ≠ M := fun h => hnot (h ▸ le_sup_right)
  have hd : (M ⊔ H).index ∣ r := hM ▸ Subgroup.index_dvd_of_le le_sup_left
  rcases hr.eq_one_or_self_of_dvd _ hd with h1 | hr'
  · have htop : M ⊔ H = ⊤ := Subgroup.index_eq_one.mp h1
    have hMtop : M = ⊤ := hmin M (fun g => by
      have hg : g ∈ M ⊔ H := htop ▸ Subgroup.mem_top g
      exact Subgroup.mem_sup_of_normal_left.mp hg)
    rw [hMtop, Subgroup.index_top] at hM
    exact hr.ne_one hM.symm
  · exact hne (subgroup_eq_of_le_of_index_eq le_sup_left (hr'.trans hM.symm))

/-- Quotienting out a normal subgroup `N ≤ H` preserves the interval `[H, G]` and index `H.index`. -/
lemma normal_core_quotient_equiv {G : Type*} [Group G] [Finite G]
    (N H : Subgroup G) [N.Normal] (hNH : N ≤ H) :
    let π := QuotientGroup.mk' N
    (H.map π).index = H.index ∧
    Nat.card {K : Subgroup G // H ≤ K} = Nat.card {J : Subgroup (G ⧸ N) // H.map π ≤ J} := by
  intro π
  have hcomapH : (H.map π).comap π = H := by
    rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr hNH]
  constructor
  · rw [← Subgroup.index_comap_of_surjective (H.map π) (QuotientGroup.mk'_surjective N), hcomapH]
  · let e : {K : Subgroup G // H ≤ K} ≃ {J : Subgroup (G ⧸ N) // H.map π ≤ J} :=
      { toFun := fun K => ⟨K.val.map π, Subgroup.map_mono K.property⟩
        invFun := fun J => ⟨J.val.comap π, fun h hh => Subgroup.mem_comap.mpr (J.property (Subgroup.mem_map_of_mem π hh))⟩
        left_inv := fun K => Subtype.ext (by
          dsimp only; rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr (hNH.trans K.property)])
        right_inv := fun J => Subtype.ext
          (Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N) J.val) }
    exact Nat.card_congr e

/-- If `P` acts transitively on `G / H` (i.e. `P * H = G`), restricting `[H, G]` to `[H ∩ P, P]`
    is injective and preserves `H.index`. -/
lemma trans_restrict {G : Type*} [Group G] [Finite G] (P H : Subgroup G)
    (htrans : ∀ g : G, ∃ x ∈ P, ∃ h ∈ H, x * h = g) :
    (H.subgroupOf P).index = H.index ∧
    Nat.card {K : Subgroup G // H ≤ K} ≤ Nat.card {L : Subgroup P // H.subgroupOf P ≤ L} := by
  let φ : P ⧸ H.subgroupOf P → G ⧸ H :=
    Quotient.lift (fun x : P => ((x : G) : G ⧸ H)) (fun a b hab => by
      have hab' : a⁻¹ * b ∈ H.subgroupOf P := (QuotientGroup.leftRel_apply (s := H.subgroupOf P)).mp hab
      exact QuotientGroup.eq.mpr hab')
  have hbij : Function.Bijective φ := by
    constructor
    · intro q₁ q₂ hq
      obtain ⟨a, rfl⟩ := Quotient.exists_rep q₁
      obtain ⟨b, rfl⟩ := Quotient.exists_rep q₂
      have hq' : ((a : G) : G ⧸ H) = ((b : G) : G ⧸ H) := hq
      have hmem : (a : G)⁻¹ * (b : G) ∈ H := QuotientGroup.eq.mp hq'
      exact QuotientGroup.eq.mpr (show a⁻¹ * b ∈ H.subgroupOf P from hmem)
    · intro q
      obtain ⟨g, rfl⟩ := Quotient.exists_rep q
      obtain ⟨x, hxP, h, hhH, rfl⟩ := htrans g
      refine ⟨(⟨x, hxP⟩ : P), ?_⟩
      show ((x : G) : G ⧸ H) = ((x * h : G) : G ⧸ H)
      rw [QuotientGroup.eq, inv_mul_cancel_left]
      exact hhH
  constructor
  · exact Nat.card_congr (Equiv.ofBijective φ hbij)
  · let f : {K : Subgroup G // H ≤ K} → {L : Subgroup P // H.subgroupOf P ≤ L} :=
      fun K => ⟨K.val.subgroupOf P, Subgroup.subgroupOf_mono P K.property⟩
    have hf : Function.Injective f := by
      intro K₁ K₂ hK
      have hinf : K₁.val ⊓ P = K₂.val ⊓ P :=
        Subgroup.subgroupOf_inj.mp (congrArg Subtype.val hK)
      apply Subtype.ext; ext g
      obtain ⟨x, hxP, h, hhH, rfl⟩ := htrans g
      have h1 : x * h ∈ K₁.val ↔ x ∈ K₁.val ⊓ P :=
        ⟨fun hxh => ⟨by simpa using K₁.val.mul_mem hxh (K₁.val.inv_mem (K₁.property hhH)), hxP⟩,
         fun hxK => K₁.val.mul_mem hxK.1 (K₁.property hhH)⟩
      have h2 : x * h ∈ K₂.val ↔ x ∈ K₂.val ⊓ P :=
        ⟨fun hxh => ⟨by simpa using K₂.val.mul_mem hxh (K₂.val.inv_mem (K₂.property hhH)), hxP⟩,
         fun hxK => K₂.val.mul_mem hxK.1 (K₂.property hhH)⟩
      rw [h1, h2, hinf]
    exact Nat.card_le_card_of_injective f hf

/-- If `H ⊴ G`, then `Γ = G ⧸ H` satisfies `|Γ| = H.index` and `|[H, G]| = |Subgroup Γ|`. -/
lemma normal_subgroup_witness {G : Type} [Group G] [Finite G] (H : Subgroup G) [H.Normal] :
    ∃ (Γ : Type) (_ : Group Γ), Nat.card Γ = H.index ∧
      Nat.card {K : Subgroup G // H ≤ K} ≤ Nat.card (Subgroup Γ) := by
  let π := QuotientGroup.mk' H
  let e : {K : Subgroup G // H ≤ K} ≃ Subgroup (G ⧸ H) :=
    { toFun := fun K => K.val.map π
      invFun := fun J => ⟨J.comap π, fun h hh => Subgroup.mem_comap.mpr (by
        rw [show π h = (h : G ⧸ H) from rfl, (QuotientGroup.eq_one_iff h).mpr hh]; exact J.one_mem)⟩
      left_inv := fun K => Subtype.ext (by
        dsimp only; rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr K.property])
      right_inv := fun J => Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective H) J }
  exact ⟨G ⧸ H, inferInstance, rfl, (Nat.card_congr e).le⟩

/-- For `N ⊴ G` with `H ⊓ N = ⊥`, `(H.map (mk' N)).index * Nat.card N = H.index`. -/
lemma map_index_mul_card_of_disj {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (H : Subgroup G) (hHN : H ⊓ N = ⊥) :
    (H.map (QuotientGroup.mk' N)).index * Nat.card N = H.index := by
  let π := QuotientGroup.mk' N
  have hcomap : (H.map π).comap π = H ⊔ N := by
    rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk']
  have hidx : (H.map π).index = (H ⊔ N).index := by
    rw [← Subgroup.index_comap_of_surjective (H.map π) (QuotientGroup.mk'_surjective N), hcomap]
  have hcard_sup : Nat.card (H ⊔ N : Subgroup G) = Nat.card H * Nat.card N := by
    let f : H →* (H ⊔ N : Subgroup G) ⧸ N.subgroupOf (H ⊔ N) :=
      (QuotientGroup.mk' (N.subgroupOf (H ⊔ N))).comp (Subgroup.inclusion le_sup_left)
    have hbij : Function.Bijective f := by
      constructor
      · rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
        intro ⟨h, hh⟩ hfh
        have hN' : (⟨h, (le_sup_left : H ≤ H ⊔ N) hh⟩ : (H ⊔ N : Subgroup G)) ∈ N.subgroupOf (H ⊔ N) :=
          (QuotientGroup.eq_one_iff _).mp hfh
        exact Subgroup.mem_bot.mpr (Subtype.ext (Subgroup.mem_bot.mp (hHN ▸ ⟨hh, hN'⟩)))
      · intro q
        obtain ⟨⟨x, hx⟩, rfl⟩ := Quotient.exists_rep q
        obtain ⟨h, hh, n, hn, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hx
        refine ⟨⟨h, hh⟩, ?_⟩
        have hHle : H ≤ H ⊔ N := le_sup_left
        show ((⟨h, hHle hh⟩ : (H ⊔ N : Subgroup G)) :
          (H ⊔ N : Subgroup G) ⧸ N.subgroupOf (H ⊔ N)) =
          ((⟨h * n, hx⟩ : (H ⊔ N : Subgroup G)) : (H ⊔ N : Subgroup G) ⧸ N.subgroupOf (H ⊔ N))
        rw [QuotientGroup.eq]
        change h⁻¹ * (h * n) ∈ N
        rw [inv_mul_cancel_left]; exact hn
    have h1 := Subgroup.card_mul_index (N.subgroupOf (H ⊔ N))
    have hN_card : Nat.card (N.subgroupOf (H ⊔ N)) = Nat.card N :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe (le_sup_right : N ≤ H ⊔ N)).toEquiv
    have h2 : (N.subgroupOf (H ⊔ N)).index = Nat.card H :=
      (Nat.card_congr (Equiv.ofBijective f hbij)).symm
    rw [hN_card, h2, mul_comm] at h1
    exact h1.symm
  have h1 := H.card_mul_index
  have h2 := (H ⊔ N).card_mul_index
  rw [hcard_sup, ← hidx] at h2
  have hHpos : 0 < Nat.card H := Nat.card_pos
  have hmul : Nat.card H * ((H.map π).index * Nat.card N) = Nat.card H * H.index := by
    calc Nat.card H * ((H.map π).index * Nat.card N)
        = Nat.card H * Nat.card N * (H.map π).index := by ring
      _ = Nat.card G := h2
      _ = Nat.card H * H.index := h1.symm
  exact Nat.eq_of_mul_eq_mul_left hHpos hmul

/-- Any subgroup of index 2 is normal. -/
lemma normal_of_index_two {G : Type*} [Group G] [Finite G] (H : Subgroup G) (hH : H.index = 2) :
    H.Normal :=
  Subgroup.normal_of_index_eq_two hH

/-- If `U₁, U₂ ≤ M` both contain `H`, both have prime index `p` in `M`, `U₁.Normal`,
    and `¬ p ^ 2 ∣ H.index`, then `U₁ = U₂`. -/
lemma eq_of_normal_prime_index_not_sq {M : Type*} [Group M] [Finite M]
    {H U₁ U₂ : Subgroup M} (hH1 : H ≤ U₁) (hH2 : H ≤ U₂)
    {p : ℕ} (hp : p.Prime) [U₁.Normal] (h1 : U₁.index = p) (h2 : U₂.index = p)
    (hnsq : ¬ p ^ 2 ∣ H.index) : U₁ = U₂ := by
  by_contra hne
  have hnotle : ¬ U₂ ≤ U₁ := fun hle => hne (subgroup_eq_of_le_of_index_eq hle (h1.trans h2.symm))
  have hd : U₁.relIndex U₂ ∣ p := h1 ▸ Subgroup.relIndex_dvd_index_of_normal U₁ U₂
  rcases hp.eq_one_or_self_of_dvd _ hd with ho | hp'
  · exact hnotle (Subgroup.relIndex_eq_one.mp ho)
  · have hinf_idx : (U₁ ⊓ U₂).index = p ^ 2 := by
      have hmul := Subgroup.relIndex_mul_index (inf_le_right : U₁ ⊓ U₂ ≤ U₂)
      rw [Subgroup.inf_relIndex_right, hp', h2] at hmul
      rw [pow_two]; exact hmul.symm
    exact hnsq (hinf_idx ▸ Subgroup.index_dvd_of_le (le_inf hH1 hH2))

/-- For `M ⊴ G` of prime index `r` and `U ≤ M` of prime index `p` in `M` with `¬ U.subgroupOf M Normal`,
    `N_M(U) = U` and hence the outward fiber over `U` has size `≤ 1`. -/
lemma fiber_le_one_of_prime_index_not_normal {G : Type*} [Group G] [Finite G]
    (M : Subgroup G) [M.Normal] {r : ℕ} (hr : r.Prime) (hM : M.index = r)
    (U : Subgroup G) (hUM : U ≤ M) {p : ℕ} (hp : p.Prime) (hUp : (U.subgroupOf M).index = p)
    (hnot : ¬ (U.subgroupOf M).Normal) :
    Nat.card {K : Subgroup G // K ⊓ M = U ∧ ¬ K ≤ M} ≤ 1 := by
  have hle := normal_prime_index_fiber_le_normalizer M hr hM U hUM
  have hNM : U.relIndex (Subgroup.normalizer (U : Set G) ⊓ M) = 1 := by
    let N := Subgroup.normalizer (U : Set G) ⊓ M
    have hUN : U ≤ N := le_inf Subgroup.le_normalizer hUM
    have hNM' : N ≤ M := inf_le_right
    have hmul : U.relIndex N * N.relIndex M = U.relIndex M := Subgroup.relIndex_mul_relIndex _ _ _ hUN hNM'
    have hUM_eq : U.relIndex M = p := hUp
    rw [hUM_eq] at hmul
    have hd : U.relIndex N ∣ p := ⟨N.relIndex M, hmul.symm⟩
    rcases hp.eq_one_or_self_of_dvd _ hd with h1 | hp'
    · exact h1
    · exfalso; apply hnot
      have hN_idx : (N.subgroupOf M).index = 1 := by
        have hpos : 0 < p := hp.pos
        rw [hp'] at hmul
        change p * (N.subgroupOf M).index = p at hmul
        exact Nat.eq_of_mul_eq_mul_left hpos (by simpa using hmul)
      have hN_eq : N = M := by
        have := Subgroup.index_eq_one.mp hN_idx
        have hinf := Subgroup.subgroupOf_inj.mp (this.trans (Subgroup.subgroupOf_self M).symm)
        rw [inf_eq_left.mpr hNM', inf_idem] at hinf; exact hinf
      constructor
      intro ⟨n, hn⟩ hnU ⟨m, hm⟩
      have hmN : m ∈ Subgroup.normalizer (U : Set G) := (hN_eq ▸ hm).1
      exact (Subgroup.mem_normalizer_iff.mp hmN n).mp hnU
  exact hle.trans hNM.le

/-- Helper: bijection between `[H, M]` and `[H.subgroupOf M, M]`. -/
def intervalSubgroupOfEquiv {G : Type*} [Group G] (M H : Subgroup G) (hHM : H ≤ M) :
    {U : Subgroup G // H ≤ U ∧ U ≤ M} ≃ {U : Subgroup M // H.subgroupOf M ≤ U} where
  toFun := fun U => ⟨U.val.subgroupOf M, Subgroup.subgroupOf_mono M U.property.1⟩
  invFun := fun U => ⟨U.val.map M.subtype,
    fun h hh => ⟨⟨h, hHM hh⟩, U.property hh, rfl⟩,
    fun _ ⟨x, _, hx⟩ => hx ▸ x.property⟩
  left_inv := fun U => Subtype.ext (by
    ext g; simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, Subgroup.coe_subtype]
    exact ⟨fun ⟨x, hx, hxg⟩ => hxg ▸ hx, fun hg => ⟨⟨g, U.property.2 hg⟩, hg, rfl⟩⟩)
  right_inv := fun U => Subtype.ext (by
    ext ⟨g, hg⟩; simp only [Subgroup.mem_subgroupOf, Subgroup.mem_map, Subgroup.coe_subtype]
    exact ⟨fun ⟨⟨a, _⟩, ha, hax⟩ => by dsimp only at hax; subst hax; exact ha,
      fun hgU => ⟨⟨g, hg⟩, hgU, rfl⟩⟩)

lemma relIndex_eq_index_subgroupOf {G : Type*} [Group G] (U M : Subgroup G) :
    U.relIndex M = (U.subgroupOf M).index := rfl

end SolvableStructure

-- ============================================================================
-- Section 4: Quotient Partition & Normal Prime-Order Layer for m = 2^a * q
-- ============================================================================

section NormalPrimeLayer2Pow

/-- Partition `[H, G]` by image under `QuotientGroup.mk' N` and whether `N ≤ K`. -/
lemma card_interval_by_quotient {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (H : Subgroup G)
    [Fintype {J : Subgroup (G ⧸ N) // H.map (QuotientGroup.mk' N) ≤ J}] :
    let π := QuotientGroup.mk' N
    Nat.card {K : Subgroup G // H ≤ K} =
      ∑ J : {J : Subgroup (G ⧸ N) // H.map π ≤ J},
        (Nat.card {K : Subgroup G // H ≤ K ∧ K.map π = J.val ∧ N ≤ K} +
         Nat.card {K : Subgroup G // H ≤ K ∧ K.map π = J.val ∧ ¬ N ≤ K}) := by
  classical
  intro π
  let α := (J : {J : Subgroup (G ⧸ N) // H.map π ≤ J}) ×
    ({K : Subgroup G // H ≤ K ∧ K.map π = J.val ∧ N ≤ K} ⊕
     {K : Subgroup G // H ≤ K ∧ K.map π = J.val ∧ ¬ N ≤ K})
  let : ∀ J : {J : Subgroup (G ⧸ N) // H.map π ≤ J},
      Fintype {K : Subgroup G // H ≤ K ∧ K.map π = J.val ∧ N ≤ K} := fun _ => Fintype.ofFinite _
  let : ∀ J : {J : Subgroup (G ⧸ N) // H.map π ≤ J},
      Fintype {K : Subgroup G // H ≤ K ∧ K.map π = J.val ∧ ¬ N ≤ K} := fun _ => Fintype.ofFinite _
  let e : {K : Subgroup G // H ≤ K} ≃ α :=
    { toFun := fun K =>
        if h : N ≤ K.val then
          ⟨⟨K.val.map π, Subgroup.map_mono K.property⟩, Sum.inl ⟨K.val, K.property, rfl, h⟩⟩
        else
          ⟨⟨K.val.map π, Subgroup.map_mono K.property⟩, Sum.inr ⟨K.val, K.property, rfl, h⟩⟩
      invFun := fun ⟨_, s⟩ =>
        match s with
        | Sum.inl K => ⟨K.val, K.property.1⟩
        | Sum.inr K => ⟨K.val, K.property.1⟩
      left_inv := fun K => by by_cases h : N ≤ K.val <;> simp [h]
      right_inv := fun ⟨J, s⟩ => by
        rcases J with ⟨J, hJ⟩
        rcases s with ⟨K, hHK, hmap, hN⟩ | ⟨K, hHK, hmap, hN⟩
        · dsimp only at hmap; subst hmap; simp [hN]
        · dsimp only at hmap; subst hmap; simp [hN] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Fintype.card_sum, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]

lemma sum_index_interval_2 {M : Type} [Group M] [Finite M] (H : Subgroup M) (hH : H.index = 2)
    [Fintype {U : Subgroup M // H ≤ U}] :
    (∑ U : {U : Subgroup M // H ≤ U}, U.val.index) ≤ 3 := by
  classical
  have hne : H ≠ ⊤ := fun h => by rw [h, Subgroup.index_top] at hH; omega
  have hle : ∀ U : {U : Subgroup M // H ≤ U}, U.val = ⊤ ∨ U.val = H := fun U => by
    have hd : U.val.index ∣ 2 := hH ▸ Subgroup.index_dvd_of_le U.property
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h2
    · exact Or.inl (Subgroup.index_eq_one.mp h1)
    · exact Or.inr (subgroup_eq_of_le_of_index_eq U.property (h2.trans hH.symm))
  have huniv : (Finset.univ : Finset {U : Subgroup M // H ≤ U}) = {⟨⊤, le_top⟩, ⟨H, le_rfl⟩} := by
    ext U; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases hle U with h | h
    · left; exact Subtype.ext h
    · right; exact Subtype.ext h
  rw [huniv, Finset.sum_pair (fun h => hne (congrArg Subtype.val h).symm)]
  simp [Subgroup.index_top, hH]

lemma sum_index_interval_4 {M : Type} [Group M] [Finite M] (H : Subgroup M) (hH : H.index = 4)
    [Fintype {U : Subgroup M // H ≤ U}] :
    (∑ U : {U : Subgroup M // H ≤ U}, U.val.index) ≤ 11 := by
  classical
  have hdvd (U : {U : Subgroup M // H ≤ U}) :
      U.val.index = 1 ∨ U.val.index = 2 ∨ U.val.index = 4 := by
    obtain ⟨k, hk, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
      (show U.val.index ∣ 2 ^ 2 by rw [show 2 ^ 2 = 4 by norm_num, ← hH]; exact Subgroup.index_dvd_of_le U.property)
    interval_cases k <;> simp_all
  have h1 : (Finset.univ.filter (fun U : {U : Subgroup M // H ≤ U} => U.val.index = 1)).card ≤ 1 :=
    Finset.card_le_one.mpr fun a ha b hb =>
      Subtype.ext ((Subgroup.index_eq_one.mp (Finset.mem_filter.mp ha).2).trans
        (Subgroup.index_eq_one.mp (Finset.mem_filter.mp hb).2).symm)
  have h4 : (Finset.univ.filter (fun U : {U : Subgroup M // H ≤ U} => U.val.index = 4)).card ≤ 1 :=
    Finset.card_le_one.mpr fun a ha b hb =>
      Subtype.ext ((subgroup_eq_of_le_of_index_eq a.property ((Finset.mem_filter.mp ha).2.trans hH.symm)).trans
        (subgroup_eq_of_le_of_index_eq b.property ((Finset.mem_filter.mp hb).2.trans hH.symm)).symm)
  have h2 : (Finset.univ.filter (fun U : {U : Subgroup M // H ≤ U} => U.val.index = 2)).card ≤ 3 := by
    let e : {U : {U : Subgroup M // H ≤ U} // U.val.index = 2} ≃
        {U : Subgroup M // H ≤ U ∧ U.index = 2} :=
      { toFun := fun x => ⟨x.val.val, x.val.property, x.property⟩
        invFun := fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr e]
    exact (card_interval_p2 H Nat.prime_two (by rw [hH]; norm_num)).1
  have hsum : (∑ U : {U : Subgroup M // H ≤ U}, U.val.index) =
      (∑ U ∈ Finset.univ.filter (fun U : {U : Subgroup M // H ≤ U} => U.val.index = 1), U.val.index) +
      (∑ U ∈ Finset.univ.filter (fun U : {U : Subgroup M // H ≤ U} => U.val.index = 2), U.val.index) +
      (∑ U ∈ Finset.univ.filter (fun U : {U : Subgroup M // H ≤ U} => U.val.index = 4), U.val.index) := by
    have h12 : Disjoint (Finset.univ.filter (fun U : {U : Subgroup M // H ≤ U} => U.val.index = 1))
        (Finset.univ.filter (fun U : {U : Subgroup M // H ≤ U} => U.val.index = 2)) :=
      Finset.disjoint_filter.mpr fun _ _ h1' h2' => by omega
    have h124 : Disjoint ((Finset.univ.filter (fun U : {U : Subgroup M // H ≤ U} => U.val.index = 1)) ∪
        (Finset.univ.filter (fun U : {U : Subgroup M // H ≤ U} => U.val.index = 2)))
        (Finset.univ.filter (fun U : {U : Subgroup M // H ≤ U} => U.val.index = 4)) := by
      rw [Finset.disjoint_left]; intro U hU hU4
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hU hU4; omega
    have hunion : (Finset.univ.filter (fun U : {U : Subgroup M // H ≤ U} => U.val.index = 1)) ∪
        (Finset.univ.filter (fun U : {U : Subgroup M // H ≤ U} => U.val.index = 2)) ∪
        (Finset.univ.filter (fun U : {U : Subgroup M // H ≤ U} => U.val.index = 4)) = Finset.univ := by
      ext U; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases hdvd U with h | h | h <;> simp [h]
    conv_lhs => rw [← hunion]
    rw [Finset.sum_union h124, Finset.sum_union h12]
  rw [hsum]
  have s1 : (∑ U ∈ Finset.univ.filter (fun U : {U : Subgroup M // H ≤ U} => U.val.index = 1), U.val.index) ≤ 1 := by
    rw [Finset.sum_congr rfl (fun U hU => (Finset.mem_filter.mp hU).2), Finset.sum_const, smul_eq_mul]; omega
  have s2 : (∑ U ∈ Finset.univ.filter (fun U : {U : Subgroup M // H ≤ U} => U.val.index = 2), U.val.index) ≤ 6 := by
    rw [Finset.sum_congr rfl (fun U hU => (Finset.mem_filter.mp hU).2), Finset.sum_const, smul_eq_mul]; omega
  have s4 : (∑ U ∈ Finset.univ.filter (fun U : {U : Subgroup M // H ≤ U} => U.val.index = 4), U.val.index) ≤ 4 := by
    rw [Finset.sum_congr rfl (fun U hU => (Finset.mem_filter.mp hU).2), Finset.sum_const, smul_eq_mul]; omega
  omega

lemma sum_index_interval_8 {M : Type} [Group M] [Finite M] (H : Subgroup M) (hH : H.index = 8)
    [Fintype {U : Subgroup M // H ≤ U}] :
    (∑ U : {U : Subgroup M // H ≤ U}, U.val.index) ≤ 51 := by
  classical
  have hdvd (U : {U : Subgroup M // H ≤ U}) :
      U.val.index = 1 ∨ U.val.index = 2 ∨ U.val.index = 4 ∨ U.val.index = 8 := by
    obtain ⟨k, hk, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
      (show U.val.index ∣ 2 ^ 3 by rw [show 2 ^ 3 = 8 by norm_num, ← hH]; exact Subgroup.index_dvd_of_le U.property)
    interval_cases k <;> simp_all
  have h1 : (Finset.univ.filter (fun U : {U : Subgroup M // H ≤ U} => U.val.index = 1)).card ≤ 1 :=
    Finset.card_le_one.mpr fun a ha b hb =>
      Subtype.ext ((Subgroup.index_eq_one.mp (Finset.mem_filter.mp ha).2).trans
        (Subgroup.index_eq_one.mp (Finset.mem_filter.mp hb).2).symm)
  have h8 : (Finset.univ.filter (fun U : {U : Subgroup M // H ≤ U} => U.val.index = 8)).card ≤ 1 :=
    Finset.card_le_one.mpr fun a ha b hb =>
      Subtype.ext ((subgroup_eq_of_le_of_index_eq a.property ((Finset.mem_filter.mp ha).2.trans hH.symm)).trans
        (subgroup_eq_of_le_of_index_eq b.property ((Finset.mem_filter.mp hb).2.trans hH.symm)).symm)
  have h2 : (Finset.univ.filter (fun U : {U : Subgroup M // H ≤ U} => U.val.index = 2)).card ≤ 7 := by
    let e : {U : {U : Subgroup M // H ≤ U} // U.val.index = 2} ≃
        {U : Subgroup M // H ≤ U ∧ U.index = 2} :=
      { toFun := fun x => ⟨x.val.val, x.val.property, x.property⟩
        invFun := fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr e]
    exact (card_interval_8 H hH).1
  have h4 : (Finset.univ.filter (fun U : {U : Subgroup M // H ≤ U} => U.val.index = 4)).card ≤ 7 := by
    let e : {U : {U : Subgroup M // H ≤ U} // U.val.index = 4} ≃
        {U : Subgroup M // H ≤ U ∧ U.index = 4} :=
      { toFun := fun x => ⟨x.val.val, x.val.property, x.property⟩
        invFun := fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr e]
    exact (card_interval_8 H hH).2.1
  have hsum : (∑ U : {U : Subgroup M // H ≤ U}, U.val.index) =
      (∑ U ∈ Finset.univ.filter (fun U : {U : Subgroup M // H ≤ U} => U.val.index = 1), U.val.index) +
      (∑ U ∈ Finset.univ.filter (fun U : {U : Subgroup M // H ≤ U} => U.val.index = 2), U.val.index) +
      (∑ U ∈ Finset.univ.filter (fun U : {U : Subgroup M // H ≤ U} => U.val.index = 4), U.val.index) +
      (∑ U ∈ Finset.univ.filter (fun U : {U : Subgroup M // H ≤ U} => U.val.index = 8), U.val.index) := by
    have hunion : (Finset.univ.filter (fun U : {U : Subgroup M // H ≤ U} => U.val.index = 1)) ∪
        (Finset.univ.filter (fun U : {U : Subgroup M // H ≤ U} => U.val.index = 2)) ∪
        (Finset.univ.filter (fun U : {U : Subgroup M // H ≤ U} => U.val.index = 4)) ∪
        (Finset.univ.filter (fun U : {U : Subgroup M // H ≤ U} => U.val.index = 8)) = Finset.univ := by
      ext U; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases hdvd U with h | h | h | h <;> simp [h]
    have d1 : Disjoint (Finset.univ.filter (fun U : {U : Subgroup M // H ≤ U} => U.val.index = 1))
        (Finset.univ.filter (fun U : {U : Subgroup M // H ≤ U} => U.val.index = 2)) :=
      Finset.disjoint_filter.mpr fun _ _ h1' h2' => by omega
    have d2 : Disjoint ((Finset.univ.filter (fun U : {U : Subgroup M // H ≤ U} => U.val.index = 1)) ∪
        (Finset.univ.filter (fun U : {U : Subgroup M // H ≤ U} => U.val.index = 2)))
        (Finset.univ.filter (fun U : {U : Subgroup M // H ≤ U} => U.val.index = 4)) := by
      rw [Finset.disjoint_left]; intro U hU hU4
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hU hU4; omega
    have d3 : Disjoint ((Finset.univ.filter (fun U : {U : Subgroup M // H ≤ U} => U.val.index = 1)) ∪
        (Finset.univ.filter (fun U : {U : Subgroup M // H ≤ U} => U.val.index = 2)) ∪
        (Finset.univ.filter (fun U : {U : Subgroup M // H ≤ U} => U.val.index = 4)))
        (Finset.univ.filter (fun U : {U : Subgroup M // H ≤ U} => U.val.index = 8)) := by
      rw [Finset.disjoint_left]; intro U hU hU8
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hU hU8; omega
    conv_lhs => rw [← hunion]
    rw [Finset.sum_union d3, Finset.sum_union d2, Finset.sum_union d1]
  rw [hsum]
  have s1 : (∑ U ∈ Finset.univ.filter (fun U : {U : Subgroup M // H ≤ U} => U.val.index = 1), U.val.index) ≤ 1 := by
    rw [Finset.sum_congr rfl (fun U hU => (Finset.mem_filter.mp hU).2), Finset.sum_const, smul_eq_mul]; omega
  have s2 : (∑ U ∈ Finset.univ.filter (fun U : {U : Subgroup M // H ≤ U} => U.val.index = 2), U.val.index) ≤ 14 := by
    rw [Finset.sum_congr rfl (fun U hU => (Finset.mem_filter.mp hU).2), Finset.sum_const, smul_eq_mul]; omega
  have s4 : (∑ U ∈ Finset.univ.filter (fun U : {U : Subgroup M // H ≤ U} => U.val.index = 4), U.val.index) ≤ 28 := by
    rw [Finset.sum_congr rfl (fun U hU => (Finset.mem_filter.mp hU).2), Finset.sum_const, smul_eq_mul]; omega
  have s8 : (∑ U ∈ Finset.univ.filter (fun U : {U : Subgroup M // H ≤ U} => U.val.index = 8), U.val.index) ≤ 8 := by
    rw [Finset.sum_congr rfl (fun U hU => (Finset.mem_filter.mp hU).2), Finset.sum_const, smul_eq_mul]; omega
  omega

/-- For prime-order `Q ⊴ G`, `Q ≤ C_G(Q)`. -/
lemma le_centralizer_of_prime_card {G : Type*} [Group G] [Finite G]
    (Q : Subgroup G) {q : ℕ} (hq : q.Prime) (hQ : Nat.card Q = q) :
    Q ≤ Subgroup.centralizer (Q : Set G) := by
  obtain ⟨⟨eQ⟩, _⟩ := mulEquiv_zmod_and_card_mulAut_of_prime hq hQ
  intro a ha b hb
  have hcomm : (⟨b, hb⟩ : Q) * ⟨a, ha⟩ = ⟨a, ha⟩ * ⟨b, hb⟩ :=
    eQ.injective (by rw [map_mul, map_mul, mul_comm])
  exact congrArg Subtype.val hcomm

/-- Core bound for `Q ⊴ G` of prime order `q` with `H ⊓ Q = ⊥` and `q ∤ (H.map π).index`:
    - If `C_G(Q) = ⊤ ∨ ¬ H ≤ C_G(Q)`, `|[H, G]| ≤ 2 * |[H̄, G ⧸ Q]|`.
    - Always, letting `C := C_G(Q)` and `C̄ := C.map π`,
      `|[H, G]| ≤ 2 * #{J ∈ [H̄, G/Q] | J ≤ C̄} + (1 + q) * #{J ∈ [H̄, G/Q] | ¬ J ≤ C̄}`. -/
lemma normal_prime_order_coprime_bounds {G : Type*} [Group G] [Finite G]
    (Q : Subgroup G) [Q.Normal] {q : ℕ} (hq : q.Prime) (hQ : Nat.card Q = q)
    (H : Subgroup G) (hHQ : H ⊓ Q = ⊥)
    (hcop : ¬ q ∣ (H.map (QuotientGroup.mk' Q)).index) :
    let π := QuotientGroup.mk' Q
    let Hbar := H.map π
    let C := Subgroup.centralizer (Q : Set G)
    let Cbar := C.map π
    (C = ⊤ ∨ ¬ H ≤ C →
      Nat.card {K : Subgroup G // H ≤ K} ≤ 2 * Nat.card {J : Subgroup (G ⧸ Q) // Hbar ≤ J}) ∧
    Nat.card {K : Subgroup G // H ≤ K} ≤
      2 * Nat.card {J : Subgroup (G ⧸ Q) // Hbar ≤ J ∧ J ≤ Cbar} +
      (1 + q) * Nat.card {J : Subgroup (G ⧸ Q) // Hbar ≤ J ∧ ¬ J ≤ Cbar} := by
  classical
  intro π Hbar C Cbar
  let : Fintype {J : Subgroup (G ⧸ Q) // Hbar ≤ J} := Fintype.ofFinite _
  have hQleC : Q ≤ C := le_centralizer_of_prime_card Q hq hQ
  have hCbar_comap : Cbar.comap π = C := by
    rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr hQleC]
  have hleC_iff (J : Subgroup (G ⧸ Q)) : J.comap π ≤ C ↔ J ≤ Cbar := by
    constructor
    · intro h
      have h1 := Subgroup.map_mono (f := π) h
      rwa [Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective Q) J] at h1
    · intro h; exact hCbar_comap ▸ Subgroup.comap_mono h
  have hfac0 (J : {J : Subgroup (G ⧸ Q) // Hbar ≤ J}) :
      (Hbar.relIndex J.val).factorization q = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    have hdiv : Hbar.relIndex J.val ∣ Hbar.index := by
      have hmul := Subgroup.relIndex_mul_index J.property
      exact ⟨J.val.index, hmul.symm⟩
    exact hcop (hd.trans hdiv)
  have hfib (J : {J : Subgroup (G ⧸ Q) // Hbar ≤ J}) :
      Nat.card {K : Subgroup G // H ≤ K ∧ K.map π = J.val ∧ Q ≤ K} +
      Nat.card {K : Subgroup G // H ≤ K ∧ K.map π = J.val ∧ ¬ Q ≤ K} ≤
        1 + (if J.val ≤ Cbar ∨ ¬ H ≤ C then 1 else q) := by
    obtain ⟨h1, h2⟩ := prime_order_normal_layer_fiber_bound Q hq hQ H hHQ J.val J.property
    rw [hfac0 J, pow_zero, mul_one, hleC_iff J.val] at h2
    dsimp only [π, Hbar, C, Cbar] at h1 h2 ⊢; omega
  constructor
  · intro htriv
    rw [card_interval_by_quotient Q H]
    calc (∑ J : {J : Subgroup (G ⧸ Q) // Hbar ≤ J}, _)
        ≤ ∑ _J : {J : Subgroup (G ⧸ Q) // Hbar ≤ J}, 2 := by
          refine Finset.sum_le_sum fun J _ => ?_
          have h := hfib J
          have hc : J.val ≤ Cbar ∨ ¬ H ≤ C := by
            rcases htriv with htop | hnot
            · left; rw [← hleC_iff, htop]; exact le_top
            · exact Or.inr hnot
          rw [if_pos hc] at h; omega
      _ = 2 * Nat.card {J : Subgroup (G ⧸ Q) // Hbar ≤ J} := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm, ← Nat.card_eq_fintype_card]
  · rw [card_interval_by_quotient Q H]
    let S1 := Finset.univ.filter (fun J : {J : Subgroup (G ⧸ Q) // Hbar ≤ J} => J.val ≤ Cbar)
    let S2 := Finset.univ.filter (fun J : {J : Subgroup (G ⧸ Q) // Hbar ≤ J} => ¬ J.val ≤ Cbar)
    have hdisj : Disjoint S1 S2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hunion : S1 ∪ S2 = Finset.univ := by
      ext J; simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact em _
    rw [← hunion, Finset.sum_union hdisj]
    let fsum (J : {J : Subgroup (G ⧸ Q) // Hbar ≤ J}) : ℕ :=
      Nat.card {K : Subgroup G // H ≤ K ∧ K.map π = J.val ∧ Q ≤ K} +
      Nat.card {K : Subgroup G // H ≤ K ∧ K.map π = J.val ∧ ¬ Q ≤ K}
    change (∑ J ∈ S1, fsum J) + (∑ J ∈ S2, fsum J) ≤ _
    have hsum1 : (∑ J ∈ S1, fsum J) ≤ 2 * Nat.card {J : Subgroup (G ⧸ Q) // Hbar ≤ J ∧ J ≤ Cbar} := by
      have hle : (∑ J ∈ S1, fsum J) ≤ ∑ _J ∈ S1, 2 := Finset.sum_le_sum fun J hJ => by
        have h := hfib J; rw [if_pos (Or.inl (Finset.mem_filter.mp hJ).2)] at h; exact h
      rw [Finset.sum_const, smul_eq_mul, mul_comm] at hle
      let e1 : {J : {J : Subgroup (G ⧸ Q) // Hbar ≤ J} // J.val ≤ Cbar} ≃
          {J : Subgroup (G ⧸ Q) // Hbar ≤ J ∧ J ≤ Cbar} :=
        { toFun := fun x => ⟨x.val.val, x.val.property, x.property⟩
          invFun := fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      have hc1 : S1.card = Nat.card {J : Subgroup (G ⧸ Q) // Hbar ≤ J ∧ J ≤ Cbar} := by
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr e1]
      exact hc1 ▸ hle
    have hsum2 : (∑ J ∈ S2, fsum J) ≤ (1 + q) * Nat.card {J : Subgroup (G ⧸ Q) // Hbar ≤ J ∧ ¬ J ≤ Cbar} := by
      have hle : (∑ J ∈ S2, fsum J) ≤ ∑ _J ∈ S2, (1 + q) := Finset.sum_le_sum fun J _ => by
        have h := hfib J
        dsimp only [fsum]
        split_ifs at h
        · have := hq.one_lt; omega
        · exact h
      rw [Finset.sum_const, smul_eq_mul, mul_comm] at hle
      let e2 : {J : {J : Subgroup (G ⧸ Q) // Hbar ≤ J} // ¬ J.val ≤ Cbar} ≃
          {J : Subgroup (G ⧸ Q) // Hbar ≤ J ∧ ¬ J ≤ Cbar} :=
        { toFun := fun x => ⟨x.val.val, x.val.property, x.property⟩
          invFun := fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      have hc2 : S2.card = Nat.card {J : Subgroup (G ⧸ Q) // Hbar ≤ J ∧ ¬ J ≤ Cbar} := by
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr e2]
      exact hc2 ▸ hle
    exact Nat.add_le_add hsum1 hsum2

/-- Helper: when `M ⊴ G` has index `2` and `H ≤ M`, the number of `K ∈ [H, G]` with `¬ K ≤ M`
    is at most `∑_{U ∈ [H.subgroupOf M, M]} U.index`. -/
lemma card_out_of_index_two_le_sum {G : Type} [Group G] [Finite G]
    (M H : Subgroup G) [M.Normal] (hM : M.index = 2) (hHM : H ≤ M)
    [Fintype {U : Subgroup M // H.subgroupOf M ≤ U}] :
    Nat.card {K : Subgroup G // H ≤ K ∧ ¬ K ≤ M} ≤
      ∑ U : {U : Subgroup M // H.subgroupOf M ≤ U}, U.val.index := by
  classical
  let : Fintype {U : Subgroup G // H ≤ U ∧ U ≤ M} := Fintype.ofFinite _
  let α := (U : {U : Subgroup G // H ≤ U ∧ U ≤ M}) ×
    {K : Subgroup G // K ⊓ M = U.val ∧ ¬ K ≤ M}
  let : ∀ U : {U : Subgroup G // H ≤ U ∧ U ≤ M},
      Fintype {K : Subgroup G // K ⊓ M = U.val ∧ ¬ K ≤ M} := fun _ => Fintype.ofFinite _
  let e : {K : Subgroup G // H ≤ K ∧ ¬ K ≤ M} ≃ α :=
    { toFun := fun K => ⟨⟨K.val ⊓ M, le_inf K.property.1 hHM, inf_le_right⟩, ⟨K.val, rfl, K.property.2⟩⟩
      invFun := fun ⟨U, K⟩ => ⟨K.val, U.property.1.trans (K.property.1.symm.trans_le inf_le_left), K.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨U, hU⟩, ⟨K, hinf, hnot⟩⟩ => by dsimp only at hinf; subst hinf; rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  have h1 : (∑ U : {U : Subgroup G // H ≤ U ∧ U ≤ M},
      Fintype.card {K : Subgroup G // K ⊓ M = U.val ∧ ¬ K ≤ M}) ≤
      ∑ U : {U : Subgroup G // H ≤ U ∧ U ≤ M}, (U.val.subgroupOf M).index := by
    refine Finset.sum_le_sum fun U _ => ?_
    rw [← Nat.card_eq_fintype_card]
    have hf := normal_prime_index_fiber_le_normalizer M Nat.prime_two hM U.val U.property.2
    have hle : U.val.relIndex (Subgroup.normalizer (U.val : Set G) ⊓ M) ≤ U.val.relIndex M := by
      have hmul := Subgroup.relIndex_mul_relIndex U.val (Subgroup.normalizer (U.val : Set G) ⊓ M) M
        (le_inf Subgroup.le_normalizer U.property.2) inf_le_right
      have hpos : 0 < (Subgroup.normalizer (U.val : Set G) ⊓ M).relIndex M :=
        Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
      calc U.val.relIndex (Subgroup.normalizer (U.val : Set G) ⊓ M)
          ≤ U.val.relIndex (Subgroup.normalizer (U.val : Set G) ⊓ M) *
              (Subgroup.normalizer (U.val : Set G) ⊓ M).relIndex M := Nat.le_mul_of_pos_right _ hpos
        _ = U.val.relIndex M := hmul
    exact hf.trans hle
  refine h1.trans_eq ?_
  exact Fintype.sum_equiv (intervalSubgroupOfEquiv M H hHM) _ _ (fun _ => rfl)

/-- Unified normal prime-order layer for `m = 4 * q` (`q` odd prime, `[G : C_G(Q)] ≤ 2`). -/
lemma normal_prime_order_bound_4q {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) [Q.Normal] {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hQ : Nat.card Q = q)
    (H : Subgroup G) (hHQ : H ⊓ Q = ⊥) (hH : H.index = 4 * q)
    (hC : (Subgroup.centralizer (Q : Set G)).index ≤ 2) :
    Nat.card {K : Subgroup G // H ≤ K} ≤ 3 * q + 7 := by
  classical
  let π := QuotientGroup.mk' Q
  let Hbar := H.map π
  have hHbar_idx : Hbar.index = 4 := by
    have hm := map_index_mul_card_of_disj Q H hHQ
    rw [hQ, hH] at hm
    exact Nat.eq_of_mul_eq_mul_right hq.pos hm
  have hcop : ¬ q ∣ Hbar.index := by
    rw [hHbar_idx]; intro hd
    have := (Nat.dvd_prime_pow Nat.prime_two).mp (show q ∣ 2 ^ 2 by simpa using hd)
    obtain ⟨k, _, hk⟩ := this
    interval_cases k
    · exact hq.ne_one hk
    · exact hq2 hk
    · rw [hk] at hq; exact (by decide : ¬ Nat.Prime 4) hq
  obtain ⟨h1, h2⟩ := normal_prime_order_coprime_bounds Q hq hQ H hHQ hcop
  let C := Subgroup.centralizer (Q : Set G)
  by_cases htriv : C = ⊤ ∨ ¬ H ≤ C
  · have hb := h1 htriv
    have h4 := (card_interval_p2 Hbar Nat.prime_two (by rw [hHbar_idx]; norm_num)).2
    dsimp only [π, Hbar, C] at hb h4 ⊢
    have := hq.two_le; omega
  · push Not at htriv
    have hC2 : C.index = 2 := by
      have hne1 : C.index ≠ 1 := fun h => htriv.1 (Subgroup.index_eq_one.mp h)
      have hpos : 0 < C.index := Nat.pos_of_ne_zero C.index_ne_zero_of_finite
      dsimp only [C] at hC hne1 hpos ⊢; omega
    let Cbar := C.map π
    have : C.Normal := (centralizer_normal_and_index_dvd_pred Q hq hQ).1
    have : Cbar.Normal := Subgroup.Normal.map inferInstance π (QuotientGroup.mk'_surjective Q)
    have hQleC : Q ≤ C := le_centralizer_of_prime_card Q hq hQ
    have hCbar_idx : Cbar.index = 2 := by
      rw [← Subgroup.index_comap_of_surjective Cbar (QuotientGroup.mk'_surjective Q),
        Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr hQleC, hC2]
    have hHCbar : Hbar ≤ Cbar := Subgroup.map_mono htriv.2
    have hHrel : (Hbar.subgroupOf Cbar).index = 2 := by
      have hm := Subgroup.relIndex_mul_index hHCbar
      rw [hCbar_idx, hHbar_idx] at hm; change (Hbar.subgroupOf Cbar).index * 2 = 4 at hm; omega
    let : Fintype {U : Subgroup Cbar // Hbar.subgroupOf Cbar ≤ U} := Fintype.ofFinite _
    have hin : Nat.card {J : Subgroup (G ⧸ Q) // Hbar ≤ J ∧ J ≤ Cbar} = 2 := by
      rw [Nat.card_congr (intervalSubgroupOfEquiv Cbar Hbar hHCbar)]
      exact card_interval_prime (Hbar.subgroupOf Cbar) Nat.prime_two hHrel
    have hout : Nat.card {J : Subgroup (G ⧸ Q) // Hbar ≤ J ∧ ¬ J ≤ Cbar} ≤ 3 :=
      (card_out_of_index_two_le_sum Cbar Hbar hCbar_idx hHCbar).trans
        (sum_index_interval_2 (Hbar.subgroupOf Cbar) hHrel)
    dsimp only [π, Hbar, C, Cbar] at h2 hin hout ⊢; nlinarith

/-- Unified normal prime-order layer for `m = 8 * q` (`q` odd prime, `[G : C_G(Q)] ≤ 2`). -/
lemma normal_prime_order_bound_8q {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) [Q.Normal] {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hQ : Nat.card Q = q)
    (H : Subgroup G) (hHQ : H ⊓ Q = ⊥) (hH : H.index = 8 * q)
    (hC : (Subgroup.centralizer (Q : Set G)).index ≤ 2) :
    Nat.card {K : Subgroup G // H ≤ K} ≤ 11 * q + 21 := by
  classical
  let π := QuotientGroup.mk' Q
  let Hbar := H.map π
  have hHbar_idx : Hbar.index = 8 := by
    have hm := map_index_mul_card_of_disj Q H hHQ
    rw [hQ, hH] at hm
    exact Nat.eq_of_mul_eq_mul_right hq.pos hm
  have hcop : ¬ q ∣ Hbar.index := by
    rw [hHbar_idx]; intro hd
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (show q ∣ 2 ^ 3 by simpa using hd)
    interval_cases k
    · exact hq.ne_one hk
    · exact hq2 hk
    · rw [hk] at hq; exact (by decide : ¬ Nat.Prime 4) hq
    · rw [hk] at hq; exact (by decide : ¬ Nat.Prime 8) hq
  obtain ⟨h1, h2⟩ := normal_prime_order_coprime_bounds Q hq hQ H hHQ hcop
  let C := Subgroup.centralizer (Q : Set G)
  by_cases htriv : C = ⊤ ∨ ¬ H ≤ C
  · have hb := h1 htriv
    have h8 := (card_interval_8 Hbar hHbar_idx).2.2
    dsimp only [π, Hbar, C] at hb h8 ⊢
    have := hq.two_le; omega
  · push Not at htriv
    have hC2 : C.index = 2 := by
      have hne1 : C.index ≠ 1 := fun h => htriv.1 (Subgroup.index_eq_one.mp h)
      have hpos : 0 < C.index := Nat.pos_of_ne_zero C.index_ne_zero_of_finite
      dsimp only [C] at hC hne1 hpos ⊢; omega
    let Cbar := C.map π
    have : C.Normal := (centralizer_normal_and_index_dvd_pred Q hq hQ).1
    have : Cbar.Normal := Subgroup.Normal.map inferInstance π (QuotientGroup.mk'_surjective Q)
    have hQleC : Q ≤ C := le_centralizer_of_prime_card Q hq hQ
    have hCbar_idx : Cbar.index = 2 := by
      rw [← Subgroup.index_comap_of_surjective Cbar (QuotientGroup.mk'_surjective Q),
        Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr hQleC, hC2]
    have hHCbar : Hbar ≤ Cbar := Subgroup.map_mono htriv.2
    have hHrel : (Hbar.subgroupOf Cbar).index = 4 := by
      have hm := Subgroup.relIndex_mul_index hHCbar
      rw [hCbar_idx, hHbar_idx] at hm; change (Hbar.subgroupOf Cbar).index * 2 = 8 at hm; omega
    let : Fintype {U : Subgroup Cbar // Hbar.subgroupOf Cbar ≤ U} := Fintype.ofFinite _
    have hin : Nat.card {J : Subgroup (G ⧸ Q) // Hbar ≤ J ∧ J ≤ Cbar} ≤ 5 := by
      rw [Nat.card_congr (intervalSubgroupOfEquiv Cbar Hbar hHCbar)]
      exact (card_interval_p2 (Hbar.subgroupOf Cbar) Nat.prime_two (by rw [hHrel]; norm_num)).2
    have hout : Nat.card {J : Subgroup (G ⧸ Q) // Hbar ≤ J ∧ ¬ J ≤ Cbar} ≤ 11 :=
      (card_out_of_index_two_le_sum Cbar Hbar hCbar_idx hHCbar).trans
        (sum_index_interval_4 (Hbar.subgroupOf Cbar) hHrel)
    dsimp only [π, Hbar, C, Cbar] at h2 hin hout ⊢; nlinarith

/-- Unified normal prime-order layer for `m = 40`, `q = 5` (covers `[G : C_G(Q)] ∈ {1, 2, 4}`). -/
lemma normal_prime_order_bound_40 {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) [Q.Normal] (hQ : Nat.card Q = 5)
    (H : Subgroup G) (hHQ : H ⊓ Q = ⊥) (hH : H.index = 40) :
    Nat.card {K : Subgroup G // H ≤ K} ≤ 76 := by
  classical
  have h5 : Nat.Prime 5 := by decide
  let : Fact (Nat.Prime 5) := ⟨h5⟩
  obtain ⟨hCNorm, hCdvd⟩ := centralizer_normal_and_index_dvd_pred Q h5 hQ
  let C := Subgroup.centralizer (Q : Set G)
  by_cases hC2 : C.index ≤ 2
  · have := normal_prime_order_bound_8q Q h5 (by decide) hQ H hHQ (by omega) hC2
    omega
  · have hC4 : C.index = 4 := by
      have hd4 : C.index ∣ 4 := hCdvd
      have hpos : 0 < C.index := Nat.pos_of_ne_zero C.index_ne_zero_of_finite
      have hle4 : C.index ≤ 4 := Nat.le_of_dvd (by decide) hd4
      have hgt2 : 2 < C.index := by dsimp only [C] at hC2 ⊢; omega
      interval_cases C.index
      · exfalso; revert hd4; decide
      · rfl
    let π := QuotientGroup.mk' Q
    let Hbar := H.map π
    have hHbar_idx : Hbar.index = 8 := by
      have hm := map_index_mul_card_of_disj Q H hHQ
      rw [hQ, hH] at hm; dsimp only [π, Hbar] at hm ⊢; omega
    have hcop : ¬ 5 ∣ Hbar.index := by rw [hHbar_idx]; decide
    obtain ⟨h1, h2⟩ := normal_prime_order_coprime_bounds Q h5 hQ H hHQ hcop
    by_cases hHC : H ≤ C
    · -- C.index = 4, H ≤ C, so Hbar ≤ Cbar, [Cbar : Hbar] = 2, and Gbar / Cbar ≃* (ZMod 5)ˣ ≅ C_4.
      let Cbar := C.map π
      have hQleC : Q ≤ C := le_centralizer_of_prime_card Q h5 hQ
      have hCbar_comap : Cbar.comap π = C := by
        rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr hQleC]
      have : Cbar.Normal := Subgroup.Normal.map hCNorm π (QuotientGroup.mk'_surjective Q)
      have hCbar_idx : Cbar.index = 4 := by
        rw [← Subgroup.index_comap_of_surjective Cbar (QuotientGroup.mk'_surjective Q),
          hCbar_comap, hC4]
      have hHCbar : Hbar ≤ Cbar := Subgroup.map_mono hHC
      have hHrelC : (Hbar.subgroupOf Cbar).index = 2 := by
        have hm := Subgroup.relIndex_mul_index hHCbar
        rw [hCbar_idx, hHbar_idx] at hm; change (Hbar.subgroupOf Cbar).index * 4 = 8 at hm; omega
      have hinC : Nat.card {J : Subgroup (G ⧸ Q) // Hbar ≤ J ∧ J ≤ Cbar} = 2 := by
        rw [Nat.card_congr (intervalSubgroupOfEquiv Cbar Hbar hHCbar)]
        exact card_interval_prime (Hbar.subgroupOf Cbar) Nat.prime_two hHrelC
      -- Build the unique index-2 subgroup Mbar with Cbar < Mbar < G/Q via (G/Q)/Cbar ↪ MulAut Q ≃ (ZMod 5)ˣ!
      obtain ⟨⟨eQ⟩, _⟩ := mulEquiv_zmod_and_card_mulAut_of_prime h5 hQ
      let toZ5 (f : MulAut Q) : (ZMod 5)ˣ :=
        let g := eQ.symm (Multiplicative.ofAdd (1 : ZMod 5))
        have hne : Multiplicative.toAdd (eQ (f g)) ≠ 0 := by
          intro h0
          have hfg1 : f g = 1 := by
            apply eQ.injective; rw [map_one]
            exact Equiv.injective Multiplicative.toAdd h0
          have hg1 : g = 1 := f.injective (hfg1.trans (map_one f).symm)
          have h10 : (1 : ZMod 5) = 0 := by
            simpa [g] using congrArg (fun x => Multiplicative.toAdd (eQ x)) hg1
          exact one_ne_zero h10
        Units.mk0 (Multiplicative.toAdd (eQ (f g))) hne
      let actG : G →* (ZMod 5)ˣ :=
        { toFun := fun g =>
            toZ5 { toFun := fun n => ⟨g * n.val * g⁻¹, (inferInstance : Q.Normal).conj_mem n.val n.property g⟩
                   invFun := fun n => ⟨g⁻¹ * n.val * g, by simpa using (inferInstance : Q.Normal).conj_mem n.val n.property g⁻¹⟩
                   left_inv := fun _ => Subtype.ext (by group)
                   right_inv := fun _ => Subtype.ext (by group)
                   map_mul' := fun a b => Subtype.ext (by change g * (a.val * b.val) * g⁻¹ =
                     (g * a.val * g⁻¹) * (g * b.val * g⁻¹); group) }
          map_one' := by
            apply Units.ext
            dsimp only [toZ5, Units.val_mk0]
            change Multiplicative.toAdd (eQ ⟨1 * (eQ.symm (Multiplicative.ofAdd (1 : ZMod 5))).val * 1⁻¹, _⟩) = 1
            simp
          map_mul' := fun g₁ g₂ => by
            apply Units.ext
            let gen := eQ.symm (Multiplicative.ofAdd (1 : ZMod 5))
            let f₁ : MulAut Q :=
              { toFun := fun n => ⟨g₁ * n.val * g₁⁻¹, (inferInstance : Q.Normal).conj_mem n.val n.property g₁⟩
                invFun := fun n => ⟨g₁⁻¹ * n.val * g₁, by simpa using (inferInstance : Q.Normal).conj_mem n.val n.property g₁⁻¹⟩
                left_inv := fun _ => Subtype.ext (by group)
                right_inv := fun _ => Subtype.ext (by group)
                map_mul' := fun a b => Subtype.ext (by change g₁ * (a.val * b.val) * g₁⁻¹ =
                  (g₁ * a.val * g₁⁻¹) * (g₁ * b.val * g₁⁻¹); group) }
            let f₂ : MulAut Q :=
              { toFun := fun n => ⟨g₂ * n.val * g₂⁻¹, (inferInstance : Q.Normal).conj_mem n.val n.property g₂⟩
                invFun := fun n => ⟨g₂⁻¹ * n.val * g₂, by simpa using (inferInstance : Q.Normal).conj_mem n.val n.property g₂⁻¹⟩
                left_inv := fun _ => Subtype.ext (by group)
                right_inv := fun _ => Subtype.ext (by group)
                map_mul' := fun a b => Subtype.ext (by change g₂ * (a.val * b.val) * g₂⁻¹ =
                  (g₂ * a.val * g₂⁻¹) * (g₂ * b.val * g₂⁻¹); group) }
            have hcomp : ∀ n : Q, f₁ (f₂ n) = ⟨(g₁ * g₂) * n.val * (g₁ * g₂)⁻¹,
                (inferInstance : Q.Normal).conj_mem n.val n.property (g₁ * g₂)⟩ := fun n =>
              Subtype.ext (by change g₁ * (g₂ * n.val * g₂⁻¹) * g₁⁻¹ = _; group)
            dsimp only [toZ5, Units.val_mk0]
            have hconj_eq : (⟨(g₁ * g₂) * gen.val * (g₁ * g₂)⁻¹,
                (inferInstance : Q.Normal).conj_mem gen.val gen.property (g₁ * g₂)⟩ : Q) = f₁ (f₂ gen) :=
              (hcomp gen).symm
            change Multiplicative.toAdd (eQ ⟨(g₁ * g₂) * gen.val * (g₁ * g₂)⁻¹, _⟩) =
              Multiplicative.toAdd (eQ (f₁ gen)) * Multiplicative.toAdd (eQ (f₂ gen))
            rw [hconj_eq]
            have hf2_eq : f₂ gen = gen ^ (Multiplicative.toAdd (eQ (f₂ gen))).val := by
              apply eQ.injective
              rw [map_pow]
              apply Equiv.injective Multiplicative.toAdd
              rw [toAdd_pow, show Multiplicative.toAdd (eQ gen) = 1 by simp [gen], nsmul_eq_mul, mul_one,
                ZMod.natCast_zmod_val]
            conv_lhs => rw [hf2_eq]
            rw [map_pow, map_pow, toAdd_pow, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm] }
      have hactG_ker : actG.ker = C := by
        ext g
        let gen := eQ.symm (Multiplicative.ofAdd (1 : ZMod 5))
        change actG g = 1 ↔ ∀ n ∈ Q, n * g = g * n
        constructor
        · intro h1 n hn
          have hval : Multiplicative.toAdd (eQ ⟨g * gen.val * g⁻¹,
              (inferInstance : Q.Normal).conj_mem gen.val gen.property g⟩) = 1 := by
            simpa [actG, toZ5, gen] using congrArg Units.val h1
          have hfix_gen : (⟨g * gen.val * g⁻¹, (inferInstance : Q.Normal).conj_mem gen.val gen.property g⟩ : Q) = gen := by
            apply eQ.injective; apply Equiv.injective Multiplicative.toAdd
            simpa [gen] using hval
          have hn_pow : (⟨n, hn⟩ : Q) = gen ^ (Multiplicative.toAdd (eQ ⟨n, hn⟩)).val := by
            apply eQ.injective; rw [map_pow]; apply Equiv.injective Multiplicative.toAdd
            rw [toAdd_pow, show Multiplicative.toAdd (eQ gen) = 1 by simp [gen], nsmul_eq_mul, mul_one,
              ZMod.natCast_zmod_val]
          have hfix_n : g * n * g⁻¹ = n := by
            have hconj : g * gen.val * g⁻¹ = gen.val := congrArg Subtype.val hfix_gen
            have hnval : n = gen.val ^ (Multiplicative.toAdd (eQ ⟨n, hn⟩)).val := by
              have := congrArg Subtype.val hn_pow; simpa using this
            rw [hnval, ← conj_pow, hconj]
          have := congrArg (· * g) hfix_n; simpa [mul_assoc] using this.symm
        · intro hcomm
          apply Units.ext
          have hfix : g * gen.val * g⁻¹ = gen.val := by rw [← hcomm gen.val gen.property]; group
          dsimp only [actG, toZ5, Units.val_mk0]
          change Multiplicative.toAdd (eQ ⟨g * gen.val * g⁻¹, _⟩) = 1
          have : (⟨g * gen.val * g⁻¹, (inferInstance : Q.Normal).conj_mem gen.val gen.property g⟩ : Q) = gen :=
            Subtype.ext hfix
          rw [this]; simp [gen]
      -- Since C.index = 4 = |(ZMod 5)ˣ|, actG is surjective!
      have hactG_surj : Function.Surjective actG := by
        have heq := QuotientGroup.quotientKerEquivRange actG
        have hrc : Nat.card actG.range = 4 := by
          rw [← Nat.card_congr heq.toEquiv]; change actG.ker.index = 4; rw [hactG_ker, hC4]
        have htot : Nat.card (ZMod 5)ˣ = 4 := by
          rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]; decide
        have htop : actG.range = ⊤ := Subgroup.eq_top_of_card_eq _ (hrc.trans htot.symm)
        intro u; have : u ∈ actG.range := htop ▸ Subgroup.mem_top u; exact this
      -- Define sq : (ZMod 5)ˣ →* (ZMod 5)ˣ by u ↦ u^2; its kernel has size 2, so Mbar = (sq ∘ actGbar).ker has index 2!
      let actGbar : G ⧸ Q →* (ZMod 5)ˣ :=
        QuotientGroup.lift Q actG (fun n hn => by rw [hactG_ker]; exact hQleC hn)
      have hactGbar_surj : Function.Surjective actGbar := fun u => by
        obtain ⟨g, rfl⟩ := hactG_surj u; exact ⟨(g : G ⧸ Q), rfl⟩
      have hactGbar_ker : actGbar.ker = Cbar := by
        ext q; obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Q q
        change actG g = 1 ↔ (g : G ⧸ Q) ∈ Cbar
        rw [← MonoidHom.mem_ker, hactG_ker, ← hCbar_comap]; rfl
      let sq : (ZMod 5)ˣ →* (ZMod 5)ˣ := powMonoidHom 2
      let Mbar : Subgroup (G ⧸ Q) := (sq.comp actGbar).ker
      have : Mbar.Normal := MonoidHom.normal_ker _
      have hCbar_le_Mbar : Cbar ≤ Mbar := fun x hx => by
        have h1 : actGbar x = 1 := by rw [← MonoidHom.mem_ker, hactGbar_ker]; exact hx
        show (actGbar x) ^ 2 = 1; rw [h1, one_pow]
      have hMbar_idx : Mbar.index = 2 := by
        have heq := QuotientGroup.quotientKerEquivRange (sq.comp actGbar)
        change Nat.card ((G ⧸ Q) ⧸ Mbar) = 2
        rw [Nat.card_congr heq.toEquiv]
        have hrg : (sq.comp actGbar).range = sq.range := by
          ext u; constructor
          · rintro ⟨x, rfl⟩; exact ⟨actGbar x, rfl⟩
          · rintro ⟨v, rfl⟩; obtain ⟨x, rfl⟩ := hactGbar_surj v; exact ⟨x, rfl⟩
        rw [hrg]
        have hsq_set : (sq.range : Set (ZMod 5)ˣ) = {1, -1} := by
          ext u; exact zmod5_units_sq_range u
        rw [show Nat.card sq.range = Nat.card ({1, -1} : Set (ZMod 5)ˣ) by rw [← hsq_set]; rfl]
        exact zmod5_units_card_pm1
      have hCrelM : (Cbar.subgroupOf Mbar).index = 2 := by
        have hm := Subgroup.relIndex_mul_index hCbar_le_Mbar
        rw [hMbar_idx, hCbar_idx] at hm; change (Cbar.subgroupOf Mbar).index * 2 = 4 at hm; omega
      -- Now count J ∈ [Hbar, G/Q] with ¬ J ≤ Cbar in two parts: J ≤ Mbar and ¬ J ≤ Mbar.
      -- Key fact: if ¬ J ≤ Mbar, then ¬ (J ⊓ Mbar ≤ Cbar)! (Since g ∈ J \ Mbar => g^2 ∈ (J ⊓ Mbar) \ Cbar!)
      have hnotC_of_notM (J : Subgroup (G ⧸ Q)) (hnotM : ¬ J ≤ Mbar) : ¬ J ⊓ Mbar ≤ Cbar := by
        obtain ⟨g, hgJ, hgM⟩ := SetLike.not_le_iff_exists.mp hnotM
        intro hle
        have hg2M : g ^ 2 ∈ Mbar := by
          show (actGbar (g ^ 2)) ^ 2 = 1
          rw [map_pow, ← pow_mul]
          exact zmod5_units_pow4 (actGbar g)
        have hg2C : g ^ 2 ∈ Cbar := hle ⟨J.pow_mem hgJ 2, hg2M⟩
        have h1 : actGbar (g ^ 2) = 1 := by rw [← MonoidHom.mem_ker, hactGbar_ker]; exact hg2C
        exact hgM (by show (actGbar g) ^ 2 = 1; rwa [← map_pow])
      -- Part A: #{J ∈ [Hbar, Mbar] | ¬ J ≤ Cbar} ≤ ∑_{U ∈ [Hbar, Cbar]} U.index ≤ 3!
      have hHMbar : Hbar ≤ Mbar := hHCbar.trans hCbar_le_Mbar
      have hA : Nat.card {J : Subgroup (G ⧸ Q) // Hbar ≤ J ∧ J ≤ Mbar ∧ ¬ J ≤ Cbar} ≤ 3 := by
        let : Fintype {U : Subgroup Cbar // Hbar.subgroupOf Cbar ≤ U} := Fintype.ofFinite _
        have hCnormM : (Cbar.subgroupOf Mbar).Normal := Subgroup.Normal.subgroupOf inferInstance Mbar
        let e : {J : Subgroup (G ⧸ Q) // Hbar ≤ J ∧ J ≤ Mbar ∧ ¬ J ≤ Cbar} ≃
            {L : Subgroup Mbar // Hbar.subgroupOf Mbar ≤ L ∧ ¬ L ≤ Cbar.subgroupOf Mbar} :=
          { toFun := fun J => ⟨J.val.subgroupOf Mbar, Subgroup.subgroupOf_mono Mbar J.property.1,
              fun hle => J.property.2.2 (fun x hx => hle (show (⟨x, J.property.2.1 hx⟩ : Mbar) ∈ J.val.subgroupOf Mbar from hx))⟩
            invFun := fun L => ⟨L.val.map Mbar.subtype,
              fun x hx => ⟨⟨x, hHMbar hx⟩, L.property.1 hx, rfl⟩,
              fun _ ⟨x, _, hx⟩ => hx ▸ x.property,
              fun hle => L.property.2 (fun x hx => hle ⟨x, hx, rfl⟩)⟩
            left_inv := fun J => Subtype.ext (by
              ext x; simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, Subgroup.coe_subtype]
              exact ⟨fun ⟨a, ha, hax⟩ => hax ▸ ha, fun hx => ⟨⟨x, J.property.2.1 hx⟩, hx, rfl⟩⟩)
            right_inv := fun L => Subtype.ext (by
              ext ⟨x, hx⟩; simp only [Subgroup.mem_subgroupOf, Subgroup.mem_map, Subgroup.coe_subtype]
              exact ⟨fun ⟨⟨a, _⟩, ha, hax⟩ => by dsimp only at hax; subst hax; exact ha,
                fun hxL => ⟨⟨x, hx⟩, hxL, rfl⟩⟩) }
        rw [Nat.card_congr e]
        let : Fintype {U : Subgroup (Cbar.subgroupOf Mbar) //
            (Hbar.subgroupOf Mbar).subgroupOf (Cbar.subgroupOf Mbar) ≤ U} := Fintype.ofFinite _
        have hsum_bound := card_out_of_index_two_le_sum (Cbar.subgroupOf Mbar) (Hbar.subgroupOf Mbar)
          hCrelM (Subgroup.subgroupOf_mono Mbar hHCbar)
        let eC : Cbar.subgroupOf Mbar ≃* Cbar :=
          { toFun := fun x => ⟨x.val.val, x.property⟩
            invFun := fun x => ⟨⟨x.val, hCbar_le_Mbar x.property⟩, x.property⟩
            left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_mul' := fun _ _ => rfl }
        have hidx_eq : ((Hbar.subgroupOf Mbar).subgroupOf (Cbar.subgroupOf Mbar)).index = 2 := by
          have hmap : ((Hbar.subgroupOf Mbar).subgroupOf (Cbar.subgroupOf Mbar)).map eC.toMonoidHom =
              Hbar.subgroupOf Cbar := by
            ext ⟨x, hx⟩; simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, MulEquiv.coe_toMonoidHom, eC,
              MulEquiv.coe_mk, Equiv.coe_fn_mk]
            exact ⟨fun ⟨⟨⟨a, _⟩, _⟩, ha, hax⟩ => by have : a = x := congrArg Subtype.val hax; subst this; exact ha,
              fun hxH => ⟨⟨⟨x, hCbar_le_Mbar hx⟩, hx⟩, hxH, rfl⟩⟩
          rw [← hHrelC, ← hmap]; exact (Subgroup.index_map_equiv _ eC).symm
        exact hsum_bound.trans (sum_index_interval_2 _ hidx_eq)
      -- Part B: #{J ∈ [Hbar, G/Q] | ¬ J ≤ Mbar} ≤ 3 * 2 = 6 (each intersects Mbar in one of the ≤ 3 U ∈ [Hbar, Mbar] \ Cbar, and each such U has U.relIndex Mbar ≤ 2 since Hbar.relIndex Mbar = 4 and U ≠ Hbar!)
      have hB : Nat.card {J : Subgroup (G ⧸ Q) // Hbar ≤ J ∧ ¬ J ≤ Mbar} ≤ 6 := by
        let S := {U : Subgroup (G ⧸ Q) // Hbar ≤ U ∧ U ≤ Mbar ∧ ¬ U ≤ Cbar}
        let : Fintype S := Fintype.ofFinite _
        let : ∀ U : S, Fintype {J : Subgroup (G ⧸ Q) // J ⊓ Mbar = U.val ∧ ¬ J ≤ Mbar} :=
          fun _ => Fintype.ofFinite _
        let e : {J : Subgroup (G ⧸ Q) // Hbar ≤ J ∧ ¬ J ≤ Mbar} ≃
            (U : S) × {J : Subgroup (G ⧸ Q) // J ⊓ Mbar = U.val ∧ ¬ J ≤ Mbar} :=
          { toFun := fun J => ⟨⟨J.val ⊓ Mbar, le_inf J.property.1 hHMbar, inf_le_right,
              hnotC_of_notM J.val J.property.2⟩, ⟨J.val, rfl, J.property.2⟩⟩
            invFun := fun ⟨U, J⟩ => ⟨J.val, U.property.1.trans (J.property.1.symm.trans_le inf_le_left),
              J.property.2⟩
            left_inv := fun _ => rfl
            right_inv := fun ⟨⟨U, hU⟩, ⟨J, hinf, hnot⟩⟩ => by dsimp only at hinf; subst hinf; rfl }
        rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
        have hfib2 (U : S) : Fintype.card {J : Subgroup (G ⧸ Q) // J ⊓ Mbar = U.val ∧ ¬ J ≤ Mbar} ≤ 2 := by
          rw [← Nat.card_eq_fintype_card]
          have hf := normal_prime_index_fiber_le_normalizer Mbar Nat.prime_two hMbar_idx U.val U.property.2.1
          have hle : U.val.relIndex (Subgroup.normalizer (U.val : Set (G ⧸ Q)) ⊓ Mbar) ≤ U.val.relIndex Mbar := by
            have hmul := Subgroup.relIndex_mul_relIndex U.val
              (Subgroup.normalizer (U.val : Set (G ⧸ Q)) ⊓ Mbar) Mbar
              (le_inf Subgroup.le_normalizer U.property.2.1) inf_le_right
            have hpos : 0 < (Subgroup.normalizer (U.val : Set (G ⧸ Q)) ⊓ Mbar).relIndex Mbar :=
              Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
            calc U.val.relIndex _ ≤ U.val.relIndex _ * _ := Nat.le_mul_of_pos_right _ hpos
              _ = U.val.relIndex Mbar := hmul
          have hUrel : U.val.relIndex Mbar ≤ 2 := by
            have hHM4 : Hbar.relIndex Mbar = 4 := by
              have hm := Subgroup.relIndex_mul_index hHMbar
              rw [hMbar_idx, hHbar_idx] at hm; omega
            have hmul := Subgroup.relIndex_mul_relIndex Hbar U.val Mbar U.property.1 U.property.2.1
            rw [hHM4] at hmul
            have hne1 : Hbar.relIndex U.val ≠ 1 := fun h1 =>
              U.property.2.2 ((Subgroup.relIndex_eq_one.mp h1).trans hHCbar)
            have hpos : 0 < Hbar.relIndex U.val := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
            have hge2 : 2 ≤ Hbar.relIndex U.val := by omega
            nlinarith
          exact hf.trans (hle.trans hUrel)
        calc (∑ U : S, Fintype.card _) ≤ ∑ _U : S, 2 := Finset.sum_le_sum fun U _ => hfib2 U
          _ = Nat.card S * 2 := by
              rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
          _ ≤ 3 * 2 := Nat.mul_le_mul_right 2 hA
      have houtC : Nat.card {J : Subgroup (G ⧸ Q) // Hbar ≤ J ∧ ¬ J ≤ Cbar} ≤ 9 := by
        let f : {J : Subgroup (G ⧸ Q) // Hbar ≤ J ∧ ¬ J ≤ Cbar} →
            {J : Subgroup (G ⧸ Q) // Hbar ≤ J ∧ J ≤ Mbar ∧ ¬ J ≤ Cbar} ⊕
            {J : Subgroup (G ⧸ Q) // Hbar ≤ J ∧ ¬ J ≤ Mbar} :=
          fun J => if h : J.val ≤ Mbar then Sum.inl ⟨J.val, J.property.1, h, J.property.2⟩
            else Sum.inr ⟨J.val, J.property.1, h⟩
        have hf : Function.Injective f := fun J₁ J₂ h => by
          by_cases h1 : J₁.val ≤ Mbar <;> by_cases h2' : J₂.val ≤ Mbar <;> simp [f, h1, h2'] at h
          · exact Subtype.ext h
          · exact Subtype.ext h
        have hle := Nat.card_le_card_of_injective f hf
        rw [Nat.card_sum] at hle; omega
      dsimp only [π, Hbar, C, Cbar] at h2 hinC houtC ⊢; omega
    · have hb := h1 (Or.inr hHC)
      have h8 := (card_interval_8 Hbar hHbar_idx).2.2
      dsimp only [π, Hbar] at hb h8 ⊢; omega

/-- Unified normal prime-order layer for `m = 48`, `q = 3` (`[G : C_G(Q)] ∣ 2` is automatic!). -/
lemma normal_prime_order_bound_48 {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) [Q.Normal] (hQ : Nat.card Q = 3)
    (H : Subgroup G) (hHQ : H ⊓ Q = ⊥) (hH : H.index = 48) :
    Nat.card {K : Subgroup G // H ≤ K} ≤ 236 := by
  classical
  have h3 : Nat.Prime 3 := by decide
  obtain ⟨hCNorm, hCdvd⟩ := centralizer_normal_and_index_dvd_pred Q h3 hQ
  let C := Subgroup.centralizer (Q : Set G)
  have hC2 : C.index ≤ 2 := Nat.le_of_dvd (by decide) hCdvd
  let π := QuotientGroup.mk' Q
  let Hbar := H.map π
  have hHbar_idx : Hbar.index = 16 := by
    have hm := map_index_mul_card_of_disj Q H hHQ
    rw [hQ, hH] at hm; dsimp only [π, Hbar] at hm ⊢; omega
  have hcop : ¬ 3 ∣ Hbar.index := by rw [hHbar_idx]; decide
  obtain ⟨h1, h2⟩ := normal_prime_order_coprime_bounds Q h3 hQ H hHQ hcop
  by_cases htriv : C = ⊤ ∨ ¬ H ≤ C
  · have hb := h1 htriv
    have h16 := (card_interval_16 Hbar hHbar_idx).2.2.2
    dsimp only [π, Hbar] at hb h16 ⊢; omega
  · push Not at htriv
    have hCeq2 : C.index = 2 := by
      have hne1 : C.index ≠ 1 := fun h => htriv.1 (Subgroup.index_eq_one.mp h)
      have hpos : 0 < C.index := Nat.pos_of_ne_zero C.index_ne_zero_of_finite
      dsimp only [C] at hC2 hne1 hpos ⊢; omega
    let Cbar := C.map π
    have : Cbar.Normal := Subgroup.Normal.map hCNorm π (QuotientGroup.mk'_surjective Q)
    have hQleC : Q ≤ C := le_centralizer_of_prime_card Q h3 hQ
    have hCbar_idx : Cbar.index = 2 := by
      rw [← Subgroup.index_comap_of_surjective Cbar (QuotientGroup.mk'_surjective Q),
        Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr hQleC, hCeq2]
    have hHCbar : Hbar ≤ Cbar := Subgroup.map_mono htriv.2
    have hHrel : (Hbar.subgroupOf Cbar).index = 8 := by
      have hm := Subgroup.relIndex_mul_index hHCbar
      rw [hCbar_idx, hHbar_idx] at hm; change (Hbar.subgroupOf Cbar).index * 2 = 16 at hm; omega
    let : Fintype {U : Subgroup Cbar // Hbar.subgroupOf Cbar ≤ U} := Fintype.ofFinite _
    have hin : Nat.card {J : Subgroup (G ⧸ Q) // Hbar ≤ J ∧ J ≤ Cbar} ≤ 16 := by
      rw [Nat.card_congr (intervalSubgroupOfEquiv Cbar Hbar hHCbar)]
      exact (card_interval_8 (Hbar.subgroupOf Cbar) hHrel).2.2
    have hout : Nat.card {J : Subgroup (G ⧸ Q) // Hbar ≤ J ∧ ¬ J ≤ Cbar} ≤ 51 :=
      (card_out_of_index_two_le_sum Cbar Hbar hCbar_idx hHCbar).trans
        (sum_index_interval_8 (Hbar.subgroupOf Cbar) hHrel)
    dsimp only [π, Hbar, C, Cbar] at h2 hin hout ⊢; omega

end NormalPrimeLayer2Pow

-- ============================================================================
-- Section 5A: Small-Group Subgroup Bounds (`p*q`, `12`, `24`)
-- ============================================================================

section SmallGroupBounds

/-- Any finite group of order `p * q` (`p < q` primes) has at most `q + 3` subgroups,
    and at most `4` if `¬ p ∣ q - 1`. -/
lemma card_subgroup_pq_le {Γ : Type*} [Group Γ] [Finite Γ] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hΓ : Nat.card Γ = p * q) :
    Nat.card (Subgroup Γ) ≤ if p ∣ q - 1 then q + 3 else 4 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  have hnq_dvd : Nat.card (Sylow q Γ) ∣ p := by
    obtain ⟨Q₀⟩ := (inferInstance : Nonempty (Sylow q Γ))
    have h1 : Nat.card (Sylow q Γ) ∣ Nat.card Γ := Q₀.card_eq_index_normalizer ▸ Subgroup.index_dvd_card _
    rw [hΓ] at h1
    have hcop : Nat.Coprime (Nat.card (Sylow q Γ)) q :=
      (hq.coprime_iff_not_dvd.mpr (not_dvd_card_sylow q Γ)).symm
    exact hcop.dvd_of_dvd_mul_right h1
  have hnq_mod : Nat.card (Sylow q Γ) ≡ 1 [MOD q] := card_sylow_modEq_one q Γ
  have hnq1 : Nat.card (Sylow q Γ) = 1 := by
    rcases hp.eq_one_or_self_of_dvd _ hnq_dvd with h1 | hp'
    · exact h1
    · exfalso; rw [hp'] at hnq_mod
      have h1 : p % q = 1 % q := hnq_mod
      rw [Nat.mod_eq_of_lt hpq, Nat.mod_eq_of_lt hq.one_lt] at h1
      exact hp.ne_one h1
  have hnp_dvd : Nat.card (Sylow p Γ) ∣ q := by
    obtain ⟨P₀⟩ := (inferInstance : Nonempty (Sylow p Γ))
    have h1 : Nat.card (Sylow p Γ) ∣ Nat.card Γ := P₀.card_eq_index_normalizer ▸ Subgroup.index_dvd_card _
    rw [hΓ, mul_comm] at h1
    have hcop : Nat.Coprime (Nat.card (Sylow p Γ)) p :=
      (hp.coprime_iff_not_dvd.mpr (not_dvd_card_sylow p Γ)).symm
    exact hcop.dvd_of_dvd_mul_right h1
  have hnp_mod : Nat.card (Sylow p Γ) ≡ 1 [MOD p] := card_sylow_modEq_one p Γ
  have hnp_bound : Nat.card (Sylow p Γ) ≤ if p ∣ q - 1 then q else 1 := by
    rcases hq.eq_one_or_self_of_dvd _ hnp_dvd with h1 | hq'
    · split_ifs <;> omega
    · rw [hq'] at hnp_mod
      have hd : p ∣ q - 1 := by
        have := (Nat.modEq_iff_dvd' hq.one_le).mp hnp_mod.symm
        exact this
      rw [if_pos hd, hq']
  -- Partition Subgroup Γ by Nat.card K ∈ {1, p, q, p * q}
  have hfac_p : (Nat.card Γ).factorization p = 1 := by
    rw [hΓ, Nat.factorization_mul hp.ne_zero hq.ne_zero]
    simp [hp.factorization_self, Nat.factorization_eq_zero_of_not_dvd
      (fun hd => by rcases hq.eq_one_or_self_of_dvd _ hd with h1 | h2; exact hp.ne_one h1; omega)]
  have hfac_q : (Nat.card Γ).factorization q = 1 := by
    rw [hΓ, Nat.factorization_mul hp.ne_zero hq.ne_zero]
    simp [hq.factorization_self, Nat.factorization_eq_zero_of_not_dvd
      (fun hd => by rcases hp.eq_one_or_self_of_dvd _ hd with h1 | h2; exact hq.ne_one h1; omega)]
  have hcard_p (K : Subgroup Γ) (h1 : Nat.card K ≠ 1) (h2 : Nat.card K ≠ p * q) (h3 : Nat.card K ≠ q) :
      Nat.card K = p ^ (Nat.card Γ).factorization p := by
    have hd : Nat.card K ∣ p * q := hΓ ▸ Subgroup.card_subgroup_dvd_card K
    have hKpos : 0 < Nat.card K := Nat.card_pos
    have hcases : Nat.card K = 1 ∨ Nat.card K = p ∨ Nat.card K = q ∨ Nat.card K = p * q := by
      by_cases hpd : p ∣ Nat.card K
      · obtain ⟨m, hm⟩ := hpd
        have hmq : m ∣ q := Nat.dvd_of_mul_dvd_mul_left hp.pos (hm ▸ hd)
        rcases hq.eq_one_or_self_of_dvd _ hmq with rfl | rfl
        · right; left; omega
        · right; right; right; exact hm
      · have hcop : Nat.Coprime (Nat.card K) p := (hp.coprime_iff_not_dvd.mpr hpd).symm
        have hkq : Nat.card K ∣ q := hcop.dvd_of_dvd_mul_left hd
        rcases hq.eq_one_or_self_of_dvd _ hkq with h | h
        · left; exact h
        · right; right; left; exact h
    rcases hcases with h | h | h | h
    · exact absurd h h1
    · rw [h, hfac_p, pow_one]
    · exact absurd h h3
    · exact absurd h h2
  let f : Subgroup Γ → Fin 3 ⊕ Sylow p Γ := fun K =>
    if h1 : Nat.card K = 1 then Sum.inl 0
    else if h2 : Nat.card K = p * q then Sum.inl 1
    else if h3 : Nat.card K = q then Sum.inl 2
    else Sum.inr (Sylow.ofCard K (hcard_p K h1 h2 h3))
  have hf : Function.Injective f := by
    intro K₁ K₂ he
    have hq_uniq (A B : Subgroup Γ) (hA : Nat.card A = q) (hB : Nat.card B = q) : A = B := by
      let SA : Sylow q Γ := Sylow.ofCard A (by rw [hA, hfac_q, pow_one])
      let SB : Sylow q Γ := Sylow.ofCard B (by rw [hB, hfac_q, pow_one])
      have : Subsingleton (Sylow q Γ) := Finite.card_le_one_iff_subsingleton.mp hnq1.le
      exact congrArg (fun S : Sylow q Γ => (S : Subgroup Γ)) (Subsingleton.elim SA SB)
    dsimp only [f] at he
    split_ifs at he <;> try (exfalso; simp at he; done)
    · exact (Subgroup.card_eq_one.mp ‹Nat.card K₁ = 1›).trans (Subgroup.card_eq_one.mp ‹Nat.card K₂ = 1›).symm
    · exact (Subgroup.eq_top_of_card_eq K₁ (by rw [hΓ]; exact ‹Nat.card K₁ = p * q›)).trans
        (Subgroup.eq_top_of_card_eq K₂ (by rw [hΓ]; exact ‹Nat.card K₂ = p * q›)).symm
    · exact hq_uniq K₁ K₂ ‹Nat.card K₁ = q› ‹Nat.card K₂ = q›
    · exact congrArg (fun S : Sylow p Γ => (S : Subgroup Γ)) (Sum.inr.inj he)
  have hle := Nat.card_le_card_of_injective f hf
  rw [Nat.card_sum, Nat.card_fin] at hle
  split_ifs at hnp_bound ⊢ <;> omega

/-- Minimally transitive non-normal `H` of index `p * q` (`p < q` primes) in solvable `G` has `|[H, G]| ≤ 4`. -/
lemma case_pq_min_trans {G : Type} [Group G] [Finite G] [Group.IsSolvable G]
    (H : Subgroup G) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hH : H.index = p * q) (hnot : ¬ H.Normal)
    (hmin : ∀ P : Subgroup G, (∀ g : G, ∃ x ∈ P, ∃ h ∈ H, x * h = g) → P = ⊤) :
    Nat.card {K : Subgroup G // H ≤ K} ≤ 4 := by
  classical
  have : Nontrivial G := nontrivial_of_index_gt_one H (by
    rw [hH]; have := hp.two_le; have := hq.two_le; nlinarith)
  obtain ⟨M, hMnorm, r, hr, hM⟩ := exists_normal_prime_index_of_solvable (G := G)
  have hHM : H ≤ M := le_normal_prime_index_of_min_trans hr hM hmin
  have hmul := Subgroup.relIndex_mul_index hHM
  rw [hM, hH] at hmul
  have hr_pq : (r = p ∧ H.relIndex M = q) ∨ (r = q ∧ H.relIndex M = p) := by
    have hd : r ∣ p * q := ⟨H.relIndex M, by linarith⟩
    rcases hr.dvd_mul.mp hd with hdp | hdq
    · rcases hp.eq_one_or_self_of_dvd _ hdp with h1 | rfl
      · exact absurd h1 hr.ne_one
      · left; exact ⟨rfl, Nat.eq_of_mul_eq_mul_right hp.pos (by linarith)⟩
    · rcases hq.eq_one_or_self_of_dvd _ hdq with h1 | rfl
      · exact absurd h1 hr.ne_one
      · right; exact ⟨rfl, Nat.eq_of_mul_eq_mul_right hq.pos (by linarith)⟩
  let s := H.relIndex M
  have hs : s.Prime := by dsimp only [s]; rcases hr_pq with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact h ▸ hq; exact h ▸ hp]
  let : Fintype {U : Subgroup G // H ≤ U ∧ U ≤ M} := Fintype.ofFinite _
  have huniv : (Finset.univ : Finset {U : Subgroup G // H ≤ U ∧ U ≤ M}) =
      {⟨M, hHM, le_rfl⟩, ⟨H, le_rfl, hHM⟩} := by
    ext ⟨U, hHU, hUM⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hm := Subgroup.relIndex_mul_relIndex H U M hHU hUM
    have hd : U.relIndex M ∣ s := ⟨H.relIndex U, by linarith⟩
    rcases hs.eq_one_or_self_of_dvd _ hd with h1 | hs'
    · left; exact Subtype.ext (le_antisymm hUM (Subgroup.relIndex_eq_one.mp h1))
    · right
      have h1 : H.relIndex U = 1 := Nat.eq_of_mul_eq_mul_right hs.pos (by simpa [hs'] using hm)
      exact Subtype.ext (le_antisymm (Subgroup.relIndex_eq_one.mp h1) hHU)
  have hHneM : (⟨M, hHM, le_rfl⟩ : {U : Subgroup G // H ≤ U ∧ U ≤ M}) ≠ ⟨H, le_rfl, hHM⟩ := by
    intro h; have hHM' : M = H := congrArg Subtype.val h
    have : s = 1 := by change H.relIndex M = 1; rw [hHM', Subgroup.relIndex_self]
    exact hs.ne_one this
  rw [normal_prime_index_interval_sum M H hHM, huniv, Finset.sum_pair hHneM]
  have hfM : Nat.card {K : Subgroup G // K ⊓ M = M ∧ ¬ K ≤ M} ≤ 1 := by
    have h := normal_prime_index_fiber_le_normalizer M hr hM M le_rfl
    have h1 : M.relIndex (Subgroup.normalizer (M : Set G) ⊓ M) = 1 := by
      rw [inf_eq_right.mpr Subgroup.le_normalizer, Subgroup.relIndex_self]
    exact h.trans h1.le
  have hfH : Nat.card {K : Subgroup G // K ⊓ M = H ∧ ¬ K ≤ M} ≤ 1 := by
    by_cases hHMnorm : (H.subgroupOf M).Normal
    · have hMN : M ≤ Subgroup.normalizer (H : Set G) := fun m hm =>
        Subgroup.mem_normalizer_iff.mpr fun h => by
          constructor
          · intro hh; exact hHMnorm.conj_mem ⟨h, hHM hh⟩ hh ⟨m, hm⟩
          · intro hconj
            have hinv := hHMnorm.conj_mem ⟨m * h * m⁻¹, hHM hconj⟩ hconj ⟨m⁻¹, M.inv_mem hm⟩
            have heq : m⁻¹ * (m * h * m⁻¹) * (m⁻¹)⁻¹ = h := by group
            exact heq ▸ hinv
      rw [normal_prime_index_fiber_zero_of_normal_not_normal M hr hM H hHM hMN hnot]
      exact Nat.zero_le 1
    · exact fiber_le_one_of_prime_index_not_normal M hr hM H hHM hs rfl hHMnorm
  dsimp only; omega

/-- For ANY finite solvable group `G` and `H : Subgroup G` with `H.index = p * q` (`p < q` primes):
    `|[H, G]| ≤ if p ∣ q - 1 then q + 3 else 4`. -/
lemma card_interval_pq_le {G : Type} [Group G] [Finite G] [Group.IsSolvable G]
    (H : Subgroup G) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hH : H.index = p * q) :
    Nat.card {K : Subgroup G // H ≤ K} ≤ if p ∣ q - 1 then q + 3 else 4 := by
  classical
  suffices h : ∀ n (G : Type) [Group G] [Finite G] [Group.IsSolvable G] (H : Subgroup G),
      Nat.card G = n → H.index = p * q →
      Nat.card {K : Subgroup G // H ≤ K} ≤ if p ∣ q - 1 then q + 3 else 4 from
    h (Nat.card G) G H rfl hH
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ _ _ H hG hH
    by_cases hnorm : H.Normal
    · let π := QuotientGroup.mk' H
      let e : {K : Subgroup G // H ≤ K} ≃ Subgroup (G ⧸ H) :=
        { toFun := fun K => K.val.map π
          invFun := fun J => ⟨J.comap π, fun h hh => Subgroup.mem_comap.mpr (by
            rw [show π h = (h : G ⧸ H) from rfl, (QuotientGroup.eq_one_iff h).mpr hh]; exact J.one_mem)⟩
          left_inv := fun K => Subtype.ext (by
            dsimp only; rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr K.property])
          right_inv := fun J => Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective H) J }
      rw [Nat.card_congr e]
      exact card_subgroup_pq_le hp hq hpq hH
    · by_cases hmin : ∀ P : Subgroup G, (∀ g : G, ∃ x ∈ P, ∃ h ∈ H, x * h = g) → P = ⊤
      · have h4 := case_pq_min_trans H hp hq hpq hH hnorm hmin
        split_ifs <;> omega
      · push Not at hmin
        obtain ⟨P, htrans, hPne⟩ := hmin
        have hPlt : Nat.card P < n := by
          have hm := P.card_mul_index
          have hne1 : P.index ≠ 1 := fun h => hPne (Subgroup.index_eq_one.mp h)
          have hpos : 0 < P.index := Nat.pos_of_ne_zero P.index_ne_zero_of_finite
          have hPpos : 0 < Nat.card P := Nat.card_pos
          have hP2 : 2 ≤ P.index := by omega
          rw [← hG, ← hm]; nlinarith
        obtain ⟨hidx, hle⟩ := trans_restrict P H htrans
        exact hle.trans (ih (Nat.card P) hPlt P (H.subgroupOf P) rfl (hidx.trans hH))

/-- Structure and subgroup count of a group of order 12 with `n_3 = 4` (i.e. `A_4`). -/
lemma card_subgroup_order12_n3_4 {Γ : Type} [Group Γ] [Finite Γ]
    (hΓ : Nat.card Γ = 12) (hn3 : Nat.card (Sylow 3 Γ) = 4) :
    (∃ (V : Subgroup Γ), V.Normal ∧ Nat.card V = 4 ∧
      (∀ K : Subgroup Γ, Nat.card K ≠ 6) ∧
      (∀ H : Subgroup Γ, Nat.card H = 2 →
        H ≤ V ∧ Subgroup.normalizer (H : Set Γ) = V ∧
        ∀ K : Subgroup Γ, H ≤ K → K = H ∨ K = V ∨ K = ⊤)) ∧
    Nat.card (Subgroup Γ) ≤ 10 := by
  classical
  have h3 : Nat.Prime 3 := by decide
  let : Fact (Nat.Prime 3) := ⟨h3⟩
  let : Fintype Γ := Fintype.ofFinite _
  let : Fintype (Sylow 3 Γ) := Fintype.ofFinite _
  have hfac3 : (Nat.card Γ).factorization 3 = 1 := by
    rw [hΓ]; exact nat_factorization_eq h3 (by decide) (by decide) (by decide)
  have hfac2 : (Nat.card Γ).factorization 2 = 2 := by
    rw [hΓ]; exact nat_factorization_eq Nat.prime_two (by decide) (by decide) (by decide)
  have hSyl3_card (P : Sylow 3 Γ) : Nat.card (P : Subgroup Γ) = 3 := by
    rw [P.card_eq_multiplicity, hfac3, pow_one]
  -- 8 elements of order 3 inside the 4 distinct Sylow 3-subgroups
  let nonId (P : Sylow 3 Γ) : Finset Γ := Finset.univ.filter (fun x => x ∈ (P : Subgroup Γ) ∧ x ≠ 1)
  have hnonId_card (P : Sylow 3 Γ) : (nonId P).card = 2 := by
    let e : {x : Γ // x ∈ (P : Subgroup Γ) ∧ x ≠ 1} ≃ {x : (P : Subgroup Γ) // x ≠ 1} :=
      { toFun := fun x => ⟨⟨x.val, x.property.1⟩, fun h => x.property.2 (congrArg Subtype.val h)⟩
        invFun := fun x => ⟨x.val.val, x.val.property, fun h => x.property (Subtype.ext h)⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr e, card_ne_elem2, hSyl3_card P]
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Sylow 3 Γ)) nonId := by
    intro P _ Q _ hne
    change Disjoint (nonId P) (nonId Q)
    rw [Finset.disjoint_left]
    intro x hxP hxQ
    simp only [nonId, Finset.mem_filter, Finset.mem_univ, true_and] at hxP hxQ
    have hd : Nat.card ((P : Subgroup Γ) ⊓ (Q : Subgroup Γ) : Subgroup Γ) ∣ 3 := by
      have h := Subgroup.card_dvd_of_le (inf_le_left : (P : Subgroup Γ) ⊓ Q ≤ P)
      rwa [hSyl3_card P] at h
    rcases h3.eq_one_or_self_of_dvd _ hd with h1 | h3'
    · exact hxP.2 (Subgroup.mem_bot.mp ((Subgroup.card_eq_one.mp h1) ▸ ⟨hxP.1, hxQ.1⟩))
    · have he1 : (P : Subgroup Γ) ⊓ Q = P :=
        Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [h3', hSyl3_card P])
      have he2 : (P : Subgroup Γ) ⊓ Q = Q :=
        Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [h3', hSyl3_card Q])
      exact hne (Sylow.ext (he1.symm.trans he2))
  let S3 : Finset Γ := Finset.univ.biUnion nonId
  have hS3_card : S3.card = 8 := by
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl (fun P _ => hnonId_card P),
      Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card, hn3]
  have hS3_ord (x : Γ) (hx : x ∈ S3) : orderOf x = 3 := by
    obtain ⟨P, _, hxP⟩ := Finset.mem_biUnion.mp hx
    simp only [nonId, Finset.mem_filter, Finset.mem_univ, true_and] at hxP
    have hd : orderOf x ∣ 3 := by
      have h := (P : Subgroup Γ).orderOf_dvd_natCard hxP.1
      rwa [hSyl3_card P] at h
    rcases h3.eq_one_or_self_of_dvd _ hd with h1 | h3'
    · exact absurd (orderOf_eq_one_iff.mp h1) hxP.2
    · exact h3'
  -- Pick a Sylow 2-subgroup V (|V| = 4). Every element of V has order ∣ 4, hence x ∉ S3!
  let V0 : Sylow 2 Γ := default
  let V : Subgroup Γ := (V0 : Subgroup Γ)
  have hVcard : Nat.card V = 4 := by rw [V0.card_eq_multiplicity, hfac2]; norm_num
  have hV_disj_S3 (x : Γ) (hxV : x ∈ V) : x ∉ S3 := by
    intro hxS
    have hord3 := hS3_ord x hxS
    have hord4 : orderOf x ∣ 4 := by
      have h := V.orderOf_dvd_natCard hxV
      rwa [hVcard] at h
    rw [hord3] at hord4; revert hord4; decide
  -- Therefore V consists of ALL 4 elements of Γ \ S3!
  have hmemV_iff (x : Γ) : x ∈ V ↔ x ∉ S3 := by
    have hVfin : (Finset.univ.filter (fun x : Γ => x ∈ V)) ⊆ Finset.univ \ S3 := by
      intro x hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hV_disj_S3 x (Finset.mem_filter.mp hx).2⟩
    have hc1 : (Finset.univ.filter (fun x : Γ => x ∈ V)).card = 4 := by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, hVcard]
    have hc2 : (Finset.univ \ S3).card = 4 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ← Nat.card_eq_fintype_card,
        hΓ, hS3_card]
    have heq := Finset.eq_of_subset_of_card_le hVfin (by omega)
    have hiff : x ∈ Finset.univ.filter (fun x : Γ => x ∈ V) ↔ x ∈ Finset.univ \ S3 := by rw [heq]
    simpa using hiff
  -- V is normal in Γ (unique Sylow 2-subgroup, or orderOf is conjugation-invariant)
  have hVnorm : V.Normal := by
    constructor
    intro x hx g
    rw [hmemV_iff]
    intro hconj
    have hord3 := hS3_ord _ hconj
    have hordx : orderOf x = 3 := by rwa [orderOf_conj_eq] at hord3
    have hord4 : orderOf x ∣ 4 := by
      have h := V.orderOf_dvd_natCard hx
      rwa [hVcard] at h
    rw [hordx] at hord4; revert hord4; decide
  -- No subgroup of order 6!
  have hno6 (K : Subgroup Γ) : Nat.card K ≠ 6 := by
    intro hK6
    have hKidx : K.index = 2 := by have := K.card_mul_index; rw [hK6, hΓ] at this; omega
    have hKnorm : K.Normal := normal_of_index_two K hKidx
    -- K contains an element of order 3 (by Cauchy)
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := K) 3 (by rw [hK6]; decide)
    have hxp : IsPGroup 3 (Subgroup.zpowers (x : Γ)) := by
      have hox : orderOf (x : Γ) = 3 := by simpa using hx
      exact IsPGroup.iff_card.mpr ⟨1, by rw [Nat.card_zpowers, hox, pow_one]⟩
    obtain ⟨P0, hP0⟩ := hxp.exists_le_sylow
    have hP0_eq : (P0 : Subgroup Γ) = Subgroup.zpowers (x : Γ) :=
      (Subgroup.eq_of_le_of_card_ge hP0 (by rw [Nat.card_zpowers, orderOf_coe, hx, hSyl3_card P0])).symm
    have hP0_le_K : (P0 : Subgroup Γ) ≤ K := by
      rw [hP0_eq, Subgroup.zpowers_le]; exact x.property
    -- Since K ⊴ Γ, ALL Sylow 3-subgroups lie in K, so S3 ⊆ K!
    have hS3_le_K : ∀ y ∈ S3, y ∈ K := by
      intro y hy
      obtain ⟨P, _, hyP⟩ := Finset.mem_biUnion.mp hy
      obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq Γ P0 P
      have hgp : ((g • P0 : Sylow 3 Γ) : Subgroup Γ) ≤ K := by
        rw [Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def]
        rintro _ ⟨w, hw, rfl⟩
        exact hKnorm.conj_mem w (hP0_le_K hw) g
      exact hgp (Finset.mem_filter.mp hyP).2.1
    have hsub : S3 ⊆ Finset.univ.filter (fun y : Γ => y ∈ K) := fun y hy =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ y, hS3_le_K y hy⟩
    have hc := Finset.card_le_card hsub
    rw [hS3_card, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, hK6] at hc
    omega
  -- Every subgroup of order 2 or 4 lies in V (since elements have order ∣ 2 or ∣ 4, never 3)!
  have hleV_of_card_pow2 (K : Subgroup Γ) (hndvd3 : ¬ 3 ∣ Nat.card K) : K ≤ V := by
    intro x hx
    rw [hmemV_iff]
    intro hxS
    have hord3 := hS3_ord x hxS
    have hd : orderOf x ∣ Nat.card K := K.orderOf_dvd_natCard hx
    exact hndvd3 (hord3 ▸ hd)
  -- For any H with |H| = 2: H ≤ V, N_Γ(H) = V, and [H, Γ] = {H, V, ⊤}.
  have horder2_props (H : Subgroup Γ) (hH2 : Nat.card H = 2) :
      H ≤ V ∧ Subgroup.normalizer (H : Set Γ) = V ∧
      ∀ K : Subgroup Γ, H ≤ K → K = H ∨ K = V ∨ K = ⊤ := by
    have hHV : H ≤ V := hleV_of_card_pow2 H (by rw [hH2]; decide)
    have hKcases (K : Subgroup Γ) (hHK : H ≤ K) : K = H ∨ K = V ∨ K = ⊤ := by
      have hd1 : 2 ∣ Nat.card K := hH2 ▸ Subgroup.card_dvd_of_le hHK
      have hd2 : Nat.card K ∣ 12 := hΓ ▸ Subgroup.card_subgroup_dvd_card K
      have hKne6 := hno6 K
      have hKpos : 0 < Nat.card K := Nat.card_pos
      have hK_le : Nat.card K ≤ 12 := Nat.le_of_dvd (by decide) hd2
      have hK_opts : Nat.card K = 2 ∨ Nat.card K = 4 ∨ Nat.card K = 12 := by
        obtain ⟨m, hm⟩ := hd1
        have hm6 : m ∣ 6 := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) (hm ▸ hd2)
        have hm_le : m ≤ 6 := Nat.le_of_dvd (by decide) hm6
        have hm_pos : 0 < m := by omega
        interval_cases m <;> simp_all
      rcases hK_opts with h2 | h4 | h12
      · left; exact (Subgroup.eq_of_le_of_card_ge hHK (by rw [h2, hH2])).symm
      · right; left
        exact Subgroup.eq_of_le_of_card_ge (hleV_of_card_pow2 K (by rw [h4]; decide)) (by rw [h4, hVcard])
      · right; right; exact Subgroup.eq_top_of_card_eq K (h12.trans hΓ.symm)
    -- Show V ≤ normalizer H (since |V| = 4 so [V : H] = 2 => H ⊴ V!)
    have hVleN : V ≤ Subgroup.normalizer (H : Set Γ) := by
      have hidx2 : (H.subgroupOf V).index = 2 := by
        have hm := (H.subgroupOf V).card_mul_index
        have hc : Nat.card (H.subgroupOf V) = 2 := by
          rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hHV).toEquiv, hH2]
        rw [hc, hVcard] at hm; omega
      have hnormV := normal_of_index_two (H.subgroupOf V) hidx2
      intro v hv
      rw [Subgroup.mem_normalizer_iff]
      intro h; constructor
      · intro hh; exact hnormV.conj_mem ⟨h, hHV hh⟩ hh ⟨v, hv⟩
      · intro hconj
        have hinv := hnormV.conj_mem ⟨v * h * v⁻¹, hHV hconj⟩ hconj ⟨v⁻¹, V.inv_mem hv⟩
        have heq : v⁻¹ * (v * h * v⁻¹) * (v⁻¹)⁻¹ = h := by group
        exact heq ▸ hinv
    -- Show normalizer H ≠ ⊤ (if H ⊴ Γ, then H ⊔ P has order 6, contradicting hno6!)
    have hNneTop : Subgroup.normalizer (H : Set Γ) ≠ ⊤ := by
      intro htop
      have hHnorm : H.Normal := Subgroup.normalizer_eq_top_iff.mp htop
      let P : Sylow 3 Γ := default
      have hHP_disj : H ⊓ (P : Subgroup Γ) = ⊥ := by
        have hd1 : Nat.card (H ⊓ (P : Subgroup Γ) : Subgroup Γ) ∣ 2 := by
          have h := Subgroup.card_dvd_of_le (inf_le_left : H ⊓ (P : Subgroup Γ) ≤ H)
          rwa [hH2] at h
        have hd2 : Nat.card (H ⊓ (P : Subgroup Γ) : Subgroup Γ) ∣ 3 := by
          have h := Subgroup.card_dvd_of_le (inf_le_right : H ⊓ (P : Subgroup Γ) ≤ P)
          rwa [hSyl3_card P] at h
        have h1 : Nat.card (H ⊓ (P : Subgroup Γ) : Subgroup Γ) = 1 :=
          Nat.dvd_one.mp (Nat.dvd_gcd hd1 hd2)
        exact Subgroup.card_eq_one.mp h1
      have hHP_card : Nat.card ((P : Subgroup Γ) ⊔ H : Subgroup Γ) = 6 := by
        have hm := map_index_mul_card_of_disj H (P : Subgroup Γ) (by rw [inf_comm]; exact hHP_disj)
        have hPidx : (P : Subgroup Γ).index = 4 := by
          have := (P : Subgroup Γ).card_mul_index; rw [hSyl3_card P, hΓ] at this; omega
        have hsup_idx : ((P : Subgroup Γ) ⊔ H).index = 2 := by
          have hcomap : ((P : Subgroup Γ).map (QuotientGroup.mk' H)).comap (QuotientGroup.mk' H) =
              (P : Subgroup Γ) ⊔ H := by
            rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk']
          rw [← hcomap, Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective H)]
          rw [hH2, hPidx] at hm; omega
        have := ((P : Subgroup Γ) ⊔ H).card_mul_index
        rw [hsup_idx, hΓ] at this; omega
      exact hno6 ((P : Subgroup Γ) ⊔ H) hHP_card
    have hNeqV : Subgroup.normalizer (H : Set Γ) = V := by
      rcases hKcases (Subgroup.normalizer (H : Set Γ)) Subgroup.le_normalizer with hH' | hV' | hTop'
      · exfalso
        have h4le2 := Subgroup.card_le_of_le (hH' ▸ hVleN)
        rw [hVcard, hH2] at h4le2; omega
      · exact hV'
      · exact absurd hTop' hNneTop
    exact ⟨hHV, hNeqV, hKcases⟩
  refine ⟨⟨V, hVnorm, hVcard, hno6, horder2_props⟩, ?_⟩
  -- Now bound Nat.card (Subgroup Γ) ≤ 10!
  -- Every K ≤ Γ has |K| ∈ {1, 2, 3, 4, 12}:
  --   |K| ∈ {1, 2, 4} => K ≤ V (at most |Subgroup V| ≤ 5 subgroups since |V| = 4!)
  --   |K| = 3 => K ∈ Sylow 3 Γ (4 subgroups)
  --   |K| = 12 => K = ⊤ (1 subgroup)
  -- Total ≤ 5 + 4 + 1 = 10!
  have hSubV : Nat.card (Subgroup V) ≤ 5 := by
    have hbot : (⊥ : Subgroup V).index = 4 := by rw [Subgroup.index_bot, hVcard]
    let e : Subgroup V ≃ {K : Subgroup V // (⊥ : Subgroup V) ≤ K} :=
      { toFun := fun K => ⟨K, bot_le⟩, invFun := fun K => K.val,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [Nat.card_congr e]
    exact (card_interval_p2 (⊥ : Subgroup V) Nat.prime_two (by rw [hbot]; norm_num)).2
  let f : Subgroup Γ → Subgroup V ⊕ Sylow 3 Γ ⊕ Unit := fun K =>
    if h1 : K ≤ V then Sum.inl (K.subgroupOf V)
    else if h2 : Nat.card K = 3 then Sum.inr (Sum.inl (Sylow.ofCard K (by rw [h2, hfac3, pow_one])))
    else Sum.inr (Sum.inr ())
  have hf : Function.Injective f := by
    intro K₁ K₂ he
    have htop_of (K : Subgroup Γ) (h1 : ¬ K ≤ V) (h2 : Nat.card K ≠ 3) : K = ⊤ := by
      have hd : Nat.card K ∣ 12 := hΓ ▸ Subgroup.card_subgroup_dvd_card K
      have h3dvd : 3 ∣ Nat.card K := by
        by_contra hnd; exact h1 (hleV_of_card_pow2 K hnd)
      have hne6 := hno6 K
      obtain ⟨m, hm⟩ := h3dvd
      have hm4 : m ∣ 4 := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) (hm ▸ hd)
      have hm_le : m ≤ 4 := Nat.le_of_dvd (by decide) hm4
      have hm_pos : 0 < m := by have := Nat.card_pos (α := K); omega
      interval_cases m
      · exact absurd (by omega) h2
      · exact absurd (by omega) hne6
      · exfalso; revert hm4; decide
      · exact Subgroup.eq_top_of_card_eq K (by omega)
    dsimp only [f] at he
    split_ifs at he <;> try (exfalso; simp at he; done)
    · have hsub := Subgroup.subgroupOf_inj.mp (Sum.inl.inj he)
      rwa [inf_eq_left.mpr ‹K₁ ≤ V›, inf_eq_left.mpr ‹K₂ ≤ V›] at hsub
    · exact congrArg (fun S : Sylow 3 Γ => (S : Subgroup Γ)) (Sum.inl.inj (Sum.inr.inj he))
    · exact (htop_of K₁ ‹¬ K₁ ≤ V› ‹Nat.card K₁ ≠ 3›).trans (htop_of K₂ ‹¬ K₂ ≤ V› ‹Nat.card K₂ ≠ 3›).symm
  have hle := Nat.card_le_card_of_injective f hf
  rw [Nat.card_sum, Nat.card_sum, hn3, Nat.card_unique (α := Unit)] at hle
  omega

/-- Any group of order `12` has at most `16` subgroups. -/
lemma card_subgroup_order12 {Γ : Type} [Group Γ] [Finite Γ] (hΓ : Nat.card Γ = 12) :
    Nat.card (Subgroup Γ) ≤ 16 := by
  classical
  have h3 : Nat.Prime 3 := by decide
  let : Fact (Nat.Prime 3) := ⟨h3⟩
  have hn3_dvd : Nat.card (Sylow 3 Γ) ∣ 4 := by
    obtain ⟨Q₀⟩ := (inferInstance : Nonempty (Sylow 3 Γ))
    have h1 : Nat.card (Sylow 3 Γ) ∣ 12 := hΓ ▸ (Q₀.card_eq_index_normalizer ▸ Subgroup.index_dvd_card _)
    have hcop : Nat.Coprime (Nat.card (Sylow 3 Γ)) 3 :=
      (h3.coprime_iff_not_dvd.mpr (not_dvd_card_sylow 3 Γ)).symm
    exact hcop.dvd_of_dvd_mul_right (show Nat.card (Sylow 3 Γ) ∣ 4 * 3 from h1)
  have hn3_mod : Nat.card (Sylow 3 Γ) ≡ 1 [MOD 3] := card_sylow_modEq_one 3 Γ
  have hn3_le : Nat.card (Sylow 3 Γ) ≤ 4 := Nat.le_of_dvd (by decide) hn3_dvd
  have hn3_pos : 0 < Nat.card (Sylow 3 Γ) := Nat.card_pos
  have hn3_cases : Nat.card (Sylow 3 Γ) = 1 ∨ Nat.card (Sylow 3 Γ) = 4 := by
    interval_cases h : Nat.card (Sylow 3 Γ)
    · left; rfl
    · exfalso; revert hn3_mod; decide
    · exfalso; revert hn3_mod; decide
    · right; rfl
  rcases hn3_cases with h1 | h4
  · let Q0 : Sylow 3 Γ := default
    have : Subsingleton (Sylow 3 Γ) := Finite.card_le_one_iff_subsingleton.mp h1.le
    have hQnorm : (Q0 : Subgroup Γ).Normal := by
      have : Subgroup.normalizer (Q0 : Set Γ) = ⊤ := by
        apply Subgroup.index_eq_one.mp
        rw [← Q0.card_eq_index_normalizer, h1]
      exact Subgroup.normalizer_eq_top_iff.mp this
    have hQcard : Nat.card (Q0 : Subgroup Γ) = 3 := by
      rw [Q0.card_eq_multiplicity, hΓ, nat_factorization_eq (k := 1) h3 (by decide) (by decide) (by decide), pow_one]
    have hC2 : (Subgroup.centralizer ((Q0 : Subgroup Γ) : Set Γ)).index ≤ 2 :=
      Nat.le_of_dvd (by decide) (centralizer_normal_and_index_dvd_pred (Q0 : Subgroup Γ) h3 hQcard).2
    let e : Subgroup Γ ≃ {K : Subgroup Γ // (⊥ : Subgroup Γ) ≤ K} :=
      { toFun := fun K => ⟨K, bot_le⟩, invFun := fun K => K.val,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [Nat.card_congr e]
    exact normal_prime_order_bound_4q (Q0 : Subgroup Γ) h3 (by decide) hQcard ⊥ (by simp)
      (by rw [Subgroup.index_bot, hΓ]) hC2
  · exact (card_subgroup_order12_n3_4 hΓ h4).2.trans (by omega)

/-- Any group of order `24` has at most `54` subgroups. -/
lemma card_subgroup_order24 {Γ : Type} [Group Γ] [Finite Γ] (hΓ : Nat.card Γ = 24) :
    Nat.card (Subgroup Γ) ≤ 54 := by
  classical
  have h3 : Nat.Prime 3 := by decide
  let : Fact (Nat.Prime 3) := ⟨h3⟩
  have hn3_dvd : Nat.card (Sylow 3 Γ) ∣ 8 := by
    obtain ⟨Q₀⟩ := (inferInstance : Nonempty (Sylow 3 Γ))
    have h1 : Nat.card (Sylow 3 Γ) ∣ 24 := hΓ ▸ (Q₀.card_eq_index_normalizer ▸ Subgroup.index_dvd_card _)
    have hcop : Nat.Coprime (Nat.card (Sylow 3 Γ)) 3 :=
      (h3.coprime_iff_not_dvd.mpr (not_dvd_card_sylow 3 Γ)).symm
    exact hcop.dvd_of_dvd_mul_right (show Nat.card (Sylow 3 Γ) ∣ 8 * 3 from h1)
  have hn3_mod : Nat.card (Sylow 3 Γ) ≡ 1 [MOD 3] := card_sylow_modEq_one 3 Γ
  have hn3_le : Nat.card (Sylow 3 Γ) ≤ 8 := Nat.le_of_dvd (by decide) hn3_dvd
  have hn3_pos : 0 < Nat.card (Sylow 3 Γ) := Nat.card_pos
  have hn3_cases : Nat.card (Sylow 3 Γ) = 1 ∨ Nat.card (Sylow 3 Γ) = 4 := by
    interval_cases h : Nat.card (Sylow 3 Γ)
    · left; rfl
    · exfalso; revert hn3_mod; decide
    · exfalso; revert hn3_mod; decide
    · right; rfl
    · exfalso; revert hn3_dvd; decide
    · exfalso; revert hn3_dvd; decide
    · exfalso; revert hn3_dvd; decide
    · exfalso; revert hn3_mod; decide
  rcases hn3_cases with h1 | h4
  · let Q0 : Sylow 3 Γ := default
    have hQnorm : (Q0 : Subgroup Γ).Normal := by
      apply Subgroup.normalizer_eq_top_iff.mp
      change Subgroup.normalizer (Q0 : Set Γ) = ⊤
      apply Subgroup.index_eq_one.mp
      rw [← Q0.card_eq_index_normalizer, h1]
    have hQcard : Nat.card (Q0 : Subgroup Γ) = 3 := by
      rw [Q0.card_eq_multiplicity, hΓ, nat_factorization_eq (k := 1) h3 (by decide) (by decide) (by decide), pow_one]
    have hC2 : (Subgroup.centralizer ((Q0 : Subgroup Γ) : Set Γ)).index ≤ 2 :=
      Nat.le_of_dvd (by decide) (centralizer_normal_and_index_dvd_pred (Q0 : Subgroup Γ) h3 hQcard).2
    let e : Subgroup Γ ≃ {K : Subgroup Γ // (⊥ : Subgroup Γ) ≤ K} :=
      { toFun := fun K => ⟨K, bot_le⟩, invFun := fun K => K.val,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [Nat.card_congr e]
    exact normal_prime_order_bound_8q (Q0 : Subgroup Γ) h3 (by decide) hQcard ⊥ (by simp)
      (by rw [Subgroup.index_bot, hΓ]) hC2
  · -- n_3 = 4: conjugation action φ : Γ →* Perm (Sylow 3 Γ)
    let φ : Γ →* Equiv.Perm (Sylow 3 Γ) := MulAction.toPermHom Γ (Sylow 3 Γ)
    let K := φ.ker
    have : K.Normal := MonoidHom.normal_ker φ
    let Q0 : Sylow 3 Γ := default
    have hfac3_24 : (24 : ℕ).factorization 3 = 1 := nat_factorization_eq h3 (by decide) (by decide) (by decide)
    have hQ0_card : Nat.card (Q0 : Subgroup Γ) = 3 := by rw [Q0.card_eq_multiplicity, hΓ, hfac3_24, pow_one]
    have hKleN : K ≤ Subgroup.normalizer (Q0 : Set Γ) := by
      intro g hg
      have hfix : g • Q0 = Q0 := by
        have h1 : φ g = 1 := hg
        exact congrArg (fun f : Equiv.Perm (Sylow 3 Γ) => f Q0) h1
      exact Sylow.smul_eq_iff_mem_normalizer.mp hfix
    have hN_card : Nat.card (Subgroup.normalizer (Q0 : Set Γ)) = 6 := by
      have hm := (Subgroup.normalizer (Q0 : Set Γ)).card_mul_index
      rw [← Q0.card_eq_index_normalizer, h4, hΓ] at hm; omega
    have hK_dvd6 : Nat.card K ∣ 6 := hN_card ▸ Subgroup.card_dvd_of_le hKleN
    -- 3 ∤ |K| (otherwise Q0 ≤ K, so Q0 fixes ALL 4 Sylow 3-subgroups, making Q0 normal in Q0 ⊔ Q1 ... wait: Q0 is unique Sylow 3 of normalizer Q1 => Q0 = Q1!)
    have h3ndvdK : ¬ 3 ∣ Nat.card K := by
      intro h3K
      obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := K) 3 h3K
      have hxp : IsPGroup 3 (Subgroup.zpowers (x : Γ)) :=
        IsPGroup.iff_card.mpr ⟨1, by rw [Nat.card_zpowers, orderOf_coe, hx, pow_one]⟩
      obtain ⟨P, hP⟩ := hxp.exists_le_sylow
      have hP_card : Nat.card (P : Subgroup Γ) = 3 := by rw [P.card_eq_multiplicity, hΓ, hfac3_24, pow_one]
      have hPeq : (P : Subgroup Γ) = Subgroup.zpowers (x : Γ) :=
        (Subgroup.eq_of_le_of_card_ge hP (by rw [Nat.card_zpowers, orderOf_coe, hx, hP_card])).symm
      have hPleK : (P : Subgroup Γ) ≤ K := by rw [hPeq, Subgroup.zpowers_le]; exact x.property
      -- For every Q : Sylow 3 Γ, P ≤ K ≤ normalizer Q, so P ⊓ Q = P (by IsPGroup.inf_normalizer_sylow), hence P = Q!
      have hall : ∀ Q : Sylow 3 Γ, P = Q := fun Q => by
        have hPleN : (P : Subgroup Γ) ≤ Subgroup.normalizer (Q : Set Γ) := fun g hg => by
          have h1 : φ g = 1 := hPleK hg
          exact Sylow.smul_eq_iff_mem_normalizer.mp (congrArg (fun f : Equiv.Perm (Sylow 3 Γ) => f Q) h1)
        have hinf := P.isPGroup'.inf_normalizer_sylow Q
        rw [inf_eq_left.mpr hPleN] at hinf
        have hPleQ : (P : Subgroup Γ) ≤ Q := hinf ▸ inf_le_right
        exact Sylow.ext (Subgroup.eq_of_le_of_card_ge hPleQ (by rw [hP_card, Q.card_eq_multiplicity, hΓ, hfac3_24, pow_one]))
      have : Subsingleton (Sylow 3 Γ) := ⟨fun a b => (hall a).symm.trans (hall b)⟩
      rw [Nat.card_unique] at h4; omega
    have hK_cases : Nat.card K = 1 ∨ Nat.card K = 2 := by
      have hle : Nat.card K ≤ 6 := Nat.le_of_dvd (by decide) hK_dvd6
      have hpos : 0 < Nat.card K := Nat.card_pos
      interval_cases h : Nat.card K
      · left; rfl
      · right; rfl
      · exact absurd (by decide) h3ndvdK
      · exfalso; revert hK_dvd6; decide
      · exfalso; revert hK_dvd6; decide
      · exact absurd (by decide) h3ndvdK
    rcases hK_cases with hK1 | hK2
    · -- |K| = 1 => φ is injective, hence bijective onto Perm (Sylow 3 Γ) (order 24)!
      have hKbot : K = ⊥ := Subgroup.card_eq_one.mp hK1
      have hφinj : Function.Injective φ := φ.ker_eq_bot_iff.mp hKbot
      let : Fintype (Sylow 3 Γ) := Fintype.ofFinite _
      have hPerm_card : Nat.card (Equiv.Perm (Sylow 3 Γ)) = 24 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_perm, ← Nat.card_eq_fintype_card, h4]; decide
      have hφsurj : Function.Surjective φ := by
        let : Fintype Γ := Fintype.ofFinite _
        exact ((Fintype.bijective_iff_injective_and_card φ).mpr
          ⟨hφinj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hΓ, hPerm_card]⟩).2
      let sgn : Γ →* ℤˣ := Equiv.Perm.sign.comp φ
      let M := sgn.ker
      have : M.Normal := MonoidHom.normal_ker sgn
      -- sgn is surjective since |Sylow 3 Γ| = 4 ≥ 2, so M.index = 2 and |M| = 12!
      have hsgn_surj : Function.Surjective sgn := by
        have h2 : ∃ a b : Sylow 3 Γ, a ≠ b := by
          by_contra h; push Not at h
          have : Subsingleton (Sylow 3 Γ) := ⟨h⟩
          rw [Nat.card_unique] at h4; omega
        obtain ⟨a, b, hab⟩ := h2
        obtain ⟨g, hg⟩ := hφsurj (Equiv.swap a b)
        intro u
        rcases Int.units_eq_one_or u with rfl | rfl
        · exact ⟨1, map_one sgn⟩
        · exact ⟨g, by change Equiv.Perm.sign (φ g) = -1; rw [hg, Equiv.Perm.sign_swap hab]⟩
      have hMidx : M.index = 2 := by
        have heq := QuotientGroup.quotientKerEquivOfSurjective sgn hsgn_surj
        change Nat.card (Γ ⧸ M) = 2
        rw [Nat.card_congr heq.toEquiv, card_int_units]
      have hMcard : Nat.card M = 12 := by have := M.card_mul_index; rw [hMidx, hΓ] at this; omega
      have hfac3M : (Nat.card M).factorization 3 = 1 := by
        rw [hMcard]; exact nat_factorization_eq h3 (by decide) (by decide) (by decide)
      have hfac2M : (Nat.card M).factorization 2 = 2 := by
        rw [hMcard]; exact nat_factorization_eq Nat.prime_two (by decide) (by decide) (by decide)
      -- Every Sylow 3-subgroup of Γ lies in M (order 3 is odd => sign = 1!), so n_3(M) = 4!
      have hSyl_le_M (P : Sylow 3 Γ) : (P : Subgroup Γ) ≤ M := by
        intro x hx
        have hord : orderOf x ∣ 3 := by
          have h := (P : Subgroup Γ).orderOf_dvd_natCard hx
          rwa [P.card_eq_multiplicity, hΓ, hfac3_24, pow_one] at h
        have hx3 : x ^ 3 = 1 := orderOf_dvd_iff_pow_eq_one.mp hord
        have h1 : (sgn x) ^ 3 = 1 := by rw [← map_pow, hx3, map_one]
        rcases Int.units_eq_one_or (sgn x) with h | h
        · exact h
        · exfalso; rw [h] at h1; revert h1; decide
      have hn3M : Nat.card (Sylow 3 M) = 4 := by
        let fM : Sylow 3 Γ → Sylow 3 M := fun P =>
          Sylow.ofCard ((P : Subgroup Γ).subgroupOf M) (by
            rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe (hSyl_le_M P)).toEquiv,
              P.card_eq_multiplicity, hΓ, hfac3_24, hfac3M])
        have hfM : Function.Injective fM := fun P₁ P₂ he => by
          have hsub := Subgroup.subgroupOf_inj.mp (congrArg (fun S : Sylow 3 M => (S : Subgroup M)) he)
          rw [inf_eq_left.mpr (hSyl_le_M P₁), inf_eq_left.mpr (hSyl_le_M P₂)] at hsub
          exact Sylow.ext hsub
        have hge : 4 ≤ Nat.card (Sylow 3 M) := h4 ▸ Nat.card_le_card_of_injective fM hfM
        have hdvd : Nat.card (Sylow 3 M) ∣ 4 := by
          obtain ⟨P₀⟩ := (inferInstance : Nonempty (Sylow 3 M))
          have h1 : Nat.card (Sylow 3 M) ∣ 12 := hMcard ▸ (P₀.card_eq_index_normalizer ▸ Subgroup.index_dvd_card _)
          have hcop : Nat.Coprime (Nat.card (Sylow 3 M)) 3 :=
            (h3.coprime_iff_not_dvd.mpr (not_dvd_card_sylow 3 M)).symm
          exact hcop.dvd_of_dvd_mul_right (show Nat.card (Sylow 3 M) ∣ 4 * 3 from h1)
        exact le_antisymm (Nat.le_of_dvd (by decide) hdvd) hge
      -- Apply card_subgroup_order12_n3_4 to M!
      obtain ⟨⟨VM, _, hVMcard, hno6M, _⟩, hSubM⟩ := card_subgroup_order12_n3_4 hMcard hn3M
      -- Partition Subgroup Γ via M (index 2):
      --   |[⊥, Γ]| = ∑_{U ≤ M} (1 + f_out(U))!
      --   |U| = 12 (1): f_out ≤ 1 => ≤ 2
      --   |U| = 4 (1, VM): f_out ≤ [M:U] = 3 => ≤ 4
      --   |U| = 3 (4, Sylow 3): N_M(U) = U (since [M:N_M(U)] = n_3(M) = 4, so |N_M(U)| = 3 = |U|!), so f_out ≤ 1 => 4*2 = 8
      --   |U| = 2 (≤ 3): f_out ≤ [M:U] = 6 => ≤ 3*7 = 21
      --   |U| = 1 (1, ⊥): f_out ≤ 12 => ≤ 13
      --   Total ≤ 2 + 4 + 8 + 21 + 13 = 48 ≤ 54!
      let e0 : Subgroup Γ ≃ {K : Subgroup Γ // (⊥ : Subgroup Γ) ≤ K} :=
        { toFun := fun K => ⟨K, bot_le⟩, invFun := fun K => K.val,
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      let : Fintype {U : Subgroup Γ // (⊥ : Subgroup Γ) ≤ U ∧ U ≤ M} := Fintype.ofFinite _
      rw [Nat.card_congr e0, normal_prime_index_interval_sum M ⊥ bot_le]
      -- Transfer sum to Subgroup M via intervalSubgroupOfEquiv
      let eM : {U : Subgroup Γ // (⊥ : Subgroup Γ) ≤ U ∧ U ≤ M} ≃ Subgroup M :=
        { toFun := fun U => U.val.subgroupOf M
          invFun := fun U => ⟨U.map M.subtype, bot_le, fun _ ⟨x, _, hx⟩ => hx ▸ x.property⟩
          left_inv := fun U => Subtype.ext (by
            ext g; simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, Subgroup.coe_subtype]
            exact ⟨fun ⟨x, hx, hxg⟩ => hxg ▸ hx, fun hg => ⟨⟨g, U.property.2 hg⟩, hg, rfl⟩⟩)
          right_inv := fun U => by
            ext ⟨g, hg⟩; simp only [Subgroup.mem_subgroupOf, Subgroup.mem_map, Subgroup.coe_subtype]
            exact ⟨fun ⟨⟨a, _⟩, ha, hax⟩ => by dsimp only at hax; subst hax; exact ha,
              fun hgU => ⟨⟨g, hg⟩, hgU, rfl⟩⟩ }
      -- Bound each term by a function of Nat.card U!
      have hterm (U : {U : Subgroup Γ // (⊥ : Subgroup Γ) ≤ U ∧ U ≤ M}) :
          1 + Nat.card {K : Subgroup Γ // K ⊓ M = U.val ∧ ¬ K ≤ M} ≤
            if Nat.card U.val = 12 then 2
            else if Nat.card U.val = 4 then 4
            else if Nat.card U.val = 3 then 2
            else if Nat.card U.val = 2 then 7
            else 13 := by
        have hfib := normal_prime_index_fiber_le_normalizer M Nat.prime_two hMidx U.val U.property.2
        have hUcard : Nat.card U.val = Nat.card (U.val.subgroupOf M) :=
          (Nat.card_congr (Subgroup.subgroupOfEquivOfLe U.property.2).toEquiv).symm
        have hUidx : U.val.relIndex M * Nat.card U.val = 12 := by
          rw [mul_comm, hUcard, ← hMcard]; exact Subgroup.card_mul_index (U.val.subgroupOf M)
        have hle_rel : U.val.relIndex (Subgroup.normalizer (U.val : Set Γ) ⊓ M) ≤ U.val.relIndex M := by
          have hm := Subgroup.relIndex_mul_relIndex U.val
            (Subgroup.normalizer (U.val : Set Γ) ⊓ M) M
            (le_inf Subgroup.le_normalizer U.property.2) inf_le_right
          have hpos : 0 < (Subgroup.normalizer (U.val : Set Γ) ⊓ M).relIndex M :=
            Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
          calc U.val.relIndex _ ≤ U.val.relIndex _ * _ := Nat.le_mul_of_pos_right _ hpos
            _ = U.val.relIndex M := hm
        split_ifs with h12 h4' h3' h2'
        · rw [h12] at hUidx; omega
        · rw [h4'] at hUidx; omega
        · -- |U| = 3: U.subgroupOf M is a Sylow 3-subgroup of M, so its normalizer in M has order 12/4 = 3 = |U|!
          let UM := U.val.subgroupOf M
          have hUM3 : Nat.card UM = 3 := by rw [← hUcard, h3']
          let P : Sylow 3 M := Sylow.ofCard UM (by rw [hUM3, hfac3M, pow_one])
          have hNidx : (Subgroup.normalizer (UM : Set M)).index = 4 := by
            change (Subgroup.normalizer (P : Set M)).index = 4
            rw [← P.card_eq_index_normalizer, hn3M]
          have hNcard : Nat.card (Subgroup.normalizer (UM : Set M)) = 3 := by
            have := (Subgroup.normalizer (UM : Set M)).card_mul_index
            rw [hNidx, hMcard] at this; omega
          have hNeq : Subgroup.normalizer (UM : Set M) = UM :=
            (Subgroup.eq_of_le_of_card_ge Subgroup.le_normalizer (by rw [hUM3, hNcard])).symm
          have hN_le : (Subgroup.normalizer (U.val : Set Γ) ⊓ M).subgroupOf M ≤ UM := by
            rw [← hNeq]; intro m hm
            rw [Subgroup.mem_normalizer_iff]; intro x
            have h1 := (Subgroup.mem_normalizer_iff.mp hm.1 x.val)
            exact h1
          have hNM_eq : Subgroup.normalizer (U.val : Set Γ) ⊓ M = U.val := by
            apply le_antisymm
            · intro g hg; exact hN_le (show (⟨g, hg.2⟩ : M) ∈ (Subgroup.normalizer (U.val : Set Γ) ⊓ M).subgroupOf M from hg)
            · exact le_inf Subgroup.le_normalizer U.property.2
          rw [hNM_eq, Subgroup.relIndex_self] at hfib; omega
        · rw [h2'] at hUidx; omega
        · have : U.val.relIndex M ≤ 12 := by
            have := Nat.card_pos (α := U.val); nlinarith
          omega
      -- Now sum the RHS over Subgroup M (via eM), counting how many U ≤ M have each cardinality!
      let : Fintype (Subgroup M) := Fintype.ofFinite _
      let w (K : Subgroup M) : ℕ :=
        if Nat.card K = 12 then 2
        else if Nat.card K = 4 then 4
        else if Nat.card K = 3 then 2
        else if Nat.card K = 2 then 7
        else 13
      have hsum_le : (∑ U : {U : Subgroup Γ // (⊥ : Subgroup Γ) ≤ U ∧ U ≤ M},
          (1 + Nat.card {K : Subgroup Γ // K ⊓ M = U.val ∧ ¬ K ≤ M})) ≤
          ∑ K : Subgroup M, w K := by
        calc _ ≤ ∑ U : {U : Subgroup Γ // (⊥ : Subgroup Γ) ≤ U ∧ U ≤ M}, w (eM U) := by
              refine Finset.sum_le_sum fun U _ => ?_
              have hUc : Nat.card (eM U) = Nat.card U.val :=
                Nat.card_congr (Subgroup.subgroupOfEquivOfLe U.property.2).toEquiv
              simpa only [w, hUc] using hterm U
          _ = ∑ K : Subgroup M, w K := Fintype.sum_equiv eM _ _ (fun _ => rfl)
      refine hsum_le.trans ?_
      -- Partition Finset.univ : Finset (Subgroup M) by card ∈ {1, 2, 3, 4, 12}
      let S1 := (Finset.univ : Finset (Subgroup M)).filter (fun K : Subgroup M => Nat.card ↥K = 1)
      let S2 := (Finset.univ : Finset (Subgroup M)).filter (fun K : Subgroup M => Nat.card ↥K = 2)
      let S3 := (Finset.univ : Finset (Subgroup M)).filter (fun K : Subgroup M => Nat.card ↥K = 3)
      let S4 := (Finset.univ : Finset (Subgroup M)).filter (fun K : Subgroup M => Nat.card ↥K = 4)
      let S12 := (Finset.univ : Finset (Subgroup M)).filter (fun K : Subgroup M => Nat.card ↥K = 12)
      have hcard_opts (K : Subgroup M) :
          Nat.card K = 1 ∨ Nat.card K = 2 ∨ Nat.card K = 3 ∨ Nat.card K = 4 ∨ Nat.card K = 12 := by
        have hd : Nat.card K ∣ 12 := hMcard ▸ Subgroup.card_subgroup_dvd_card K
        have hne6 := hno6M K
        have hle := Nat.le_of_dvd (by decide) hd
        have hpos : 0 < Nat.card K := Nat.card_pos
        interval_cases h : Nat.card K
        · left; rfl
        · right; left; rfl
        · right; right; left; rfl
        · right; right; right; left; rfl
        · exfalso; revert hd; decide
        · exact absurd rfl hne6
        · exfalso; revert hd; decide
        · exfalso; revert hd; decide
        · exfalso; revert hd; decide
        · exfalso; revert hd; decide
        · exfalso; revert hd; decide
        · right; right; right; right; rfl
      have hc1 : S1.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb =>
        (Subgroup.card_eq_one.mp (Finset.mem_filter.mp ha).2).trans
          (Subgroup.card_eq_one.mp (Finset.mem_filter.mp hb).2).symm
      have hc12 : S12.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb =>
        (Subgroup.eq_top_of_card_eq a ((Finset.mem_filter.mp ha).2.trans hMcard.symm)).trans
          (Subgroup.eq_top_of_card_eq b ((Finset.mem_filter.mp hb).2.trans hMcard.symm)).symm
      have hc4 : S4.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
        -- Unique Sylow 2-subgroup in M since VM ⊴ M!
        have ha4 : Nat.card a = 4 := (Finset.mem_filter.mp ha).2
        have hb4 : Nat.card b = 4 := (Finset.mem_filter.mp hb).2
        let SA : Sylow 2 M := Sylow.ofCard a (by rw [ha4, hfac2M]; norm_num)
        let SB : Sylow 2 M := Sylow.ofCard b (by rw [hb4, hfac2M]; norm_num)
        let SVM : Sylow 2 M := Sylow.ofCard VM (by rw [hVMcard, hfac2M]; norm_num)
        have huniq (S : Sylow 2 M) : S = SVM := by
          obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq M SVM S
          exact Sylow.smul_eq_iff_mem_normalizer.mpr (by
            change g ∈ Subgroup.normalizer (VM : Set M)
            rw [Subgroup.normalizer_eq_top_iff.mpr ‹VM.Normal›]; trivial)
        exact congrArg (fun S : Sylow 2 M => (S : Subgroup M)) ((huniq SA).trans (huniq SB).symm)
      have hc3 : S3.card ≤ 4 := by
        let g : {K : Subgroup M // Nat.card K = 3} → Sylow 3 M := fun K =>
          Sylow.ofCard K.val (by rw [K.property, hfac3M, pow_one])
        have hg : Function.Injective g := fun a b h =>
          Subtype.ext (congrArg (fun S : Sylow 3 M => (S : Subgroup M)) h)
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← hn3M]
        exact Nat.card_le_card_of_injective g hg
      have hc2 : S2.card ≤ 3 := by
        -- Every K of order 2 lies in VM (since VM ⊴ M and |VM| = 4 so all 2-subgroups lie in unique Sylow 2!)
        have hleVM (K : Subgroup M) (hK2 : Nat.card K = 2) : K ≤ VM := by
          have hKp : IsPGroup 2 K := IsPGroup.iff_card.mpr ⟨1, by simpa using hK2⟩
          obtain ⟨S, hKS⟩ := hKp.exists_le_sylow
          let SVM : Sylow 2 M := Sylow.ofCard VM (by rw [hVMcard, hfac2M]; norm_num)
          obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq M SVM S
          have hEq : g • SVM = SVM := Sylow.smul_eq_iff_mem_normalizer.mpr (by
            change g ∈ Subgroup.normalizer (VM : Set M)
            rw [Subgroup.normalizer_eq_top_iff.mpr ‹VM.Normal›]; trivial)
          rw [hEq] at hKS; exact hKS
        let g : {K : Subgroup M // Nat.card K = 2} → {L : Subgroup VM // (⊥ : Subgroup VM) ≤ L ∧ L.index = 2} :=
          fun K => ⟨K.val.subgroupOf VM, bot_le, by
            have hm := (K.val.subgroupOf VM).card_mul_index
            have hc : Nat.card (K.val.subgroupOf VM) = 2 := by
              rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe (hleVM K.val K.property)).toEquiv, K.property]
            rw [hc, hVMcard] at hm; omega⟩
        have hg : Function.Injective g := fun a b h => by
          have hsub := Subgroup.subgroupOf_inj.mp (congrArg Subtype.val h)
          rw [inf_eq_left.mpr (hleVM a.val a.property), inf_eq_left.mpr (hleVM b.val b.property)] at hsub
          exact Subtype.ext hsub
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
        have hbot4 : (⊥ : Subgroup VM).index = 4 := by rw [Subgroup.index_bot, hVMcard]
        exact (Nat.card_le_card_of_injective g hg).trans
          (card_interval_p2 (⊥ : Subgroup VM) Nat.prime_two (by rw [hbot4]; norm_num)).1
      have hunion : S1 ∪ S2 ∪ S3 ∪ S4 ∪ S12 = Finset.univ := by
        ext K; simp only [S1, S2, S3, S4, S12, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]
        rcases hcard_opts K with h | h | h | h | h <;> simp [h]
      have d12 : Disjoint S1 S2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
      have d3 : Disjoint (S1 ∪ S2) S3 := by
        rw [Finset.disjoint_left]; intro K hK hK3
        simp only [S1, S2, S3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hK hK3; omega
      have d4 : Disjoint (S1 ∪ S2 ∪ S3) S4 := by
        rw [Finset.disjoint_left]; intro K hK hK4
        simp only [S1, S2, S3, S4, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hK hK4; omega
      have d5 : Disjoint (S1 ∪ S2 ∪ S3 ∪ S4) S12 := by
        rw [Finset.disjoint_left]; intro K hK hK12
        simp only [S1, S2, S3, S4, S12, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hK hK12; omega
      rw [← hunion, Finset.sum_union d5, Finset.sum_union d4, Finset.sum_union d3, Finset.sum_union d12]
      have s1 : (∑ K ∈ S1, w K) ≤ 13 := by
        calc (∑ K ∈ S1, w K) ≤ ∑ _K ∈ S1, 13 := Finset.sum_le_sum fun K hK => by
                dsimp only [w]; rw [(Finset.mem_filter.mp hK).2]; norm_num
          _ ≤ 13 := by rw [Finset.sum_const, smul_eq_mul]; omega
      have s2 : (∑ K ∈ S2, w K) ≤ 21 := by
        calc (∑ K ∈ S2, w K) ≤ ∑ _K ∈ S2, 7 := Finset.sum_le_sum fun K hK => by
                dsimp only [w]; rw [(Finset.mem_filter.mp hK).2]; norm_num
          _ ≤ 21 := by rw [Finset.sum_const, smul_eq_mul]; omega
      have s3 : (∑ K ∈ S3, w K) ≤ 8 := by
        calc (∑ K ∈ S3, w K) ≤ ∑ _K ∈ S3, 2 := Finset.sum_le_sum fun K hK => by
                dsimp only [w]; rw [(Finset.mem_filter.mp hK).2]; norm_num
          _ ≤ 8 := by rw [Finset.sum_const, smul_eq_mul]; omega
      have s4 : (∑ K ∈ S4, w K) ≤ 4 := by
        calc (∑ K ∈ S4, w K) ≤ ∑ _K ∈ S4, 4 := Finset.sum_le_sum fun K hK => by
                dsimp only [w]; rw [(Finset.mem_filter.mp hK).2]; norm_num
          _ ≤ 4 := by rw [Finset.sum_const, smul_eq_mul]; omega
      have s12 : (∑ K ∈ S12, w K) ≤ 2 := by
        calc (∑ K ∈ S12, w K) ≤ ∑ _K ∈ S12, 2 := Finset.sum_le_sum fun K hK => by
                dsimp only [w]; rw [(Finset.mem_filter.mp hK).2]; norm_num
          _ ≤ 2 := by rw [Finset.sum_const, smul_eq_mul]; omega
      omega
    · -- |K| = 2: quotient Γbar = Γ ⧸ K has order 12 and n_3(Γbar) = 4, so |Subgroup Γbar| ≤ 10,
      -- and each fiber over J ≤ Γbar has size ≤ 1 + 1 * 2^2 = 5 => total ≤ 50 ≤ 54!
      let π := QuotientGroup.mk' K
      have hQbar_card : Nat.card (Γ ⧸ K) = 12 := by
        have hm := K.card_mul_index; rw [hK2, hΓ] at hm; change K.index = 12; omega
      have hn3bar : Nat.card (Sylow 3 (Γ ⧸ K)) = 4 := by
        have hfac3b : (Nat.card (Γ ⧸ K)).factorization 3 = 1 := by
          rw [hQbar_card]; exact nat_factorization_eq h3 (by decide) (by decide) (by decide)
        let g : Sylow 3 Γ → Sylow 3 (Γ ⧸ K) := fun P =>
          Sylow.ofCard ((P : Subgroup Γ).map π) (by
            have hP3 : Nat.card (P : Subgroup Γ) = 3 := by rw [P.card_eq_multiplicity, hΓ, hfac3_24, pow_one]
            have hdisj : (P : Subgroup Γ) ⊓ K = ⊥ := by
              have d1 : Nat.card ((P : Subgroup Γ) ⊓ K : Subgroup Γ) ∣ 3 := by
                have h := Subgroup.card_dvd_of_le (inf_le_left : (P : Subgroup Γ) ⊓ K ≤ P)
                rwa [hP3] at h
              have d2 : Nat.card ((P : Subgroup Γ) ⊓ K : Subgroup Γ) ∣ 2 := by
                have h := Subgroup.card_dvd_of_le (inf_le_right : (P : Subgroup Γ) ⊓ K ≤ K)
                rwa [hK2] at h
              exact Subgroup.card_eq_one.mp (Nat.dvd_one.mp (Nat.dvd_gcd d1 d2))
            have hm := map_index_mul_card_of_disj K (P : Subgroup Γ) hdisj
            have hPidx : (P : Subgroup Γ).index = 8 := by
              have := (P : Subgroup Γ).card_mul_index; rw [hP3, hΓ] at this; omega
            rw [hK2, hPidx] at hm
            have hmap_idx : ((P : Subgroup Γ).map π).index = 4 := by dsimp only [π] at hm ⊢; omega
            have := ((P : Subgroup Γ).map π).card_mul_index
            rw [hmap_idx, hQbar_card] at this
            rw [hfac3b, pow_one]; omega)
        have hg : Function.Injective g := fun P₁ P₂ he => by
          have hmap : (P₁ : Subgroup Γ).map π = (P₂ : Subgroup Γ).map π :=
            congrArg (fun S : Sylow 3 (Γ ⧸ K) => (S : Subgroup (Γ ⧸ K))) he
          have hsup : (P₁ : Subgroup Γ) ⊔ K = (P₂ : Subgroup Γ) ⊔ K := by
            have := congrArg (Subgroup.comap π) hmap
            simpa [π, Subgroup.comap_map_eq, QuotientGroup.ker_mk'] using this
          -- Both P₁, P₂ are Sylow 3-subgroups of P₁ ⊔ K (order 6), which has unique Sylow 3-subgroup!
          have hP13 : Nat.card (P₁ : Subgroup Γ) = 3 := by rw [P₁.card_eq_multiplicity, hΓ, hfac3_24, pow_one]
          have hP23 : Nat.card (P₂ : Subgroup Γ) = 3 := by rw [P₂.card_eq_multiplicity, hΓ, hfac3_24, pow_one]
          have hsup_card : Nat.card ((P₁ : Subgroup Γ) ⊔ K : Subgroup Γ) = 6 := by
            have hdisj : (P₁ : Subgroup Γ) ⊓ K = ⊥ := by
              have d1 : Nat.card ((P₁ : Subgroup Γ) ⊓ K : Subgroup Γ) ∣ 3 := by
                have h := Subgroup.card_dvd_of_le (inf_le_left : (P₁ : Subgroup Γ) ⊓ K ≤ P₁)
                rwa [hP13] at h
              have d2 : Nat.card ((P₁ : Subgroup Γ) ⊓ K : Subgroup Γ) ∣ 2 := by
                have h := Subgroup.card_dvd_of_le (inf_le_right : (P₁ : Subgroup Γ) ⊓ K ≤ K)
                rwa [hK2] at h
              exact Subgroup.card_eq_one.mp (Nat.dvd_one.mp (Nat.dvd_gcd d1 d2))
            have hm := map_index_mul_card_of_disj K (P₁ : Subgroup Γ) hdisj
            have hP1idx : (P₁ : Subgroup Γ).index = 8 := by
              have := (P₁ : Subgroup Γ).card_mul_index; rw [hP13, hΓ] at this; omega
            rw [hK2, hP1idx] at hm
            have hcomap : ((P₁ : Subgroup Γ).map π).comap π = (P₁ : Subgroup Γ) ⊔ K := by
              rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk']
            have hidx : ((P₁ : Subgroup Γ) ⊔ K).index = 4 := by
              rw [← hcomap, Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective K)]
              dsimp only [π] at hm ⊢; omega
            have := ((P₁ : Subgroup Γ) ⊔ K).card_mul_index; rw [hidx, hΓ] at this; omega
          have hP2le : (P₂ : Subgroup Γ) ≤ (P₁ : Subgroup Γ) ⊔ K := hsup ▸ le_sup_left
          let L := ((P₁ : Subgroup Γ) ⊔ K : Subgroup Γ)
          have hfac3L : (Nat.card L).factorization 3 = 1 := by
            rw [hsup_card]; exact nat_factorization_eq h3 (by decide) (by decide) (by decide)
          have hn3L1 : Nat.card (Sylow 3 L) = 1 := by
            obtain ⟨S0⟩ := (inferInstance : Nonempty (Sylow 3 L))
            have hd : Nat.card (Sylow 3 L) ∣ 2 := by
              have h1 : Nat.card (Sylow 3 L) ∣ 6 := hsup_card ▸ (S0.card_eq_index_normalizer ▸ Subgroup.index_dvd_card _)
              have hcop : Nat.Coprime (Nat.card (Sylow 3 L)) 3 :=
                (h3.coprime_iff_not_dvd.mpr (not_dvd_card_sylow 3 L)).symm
              exact hcop.dvd_of_dvd_mul_right (show Nat.card (Sylow 3 L) ∣ 2 * 3 from h1)
            have hmod : Nat.card (Sylow 3 L) ≡ 1 [MOD 3] := card_sylow_modEq_one 3 L
            have hle := Nat.le_of_dvd (by decide) hd
            have hpos : 0 < Nat.card (Sylow 3 L) := Nat.card_pos
            interval_cases h : Nat.card (Sylow 3 L)
            · rfl
            · exfalso; revert hmod; decide
          let S1 : Sylow 3 L := Sylow.ofCard ((P₁ : Subgroup Γ).subgroupOf L) (by
            rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe (le_sup_left : (P₁ : Subgroup Γ) ≤ L)).toEquiv,
              hP13, hfac3L, pow_one])
          let S2 : Sylow 3 L := Sylow.ofCard ((P₂ : Subgroup Γ).subgroupOf L) (by
            rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hP2le).toEquiv, hP23, hfac3L, pow_one])
          have : Subsingleton (Sylow 3 L) := Finite.card_le_one_iff_subsingleton.mp hn3L1.le
          have hsub := Subgroup.subgroupOf_inj.mp (congrArg (fun S : Sylow 3 L => (S : Subgroup L)) (Subsingleton.elim S1 S2))
          rw [inf_eq_left.mpr le_sup_left, inf_eq_left.mpr hP2le] at hsub
          exact Sylow.ext hsub
        have hge : 4 ≤ Nat.card (Sylow 3 (Γ ⧸ K)) := h4 ▸ Nat.card_le_card_of_injective g hg
        have hdvd : Nat.card (Sylow 3 (Γ ⧸ K)) ∣ 4 := by
          obtain ⟨S0⟩ := (inferInstance : Nonempty (Sylow 3 (Γ ⧸ K)))
          have h1 : Nat.card (Sylow 3 (Γ ⧸ K)) ∣ 12 := hQbar_card ▸ (S0.card_eq_index_normalizer ▸ Subgroup.index_dvd_card _)
          have hcop : Nat.Coprime (Nat.card (Sylow 3 (Γ ⧸ K))) 3 :=
            (h3.coprime_iff_not_dvd.mpr (not_dvd_card_sylow 3 (Γ ⧸ K))).symm
          exact hcop.dvd_of_dvd_mul_right (show Nat.card (Sylow 3 (Γ ⧸ K)) ∣ 4 * 3 from h1)
        exact le_antisymm (Nat.le_of_dvd (by decide) hdvd) hge
      have hSubBar : Nat.card (Subgroup (Γ ⧸ K)) ≤ 10 :=
        (card_subgroup_order12_n3_4 hQbar_card hn3bar).2
      have hCK : Subgroup.centralizer (K : Set Γ) = ⊤ := by
        have hd := (centralizer_normal_and_index_dvd_pred K Nat.prime_two hK2).2
        exact Subgroup.index_eq_one.mp (Nat.dvd_one.mp hd)
      let e0 : Subgroup Γ ≃ {H : Subgroup Γ // (⊥ : Subgroup Γ) ≤ H} :=
        { toFun := fun H => ⟨H, bot_le⟩, invFun := fun H => H.val,
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      let : Fintype {J : Subgroup (Γ ⧸ K) // (⊥ : Subgroup Γ).map π ≤ J} := Fintype.ofFinite _
      rw [Nat.card_congr e0, card_interval_by_quotient K ⊥]
      calc (∑ J : {J : Subgroup (Γ ⧸ K) // (⊥ : Subgroup Γ).map π ≤ J}, _)
          ≤ ∑ _J : {J : Subgroup (Γ ⧸ K) // (⊥ : Subgroup Γ).map π ≤ J}, 5 := by
            refine Finset.sum_le_sum fun J _ => ?_
            obtain ⟨hf1, hf2⟩ := prime_order_normal_layer_fiber_bound K Nat.prime_two hK2 ⊥ (by simp) J.val J.property
            rw [hCK, if_pos (Or.inl le_top), one_mul] at hf2
            have hfac_le : (((⊥ : Subgroup Γ).map π).relIndex J.val).factorization 2 ≤ 2 := by
              have hbot_map : (⊥ : Subgroup Γ).map π = ⊥ := Subgroup.map_bot π
              have hrel_eq : ((⊥ : Subgroup Γ).map π).relIndex J.val = Nat.card J.val := by
                generalize J.val = L
                rw [hbot_map]
                change ((⊥ : Subgroup (Γ ⧸ K)).subgroupOf L).index = Nat.card L
                have : (⊥ : Subgroup (Γ ⧸ K)).subgroupOf L = ⊥ := by ext x; simp
                rw [this, Subgroup.index_bot]
              have hd : Nat.card J.val ∣ 12 := hQbar_card ▸ Subgroup.card_subgroup_dvd_card J.val
              have hle := (Nat.factorization_le_iff_dvd (Nat.card_pos.ne') (by decide : 12 ≠ 0)).mpr hd 2
              have h12 : (12 : ℕ).factorization 2 = 2 :=
                nat_factorization_eq Nat.prime_two (by decide) (by decide) (by decide)
              rw [hrel_eq]; omega
            have hpow_le : 2 ^ (((⊥ : Subgroup Γ).map π).relIndex J.val).factorization 2 ≤ 4 := by
              calc 2 ^ _ ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) hfac_le
                _ = 4 := by norm_num
            dsimp only [π] at hf1 hf2 hpow_le ⊢; omega
        _ = Nat.card {J : Subgroup (Γ ⧸ K) // (⊥ : Subgroup Γ).map π ≤ J} * 5 := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
        _ ≤ Nat.card (Subgroup (Γ ⧸ K)) * 5 := by
            apply Nat.mul_le_mul_right
            exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
        _ ≤ 54 := by omega

end SmallGroupBounds

-- ============================================================================
-- Section 5B: Easy Composite Cases (`4*q`, `12`, `2*p^2`, `45`, `30`, `42`)
-- ============================================================================

section EasyCompositeCases

/-- Helper: if `H ⊴ M`, `M ⊴ G`, `M.index = r` prime, `¬ H.Normal`, then fiber over `H` is 0;
    else `N_M(H) < M`, so `[N_M(H) : H]` is a proper divisor of `[M : H]`. -/
lemma fiber_H_proper_divisor_of_not_normal {G : Type*} [Group G] [Finite G]
    (M : Subgroup G) [M.Normal] {r : ℕ} (hr : r.Prime) (hM : M.index = r)
    (H : Subgroup G) (hHM : H ≤ M) (hnot : ¬ H.Normal) :
    Nat.card {K : Subgroup G // K ⊓ M = H ∧ ¬ K ≤ M} = 0 ∨
    (H.relIndex (Subgroup.normalizer (H : Set G) ⊓ M) ∣ H.relIndex M ∧
     H.relIndex (Subgroup.normalizer (H : Set G) ⊓ M) < H.relIndex M ∧
     Nat.card {K : Subgroup G // K ⊓ M = H ∧ ¬ K ≤ M} ≤
       H.relIndex (Subgroup.normalizer (H : Set G) ⊓ M)) := by
  by_cases hMN : M ≤ Subgroup.normalizer (H : Set G)
  · exact Or.inl (normal_prime_index_fiber_zero_of_normal_not_normal M hr hM H hHM hMN hnot)
  · right
    have hle := normal_prime_index_fiber_le_normalizer M hr hM H hHM
    have hmul := Subgroup.relIndex_mul_relIndex H (Subgroup.normalizer (H : Set G) ⊓ M) M
      (le_inf Subgroup.le_normalizer hHM) inf_le_right
    have hd : H.relIndex (Subgroup.normalizer (H : Set G) ⊓ M) ∣ H.relIndex M :=
      ⟨(Subgroup.normalizer (H : Set G) ⊓ M).relIndex M, hmul.symm⟩
    have hne1 : (Subgroup.normalizer (H : Set G) ⊓ M).relIndex M ≠ 1 := by
      intro h1
      have hMle : M ≤ Subgroup.normalizer (H : Set G) ⊓ M := Subgroup.relIndex_eq_one.mp h1
      exact hMN (hMle.trans inf_le_left)
    have hpos1 : 0 < H.relIndex (Subgroup.normalizer (H : Set G) ⊓ M) :=
      Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
    have hpos2 : 0 < (Subgroup.normalizer (H : Set G) ⊓ M).relIndex M :=
      Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
    have hge2 : 2 ≤ (Subgroup.normalizer (H : Set G) ⊓ M).relIndex M := by omega
    exact ⟨hd, by nlinarith, hle⟩

/-- Case `m = 4 * q` (`q` odd prime): minimally transitive non-normal `H` in solvable `G`
    has `|[H, G]| ≤ 3 * q + 7`. -/
lemma case_4q_min_trans {G : Type} [Group G] [Finite G] [Group.IsSolvable G]
    (H : Subgroup G) {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hH : H.index = 4 * q) (hnot : ¬ H.Normal)
    (hmin : ∀ P : Subgroup G, (∀ g : G, ∃ x ∈ P, ∃ h ∈ H, x * h = g) → P = ⊤) :
    Nat.card {K : Subgroup G // H ≤ K} ≤ 3 * q + 7 := by
  classical
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have : Nontrivial G := nontrivial_of_index_gt_one H (by rw [hH]; omega)
  obtain ⟨M, hMnorm, r, hr, hM⟩ := exists_normal_prime_index_of_solvable (G := G)
  have hHM : H ≤ M := le_normal_prime_index_of_min_trans hr hM hmin
  have hmul := Subgroup.relIndex_mul_index hHM
  rw [hM, hH] at hmul
  have hr_cases : (r = q ∧ H.relIndex M = 4) ∨ (r = 2 ∧ H.relIndex M = 2 * q) := by
    have hd : r ∣ 4 * q := ⟨H.relIndex M, by linarith⟩
    rcases hr.dvd_mul.mp hd with hd4 | hdq
    · obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (show r ∣ 2 ^ 2 from hd4)
      interval_cases k
      · exact absurd hk hr.ne_one
      · right; exact ⟨hk, by rw [hk] at hmul; omega⟩
      · exfalso; rw [hk] at hr; exact (by decide : ¬ Nat.Prime 4) hr
    · rcases hq.eq_one_or_self_of_dvd _ hdq with h1 | rfl
      · exact absurd h1 hr.ne_one
      · left; exact ⟨rfl, Nat.eq_of_mul_eq_mul_right hq.pos (by linarith)⟩
  let : Fintype {U : Subgroup G // H ≤ U ∧ U ≤ M} := Fintype.ofFinite _
  rw [normal_prime_index_interval_sum M H hHM]
  rcases hr_cases with ⟨hr_eq, hrel4⟩ | ⟨hr_eq, hrel2q⟩
  · rw [hr_eq] at hM hr hmul
    -- Subcase r = q, [M : H] = 4: Sylow bound!
    -- For every U ∈ [H, M], [N_M(U) : U] ∣ 4, so q ∤ [N_M(U) : U]!
    --   U = M: ≤ 1 + 1 = 2
    --   U.relIndex M = 2 (≤ 3 of them): n_q ∣ 2 => n_q = 1 => f_out ≤ 1 => ≤ 3 * 2 = 6
    --   U = H: n_q ∣ 4 => n_q ≤ 4 => f_out ≤ 4 => ≤ 5
    --   Total ≤ 2 + 6 + 5 = 13 ≤ 3 * q + 7 (since q ≥ 3)!
    have hf_le (U : {U : Subgroup G // H ≤ U ∧ U ≤ M}) :
        1 + Nat.card {K : Subgroup G // K ⊓ M = U.val ∧ ¬ K ≤ M} ≤
          if U.val.relIndex M = 1 then 2
          else if U.val.relIndex M = 2 then 2
          else 5 := by
      have hU_dvd : U.val.relIndex M ∣ 4 := by
        have hm := Subgroup.relIndex_mul_relIndex H U.val M U.property.1 U.property.2
        rw [hrel4] at hm; exact ⟨H.relIndex U.val, by linarith⟩
      have hNM_dvd : U.val.relIndex (Subgroup.normalizer (U.val : Set G) ⊓ M) ∣ U.val.relIndex M := by
        have hm := Subgroup.relIndex_mul_relIndex U.val (Subgroup.normalizer (U.val : Set G) ⊓ M) M
          (le_inf Subgroup.le_normalizer U.property.2) inf_le_right
        exact ⟨_, hm.symm⟩
      have hndvdq : ¬ q ∣ U.val.relIndex (Subgroup.normalizer (U.val : Set G) ⊓ M) := by
        intro hd
        have hd4 : q ∣ 4 := hd.trans (hNM_dvd.trans hU_dvd)
        obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (show q ∣ 2 ^ 2 by simpa using hd4)
        interval_cases k
        · exact hq.ne_one hk
        · exact hq2 hk
        · rw [hk] at hq; exact (by decide : ¬ Nat.Prime 4) hq
      have hsyl := normal_prime_index_fiber_sylow M hq hM U.val U.property.2 hndvdq
      split_ifs with h1 h2
      · have hle := normal_prime_index_fiber_le_normalizer M hq hM U.val U.property.2
        have : U.val.relIndex (Subgroup.normalizer (U.val : Set G) ⊓ M) ≤ 1 := by
          rw [h1] at hNM_dvd; exact Nat.le_of_dvd (by decide) hNM_dvd
        omega
      · rcases hsyl with h0 | ⟨n, hle, hdvdn, hmod⟩
        · omega
        · have hn2 : n ∣ 2 := hdvdn.trans (h2 ▸ hNM_dvd)
          have hnle : n ≤ 2 := Nat.le_of_dvd (by decide) hn2
          have hn1 : n = 1 := by
            have hpos : 0 < n := Nat.pos_of_ne_zero (fun h0 => by rw [h0] at hn2; revert hn2; decide)
            interval_cases n
            · rfl
            · exfalso
              have : 2 % q = 1 % q := hmod
              rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hq.one_lt] at this; omega
          omega
      · have hle := normal_prime_index_fiber_le_normalizer M hq hM U.val U.property.2
        have : U.val.relIndex (Subgroup.normalizer (U.val : Set G) ⊓ M) ≤ 4 :=
          Nat.le_of_dvd (by decide) (hNM_dvd.trans hU_dvd)
        omega
    let S1 := Finset.univ.filter (fun U : {U : Subgroup G // H ≤ U ∧ U ≤ M} => U.val.relIndex M = 1)
    let S2 := Finset.univ.filter (fun U : {U : Subgroup G // H ≤ U ∧ U ≤ M} => U.val.relIndex M = 2)
    let S4 := Finset.univ.filter (fun U : {U : Subgroup G // H ≤ U ∧ U ≤ M} => U.val.relIndex M = 4)
    have hopts (U : {U : Subgroup G // H ≤ U ∧ U ≤ M}) :
        U.val.relIndex M = 1 ∨ U.val.relIndex M = 2 ∨ U.val.relIndex M = 4 := by
      have hm := Subgroup.relIndex_mul_relIndex H U.val M U.property.1 U.property.2
      rw [hrel4] at hm
      obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
        (show U.val.relIndex M ∣ 2 ^ 2 from ⟨H.relIndex U.val, by norm_num; linarith⟩)
      interval_cases k <;> norm_num at hk <;> simp [hk]
    have hc1 : S1.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => Subtype.ext (by
      have haM := le_antisymm a.property.2 (Subgroup.relIndex_eq_one.mp (Finset.mem_filter.mp ha).2)
      have hbM := le_antisymm b.property.2 (Subgroup.relIndex_eq_one.mp (Finset.mem_filter.mp hb).2)
      exact haM.trans hbM.symm)
    have hc4 : S4.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => Subtype.ext (by
      have haH : a.val = H := by
        have hm := Subgroup.relIndex_mul_relIndex H a.val M a.property.1 a.property.2
        rw [(Finset.mem_filter.mp ha).2, hrel4] at hm
        exact le_antisymm (Subgroup.relIndex_eq_one.mp (by omega)) a.property.1
      have hbH : b.val = H := by
        have hm := Subgroup.relIndex_mul_relIndex H b.val M b.property.1 b.property.2
        rw [(Finset.mem_filter.mp hb).2, hrel4] at hm
        exact le_antisymm (Subgroup.relIndex_eq_one.mp (by omega)) b.property.1
      exact haH.trans hbH.symm)
    have hc2 : S2.card ≤ 3 := by
      let e : {U : {U : Subgroup G // H ≤ U ∧ U ≤ M} // U.val.relIndex M = 2} ≃
          {U : Subgroup M // H.subgroupOf M ≤ U ∧ U.index = 2} :=
        { toFun := fun x => ⟨x.val.val.subgroupOf M, Subgroup.subgroupOf_mono M x.val.property.1, x.property⟩
          invFun := fun x => ⟨(intervalSubgroupOfEquiv M H hHM).symm ⟨x.val, x.property.1⟩, by
            change (((intervalSubgroupOfEquiv M H hHM).symm ⟨x.val, x.property.1⟩).val.subgroupOf M).index = 2
            have : ((intervalSubgroupOfEquiv M H hHM).symm ⟨x.val, x.property.1⟩).val.subgroupOf M = x.val :=
              congrArg Subtype.val ((intervalSubgroupOfEquiv M H hHM).right_inv ⟨x.val, x.property.1⟩)
            rw [this]; exact x.property.2⟩
          left_inv := fun x => Subtype.ext ((intervalSubgroupOfEquiv M H hHM).left_inv x.val)
          right_inv := fun x => Subtype.ext (by
            change ((intervalSubgroupOfEquiv M H hHM).toFun ((intervalSubgroupOfEquiv M H hHM).invFun ⟨x.val, x.property.1⟩)).val = x.val
            rw [(intervalSubgroupOfEquiv M H hHM).right_inv]) }
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr e]
      exact (card_interval_p2 (H.subgroupOf M) Nat.prime_two (by rw [show (H.subgroupOf M).index = 4 from hrel4]; norm_num)).1
    have hunion : S1 ∪ S2 ∪ S4 = Finset.univ := by
      ext U; simp only [S1, S2, S4, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases hopts U with h | h | h <;> simp [h]
    have d12 : Disjoint S1 S2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    have d4 : Disjoint (S1 ∪ S2) S4 := by
      rw [Finset.disjoint_left]; intro U hU hU4
      simp only [S1, S2, S4, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hU hU4; omega
    rw [← hunion, Finset.sum_union d4, Finset.sum_union d12]
    let fU (U : {U : Subgroup G // H ≤ U ∧ U ≤ M}) : ℕ :=
      1 + Nat.card {K : Subgroup G // K ⊓ M = U.val ∧ ¬ K ≤ M}
    change (∑ U ∈ S1, fU U) + (∑ U ∈ S2, fU U) + (∑ U ∈ S4, fU U) ≤ _
    have s1 : (∑ U ∈ S1, fU U) ≤ 2 := by
      calc (∑ U ∈ S1, fU U) ≤ ∑ _U ∈ S1, 2 := Finset.sum_le_sum fun U hU => by
              have h := hf_le U; rw [if_pos (Finset.mem_filter.mp hU).2] at h; exact h
        _ ≤ 2 := by rw [Finset.sum_const, smul_eq_mul]; omega
    have s2 : (∑ U ∈ S2, fU U) ≤ 6 := by
      calc (∑ U ∈ S2, fU U) ≤ ∑ _U ∈ S2, 2 := Finset.sum_le_sum fun U hU => by
              have h := hf_le U; have h2 := (Finset.mem_filter.mp hU).2
              rw [if_neg (by omega), if_pos h2] at h; exact h
        _ ≤ 6 := by rw [Finset.sum_const, smul_eq_mul]; omega
    have s4 : (∑ U ∈ S4, fU U) ≤ 5 := by
      calc (∑ U ∈ S4, fU U) ≤ ∑ _U ∈ S4, 5 := Finset.sum_le_sum fun U hU => by
              have h := hf_le U; have h4 := (Finset.mem_filter.mp hU).2
              rw [if_neg (by omega), if_neg (by omega)] at h; exact h
        _ ≤ 5 := by rw [Finset.sum_const, smul_eq_mul]; omega
    omega
  · rw [hr_eq] at hM hr hmul
    -- Subcase r = 2, [M : H] = 2 * q:
    have hHM_card : Nat.card {U : Subgroup G // H ≤ U ∧ U ≤ M} ≤ q + 3 := by
      rw [Nat.card_congr (intervalSubgroupOfEquiv M H hHM)]
      have hb := card_interval_pq_le (H.subgroupOf M) Nat.prime_two hq (by omega) hrel2q
      split_ifs at hb <;> omega
    let S1 := Finset.univ.filter (fun U : {U : Subgroup G // H ≤ U ∧ U ≤ M} => U.val.relIndex M = 1)
    let S2 := Finset.univ.filter (fun U : {U : Subgroup G // H ≤ U ∧ U ≤ M} => U.val.relIndex M = 2)
    let Sq := Finset.univ.filter (fun U : {U : Subgroup G // H ≤ U ∧ U ≤ M} => U.val.relIndex M = q)
    let S2q := Finset.univ.filter (fun U : {U : Subgroup G // H ≤ U ∧ U ≤ M} => U.val.relIndex M = 2 * q)
    have hopts (U : {U : Subgroup G // H ≤ U ∧ U ≤ M}) :
        U.val.relIndex M = 1 ∨ U.val.relIndex M = 2 ∨ U.val.relIndex M = q ∨ U.val.relIndex M = 2 * q := by
      have hm := Subgroup.relIndex_mul_relIndex H U.val M U.property.1 U.property.2
      rw [hrel2q] at hm
      have hd : U.val.relIndex M ∣ 2 * q := ⟨H.relIndex U.val, by linarith⟩
      by_cases h2d : 2 ∣ U.val.relIndex M
      · obtain ⟨k, hk⟩ := h2d
        have hkq : k ∣ q := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) (hk ▸ hd)
        rcases hq.eq_one_or_self_of_dvd _ hkq with rfl | rfl
        · right; left; omega
        · right; right; right; exact hk
      · have hcop : Nat.Coprime (U.val.relIndex M) 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr h2d).symm
        have hkq : U.val.relIndex M ∣ q := hcop.dvd_of_dvd_mul_left hd
        rcases hq.eq_one_or_self_of_dvd _ hkq with h | h
        · left; exact h
        · right; right; left; exact h
    have hc1 : S1.card = 1 := by
      have hmem : (⟨M, hHM, le_rfl⟩ : {U : Subgroup G // H ≤ U ∧ U ≤ M}) ∈ S1 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subgroup.relIndex_self M⟩
      have hle : S1.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => Subtype.ext (by
        have haM := le_antisymm a.property.2 (Subgroup.relIndex_eq_one.mp (Finset.mem_filter.mp ha).2)
        have hbM := le_antisymm b.property.2 (Subgroup.relIndex_eq_one.mp (Finset.mem_filter.mp hb).2)
        exact haM.trans hbM.symm)
      have hge : 1 ≤ S1.card := Finset.card_pos.mpr ⟨_, hmem⟩
      omega
    have hc2q : S2q.card = 1 := by
      have hmem : (⟨H, le_rfl, hHM⟩ : {U : Subgroup G // H ≤ U ∧ U ≤ M}) ∈ S2q :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrel2q⟩
      have hle : S2q.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => Subtype.ext (by
        have haH : a.val = H := by
          have hm := Subgroup.relIndex_mul_relIndex H a.val M a.property.1 a.property.2
          rw [(Finset.mem_filter.mp ha).2, hrel2q] at hm
          exact le_antisymm (Subgroup.relIndex_eq_one.mp (Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2 * q) (by linarith))) a.property.1
        have hbH : b.val = H := by
          have hm := Subgroup.relIndex_mul_relIndex H b.val M b.property.1 b.property.2
          rw [(Finset.mem_filter.mp hb).2, hrel2q] at hm
          exact le_antisymm (Subgroup.relIndex_eq_one.mp (Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2 * q) (by linarith))) b.property.1
        exact haH.trans hbH.symm)
      have hge : 1 ≤ S2q.card := Finset.card_pos.mpr ⟨_, hmem⟩
      omega
    have hc2 : S2.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
      have hnsq : ¬ 2 ^ 2 ∣ (H.subgroupOf M).index := by
        rw [show (H.subgroupOf M).index = 2 * q from hrel2q]
        intro hd; have h2q : 2 ∣ q := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) (by norm_num at hd; exact hd)
        rcases hq.eq_one_or_self_of_dvd _ h2q with h1 | h2
        · omega
        · exact hq2 h2.symm
      have : (a.val.subgroupOf M).Normal := normal_of_index_two _ (Finset.mem_filter.mp ha).2
      have heq := eq_of_normal_prime_index_not_sq (Subgroup.subgroupOf_mono M a.property.1)
        (Subgroup.subgroupOf_mono M b.property.1) Nat.prime_two
        (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 hnsq
      have hinf := Subgroup.subgroupOf_inj.mp heq
      rw [inf_eq_left.mpr a.property.2, inf_eq_left.mpr b.property.2] at hinf
      exact Subtype.ext hinf
    have hunion : S1 ∪ S2 ∪ Sq ∪ S2q = Finset.univ := by
      ext U; simp only [S1, S2, Sq, S2q, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases hopts U with h | h | h | h <;> simp [h]
    have d1 : Disjoint S1 S2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    have d2 : Disjoint (S1 ∪ S2) Sq := by
      rw [Finset.disjoint_left]; intro U hU hUq
      simp only [S1, S2, Sq, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hU hUq; omega
    have d3 : Disjoint (S1 ∪ S2 ∪ Sq) S2q := by
      rw [Finset.disjoint_left]; intro U hU hU2q
      simp only [S1, S2, Sq, S2q, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hU hU2q; omega
    have hcard_sum : S1.card + S2.card + Sq.card + S2q.card ≤ q + 3 := by
      have htot : (S1 ∪ S2 ∪ Sq ∪ S2q).card = Nat.card {U : Subgroup G // H ≤ U ∧ U ≤ M} := by
        rw [hunion, Finset.card_univ, Nat.card_eq_fintype_card]
      rw [Finset.card_union_of_disjoint d3, Finset.card_union_of_disjoint d2,
        Finset.card_union_of_disjoint d1] at htot
      omega
    conv_lhs => rw [← hunion]
    rw [Finset.sum_union d3, Finset.sum_union d2, Finset.sum_union d1]
    let fU (U : {U : Subgroup G // H ≤ U ∧ U ≤ M}) : ℕ :=
      1 + Nat.card {K : Subgroup G // K ⊓ M = U.val ∧ ¬ K ≤ M}
    change (∑ U ∈ S1, fU U) + (∑ U ∈ S2, fU U) + (∑ U ∈ Sq, fU U) + (∑ U ∈ S2q, fU U) ≤ _
    have s1 : (∑ U ∈ S1, fU U) ≤ 2 := by
      calc (∑ U ∈ S1, fU U) ≤ ∑ _U ∈ S1, 2 := Finset.sum_le_sum fun U hU => by
              have hle := normal_prime_index_fiber_le_normalizer M Nat.prime_two hM U.val U.property.2
              have hU1 := (Finset.mem_filter.mp hU).2
              have hm := Subgroup.relIndex_mul_relIndex U.val (Subgroup.normalizer (U.val : Set G) ⊓ M) M
                (le_inf Subgroup.le_normalizer U.property.2) inf_le_right
              rw [hU1] at hm
              have hpos : 0 < (Subgroup.normalizer (U.val : Set G) ⊓ M).relIndex M :=
                Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
              have : U.val.relIndex (Subgroup.normalizer (U.val : Set G) ⊓ M) ≤ 1 := by nlinarith
              dsimp only [fU]; omega
        _ = 2 := by rw [Finset.sum_const, smul_eq_mul, hc1]
    have s2q : (∑ U ∈ S2q, fU U) ≤ 1 + q := by
      calc (∑ U ∈ S2q, fU U) ≤ ∑ _U ∈ S2q, (1 + q) := Finset.sum_le_sum fun U hU => by
              have hUH : U.val = H := by
                have hm := Subgroup.relIndex_mul_relIndex H U.val M U.property.1 U.property.2
                rw [(Finset.mem_filter.mp hU).2, hrel2q] at hm
                exact le_antisymm (Subgroup.relIndex_eq_one.mp (Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2 * q) (by linarith))) U.property.1
              dsimp only [fU]; rw [hUH]
              rcases fiber_H_proper_divisor_of_not_normal M Nat.prime_two hM H hHM hnot with h0 | ⟨hd, hlt, hle⟩
              · omega
              · rw [hrel2q] at hd hlt
                have hd_le : H.relIndex (Subgroup.normalizer (H : Set G) ⊓ M) ≤ q := by
                  obtain ⟨k, hk⟩ := hd
                  have hkge2 : 2 ≤ k := by
                    have hpos : 0 < H.relIndex (Subgroup.normalizer (H : Set G) ⊓ M) :=
                      Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
                    nlinarith
                  nlinarith
                omega
        _ = 1 + q := by rw [Finset.sum_const, smul_eq_mul, hc2q, one_mul]
    have s2_sq : (∑ U ∈ S2, fU U) + (∑ U ∈ Sq, fU U) ≤ 2 * q + 3 := by
      have s2_le : (∑ U ∈ S2, fU U) ≤ S2.card * 3 := by
        calc (∑ U ∈ S2, fU U) ≤ ∑ _U ∈ S2, 3 := Finset.sum_le_sum fun U hU => by
                have hle := normal_prime_index_fiber_le_normalizer M Nat.prime_two hM U.val U.property.2
                have hm := Subgroup.relIndex_mul_relIndex U.val (Subgroup.normalizer (U.val : Set G) ⊓ M) M
                  (le_inf Subgroup.le_normalizer U.property.2) inf_le_right
                rw [(Finset.mem_filter.mp hU).2] at hm
                have hpos : 0 < (Subgroup.normalizer (U.val : Set G) ⊓ M).relIndex M :=
                  Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
                have : U.val.relIndex (Subgroup.normalizer (U.val : Set G) ⊓ M) ≤ 2 := by nlinarith
                dsimp only [fU]; omega
          _ = S2.card * 3 := by rw [Finset.sum_const, smul_eq_mul]
      by_cases hex : ∃ U ∈ Sq, (U.val.subgroupOf M).Normal
      · obtain ⟨U0, hU0, hU0norm⟩ := hex
        have hnsq : ¬ q ^ 2 ∣ (H.subgroupOf M).index := by
          rw [show (H.subgroupOf M).index = 2 * q from hrel2q, pow_two]
          intro hd; have hq2' : q ∣ 2 := Nat.dvd_of_mul_dvd_mul_right hq.pos hd
          have := Nat.le_of_dvd (by decide) hq2'; omega
        have hSq1 : Sq.card = 1 := by
          have hle : Sq.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
            have haU0 := eq_of_normal_prime_index_not_sq (Subgroup.subgroupOf_mono M U0.property.1)
              (Subgroup.subgroupOf_mono M a.property.1) hq
              (Finset.mem_filter.mp hU0).2 (Finset.mem_filter.mp ha).2 hnsq
            have hbU0 := eq_of_normal_prime_index_not_sq (Subgroup.subgroupOf_mono M U0.property.1)
              (Subgroup.subgroupOf_mono M b.property.1) hq
              (Finset.mem_filter.mp hU0).2 (Finset.mem_filter.mp hb).2 hnsq
            have hinf := Subgroup.subgroupOf_inj.mp (haU0.symm.trans hbU0)
            rw [inf_eq_left.mpr a.property.2, inf_eq_left.mpr b.property.2] at hinf
            exact Subtype.ext hinf
          have hge : 1 ≤ Sq.card := Finset.card_pos.mpr ⟨U0, hU0⟩
          omega
        have hsq_le : (∑ U ∈ Sq, fU U) ≤ 1 + q := by
          calc (∑ U ∈ Sq, fU U) ≤ ∑ _U ∈ Sq, (1 + q) := Finset.sum_le_sum fun U hU => by
                  have hle := normal_prime_index_fiber_le_normalizer M Nat.prime_two hM U.val U.property.2
                  have hm := Subgroup.relIndex_mul_relIndex U.val (Subgroup.normalizer (U.val : Set G) ⊓ M) M
                    (le_inf Subgroup.le_normalizer U.property.2) inf_le_right
                  rw [(Finset.mem_filter.mp hU).2] at hm
                  have hpos : 0 < (Subgroup.normalizer (U.val : Set G) ⊓ M).relIndex M :=
                    Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
                  have : U.val.relIndex (Subgroup.normalizer (U.val : Set G) ⊓ M) ≤ q := by nlinarith
                  dsimp only [fU]; omega
            _ = 1 + q := by rw [Finset.sum_const, smul_eq_mul, hSq1, one_mul]
        omega
      · push Not at hex
        have hsq_le : (∑ U ∈ Sq, fU U) ≤ Sq.card * 2 := by
          calc (∑ U ∈ Sq, fU U) ≤ ∑ _U ∈ Sq, 2 := Finset.sum_le_sum fun U hU => by
                  have hf1 := fiber_le_one_of_prime_index_not_normal M Nat.prime_two hM
                    U.val U.property.2 hq (Finset.mem_filter.mp hU).2 (hex U hU)
                  dsimp only [fU]; omega
            _ = Sq.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
        omega
    omega

/-- Unconditional bound: for ANY finite solvable group `G` and `H : Subgroup G` with `H.index = 12`,
    `|[H, G]| ≤ 16`. -/
lemma card_interval_12_le {G : Type} [Group G] [Finite G] [Group.IsSolvable G]
    (H : Subgroup G) (hH : H.index = 12) :
    Nat.card {K : Subgroup G // H ≤ K} ≤ 16 := by
  classical
  suffices h : ∀ n (G : Type) [Group G] [Finite G] [Group.IsSolvable G] (H : Subgroup G),
      Nat.card G = n → H.index = 12 → Nat.card {K : Subgroup G // H ≤ K} ≤ 16 from
    h (Nat.card G) G H rfl hH
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ _ _ H hG hH
    by_cases hnorm : H.Normal
    · let π := QuotientGroup.mk' H
      let e : {K : Subgroup G // H ≤ K} ≃ Subgroup (G ⧸ H) :=
        { toFun := fun K => K.val.map π
          invFun := fun J => ⟨J.comap π, fun h hh => Subgroup.mem_comap.mpr (by
            rw [show π h = (h : G ⧸ H) from rfl, (QuotientGroup.eq_one_iff h).mpr hh]; exact J.one_mem)⟩
          left_inv := fun K => Subtype.ext (by
            dsimp only; rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr K.property])
          right_inv := fun J => Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective H) J }
      rw [Nat.card_congr e]
      exact card_subgroup_order12 hH
    · by_cases hmin : ∀ P : Subgroup G, (∀ g : G, ∃ x ∈ P, ∃ h ∈ H, x * h = g) → P = ⊤
      · exact case_4q_min_trans H (q := 3) (by decide) (by decide) hH hnorm hmin
      · push Not at hmin
        obtain ⟨P, htrans, hPne⟩ := hmin
        have hPlt : Nat.card P < n := by
          have hm := P.card_mul_index
          have hne1 : P.index ≠ 1 := fun h => hPne (Subgroup.index_eq_one.mp h)
          have hpos : 0 < P.index := Nat.pos_of_ne_zero P.index_ne_zero_of_finite
          have hPpos : 0 < Nat.card P := Nat.card_pos
          have hP2 : 2 ≤ P.index := by omega
          rw [← hG, ← hm]; nlinarith
        obtain ⟨hidx, hle⟩ := trans_restrict P H htrans
        exact hle.trans (ih (Nat.card P) hPlt P (H.subgroupOf P) rfl (hidx.trans hH))

/-- Case `m = 2 * p ^ 2` (`p` odd prime): minimally transitive non-normal `H` in solvable `G`
    has `|[H, G]| ≤ 2 * p ^ 2 + 2 * p + 4`. -/
lemma case_2p2_min_trans {G : Type} [Group G] [Finite G] [Group.IsSolvable G]
    (H : Subgroup G) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hH : H.index = 2 * p ^ 2) (hnot : ¬ H.Normal)
    (hmin : ∀ P : Subgroup G, (∀ g : G, ∃ x ∈ P, ∃ h ∈ H, x * h = g) → P = ⊤) :
    Nat.card {K : Subgroup G // H ≤ K} ≤ 2 * p ^ 2 + 2 * p + 4 := by
  classical
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have : Nontrivial G := nontrivial_of_index_gt_one H (by rw [hH]; nlinarith)
  obtain ⟨M, hMnorm, r, hr, hM⟩ := exists_normal_prime_index_of_solvable (G := G)
  have hHM : H ≤ M := le_normal_prime_index_of_min_trans hr hM hmin
  have hmul := Subgroup.relIndex_mul_index hHM
  rw [hM, hH] at hmul
  have hr_cases : (r = 2 ∧ H.relIndex M = p ^ 2) ∨ (r = p ∧ H.relIndex M = 2 * p) := by
    have hd : r ∣ 2 * p ^ 2 := ⟨H.relIndex M, by linarith⟩
    rcases hr.dvd_mul.mp hd with hd2 | hdp2
    · rcases Nat.prime_two.eq_one_or_self_of_dvd _ hd2 with h1 | rfl
      · exact absurd h1 hr.ne_one
      · left; exact ⟨rfl, by omega⟩
    · have hdp : r ∣ p := hr.dvd_of_dvd_pow hdp2
      rcases hp.eq_one_or_self_of_dvd _ hdp with h1 | rfl
      · exact absurd h1 hr.ne_one
      · right; exact ⟨rfl, Nat.eq_of_mul_eq_mul_right hp.pos (by ring_nf at hmul ⊢; linarith)⟩
  let : Fintype {U : Subgroup G // H ≤ U ∧ U ≤ M} := Fintype.ofFinite _
  rw [normal_prime_index_interval_sum M H hHM]
  rcases hr_cases with ⟨hr_eq, hrelp2⟩ | ⟨hr_eq, hrel2p⟩
  · rw [hr_eq] at hM hr hmul
    -- Subcase r = 2, [M : H] = p^2: U=M (≤ 2), U.relIndex M = p (≤ p+1 of them, each ≤ 1+p), U=H (≤ 1+p^2)!
    let S1 := Finset.univ.filter (fun U : {U : Subgroup G // H ≤ U ∧ U ≤ M} => U.val.relIndex M = 1)
    let Sp := Finset.univ.filter (fun U : {U : Subgroup G // H ≤ U ∧ U ≤ M} => U.val.relIndex M = p)
    let Sp2 := Finset.univ.filter (fun U : {U : Subgroup G // H ≤ U ∧ U ≤ M} => U.val.relIndex M = p ^ 2)
    have hopts (U : {U : Subgroup G // H ≤ U ∧ U ≤ M}) :
        U.val.relIndex M = 1 ∨ U.val.relIndex M = p ∨ U.val.relIndex M = p ^ 2 := by
      have hm := Subgroup.relIndex_mul_relIndex H U.val M U.property.1 U.property.2
      rw [hrelp2] at hm
      obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp (show U.val.relIndex M ∣ p ^ 2 from ⟨H.relIndex U.val, by linarith⟩)
      interval_cases k <;> simp [hk]
    have hc1 : S1.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => Subtype.ext (by
      exact (le_antisymm a.property.2 (Subgroup.relIndex_eq_one.mp (Finset.mem_filter.mp ha).2)).trans
        (le_antisymm b.property.2 (Subgroup.relIndex_eq_one.mp (Finset.mem_filter.mp hb).2)).symm)
    have hcp2 : Sp2.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => Subtype.ext (by
      have haH : a.val = H := by
        have hm := Subgroup.relIndex_mul_relIndex H a.val M a.property.1 a.property.2
        rw [(Finset.mem_filter.mp ha).2, hrelp2] at hm
        exact le_antisymm (Subgroup.relIndex_eq_one.mp (Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos 2) (by linarith))) a.property.1
      have hbH : b.val = H := by
        have hm := Subgroup.relIndex_mul_relIndex H b.val M b.property.1 b.property.2
        rw [(Finset.mem_filter.mp hb).2, hrelp2] at hm
        exact le_antisymm (Subgroup.relIndex_eq_one.mp (Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos 2) (by linarith))) b.property.1
      exact haH.trans hbH.symm)
    have hcp : Sp.card ≤ p + 1 := by
      let e : {U : {U : Subgroup G // H ≤ U ∧ U ≤ M} // U.val.relIndex M = p} ≃
          {U : Subgroup M // H.subgroupOf M ≤ U ∧ U.index = p} :=
        { toFun := fun x => ⟨x.val.val.subgroupOf M, Subgroup.subgroupOf_mono M x.val.property.1, x.property⟩
          invFun := fun x => ⟨(intervalSubgroupOfEquiv M H hHM).symm ⟨x.val, x.property.1⟩, by
            have : ((intervalSubgroupOfEquiv M H hHM).symm ⟨x.val, x.property.1⟩).val.subgroupOf M = x.val :=
              congrArg Subtype.val ((intervalSubgroupOfEquiv M H hHM).right_inv ⟨x.val, x.property.1⟩)
            change (((intervalSubgroupOfEquiv M H hHM).symm ⟨x.val, x.property.1⟩).val.subgroupOf M).index = p
            rw [this]; exact x.property.2⟩
          left_inv := fun x => Subtype.ext ((intervalSubgroupOfEquiv M H hHM).left_inv x.val)
          right_inv := fun x => Subtype.ext (by
            change ((intervalSubgroupOfEquiv M H hHM).toFun ((intervalSubgroupOfEquiv M H hHM).invFun ⟨x.val, x.property.1⟩)).val = x.val
            rw [(intervalSubgroupOfEquiv M H hHM).right_inv]) }
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr e]
      exact (card_interval_p2 (H.subgroupOf M) hp hrelp2).1
    have hunion : S1 ∪ Sp ∪ Sp2 = Finset.univ := by
      ext U; simp only [S1, Sp, Sp2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases hopts U with h | h | h <;> simp [h]
    have d1 : Disjoint S1 Sp := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    have d2 : Disjoint (S1 ∪ Sp) Sp2 := by
      rw [Finset.disjoint_left]; intro U hU hU2
      simp only [S1, Sp, Sp2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hU hU2
      rcases hU with h1 | hp' <;> nlinarith
    rw [← hunion, Finset.sum_union d2, Finset.sum_union d1]
    let fU (U : {U : Subgroup G // H ≤ U ∧ U ≤ M}) : ℕ :=
      1 + Nat.card {K : Subgroup G // K ⊓ M = U.val ∧ ¬ K ≤ M}
    change (∑ U ∈ S1, fU U) + (∑ U ∈ Sp, fU U) + (∑ U ∈ Sp2, fU U) ≤ _
    have hbound (U : {U : Subgroup G // H ≤ U ∧ U ≤ M}) :
        fU U ≤ 1 + U.val.relIndex M := by
      have hle := normal_prime_index_fiber_le_normalizer M Nat.prime_two hM U.val U.property.2
      have hm := Subgroup.relIndex_mul_relIndex U.val (Subgroup.normalizer (U.val : Set G) ⊓ M) M
        (le_inf Subgroup.le_normalizer U.property.2) inf_le_right
      have hpos : 0 < (Subgroup.normalizer (U.val : Set G) ⊓ M).relIndex M :=
        Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
      have : U.val.relIndex (Subgroup.normalizer (U.val : Set G) ⊓ M) ≤ U.val.relIndex M := by nlinarith
      dsimp only [fU]; omega
    have s1 : (∑ U ∈ S1, fU U) ≤ 2 := by
      calc (∑ U ∈ S1, fU U) ≤ ∑ _U ∈ S1, 2 := Finset.sum_le_sum fun U hU => by
              have := hbound U; rw [(Finset.mem_filter.mp hU).2] at this; exact this
        _ ≤ 2 := by rw [Finset.sum_const, smul_eq_mul]; omega
    have sp : (∑ U ∈ Sp, fU U) ≤ (p + 1) * (1 + p) := by
      calc (∑ U ∈ Sp, fU U) ≤ ∑ _U ∈ Sp, (1 + p) := Finset.sum_le_sum fun U hU => by
              have := hbound U; rw [(Finset.mem_filter.mp hU).2] at this; exact this
        _ = Sp.card * (1 + p) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (p + 1) * (1 + p) := Nat.mul_le_mul_right _ hcp
    have sp2 : (∑ U ∈ Sp2, fU U) ≤ 1 + p ^ 2 := by
      calc (∑ U ∈ Sp2, fU U) ≤ ∑ _U ∈ Sp2, (1 + p ^ 2) := Finset.sum_le_sum fun U hU => by
              have := hbound U; rw [(Finset.mem_filter.mp hU).2] at this; exact this
        _ = Sp2.card * (1 + p ^ 2) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ 1 * (1 + p ^ 2) := Nat.mul_le_mul_right _ hcp2
        _ = 1 + p ^ 2 := one_mul _
    nlinarith
  · rw [hr_eq] at hM hr hmul
    -- Subcase r = p, [M : H] = 2 * p: |[H, M]| ≤ p + 3.
    -- U = M contributes ≤ 2; every other U (≤ p + 2 of them) has f_out(U) ≤ p (for U = H, 0 if H ⊴ M else proper divisor of 2p ⇒ ≤ p)!
    -- Total ≤ 2 + (p + 2) * (p + 1) = p^2 + 3p + 4 ≤ 2p^2 + 2p + 4!
    have hHM_card : Nat.card {U : Subgroup G // H ≤ U ∧ U ≤ M} ≤ p + 3 := by
      rw [Nat.card_congr (intervalSubgroupOfEquiv M H hHM)]
      have hb := card_interval_pq_le (H.subgroupOf M) Nat.prime_two hp (by omega) hrel2p
      split_ifs at hb <;> omega
    let M0 : {U : Subgroup G // H ≤ U ∧ U ≤ M} := ⟨M, hHM, le_rfl⟩
    have hsplit : (Finset.univ : Finset {U : Subgroup G // H ≤ U ∧ U ≤ M}) =
        insert M0 (Finset.univ.erase M0) := (Finset.insert_erase (Finset.mem_univ M0)).symm
    rw [hsplit, Finset.sum_insert (Finset.notMem_erase M0 _)]
    have hfM : 1 + Nat.card {K : Subgroup G // K ⊓ M = M ∧ ¬ K ≤ M} ≤ 2 := by
      have hle := normal_prime_index_fiber_le_normalizer M hp hM M le_rfl
      rw [inf_eq_right.mpr Subgroup.le_normalizer, Subgroup.relIndex_self] at hle; omega
    have hfOther (U : {U : Subgroup G // H ≤ U ∧ U ≤ M}) (hU : U ∈ Finset.univ.erase M0) :
        1 + Nat.card {K : Subgroup G // K ⊓ M = U.val ∧ ¬ K ≤ M} ≤ p + 1 := by
      have hUneM : U.val ≠ M := fun h => (Finset.mem_erase.mp hU).1 (Subtype.ext h)
      by_cases hUH : U.val = H
      · rw [hUH]
        rcases fiber_H_proper_divisor_of_not_normal M hp hM H hHM hnot with h0 | ⟨hd, hlt, hle⟩
        · omega
        · rw [hrel2p] at hd hlt
          obtain ⟨k, hk⟩ := hd
          have hpos : 0 < H.relIndex (Subgroup.normalizer (H : Set G) ⊓ M) :=
            Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
          have hkge2 : 2 ≤ k := by nlinarith
          nlinarith
      · have hle := normal_prime_index_fiber_le_normalizer M hp hM U.val U.property.2
        have hm1 := Subgroup.relIndex_mul_relIndex H U.val M U.property.1 U.property.2
        rw [hrel2p] at hm1
        have hHU_ne1 : H.relIndex U.val ≠ 1 := fun h1 =>
          hUH (le_antisymm (Subgroup.relIndex_eq_one.mp h1) U.property.1)
        have hHU_pos : 0 < H.relIndex U.val := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
        have hHU_ge2 : 2 ≤ H.relIndex U.val := by omega
        have hUrel_le : U.val.relIndex M ≤ p := by nlinarith
        have hm2 := Subgroup.relIndex_mul_relIndex U.val (Subgroup.normalizer (U.val : Set G) ⊓ M) M
          (le_inf Subgroup.le_normalizer U.property.2) inf_le_right
        have hpos2 : 0 < (Subgroup.normalizer (U.val : Set G) ⊓ M).relIndex M :=
          Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
        have : U.val.relIndex (Subgroup.normalizer (U.val : Set G) ⊓ M) ≤ U.val.relIndex M := by nlinarith
        omega
    have hrest : (∑ U ∈ Finset.univ.erase M0, (1 + Nat.card {K : Subgroup G // K ⊓ M = U.val ∧ ¬ K ≤ M})) ≤ (p + 2) * (p + 1) := by
      calc (∑ U ∈ Finset.univ.erase M0, (1 + Nat.card {K : Subgroup G // K ⊓ M = U.val ∧ ¬ K ≤ M})) ≤ ∑ _U ∈ Finset.univ.erase M0, (p + 1) :=
              Finset.sum_le_sum hfOther
        _ = (Finset.univ.erase M0).card * (p + 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (p + 2) * (p + 1) := by
              apply Nat.mul_le_mul_right
              rw [Finset.card_erase_of_mem (Finset.mem_univ M0), Finset.card_univ,
                ← Nat.card_eq_fintype_card]
              omega
    nlinarith

/-- Case `m = 45`: minimally transitive non-normal `H` in solvable `G` has `|[H, G]| ≤ 12`. -/
lemma case_45_min_trans {G : Type} [Group G] [Finite G] [Group.IsSolvable G]
    (H : Subgroup G) (hH : H.index = 45) (hnot : ¬ H.Normal)
    (hmin : ∀ P : Subgroup G, (∀ g : G, ∃ x ∈ P, ∃ h ∈ H, x * h = g) → P = ⊤) :
    Nat.card {K : Subgroup G // H ≤ K} ≤ 12 := by
  classical
  have h3 : Nat.Prime 3 := by decide
  have h5 : Nat.Prime 5 := by decide
  have : Nontrivial G := nontrivial_of_index_gt_one H (by rw [hH]; omega)
  obtain ⟨M, hMnorm, r, hr, hM⟩ := exists_normal_prime_index_of_solvable (G := G)
  have hHM : H ≤ M := le_normal_prime_index_of_min_trans hr hM hmin
  have hmul := Subgroup.relIndex_mul_index hHM
  rw [hM, hH] at hmul
  have hr_cases : (r = 5 ∧ H.relIndex M = 9) ∨ (r = 3 ∧ H.relIndex M = 15) := by
    have hd : r ∣ 45 := ⟨H.relIndex M, by linarith⟩
    have hle := Nat.le_of_dvd (by decide) hd
    have hpos := hr.pos
    interval_cases r
    all_goals first
      | (exfalso; revert hr; decide)
      | (exfalso; revert hd; decide)
      | (right; exact ⟨rfl, by omega⟩)
      | (left; exact ⟨rfl, by omega⟩)
  let : Fintype {U : Subgroup G // H ≤ U ∧ U ≤ M} := Fintype.ofFinite _
  rw [normal_prime_index_interval_sum M H hHM]
  rcases hr_cases with ⟨rfl, hrel9⟩ | ⟨rfl, hrel15⟩
  · -- Subcase r = 5, [M : H] = 9: |[H, M]| ≤ 6, and n_5 ∣ 9, n_5 ≡ 1 (mod 5) => n_5 = 1 ALWAYS!
    have hHM_card : Nat.card {U : Subgroup G // H ≤ U ∧ U ≤ M} ≤ 6 := by
      rw [Nat.card_congr (intervalSubgroupOfEquiv M H hHM)]
      exact (card_interval_p2 (H.subgroupOf M) h3 (by rw [show (H.subgroupOf M).index = 9 from hrel9]; norm_num)).2
    calc (∑ U : {U : Subgroup G // H ≤ U ∧ U ≤ M}, _)
        ≤ ∑ _U : {U : Subgroup G // H ≤ U ∧ U ≤ M}, 2 := Finset.sum_le_sum fun U _ => by
            have hm1 := Subgroup.relIndex_mul_relIndex H U.val M U.property.1 U.property.2
            have hm2 := Subgroup.relIndex_mul_relIndex U.val (Subgroup.normalizer (U.val : Set G) ⊓ M) M
              (le_inf Subgroup.le_normalizer U.property.2) inf_le_right
            have hd9 : U.val.relIndex (Subgroup.normalizer (U.val : Set G) ⊓ M) ∣ 9 := by
              rw [hrel9] at hm1
              exact dvd_trans ⟨_, hm2.symm⟩ ⟨H.relIndex U.val, by linarith⟩
            have hndvd5 : ¬ 5 ∣ U.val.relIndex (Subgroup.normalizer (U.val : Set G) ⊓ M) := fun h =>
              (by decide : ¬ 5 ∣ 9) (h.trans hd9)
            rcases normal_prime_index_fiber_sylow M h5 hM U.val U.property.2 hndvd5 with h0 | ⟨n, hle, hdn, hmod⟩
            · omega
            · have hn9 : n ∣ 9 := hdn.trans hd9
              have hnle := Nat.le_of_dvd (by decide) hn9
              have hnpos : 0 < n := Nat.pos_of_ne_zero (fun h0 => by rw [h0] at hn9; revert hn9; decide)
              interval_cases n
              · omega
              all_goals first | (exfalso; revert hn9; decide) | (exfalso; revert hmod; decide)
      _ = Nat.card {U : Subgroup G // H ≤ U ∧ U ≤ M} * 2 := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
      _ ≤ 12 := by omega
  · -- Subcase r = 3, [M : H] = 15: |[H, M]| ≤ 4!
    have hHM_card : Nat.card {U : Subgroup G // H ≤ U ∧ U ≤ M} ≤ 4 := by
      rw [Nat.card_congr (intervalSubgroupOfEquiv M H hHM)]
      have hb := card_interval_pq_le (H.subgroupOf M) h3 h5 (by decide) hrel15
      simpa using hb
    let M0 : {U : Subgroup G // H ≤ U ∧ U ≤ M} := ⟨M, hHM, le_rfl⟩
    let H0 : {U : Subgroup G // H ≤ U ∧ U ≤ M} := ⟨H, le_rfl, hHM⟩
    have hMneH : M0 ≠ H0 := fun h => by
      have : M = H := congrArg Subtype.val h
      rw [this, Subgroup.relIndex_self] at hrel15; omega
    let mid : Finset {U : Subgroup G // H ≤ U ∧ U ≤ M} := (Finset.univ.erase M0).erase H0
    have hmid_card : mid.card ≤ 2 := by
      have h1 : H0 ∈ Finset.univ.erase M0 := Finset.mem_erase.mpr ⟨hMneH.symm, Finset.mem_univ _⟩
      rw [Finset.card_erase_of_mem h1, Finset.card_erase_of_mem (Finset.mem_univ M0),
        Finset.card_univ, ← Nat.card_eq_fintype_card]
      omega
    have hsplit : (Finset.univ : Finset {U : Subgroup G // H ≤ U ∧ U ≤ M}) =
        insert M0 (insert H0 mid) := by
      ext U; simp only [mid, Finset.mem_univ, Finset.mem_insert, Finset.mem_erase, true_iff]
      by_cases h1 : U = M0; · exact Or.inl h1
      by_cases h2 : U = H0; · exact Or.inr (Or.inl h2)
      exact Or.inr (Or.inr ⟨h2, h1, trivial⟩)
    rw [hsplit, Finset.sum_insert (by simp [mid, hMneH]), Finset.sum_insert (by simp [mid])]
    have hfM : 1 + Nat.card {K : Subgroup G // K ⊓ M = M ∧ ¬ K ≤ M} ≤ 2 := by
      have hle := normal_prime_index_fiber_le_normalizer M h3 hM M le_rfl
      rw [inf_eq_right.mpr Subgroup.le_normalizer, Subgroup.relIndex_self] at hle; omega
    have hfH : 1 + Nat.card {K : Subgroup G // K ⊓ M = H ∧ ¬ K ≤ M} ≤ 4 := by
      rcases fiber_H_proper_divisor_of_not_normal M h3 hM H hHM hnot with h0 | ⟨hd, hlt, hle⟩
      · omega
      · rw [hrel15] at hd hlt
        have hNM_opts : H.relIndex (Subgroup.normalizer (H : Set G) ⊓ M) = 1 ∨
            H.relIndex (Subgroup.normalizer (H : Set G) ⊓ M) = 3 ∨
            H.relIndex (Subgroup.normalizer (H : Set G) ⊓ M) = 5 := by
          have hpos : 0 < H.relIndex (Subgroup.normalizer (H : Set G) ⊓ M) :=
            Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
          interval_cases h : H.relIndex (Subgroup.normalizer (H : Set G) ⊓ M)
          · left; rfl
          · exfalso; revert hd; decide
          · right; left; rfl
          · exfalso; revert hd; decide
          · right; right; rfl
          all_goals (exfalso; revert hd; decide)
        rcases hNM_opts with h1 | h3' | h5'
        · omega
        · omega
        · have hndvd3 : ¬ 3 ∣ H.relIndex (Subgroup.normalizer (H : Set G) ⊓ M) := by rw [h5']; decide
          rcases normal_prime_index_fiber_sylow M h3 hM H hHM hndvd3 with h0 | ⟨n, hlen, hdn, hmod⟩
          · omega
          · rw [h5'] at hdn
            have hnle := Nat.le_of_dvd (by decide) hdn
            have hnpos : 0 < n := Nat.pos_of_ne_zero (fun h0 => by rw [h0] at hdn; revert hdn; decide)
            interval_cases n
            · omega
            all_goals first | (exfalso; revert hdn; decide) | (exfalso; revert hmod; decide)
    -- For mid (≤ 2 elements): at most 1 is normal of index 3 (contributes ≤ 4); every other contributes ≤ 2!
    let midN3 := mid.filter (fun U => U.val.relIndex M = 3 ∧ (U.val.subgroupOf M).Normal)
    let midRest := mid.filter (fun U => ¬ (U.val.relIndex M = 3 ∧ (U.val.subgroupOf M).Normal))
    have hmidN3_le : midN3.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
      have haP := (Finset.mem_filter.mp ha).2
      have hbP := (Finset.mem_filter.mp hb).2
      have : (a.val.subgroupOf M).Normal := haP.2
      have hnsq : ¬ 3 ^ 2 ∣ (H.subgroupOf M).index := by
        rw [show (H.subgroupOf M).index = 15 from hrel15]; decide
      have heq := eq_of_normal_prime_index_not_sq (Subgroup.subgroupOf_mono M a.property.1)
        (Subgroup.subgroupOf_mono M b.property.1) h3 haP.1 hbP.1 hnsq
      have hinf := Subgroup.subgroupOf_inj.mp heq
      rw [inf_eq_left.mpr a.property.2, inf_eq_left.mpr b.property.2] at hinf
      exact Subtype.ext hinf
    have hmid_disj : Disjoint midN3 midRest := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hmid_union : midN3 ∪ midRest = mid := finset_filter_union_not mid _
    have hmid_card_eq : midN3.card + midRest.card = mid.card := by
      rw [← Finset.card_union_of_disjoint hmid_disj, hmid_union]
    have hmid_sum : (∑ U ∈ mid, (1 + Nat.card {K : Subgroup G // K ⊓ M = U.val ∧ ¬ K ≤ M})) ≤ 6 := by
      rw [← hmid_union, Finset.sum_union hmid_disj]
      have sN3 : (∑ U ∈ midN3, (1 + Nat.card {K : Subgroup G // K ⊓ M = U.val ∧ ¬ K ≤ M})) ≤ midN3.card * 4 := by
        calc (∑ U ∈ midN3, (1 + Nat.card {K : Subgroup G // K ⊓ M = U.val ∧ ¬ K ≤ M})) ≤ ∑ _U ∈ midN3, 4 := Finset.sum_le_sum fun U hU => by
                have hle := normal_prime_index_fiber_le_normalizer M h3 hM U.val U.property.2
                have hm := Subgroup.relIndex_mul_relIndex U.val (Subgroup.normalizer (U.val : Set G) ⊓ M) M
                  (le_inf Subgroup.le_normalizer U.property.2) inf_le_right
                rw [(Finset.mem_filter.mp hU).2.1] at hm
                have hpos : 0 < (Subgroup.normalizer (U.val : Set G) ⊓ M).relIndex M :=
                  Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
                have : U.val.relIndex (Subgroup.normalizer (U.val : Set G) ⊓ M) ≤ 3 := by nlinarith
                omega
          _ = midN3.card * 4 := by rw [Finset.sum_const, smul_eq_mul]
      have sRest : (∑ U ∈ midRest, (1 + Nat.card {K : Subgroup G // K ⊓ M = U.val ∧ ¬ K ≤ M})) ≤ midRest.card * 2 := by
        calc (∑ U ∈ midRest, (1 + Nat.card {K : Subgroup G // K ⊓ M = U.val ∧ ¬ K ≤ M})) ≤ ∑ _U ∈ midRest, 2 := Finset.sum_le_sum fun U hU => by
                have hUmem := (Finset.mem_filter.mp hU).1
                have hUneg := (Finset.mem_filter.mp hU).2
                have hUneM : U.val ≠ M := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hUmem).2).1 (Subtype.ext h)
                have hUneH : U.val ≠ H := fun h => (Finset.mem_erase.mp hUmem).1 (Subtype.ext h)
                have hm := Subgroup.relIndex_mul_relIndex H U.val M U.property.1 U.property.2
                rw [hrel15] at hm
                have hUrel_ne1 : U.val.relIndex M ≠ 1 := fun h1 => hUneM (le_antisymm U.property.2 (Subgroup.relIndex_eq_one.mp h1))
                have hHU_ne1 : H.relIndex U.val ≠ 1 := fun h1 => hUneH (le_antisymm (Subgroup.relIndex_eq_one.mp h1) U.property.1)
                have hUrel_opts : U.val.relIndex M = 3 ∨ U.val.relIndex M = 5 := by
                  have hd : U.val.relIndex M ∣ 15 := ⟨H.relIndex U.val, by linarith⟩
                  have hle := Nat.le_of_dvd (by decide) hd
                  have hpos : 0 < U.val.relIndex M := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
                  interval_cases h : U.val.relIndex M
                  · exact absurd rfl hUrel_ne1
                  · exfalso; revert hd; decide
                  · left; rfl
                  · exfalso; revert hd; decide
                  · right; rfl
                  all_goals first | (exfalso; revert hd; decide) | (exfalso; omega)
                rcases hUrel_opts with h3' | h5'
                · have hnn : ¬ (U.val.subgroupOf M).Normal := fun hn => hUneg ⟨h3', hn⟩
                  have hf1 := fiber_le_one_of_prime_index_not_normal M h3 hM U.val U.property.2 h3 h3' hnn
                  omega
                · have hm2 := Subgroup.relIndex_mul_relIndex U.val (Subgroup.normalizer (U.val : Set G) ⊓ M) M
                    (le_inf Subgroup.le_normalizer U.property.2) inf_le_right
                  rw [h5'] at hm2
                  have hd5 : U.val.relIndex (Subgroup.normalizer (U.val : Set G) ⊓ M) ∣ 5 := ⟨_, hm2.symm⟩
                  have hndvd3 : ¬ 3 ∣ U.val.relIndex (Subgroup.normalizer (U.val : Set G) ⊓ M) :=
                    fun h => (by decide : ¬ 3 ∣ 5) (h.trans hd5)
                  rcases normal_prime_index_fiber_sylow M h3 hM U.val U.property.2 hndvd3 with h0 | ⟨n, hlen, hdn, hmod⟩
                  · omega
                  · have hn5 : n ∣ 5 := hdn.trans hd5
                    have hnle := Nat.le_of_dvd (by decide) hn5
                    have hnpos : 0 < n := Nat.pos_of_ne_zero (fun h0 => by rw [h0] at hn5; revert hn5; decide)
                    interval_cases n
                    · omega
                    all_goals first | (exfalso; revert hn5; decide) | (exfalso; revert hmod; decide)
          _ = midRest.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
      omega
    dsimp only [M0, H0]; omega

/-- Witness for `m = 30`: `D_{15}` has order `30` and at least `18` subgroups. -/
lemma witness_30 :
    ∃ (Γ : Type) (_ : Group Γ), Nat.card Γ = 30 ∧ 18 ≤ Nat.card (Subgroup Γ) := by
  classical
  let : Fintype (AddSubgroup (ZMod 15)) := Fintype.ofFinite _
  obtain ⟨Γ, _, hcard, hsum⟩ := witness_dihedral_general 15 (by decide)
  refine ⟨Γ, inferInstance, by omega, ?_⟩
  have hne : (⊤ : AddSubgroup (ZMod 15)) ≠ ⊥ := by
    intro h; have := congrArg (fun W : AddSubgroup (ZMod 15) => Nat.card W) h
    rw [AddSubgroup.card_top, AddSubgroup.card_bot, Nat.card_zmod] at this; omega
  have hsub : (∑ W ∈ ({⊤, ⊥} : Finset (AddSubgroup (ZMod 15))), (1 + W.index)) ≤
      ∑ W : AddSubgroup (ZMod 15), (1 + W.index) :=
    Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  rw [Finset.sum_pair hne, AddSubgroup.index_top, AddSubgroup.index_bot, Nat.card_zmod] at hsub
  omega

/-- Case `m = 30`: minimally transitive non-normal `H` in solvable `G` has `|[H, G]| ≤ 18`. -/
lemma case_30_min_trans {G : Type} [Group G] [Finite G] [Group.IsSolvable G]
    (H : Subgroup G) (hH : H.index = 30) (hnot : ¬ H.Normal)
    (hmin : ∀ P : Subgroup G, (∀ g : G, ∃ x ∈ P, ∃ h ∈ H, x * h = g) → P = ⊤) :
    Nat.card {K : Subgroup G // H ≤ K} ≤ 18 := by
  classical
  have h2 : Nat.Prime 2 := Nat.prime_two
  have h3 : Nat.Prime 3 := by decide
  have h5 : Nat.Prime 5 := by decide
  have : Nontrivial G := nontrivial_of_index_gt_one H (by rw [hH]; omega)
  obtain ⟨M, hMnorm, r, hr, hM⟩ := exists_normal_prime_index_of_solvable (G := G)
  have hHM : H ≤ M := le_normal_prime_index_of_min_trans hr hM hmin
  have hmul := Subgroup.relIndex_mul_index hHM
  rw [hM, hH] at hmul
  have hr_cases : (r = 5 ∧ H.relIndex M = 6) ∨ (r = 3 ∧ H.relIndex M = 10) ∨ (r = 2 ∧ H.relIndex M = 15) := by
    have hd : r ∣ 30 := ⟨H.relIndex M, by linarith⟩
    have hle := Nat.le_of_dvd (by decide) hd
    have hpos := hr.pos
    interval_cases r
    all_goals first
      | (exfalso; revert hr; decide)
      | (exfalso; revert hd; decide)
      | (right; right; exact ⟨rfl, by omega⟩)
      | (right; left; exact ⟨rfl, by omega⟩)
      | (left; exact ⟨rfl, by omega⟩)
  let : Fintype {U : Subgroup G // H ≤ U ∧ U ≤ M} := Fintype.ofFinite _
  rw [normal_prime_index_interval_sum M H hHM]
  rcases hr_cases with ⟨rfl, hrel6⟩ | ⟨rfl, hrel10⟩ | ⟨rfl, hrel15⟩
  · -- r = 5, [M : H] = 6: |[H, M]| ≤ 6, every U has f_out(U) ≤ 1! (Since n_5 ∣ [N_M(U):U] ≤ 6, and = 6 only for U=H ⊴ M where f_out=0!)
    have hHM_card : Nat.card {U : Subgroup G // H ≤ U ∧ U ≤ M} ≤ 6 := by
      rw [Nat.card_congr (intervalSubgroupOfEquiv M H hHM)]
      have hb := card_interval_pq_le (H.subgroupOf M) h2 h3 (by decide) hrel6
      simpa using hb
    calc (∑ U : {U : Subgroup G // H ≤ U ∧ U ≤ M}, _)
        ≤ ∑ _U : {U : Subgroup G // H ≤ U ∧ U ≤ M}, 2 := Finset.sum_le_sum fun U _ => by
            by_cases hUH : U.val = H
            · rw [hUH]
              rcases fiber_H_proper_divisor_of_not_normal M h5 hM H hHM hnot with h0 | ⟨hd, hlt, _⟩
              · omega
              · rw [hrel6] at hd hlt
                have hndvd5 : ¬ 5 ∣ H.relIndex (Subgroup.normalizer (H : Set G) ⊓ M) := fun h =>
                  (by decide : ¬ 5 ∣ 6) (h.trans hd)
                rcases normal_prime_index_fiber_sylow M h5 hM H hHM hndvd5 with h0 | ⟨n, hlen, hdn, hmod⟩
                · omega
                · have hnle : n < 6 := lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) hdn) hlt
                  have hnpos : 0 < n := Nat.pos_of_ne_zero (fun h0 => by rw [h0] at hdn; exact Subgroup.index_ne_zero_of_finite (zero_dvd_iff.mp hdn))
                  interval_cases n
                  · omega
                  all_goals (exfalso; revert hmod; decide)
            · have hm1 := Subgroup.relIndex_mul_relIndex H U.val M U.property.1 U.property.2
              have hm2 := Subgroup.relIndex_mul_relIndex U.val (Subgroup.normalizer (U.val : Set G) ⊓ M) M
                (le_inf Subgroup.le_normalizer U.property.2) inf_le_right
              rw [hrel6] at hm1
              have hHU_ne1 : H.relIndex U.val ≠ 1 := fun h1 =>
                hUH (le_antisymm (Subgroup.relIndex_eq_one.mp h1) U.property.1)
              have hHU_pos : 0 < H.relIndex U.val := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
              have hHU_ge2 : 2 ≤ H.relIndex U.val := by omega
              have hU_lt6 : U.val.relIndex M < 6 := by nlinarith
              have hNM_dvd : U.val.relIndex (Subgroup.normalizer (U.val : Set G) ⊓ M) ∣ 6 :=
                dvd_trans ⟨_, hm2.symm⟩ ⟨H.relIndex U.val, by linarith⟩
              have hNM_lt6 : U.val.relIndex (Subgroup.normalizer (U.val : Set G) ⊓ M) < 6 :=
                lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) ⟨_, hm2.symm⟩) hU_lt6
              have hndvd5 : ¬ 5 ∣ U.val.relIndex (Subgroup.normalizer (U.val : Set G) ⊓ M) := fun h =>
                (by decide : ¬ 5 ∣ 6) (h.trans hNM_dvd)
              rcases normal_prime_index_fiber_sylow M h5 hM U.val U.property.2 hndvd5 with h0 | ⟨n, hlen, hdn, hmod⟩
              · omega
              · have hnlt6 : n < 6 := lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) hdn) hNM_lt6
                have hnpos : 0 < n := Nat.pos_of_ne_zero (fun h0 => by rw [h0] at hdn; exact Subgroup.index_ne_zero_of_finite (zero_dvd_iff.mp hdn))
                interval_cases n
                · omega
                all_goals (exfalso; revert hmod; decide)
      _ = Nat.card {U : Subgroup G // H ≤ U ∧ U ≤ M} * 2 := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
      _ ≤ 18 := by omega
  · -- r = 3, [M : H] = 10: |[H, M]| ≤ 8, every U has f_out(U) ≤ 1! (Since n_3 ∣ [N_M(U):U] < 10 and ∣ 10 => n_3 = 1!)
    have hHM_card : Nat.card {U : Subgroup G // H ≤ U ∧ U ≤ M} ≤ 8 := by
      rw [Nat.card_congr (intervalSubgroupOfEquiv M H hHM)]
      have hb := card_interval_pq_le (H.subgroupOf M) h2 h5 (by decide) hrel10
      simpa using hb
    calc (∑ U : {U : Subgroup G // H ≤ U ∧ U ≤ M}, _)
        ≤ ∑ _U : {U : Subgroup G // H ≤ U ∧ U ≤ M}, 2 := Finset.sum_le_sum fun U _ => by
            by_cases hUH : U.val = H
            · rw [hUH]
              rcases fiber_H_proper_divisor_of_not_normal M h3 hM H hHM hnot with h0 | ⟨hd, hlt, _⟩
              · omega
              · rw [hrel10] at hd hlt
                have hndvd3 : ¬ 3 ∣ H.relIndex (Subgroup.normalizer (H : Set G) ⊓ M) := fun h =>
                  (by decide : ¬ 3 ∣ 10) (h.trans hd)
                rcases normal_prime_index_fiber_sylow M h3 hM H hHM hndvd3 with h0 | ⟨n, hlen, hdn, hmod⟩
                · omega
                · have hn10 : n ∣ 10 := hdn.trans hd
                  have hnlt : n < 10 := lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) hdn) hlt
                  have hnpos : 0 < n := Nat.pos_of_ne_zero (fun h0 => by rw [h0] at hn10; revert hn10; decide)
                  interval_cases n
                  · omega
                  all_goals first | (exfalso; revert hn10; decide) | (exfalso; revert hmod; decide)
            · have hm1 := Subgroup.relIndex_mul_relIndex H U.val M U.property.1 U.property.2
              have hm2 := Subgroup.relIndex_mul_relIndex U.val (Subgroup.normalizer (U.val : Set G) ⊓ M) M
                (le_inf Subgroup.le_normalizer U.property.2) inf_le_right
              rw [hrel10] at hm1
              have hHU_ne1 : H.relIndex U.val ≠ 1 := fun h1 =>
                hUH (le_antisymm (Subgroup.relIndex_eq_one.mp h1) U.property.1)
              have hHU_pos : 0 < H.relIndex U.val := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
              have hHU_ge2 : 2 ≤ H.relIndex U.val := by omega
              have hU_lt10 : U.val.relIndex M < 10 := by nlinarith
              have hNM_dvd : U.val.relIndex (Subgroup.normalizer (U.val : Set G) ⊓ M) ∣ 10 :=
                dvd_trans ⟨_, hm2.symm⟩ ⟨H.relIndex U.val, by linarith⟩
              have hNM_lt10 : U.val.relIndex (Subgroup.normalizer (U.val : Set G) ⊓ M) < 10 :=
                lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) ⟨_, hm2.symm⟩) hU_lt10
              have hndvd3 : ¬ 3 ∣ U.val.relIndex (Subgroup.normalizer (U.val : Set G) ⊓ M) := fun h =>
                (by decide : ¬ 3 ∣ 10) (h.trans hNM_dvd)
              rcases normal_prime_index_fiber_sylow M h3 hM U.val U.property.2 hndvd3 with h0 | ⟨n, hlen, hdn, hmod⟩
              · omega
              · have hn10 : n ∣ 10 := hdn.trans hNM_dvd
                have hnlt : n < 10 := lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) hdn) hNM_lt10
                have hnpos : 0 < n := Nat.pos_of_ne_zero (fun h0 => by rw [h0] at hn10; revert hn10; decide)
                interval_cases n
                · omega
                all_goals first | (exfalso; revert hn10; decide) | (exfalso; revert hmod; decide)
      _ = Nat.card {U : Subgroup G // H ≤ U ∧ U ≤ M} * 2 := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
      _ ≤ 18 := by omega
  · -- r = 2, [M : H] = 15: |[H, M]| ≤ 4. M (≤ 2), H (≤ 6), ≤ 2 mid (at most 1 normal index-3 ≤ 4 and at most 1 normal index-5 ≤ 6; any non-normal ≤ 2 => mid ≤ 10), total ≤ 18!
    have hHM_card : Nat.card {U : Subgroup G // H ≤ U ∧ U ≤ M} ≤ 4 := by
      rw [Nat.card_congr (intervalSubgroupOfEquiv M H hHM)]
      have hb := card_interval_pq_le (H.subgroupOf M) h3 h5 (by decide) hrel15
      simpa using hb
    let M0 : {U : Subgroup G // H ≤ U ∧ U ≤ M} := ⟨M, hHM, le_rfl⟩
    let H0 : {U : Subgroup G // H ≤ U ∧ U ≤ M} := ⟨H, le_rfl, hHM⟩
    have hMneH : M0 ≠ H0 := fun h => by
      have : M = H := congrArg Subtype.val h
      rw [this, Subgroup.relIndex_self] at hrel15; omega
    let mid : Finset {U : Subgroup G // H ≤ U ∧ U ≤ M} := (Finset.univ.erase M0).erase H0
    have hmid_card : mid.card ≤ 2 := by
      have h1 : H0 ∈ Finset.univ.erase M0 := Finset.mem_erase.mpr ⟨hMneH.symm, Finset.mem_univ _⟩
      rw [Finset.card_erase_of_mem h1, Finset.card_erase_of_mem (Finset.mem_univ M0),
        Finset.card_univ, ← Nat.card_eq_fintype_card]
      omega
    have hsplit : (Finset.univ : Finset {U : Subgroup G // H ≤ U ∧ U ≤ M}) =
        insert M0 (insert H0 mid) := by
      ext U; simp only [mid, Finset.mem_univ, Finset.mem_insert, Finset.mem_erase, true_iff]
      by_cases h1 : U = M0; · exact Or.inl h1
      by_cases h2' : U = H0; · exact Or.inr (Or.inl h2')
      exact Or.inr (Or.inr ⟨h2', h1, trivial⟩)
    rw [hsplit, Finset.sum_insert (by simp [mid, hMneH]), Finset.sum_insert (by simp [mid])]
    have hfM : 1 + Nat.card {K : Subgroup G // K ⊓ M = M ∧ ¬ K ≤ M} ≤ 2 := by
      have hle := normal_prime_index_fiber_le_normalizer M h2 hM M le_rfl
      rw [inf_eq_right.mpr Subgroup.le_normalizer, Subgroup.relIndex_self] at hle; omega
    have hfH : 1 + Nat.card {K : Subgroup G // K ⊓ M = H ∧ ¬ K ≤ M} ≤ 6 := by
      rcases fiber_H_proper_divisor_of_not_normal M h2 hM H hHM hnot with h0 | ⟨hd, hlt, hle⟩
      · omega
      · rw [hrel15] at hd hlt
        obtain ⟨k, hk⟩ := hd
        have hpos : 0 < H.relIndex (Subgroup.normalizer (H : Set G) ⊓ M) :=
          Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
        have hk3 : 3 ≤ k := by
          by_contra hlt
          have hk12 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
          rcases hk12 with rfl | rfl | rfl <;> omega
        nlinarith
    -- Split mid into midN5 (normal index 5, card ≤ 1, term ≤ 6) and rest (card ≤ 2 - midN5.card, term ≤ 4)!
    let midN5 := mid.filter (fun U => U.val.relIndex M = 5 ∧ (U.val.subgroupOf M).Normal)
    let midRest := mid.filter (fun U => ¬ (U.val.relIndex M = 5 ∧ (U.val.subgroupOf M).Normal))
    have hmidN5_le : midN5.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
      have haP := (Finset.mem_filter.mp ha).2
      have hbP := (Finset.mem_filter.mp hb).2
      have : (a.val.subgroupOf M).Normal := haP.2
      have hnsq : ¬ 5 ^ 2 ∣ (H.subgroupOf M).index := by
        rw [show (H.subgroupOf M).index = 15 from hrel15]; decide
      have heq := eq_of_normal_prime_index_not_sq (Subgroup.subgroupOf_mono M a.property.1)
        (Subgroup.subgroupOf_mono M b.property.1) h5 haP.1 hbP.1 hnsq
      have hinf := Subgroup.subgroupOf_inj.mp heq
      rw [inf_eq_left.mpr a.property.2, inf_eq_left.mpr b.property.2] at hinf
      exact Subtype.ext hinf
    have hdisj : Disjoint midN5 midRest := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hunion : midN5 ∪ midRest = mid := finset_filter_union_not mid _
    have hcard_eq : midN5.card + midRest.card = mid.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hmid_sum : (∑ U ∈ mid, (1 + Nat.card {K : Subgroup G // K ⊓ M = U.val ∧ ¬ K ≤ M})) ≤ 10 := by
      rw [← hunion, Finset.sum_union hdisj]
      have sN5 : (∑ U ∈ midN5, (1 + Nat.card {K : Subgroup G // K ⊓ M = U.val ∧ ¬ K ≤ M})) ≤ midN5.card * 6 := by
        calc (∑ U ∈ midN5, (1 + Nat.card {K : Subgroup G // K ⊓ M = U.val ∧ ¬ K ≤ M})) ≤ ∑ _U ∈ midN5, 6 := Finset.sum_le_sum fun U hU => by
                have hle := normal_prime_index_fiber_le_normalizer M h2 hM U.val U.property.2
                have hm := Subgroup.relIndex_mul_relIndex U.val (Subgroup.normalizer (U.val : Set G) ⊓ M) M
                  (le_inf Subgroup.le_normalizer U.property.2) inf_le_right
                rw [(Finset.mem_filter.mp hU).2.1] at hm
                have hpos : 0 < (Subgroup.normalizer (U.val : Set G) ⊓ M).relIndex M :=
                  Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
                have : U.val.relIndex (Subgroup.normalizer (U.val : Set G) ⊓ M) ≤ 5 := by nlinarith
                omega
          _ = midN5.card * 6 := by rw [Finset.sum_const, smul_eq_mul]
      have sRest : (∑ U ∈ midRest, (1 + Nat.card {K : Subgroup G // K ⊓ M = U.val ∧ ¬ K ≤ M})) ≤ midRest.card * 4 := by
        calc (∑ U ∈ midRest, (1 + Nat.card {K : Subgroup G // K ⊓ M = U.val ∧ ¬ K ≤ M})) ≤ ∑ _U ∈ midRest, 4 := Finset.sum_le_sum fun U hU => by
                have hUmem := (Finset.mem_filter.mp hU).1
                have hUneg := (Finset.mem_filter.mp hU).2
                have hUneM : U.val ≠ M := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hUmem).2).1 (Subtype.ext h)
                have hUneH : U.val ≠ H := fun h => (Finset.mem_erase.mp hUmem).1 (Subtype.ext h)
                have hm := Subgroup.relIndex_mul_relIndex H U.val M U.property.1 U.property.2
                rw [hrel15] at hm
                have hUrel_ne1 : U.val.relIndex M ≠ 1 := fun h1 => hUneM (le_antisymm U.property.2 (Subgroup.relIndex_eq_one.mp h1))
                have hHU_ne1 : H.relIndex U.val ≠ 1 := fun h1 => hUneH (le_antisymm (Subgroup.relIndex_eq_one.mp h1) U.property.1)
                have hUrel_opts : U.val.relIndex M = 3 ∨ U.val.relIndex M = 5 := by
                  have hd : U.val.relIndex M ∣ 15 := ⟨H.relIndex U.val, by linarith⟩
                  have hle := Nat.le_of_dvd (by decide) hd
                  have hpos : 0 < U.val.relIndex M := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
                  interval_cases h : U.val.relIndex M
                  · exact absurd rfl hUrel_ne1
                  · exfalso; revert hd; decide
                  · left; rfl
                  · exfalso; revert hd; decide
                  · right; rfl
                  all_goals first | (exfalso; revert hd; decide) | (exfalso; omega)
                rcases hUrel_opts with h3' | h5'
                · have hle := normal_prime_index_fiber_le_normalizer M h2 hM U.val U.property.2
                  have hm2 := Subgroup.relIndex_mul_relIndex U.val (Subgroup.normalizer (U.val : Set G) ⊓ M) M
                    (le_inf Subgroup.le_normalizer U.property.2) inf_le_right
                  rw [h3'] at hm2
                  have hpos : 0 < (Subgroup.normalizer (U.val : Set G) ⊓ M).relIndex M :=
                    Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
                  have : U.val.relIndex (Subgroup.normalizer (U.val : Set G) ⊓ M) ≤ 3 := by nlinarith
                  omega
                · have hnn : ¬ (U.val.subgroupOf M).Normal := fun hn => hUneg ⟨h5', hn⟩
                  have hf1 := fiber_le_one_of_prime_index_not_normal M h2 hM U.val U.property.2 h5 h5' hnn
                  omega
          _ = midRest.card * 4 := by rw [Finset.sum_const, smul_eq_mul]
      omega
    dsimp only [M0, H0]; omega

/-- Case `m = 42`: minimally transitive non-normal `H` in solvable `G` has `|[H, G]| ≤ 36`. -/
lemma case_42_min_trans {G : Type} [Group G] [Finite G] [Group.IsSolvable G]
    (H : Subgroup G) (hH : H.index = 42) (hnot : ¬ H.Normal)
    (hmin : ∀ P : Subgroup G, (∀ g : G, ∃ x ∈ P, ∃ h ∈ H, x * h = g) → P = ⊤) :
    Nat.card {K : Subgroup G // H ≤ K} ≤ 36 := by
  classical
  have h2 : Nat.Prime 2 := Nat.prime_two
  have h3 : Nat.Prime 3 := by decide
  have h7 : Nat.Prime 7 := by decide
  have : Nontrivial G := nontrivial_of_index_gt_one H (by rw [hH]; omega)
  obtain ⟨M, hMnorm, r, hr, hM⟩ := exists_normal_prime_index_of_solvable (G := G)
  have hHM : H ≤ M := le_normal_prime_index_of_min_trans hr hM hmin
  have hmul := Subgroup.relIndex_mul_index hHM
  rw [hM, hH] at hmul
  have hr_cases : (r = 7 ∧ H.relIndex M = 6) ∨ (r = 3 ∧ H.relIndex M = 14) ∨ (r = 2 ∧ H.relIndex M = 21) := by
    have hd : r ∣ 42 := ⟨H.relIndex M, by linarith⟩
    have hle := Nat.le_of_dvd (by decide) hd
    have hpos := hr.pos
    interval_cases r
    all_goals first
      | (exfalso; revert hr; decide)
      | (exfalso; revert hd; decide)
      | (right; right; exact ⟨rfl, by omega⟩)
      | (right; left; exact ⟨rfl, by omega⟩)
      | (left; exact ⟨rfl, by omega⟩)
  let : Fintype {U : Subgroup G // H ≤ U ∧ U ≤ M} := Fintype.ofFinite _
  rw [normal_prime_index_interval_sum M H hHM]
  rcases hr_cases with ⟨rfl, hrel6⟩ | ⟨rfl, hrel14⟩ | ⟨rfl, hrel21⟩
  · -- r = 7, [M : H] = 6: |[H, M]| ≤ 6, n_7 ∣ 6 => n_7 = 1 ALWAYS => ≤ 12 ≤ 36!
    have hHM_card : Nat.card {U : Subgroup G // H ≤ U ∧ U ≤ M} ≤ 6 := by
      rw [Nat.card_congr (intervalSubgroupOfEquiv M H hHM)]
      have hb := card_interval_pq_le (H.subgroupOf M) h2 h3 (by decide) hrel6
      simpa using hb
    calc (∑ U : {U : Subgroup G // H ≤ U ∧ U ≤ M}, _)
        ≤ ∑ _U : {U : Subgroup G // H ≤ U ∧ U ≤ M}, 2 := Finset.sum_le_sum fun U _ => by
            have hm1 := Subgroup.relIndex_mul_relIndex H U.val M U.property.1 U.property.2
            have hm2 := Subgroup.relIndex_mul_relIndex U.val (Subgroup.normalizer (U.val : Set G) ⊓ M) M
              (le_inf Subgroup.le_normalizer U.property.2) inf_le_right
            rw [hrel6] at hm1
            have hd6 : U.val.relIndex (Subgroup.normalizer (U.val : Set G) ⊓ M) ∣ 6 :=
              dvd_trans ⟨_, hm2.symm⟩ ⟨H.relIndex U.val, by linarith⟩
            have hndvd7 : ¬ 7 ∣ U.val.relIndex (Subgroup.normalizer (U.val : Set G) ⊓ M) := fun h =>
              (by decide : ¬ 7 ∣ 6) (h.trans hd6)
            rcases normal_prime_index_fiber_sylow M h7 hM U.val U.property.2 hndvd7 with h0 | ⟨n, hlen, hdn, hmod⟩
            · omega
            · have hn6 : n ∣ 6 := hdn.trans hd6
              have hnle := Nat.le_of_dvd (by decide) hn6
              have hnpos : 0 < n := Nat.pos_of_ne_zero (fun h0 => by rw [h0] at hn6; revert hn6; decide)
              interval_cases n
              · omega
              all_goals (exfalso; revert hmod; decide)
      _ = Nat.card {U : Subgroup G // H ≤ U ∧ U ≤ M} * 2 := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
      _ ≤ 36 := by omega
  · -- r = 3, [M : H] = 14: |[H, M]| ≤ 10.
    -- M (≤ 2), H (≤ 8), mid (≤ 8): at most 1 normal index-7 (≤ 8), every other mid has index 2 (n_3∣2 => ≤ 2) or non-normal index 7 (≤ 2)!
    -- Total ≤ 2 + 8 + (8 * 2 + 6) = 32 ≤ 36!
    have hHM_card : Nat.card {U : Subgroup G // H ≤ U ∧ U ≤ M} ≤ 10 := by
      rw [Nat.card_congr (intervalSubgroupOfEquiv M H hHM)]
      have hb := card_interval_pq_le (H.subgroupOf M) h2 h7 (by decide) hrel14
      simpa using hb
    let M0 : {U : Subgroup G // H ≤ U ∧ U ≤ M} := ⟨M, hHM, le_rfl⟩
    let H0 : {U : Subgroup G // H ≤ U ∧ U ≤ M} := ⟨H, le_rfl, hHM⟩
    have hMneH : M0 ≠ H0 := fun h => by
      have : M = H := congrArg Subtype.val h; rw [this, Subgroup.relIndex_self] at hrel14; omega
    let mid : Finset {U : Subgroup G // H ≤ U ∧ U ≤ M} := (Finset.univ.erase M0).erase H0
    have hmid_card : mid.card ≤ 8 := by
      have h1 : H0 ∈ Finset.univ.erase M0 := Finset.mem_erase.mpr ⟨hMneH.symm, Finset.mem_univ _⟩
      rw [Finset.card_erase_of_mem h1, Finset.card_erase_of_mem (Finset.mem_univ M0),
        Finset.card_univ, ← Nat.card_eq_fintype_card]; omega
    have hsplit : (Finset.univ : Finset {U : Subgroup G // H ≤ U ∧ U ≤ M}) =
        insert M0 (insert H0 mid) := by
      ext U; simp only [mid, Finset.mem_univ, Finset.mem_insert, Finset.mem_erase, true_iff]
      by_cases h1 : U = M0; · exact Or.inl h1
      by_cases h2' : U = H0; · exact Or.inr (Or.inl h2')
      exact Or.inr (Or.inr ⟨h2', h1, trivial⟩)
    rw [hsplit, Finset.sum_insert (by simp [mid, hMneH]), Finset.sum_insert (by simp [mid])]
    have hfM : 1 + Nat.card {K : Subgroup G // K ⊓ M = M ∧ ¬ K ≤ M} ≤ 2 := by
      have hle := normal_prime_index_fiber_le_normalizer M h3 hM M le_rfl
      rw [inf_eq_right.mpr Subgroup.le_normalizer, Subgroup.relIndex_self] at hle; omega
    have hfH : 1 + Nat.card {K : Subgroup G // K ⊓ M = H ∧ ¬ K ≤ M} ≤ 8 := by
      rcases fiber_H_proper_divisor_of_not_normal M h3 hM H hHM hnot with h0 | ⟨hd, hlt, hle⟩
      · omega
      · rw [hrel14] at hd hlt
        obtain ⟨k, hk⟩ := hd
        have hpos : 0 < H.relIndex (Subgroup.normalizer (H : Set G) ⊓ M) :=
          Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
        have hk2 : 2 ≤ k := by nlinarith
        nlinarith
    let midN7 := mid.filter (fun U => U.val.relIndex M = 7 ∧ (U.val.subgroupOf M).Normal)
    let midRest := mid.filter (fun U => ¬ (U.val.relIndex M = 7 ∧ (U.val.subgroupOf M).Normal))
    have hmidN7_le : midN7.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
      have haP := (Finset.mem_filter.mp ha).2
      have hbP := (Finset.mem_filter.mp hb).2
      have : (a.val.subgroupOf M).Normal := haP.2
      have hnsq : ¬ 7 ^ 2 ∣ (H.subgroupOf M).index := by
        rw [show (H.subgroupOf M).index = 14 from hrel14]; decide
      have heq := eq_of_normal_prime_index_not_sq (Subgroup.subgroupOf_mono M a.property.1)
        (Subgroup.subgroupOf_mono M b.property.1) h7 haP.1 hbP.1 hnsq
      have hinf := Subgroup.subgroupOf_inj.mp heq
      rw [inf_eq_left.mpr a.property.2, inf_eq_left.mpr b.property.2] at hinf
      exact Subtype.ext hinf
    have hdisj : Disjoint midN7 midRest := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hunion : midN7 ∪ midRest = mid := finset_filter_union_not mid _
    have hcard_eq : midN7.card + midRest.card = mid.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hmid_sum : (∑ U ∈ mid, (1 + Nat.card {K : Subgroup G // K ⊓ M = U.val ∧ ¬ K ≤ M})) ≤ 22 := by
      rw [← hunion, Finset.sum_union hdisj]
      have sN7 : (∑ U ∈ midN7, (1 + Nat.card {K : Subgroup G // K ⊓ M = U.val ∧ ¬ K ≤ M})) ≤ midN7.card * 8 := by
        calc (∑ U ∈ midN7, (1 + Nat.card {K : Subgroup G // K ⊓ M = U.val ∧ ¬ K ≤ M})) ≤ ∑ _U ∈ midN7, 8 := Finset.sum_le_sum fun U hU => by
                have hle := normal_prime_index_fiber_le_normalizer M h3 hM U.val U.property.2
                have hm := Subgroup.relIndex_mul_relIndex U.val (Subgroup.normalizer (U.val : Set G) ⊓ M) M
                  (le_inf Subgroup.le_normalizer U.property.2) inf_le_right
                rw [(Finset.mem_filter.mp hU).2.1] at hm
                have hpos : 0 < (Subgroup.normalizer (U.val : Set G) ⊓ M).relIndex M :=
                  Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
                have : U.val.relIndex (Subgroup.normalizer (U.val : Set G) ⊓ M) ≤ 7 := by nlinarith
                omega
          _ = midN7.card * 8 := by rw [Finset.sum_const, smul_eq_mul]
      have sRest : (∑ U ∈ midRest, (1 + Nat.card {K : Subgroup G // K ⊓ M = U.val ∧ ¬ K ≤ M})) ≤ midRest.card * 2 := by
        calc (∑ U ∈ midRest, (1 + Nat.card {K : Subgroup G // K ⊓ M = U.val ∧ ¬ K ≤ M})) ≤ ∑ _U ∈ midRest, 2 := Finset.sum_le_sum fun U hU => by
                have hUmem := (Finset.mem_filter.mp hU).1
                have hUneg := (Finset.mem_filter.mp hU).2
                have hUneM : U.val ≠ M := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hUmem).2).1 (Subtype.ext h)
                have hUneH : U.val ≠ H := fun h => (Finset.mem_erase.mp hUmem).1 (Subtype.ext h)
                have hm := Subgroup.relIndex_mul_relIndex H U.val M U.property.1 U.property.2
                rw [hrel14] at hm
                have hUrel_ne1 : U.val.relIndex M ≠ 1 := fun h1 => hUneM (le_antisymm U.property.2 (Subgroup.relIndex_eq_one.mp h1))
                have hHU_ne1 : H.relIndex U.val ≠ 1 := fun h1 => hUneH (le_antisymm (Subgroup.relIndex_eq_one.mp h1) U.property.1)
                have hUrel_opts : U.val.relIndex M = 2 ∨ U.val.relIndex M = 7 := by
                  have hd : U.val.relIndex M ∣ 14 := ⟨H.relIndex U.val, by linarith⟩
                  have hle := Nat.le_of_dvd (by decide) hd
                  have hpos : 0 < U.val.relIndex M := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
                  interval_cases h : U.val.relIndex M
                  · exact absurd rfl hUrel_ne1
                  · left; rfl
                  · exfalso; revert hd; decide
                  · exfalso; revert hd; decide
                  · exfalso; revert hd; decide
                  · exfalso; revert hd; decide
                  · right; rfl
                  all_goals first | (exfalso; revert hd; decide) | (exfalso; omega)
                rcases hUrel_opts with h2' | h7'
                · have hm2 := Subgroup.relIndex_mul_relIndex U.val (Subgroup.normalizer (U.val : Set G) ⊓ M) M
                    (le_inf Subgroup.le_normalizer U.property.2) inf_le_right
                  rw [h2'] at hm2
                  have hd2 : U.val.relIndex (Subgroup.normalizer (U.val : Set G) ⊓ M) ∣ 2 := ⟨_, hm2.symm⟩
                  have hndvd3 : ¬ 3 ∣ U.val.relIndex (Subgroup.normalizer (U.val : Set G) ⊓ M) :=
                    fun h => (by decide : ¬ 3 ∣ 2) (h.trans hd2)
                  rcases normal_prime_index_fiber_sylow M h3 hM U.val U.property.2 hndvd3 with h0 | ⟨n, hlen, hdn, hmod⟩
                  · omega
                  · have hn2 : n ∣ 2 := hdn.trans hd2
                    have hnle := Nat.le_of_dvd (by decide) hn2
                    have hnpos : 0 < n := Nat.pos_of_ne_zero (fun h0 => by rw [h0] at hn2; revert hn2; decide)
                    interval_cases n
                    · omega
                    · exfalso; revert hmod; decide
                · have hnn : ¬ (U.val.subgroupOf M).Normal := fun hn => hUneg ⟨h7', hn⟩
                  have hf1 := fiber_le_one_of_prime_index_not_normal M h3 hM U.val U.property.2 h7 h7' hnn
                  omega
          _ = midRest.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
      omega
    dsimp only [M0, H0]; omega
  · -- r = 2, [M : H] = 21: |[H, M]| ≤ 10.
    -- M (≤ 2), H (≤ 8), mid (≤ 8): at most 1 normal index-3 (≤ 4), at most 1 normal index-7 (≤ 8), rest ≤ 2 => mid ≤ 24, total ≤ 34 ≤ 36!
    have hHM_card : Nat.card {U : Subgroup G // H ≤ U ∧ U ≤ M} ≤ 10 := by
      rw [Nat.card_congr (intervalSubgroupOfEquiv M H hHM)]
      have hb := card_interval_pq_le (H.subgroupOf M) h3 h7 (by decide) hrel21
      simpa using hb
    let M0 : {U : Subgroup G // H ≤ U ∧ U ≤ M} := ⟨M, hHM, le_rfl⟩
    let H0 : {U : Subgroup G // H ≤ U ∧ U ≤ M} := ⟨H, le_rfl, hHM⟩
    have hMneH : M0 ≠ H0 := fun h => by
      have : M = H := congrArg Subtype.val h; rw [this, Subgroup.relIndex_self] at hrel21; omega
    let mid : Finset {U : Subgroup G // H ≤ U ∧ U ≤ M} := (Finset.univ.erase M0).erase H0
    have hmid_card : mid.card ≤ 8 := by
      have h1 : H0 ∈ Finset.univ.erase M0 := Finset.mem_erase.mpr ⟨hMneH.symm, Finset.mem_univ _⟩
      rw [Finset.card_erase_of_mem h1, Finset.card_erase_of_mem (Finset.mem_univ M0),
        Finset.card_univ, ← Nat.card_eq_fintype_card]; omega
    have hsplit : (Finset.univ : Finset {U : Subgroup G // H ≤ U ∧ U ≤ M}) =
        insert M0 (insert H0 mid) := by
      ext U; simp only [mid, Finset.mem_univ, Finset.mem_insert, Finset.mem_erase, true_iff]
      by_cases h1 : U = M0; · exact Or.inl h1
      by_cases h2' : U = H0; · exact Or.inr (Or.inl h2')
      exact Or.inr (Or.inr ⟨h2', h1, trivial⟩)
    rw [hsplit, Finset.sum_insert (by simp [mid, hMneH]), Finset.sum_insert (by simp [mid])]
    have hfM : 1 + Nat.card {K : Subgroup G // K ⊓ M = M ∧ ¬ K ≤ M} ≤ 2 := by
      have hle := normal_prime_index_fiber_le_normalizer M h2 hM M le_rfl
      rw [inf_eq_right.mpr Subgroup.le_normalizer, Subgroup.relIndex_self] at hle; omega
    have hfH : 1 + Nat.card {K : Subgroup G // K ⊓ M = H ∧ ¬ K ≤ M} ≤ 8 := by
      rcases fiber_H_proper_divisor_of_not_normal M h2 hM H hHM hnot with h0 | ⟨hd, hlt, hle⟩
      · omega
      · rw [hrel21] at hd hlt
        obtain ⟨k, hk⟩ := hd
        have hpos : 0 < H.relIndex (Subgroup.normalizer (H : Set G) ⊓ M) :=
          Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
        have hk3 : 3 ≤ k := by
          by_contra hlt
          have hk12 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
          rcases hk12 with rfl | rfl | rfl <;> omega
        nlinarith
    let midN3 := mid.filter (fun U => U.val.relIndex M = 3 ∧ (U.val.subgroupOf M).Normal)
    let midN7 := mid.filter (fun U => U.val.relIndex M = 7 ∧ (U.val.subgroupOf M).Normal)
    let midRest := mid.filter (fun U => ¬ (U.val.relIndex M = 3 ∧ (U.val.subgroupOf M).Normal) ∧
      ¬ (U.val.relIndex M = 7 ∧ (U.val.subgroupOf M).Normal))
    have hmidN3_le : midN3.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
      have haP := (Finset.mem_filter.mp ha).2; have hbP := (Finset.mem_filter.mp hb).2
      have : (a.val.subgroupOf M).Normal := haP.2
      have hnsq : ¬ 3 ^ 2 ∣ (H.subgroupOf M).index := by rw [show (H.subgroupOf M).index = 21 from hrel21]; decide
      have hinf := Subgroup.subgroupOf_inj.mp (eq_of_normal_prime_index_not_sq
        (Subgroup.subgroupOf_mono M a.property.1) (Subgroup.subgroupOf_mono M b.property.1) h3 haP.1 hbP.1 hnsq)
      rw [inf_eq_left.mpr a.property.2, inf_eq_left.mpr b.property.2] at hinf; exact Subtype.ext hinf
    have hmidN7_le : midN7.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
      have haP := (Finset.mem_filter.mp ha).2; have hbP := (Finset.mem_filter.mp hb).2
      have : (a.val.subgroupOf M).Normal := haP.2
      have hnsq : ¬ 7 ^ 2 ∣ (H.subgroupOf M).index := by rw [show (H.subgroupOf M).index = 21 from hrel21]; decide
      have hinf := Subgroup.subgroupOf_inj.mp (eq_of_normal_prime_index_not_sq
        (Subgroup.subgroupOf_mono M a.property.1) (Subgroup.subgroupOf_mono M b.property.1) h7 haP.1 hbP.1 hnsq)
      rw [inf_eq_left.mpr a.property.2, inf_eq_left.mpr b.property.2] at hinf; exact Subtype.ext hinf
    have d1 : Disjoint midN3 midN7 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    have d2 : Disjoint (midN3 ∪ midN7) midRest := by
      rw [Finset.disjoint_left]; intro U hU hUR
      simp only [midN3, midN7, midRest, Finset.mem_union, Finset.mem_filter] at hU hUR
      rcases hU with ⟨_, h3'⟩ | ⟨_, h7'⟩
      · exact hUR.2.1 h3'
      · exact hUR.2.2 h7'
    have hunion : midN3 ∪ midN7 ∪ midRest = mid := by
      ext U; simp only [midN3, midN7, midRest, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases h3' : U.val.relIndex M = 3 ∧ (U.val.subgroupOf M).Normal
        · exact Or.inl (Or.inl ⟨h, h3'⟩)
        · by_cases h7' : U.val.relIndex M = 7 ∧ (U.val.subgroupOf M).Normal
          · exact Or.inl (Or.inr ⟨h, h7'⟩)
          · exact Or.inr ⟨h, h3', h7'⟩
    have hcard_eq : midN3.card + midN7.card + midRest.card = mid.card := by
      rw [← Finset.card_union_of_disjoint d1, ← Finset.card_union_of_disjoint d2, hunion]
    have hmid_sum : (∑ U ∈ mid, (1 + Nat.card {K : Subgroup G // K ⊓ M = U.val ∧ ¬ K ≤ M})) ≤ 24 := by
      rw [← hunion, Finset.sum_union d2, Finset.sum_union d1]
      have sN3 : (∑ U ∈ midN3, (1 + Nat.card {K : Subgroup G // K ⊓ M = U.val ∧ ¬ K ≤ M})) ≤ midN3.card * 4 := by
        calc (∑ U ∈ midN3, (1 + Nat.card {K : Subgroup G // K ⊓ M = U.val ∧ ¬ K ≤ M})) ≤ ∑ _U ∈ midN3, 4 := Finset.sum_le_sum fun U hU => by
                have hle := normal_prime_index_fiber_le_normalizer M h2 hM U.val U.property.2
                have hm := Subgroup.relIndex_mul_relIndex U.val (Subgroup.normalizer (U.val : Set G) ⊓ M) M
                  (le_inf Subgroup.le_normalizer U.property.2) inf_le_right
                rw [(Finset.mem_filter.mp hU).2.1] at hm
                have hpos : 0 < (Subgroup.normalizer (U.val : Set G) ⊓ M).relIndex M :=
                  Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
                have : U.val.relIndex (Subgroup.normalizer (U.val : Set G) ⊓ M) ≤ 3 := by nlinarith
                omega
          _ = midN3.card * 4 := by rw [Finset.sum_const, smul_eq_mul]
      have sN7 : (∑ U ∈ midN7, (1 + Nat.card {K : Subgroup G // K ⊓ M = U.val ∧ ¬ K ≤ M})) ≤ midN7.card * 8 := by
        calc (∑ U ∈ midN7, (1 + Nat.card {K : Subgroup G // K ⊓ M = U.val ∧ ¬ K ≤ M})) ≤ ∑ _U ∈ midN7, 8 := Finset.sum_le_sum fun U hU => by
                have hle := normal_prime_index_fiber_le_normalizer M h2 hM U.val U.property.2
                have hm := Subgroup.relIndex_mul_relIndex U.val (Subgroup.normalizer (U.val : Set G) ⊓ M) M
                  (le_inf Subgroup.le_normalizer U.property.2) inf_le_right
                rw [(Finset.mem_filter.mp hU).2.1] at hm
                have hpos : 0 < (Subgroup.normalizer (U.val : Set G) ⊓ M).relIndex M :=
                  Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
                have : U.val.relIndex (Subgroup.normalizer (U.val : Set G) ⊓ M) ≤ 7 := by nlinarith
                omega
          _ = midN7.card * 8 := by rw [Finset.sum_const, smul_eq_mul]
      have sRest : (∑ U ∈ midRest, (1 + Nat.card {K : Subgroup G // K ⊓ M = U.val ∧ ¬ K ≤ M})) ≤ midRest.card * 2 := by
        calc (∑ U ∈ midRest, (1 + Nat.card {K : Subgroup G // K ⊓ M = U.val ∧ ¬ K ≤ M})) ≤ ∑ _U ∈ midRest, 2 := Finset.sum_le_sum fun U hU => by
                have hUmem := (Finset.mem_filter.mp hU).1
                have hUneg := (Finset.mem_filter.mp hU).2
                have hUneM : U.val ≠ M := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hUmem).2).1 (Subtype.ext h)
                have hUneH : U.val ≠ H := fun h => (Finset.mem_erase.mp hUmem).1 (Subtype.ext h)
                have hm := Subgroup.relIndex_mul_relIndex H U.val M U.property.1 U.property.2
                rw [hrel21] at hm
                have hUrel_ne1 : U.val.relIndex M ≠ 1 := fun h1 => hUneM (le_antisymm U.property.2 (Subgroup.relIndex_eq_one.mp h1))
                have hHU_ne1 : H.relIndex U.val ≠ 1 := fun h1 => hUneH (le_antisymm (Subgroup.relIndex_eq_one.mp h1) U.property.1)
                have hUrel_opts : U.val.relIndex M = 3 ∨ U.val.relIndex M = 7 := by
                  have hd : U.val.relIndex M ∣ 21 := ⟨H.relIndex U.val, by linarith⟩
                  have hle := Nat.le_of_dvd (by decide) hd
                  have hpos : 0 < U.val.relIndex M := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
                  interval_cases h : U.val.relIndex M
                  · exact absurd rfl hUrel_ne1
                  · exfalso; revert hd; decide
                  · left; rfl
                  · exfalso; revert hd; decide
                  · exfalso; revert hd; decide
                  · exfalso; revert hd; decide
                  · right; rfl
                  all_goals first | (exfalso; revert hd; decide) | (exfalso; omega)
                rcases hUrel_opts with h3' | h7'
                · have hnn : ¬ (U.val.subgroupOf M).Normal := fun hn => hUneg.1 ⟨h3', hn⟩
                  have hf1 := fiber_le_one_of_prime_index_not_normal M h2 hM U.val U.property.2 h3 h3' hnn
                  omega
                · have hnn : ¬ (U.val.subgroupOf M).Normal := fun hn => hUneg.2 ⟨h7', hn⟩
                  have hf1 := fiber_le_one_of_prime_index_not_normal M h2 hM U.val U.property.2 h7 h7' hnn
                  omega
          _ = midRest.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
      omega
    dsimp only [M0, H0]; omega

end EasyCompositeCases

end MO242Le100


/-!
Part 3B of mo-242299 (|G| ≤ 100):
- Shared 2-group & order-96 structure helpers
- Hard composite cases: `40`, `36`, `24`, `48`
- Master theorem `solvable_le_100`
-/

namespace MO242Le100

open Subgroup

lemma subgroupOfEquivOfLe_apply' {G : Type*} [Group G] {H K : Subgroup G} (hle : H ≤ K)
    (a : H.subgroupOf K) : Subgroup.subgroupOfEquivOfLe hle a = ⟨a.val.val, a.property⟩ := rfl

lemma subgroupOfEquivOfLe_symm_apply' {G : Type*} [Group G] {H K : Subgroup G} (hle : H ≤ K)
    (x : H) : (Subgroup.subgroupOfEquivOfLe hle).symm x = ⟨⟨x.val, hle x.property⟩, x.property⟩ := rfl

-- ============================================================================
-- Section 5C: Shared Helpers for 2-Groups, Order-24, and Order-96
-- ============================================================================

section HardCaseHelpers

/-- For non-normal `H` of index `8` (resp. `16`) in finite `M`, the intersection `D` of all
    index-2 subgroups containing `H` is normal in `M` with `H < D`, bounding index-2 count by `3` (resp. `7`). -/
lemma non_normal_index2_count_le_8 {M : Type} [Group M] [Finite M]
    (H : Subgroup M) (hH : H.index = 8) (hnot : ¬ H.Normal) :
    Nat.card {U : Subgroup M // H ≤ U ∧ U.index = 2} ≤ 3 := by
  classical
  let D : Subgroup M := ⨅ U : {U : Subgroup M // H ≤ U ∧ U.index = 2}, U.val
  have hDnorm : D.Normal := Subgroup.normal_iInf_normal fun U => normal_of_index_two U.val U.property.2
  have hHD : H ≤ D := le_iInf fun U => U.property.1
  have hHneD : H ≠ D := fun h => hnot (h ▸ hDnorm)
  have hD_dvd : D.index ∣ 8 := hH ▸ Subgroup.index_dvd_of_le hHD
  have hD_ne8 : D.index ≠ 8 := fun h => hHneD (subgroup_eq_of_le_of_index_eq hHD (h.trans hH.symm)).symm
  have hD_opts : D.index = 1 ∨ D.index = 2 ∨ D.index = 4 := by
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (show D.index ∣ 2 ^ 3 from hD_dvd)
    interval_cases k <;> simp_all
  have hleD (U : {U : Subgroup M // H ≤ U ∧ U.index = 2}) : D ≤ U.val := iInf_le _ U
  let f : {U : Subgroup M // H ≤ U ∧ U.index = 2} → {U : Subgroup M // D ≤ U ∧ U.index = 2} :=
    fun U => ⟨U.val, hleD U, U.property.2⟩
  have hf : Function.Injective f := fun a b h => Subtype.ext (congrArg (fun x => x.val) h)
  refine (Nat.card_le_card_of_injective f hf).trans ?_
  rcases hD_opts with h1 | h2 | h4
  · have : IsEmpty {U : Subgroup M // D ≤ U ∧ U.index = 2} := ⟨fun U => by
      have htop : D = ⊤ := Subgroup.index_eq_one.mp h1
      have hUtop : U.val = ⊤ := top_le_iff.mp (htop ▸ U.property.1)
      have hU2 := U.property.2; rw [hUtop, Subgroup.index_top] at hU2; omega⟩
    rw [nat_card_eq_zero_of_isEmpty]; omega
  · have : Subsingleton {U : Subgroup M // D ≤ U ∧ U.index = 2} := ⟨fun a b => Subtype.ext (by
      exact (subgroup_eq_of_le_of_index_eq a.property.1 (a.property.2.trans h2.symm)).trans
        (subgroup_eq_of_le_of_index_eq b.property.1 (b.property.2.trans h2.symm)).symm)⟩
    exact (Finite.card_le_one_iff_subsingleton.mpr inferInstance).trans (by omega)
  · exact (card_interval_p2 D Nat.prime_two (by rw [h4]; norm_num)).1

lemma non_normal_index2_count_le_16 {M : Type} [Group M] [Finite M]
    (H : Subgroup M) (hH : H.index = 16) (hnot : ¬ H.Normal) :
    Nat.card {U : Subgroup M // H ≤ U ∧ U.index = 2} ≤ 7 := by
  classical
  let D : Subgroup M := ⨅ U : {U : Subgroup M // H ≤ U ∧ U.index = 2}, U.val
  have hDnorm : D.Normal := Subgroup.normal_iInf_normal fun U => normal_of_index_two U.val U.property.2
  have hHD : H ≤ D := le_iInf fun U => U.property.1
  have hHneD : H ≠ D := fun h => hnot (h ▸ hDnorm)
  have hD_dvd : D.index ∣ 16 := hH ▸ Subgroup.index_dvd_of_le hHD
  have hD_ne16 : D.index ≠ 16 := fun h => hHneD (subgroup_eq_of_le_of_index_eq hHD (h.trans hH.symm)).symm
  have hD_opts : D.index = 1 ∨ D.index = 2 ∨ D.index = 4 ∨ D.index = 8 := by
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (show D.index ∣ 2 ^ 4 from hD_dvd)
    interval_cases k <;> simp_all
  let f : {U : Subgroup M // H ≤ U ∧ U.index = 2} → {U : Subgroup M // D ≤ U ∧ U.index = 2} :=
    fun U => ⟨U.val, iInf_le _ U, U.property.2⟩
  have hf : Function.Injective f := fun a b h => Subtype.ext (congrArg (fun x => x.val) h)
  refine (Nat.card_le_card_of_injective f hf).trans ?_
  rcases hD_opts with h1 | h2 | h4 | h8
  · have : IsEmpty {U : Subgroup M // D ≤ U ∧ U.index = 2} := ⟨fun U => by
      have hUtop : U.val = ⊤ := top_le_iff.mp ((Subgroup.index_eq_one.mp h1) ▸ U.property.1)
      have hU2 := U.property.2; rw [hUtop, Subgroup.index_top] at hU2; omega⟩
    rw [nat_card_eq_zero_of_isEmpty]; omega
  · have : Subsingleton {U : Subgroup M // D ≤ U ∧ U.index = 2} := ⟨fun a b => Subtype.ext (by
      exact (subgroup_eq_of_le_of_index_eq a.property.1 (a.property.2.trans h2.symm)).trans
        (subgroup_eq_of_le_of_index_eq b.property.1 (b.property.2.trans h2.symm)).symm)⟩
    exact (Finite.card_le_one_iff_subsingleton.mpr inferInstance).trans (by omega)
  · exact ((card_interval_p2 D Nat.prime_two (by rw [h4]; norm_num)).1).trans (by omega)
  · exact (card_interval_8 D h8).1

/-- For non-normal `H` of index `8` (resp. `16`) in `M`, every `U ∈ [H, M]` with `[U : H] = 2`
    lies in `N_M(H) < M`, so there are at most `3` (resp. `7`) such `U`. -/
lemma non_normal_index_half_count_le_8 {M : Type} [Group M] [Finite M]
    (H : Subgroup M) (hH : H.index = 8) (hnot : ¬ H.Normal) :
    Nat.card {U : Subgroup M // H ≤ U ∧ U.index = 4} ≤ 3 := by
  classical
  let N := Subgroup.normalizer (H : Set M)
  have hHN : H ≤ N := Subgroup.le_normalizer
  have hNne : N ≠ ⊤ := fun h => hnot (Subgroup.normalizer_eq_top_iff.mp h)
  have hUleN (U : Subgroup M) (hHU : H ≤ U) (hU4 : U.index = 4) : U ≤ N := by
    have hrel2 : (H.subgroupOf U).index = 2 := by
      have hm := Subgroup.relIndex_mul_index hHU; rw [hU4, hH] at hm
      change (H.subgroupOf U).index * 4 = 8 at hm; omega
    have hHnormU := normal_of_index_two (H.subgroupOf U) hrel2
    intro u hu
    rw [Subgroup.mem_normalizer_iff]; intro h; constructor
    · intro hh; exact hHnormU.conj_mem ⟨h, hHU hh⟩ hh ⟨u, hu⟩
    · intro hconj
      have hinv := hHnormU.conj_mem ⟨u * h * u⁻¹, hHU hconj⟩ hconj ⟨u⁻¹, U.inv_mem hu⟩
      have heq : u⁻¹ * (u * h * u⁻¹) * (u⁻¹)⁻¹ = h := by group
      exact heq ▸ hinv
  have hHN_dvd : (H.subgroupOf N).index ∣ 8 := by
    have hm := Subgroup.relIndex_mul_index hHN; rw [hH] at hm; exact ⟨N.index, hm.symm⟩
  have hHN_ne8 : (H.subgroupOf N).index ≠ 8 := by
    intro h8
    have hm := Subgroup.relIndex_mul_index hHN; rw [hH] at hm
    change (H.subgroupOf N).index * N.index = 8 at hm
    rw [h8] at hm
    exact hNne (Subgroup.index_eq_one.mp (by omega))
  have hHN_opts : (H.subgroupOf N).index = 1 ∨ (H.subgroupOf N).index = 2 ∨ (H.subgroupOf N).index = 4 := by
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (show (H.subgroupOf N).index ∣ 2 ^ 3 from hHN_dvd)
    interval_cases k <;> simp_all
  let f : {U : Subgroup M // H ≤ U ∧ U.index = 4} →
      {L : Subgroup N // H.subgroupOf N ≤ L ∧ (H.subgroupOf N).relIndex L = 2} := fun U =>
    ⟨U.val.subgroupOf N, Subgroup.subgroupOf_mono N U.property.1, by
      have hle := hUleN U.val U.property.1 U.property.2
      have hrel : H.relIndex U.val = 2 := by
        have hm := Subgroup.relIndex_mul_index U.property.1; rw [U.property.2, hH] at hm; omega
      let e : U.val.subgroupOf N ≃* U.val := Subgroup.subgroupOfEquivOfLe hle
      have hmap : ((H.subgroupOf N).subgroupOf (U.val.subgroupOf N)).map e.toMonoidHom = H.subgroupOf U.val := by
        ext ⟨x, hx⟩; simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, MulEquiv.coe_toMonoidHom, e,
          subgroupOfEquivOfLe_apply']
        exact ⟨fun ⟨⟨⟨y, _⟩, _⟩, ha, hax⟩ => by have : y = x := congrArg Subtype.val hax; subst this; exact ha,
          fun hxH => ⟨⟨⟨x, hle hx⟩, hx⟩, hxH, rfl⟩⟩
      change ((H.subgroupOf N).subgroupOf (U.val.subgroupOf N)).index = 2
      exact (Subgroup.index_map_equiv _ e).symm.trans (by change (Subgroup.map e.toMonoidHom _).index = _; rw [hmap]; exact hrel)⟩
  have hf : Function.Injective f := fun a b h => by
    have hsub := Subgroup.subgroupOf_inj.mp (congrArg Subtype.val h)
    rw [inf_eq_left.mpr (hUleN a.val a.property.1 a.property.2),
      inf_eq_left.mpr (hUleN b.val b.property.1 b.property.2)] at hsub
    exact Subtype.ext hsub
  refine (Nat.card_le_card_of_injective f hf).trans ?_
  rcases hHN_opts with h1 | h2 | h4
  · have : IsEmpty {L : Subgroup N // H.subgroupOf N ≤ L ∧ (H.subgroupOf N).relIndex L = 2} := ⟨fun L => by
      have hm := Subgroup.relIndex_mul_index L.property.1; rw [h1, L.property.2] at hm; omega⟩
    rw [nat_card_eq_zero_of_isEmpty]; omega
  · have : Subsingleton {L : Subgroup N // H.subgroupOf N ≤ L ∧ (H.subgroupOf N).relIndex L = 2} := ⟨fun a b => by
      have ha1 : a.val.index = 1 := by
        have hm := Subgroup.relIndex_mul_index a.property.1; rw [h2, a.property.2] at hm; omega
      have hb1 : b.val.index = 1 := by
        have hm := Subgroup.relIndex_mul_index b.property.1; rw [h2, b.property.2] at hm; omega
      exact Subtype.ext ((Subgroup.index_eq_one.mp ha1).trans (Subgroup.index_eq_one.mp hb1).symm)⟩
    exact (Finite.card_le_one_iff_subsingleton.mpr inferInstance).trans (by omega)
  · let g : {L : Subgroup N // H.subgroupOf N ≤ L ∧ (H.subgroupOf N).relIndex L = 2} →
        {L : Subgroup N // H.subgroupOf N ≤ L ∧ L.index = 2} := fun L =>
      ⟨L.val, L.property.1, by have hm := Subgroup.relIndex_mul_index L.property.1; rw [h4, L.property.2] at hm; omega⟩
    have hg : Function.Injective g := fun a b h => Subtype.ext (congrArg (fun x => x.val) h)
    exact (Nat.card_le_card_of_injective g hg).trans
      (card_interval_p2 (H.subgroupOf N) Nat.prime_two (by rw [h4]; norm_num)).1

lemma non_normal_index_half_count_le_16 {M : Type} [Group M] [Finite M]
    (H : Subgroup M) (hH : H.index = 16) (hnot : ¬ H.Normal) :
    Nat.card {U : Subgroup M // H ≤ U ∧ U.index = 8} ≤ 7 := by
  classical
  let N := Subgroup.normalizer (H : Set M)
  have hHN : H ≤ N := Subgroup.le_normalizer
  have hNne : N ≠ ⊤ := fun h => hnot (Subgroup.normalizer_eq_top_iff.mp h)
  have hUleN (U : Subgroup M) (hHU : H ≤ U) (hU8 : U.index = 8) : U ≤ N := by
    have hrel2 : (H.subgroupOf U).index = 2 := by
      have hm := Subgroup.relIndex_mul_index hHU; rw [hU8, hH] at hm
      change (H.subgroupOf U).index * 8 = 16 at hm; omega
    have hHnormU := normal_of_index_two (H.subgroupOf U) hrel2
    intro u hu
    rw [Subgroup.mem_normalizer_iff]; intro h; constructor
    · intro hh; exact hHnormU.conj_mem ⟨h, hHU hh⟩ hh ⟨u, hu⟩
    · intro hconj
      have hinv := hHnormU.conj_mem ⟨u * h * u⁻¹, hHU hconj⟩ hconj ⟨u⁻¹, U.inv_mem hu⟩
      have heq : u⁻¹ * (u * h * u⁻¹) * (u⁻¹)⁻¹ = h := by group
      exact heq ▸ hinv
  have hHN_dvd : (H.subgroupOf N).index ∣ 16 := by
    have hm := Subgroup.relIndex_mul_index hHN; rw [hH] at hm; exact ⟨N.index, hm.symm⟩
  have hHN_ne16 : (H.subgroupOf N).index ≠ 16 := by
    intro h16
    have hm := Subgroup.relIndex_mul_index hHN; rw [hH] at hm
    change (H.subgroupOf N).index * N.index = 16 at hm; rw [h16] at hm
    exact hNne (Subgroup.index_eq_one.mp (by omega))
  have hHN_opts : (H.subgroupOf N).index = 1 ∨ (H.subgroupOf N).index = 2 ∨
      (H.subgroupOf N).index = 4 ∨ (H.subgroupOf N).index = 8 := by
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (show (H.subgroupOf N).index ∣ 2 ^ 4 from hHN_dvd)
    interval_cases k <;> simp_all
  let f : {U : Subgroup M // H ≤ U ∧ U.index = 8} →
      {L : Subgroup N // H.subgroupOf N ≤ L ∧ (H.subgroupOf N).relIndex L = 2} := fun U =>
    ⟨U.val.subgroupOf N, Subgroup.subgroupOf_mono N U.property.1, by
      have hle := hUleN U.val U.property.1 U.property.2
      have hrel : H.relIndex U.val = 2 := by
        have hm := Subgroup.relIndex_mul_index U.property.1; rw [U.property.2, hH] at hm; omega
      let e : U.val.subgroupOf N ≃* U.val := Subgroup.subgroupOfEquivOfLe hle
      have hmap : ((H.subgroupOf N).subgroupOf (U.val.subgroupOf N)).map e.toMonoidHom = H.subgroupOf U.val := by
        ext ⟨x, hx⟩; simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, MulEquiv.coe_toMonoidHom, e,
          subgroupOfEquivOfLe_apply']
        exact ⟨fun ⟨⟨⟨y, _⟩, _⟩, ha, hax⟩ => by have : y = x := congrArg Subtype.val hax; subst this; exact ha,
          fun hxH => ⟨⟨⟨x, hle hx⟩, hx⟩, hxH, rfl⟩⟩
      change ((H.subgroupOf N).subgroupOf (U.val.subgroupOf N)).index = 2
      exact (Subgroup.index_map_equiv _ e).symm.trans (by change (Subgroup.map e.toMonoidHom _).index = _; rw [hmap]; exact hrel)⟩
  have hf : Function.Injective f := fun a b h => by
    have hsub := Subgroup.subgroupOf_inj.mp (congrArg Subtype.val h)
    rw [inf_eq_left.mpr (hUleN a.val a.property.1 a.property.2),
      inf_eq_left.mpr (hUleN b.val b.property.1 b.property.2)] at hsub
    exact Subtype.ext hsub
  refine (Nat.card_le_card_of_injective f hf).trans ?_
  rcases hHN_opts with h1 | h2 | h4 | h8
  · have : IsEmpty {L : Subgroup N // H.subgroupOf N ≤ L ∧ (H.subgroupOf N).relIndex L = 2} := ⟨fun L => by
      have hm := Subgroup.relIndex_mul_index L.property.1; rw [h1, L.property.2] at hm; omega⟩
    rw [nat_card_eq_zero_of_isEmpty]; omega
  · have : Subsingleton {L : Subgroup N // H.subgroupOf N ≤ L ∧ (H.subgroupOf N).relIndex L = 2} := ⟨fun a b => by
      have ha1 : a.val.index = 1 := by
        have hm := Subgroup.relIndex_mul_index a.property.1; rw [h2, a.property.2] at hm; omega
      have hb1 : b.val.index = 1 := by
        have hm := Subgroup.relIndex_mul_index b.property.1; rw [h2, b.property.2] at hm; omega
      exact Subtype.ext ((Subgroup.index_eq_one.mp ha1).trans (Subgroup.index_eq_one.mp hb1).symm)⟩
    exact (Finite.card_le_one_iff_subsingleton.mpr inferInstance).trans (by omega)
  · let g : {L : Subgroup N // H.subgroupOf N ≤ L ∧ (H.subgroupOf N).relIndex L = 2} →
        {L : Subgroup N // H.subgroupOf N ≤ L ∧ L.index = 2} := fun L =>
      ⟨L.val, L.property.1, by have hm := Subgroup.relIndex_mul_index L.property.1; rw [h4, L.property.2] at hm; omega⟩
    have hg : Function.Injective g := fun a b h => Subtype.ext (congrArg (fun x => x.val) h)
    exact ((Nat.card_le_card_of_injective g hg).trans
      (card_interval_p2 (H.subgroupOf N) Nat.prime_two (by rw [h4]; norm_num)).1).trans (by omega)
  · let g : {L : Subgroup N // H.subgroupOf N ≤ L ∧ (H.subgroupOf N).relIndex L = 2} →
        {L : Subgroup N // H.subgroupOf N ≤ L ∧ L.index = 4} := fun L =>
      ⟨L.val, L.property.1, by have hm := Subgroup.relIndex_mul_index L.property.1; rw [h8, L.property.2] at hm; omega⟩
    have hg : Function.Injective g := fun a b h => Subtype.ext (congrArg (fun x => x.val) h)
    exact (Nat.card_le_card_of_injective g hg).trans (card_interval_8 (H.subgroupOf N) h8).2.1

/-- Helper: if `n_p(G) = |G| / p` (wait: `|G| = q * 2^a` with `n_q = 2^a` and `q` prime),
    the `n_q * (q - 1)` elements of order `q` leave only `|G| / q` elements, forcing a unique normal Sylow 2-subgroup. -/
lemma unique_sylow2_of_max_sylow_odd {G : Type} [Group G] [Finite G] {q m : ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) (hG : Nat.card G = m * q)
    (hm2 : ∃ a : ℕ, m = 2 ^ a) (hnq : Nat.card (Sylow q G) = m) :
    ∃ P : Subgroup G, P.Normal ∧ Nat.card P = m ∧ P.index = q := by
  classical
  let : Fact q.Prime := ⟨hq⟩
  let : Fintype G := Fintype.ofFinite _
  let : Fintype (Sylow q G) := Fintype.ofFinite _
  obtain ⟨a, rfl⟩ := hm2
  have hq_ndvd_m : ¬ q ∣ 2 ^ a := fun hd => by
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    rcases k with _ | _ | k
    · exact hq.ne_one hk
    · exact hq2 hk
    · have : 2 ∣ q := ⟨2 ^ (k + 1), by rw [hk]; ring⟩
      rcases hq.eq_one_or_self_of_dvd _ this with h1 | h2
      · omega
      · exact hq2 h2.symm
  have hfacq : (Nat.card G).factorization q = 1 := by
    rw [hG, Nat.factorization_mul (pow_ne_zero a (by decide)) hq.ne_zero]
    simp only [Finsupp.coe_add, Pi.add_apply, hq.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd hq_ndvd_m, zero_add]
  have hfac2 : (Nat.card G).factorization 2 = a := by
    have h2ndvdq : ¬ 2 ∣ q := fun h => by
      rcases hq.eq_one_or_self_of_dvd _ h with h1 | h2
      · exact (by decide : 2 ≠ 1) h1
      · exact hq2 h2.symm
    rw [hG, Nat.factorization_mul (pow_ne_zero a (by decide)) hq.ne_zero]
    simp only [Finsupp.coe_add, Pi.add_apply, Nat.Prime.factorization_pow Nat.prime_two,
      Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd h2ndvdq, add_zero]
  have hSylq_card (Q : Sylow q G) : Nat.card (Q : Subgroup G) = q := by
    rw [Q.card_eq_multiplicity, hfacq, pow_one]
  let nonId (Q : Sylow q G) : Finset G := Finset.univ.filter (fun x => x ∈ (Q : Subgroup G) ∧ x ≠ 1)
  have hnonId_card (Q : Sylow q G) : (nonId Q).card = q - 1 := by
    let e : {x : G // x ∈ (Q : Subgroup G) ∧ x ≠ 1} ≃ {x : (Q : Subgroup G) // x ≠ 1} :=
      { toFun := fun x => ⟨⟨x.val, x.property.1⟩, fun h => x.property.2 (congrArg Subtype.val h)⟩
        invFun := fun x => ⟨x.val.val, x.val.property, fun h => x.property (Subtype.ext h)⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr e, card_ne_elem2, hSylq_card Q]
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Sylow q G)) nonId := by
    intro Q₁ _ Q₂ _ hne
    change Disjoint (nonId Q₁) (nonId Q₂)
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [nonId, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
    have hd : Nat.card ((Q₁ : Subgroup G) ⊓ Q₂ : Subgroup G) ∣ q := by
      have h := Subgroup.card_dvd_of_le (inf_le_left : (Q₁ : Subgroup G) ⊓ Q₂ ≤ Q₁)
      rwa [hSylq_card Q₁] at h
    rcases hq.eq_one_or_self_of_dvd _ hd with h1 | hq'
    · exact hx1.2 (Subgroup.mem_bot.mp ((Subgroup.card_eq_one.mp h1) ▸ ⟨hx1.1, hx2.1⟩))
    · have he1 := Subgroup.eq_of_le_of_card_ge (inf_le_left : (Q₁ : Subgroup G) ⊓ Q₂ ≤ Q₁) (by rw [hq', hSylq_card Q₁])
      have he2 := Subgroup.eq_of_le_of_card_ge (inf_le_right : (Q₁ : Subgroup G) ⊓ Q₂ ≤ Q₂) (by rw [hq', hSylq_card Q₂])
      exact hne (Sylow.ext (he1.symm.trans he2))
  let Sq : Finset G := Finset.univ.biUnion nonId
  have hSq_card : Sq.card = 2 ^ a * (q - 1) := by
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl (fun Q _ => hnonId_card Q),
      Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card, hnq]
  have hSq_ord (x : G) (hx : x ∈ Sq) : orderOf x = q := by
    obtain ⟨Q, _, hxQ⟩ := Finset.mem_biUnion.mp hx
    simp only [nonId, Finset.mem_filter, Finset.mem_univ, true_and] at hxQ
    have hd : orderOf x ∣ q := by
      have h := (Q : Subgroup G).orderOf_dvd_natCard hxQ.1
      rwa [hSylq_card Q] at h
    rcases hq.eq_one_or_self_of_dvd _ hd with h1 | hq'
    · exact absurd (orderOf_eq_one_iff.mp h1) hxQ.2
    · exact hq'
  let P0 : Sylow 2 G := default
  let P : Subgroup G := (P0 : Subgroup G)
  have hPcard : Nat.card P = 2 ^ a := by rw [P0.card_eq_multiplicity, hfac2]
  have hP_disj (x : G) (hxP : x ∈ P) : x ∉ Sq := by
    intro hxS
    have hordq := hSq_ord x hxS
    have hord2 : orderOf x ∣ 2 ^ a := by
      have h := P.orderOf_dvd_natCard hxP
      rwa [hPcard] at h
    exact hq_ndvd_m (hordq ▸ hord2)
  have hmemP_iff (x : G) : x ∈ P ↔ x ∉ Sq := by
    have hsub : Finset.univ.filter (fun x : G => x ∈ P) ⊆ Finset.univ \ Sq := fun x hx =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hP_disj x (Finset.mem_filter.mp hx).2⟩
    have hc1 : (Finset.univ.filter (fun x : G => x ∈ P)).card = 2 ^ a := by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, hPcard]
    have hc2 : (Finset.univ \ Sq).card = 2 ^ a := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ← Nat.card_eq_fintype_card, hG, hSq_card]
      have hq1 : 1 ≤ q := hq.one_le
      have hle : 2 ^ a * (q - 1) ≤ 2 ^ a * q := Nat.mul_le_mul_left _ (Nat.sub_le q 1)
      zify [hle, hq1]; ring
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hiff : x ∈ Finset.univ.filter (fun x : G => x ∈ P) ↔ x ∈ Finset.univ \ Sq := by rw [heq]
    simpa using hiff
  have hPnorm : P.Normal := by
    constructor; intro x hx g
    rw [hmemP_iff]; intro hconj
    have hordx : orderOf x = q := by rw [← orderOf_conj_eq g x]; exact hSq_ord _ hconj
    have hord2 : orderOf x ∣ 2 ^ a := by
      have h := P.orderOf_dvd_natCard hx
      rwa [hPcard] at h
    exact hq_ndvd_m (hordx ▸ hord2)
  have hPidx : P.index = q := by
    have hm := P.card_mul_index; rw [hPcard, hG] at hm
    exact Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) a) hm
  exact ⟨P, hPnorm, hPcard, hPidx⟩

/-- Structural trichotomy for any finite group of order `96`:
    1. Normal Sylow 3-subgroup `Q` (`|Q| = 3`), OR
    2. Normal subgroup `M` of index `3`, OR
    3. Normal `P₀ ≤ M` with `|P₀| = 16`, `M.index = 2`, `[M : P₀] = 3` (and no normal index-3 subgroup). -/
lemma order96_structure {G : Type} [Group G] [Finite G] [Group.IsSolvable G] (hG : Nat.card G = 96) :
    (∃ Q : Subgroup G, Q.Normal ∧ Nat.card Q = 3) ∨
    (∃ M : Subgroup G, M.Normal ∧ M.index = 3) ∨
    (∃ (P₀ M : Subgroup G), P₀.Normal ∧ M.Normal ∧ P₀ ≤ M ∧
      Nat.card P₀ = 16 ∧ M.index = 2 ∧ (P₀.subgroupOf M).index = 3 ∧
      ¬ ∃ L : Subgroup G, L.Normal ∧ L.index = 3) := by
  classical
  by_cases hidx3 : ∃ M : Subgroup G, M.Normal ∧ M.index = 3
  · exact Or.inr (Or.inl hidx3)
  have h3 : Nat.Prime 3 := by decide
  let : Fact (Nat.Prime 3) := ⟨h3⟩
  have hn3_dvd : Nat.card (Sylow 3 G) ∣ 32 := by
    obtain ⟨Q₀⟩ := (inferInstance : Nonempty (Sylow 3 G))
    have h1 : Nat.card (Sylow 3 G) ∣ 96 := hG ▸ (Q₀.card_eq_index_normalizer ▸ Subgroup.index_dvd_card _)
    have hcop : Nat.Coprime (Nat.card (Sylow 3 G)) 3 :=
      (h3.coprime_iff_not_dvd.mpr (not_dvd_card_sylow 3 G)).symm
    exact hcop.dvd_of_dvd_mul_right (show Nat.card (Sylow 3 G) ∣ 32 * 3 from h1)
  have hn3_mod : Nat.card (Sylow 3 G) ≡ 1 [MOD 3] := card_sylow_modEq_one 3 G
  have hn3_cases : Nat.card (Sylow 3 G) = 1 ∨ Nat.card (Sylow 3 G) = 4 ∨ Nat.card (Sylow 3 G) = 16 := by
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (show Nat.card (Sylow 3 G) ∣ 2 ^ 5 from hn3_dvd)
    interval_cases k
    · left; exact hk
    · exfalso; rw [hk] at hn3_mod; revert hn3_mod; decide
    · right; left; exact hk
    · exfalso; rw [hk] at hn3_mod; revert hn3_mod; decide
    · right; right; exact hk
    · exfalso; rw [hk] at hn3_mod; revert hn3_mod; decide
  have hfac3_96 : (96 : ℕ).factorization 3 = 1 :=
    nat_factorization_eq h3 (by decide) (by decide) (by decide)
  rcases hn3_cases with h1 | h4 | h16
  · left
    let Q0 : Sylow 3 G := default
    refine ⟨(Q0 : Subgroup G), ?_, ?_⟩
    · apply Subgroup.normalizer_eq_top_iff.mp
      change Subgroup.normalizer (Q0 : Set G) = ⊤
      apply Subgroup.index_eq_one.mp
      rw [← Q0.card_eq_index_normalizer, h1]
    · rw [Q0.card_eq_multiplicity, hG, hfac3_96, pow_one]
  · -- n_3 = 4: conjugation action φ : G →* Perm (Sylow 3 G)
    let φ : G →* Equiv.Perm (Sylow 3 G) := MulAction.toPermHom G (Sylow 3 G)
    let K := φ.ker
    have : K.Normal := MonoidHom.normal_ker φ
    let : Fintype (Sylow 3 G) := Fintype.ofFinite _
    have hPerm24 : Nat.card (Equiv.Perm (Sylow 3 G)) = 24 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, ← Nat.card_eq_fintype_card, h4]; decide
    have hrg_dvd24 : Nat.card φ.range ∣ 24 := hPerm24 ▸ Subgroup.card_subgroup_dvd_card φ.range
    have hrg_eq_idx : Nat.card φ.range = K.index := by
      have heq := QuotientGroup.quotientKerEquivRange φ
      exact (Nat.card_congr heq.toEquiv).symm
    -- 4 ∣ K.index (transitivity on 4 Sylow 3-subgroups) and 3 ∤ |K| => 3 ∣ K.index => 12 ∣ K.index ∣ 24!
    have h4dvd : 4 ∣ K.index := by
      let Q0 : Sylow 3 G := default
      have hKleN : K ≤ Subgroup.normalizer (Q0 : Set G) := fun g hg =>
        Sylow.smul_eq_iff_mem_normalizer.mp (congrArg (fun f : Equiv.Perm (Sylow 3 G) => f Q0) hg)
      have := Subgroup.index_dvd_of_le hKleN
      rwa [← Q0.card_eq_index_normalizer, h4] at this
    have h3ndvdK : ¬ 3 ∣ Nat.card K := by
      intro h3K
      obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := K) 3 h3K
      have hxp : IsPGroup 3 (Subgroup.zpowers (x : G)) :=
        IsPGroup.iff_card.mpr ⟨1, by rw [Nat.card_zpowers, orderOf_coe, hx, pow_one]⟩
      obtain ⟨P, hP⟩ := hxp.exists_le_sylow
      have hP3 : Nat.card (P : Subgroup G) = 3 := by rw [P.card_eq_multiplicity, hG, hfac3_96, pow_one]
      have hPeq : (P : Subgroup G) = Subgroup.zpowers (x : G) :=
        (Subgroup.eq_of_le_of_card_ge hP (by rw [Nat.card_zpowers, orderOf_coe, hx, hP3])).symm
      have hPleK : (P : Subgroup G) ≤ K := by rw [hPeq, Subgroup.zpowers_le]; exact x.property
      have hall : ∀ Q : Sylow 3 G, P = Q := fun Q => by
        have hPleN : (P : Subgroup G) ≤ Subgroup.normalizer (Q : Set G) := fun g hg =>
          Sylow.smul_eq_iff_mem_normalizer.mp (congrArg (fun f : Equiv.Perm (Sylow 3 G) => f Q) (hPleK hg))
        have hinf := P.isPGroup'.inf_normalizer_sylow Q
        rw [inf_eq_left.mpr hPleN] at hinf
        exact Sylow.ext (Subgroup.eq_of_le_of_card_ge (hinf ▸ inf_le_right) (by rw [hP3, Q.card_eq_multiplicity, hG, hfac3_96, pow_one]))
      have : Subsingleton (Sylow 3 G) := ⟨fun a b => (hall a).symm.trans (hall b)⟩
      rw [Nat.card_unique] at h4; omega
    have h3dvd : 3 ∣ K.index := by
      have hm := K.card_mul_index; rw [hG] at hm
      have h3G : 3 ∣ Nat.card K * K.index := by rw [hm]; decide
      exact (h3.dvd_mul.mp h3G).resolve_left h3ndvdK
    have hKidx_cases : K.index = 12 ∨ K.index = 24 := by
      have h12 : 12 ∣ K.index := (show Nat.Coprime 4 3 by decide).mul_dvd_of_dvd_of_dvd h4dvd h3dvd
      have h24 : K.index ∣ 24 := hrg_eq_idx ▸ hrg_dvd24
      obtain ⟨t, ht⟩ := h12
      have ht2 : t ∣ 2 := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 12) (ht ▸ h24)
      have htle := Nat.le_of_dvd (by decide) ht2
      have htpos : 0 < t := by have := Nat.pos_of_ne_zero K.index_ne_zero_of_finite; omega
      interval_cases t
      · left; omega
      · right; omega
    rcases hKidx_cases with hK12 | hK24
    · -- K.index = 12: G/K has order 12 and n_3(G/K) = 4, so G/K has normal V of index 3 => pull back to G, contradicting hidx3!
      exfalso; apply hidx3
      have hGK12 : Nat.card (G ⧸ K) = 12 := hK12
      have hn3_bar : Nat.card (Sylow 3 (G ⧸ K)) = 4 := by
        let π := QuotientGroup.mk' K
        have hfac3b : (Nat.card (G ⧸ K)).factorization 3 = 1 := by
          rw [hGK12]; exact nat_factorization_eq h3 (by decide) (by decide) (by decide)
        let g : Sylow 3 G → Sylow 3 (G ⧸ K) := fun P =>
          Sylow.ofCard ((P : Subgroup G).map π) (by
            have hP3 : Nat.card (P : Subgroup G) = 3 := by rw [P.card_eq_multiplicity, hG, hfac3_96, pow_one]
            have hdisj : (P : Subgroup G) ⊓ K = ⊥ := by
              have d1 : Nat.card ((P : Subgroup G) ⊓ K : Subgroup G) ∣ 3 := by
                have h := Subgroup.card_dvd_of_le (inf_le_left : (P : Subgroup G) ⊓ K ≤ P)
                rwa [hP3] at h
              rcases h3.eq_one_or_self_of_dvd _ d1 with h1 | h3'
              · exact Subgroup.card_eq_one.mp h1
              · exfalso
                have hd := Subgroup.card_dvd_of_le (inf_le_right : (P : Subgroup G) ⊓ K ≤ K)
                rw [h3'] at hd; exact h3ndvdK hd
            have hm := map_index_mul_card_of_disj K (P : Subgroup G) hdisj
            have hK8 : Nat.card K = 8 := by have := K.card_mul_index; rw [hK12, hG] at this; omega
            have hPidx : (P : Subgroup G).index = 32 := by have := (P : Subgroup G).card_mul_index; rw [hP3, hG] at this; omega
            rw [hK8, hPidx] at hm
            have hmap_idx : ((P : Subgroup G).map π).index = 4 := by dsimp only [π] at hm ⊢; omega
            have := ((P : Subgroup G).map π).card_mul_index; rw [hmap_idx, hGK12] at this
            rw [hfac3b, pow_one]; omega)
        have hg : Function.Injective g := fun P₁ P₂ he => by
          have hmap : (P₁ : Subgroup G).map π = (P₂ : Subgroup G).map π :=
            congrArg (fun S : Sylow 3 (G ⧸ K) => (S : Subgroup (G ⧸ K))) he
          have hsup : (P₁ : Subgroup G) ⊔ K = (P₂ : Subgroup G) ⊔ K := by
            have := congrArg (Subgroup.comap π) hmap
            simpa [π, Subgroup.comap_map_eq, QuotientGroup.ker_mk'] using this
          have hP2le : (P₂ : Subgroup G) ≤ (P₁ : Subgroup G) ⊔ K := hsup ▸ le_sup_left
          have hP2N : (P₂ : Subgroup G) ≤ Subgroup.normalizer (P₁ : Set G) := by
            intro x hx
            obtain ⟨y, hy1, k, hk, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp (hP2le hx)
            have hkN : k ∈ Subgroup.normalizer (P₁ : Set G) :=
              Sylow.smul_eq_iff_mem_normalizer.mp (congrArg (fun f : Equiv.Perm (Sylow 3 G) => f P₁) hk)
            exact Subgroup.mul_mem _ (Subgroup.le_normalizer hy1) hkN
          have hinf := P₂.isPGroup'.inf_normalizer_sylow P₁
          rw [inf_eq_left.mpr hP2N] at hinf
          exact (Sylow.ext (Subgroup.eq_of_le_of_card_ge (hinf ▸ inf_le_right)
            (by rw [P₁.card_eq_multiplicity, P₂.card_eq_multiplicity]))).symm
        have hge : 4 ≤ Nat.card (Sylow 3 (G ⧸ K)) := h4 ▸ Nat.card_le_card_of_injective g hg
        have hdvd : Nat.card (Sylow 3 (G ⧸ K)) ∣ 4 := by
          obtain ⟨S0⟩ := (inferInstance : Nonempty (Sylow 3 (G ⧸ K)))
          have h1 : Nat.card (Sylow 3 (G ⧸ K)) ∣ 12 := hGK12 ▸ (S0.card_eq_index_normalizer ▸ Subgroup.index_dvd_card _)
          have hcop : Nat.Coprime (Nat.card (Sylow 3 (G ⧸ K))) 3 :=
            (h3.coprime_iff_not_dvd.mpr (not_dvd_card_sylow 3 (G ⧸ K))).symm
          exact hcop.dvd_of_dvd_mul_right (show Nat.card (Sylow 3 (G ⧸ K)) ∣ 4 * 3 from h1)
        exact le_antisymm (Nat.le_of_dvd (by decide) hdvd) hge
      obtain ⟨⟨V, hVnorm, hV4, _, _⟩, _⟩ := card_subgroup_order12_n3_4 hGK12 hn3_bar
      have hVidx : V.index = 3 := by have := V.card_mul_index; rw [hV4, hGK12] at this; omega
      refine ⟨V.comap (QuotientGroup.mk' K), Subgroup.Normal.comap hVnorm _, ?_⟩
      rw [Subgroup.index_comap_of_surjective V (QuotientGroup.mk'_surjective K), hVidx]
    · -- K.index = 24 => |K| = 4, φ is surjective onto Perm(Sylow 3 G) (order 24)!
      -- M = (sign ∘ φ).ker has index 2 (|M| = 48), M/K has order 12 and n_3(M/K) = 4,
      -- so M/K has unique Sylow 2-subgroup V (|V| = 4, characteristic in M/K ⊴ G/K => normal in G/K)!
      -- Pull back V to P₀ ≤ M: P₀ ⊴ G, |P₀| = 16, M.index = 2, [M : P₀] = 3!
      right; right
      have hK4 : Nat.card K = 4 := by have := K.card_mul_index; rw [hK24, hG] at this; omega
      have hφsurj : Function.Surjective φ := by
        have hrg24 : Nat.card φ.range = 24 := hrg_eq_idx.trans hK24
        have htop : φ.range = ⊤ := Subgroup.eq_top_of_card_eq _ (hrg24.trans hPerm24.symm)
        intro σ; have hmem : σ ∈ φ.range := htop ▸ Subgroup.mem_top σ; exact hmem
      let sgn : G →* ℤˣ := Equiv.Perm.sign.comp φ
      let M := sgn.ker
      have : M.Normal := MonoidHom.normal_ker sgn
      have hsgn_surj : Function.Surjective sgn := by
        have h2 : ∃ a b : Sylow 3 G, a ≠ b := by
          by_contra h; push Not at h
          have : Subsingleton (Sylow 3 G) := ⟨h⟩
          rw [Nat.card_unique] at h4; omega
        obtain ⟨a, b, hab⟩ := h2
        obtain ⟨g, hg⟩ := hφsurj (Equiv.swap a b)
        intro u; rcases Int.units_eq_one_or u with rfl | rfl
        · exact ⟨1, map_one sgn⟩
        · exact ⟨g, by change Equiv.Perm.sign (φ g) = -1; rw [hg, Equiv.Perm.sign_swap hab]⟩
      have hMidx : M.index = 2 := by
        have heq := QuotientGroup.quotientKerEquivOfSurjective sgn hsgn_surj
        change Nat.card (G ⧸ M) = 2
        rw [Nat.card_congr heq.toEquiv, card_int_units]
      have hM48 : Nat.card M = 48 := by have := M.card_mul_index; rw [hMidx, hG] at this; omega
      have hKleM : K ≤ M := fun g hg => by change Equiv.Perm.sign (φ g) = 1; rw [hg, map_one]
      let π := QuotientGroup.mk' K
      let Mbar := M.map π
      have : Mbar.Normal := Subgroup.Normal.map inferInstance π (QuotientGroup.mk'_surjective K)
      have hMbar_idx : Mbar.index = 2 := by
        rw [← Subgroup.index_comap_of_surjective Mbar (QuotientGroup.mk'_surjective K),
          Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr hKleM, hMidx]
      have hMbar12 : Nat.card Mbar = 12 := by
        have hm := Mbar.card_mul_index; rw [hMbar_idx] at hm; change Nat.card Mbar * 2 = K.index at hm
        rw [hK24] at hm; omega
      -- Every Sylow 3-subgroup of G lies in M (order 3 is odd => sign = 1) and maps injectively to 4 Sylow 3-subgroups of Mbar!
      have hSyl_le_M (P : Sylow 3 G) : (P : Subgroup G) ≤ M := fun x hx => by
        have hord : orderOf x ∣ 3 := by
          have h := (P : Subgroup G).orderOf_dvd_natCard hx
          rwa [P.card_eq_multiplicity, hG, hfac3_96, pow_one] at h
        have hx3 : x ^ 3 = 1 := orderOf_dvd_iff_pow_eq_one.mp hord
        have h1 : (sgn x) ^ 3 = 1 := by rw [← map_pow, hx3, map_one]
        rcases Int.units_eq_one_or (sgn x) with h | h
        · exact h
        · exfalso; rw [h] at h1; revert h1; decide
      have hn3_Mbar : Nat.card (Sylow 3 Mbar) = 4 := by
        have hfac3M : (Nat.card Mbar).factorization 3 = 1 := by
          rw [hMbar12]; exact nat_factorization_eq h3 (by decide) (by decide) (by decide)
        let g : Sylow 3 G → Sylow 3 Mbar := fun P =>
          Sylow.ofCard (((P : Subgroup G).map π).subgroupOf Mbar) (by
            have hP3 : Nat.card (P : Subgroup G) = 3 := by rw [P.card_eq_multiplicity, hG, hfac3_96, pow_one]
            have hdisj : (P : Subgroup G) ⊓ K = ⊥ := by
              have d1 : Nat.card ((P : Subgroup G) ⊓ K : Subgroup G) ∣ 3 := by
                have h := Subgroup.card_dvd_of_le (inf_le_left : (P : Subgroup G) ⊓ K ≤ P)
                rwa [hP3] at h
              have d2 : Nat.card ((P : Subgroup G) ⊓ K : Subgroup G) ∣ 4 := by
                have h := Subgroup.card_dvd_of_le (inf_le_right : (P : Subgroup G) ⊓ K ≤ K)
                rwa [hK4] at h
              exact Subgroup.card_eq_one.mp (Nat.dvd_one.mp (Nat.dvd_gcd d1 d2))
            have hleM : (P : Subgroup G).map π ≤ Mbar := Subgroup.map_mono (hSyl_le_M P)
            rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hleM).toEquiv]
            have hm := map_index_mul_card_of_disj K (P : Subgroup G) hdisj
            have hPidx : (P : Subgroup G).index = 32 := by have := (P : Subgroup G).card_mul_index; rw [hP3, hG] at this; omega
            rw [hK4, hPidx] at hm
            have hmap_idx : ((P : Subgroup G).map π).index = 8 := by dsimp only [π] at hm ⊢; omega
            have := ((P : Subgroup G).map π).card_mul_index; rw [hmap_idx] at this
            change Nat.card ((P : Subgroup G).map π) * 8 = K.index at this; rw [hK24] at this
            rw [hfac3M, pow_one]; omega)
        have hg : Function.Injective g := fun P₁ P₂ he => by
          have hsub := Subgroup.subgroupOf_inj.mp (congrArg (fun S : Sylow 3 Mbar => (S : Subgroup Mbar)) he)
          rw [inf_eq_left.mpr (Subgroup.map_mono (hSyl_le_M P₁)),
            inf_eq_left.mpr (Subgroup.map_mono (hSyl_le_M P₂))] at hsub
          have hsup : (P₁ : Subgroup G) ⊔ K = (P₂ : Subgroup G) ⊔ K := by
            have := congrArg (Subgroup.comap π) hsub
            simpa [π, Subgroup.comap_map_eq, QuotientGroup.ker_mk'] using this
          have hP2le : (P₂ : Subgroup G) ≤ (P₁ : Subgroup G) ⊔ K := hsup ▸ le_sup_left
          have hP2N : (P₂ : Subgroup G) ≤ Subgroup.normalizer (P₁ : Set G) := by
            intro x hx
            obtain ⟨y, hy1, k, hk, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp (hP2le hx)
            have hkN : k ∈ Subgroup.normalizer (P₁ : Set G) :=
              Sylow.smul_eq_iff_mem_normalizer.mp (congrArg (fun f : Equiv.Perm (Sylow 3 G) => f P₁) hk)
            exact Subgroup.mul_mem _ (Subgroup.le_normalizer hy1) hkN
          have hinf := P₂.isPGroup'.inf_normalizer_sylow P₁
          rw [inf_eq_left.mpr hP2N] at hinf
          exact (Sylow.ext (Subgroup.eq_of_le_of_card_ge (hinf ▸ inf_le_right)
            (by rw [P₁.card_eq_multiplicity, P₂.card_eq_multiplicity]))).symm
        have hge : 4 ≤ Nat.card (Sylow 3 Mbar) := h4 ▸ Nat.card_le_card_of_injective g hg
        have hdvd : Nat.card (Sylow 3 Mbar) ∣ 4 := by
          obtain ⟨S0⟩ := (inferInstance : Nonempty (Sylow 3 Mbar))
          have h1 : Nat.card (Sylow 3 Mbar) ∣ 12 := hMbar12 ▸ (S0.card_eq_index_normalizer ▸ Subgroup.index_dvd_card _)
          have hcop : Nat.Coprime (Nat.card (Sylow 3 Mbar)) 3 :=
            (h3.coprime_iff_not_dvd.mpr (not_dvd_card_sylow 3 Mbar)).symm
          exact hcop.dvd_of_dvd_mul_right (show Nat.card (Sylow 3 Mbar) ∣ 4 * 3 from h1)
        exact le_antisymm (Nat.le_of_dvd (by decide) hdvd) hge
      obtain ⟨⟨V, hVnormM, hV4, _, _⟩, _⟩ := card_subgroup_order12_n3_4 hMbar12 hn3_Mbar
      let Vbar : Subgroup (G ⧸ K) := V.map Mbar.subtype
      have hVbar_le : Vbar ≤ Mbar := fun _ ⟨x, _, hx⟩ => hx ▸ x.property
      have hVbar4 : Nat.card Vbar = 4 := by
        rw [Nat.card_congr (Subgroup.equivMapOfInjective _ _ Mbar.subtype_injective).toEquiv.symm, hV4]
      -- Vbar is unique Sylow 2-subgroup of Mbar (characteristic in Mbar ⊴ G/K => Vbar ⊴ G/K)!
      have hVbar_norm : Vbar.Normal := by
        constructor; intro x hx g
        have hxM : x ∈ Mbar := hVbar_le hx
        have hgxM : g * x * g⁻¹ ∈ Mbar := (inferInstance : Mbar.Normal).conj_mem x hxM g
        -- Conjugating Vbar by g gives a subgroup of Mbar of order 4, hence equals Vbar!
        let conjV : Subgroup Mbar :=
          (Vbar.map (MulAut.conj g).toMonoidHom).subgroupOf Mbar
        have hconj_le : Vbar.map (MulAut.conj g).toMonoidHom ≤ Mbar := by
          rintro _ ⟨y, hy, rfl⟩; exact (inferInstance : Mbar.Normal).conj_mem y (hVbar_le hy) g
        have hconj4 : Nat.card conjV = 4 := by
          rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hconj_le).toEquiv,
            Nat.card_congr (Subgroup.equivMapOfInjective _ _ (MulAut.conj g).injective).toEquiv.symm, hVbar4]
        have hfac2M : (Nat.card Mbar).factorization 2 = 2 := by
          rw [hMbar12]; exact nat_factorization_eq Nat.prime_two (by decide) (by decide) (by decide)
        let S1 : Sylow 2 Mbar := Sylow.ofCard conjV (by rw [hconj4, hfac2M]; norm_num)
        let S2 : Sylow 2 Mbar := Sylow.ofCard V (by rw [hV4, hfac2M]; norm_num)
        obtain ⟨m, hm⟩ := MulAction.exists_smul_eq Mbar S2 S1
        have hS2eq : m • S2 = S2 := Sylow.smul_eq_iff_mem_normalizer.mpr (by
          change m ∈ Subgroup.normalizer (V : Set Mbar)
          rw [Subgroup.normalizer_eq_top_iff.mpr hVnormM]; trivial)
        have hconj_eq_V : conjV = V := congrArg (fun S : Sylow 2 Mbar => (S : Subgroup Mbar)) (hm.symm.trans hS2eq)
        have hmem_conj : (⟨g * x * g⁻¹, hgxM⟩ : Mbar) ∈ conjV := ⟨x, hx, rfl⟩
        rw [hconj_eq_V] at hmem_conj
        exact ⟨⟨g * x * g⁻¹, hgxM⟩, hmem_conj, rfl⟩
      let P₀ := Vbar.comap π
      have hP₀norm : P₀.Normal := Subgroup.Normal.comap hVbar_norm π
      have hP₀leM : P₀ ≤ M := by
        have h1 := Subgroup.comap_mono (f := π) hVbar_le
        rwa [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr hKleM] at h1
      have hP₀idx : P₀.index = 6 := by
        rw [Subgroup.index_comap_of_surjective Vbar (QuotientGroup.mk'_surjective K)]
        have hm := Vbar.card_mul_index; rw [hVbar4] at hm
        change 4 * Vbar.index = K.index at hm; rw [hK24] at hm; omega
      have hP₀16 : Nat.card P₀ = 16 := by have := P₀.card_mul_index; rw [hP₀idx, hG] at this; omega
      have hP₀relM : (P₀.subgroupOf M).index = 3 := by
        have hm := Subgroup.relIndex_mul_index hP₀leM; rw [hMidx, hP₀idx] at hm
        change (P₀.subgroupOf M).index * 2 = 6 at hm; omega
      exact ⟨P₀, M, hP₀norm, inferInstance, hP₀leM, hP₀16, hMidx, hP₀relM, hidx3⟩
  · -- n_3 = 16: G is solvable, so has a normal subgroup M of prime index r!
    -- Since ¬ ∃ L ⊴ G, L.index = 3, r = 2! So |M| = 48 and ALL 16 Sylow 3-subgroups lie in M!
    -- By unique_sylow2_of_max_sylow_odd on M, M has a UNIQUE Sylow 2-subgroup P₀ (|P₀| = 16, index 3 in M)!
    -- Since P₀ is unique in M ⊴ G, P₀ is normal in G!
    right; right
    have : Nontrivial G := nontrivial_of_index_gt_one ⊥ (by rw [Subgroup.index_bot, hG]; decide)
    obtain ⟨M, hMnorm, r, hr, hMidx⟩ := exists_normal_prime_index_of_solvable (G := G)
    have hr2 : r = 2 := by
      have hd : r ∣ 96 := hG ▸ (hMidx ▸ Subgroup.index_dvd_card M)
      have hle := Nat.le_of_dvd (by decide) hd
      have hpos := hr.pos
      interval_cases r
      all_goals first
        | (exfalso; revert hr; decide)
        | (exfalso; revert hd; decide)
        | rfl
        | (exfalso; exact hidx3 ⟨M, hMnorm, hMidx⟩)
    rw [hr2] at hMidx
    have hM48 : Nat.card M = 48 := by have := M.card_mul_index; rw [hMidx, hG] at this; omega
    have hSyl_le_M (P : Sylow 3 G) : (P : Subgroup G) ≤ M := by
      intro x hx
      have hord : orderOf x ∣ 3 := by
        have h := (P : Subgroup G).orderOf_dvd_natCard hx
        rwa [P.card_eq_multiplicity, hG, hfac3_96, pow_one] at h
      have hx3 : x ^ 3 = 1 := orderOf_dvd_iff_pow_eq_one.mp hord
      have hq : (x : G ⧸ M) ^ 3 = 1 := by
        change (QuotientGroup.mk' M x) ^ 3 = 1; rw [← map_pow, hx3, map_one]
      have hq2 : (x : G ⧸ M) ^ 2 = 1 := by
        let : Fintype (G ⧸ M) := Fintype.ofFinite _
        rw [← hMidx]; change (x : G ⧸ M) ^ Nat.card (G ⧸ M) = 1
        rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one
      have hq1 : (x : G ⧸ M) = 1 := by
        have hmul : (x : G ⧸ M) ^ 2 * (x : G ⧸ M) = 1 := by simpa [pow_succ] using hq
        rwa [hq2, one_mul] at hmul
      exact (QuotientGroup.eq_one_iff x).mp hq1
    have hn3M : Nat.card (Sylow 3 M) = 16 := by
      have hfac3M : (Nat.card M).factorization 3 = 1 := by
        rw [hM48]; exact nat_factorization_eq h3 (by decide) (by decide) (by decide)
      let g : Sylow 3 G → Sylow 3 M := fun P =>
        Sylow.ofCard ((P : Subgroup G).subgroupOf M) (by
          rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe (hSyl_le_M P)).toEquiv,
            P.card_eq_multiplicity, hG, hfac3_96, hfac3M])
      have hg : Function.Injective g := fun P₁ P₂ he => by
        have hsub := Subgroup.subgroupOf_inj.mp (congrArg (fun S : Sylow 3 M => (S : Subgroup M)) he)
        rw [inf_eq_left.mpr (hSyl_le_M P₁), inf_eq_left.mpr (hSyl_le_M P₂)] at hsub
        exact Sylow.ext hsub
      have hge : 16 ≤ Nat.card (Sylow 3 M) := h16 ▸ Nat.card_le_card_of_injective g hg
      have hdvd : Nat.card (Sylow 3 M) ∣ 16 := by
        obtain ⟨S0⟩ := (inferInstance : Nonempty (Sylow 3 M))
        have h1 : Nat.card (Sylow 3 M) ∣ 48 := hM48 ▸ (S0.card_eq_index_normalizer ▸ Subgroup.index_dvd_card _)
        have hcop : Nat.Coprime (Nat.card (Sylow 3 M)) 3 :=
          (h3.coprime_iff_not_dvd.mpr (not_dvd_card_sylow 3 M)).symm
        exact hcop.dvd_of_dvd_mul_right (show Nat.card (Sylow 3 M) ∣ 16 * 3 from h1)
      exact le_antisymm (Nat.le_of_dvd (by decide) hdvd) hge
    obtain ⟨PM, hPMnorm, hPM16, hPMidx⟩ :=
      unique_sylow2_of_max_sylow_odd (G := M) h3 (by decide) hM48 ⟨4, by norm_num⟩ hn3M
    let P₀ : Subgroup G := PM.map M.subtype
    have hP₀leM : P₀ ≤ M := fun _ ⟨x, _, hx⟩ => hx ▸ x.property
    have hP₀16 : Nat.card P₀ = 16 := by
      rw [Nat.card_congr (Subgroup.equivMapOfInjective _ _ M.subtype_injective).toEquiv.symm, hPM16]
    have hP₀norm : P₀.Normal := by
      constructor; intro x hx g
      have hgxM : g * x * g⁻¹ ∈ M := hMnorm.conj_mem x (hP₀leM hx) g
      let conjP : Subgroup M := (P₀.map (MulAut.conj g).toMonoidHom).subgroupOf M
      have hconj_le : P₀.map (MulAut.conj g).toMonoidHom ≤ M := by
        rintro _ ⟨y, hy, rfl⟩; exact hMnorm.conj_mem y (hP₀leM hy) g
      have hconj16 : Nat.card conjP = 16 := by
        rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hconj_le).toEquiv,
          Nat.card_congr (Subgroup.equivMapOfInjective _ _ (MulAut.conj g).injective).toEquiv.symm, hP₀16]
      have hfac2M : (Nat.card M).factorization 2 = 4 := by
        rw [hM48]; exact nat_factorization_eq Nat.prime_two (by decide) (by decide) (by decide)
      let S1 : Sylow 2 M := Sylow.ofCard conjP (by rw [hconj16, hfac2M]; norm_num)
      let S2 : Sylow 2 M := Sylow.ofCard PM (by rw [hPM16, hfac2M]; norm_num)
      obtain ⟨m, hm⟩ := MulAction.exists_smul_eq M S2 S1
      have hS2eq : m • S2 = S2 := Sylow.smul_eq_iff_mem_normalizer.mpr (by
        change m ∈ Subgroup.normalizer (PM : Set M)
        rw [Subgroup.normalizer_eq_top_iff.mpr hPMnorm]; trivial)
      have hconj_eq : conjP = PM := congrArg (fun S : Sylow 2 M => (S : Subgroup M)) (hm.symm.trans hS2eq)
      have hmem : (⟨g * x * g⁻¹, hgxM⟩ : M) ∈ conjP := ⟨x, hx, rfl⟩
      rw [hconj_eq] at hmem
      exact ⟨⟨g * x * g⁻¹, hgxM⟩, hmem, rfl⟩
    have hP₀sub : P₀.subgroupOf M = PM := by
      ext ⟨x, hx⟩; simp only [P₀, Subgroup.mem_subgroupOf, Subgroup.mem_map, Subgroup.coe_subtype]
      exact ⟨fun ⟨⟨a, _⟩, ha, hax⟩ => by dsimp only at hax; subst hax; exact ha,
        fun hxP => ⟨⟨x, hx⟩, hxP, rfl⟩⟩
    exact ⟨P₀, M, hP₀norm, hMnorm, hP₀leM, hP₀16, hMidx, hP₀sub ▸ hPMidx, hidx3⟩

/-- In any group `Γ` of order `24` with `V ⊴ M ⊴ Γ`, `|V| = 4`, `M.index = 2`, `[M : V] = 3`,
    there are at most `11` subgroups `K ≤ Γ` satisfying `K.map (mk' V) = ⊤`. -/
lemma order24_surj_S3_count_le_11 {Γ : Type} [Group Γ] [Finite Γ]
    (V M : Subgroup Γ) [V.Normal] [M.Normal] (hVM : V ≤ M)
    (hΓ : Nat.card Γ = 24) (hV4 : Nat.card V = 4) (hM2 : M.index = 2) :
    Nat.card {K : Subgroup Γ // K.map (QuotientGroup.mk' V) = ⊤} ≤ 11 := by
  classical
  have h3 : Nat.Prime 3 := by decide
  let : Fact (Nat.Prime 3) := ⟨h3⟩
  let π := QuotientGroup.mk' V
  have hM12 : Nat.card M = 12 := by have := M.card_mul_index; rw [hM2, hΓ] at this; omega
  have hVM_idx : (V.subgroupOf M).index = 3 := by
    have hm := (V.subgroupOf M).card_mul_index
    have hc : Nat.card (V.subgroupOf M) = 4 := by
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hVM).toEquiv, hV4]
    rw [hc, hM12] at hm; omega
  -- Every K with K.map π = ⊤ satisfies ¬ K ≤ M and ¬ (K ⊓ M) ≤ V!
  have hprops (K : Subgroup Γ) (hsurj : K.map π = ⊤) : ¬ K ≤ M ∧ ¬ K ⊓ M ≤ V := by
    have hsup : K ⊔ V = ⊤ := by
      have := congrArg (Subgroup.comap π) hsurj
      simpa [π, Subgroup.comap_map_eq, QuotientGroup.ker_mk'] using this
    have hnotM : ¬ K ≤ M := fun hle => by
      have htop : M = ⊤ := top_le_iff.mp (hsup ▸ sup_le hle hVM)
      rw [htop, Subgroup.index_top] at hM2; omega
    have hnotV : ¬ K ⊓ M ≤ V := fun hle => by
      have htrans : ∀ g : Γ, ∃ v ∈ V, ∃ k ∈ K, v * k = g := fun g =>
        Subgroup.mem_sup_of_normal_left.mp (by rw [sup_comm, hsup]; exact Subgroup.mem_top g)
      have hKidx_dvd4 : K.index ∣ 4 := by
        rw [← (trans_restrict V K htrans).1, ← hV4]
        exact Subgroup.index_dvd_card _
      have hKM_idx : (K ⊓ M).index = 2 * K.index := by
        have hm := Subgroup.relIndex_mul_index (inf_le_left : K ⊓ M ≤ K)
        have hrel2 : (K ⊓ M).relIndex K = 2 := by
          rw [Subgroup.inf_relIndex_left]
          have hd : M.relIndex K ∣ 2 := hM2 ▸ Subgroup.relIndex_dvd_index_of_normal M K
          rcases Nat.prime_two.eq_one_or_self_of_dvd _ hd with h1 | h2
          · exact absurd (Subgroup.relIndex_eq_one.mp h1) hnotM
          · exact h2
        rw [hrel2] at hm; exact hm.symm
      have hKM_dvd8 : (K ⊓ M).index ∣ 8 := by rw [hKM_idx]; exact mul_dvd_mul_left 2 hKidx_dvd4
      have h3dvd : 3 ∣ Nat.card (K ⊓ M : Subgroup Γ) := by
        have hm := (K ⊓ M).card_mul_index; rw [hΓ] at hm
        have h3_24 : 3 ∣ Nat.card (K ⊓ M : Subgroup Γ) * (K ⊓ M).index := by rw [hm]; decide
        have h3n8 : ¬ 3 ∣ (K ⊓ M).index := fun h => (by decide : ¬ 3 ∣ 8) (h.trans hKM_dvd8)
        exact (h3.dvd_mul.mp h3_24).resolve_right h3n8
      have hKM_dvd4 : Nat.card (K ⊓ M : Subgroup Γ) ∣ 4 := hV4 ▸ Subgroup.card_dvd_of_le hle
      exact (by decide : ¬ 3 ∣ 4) (h3dvd.trans hKM_dvd4)
    exact ⟨hnotM, hnotV⟩
  -- Partition {K | K.map π = ⊤} by U = K ⊓ M ∈ {U ≤ M | ¬ U ≤ V}!
  let S := {U : Subgroup Γ // U ≤ M ∧ ¬ U ≤ V}
  let : Fintype S := Fintype.ofFinite _
  let : ∀ U : S, Fintype {K : Subgroup Γ // K ⊓ M = U.val ∧ ¬ K ≤ M} := fun _ => Fintype.ofFinite _
  let f : {K : Subgroup Γ // K.map π = ⊤} →
      (U : S) × {K : Subgroup Γ // K ⊓ M = U.val ∧ ¬ K ≤ M} := fun K =>
    ⟨⟨K.val ⊓ M, inf_le_right, (hprops K.val K.property).2⟩,
     ⟨K.val, rfl, (hprops K.val K.property).1⟩⟩
  have hf : Function.Injective f := fun a b h => by
    have h2 := congrArg (fun x : (U : S) × {K : Subgroup Γ // K ⊓ M = U.val ∧ ¬ K ≤ M} => x.2.val) h
    exact Subtype.ext h2
  refine (Nat.card_le_card_of_injective f hf).trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  -- Every U ∈ S has 3 ∣ |U| ∣ 12, so |U| ∈ {3, 6, 12}!
  have hU_opts (U : S) : Nat.card U.val = 3 ∨ Nat.card U.val = 6 ∨ Nat.card U.val = 12 := by
    have h3dvd : 3 ∣ Nat.card U.val := by
      have hd : V.relIndex U.val ∣ 3 := by
        have h1 : (V.subgroupOf M).relIndex (U.val.subgroupOf M) ∣ 3 :=
          hVM_idx ▸ Subgroup.relIndex_dvd_index_of_normal (V.subgroupOf M) (U.val.subgroupOf M)
        have hrel_eq : (V.subgroupOf M).relIndex (U.val.subgroupOf M) = V.relIndex U.val := by
          let e : U.val.subgroupOf M ≃* U.val := Subgroup.subgroupOfEquivOfLe U.property.1
          have hmap : ((V.subgroupOf M).subgroupOf (U.val.subgroupOf M)).map e.toMonoidHom = V.subgroupOf U.val := by
            ext ⟨x, hx⟩; simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, MulEquiv.coe_toMonoidHom, e,
              subgroupOfEquivOfLe_apply']
            exact ⟨fun ⟨⟨⟨y, _⟩, _⟩, ha, hax⟩ => by have : y = x := congrArg Subtype.val hax; subst this; exact ha,
              fun hxV => ⟨⟨⟨x, U.property.1 hx⟩, hx⟩, hxV, rfl⟩⟩
          change ((V.subgroupOf M).subgroupOf (U.val.subgroupOf M)).index = (V.subgroupOf U.val).index
          rw [← hmap]; exact (Subgroup.index_map_equiv _ e).symm
        exact hrel_eq ▸ h1
      rcases h3.eq_one_or_self_of_dvd _ hd with h1 | h3'
      · exact absurd (Subgroup.relIndex_eq_one.mp h1) U.property.2
      · exact h3' ▸ Subgroup.index_dvd_card (V.subgroupOf U.val)
    have hU12 : Nat.card U.val ∣ 12 := hM12 ▸ Subgroup.card_dvd_of_le U.property.1
    obtain ⟨t, ht⟩ := h3dvd
    have ht4 : t ∣ 4 := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) (ht ▸ hU12)
    have htle := Nat.le_of_dvd (by decide) ht4
    have htpos : 0 < t := by have := Nat.card_pos (α := U.val); omega
    interval_cases t
    · left; omega
    · right; left; omega
    · exfalso; revert ht4; decide
    · right; right; omega
  let S3 := Finset.univ.filter (fun U : S => Nat.card U.val = 3)
  let S6 := Finset.univ.filter (fun U : S => Nat.card U.val = 6)
  let S12 := Finset.univ.filter (fun U : S => Nat.card U.val = 12)
  have hunion : S3 ∪ S6 ∪ S12 = Finset.univ := by
    ext U; simp only [S3, S6, S12, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases hU_opts U with h | h | h <;> simp [h]
  have d1 : Disjoint S3 S6 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have d2 : Disjoint (S3 ∪ S6) S12 := by
    rw [Finset.disjoint_left]; intro U hU hU12
    simp only [S3, S6, S12, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hU hU12; omega
  rw [← hunion, Finset.sum_union d2, Finset.sum_union d1]
  have hfib_le (U : S) : Fintype.card {K : Subgroup Γ // K ⊓ M = U.val ∧ ¬ K ≤ M} ≤ U.val.relIndex M := by
    rw [← Nat.card_eq_fintype_card]
    have hf := normal_prime_index_fiber_le_normalizer M Nat.prime_two hM2 U.val U.property.1
    have hm := Subgroup.relIndex_mul_relIndex U.val (Subgroup.normalizer (U.val : Set Γ) ⊓ M) M
      (le_inf Subgroup.le_normalizer U.property.1) inf_le_right
    have hpos : 0 < (Subgroup.normalizer (U.val : Set Γ) ⊓ M).relIndex M :=
      Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
    calc _ ≤ U.val.relIndex (Subgroup.normalizer (U.val : Set Γ) ⊓ M) := hf
      _ ≤ U.val.relIndex M := by nlinarith
  have hUidx (U : S) : U.val.relIndex M * Nat.card U.val = 12 := by
    have hc : Nat.card U.val = Nat.card (U.val.subgroupOf M) :=
      (Nat.card_congr (Subgroup.subgroupOfEquivOfLe U.property.1).toEquiv).symm
    rw [mul_comm, hc, ← hM12]; exact Subgroup.card_mul_index (U.val.subgroupOf M)
  -- S12: ≤ 1 element (U = M), contributes ≤ 1
  have s12 : (∑ U ∈ S12, Fintype.card {K : Subgroup Γ // K ⊓ M = U.val ∧ ¬ K ≤ M}) ≤ 1 := by
    have hc : S12.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => Subtype.ext (by
      have haM := Subgroup.eq_of_le_of_card_ge a.property.1 (by rw [(Finset.mem_filter.mp ha).2, hM12])
      have hbM := Subgroup.eq_of_le_of_card_ge b.property.1 (by rw [(Finset.mem_filter.mp hb).2, hM12])
      exact haM.trans hbM.symm)
    calc (∑ U ∈ S12, Fintype.card {K : Subgroup Γ // K ⊓ M = U.val ∧ ¬ K ≤ M}) ≤ ∑ _U ∈ S12, 1 := Finset.sum_le_sum fun U hU => by
            have := hfib_le U; have := hUidx U; rw [(Finset.mem_filter.mp hU).2] at this; omega
      _ ≤ 1 := by rw [Finset.sum_const, smul_eq_mul]; omega
  -- S6: ≤ 3 elements (each U ∈ S6 intersects V in a subgroup of order 2, at most 3 of them, and n_3 ∣ 2 => unique U per Z ≤ V!), each contributes ≤ 2 => ≤ 6!
  have s6 : (∑ U ∈ S6, Fintype.card {K : Subgroup Γ // K ⊓ M = U.val ∧ ¬ K ≤ M}) ≤ 6 := by
    have hVnormM : (V.subgroupOf M).Normal := Subgroup.Normal.subgroupOf inferInstance M
    have hc : S6.card ≤ 3 := by
      let g : {U : S // Nat.card U.val = 6} → {Z : Subgroup V // (⊥ : Subgroup V) ≤ Z ∧ Z.index = 2} := fun U =>
        ⟨(U.val.val ⊓ V).subgroupOf V, bot_le, by
          have hsup : U.val.val ⊔ V = M := by
            have hle : U.val.val ⊔ V ≤ M := sup_le U.val.property.1 hVM
            have hne : U.val.val ⊔ V ≠ U.val.val := fun h => by
              have hVle : V ≤ U.val.val := h ▸ le_sup_right
              have := Subgroup.card_dvd_of_le hVle; rw [hV4, U.property] at this; revert this; decide
            have hd : (U.val.val ⊔ V).relIndex M ∣ 2 := by
              have hm := Subgroup.relIndex_mul_relIndex U.val.val (U.val.val ⊔ V) M le_sup_left hle
              have hU2 : U.val.val.relIndex M = 2 := by have := hUidx U.val; rw [U.property] at this; omega
              rw [hU2] at hm; exact ⟨U.val.val.relIndex (U.val.val ⊔ V), by linarith⟩
            rcases Nat.prime_two.eq_one_or_self_of_dvd _ hd with h1 | h2
            · exact le_antisymm hle (Subgroup.relIndex_eq_one.mp h1)
            · exfalso
              have hm := Subgroup.relIndex_mul_relIndex U.val.val (U.val.val ⊔ V) M le_sup_left hle
              have hU2 : U.val.val.relIndex M = 2 := by have := hUidx U.val; rw [U.property] at this; omega
              rw [hU2, h2] at hm
              exact hne (le_antisymm (Subgroup.relIndex_eq_one.mp (by omega)) le_sup_left)
          have hinf_idx : (U.val.val ⊓ V).relIndex V = 2 := by
            -- By trans_restrict on V acting on M / U: (U ⊓ V).relIndex V = U.relIndex M = 2!
            have htrans : ∀ m : M, ∃ v ∈ V.subgroupOf M, ∃ u ∈ U.val.val.subgroupOf M, v * u = m := fun m => by
              have hm : m.val ∈ V ⊔ U.val.val := by rw [sup_comm, hsup]; exact m.property
              obtain ⟨v, hv, u, hu, hvu⟩ := Subgroup.mem_sup_of_normal_left.mp hm
              exact ⟨⟨v, hVM hv⟩, hv, ⟨u, U.val.property.1 hu⟩, hu, Subtype.ext hvu⟩
            have htr := (trans_restrict (V.subgroupOf M) (U.val.val.subgroupOf M) htrans).1
            have hU2 : (U.val.val.subgroupOf M).index = 2 := by
              have h1 := hUidx U.val; rw [U.property] at h1
              change (U.val.val.subgroupOf M).index * 6 = 12 at h1; omega
            rw [hU2] at htr
            let eV : V.subgroupOf M ≃* V := Subgroup.subgroupOfEquivOfLe hVM
            have hmap : ((U.val.val.subgroupOf M).subgroupOf (V.subgroupOf M)).map eV.toMonoidHom =
                (U.val.val ⊓ V).subgroupOf V := by
              ext ⟨x, hx⟩; simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, MulEquiv.coe_toMonoidHom, eV,
                subgroupOfEquivOfLe_apply', Subgroup.mem_inf]
              exact ⟨fun ⟨⟨⟨y, _⟩, _⟩, ha, hax⟩ => ⟨by have : y = x := congrArg Subtype.val hax; subst this; exact ha, hx⟩,
                fun ⟨hxU, _⟩ => ⟨⟨⟨x, hVM hx⟩, hx⟩, hxU, rfl⟩⟩
            change ((U.val.val ⊓ V).subgroupOf V).index = 2
            rw [← hmap]; exact (Subgroup.index_map_equiv _ eV).trans htr
          exact hinf_idx⟩
      have hg : Function.Injective g := fun U₁ U₂ he => by
        -- Both U₁.subgroupOf M and U₂.subgroupOf M intersect V.subgroupOf M in the same Z (index 2 in V),
        -- and V ⊴ M has index 3 with n_3 ∣ 2 => at most 1 subgroup in the fiber over Z!
        have hZeq : U₁.val.val ⊓ V = U₂.val.val ⊓ V := by
          have hsub := Subgroup.subgroupOf_inj.mp (congrArg Subtype.val he)
          rwa [inf_eq_left.mpr inf_le_right, inf_eq_left.mpr inf_le_right] at hsub
        let Z := (U₁.val.val ⊓ V).subgroupOf M
        have hZ_rel : Z.relIndex (V.subgroupOf M) = 2 := by
          have hZ2 := (g U₁).property.2
          let eV : V.subgroupOf M ≃* V := Subgroup.subgroupOfEquivOfLe hVM
          have hmap : (Z.subgroupOf (V.subgroupOf M)).map eV.toMonoidHom = (U₁.val.val ⊓ V).subgroupOf V := by
            ext ⟨x, hx⟩; simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, MulEquiv.coe_toMonoidHom, eV,
              subgroupOfEquivOfLe_apply', Z, Subgroup.mem_inf]
            exact ⟨fun ⟨⟨⟨y, _⟩, _⟩, ha, hax⟩ => by have : y = x := congrArg Subtype.val hax; subst this; exact ha,
              fun hx' => ⟨⟨⟨x, hVM hx⟩, hx⟩, hx', rfl⟩⟩
          change (Z.subgroupOf (V.subgroupOf M)).index = 2
          exact (Subgroup.index_map_equiv _ eV).symm.trans (by change (Subgroup.map eV.toMonoidHom _).index = _; rw [hmap]; exact hZ2)
        have hZ_ndvd3 : ¬ 3 ∣ Z.relIndex (Subgroup.normalizer (Z : Set M) ⊓ V.subgroupOf M) := by
          have hm := Subgroup.relIndex_mul_relIndex Z (Subgroup.normalizer (Z : Set M) ⊓ V.subgroupOf M)
            (V.subgroupOf M) (le_inf Subgroup.le_normalizer (Subgroup.subgroupOf_mono M inf_le_right)) inf_le_right
          rw [hZ_rel] at hm
          intro hd; exact (by decide : ¬ 3 ∣ 2) (hd.trans ⟨_, hm.symm⟩)
        have hfib1 : Nat.card {K : Subgroup M // K ⊓ V.subgroupOf M = Z ∧ ¬ K ≤ V.subgroupOf M} ≤ 1 := by
          rcases normal_prime_index_fiber_sylow (V.subgroupOf M) h3 hVM_idx Z
              (Subgroup.subgroupOf_mono M inf_le_right) hZ_ndvd3 with h0 | ⟨n, hle, hdn, hmod⟩
          · omega
          · have hm := Subgroup.relIndex_mul_relIndex Z (Subgroup.normalizer (Z : Set M) ⊓ V.subgroupOf M)
              (V.subgroupOf M) (le_inf Subgroup.le_normalizer (Subgroup.subgroupOf_mono M inf_le_right)) inf_le_right
            rw [hZ_rel] at hm
            have hn2 : n ∣ 2 := hdn.trans ⟨_, hm.symm⟩
            have hnle := Nat.le_of_dvd (by decide) hn2
            have hnpos : 0 < n := Nat.pos_of_ne_zero (fun h0 => by rw [h0] at hn2; revert hn2; decide)
            interval_cases n
            · exact hle
            · exfalso; revert hmod; decide
        have : Subsingleton {K : Subgroup M // K ⊓ V.subgroupOf M = Z ∧ ¬ K ≤ V.subgroupOf M} :=
          Finite.card_le_one_iff_subsingleton.mp hfib1
        have hmem1 : U₁.val.val.subgroupOf M ⊓ V.subgroupOf M = Z ∧ ¬ U₁.val.val.subgroupOf M ≤ V.subgroupOf M :=
          ⟨by ext x; simp [Z, Subgroup.mem_subgroupOf, Subgroup.mem_inf], fun h => U₁.val.property.2 (fun x hx => h (show (⟨x, U₁.val.property.1 hx⟩ : M) ∈ U₁.val.val.subgroupOf M from hx))⟩
        have hmem2 : U₂.val.val.subgroupOf M ⊓ V.subgroupOf M = Z ∧ ¬ U₂.val.val.subgroupOf M ≤ V.subgroupOf M :=
          ⟨by ext x; change x.val ∈ U₂.val.val ∧ x.val ∈ V ↔ x.val ∈ U₁.val.val ⊓ V; rw [hZeq]; rfl, fun h => U₂.val.property.2 (fun x hx => h (show (⟨x, U₂.val.property.1 hx⟩ : M) ∈ U₂.val.val.subgroupOf M from hx))⟩
        have heqM : U₁.val.val.subgroupOf M = U₂.val.val.subgroupOf M :=
          congrArg Subtype.val (Subsingleton.elim (⟨U₁.val.val.subgroupOf M, hmem1⟩ :
            {K : Subgroup M // K ⊓ V.subgroupOf M = Z ∧ ¬ K ≤ V.subgroupOf M}) ⟨U₂.val.val.subgroupOf M, hmem2⟩)
        have hinf := Subgroup.subgroupOf_inj.mp heqM
        rw [inf_eq_left.mpr U₁.val.property.1, inf_eq_left.mpr U₂.val.property.1] at hinf
        exact Subtype.ext (Subtype.ext hinf)
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      have hbot4 : (⊥ : Subgroup V).index = 4 := by rw [Subgroup.index_bot, hV4]
      exact (Nat.card_le_card_of_injective g hg).trans
        (card_interval_p2 (⊥ : Subgroup V) Nat.prime_two (by rw [hbot4]; norm_num)).1
    calc (∑ U ∈ S6, Fintype.card {K : Subgroup Γ // K ⊓ M = U.val ∧ ¬ K ≤ M}) ≤ ∑ _U ∈ S6, 2 := Finset.sum_le_sum fun U hU => by
            have := hfib_le U; have := hUidx U; rw [(Finset.mem_filter.mp hU).2] at this; omega
      _ ≤ 6 := by rw [Finset.sum_const, smul_eq_mul]; omega
  -- S3: Sylow 3-subgroups of M (n_3(M) ∈ {1, 4}).
  --   If n_3(M) = 1: ≤ 1 element, contributes ≤ 4 => ≤ 4.
  --   If n_3(M) = 4: ≤ 4 elements, each has N_M(U) = U => contributes ≤ 1 => ≤ 4!
  have s3 : (∑ U ∈ S3, Fintype.card {K : Subgroup Γ // K ⊓ M = U.val ∧ ¬ K ≤ M}) ≤ 4 := by
    have hfac3M : (Nat.card M).factorization 3 = 1 := by
      rw [hM12]; exact nat_factorization_eq h3 (by decide) (by decide) (by decide)
    have hn3_dvd : Nat.card (Sylow 3 M) ∣ 4 := by
      obtain ⟨Q₀⟩ := (inferInstance : Nonempty (Sylow 3 M))
      have h1 : Nat.card (Sylow 3 M) ∣ 12 := hM12 ▸ (Q₀.card_eq_index_normalizer ▸ Subgroup.index_dvd_card _)
      have hcop : Nat.Coprime (Nat.card (Sylow 3 M)) 3 :=
        (h3.coprime_iff_not_dvd.mpr (not_dvd_card_sylow 3 M)).symm
      exact hcop.dvd_of_dvd_mul_right (show Nat.card (Sylow 3 M) ∣ 4 * 3 from h1)
    have hn3_mod : Nat.card (Sylow 3 M) ≡ 1 [MOD 3] := card_sylow_modEq_one 3 M
    have hn3_le := Nat.le_of_dvd (by decide) hn3_dvd
    have hn3_pos : 0 < Nat.card (Sylow 3 M) := Nat.card_pos
    have hS3_le : S3.card ≤ Nat.card (Sylow 3 M) := by
      let g : {U : S // Nat.card U.val = 3} → Sylow 3 M := fun U =>
        Sylow.ofCard (U.val.val.subgroupOf M) (by
          rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe U.val.property.1).toEquiv, U.property, hfac3M, pow_one])
      have hg : Function.Injective g := fun a b h => by
        have hsub := Subgroup.subgroupOf_inj.mp (congrArg (fun P : Sylow 3 M => (P : Subgroup M)) h)
        rw [inf_eq_left.mpr a.val.property.1, inf_eq_left.mpr b.val.property.1] at hsub
        exact Subtype.ext (Subtype.ext hsub)
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      exact Nat.card_le_card_of_injective g hg
    interval_cases hn3 : Nat.card (Sylow 3 M)
    · calc (∑ U ∈ S3, Fintype.card {K : Subgroup Γ // K ⊓ M = U.val ∧ ¬ K ≤ M}) ≤ ∑ _U ∈ S3, 4 := Finset.sum_le_sum fun U hU => by
              have := hfib_le U; have := hUidx U; rw [(Finset.mem_filter.mp hU).2] at this; omega
        _ ≤ 4 := by rw [Finset.sum_const, smul_eq_mul]; omega
    · exfalso; revert hn3_mod; decide
    · exfalso; revert hn3_mod; decide
    · calc (∑ U ∈ S3, Fintype.card {K : Subgroup Γ // K ⊓ M = U.val ∧ ¬ K ≤ M}) ≤ ∑ _U ∈ S3, 1 := Finset.sum_le_sum fun U hU => by
              rw [← Nat.card_eq_fintype_card]
              have hf := normal_prime_index_fiber_le_normalizer M Nat.prime_two hM2 U.val U.property.1
              let UM := U.val.subgroupOf M
              have hUM3 : Nat.card UM = 3 := by
                rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe U.property.1).toEquiv, (Finset.mem_filter.mp hU).2]
              let P : Sylow 3 M := Sylow.ofCard UM (by rw [hUM3, hfac3M, pow_one])
              have hNidx : (Subgroup.normalizer (UM : Set M)).index = 4 := by
                change (Subgroup.normalizer (P : Set M)).index = 4
                rw [← P.card_eq_index_normalizer, hn3]
              have hNcard : Nat.card (Subgroup.normalizer (UM : Set M)) = 3 := by
                have := (Subgroup.normalizer (UM : Set M)).card_mul_index; rw [hNidx, hM12] at this; omega
              have hNeq : Subgroup.normalizer (UM : Set M) = UM :=
                (Subgroup.eq_of_le_of_card_ge Subgroup.le_normalizer (by rw [hUM3, hNcard])).symm
              have hNM_eq : Subgroup.normalizer (U.val : Set Γ) ⊓ M = U.val := by
                apply le_antisymm
                · intro g hg
                  have hmem : (⟨g, hg.2⟩ : M) ∈ Subgroup.normalizer (UM : Set M) := by
                    rw [Subgroup.mem_normalizer_iff]; intro x; exact Subgroup.mem_normalizer_iff.mp hg.1 x.val
                  rw [hNeq] at hmem; exact hmem
                · exact le_inf Subgroup.le_normalizer U.property.1
              rw [hNM_eq, Subgroup.relIndex_self] at hf; exact hf
        _ ≤ 4 := by rw [Finset.sum_const, smul_eq_mul]; omega
  omega

end HardCaseHelpers

-- ============================================================================
-- Section 5D: Cases `40`, `36`, `24`, `48`
-- ============================================================================

section HardCases

/-- Case `m = 40`: `|G| ≤ 100`, non-normal minimally transitive `H` ⇒ `|[H, G]| ≤ 76`. -/
lemma case_40_min_trans {G : Type} [Group G] [Finite G]
    (H : Subgroup G) (hG : Nat.card G ≤ 100) (hH : H.index = 40) (hnot : ¬ H.Normal)
    (hmin : ∀ P : Subgroup G, (∀ g : G, ∃ x ∈ P, ∃ h ∈ H, x * h = g) → P = ⊤) :
    Nat.card {K : Subgroup G // H ≤ K} ≤ 76 := by
  classical
  have h5 : Nat.Prime 5 := by decide
  let : Fact (Nat.Prime 5) := ⟨h5⟩
  have hH_ne1 : Nat.card H ≠ 1 := fun h1 => hnot (by rw [Subgroup.card_eq_one.mp h1]; infer_instance)
  have hH_pos : 0 < Nat.card H := Nat.card_pos
  have hmulG := H.card_mul_index; rw [hH] at hmulG
  have hH2 : Nat.card H = 2 := by omega
  have hG80 : Nat.card G = 80 := by omega
  have hn5_dvd : Nat.card (Sylow 5 G) ∣ 16 := by
    obtain ⟨Q₀⟩ := (inferInstance : Nonempty (Sylow 5 G))
    have h1 : Nat.card (Sylow 5 G) ∣ 80 := hG80 ▸ (Q₀.card_eq_index_normalizer ▸ Subgroup.index_dvd_card _)
    have hcop : Nat.Coprime (Nat.card (Sylow 5 G)) 5 :=
      (h5.coprime_iff_not_dvd.mpr (not_dvd_card_sylow 5 G)).symm
    exact hcop.dvd_of_dvd_mul_right (show Nat.card (Sylow 5 G) ∣ 16 * 5 from h1)
  have hn5_mod : Nat.card (Sylow 5 G) ≡ 1 [MOD 5] := card_sylow_modEq_one 5 G
  have hn5_cases : Nat.card (Sylow 5 G) = 1 ∨ Nat.card (Sylow 5 G) = 16 := by
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (show Nat.card (Sylow 5 G) ∣ 2 ^ 4 from hn5_dvd)
    interval_cases k
    · left; exact hk
    · exfalso; rw [hk] at hn5_mod; revert hn5_mod; decide
    · exfalso; rw [hk] at hn5_mod; revert hn5_mod; decide
    · exfalso; rw [hk] at hn5_mod; revert hn5_mod; decide
    · right; exact hk
  rcases hn5_cases with h1 | h16
  · let Q0 : Sylow 5 G := default
    have hQnorm : (Q0 : Subgroup G).Normal := by
      apply Subgroup.normalizer_eq_top_iff.mp
      change Subgroup.normalizer (Q0 : Set G) = ⊤
      apply Subgroup.index_eq_one.mp
      rw [← Q0.card_eq_index_normalizer, h1]
    have hQ5 : Nat.card (Q0 : Subgroup G) = 5 := by
      rw [Q0.card_eq_multiplicity, hG80, nat_factorization_eq (k := 1) h5 (by decide) (by decide) (by decide), pow_one]
    have hHQ : H ⊓ (Q0 : Subgroup G) = ⊥ := by
      have d1 : Nat.card (H ⊓ (Q0 : Subgroup G) : Subgroup G) ∣ 2 := by
        have h := Subgroup.card_dvd_of_le (inf_le_left : H ⊓ (Q0 : Subgroup G) ≤ H)
        rwa [hH2] at h
      have d2 : Nat.card (H ⊓ (Q0 : Subgroup G) : Subgroup G) ∣ 5 := by
        have h := Subgroup.card_dvd_of_le (inf_le_right : H ⊓ (Q0 : Subgroup G) ≤ Q0)
        rwa [hQ5] at h
      exact Subgroup.card_eq_one.mp (Nat.dvd_one.mp (Nat.dvd_gcd d1 d2))
    exact normal_prime_order_bound_40 (Q0 : Subgroup G) hQ5 H hHQ hH
  · obtain ⟨P, hPnorm, hP16, hPidx⟩ :=
      unique_sylow2_of_max_sylow_odd (G := G) h5 (by decide) hG80 ⟨4, by norm_num⟩ h16
    have hHP : H ≤ P := le_normal_prime_index_of_min_trans h5 hPidx hmin
    have hHrel8 : H.relIndex P = 8 := by
      have hm := Subgroup.relIndex_mul_index hHP; rw [hPidx, hH] at hm; omega
    let : Fintype {U : Subgroup G // H ≤ U ∧ U ≤ P} := Fintype.ofFinite _
    rw [normal_prime_index_interval_sum P H hHP]
    have hHP_card : Nat.card {U : Subgroup G // H ≤ U ∧ U ≤ P} ≤ 16 := by
      rw [Nat.card_congr (intervalSubgroupOfEquiv P H hHP)]
      exact (card_interval_8 (H.subgroupOf P) hHrel8).2.2
    calc (∑ U : {U : Subgroup G // H ≤ U ∧ U ≤ P}, _)
        ≤ ∑ _U : {U : Subgroup G // H ≤ U ∧ U ≤ P}, 2 := Finset.sum_le_sum fun U _ => by
            have hm1 := Subgroup.relIndex_mul_relIndex H U.val P U.property.1 U.property.2
            have hm2 := Subgroup.relIndex_mul_relIndex U.val (Subgroup.normalizer (U.val : Set G) ⊓ P) P
              (le_inf Subgroup.le_normalizer U.property.2) inf_le_right
            rw [hHrel8] at hm1
            have hd8 : U.val.relIndex (Subgroup.normalizer (U.val : Set G) ⊓ P) ∣ 8 :=
              dvd_trans ⟨_, hm2.symm⟩ ⟨H.relIndex U.val, by linarith⟩
            have hndvd5 : ¬ 5 ∣ U.val.relIndex (Subgroup.normalizer (U.val : Set G) ⊓ P) := fun h =>
              (by decide : ¬ 5 ∣ 8) (h.trans hd8)
            rcases normal_prime_index_fiber_sylow P h5 hPidx U.val U.property.2 hndvd5 with h0 | ⟨n, hle, hdn, hmod⟩
            · omega
            · have hn8 : n ∣ 8 := hdn.trans hd8
              have hnle := Nat.le_of_dvd (by decide) hn8
              have hnpos : 0 < n := Nat.pos_of_ne_zero (fun h0 => by rw [h0] at hn8; revert hn8; decide)
              interval_cases n
              · omega
              all_goals first | (exfalso; revert hn8; decide) | (exfalso; revert hmod; decide)
      _ = Nat.card {U : Subgroup G // H ≤ U ∧ U ≤ P} * 2 := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
      _ ≤ 76 := by omega

/-- Helper for order-72 with `n_3 = 4`: there exists a normal subgroup `Z` of order `3`
    contained in every Sylow 3-subgroup of `G`, and `n_3(G / Z) = 4`. -/
lemma order72_n3_4_normal_order3 {G : Type} [Group G] [Finite G]
    (hG : Nat.card G = 72) (hn3 : Nat.card (Sylow 3 G) = 4) :
    ∃ (Z : Subgroup G) (_ : Z.Normal), Nat.card Z = 3 ∧
      Nat.card (Sylow 3 (G ⧸ Z)) = 4 := by
  classical
  have h3 : Nat.Prime 3 := by decide
  let : Fact (Nat.Prime 3) := ⟨h3⟩
  let φ : G →* Equiv.Perm (Sylow 3 G) := MulAction.toPermHom G (Sylow 3 G)
  let K := φ.ker
  have : K.Normal := MonoidHom.normal_ker φ
  let : Fintype (Sylow 3 G) := Fintype.ofFinite _
  have hPerm24 : Nat.card (Equiv.Perm (Sylow 3 G)) = 24 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, ← Nat.card_eq_fintype_card, hn3]; decide
  have hKidx_dvd24 : K.index ∣ 24 := by
    have heq := QuotientGroup.quotientKerEquivRange φ
    change Nat.card (G ⧸ K) ∣ 24
    rw [Nat.card_congr heq.toEquiv]; exact hPerm24 ▸ Subgroup.card_subgroup_dvd_card φ.range
  have h4dvd : 4 ∣ K.index := by
    let Q0 : Sylow 3 G := default
    have hKleN : K ≤ Subgroup.normalizer (Q0 : Set G) := fun g hg =>
      Sylow.smul_eq_iff_mem_normalizer.mp (congrArg (fun f : Equiv.Perm (Sylow 3 G) => f Q0) hg)
    have := Subgroup.index_dvd_of_le hKleN
    rwa [← Q0.card_eq_index_normalizer, hn3] at this
  have hK_dvd18 : Nat.card K ∣ 18 := by
    have hm := K.card_mul_index; rw [hG] at hm
    obtain ⟨t, ht⟩ := h4dvd
    rw [ht] at hm
    exact ⟨t, by linarith⟩
  have h3dvdK : 3 ∣ Nat.card K := by
    have hm := K.card_mul_index; rw [hG] at hm
    obtain ⟨t, ht⟩ := hKidx_dvd24
    have : Nat.card K * K.index = 72 := hm
    have : 72 = 3 * (K.index * t) := by omega
    have hmul : K.index * (Nat.card K) = K.index * (3 * t) := by linarith
    have hKeq : Nat.card K = 3 * t := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero K.index_ne_zero_of_finite) hmul
    exact ⟨t, hKeq⟩
  have hfac3_72 : (72 : ℕ).factorization 3 = 2 :=
    nat_factorization_eq h3 (by decide) (by decide) (by decide)
  have h9ndvdK : ¬ 9 ∣ Nat.card K := by
    intro h9K
    have hfac3K : (Nat.card K).factorization 3 = 2 := by
      have hd1 := (Nat.factorization_le_iff_dvd (by decide) (Nat.card_pos.ne')).mpr h9K 3
      have hd2 := (Nat.factorization_le_iff_dvd (Nat.card_pos.ne') (by decide : 18 ≠ 0)).mpr hK_dvd18 3
      have h9 : (9 : ℕ).factorization 3 = 2 := nat_factorization_eq h3 (by decide) (by decide) (by decide)
      have h18 : (18 : ℕ).factorization 3 = 2 := nat_factorization_eq h3 (by decide) (by decide) (by decide)
      omega
    let PK : Sylow 3 K := default
    have hPK9 : Nat.card (PK : Subgroup K) = 9 := by rw [PK.card_eq_multiplicity, hfac3K]; norm_num
    let Psub : Subgroup G := (PK : Subgroup K).map K.subtype
    have hPsub9 : Nat.card Psub = 9 := by
      rw [Nat.card_congr (Subgroup.equivMapOfInjective _ _ K.subtype_injective).toEquiv.symm, hPK9]
    have hfac3G : (Nat.card G).factorization 3 = 2 := by rw [hG, hfac3_72]
    let P : Sylow 3 G := Sylow.ofCard Psub (by rw [hPsub9, hfac3G]; norm_num)
    have hPleK : (P : Subgroup G) ≤ K := fun _ ⟨x, _, hx⟩ => hx ▸ x.property
    have hall : ∀ Q : Sylow 3 G, P = Q := fun Q => by
      have hPleN : (P : Subgroup G) ≤ Subgroup.normalizer (Q : Set G) := fun g hg =>
        Sylow.smul_eq_iff_mem_normalizer.mp (congrArg (fun f : Equiv.Perm (Sylow 3 G) => f Q) (hPleK hg))
      have hinf := P.isPGroup'.inf_normalizer_sylow Q
      rw [inf_eq_left.mpr hPleN] at hinf
      exact Sylow.ext (Subgroup.eq_of_le_of_card_ge (hinf ▸ inf_le_right)
        (by rw [P.card_eq_multiplicity, Q.card_eq_multiplicity]))
    have : Subsingleton (Sylow 3 G) := ⟨fun a b => (hall a).symm.trans (hall b)⟩
    rw [Nat.card_unique] at hn3; omega
  have hK_cases : Nat.card K = 3 ∨ Nat.card K = 6 := by
    have hle := Nat.le_of_dvd (by decide) hK_dvd18
    have hpos : 0 < Nat.card K := Nat.card_pos
    interval_cases h : Nat.card K
    all_goals first
      | (left; rfl) | (right; rfl)
      | (exfalso; revert h3dvdK; decide)
      | (exfalso; revert hK_dvd18; decide)
      | (exfalso; exact h9ndvdK (by decide))
  have hfac3K : (Nat.card K).factorization 3 = 1 := by
    rcases hK_cases with h | h <;> rw [h] <;> exact nat_factorization_eq h3 (by decide) (by decide) (by decide)
  have hn3K1 : Nat.card (Sylow 3 K) = 1 := by
    obtain ⟨S0⟩ := (inferInstance : Nonempty (Sylow 3 K))
    have hd : Nat.card (Sylow 3 K) ∣ 2 := by
      have h1 : Nat.card (Sylow 3 K) ∣ Nat.card K := S0.card_eq_index_normalizer ▸ Subgroup.index_dvd_card _
      have h6 : Nat.card (Sylow 3 K) ∣ 6 := h1.trans (by
        rcases hK_cases with h | h
        · rw [h]; decide
        · rw [h])
      have hcop : Nat.Coprime (Nat.card (Sylow 3 K)) 3 :=
        (h3.coprime_iff_not_dvd.mpr (not_dvd_card_sylow 3 K)).symm
      exact hcop.dvd_of_dvd_mul_right (show Nat.card (Sylow 3 K) ∣ 2 * 3 from h6)
    have hmod : Nat.card (Sylow 3 K) ≡ 1 [MOD 3] := card_sylow_modEq_one 3 K
    have hle := Nat.le_of_dvd (by decide) hd
    have hpos : 0 < Nat.card (Sylow 3 K) := Nat.card_pos
    interval_cases h : Nat.card (Sylow 3 K)
    · rfl
    · exfalso; revert hmod; decide
  let ZK : Sylow 3 K := default
  have hZK3 : Nat.card (ZK : Subgroup K) = 3 := by rw [ZK.card_eq_multiplicity, hfac3K, pow_one]
  let Z : Subgroup G := (ZK : Subgroup K).map K.subtype
  have hZleK : Z ≤ K := fun _ ⟨x, _, hx⟩ => hx ▸ x.property
  have hZ3 : Nat.card Z = 3 := by
    rw [Nat.card_congr (Subgroup.equivMapOfInjective _ _ K.subtype_injective).toEquiv.symm, hZK3]
  have hZnorm : Z.Normal := by
    constructor; intro x hx g
    have hgxK : g * x * g⁻¹ ∈ K := (inferInstance : K.Normal).conj_mem x (hZleK hx) g
    let conjZ : Subgroup K := (Z.map (MulAut.conj g).toMonoidHom).subgroupOf K
    have hconj_le : Z.map (MulAut.conj g).toMonoidHom ≤ K := by
      rintro _ ⟨y, hy, rfl⟩; exact (inferInstance : K.Normal).conj_mem y (hZleK hy) g
    have hconj3 : Nat.card conjZ = 3 := by
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hconj_le).toEquiv,
        Nat.card_congr (Subgroup.equivMapOfInjective _ _ (MulAut.conj g).injective).toEquiv.symm, hZ3]
    let S1 : Sylow 3 K := Sylow.ofCard conjZ (by rw [hconj3, hfac3K, pow_one])
    have : Subsingleton (Sylow 3 K) := Finite.card_le_one_iff_subsingleton.mp hn3K1.le
    have heq : conjZ = (ZK : Subgroup K) := congrArg (fun S : Sylow 3 K => (S : Subgroup K)) (Subsingleton.elim S1 ZK)
    have hmem : (⟨g * x * g⁻¹, hgxK⟩ : K) ∈ conjZ := ⟨x, hx, rfl⟩
    rw [heq] at hmem; exact ⟨⟨g * x * g⁻¹, hgxK⟩, hmem, rfl⟩
  -- Every Sylow 3-subgroup of G contains Z, so mapping by mk' Z gives 4 distinct Sylow 3-subgroups of G / Z!
  have hZleP (P : Sylow 3 G) : Z ≤ (P : Subgroup G) := by
    have hZp : IsPGroup 3 Z := IsPGroup.iff_card.mpr ⟨1, by rw [hZ3, pow_one]⟩
    obtain ⟨Q, hZQ⟩ := hZp.exists_le_sylow
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G Q P
    intro x hx
    rw [Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def]
    have hconj : g⁻¹ * x * g ∈ Z := by simpa using hZnorm.conj_mem x hx g⁻¹
    exact ⟨g⁻¹ * x * g, hZQ hconj, by change g * (g⁻¹ * x * g) * g⁻¹ = x; group⟩
  have hGZ24 : Nat.card (G ⧸ Z) = 24 := by
    have hm := Z.card_mul_index; rw [hZ3, hG] at hm; change Z.index = 24; omega
  have hn3_bar : Nat.card (Sylow 3 (G ⧸ Z)) = 4 := by
    let π := QuotientGroup.mk' Z
    have hfac3b : (Nat.card (G ⧸ Z)).factorization 3 = 1 := by
      rw [hGZ24]; exact nat_factorization_eq h3 (by decide) (by decide) (by decide)
    let g : Sylow 3 G → Sylow 3 (G ⧸ Z) := fun P =>
      Sylow.ofCard ((P : Subgroup G).map π) (by
        have hP9 : Nat.card (P : Subgroup G) = 9 := by rw [P.card_eq_multiplicity, hG, hfac3_72]; norm_num
        have hPidx : (P : Subgroup G).index = 8 := by have := (P : Subgroup G).card_mul_index; rw [hP9, hG] at this; omega
        have hcomap : ((P : Subgroup G).map π).comap π = (P : Subgroup G) := by
          rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr (hZleP P)]
        have hmap_idx : ((P : Subgroup G).map π).index = 8 := by
          rw [← Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective Z), hcomap, hPidx]
        have := ((P : Subgroup G).map π).card_mul_index; rw [hmap_idx, hGZ24] at this
        rw [hfac3b, pow_one]; omega)
    have hg : Function.Injective g := fun P₁ P₂ he => by
      have hmap : (P₁ : Subgroup G).map π = (P₂ : Subgroup G).map π :=
        congrArg (fun S : Sylow 3 (G ⧸ Z) => (S : Subgroup (G ⧸ Z))) he
      have h1 := congrArg (Subgroup.comap π) hmap
      rw [Subgroup.comap_map_eq, Subgroup.comap_map_eq, QuotientGroup.ker_mk',
        sup_eq_left.mpr (hZleP P₁), sup_eq_left.mpr (hZleP P₂)] at h1
      exact Sylow.ext h1
    have hge : 4 ≤ Nat.card (Sylow 3 (G ⧸ Z)) := hn3 ▸ Nat.card_le_card_of_injective g hg
    have hdvd : Nat.card (Sylow 3 (G ⧸ Z)) ∣ 8 := by
      obtain ⟨S0⟩ := (inferInstance : Nonempty (Sylow 3 (G ⧸ Z)))
      have h1 : Nat.card (Sylow 3 (G ⧸ Z)) ∣ 24 := hGZ24 ▸ (S0.card_eq_index_normalizer ▸ Subgroup.index_dvd_card _)
      have hcop : Nat.Coprime (Nat.card (Sylow 3 (G ⧸ Z))) 3 :=
        (h3.coprime_iff_not_dvd.mpr (not_dvd_card_sylow 3 (G ⧸ Z))).symm
      exact hcop.dvd_of_dvd_mul_right (show Nat.card (Sylow 3 (G ⧸ Z)) ∣ 8 * 3 from h1)
    have hmod : Nat.card (Sylow 3 (G ⧸ Z)) ≡ 1 [MOD 3] := card_sylow_modEq_one 3 (G ⧸ Z)
    have hle := Nat.le_of_dvd (by decide) hdvd
    interval_cases h : Nat.card (Sylow 3 (G ⧸ Z))
    · rfl
    · exfalso; revert hdvd; decide
    · exfalso; revert hdvd; decide
    · exfalso; revert hdvd; decide
    · exfalso; revert hmod; decide
  exact ⟨Z, hZnorm, hZ3, hn3_bar⟩

/-- Helper: any group of order `p^2` (`p` prime) is abelian. -/
lemma isMulCommutative_of_card_sq_prime {P : Type*} [Group P] [Finite P] {p : ℕ}
    (hp : p.Prime) (hP : Nat.card P = p ^ 2) : IsMulCommutative P := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have hpg : IsPGroup p P := IsPGroup.iff_card.mpr ⟨2, hP⟩
  have : Nontrivial P := nontrivial_of_index_gt_one ⊥ (by
    rw [Subgroup.index_bot, hP]; have := hp.one_lt; nlinarith)
  have hZ_ne : Subgroup.center P ≠ ⊥ := by
    intro h
    have hnt := hpg.center_nontrivial
    rw [h] at hnt
    exact (not_subsingleton_iff_nontrivial.mpr hnt) inferInstance
  have hZ_dvd : Nat.card (Subgroup.center P) ∣ p ^ 2 := hP ▸ Subgroup.card_subgroup_dvd_card _
  obtain ⟨k, hk, hZk⟩ := (Nat.dvd_prime_pow hp).mp hZ_dvd
  interval_cases k
  · exfalso; rw [pow_zero] at hZk; exact hZ_ne (Subgroup.card_eq_one.mp hZk)
  · -- |Z(P)| = p, so P / Z(P) has order p (cyclic!), hence P is abelian!
    have hq_card : Nat.card (P ⧸ Subgroup.center P) = p := by
      have hm := (Subgroup.center P).card_mul_index
      rw [hZk, pow_one, hP, pow_two] at hm
      exact Nat.eq_of_mul_eq_mul_left hp.pos hm
    have : IsCyclic (P ⧸ Subgroup.center P) := isCyclic_of_prime_card hq_card
    obtain ⟨q, hq⟩ := IsCyclic.exists_generator (α := P ⧸ Subgroup.center P)
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center P) q
    refine ⟨⟨fun a b => ?_⟩⟩
    obtain ⟨ka, hka⟩ := hq (a : P ⧸ Subgroup.center P)
    obtain ⟨kb, hkb⟩ := hq (b : P ⧸ Subgroup.center P)
    have ha : (g ^ ka)⁻¹ * a ∈ Subgroup.center P := by
      apply QuotientGroup.eq.mp
      change QuotientGroup.mk' (Subgroup.center P) (g ^ ka) = (a : P ⧸ Subgroup.center P)
      rw [map_zpow]; exact hka
    have hb : (g ^ kb)⁻¹ * b ∈ Subgroup.center P := by
      apply QuotientGroup.eq.mp
      change QuotientGroup.mk' (Subgroup.center P) (g ^ kb) = (b : P ⧸ Subgroup.center P)
      rw [map_zpow]; exact hkb
    set za := (g ^ ka)⁻¹ * a
    set zb := (g ^ kb)⁻¹ * b
    have ha_eq : a = g ^ ka * za := by simp [za]
    have hb_eq : b = g ^ kb * zb := by simp [zb]
    have hza := Subgroup.mem_center_iff.mp ha
    have hzb := Subgroup.mem_center_iff.mp hb
    rw [ha_eq, hb_eq]
    calc (g ^ ka * za) * (g ^ kb * zb)
        = g ^ ka * (za * g ^ kb) * zb := by group
      _ = g ^ ka * (g ^ kb * za) * zb := by rw [hza (g ^ kb)]
      _ = (g ^ ka * g ^ kb) * (za * zb) := by group
      _ = (g ^ kb * g ^ ka) * (zb * za) := by rw [← zpow_add, add_comm, zpow_add, hza zb]
      _ = g ^ kb * (g ^ ka * zb) * za := by group
      _ = g ^ kb * (zb * g ^ ka) * za := by rw [hzb (g ^ ka)]
      _ = (g ^ kb * zb) * (g ^ ka * za) := by group
  · have htop : Subgroup.center P = ⊤ := Subgroup.eq_top_of_card_eq _ (hZk.trans hP.symm)
    exact ⟨⟨fun a b => Subgroup.mem_center_iff.mp (htop ▸ Subgroup.mem_top b) a⟩⟩

/-- Case `m = 36`: `|G| ≤ 100`, solvable, non-normal minimally transitive `H` ⇒ `|[H, G]| ≤ 78`. -/
private lemma case_36_min_trans_T3 {G : Type} [Group G] [Finite G]
    (H P : Subgroup G) [hPnorm : P.Normal] [IsMulCommutative P]
    (hG72 : Nat.card G = 72) (hH2 : Nat.card H = 2) (hP9 : Nat.card P = 9) (hHP : H ⊓ P = ⊥) :
    Nat.card {K : Subgroup G // H ≤ K ∧ Nat.card (K ⊓ P : Subgroup G) = 3} ≤ 44 := by
  classical
  have h3 : Nat.Prime 3 := by decide
  let : Fact (Nat.Prime 3) := ⟨h3⟩
  let T3 := {K : Subgroup G // H ≤ K ∧ Nat.card (K ⊓ P : Subgroup G) = 3}
  let W3 := {W : Subgroup G // W ≤ P ∧ Nat.card W = 3}
  let : Fintype W3 := Fintype.ofFinite _
  let : ∀ W : W3, Fintype {K : Subgroup G // H ≤ K ∧ K ⊓ P = W.val} := fun _ => Fintype.ofFinite _
  have hW3_card : Nat.card W3 ≤ 4 := by
    let g : W3 → {U : Subgroup P // (⊥ : Subgroup P) ≤ U ∧ U.index = 3} := fun W =>
      ⟨W.val.subgroupOf P, bot_le, by
        have hm := (W.val.subgroupOf P).card_mul_index
        have hc : Nat.card (W.val.subgroupOf P) = 3 := by
          rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe W.property.1).toEquiv, W.property.2]
        rw [hc, hP9] at hm; omega⟩
    have hg : Function.Injective g := fun a b h => by
      have hsub := Subgroup.subgroupOf_inj.mp (congrArg Subtype.val h)
      rw [inf_eq_left.mpr a.property.1, inf_eq_left.mpr b.property.1] at hsub
      exact Subtype.ext hsub
    have hbot9 : (⊥ : Subgroup P).index = 3 ^ 2 := by rw [Subgroup.index_bot, hP9]; norm_num
    exact (Nat.card_le_card_of_injective g hg).trans (card_interval_p2 (⊥ : Subgroup P) h3 hbot9).1
  let e : T3 ≃ (W : W3) × {K : Subgroup G // H ≤ K ∧ K ⊓ P = W.val} :=
    { toFun := fun K => ⟨⟨K.val ⊓ P, inf_le_right, K.property.2⟩, ⟨K.val, K.property.1, rfl⟩⟩
      invFun := fun ⟨W, K⟩ => ⟨K.val, K.property.1, K.property.2.symm ▸ W.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨W, hW⟩, ⟨K, hHK, hinf⟩⟩ => by dsimp only at hinf; subst hinf; rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hfibW (W : W3) : Fintype.card {K : Subgroup G // H ≤ K ∧ K ⊓ P = W.val} ≤ 11 := by
    rw [← Nat.card_eq_fintype_card]
    let S_W := {K : Subgroup G // H ≤ K ∧ K ⊓ P = W.val}
    by_cases hne : IsEmpty S_W
    · rw [nat_card_eq_zero_of_isEmpty]; omega
    have : Nonempty S_W := not_isEmpty_iff.mp hne
    -- Every K ∈ S_W has K ≤ N_G(W) (since K ⊓ P = W and P ⊴ G!), AND P ≤ N_G(W) (since P is abelian!)
    let NW := Subgroup.normalizer (W.val : Set G)
    have hWleN : W.val ≤ NW := Subgroup.le_normalizer
    have hPleN : P ≤ NW := fun p hp => Subgroup.mem_normalizer_iff.mpr fun x => by
      have hcomm (y : G) (hy : y ∈ P) : p * y * p⁻¹ = y := by
        have h1 : (⟨p, hp⟩ : P) * ⟨y, hy⟩ = ⟨y, hy⟩ * ⟨p, hp⟩ := isMulCommutative_iff.mp inferInstance _ _
        have h2 := congrArg Subtype.val h1; change p * y = y * p at h2
        rw [h2]; group
      constructor
      · intro hx; rw [hcomm x (W.property.1 hx)]; exact hx
      · intro hconj
        have hxp : x ∈ P := by
          have : x = p⁻¹ * (p * x * p⁻¹) * p := by group
          rw [this]; exact by simpa using hPnorm.conj_mem _ (W.property.1 hconj) p⁻¹
        rwa [hcomm x hxp] at hconj
    have hKleN (K : S_W) : K.val ≤ NW := fun k hk => Subgroup.mem_normalizer_iff.mpr fun x => by
      constructor
      · intro hx; rw [← K.property.2] at hx ⊢
        exact ⟨K.val.mul_mem (K.val.mul_mem hk hx.1) (K.val.inv_mem hk), hPnorm.conj_mem x hx.2 k⟩
      · intro hconj; rw [← K.property.2] at hconj ⊢
        have heq : x = k⁻¹ * (k * x * k⁻¹) * k := by group
        rw [heq]
        exact ⟨K.val.mul_mem (K.val.mul_mem (K.val.inv_mem hk) hconj.1) hk,
          by simpa using hPnorm.conj_mem _ hconj.2 k⁻¹⟩
    obtain ⟨K₀⟩ := ‹Nonempty S_W›
    have hHleN : H ≤ NW := K₀.property.1.trans (hKleN K₀)
    -- Pass to Q := NW ⧸ W.subgroupOf NW; here PQ := P / W has prime order 3 normal in Q!
    let WN : Subgroup NW := W.val.subgroupOf NW
    have : WN.Normal := Subgroup.normal_in_normalizer
    let Q := NW ⧸ WN
    let πW := QuotientGroup.mk' WN
    let PQ : Subgroup Q := (P.subgroupOf NW).map πW
    have : (P.subgroupOf NW).Normal := Subgroup.Normal.subgroupOf hPnorm NW
    have : PQ.Normal := Subgroup.Normal.map inferInstance πW (QuotientGroup.mk'_surjective WN)
    have hPQ3 : Nat.card PQ = 3 := by
      rw [card_map_mk'_subgroupOf W.val P NW W.property.1 hPleN]
      have hm := (W.val.subgroupOf P).card_mul_index
      have hc : Nat.card (W.val.subgroupOf P) = 3 := by
        rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe W.property.1).toEquiv, W.property.2]
      rw [hc, hP9] at hm; change 3 * W.val.relIndex P = 9 at hm; omega
    let HQ : Subgroup Q := (H.subgroupOf NW).map πW
    have hHQ_disj : HQ ⊓ PQ = ⊥ := by
      rw [eq_bot_iff]; intro q ⟨hq1, hq2⟩
      obtain ⟨h, hhH, rfl⟩ := Subgroup.mem_map.mp hq1
      obtain ⟨p, hpP, hpq⟩ := Subgroup.mem_map.mp hq2
      have hhp : h⁻¹ * p ∈ WN := QuotientGroup.eq.mp hpq.symm
      have hhP : h.val ∈ P := by
        have : h.val = p.val * (h.val⁻¹ * p.val)⁻¹ := by group
        rw [this]; exact P.mul_mem hpP (P.inv_mem (W.property.1 hhp))
      have hh1 : h.val = 1 := Subgroup.mem_bot.mp (hHP ▸ ⟨hhH, hhP⟩)
      exact (QuotientGroup.eq_one_iff h).mpr (show h.val ∈ W.val from hh1 ▸ W.val.one_mem)
    -- Map S_W injectively into {L : Subgroup Q // HQ ≤ L ∧ ¬ PQ ≤ L}!
    let toQ (K : S_W) : {L : Subgroup Q // HQ ≤ L ∧ ¬ PQ ≤ L} :=
      ⟨(K.val.subgroupOf NW).map πW, Subgroup.map_mono (Subgroup.subgroupOf_mono NW K.property.1), fun hle => by
        have hcomap : ((K.val.subgroupOf NW).map πW).comap πW = K.val.subgroupOf NW := by
          rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk',
            sup_eq_left.mpr (Subgroup.subgroupOf_mono NW (K.property.2.symm.trans_le inf_le_left))]
        have hPleK : P ≤ K.val := fun p hp => by
          have hpQ : πW ⟨p, hPleN hp⟩ ∈ PQ := Subgroup.mem_map_of_mem πW hp
          have hmem : (⟨p, hPleN hp⟩ : NW) ∈ ((K.val.subgroupOf NW).map πW).comap πW := hle hpQ
          rw [hcomap] at hmem; exact hmem
        have hP9eq3 : Nat.card P = 3 := by
          have : K.val ⊓ P = P := inf_eq_right.mpr hPleK
          rw [← this, K.property.2, W.property.2]
        omega⟩
    have htoQ_inj : Function.Injective toQ := fun K₁ K₂ he => by
      have h1 := congrArg (Subgroup.comap πW) (congrArg Subtype.val he)
      rw [Subgroup.comap_map_eq, Subgroup.comap_map_eq, QuotientGroup.ker_mk',
        sup_eq_left.mpr (Subgroup.subgroupOf_mono NW (K₁.property.2.symm.trans_le inf_le_left)),
        sup_eq_left.mpr (Subgroup.subgroupOf_mono NW (K₂.property.2.symm.trans_le inf_le_left))] at h1
      have hinf := Subgroup.subgroupOf_inj.mp h1
      rw [inf_eq_left.mpr (hKleN K₁), inf_eq_left.mpr (hKleN K₂)] at hinf
      exact Subtype.ext hinf
    refine (Nat.card_le_card_of_injective toQ htoQ_inj).trans ?_
    -- Now bound #{L : Subgroup Q // HQ ≤ L ∧ ¬ PQ ≤ L} ≤ 11 via prime_order_normal_layer_fiber_bound on PQ ⊴ Q!
    let πPQ := QuotientGroup.mk' PQ
    let HQbar := HQ.map πPQ
    -- HQbar.index divides 4 (since |Q / PQ| = |NW / P| divides |G / P| = 8 and |HQbar| = |H| = 2)!
    have hHQbar_dvd4 : HQbar.index ∣ 4 := by
      have hNW_dvd72 : Nat.card NW ∣ 72 := hG72 ▸ Subgroup.card_subgroup_dvd_card NW
      have hQcard : Nat.card Q * 3 = Nat.card NW := by
        have hm := WN.card_mul_index
        have hc : Nat.card WN = 3 := by
          rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hWleN).toEquiv, W.property.2]
        rw [hc, mul_comm] at hm; exact hm
      have hHQ2 : Nat.card HQ = 2 := by
        have hdisjW : H ⊓ W.val = ⊥ := eq_bot_iff.mpr ((inf_le_inf_left H W.property.1).trans hHP.le)
        let fH : H →* HQ :=
          { toFun := fun h => ⟨πW ⟨h.val, hHleN h.property⟩, Subgroup.mem_map_of_mem πW h.property⟩
            map_one' := Subtype.ext (map_one πW)
            map_mul' := fun a b => Subtype.ext (by
              change πW (⟨a.val, hHleN a.property⟩ * ⟨b.val, hHleN b.property⟩) = _
              exact map_mul πW _ _) }
        have hbij : Function.Bijective fH := by
          constructor
          · intro a b hab
            have h1 : (⟨a.val, hHleN a.property⟩ : NW)⁻¹ * ⟨b.val, hHleN b.property⟩ ∈ WN :=
              QuotientGroup.eq.mp (congrArg Subtype.val hab)
            have hbot : a.val⁻¹ * b.val = 1 :=
              Subgroup.mem_bot.mp (hdisjW ▸ ⟨H.mul_mem (H.inv_mem a.property) b.property, h1⟩)
            exact Subtype.ext (inv_mul_eq_one.mp hbot)
          · rintro ⟨q, hq⟩
            obtain ⟨⟨h, _⟩, hhH, rfl⟩ := Subgroup.mem_map.mp hq
            exact ⟨⟨h, hhH⟩, rfl⟩
        rw [← Nat.card_congr (Equiv.ofBijective fH hbij), hH2]
      have hm1 := map_index_mul_card_of_disj PQ HQ hHQ_disj
      rw [hPQ3] at hm1
      have hm2 := HQ.card_mul_index; rw [hHQ2, ← hm1] at hm2
      -- 2 * (HQbar.index * 3) = |Q|, so 18 * HQbar.index = |NW| ∣ 72 => HQbar.index ∣ 4!
      have h18 : 18 * HQbar.index = Nat.card NW := by dsimp only [HQbar, πPQ] at hm2 ⊢; omega
      exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 18) (h18 ▸ hNW_dvd72)
    have hHQbar_opts : HQbar.index = 1 ∨ HQbar.index = 2 ∨ HQbar.index = 4 := by
      obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (show HQbar.index ∣ 2 ^ 2 from hHQbar_dvd4)
      interval_cases k <;> norm_num at hk <;> simp [hk]
    -- Sum over J ∈ [HQbar, Q/PQ] of #{L | HQ ≤ L ∧ L.map πPQ = J ∧ ¬ PQ ≤ L}!
    let : Fintype {J : Subgroup (Q ⧸ PQ) // HQbar ≤ J} := Fintype.ofFinite _
    let : ∀ J : {J : Subgroup (Q ⧸ PQ) // HQbar ≤ J},
        Fintype {L : Subgroup Q // HQ ≤ L ∧ L.map πPQ = J.val ∧ ¬ PQ ≤ L} := fun _ => Fintype.ofFinite _
    let eL : {L : Subgroup Q // HQ ≤ L ∧ ¬ PQ ≤ L} ≃
        (J : {J : Subgroup (Q ⧸ PQ) // HQbar ≤ J}) ×
          {L : Subgroup Q // HQ ≤ L ∧ L.map πPQ = J.val ∧ ¬ PQ ≤ L} :=
      { toFun := fun L => ⟨⟨L.val.map πPQ, Subgroup.map_mono L.property.1⟩, ⟨L.val, L.property.1, rfl, L.property.2⟩⟩
        invFun := fun ⟨_, L⟩ => ⟨L.val, L.property.1, L.property.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun ⟨⟨J, hJ⟩, ⟨L, h1, hmap, h2⟩⟩ => by dsimp only at hmap; subst hmap; rfl }
    rw [Nat.card_congr eL, Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hcop3 : ¬ 3 ∣ HQbar.index := fun hd => (by decide : ¬ 3 ∣ 4) (hd.trans hHQbar_dvd4)
    have hfac0 (J : {J : Subgroup (Q ⧸ PQ) // HQbar ≤ J}) : (HQbar.relIndex J.val).factorization 3 = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd; intro hd
      exact hcop3 (hd.trans ⟨J.val.index, (Subgroup.relIndex_mul_index J.property).symm⟩)
    let CQ := Subgroup.centralizer (PQ : Set Q)
    obtain ⟨hCQnorm, hCQdvd⟩ := centralizer_normal_and_index_dvd_pred PQ h3 hPQ3
    have hCQ2 : CQ.index ≤ 2 := Nat.le_of_dvd (by decide) hCQdvd
    have hPQleC : PQ ≤ CQ := le_centralizer_of_prime_card PQ h3 hPQ3
    let CQbar := CQ.map πPQ
    have hCQbar_comap : CQbar.comap πPQ = CQ := by
      rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr hPQleC]
    have hfib_J (J : {J : Subgroup (Q ⧸ PQ) // HQbar ≤ J}) :
        Fintype.card {L : Subgroup Q // HQ ≤ L ∧ L.map πPQ = J.val ∧ ¬ PQ ≤ L} ≤
          if J.val ≤ CQbar ∨ ¬ HQ ≤ CQ then 1 else 3 := by
      rw [← Nat.card_eq_fintype_card]
      have h := (prime_order_normal_layer_fiber_bound PQ h3 hPQ3 HQ hHQ_disj J.val J.property).2
      rw [hfac0 J, pow_zero, mul_one] at h
      have hiff : J.val.comap πPQ ≤ CQ ↔ J.val ≤ CQbar :=
        ⟨fun hle => by
          have h1 := Subgroup.map_mono (f := πPQ) hle
          rwa [Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective PQ) J.val] at h1,
         fun hle => hCQbar_comap ▸ Subgroup.comap_mono hle⟩
      rwa [← hiff]
    -- If CQ = ⊤ or ¬ HQ ≤ CQ, every J contributes ≤ 1, total ≤ |[HQbar, Q/PQ]| ≤ 5 ≤ 11!
    -- Else HQ ≤ CQ and CQ.index = 2:
    --   HQbar.index = 2 => |[HQbar, CQbar]| = 1, #{J ≰ CQbar} ≤ 1 => 1 + 3 = 4 ≤ 11!
    --   HQbar.index = 4 => |[HQbar, CQbar]| = 2, #{J ≰ CQbar} ≤ 3 => 2 + 9 = 11!
    by_cases htriv : CQ = ⊤ ∨ ¬ HQ ≤ CQ
    · calc (∑ J : {J : Subgroup (Q ⧸ PQ) // HQbar ≤ J}, Fintype.card {L : Subgroup Q // HQ ≤ L ∧ L.map πPQ = J.val ∧ ¬ PQ ≤ L})
          ≤ ∑ _J : {J : Subgroup (Q ⧸ PQ) // HQbar ≤ J}, 1 := Finset.sum_le_sum fun J _ => by
              have h := hfib_J J
              have hc : J.val ≤ CQbar ∨ ¬ HQ ≤ CQ := by
                rcases htriv with htop | hnot
                · left; have h1 : J.val.comap πPQ ≤ CQ := htop ▸ le_top
                  have h2 := Subgroup.map_mono (f := πPQ) h1
                  rwa [Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective PQ) J.val] at h2
                · exact Or.inr hnot
              rwa [if_pos hc] at h
        _ = Nat.card {J : Subgroup (Q ⧸ PQ) // HQbar ≤ J} := by
              rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, ← Nat.card_eq_fintype_card]
        _ ≤ 11 := by
              rcases hHQbar_opts with h1 | h2 | h4
              · have : Subsingleton {J : Subgroup (Q ⧸ PQ) // HQbar ≤ J} := ⟨fun a b => Subtype.ext (by
                  have htop := Subgroup.index_eq_one.mp h1
                  exact (top_le_iff.mp (htop ▸ a.property)).trans (top_le_iff.mp (htop ▸ b.property)).symm)⟩
                exact (Finite.card_le_one_iff_subsingleton.mpr inferInstance).trans (by omega)
              · rw [card_interval_prime HQbar Nat.prime_two h2]; omega
              · exact ((card_interval_p2 HQbar Nat.prime_two (by rw [h4]; norm_num)).2).trans (by omega)
    · push Not at htriv
      have hCQ_eq2 : CQ.index = 2 := by
        have hne1 : CQ.index ≠ 1 := fun h => htriv.1 (Subgroup.index_eq_one.mp h)
        have hpos : 0 < CQ.index := Nat.pos_of_ne_zero CQ.index_ne_zero_of_finite
        omega
      have : CQbar.Normal := Subgroup.Normal.map hCQnorm πPQ (QuotientGroup.mk'_surjective PQ)
      have hCQbar_idx : CQbar.index = 2 := by
        rw [← Subgroup.index_comap_of_surjective CQbar (QuotientGroup.mk'_surjective PQ), hCQbar_comap, hCQ_eq2]
      have hHCQbar : HQbar ≤ CQbar := Subgroup.map_mono htriv.2
      have hHrel_mul := Subgroup.relIndex_mul_index hHCQbar
      rw [hCQbar_idx] at hHrel_mul
      -- Split sum over J ≤ CQbar vs ¬ J ≤ CQbar
      let S1 := Finset.univ.filter (fun J : {J : Subgroup (Q ⧸ PQ) // HQbar ≤ J} => J.val ≤ CQbar)
      let S2 := Finset.univ.filter (fun J : {J : Subgroup (Q ⧸ PQ) // HQbar ≤ J} => ¬ J.val ≤ CQbar)
      have hdisj : Disjoint S1 S2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
      have hunion : S1 ∪ S2 = Finset.univ := finset_filter_union_not Finset.univ _
      rw [← hunion, Finset.sum_union hdisj]
      have hs1 : (∑ J ∈ S1, Fintype.card {L : Subgroup Q // HQ ≤ L ∧ L.map πPQ = J.val ∧ ¬ PQ ≤ L}) ≤ Nat.card {J : Subgroup (Q ⧸ PQ) // HQbar ≤ J ∧ J ≤ CQbar} := by
        calc (∑ J ∈ S1, Fintype.card {L : Subgroup Q // HQ ≤ L ∧ L.map πPQ = J.val ∧ ¬ PQ ≤ L}) ≤ ∑ _J ∈ S1, 1 := Finset.sum_le_sum fun J hJ => by
                have h := hfib_J J; rwa [if_pos (Or.inl (Finset.mem_filter.mp hJ).2)] at h
          _ = S1.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
          _ = _ := by
                let e1 : {J : {J : Subgroup (Q ⧸ PQ) // HQbar ≤ J} // J.val ≤ CQbar} ≃
                    {J : Subgroup (Q ⧸ PQ) // HQbar ≤ J ∧ J ≤ CQbar} :=
                  { toFun := fun x => ⟨x.val.val, x.val.property, x.property⟩
                    invFun := fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩
                    left_inv := fun _ => rfl, right_inv := fun _ => rfl }
                rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr e1]
      have hs2 : (∑ J ∈ S2, Fintype.card {L : Subgroup Q // HQ ≤ L ∧ L.map πPQ = J.val ∧ ¬ PQ ≤ L}) ≤ 3 * Nat.card {J : Subgroup (Q ⧸ PQ) // HQbar ≤ J ∧ ¬ J ≤ CQbar} := by
        calc (∑ J ∈ S2, Fintype.card {L : Subgroup Q // HQ ≤ L ∧ L.map πPQ = J.val ∧ ¬ PQ ≤ L}) ≤ ∑ _J ∈ S2, 3 := Finset.sum_le_sum fun J _ => by
                have h := hfib_J J; split_ifs at h <;> omega
          _ = 3 * S2.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ = _ := by
                let e2 : {J : {J : Subgroup (Q ⧸ PQ) // HQbar ≤ J} // ¬ J.val ≤ CQbar} ≃
                    {J : Subgroup (Q ⧸ PQ) // HQbar ≤ J ∧ ¬ J ≤ CQbar} :=
                  { toFun := fun x => ⟨x.val.val, x.val.property, x.property⟩
                    invFun := fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩
                    left_inv := fun _ => rfl, right_inv := fun _ => rfl }
                rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr e2]
      let : Fintype {U : Subgroup CQbar // HQbar.subgroupOf CQbar ≤ U} := Fintype.ofFinite _
      rcases hHQbar_opts with h1 | h2 | h4
      · omega
      · have hrel1 : (HQbar.subgroupOf CQbar).index = 1 := by change HQbar.relIndex CQbar = 1; omega
        have hin1 : Nat.card {J : Subgroup (Q ⧸ PQ) // HQbar ≤ J ∧ J ≤ CQbar} ≤ 1 := by
          rw [Nat.card_congr (intervalSubgroupOfEquiv CQbar HQbar hHCQbar)]
          have : Subsingleton {U : Subgroup CQbar // HQbar.subgroupOf CQbar ≤ U} := ⟨fun a b => Subtype.ext (by
            have htop := Subgroup.index_eq_one.mp hrel1
            exact (top_le_iff.mp (htop ▸ a.property)).trans (top_le_iff.mp (htop ▸ b.property)).symm)⟩
          exact Finite.card_le_one_iff_subsingleton.mpr inferInstance
        have hout1 : Nat.card {J : Subgroup (Q ⧸ PQ) // HQbar ≤ J ∧ ¬ J ≤ CQbar} ≤ 1 := by
          refine (card_out_of_index_two_le_sum CQbar HQbar hCQbar_idx hHCQbar).trans ?_
          have htop := Subgroup.index_eq_one.mp hrel1
          have huniv : (Finset.univ : Finset {U : Subgroup CQbar // HQbar.subgroupOf CQbar ≤ U}) = {⟨⊤, le_top⟩} := by
            ext U; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
            exact Subtype.ext (top_le_iff.mp (htop ▸ U.property))
          rw [huniv, Finset.sum_singleton, Subgroup.index_top]
        omega
      · have hrel2 : (HQbar.subgroupOf CQbar).index = 2 := by change HQbar.relIndex CQbar = 2; omega
        have hin2 : Nat.card {J : Subgroup (Q ⧸ PQ) // HQbar ≤ J ∧ J ≤ CQbar} = 2 := by
          rw [Nat.card_congr (intervalSubgroupOfEquiv CQbar HQbar hHCQbar)]
          exact card_interval_prime (HQbar.subgroupOf CQbar) Nat.prime_two hrel2
        have hout3 : Nat.card {J : Subgroup (Q ⧸ PQ) // HQbar ≤ J ∧ ¬ J ≤ CQbar} ≤ 3 :=
          (card_out_of_index_two_le_sum CQbar HQbar hCQbar_idx hHCQbar).trans
            (sum_index_interval_2 (HQbar.subgroupOf CQbar) hrel2)
        omega
  calc (∑ W : W3, Fintype.card {K : Subgroup G // H ≤ K ∧ K ⊓ P = W.val}) ≤ ∑ _W : W3, 11 := Finset.sum_le_sum fun W _ => hfibW W
    _ = Nat.card W3 * 11 := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
    _ ≤ 44 := by omega

private lemma case_36_min_trans_T1 {G : Type} [Group G] [Finite G]
    (H P : Subgroup G) [hPnorm : P.Normal] [IsMulCommutative P]
    (hG72 : Nat.card G = 72) (hH : H.index = 36) (hP9 : Nat.card P = 9) (hHP : H ⊓ P = ⊥) :
    Nat.card {K : Subgroup G // H ≤ K ∧ Nat.card (K ⊓ P : Subgroup G) = 1} ≤ 29 := by
  classical
  let π := QuotientGroup.mk' P
  let Hbar := H.map π
  have h3 : Nat.Prime 3 := by decide
  have hGbar8 : Nat.card (G ⧸ P) = 8 := by
    have hm := P.card_mul_index; rw [hP9, hG72] at hm; change P.index = 8; omega
  have hHbar4 : Hbar.index = 4 := by
    have hm := map_index_mul_card_of_disj P H hHP; rw [hP9, hH] at hm; dsimp only [π, Hbar] at hm ⊢; omega
  have hHbar_card : Nat.card {J : Subgroup (G ⧸ P) // Hbar ≤ J} ≤ 5 :=
    (card_interval_p2 Hbar Nat.prime_two (by rw [hHbar4]; norm_num)).2
  let T1 := {K : Subgroup G // H ≤ K ∧ Nat.card (K ⊓ P : Subgroup G) = 1}
  let : Fintype {J : Subgroup (G ⧸ P) // Hbar ≤ J} := Fintype.ofFinite _
  let : ∀ J : {J : Subgroup (G ⧸ P) // Hbar ≤ J},
      Fintype {K : Subgroup G // H ≤ K ∧ K ⊓ P = ⊥ ∧ K.map π = J.val} := fun _ => Fintype.ofFinite _
  let e1 : T1 ≃ (J : {J : Subgroup (G ⧸ P) // Hbar ≤ J}) ×
      {K : Subgroup G // H ≤ K ∧ K ⊓ P = ⊥ ∧ K.map π = J.val} :=
    { toFun := fun K => ⟨⟨K.val.map π, Subgroup.map_mono K.property.1⟩,
        ⟨K.val, K.property.1, Subgroup.card_eq_one.mp K.property.2, rfl⟩⟩
      invFun := fun ⟨_, K⟩ => ⟨K.val, K.property.1, by rw [K.property.2.1, Subgroup.card_bot]⟩
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨J, hJ⟩, ⟨K, h1, hbot, hmap⟩⟩ => by dsimp only at hmap; subst hmap; rfl }
  rw [Nat.card_congr e1, Nat.card_eq_fintype_card, Fintype.card_sigma]
  -- Key bound on fiber over J: by coprime_abelian_complements_card on E = J.comap π!
  have hfibJ (J : {J : Subgroup (G ⧸ P) // Hbar ≤ J}) :
      Fintype.card {K : Subgroup G // H ≤ K ∧ K ⊓ P = ⊥ ∧ K.map π = J.val} *
        Nat.card (P ⊓ Subgroup.centralizer (J.val.comap π : Set G) : Subgroup G) ≤
        Nat.card (P ⊓ Subgroup.centralizer (H : Set G) : Subgroup G) := by
    rw [← Nat.card_eq_fintype_card]
    let S_J := {K : Subgroup G // H ≤ K ∧ K ⊓ P = ⊥ ∧ K.map π = J.val}
    by_cases hne : IsEmpty S_J
    · rw [nat_card_eq_zero_of_isEmpty, zero_mul]; exact Nat.zero_le _
    obtain ⟨⟨K₀, hHK₀, hK₀P, hK₀map⟩⟩ := not_isEmpty_iff.mp hne
    let E := J.val.comap π
    have hPE : P ≤ E := fun p hp => Subgroup.mem_comap.mpr (by
      rw [show π p = (p : G ⧸ P) from rfl, (QuotientGroup.eq_one_iff p).mpr hp]; exact J.val.one_mem)
    have hKE (K : Subgroup G) (hmap : K.map π = J.val) : K ≤ E := fun x hx => by
      change π x ∈ J.val; rw [← hmap]; exact Subgroup.mem_map_of_mem π hx
    have hKsup (K : Subgroup G) (hmap : K.map π = J.val) : K ⊔ P = E := by
      have := congrArg (Subgroup.comap π) hmap
      simpa [π, Subgroup.comap_map_eq, QuotientGroup.ker_mk'] using this
    let AE : Subgroup E := P.subgroupOf E
    have : AE.Normal := Subgroup.Normal.subgroupOf hPnorm E
    have : IsMulCommutative AE := ⟨⟨fun a b => Subtype.ext (Subtype.ext (by
      exact congrArg (Subtype.val : P → G)
        (isMulCommutative_iff.mp (inferInstance : IsMulCommutative P) ⟨a.val.val, a.property⟩ ⟨b.val.val, b.property⟩)))⟩⟩
    have hAE9 : Nat.card AE = 9 := by rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hPE).toEquiv, hP9]
    have hcop : Nat.Coprime (Nat.card AE) (Nat.card (E ⧸ AE)) := by
      rw [hAE9]
      have hq_dvd8 : Nat.card (E ⧸ AE) ∣ 8 := by
        let fE : E ⧸ AE →* G ⧸ P := QuotientGroup.lift AE (π.comp E.subtype)
          (fun a ha => (QuotientGroup.eq_one_iff a.val).mpr ha)
        have hfE_inj : Function.Injective fE := by
          rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]; intro q hq
          obtain ⟨x, rfl⟩ := Quotient.exists_rep q
          have hxP : x.val ∈ P := (QuotientGroup.eq_one_iff x.val).mp hq
          exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff x).mpr hxP)
        have h1 : Nat.card (E ⧸ AE) = Nat.card fE.range := by
          exact Nat.card_congr (Equiv.ofBijective (fun q => (⟨fE q, q, rfl⟩ : fE.range))
            ⟨fun a b h => hfE_inj (congrArg Subtype.val h), fun ⟨_, q, hq⟩ => ⟨q, Subtype.ext hq⟩⟩)
        rw [h1, ← hGbar8]; exact Subgroup.card_subgroup_dvd_card fE.range
      exact (show Nat.Coprime 9 8 by decide).coprime_dvd_right hq_dvd8
    let HE : Subgroup E := H.subgroupOf E
    let K₀E : Subgroup E := K₀.subgroupOf E
    have hHE_AE : HE ⊓ AE = ⊥ := by
      rw [eq_bot_iff]; rintro ⟨x, _⟩ ⟨hxH, hxP⟩
      exact Subgroup.mem_bot.mpr (Subtype.ext (Subgroup.mem_bot.mp (hHP ▸ ⟨hxH, hxP⟩)))
    have hK₀E_AE : K₀E ⊓ AE = ⊥ := by
      rw [eq_bot_iff]; rintro ⟨x, _⟩ ⟨hxK, hxP⟩
      exact Subgroup.mem_bot.mpr (Subtype.ext (Subgroup.mem_bot.mp (hK₀P ▸ ⟨hxK, hxP⟩)))
    have hK₀E_top : K₀E ⊔ AE = ⊤ := by
      rw [eq_top_iff]; rintro ⟨x, hxE⟩ _
      rw [← hKsup K₀ hK₀map] at hxE
      obtain ⟨k, hk, p, hp, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hxE
      exact Subgroup.mul_mem _ ((le_sup_left : K₀E ≤ K₀E ⊔ AE) (show (⟨k, hKE K₀ hK₀map hk⟩ : E) ∈ K₀E from hk))
        ((le_sup_right : AE ≤ K₀E ⊔ AE) (show (⟨p, hPE hp⟩ : E) ∈ AE from hp))
    have hbound := coprime_abelian_complements_card AE HE K₀E hHE_AE hcop
      (Subgroup.subgroupOf_mono E hHK₀) hK₀E_AE hK₀E_top
    -- S_J injects into {L : Subgroup E // HE ≤ L ∧ L ⊓ AE = ⊥ ∧ L ⊔ AE = ⊤}
    let g : S_J → {L : Subgroup E // HE ≤ L ∧ L ⊓ AE = ⊥ ∧ L ⊔ AE = ⊤} := fun K =>
      ⟨K.val.subgroupOf E, Subgroup.subgroupOf_mono E K.property.1,
       by rw [eq_bot_iff]; rintro ⟨x, _⟩ ⟨hxK, hxP⟩
          exact Subgroup.mem_bot.mpr (Subtype.ext (Subgroup.mem_bot.mp (K.property.2.1 ▸ ⟨hxK, hxP⟩))),
       by rw [eq_top_iff]; rintro ⟨x, hxE⟩ _
          rw [← hKsup K.val K.property.2.2] at hxE
          obtain ⟨k, hk, p, hp, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hxE
          exact Subgroup.mul_mem _ ((le_sup_left : K.val.subgroupOf E ≤ K.val.subgroupOf E ⊔ AE) (show (⟨k, hKE K.val K.property.2.2 hk⟩ : E) ∈ K.val.subgroupOf E from hk))
            ((le_sup_right : AE ≤ K.val.subgroupOf E ⊔ AE) (show (⟨p, hPE hp⟩ : E) ∈ AE from hp))⟩
    have hg : Function.Injective g := fun a b h => by
      have hsub := Subgroup.subgroupOf_inj.mp (congrArg Subtype.val h)
      rw [inf_eq_left.mpr (hKE a.val a.property.2.2), inf_eq_left.mpr (hKE b.val b.property.2.2)] at hsub
      exact Subtype.ext hsub
    have hSJ_le := Nat.card_le_card_of_injective g hg
    -- Compare centralizers in E vs G:
    -- AE ⊓ centralizer HE ≃ P ⊓ centralizer H (since H ≤ E and P ≤ E)
    have hCH : Nat.card (AE ⊓ Subgroup.centralizer (HE : Set E) : Subgroup E) =
        Nat.card (P ⊓ Subgroup.centralizer (H : Set G) : Subgroup G) := by
      let eH : (AE ⊓ Subgroup.centralizer (HE : Set E) : Subgroup E) ≃
          (P ⊓ Subgroup.centralizer (H : Set G) : Subgroup G) :=
        { toFun := fun x => ⟨x.val.val, x.property.1, fun h hh =>
            congrArg Subtype.val (x.property.2 ⟨h, (hHK₀.trans (hKE K₀ hK₀map)) hh⟩ hh)⟩
          invFun := fun x => ⟨⟨x.val, hPE x.property.1⟩, x.property.1, fun h hh =>
            Subtype.ext (x.property.2 h.val hh)⟩
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      exact Nat.card_congr eH
    -- AE ⊓ centralizer K₀E ≃ P ⊓ centralizer E (since E = K₀ ⊔ P and P is abelian!)
    have hCE : Nat.card (AE ⊓ Subgroup.centralizer (K₀E : Set E) : Subgroup E) =
        Nat.card (P ⊓ Subgroup.centralizer (E : Set G) : Subgroup G) := by
      let eE : (AE ⊓ Subgroup.centralizer (K₀E : Set E) : Subgroup E) ≃
          (P ⊓ Subgroup.centralizer (E : Set G) : Subgroup G) :=
        { toFun := fun x => ⟨x.val.val, x.property.1, fun e he => by
            rw [← hKsup K₀ hK₀map] at he
            obtain ⟨k, hk, p, hp, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp he
            have hk_comm : k * x.val.val = x.val.val * k :=
              congrArg Subtype.val (x.property.2 ⟨k, hKE K₀ hK₀map hk⟩ hk)
            have hp_comm : p * x.val.val = x.val.val * p :=
              congrArg Subtype.val (isMulCommutative_iff.mp (inferInstance : IsMulCommutative P) ⟨p, hp⟩ ⟨x.val.val, x.property.1⟩)
            calc k * p * x.val.val = k * (p * x.val.val) := mul_assoc _ _ _
              _ = k * (x.val.val * p) := by rw [hp_comm]
              _ = (k * x.val.val) * p := (mul_assoc _ _ _).symm
              _ = (x.val.val * k) * p := by rw [hk_comm]
              _ = x.val.val * (k * p) := mul_assoc _ _ _⟩
          invFun := fun x => ⟨⟨x.val, hPE x.property.1⟩, x.property.1, fun k hk =>
            Subtype.ext (x.property.2 k.val (hKE K₀ hK₀map hk))⟩
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      exact Nat.card_congr eE
    rw [hCH, hCE] at hbound
    exact (Nat.mul_le_mul_right _ hSJ_le).trans hbound
  -- Also for J = Hbar, fiber has size ≤ 1 (only K = H)!
  let H0 : {J : Subgroup (G ⧸ P) // Hbar ≤ J} := ⟨Hbar, le_rfl⟩
  have hfib_Hbar : Fintype.card {K : Subgroup G // H ≤ K ∧ K ⊓ P = ⊥ ∧ K.map π = H0.val} ≤ 1 := by
    rw [← Nat.card_eq_fintype_card]
    have : Subsingleton {K : Subgroup G // H ≤ K ∧ K ⊓ P = ⊥ ∧ K.map π = H0.val} := ⟨fun a b => by
      have ha_eq (K : {K : Subgroup G // H ≤ K ∧ K ⊓ P = ⊥ ∧ K.map π = H0.val}) : K.val = H := by
        have h1 := map_index_mul_card_of_disj P K.val K.property.2.1
        have h2 := map_index_mul_card_of_disj P H hHP
        rw [K.property.2.2] at h1
        have hidx : K.val.index = H.index := h1.symm.trans h2
        exact subgroup_eq_of_le_of_index_eq K.property.1 hidx
      exact Subtype.ext ((ha_eq a).trans (ha_eq b).symm)⟩
    exact Finite.card_le_one_iff_subsingleton.mpr inferInstance
  let C := Subgroup.centralizer (P : Set G)
  have hPleC : P ≤ C := fun a ha b hb =>
    congrArg Subtype.val (isMulCommutative_iff.mp (inferInstance : IsMulCommutative P) ⟨b, hb⟩ ⟨a, ha⟩)
  have hCnorm : C.Normal := by
    constructor; intro c hc g p hp
    have hgp : g⁻¹ * p * g ∈ P := by simpa using hPnorm.conj_mem p hp g⁻¹
    have h1 : (g⁻¹ * p * g) * c = c * (g⁻¹ * p * g) := hc _ hgp
    calc p * (g * c * g⁻¹) = g * ((g⁻¹ * p * g) * c) * g⁻¹ := by group
      _ = g * (c * (g⁻¹ * p * g)) * g⁻¹ := by rw [h1]
      _ = (g * c * g⁻¹) * p := by group
  -- Case A: ¬ H ≤ C => |P ⊓ C_G(H)| ≤ 3, so Hbar gives ≤ 1 and other ≤ 4 give ≤ 3 each => ≤ 13 ≤ 29!
  by_cases hHC : H ≤ C
  · -- Case B: H ≤ C! Then Hbar ≤ Cbar = C.map π, so Cbar.index ∣ 4, i.e. Cbar.index ∈ {1, 2, 4}!
    let Cbar := C.map π
    have hCbar_comap : Cbar.comap π = C := by
      rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr hPleC]
    have : Cbar.Normal := Subgroup.Normal.map hCnorm π (QuotientGroup.mk'_surjective P)
    have hHCbar : Hbar ≤ Cbar := Subgroup.map_mono hHC
    have hCbar_dvd4 : Cbar.index ∣ 4 := hHbar4 ▸ Subgroup.index_dvd_of_le hHCbar
    have hCbar_opts : Cbar.index = 1 ∨ Cbar.index = 2 ∨ Cbar.index = 4 := by
      obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (show Cbar.index ∣ 2 ^ 2 from hCbar_dvd4)
      interval_cases k <;> norm_num at hk <;> simp [hk]
    have hCH9 : Nat.card (P ⊓ Subgroup.centralizer (H : Set G) : Subgroup G) = 9 := by
      have : P ≤ Subgroup.centralizer (H : Set G) := fun p hp h hh => (hHC hh p hp).symm
      rw [inf_eq_left.mpr this, hP9]
    have hfib_le9 (J : {J : Subgroup (G ⧸ P) // Hbar ≤ J}) :
        Fintype.card {K : Subgroup G // H ≤ K ∧ K ⊓ P = ⊥ ∧ K.map π = J.val} ≤ 9 := by
      have h := hfibJ J; rw [hCH9] at h
      have hpos : 0 < Nat.card (P ⊓ Subgroup.centralizer (J.val.comap π : Set G) : Subgroup G) := Nat.card_pos
      nlinarith
    have hfib_le1_of_leC (J : {J : Subgroup (G ⧸ P) // Hbar ≤ J}) (hJC : J.val ≤ Cbar) :
        Fintype.card {K : Subgroup G // H ≤ K ∧ K ⊓ P = ⊥ ∧ K.map π = J.val} ≤ 1 := by
      have h := hfibJ J; rw [hCH9] at h
      have hEC : J.val.comap π ≤ C := hCbar_comap ▸ Subgroup.comap_mono hJC
      have hPCE : P ≤ Subgroup.centralizer (J.val.comap π : Set G) := fun p hp e he => (hEC he p hp).symm
      rw [inf_eq_left.mpr hPCE, hP9] at h; omega
    rcases hCbar_opts with hC1 | hC2 | hC4
    · -- Cbar = ⊤ => every J ≤ Cbar gives ≤ 1 => total ≤ 5 ≤ 29!
      have htop := Subgroup.index_eq_one.mp hC1
      calc (∑ J : {J : Subgroup (G ⧸ P) // Hbar ≤ J}, Fintype.card {K : Subgroup G // H ≤ K ∧ K ⊓ P = ⊥ ∧ K.map π = J.val})
          ≤ ∑ _J : {J : Subgroup (G ⧸ P) // Hbar ≤ J}, 1 := Finset.sum_le_sum fun J _ =>
              hfib_le1_of_leC J (htop ▸ le_top)
        _ = Nat.card {J : Subgroup (G ⧸ P) // Hbar ≤ J} := by
              rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, ← Nat.card_eq_fintype_card]
        _ ≤ 29 := by omega
    · -- Cbar.index = 2 => |[Hbar, Cbar]| = 2 (≤ 1 each), #{J ≰ Cbar} ≤ 3 (≤ 9 each) => ≤ 2 + 27 = 29!
      let S1 := Finset.univ.filter (fun J : {J : Subgroup (G ⧸ P) // Hbar ≤ J} => J.val ≤ Cbar)
      let S2 := Finset.univ.filter (fun J : {J : Subgroup (G ⧸ P) // Hbar ≤ J} => ¬ J.val ≤ Cbar)
      have hdisj : Disjoint S1 S2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
      have hunion : S1 ∪ S2 = Finset.univ := finset_filter_union_not Finset.univ _
      rw [← hunion, Finset.sum_union hdisj]
      have hHrel2 : (Hbar.subgroupOf Cbar).index = 2 := by
        have hm := Subgroup.relIndex_mul_index hHCbar; rw [hC2, hHbar4] at hm; change (Hbar.subgroupOf Cbar).index * 2 = 4 at hm; omega
      let : Fintype {U : Subgroup Cbar // Hbar.subgroupOf Cbar ≤ U} := Fintype.ofFinite _
      have hs1 : (∑ J ∈ S1, Fintype.card {K : Subgroup G // H ≤ K ∧ K ⊓ P = ⊥ ∧ K.map π = J.val}) ≤ 2 := by
        calc (∑ J ∈ S1, Fintype.card {K : Subgroup G // H ≤ K ∧ K ⊓ P = ⊥ ∧ K.map π = J.val}) ≤ ∑ _J ∈ S1, 1 := Finset.sum_le_sum fun J hJ =>
                hfib_le1_of_leC J (Finset.mem_filter.mp hJ).2
          _ = S1.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
          _ = 2 := by
                let e1' : {J : {J : Subgroup (G ⧸ P) // Hbar ≤ J} // J.val ≤ Cbar} ≃
                    {J : Subgroup (G ⧸ P) // Hbar ≤ J ∧ J ≤ Cbar} :=
                  { toFun := fun x => ⟨x.val.val, x.val.property, x.property⟩
                    invFun := fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩
                    left_inv := fun _ => rfl, right_inv := fun _ => rfl }
                rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr e1',
                  Nat.card_congr (intervalSubgroupOfEquiv Cbar Hbar hHCbar)]
                exact card_interval_prime (Hbar.subgroupOf Cbar) Nat.prime_two hHrel2
      have hs2 : (∑ J ∈ S2, Fintype.card {K : Subgroup G // H ≤ K ∧ K ⊓ P = ⊥ ∧ K.map π = J.val}) ≤ 27 := by
        calc (∑ J ∈ S2, Fintype.card {K : Subgroup G // H ≤ K ∧ K ⊓ P = ⊥ ∧ K.map π = J.val}) ≤ ∑ _J ∈ S2, 9 := Finset.sum_le_sum fun J _ => hfib_le9 J
          _ = S2.card * 9 := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ 3 * 9 := by
                apply Nat.mul_le_mul_right
                let e2' : {J : {J : Subgroup (G ⧸ P) // Hbar ≤ J} // ¬ J.val ≤ Cbar} ≃
                    {J : Subgroup (G ⧸ P) // Hbar ≤ J ∧ ¬ J ≤ Cbar} :=
                  { toFun := fun x => ⟨x.val.val, x.val.property, x.property⟩
                    invFun := fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩
                    left_inv := fun _ => rfl, right_inv := fun _ => rfl }
                rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr e2']
                exact (card_out_of_index_two_le_sum Cbar Hbar hC2 hHCbar).trans
                  (sum_index_interval_2 (Hbar.subgroupOf Cbar) hHrel2)
          _ = 27 := by norm_num
      omega
    · -- Cbar.index = 4 => Cbar = Hbar!
      -- Partition J ∈ [Hbar, G/P] by J.index ∈ {1, 2, 4}:
      --   J.index = 4 (J = Hbar, 1): ≤ 1
      --   J.index = 1 (J = ⊤, 1): ≤ 9
      --   J.index = 2 (≤ 3 subgroups): at most ONE acts by pure inversion `x ↦ x⁻¹` on P (giving ≤ 9);
      --     every OTHER index-2 subgroup has some g with g*p*g⁻¹ ≠ p⁻¹, so p * (g*p*g⁻¹) ≠ 1 is fixed by J,
      --     giving |P ⊓ C_G(J.comap π)| ≥ 3, hence fiber ≤ 9/3 = 3!
      --   Total ≤ 1 + 9 + (9 + 3 + 3) = 25 ≤ 29!
      have hCbar_eq : Cbar = Hbar := subgroup_eq_of_le_of_index_eq hHCbar (hC4.trans hHbar4.symm)
      let S1 := Finset.univ.filter (fun J : {J : Subgroup (G ⧸ P) // Hbar ≤ J} => J.val.index = 1)
      let S2 := Finset.univ.filter (fun J : {J : Subgroup (G ⧸ P) // Hbar ≤ J} => J.val.index = 2)
      let S4 := Finset.univ.filter (fun J : {J : Subgroup (G ⧸ P) // Hbar ≤ J} => J.val.index = 4)
      have hopts (J : {J : Subgroup (G ⧸ P) // Hbar ≤ J}) :
          J.val.index = 1 ∨ J.val.index = 2 ∨ J.val.index = 4 := by
        obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
          (show J.val.index ∣ 2 ^ 2 from by rw [show (2 : ℕ) ^ 2 = 4 by norm_num, ← hHbar4]; exact Subgroup.index_dvd_of_le J.property)
        interval_cases k <;> norm_num at hk <;> simp [hk]
      have hunion : S1 ∪ S2 ∪ S4 = Finset.univ := by
        ext J; simp only [S1, S2, S4, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        rcases hopts J with h | h | h <;> simp [h]
      have d1 : Disjoint S1 S2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
      have d2 : Disjoint (S1 ∪ S2) S4 := by
        rw [Finset.disjoint_left]; intro J hJ hJ4
        simp only [S1, S2, S4, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hJ hJ4; omega
      rw [← hunion, Finset.sum_union d2, Finset.sum_union d1]
      have hs1 : (∑ J ∈ S1, Fintype.card {K : Subgroup G // H ≤ K ∧ K ⊓ P = ⊥ ∧ K.map π = J.val}) ≤ 9 := by
        have hc1 : S1.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => Subtype.ext (
          (Subgroup.index_eq_one.mp (Finset.mem_filter.mp ha).2).trans
            (Subgroup.index_eq_one.mp (Finset.mem_filter.mp hb).2).symm)
        calc (∑ J ∈ S1, Fintype.card {K : Subgroup G // H ≤ K ∧ K ⊓ P = ⊥ ∧ K.map π = J.val}) ≤ ∑ _J ∈ S1, 9 := Finset.sum_le_sum fun J _ => hfib_le9 J
          _ ≤ 9 := by rw [Finset.sum_const, smul_eq_mul]; omega
      have hs4 : (∑ J ∈ S4, Fintype.card {K : Subgroup G // H ≤ K ∧ K ⊓ P = ⊥ ∧ K.map π = J.val}) ≤ 1 := by
        have hc4 : S4.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => Subtype.ext (
          (subgroup_eq_of_le_of_index_eq a.property ((Finset.mem_filter.mp ha).2.trans hHbar4.symm)).trans
            (subgroup_eq_of_le_of_index_eq b.property ((Finset.mem_filter.mp hb).2.trans hHbar4.symm)).symm)
        calc (∑ J ∈ S4, Fintype.card {K : Subgroup G // H ≤ K ∧ K ⊓ P = ⊥ ∧ K.map π = J.val}) ≤ ∑ _J ∈ S4, 1 := Finset.sum_le_sum fun J hJ => by
                have hJeq : J.val = Hbar := subgroup_eq_of_le_of_index_eq J.property ((Finset.mem_filter.mp hJ).2.trans hHbar4.symm)
                exact hfib_le1_of_leC J (by rw [hJeq]; exact hHCbar)
          _ ≤ 1 := by rw [Finset.sum_const, smul_eq_mul]; omega
      -- Bound S2: split into S2inv (elements acting as pure inversion on P) and S2other!
      have hS2_card : S2.card ≤ 3 := by
        let e2' : {J : {J : Subgroup (G ⧸ P) // Hbar ≤ J} // J.val.index = 2} ≃
            {J : Subgroup (G ⧸ P) // Hbar ≤ J ∧ J.index = 2} :=
          { toFun := fun x => ⟨x.val.val, x.val.property, x.property⟩
            invFun := fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr e2']
        exact (card_interval_p2 Hbar Nat.prime_two (by rw [hHbar4]; norm_num)).1
      let isInv (J : {J : Subgroup (G ⧸ P) // Hbar ≤ J}) : Prop :=
        ∀ g ∈ J.val.comap π, g ∉ C → ∀ p ∈ P, g * p * g⁻¹ = p⁻¹
      let S2inv := S2.filter isInv
      let S2oth := S2.filter (fun J => ¬ isInv J)
      have hS2_disj : Disjoint S2inv S2oth := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
      have hS2_union : S2inv ∪ S2oth = S2 := finset_filter_union_not S2 _
      have hS2inv_le1 : S2inv.card ≤ 1 := Finset.card_le_one.mpr fun J₁ h1 J₂ h2 => by
        -- If J₁, J₂ ∈ S2inv and J₁ ≠ J₂, pick g₁ ∈ E₁ \ C and g₂ ∈ E₂ \ C.
        -- Both act as p ↦ p⁻¹ on P, so g₁ * g₂ ∈ C! Since C = Cbar.comap π = Hbar.comap π ≤ E₁ ⊓ E₂,
        -- g₂ = g₁⁻¹ * (g₁ * g₂) ∈ E₁, so E₂ ≤ E₁, hence J₂ = J₁!
        have hJ1_idx := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
        have hJ2_idx := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
        have hJ1_inv := (Finset.mem_filter.mp h1).2
        have hJ2_inv := (Finset.mem_filter.mp h2).2
        have hC_eq_H : C = Hbar.comap π := by rw [← hCbar_comap, hCbar_eq]
        have hC_le1 : C ≤ J₁.val.comap π := hC_eq_H ▸ Subgroup.comap_mono J₁.property
        have hC_le2 : C ≤ J₂.val.comap π := hC_eq_H ▸ Subgroup.comap_mono J₂.property
        have hex1 : ∃ g₁ ∈ J₁.val.comap π, g₁ ∉ C := by
          by_contra h; push Not at h
          have hle : J₁.val ≤ Cbar := fun q hq => by
            obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective P q
            have : g ∈ C := h g hq
            rw [← hCbar_comap] at this; exact this
          have := Subgroup.index_dvd_of_le (hCbar_eq ▸ hle)
          rw [hHbar4, hJ1_idx] at this; revert this; decide
        obtain ⟨g₁, hg1E, hg1C⟩ := hex1
        have hE2_le_E1 : J₂.val.comap π ≤ J₁.val.comap π := by
          intro g₂ hg2E
          by_cases hg2C : g₂ ∈ C
          · exact hC_le1 hg2C
          · have hprodC : g₁ * g₂ ∈ C := by
              intro p hp
              have h1p : g₁ * (g₂ * p * g₂⁻¹) * g₁⁻¹ = p := by
                rw [hJ2_inv g₂ hg2E hg2C p hp, hJ1_inv g₁ hg1E hg1C p⁻¹ (P.inv_mem hp), inv_inv]
              have h2p : (g₁ * g₂) * p * (g₁ * g₂)⁻¹ = p := by simpa [mul_assoc] using h1p
              have := congrArg (· * (g₁ * g₂)) h2p; simpa [mul_assoc] using this.symm
            have heq : g₂ = g₁⁻¹ * (g₁ * g₂) := by group
            rw [heq]; exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hg1E) (hC_le1 hprodC)
        have hJ2_le_J1 : J₂.val ≤ J₁.val := by
          have h1 := Subgroup.map_mono (f := π) hE2_le_E1
          rwa [Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective P),
            Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective P)] at h1
        exact Subtype.ext (subgroup_eq_of_le_of_index_eq hJ2_le_J1 (hJ1_idx.trans hJ2_idx.symm))
      have hS2oth_fib (J : {J : Subgroup (G ⧸ P) // Hbar ≤ J}) (hJ : J ∈ S2oth) :
          Fintype.card {K : Subgroup G // H ≤ K ∧ K ⊓ P = ⊥ ∧ K.map π = J.val} ≤ 3 := by
        have hJ2 : J.val.index = 2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hJ).1).2
        have hnotinv : ¬ isInv J := (Finset.mem_filter.mp hJ).2
        unfold isInv at hnotinv; push Not at hnotinv
        obtain ⟨g, hgE, hgC, p, hpP, hgp_ne⟩ := hnotinv
        -- Note g^2 ∈ C (since [J : Cbar] = [J : Hbar] = 2!)
        have hg2C : g ^ 2 ∈ C := by
          have hrel : (Hbar.subgroupOf J.val).index = 2 := by
            have hm := Subgroup.relIndex_mul_index J.property; rw [hJ2, hHbar4] at hm; change (Hbar.subgroupOf J.val).index * 2 = 4 at hm; omega
          have hHnormJ : (Hbar.subgroupOf J.val).Normal := normal_of_index_two _ hrel
          have hq2 : (⟨π g, hgE⟩ : J.val) ^ 2 ∈ Hbar.subgroupOf J.val := by
            let : Fintype (J.val ⧸ Hbar.subgroupOf J.val) := Fintype.ofFinite _
            have h1 : ((⟨π g, hgE⟩ : J.val) : J.val ⧸ Hbar.subgroupOf J.val) ^ 2 = 1 := by
              rw [← hrel]; change _ ^ Nat.card (J.val ⧸ Hbar.subgroupOf J.val) = 1
              rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one
            change (QuotientGroup.mk' (Hbar.subgroupOf J.val) ⟨π g, hgE⟩) ^ 2 = 1 at h1
            rw [← map_pow] at h1
            exact (QuotientGroup.eq_one_iff _).mp h1
          have hmem : π (g ^ 2) ∈ Cbar := by rw [hCbar_eq, map_pow]; exact hq2
          exact hCbar_comap ▸ hmem
        -- y := p * (g * p * g⁻¹) is in P, ≠ 1, and commutes with g (and with C!), hence commutes with ALL of J.comap π!
        let y : G := p * (g * p * g⁻¹)
        have hyP : y ∈ P := P.mul_mem hpP (hPnorm.conj_mem p hpP g)
        have hy_ne1 : y ≠ 1 := fun h1 => hgp_ne (eq_inv_of_mul_eq_one_right h1)
        have hgy : g * y * g⁻¹ = y := by
          have hg2_comm : g ^ 2 * p * (g ^ 2)⁻¹ = p := by
            rw [← hg2C p hpP]; group
          have hconj2 : g * (g * p * g⁻¹) * g⁻¹ = p := by
            simpa [pow_two, mul_assoc] using hg2_comm
          have hcommP : (g * p * g⁻¹) * p = p * (g * p * g⁻¹) :=
            congrArg Subtype.val (isMulCommutative_iff.mp (inferInstance : IsMulCommutative P)
              ⟨g * p * g⁻¹, hPnorm.conj_mem p hpP g⟩ ⟨p, hpP⟩)
          calc g * (p * (g * p * g⁻¹)) * g⁻¹
              = (g * p * g⁻¹) * (g * (g * p * g⁻¹) * g⁻¹) := by group
            _ = (g * p * g⁻¹) * p := by rw [hconj2]
            _ = p * (g * p * g⁻¹) := hcommP
        -- Show E = J.val.comap π = C ⊔ zpowers g (since [E : C] = 2 and g ∈ E \ C!)
        have hE_eq : J.val.comap π = C ⊔ Subgroup.zpowers g := by
          have hC_eq_H : C = Hbar.comap π := by rw [← hCbar_comap, hCbar_eq]
          have hCleE : C ≤ J.val.comap π := hC_eq_H ▸ Subgroup.comap_mono J.property
          have hle : C ⊔ Subgroup.zpowers g ≤ J.val.comap π := sup_le hCleE (Subgroup.zpowers_le.mpr hgE)
          have hCrelE : C.relIndex (J.val.comap π) = 2 := by
            have hm := Subgroup.relIndex_mul_index hCleE
            have hCidx : C.index = 4 := by
              rw [← hCbar_comap, Subgroup.index_comap_of_surjective Cbar (QuotientGroup.mk'_surjective P), hC4]
            have hEidx : (J.val.comap π).index = 2 := by
              rw [Subgroup.index_comap_of_surjective J.val (QuotientGroup.mk'_surjective P), hJ2]
            rw [hCidx, hEidx] at hm; omega
          have hne : C ⊔ Subgroup.zpowers g ≠ C := fun h =>
            hgC (h ▸ (le_sup_right : Subgroup.zpowers g ≤ C ⊔ Subgroup.zpowers g) (Subgroup.mem_zpowers g))
          have hm := Subgroup.relIndex_mul_relIndex C (C ⊔ Subgroup.zpowers g) (J.val.comap π) le_sup_left hle
          rw [hCrelE] at hm
          have hd : (C ⊔ Subgroup.zpowers g).relIndex (J.val.comap π) ∣ 2 := ⟨C.relIndex (C ⊔ Subgroup.zpowers g), by linarith⟩
          rcases Nat.prime_two.eq_one_or_self_of_dvd _ hd with h1 | h2
          · exact (le_antisymm hle (Subgroup.relIndex_eq_one.mp h1)).symm
          · exfalso
            rw [h2] at hm
            have h1 : C.relIndex (C ⊔ Subgroup.zpowers g) = 1 := by omega
            exact hne (le_antisymm (Subgroup.relIndex_eq_one.mp h1) le_sup_left)
        have hyCE : y ∈ P ⊓ Subgroup.centralizer (J.val.comap π : Set G) := by
          refine ⟨hyP, ?_⟩
          rw [hE_eq]
          have hle_cent : C ⊔ Subgroup.zpowers g ≤ Subgroup.centralizer ({y} : Set G) := by
            refine sup_le ?_ ?_
            · intro c hc z hz; rw [Set.mem_singleton_iff.mp hz]; exact hc y hyP
            · rw [Subgroup.zpowers_le]; intro z hz; rw [Set.mem_singleton_iff.mp hz]
              have := congrArg (· * g) hgy; simpa [mul_assoc] using this.symm
          intro e he; exact (hle_cent he y rfl).symm
        have hCE_ge3 : 3 ≤ Nat.card (P ⊓ Subgroup.centralizer (J.val.comap π : Set G) : Subgroup G) := by
          have hd : Nat.card (P ⊓ Subgroup.centralizer (J.val.comap π : Set G) : Subgroup G) ∣ 9 :=
            hP9 ▸ Subgroup.card_dvd_of_le inf_le_left
          have hne1 : Nat.card (P ⊓ Subgroup.centralizer (J.val.comap π : Set G) : Subgroup G) ≠ 1 := fun h1 =>
            hy_ne1 (Subgroup.mem_bot.mp ((Subgroup.card_eq_one.mp h1) ▸ hyCE))
          obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow h3).mp
            (show Nat.card (P ⊓ Subgroup.centralizer (J.val.comap π : Set G) : Subgroup G) ∣ 3 ^ 2 from by rw [show (3 : ℕ) ^ 2 = 9 by norm_num]; exact hd)
          interval_cases k
          · exfalso; exact hne1 (by simpa using hk)
          · rw [hk]; norm_num
          · rw [hk]; norm_num
        have h := hfibJ J; rw [hCH9] at h; nlinarith
      have hs2 : (∑ J ∈ S2, Fintype.card {K : Subgroup G // H ≤ K ∧ K ⊓ P = ⊥ ∧ K.map π = J.val}) ≤ 15 := by
        rw [← hS2_union, Finset.sum_union hS2_disj]
        have hcard_eq : S2inv.card + S2oth.card = S2.card := by
          rw [← Finset.card_union_of_disjoint hS2_disj, hS2_union]
        have sI : (∑ J ∈ S2inv, Fintype.card {K : Subgroup G // H ≤ K ∧ K ⊓ P = ⊥ ∧ K.map π = J.val}) ≤ S2inv.card * 9 := by
          calc (∑ J ∈ S2inv, Fintype.card {K : Subgroup G // H ≤ K ∧ K ⊓ P = ⊥ ∧ K.map π = J.val}) ≤ ∑ _J ∈ S2inv, 9 := Finset.sum_le_sum fun J _ => hfib_le9 J
            _ = S2inv.card * 9 := by rw [Finset.sum_const, smul_eq_mul]
        have sO : (∑ J ∈ S2oth, Fintype.card {K : Subgroup G // H ≤ K ∧ K ⊓ P = ⊥ ∧ K.map π = J.val}) ≤ S2oth.card * 3 := by
          calc (∑ J ∈ S2oth, Fintype.card {K : Subgroup G // H ≤ K ∧ K ⊓ P = ⊥ ∧ K.map π = J.val}) ≤ ∑ _J ∈ S2oth, 3 := Finset.sum_le_sum hS2oth_fib
            _ = S2oth.card * 3 := by rw [Finset.sum_const, smul_eq_mul]
        omega
      omega
  · -- Case A: ¬ H ≤ C => |P ⊓ C_G(H)| < 9, so ≤ 3!
    -- J = Hbar gives ≤ 1; remaining ≤ 4 give ≤ 3 each => ≤ 13 ≤ 29!
    have hCH_le3 : Nat.card (P ⊓ Subgroup.centralizer (H : Set G) : Subgroup G) ≤ 3 := by
      have hd : Nat.card (P ⊓ Subgroup.centralizer (H : Set G) : Subgroup G) ∣ 9 :=
        hP9 ▸ Subgroup.card_dvd_of_le inf_le_left
      have hne9 : Nat.card (P ⊓ Subgroup.centralizer (H : Set G) : Subgroup G) ≠ 9 := fun h9 => by
        have hPeq : P ⊓ Subgroup.centralizer (H : Set G) = P :=
          Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [h9, hP9])
        exact hHC (fun h hh p hp => ((hPeq ▸ hp).2 h hh).symm)
      obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow h3).mp
        (show Nat.card (P ⊓ Subgroup.centralizer (H : Set G) : Subgroup G) ∣ 3 ^ 2 from by rw [show (3 : ℕ) ^ 2 = 9 by norm_num]; exact hd)
      interval_cases k
      · rw [hk]; norm_num
      · rw [hk]; norm_num
      · exfalso; exact hne9 (by simpa using hk)
    have hsplit0 : (Finset.univ : Finset {J : Subgroup (G ⧸ P) // Hbar ≤ J}) =
        insert H0 (Finset.univ.erase H0) := (Finset.insert_erase (Finset.mem_univ H0)).symm
    rw [hsplit0, Finset.sum_insert (Finset.notMem_erase H0 _)]
    have hrest : (∑ J ∈ Finset.univ.erase H0, Fintype.card {K : Subgroup G // H ≤ K ∧ K ⊓ P = ⊥ ∧ K.map π = J.val}) ≤ 12 := by
      calc (∑ J ∈ Finset.univ.erase H0, Fintype.card {K : Subgroup G // H ≤ K ∧ K ⊓ P = ⊥ ∧ K.map π = J.val}) ≤ ∑ _J ∈ Finset.univ.erase H0, 3 :=
            Finset.sum_le_sum fun J _ => by
              have h := hfibJ J
              have hpos : 0 < Nat.card (P ⊓ Subgroup.centralizer (J.val.comap π : Set G) : Subgroup G) := Nat.card_pos
              nlinarith
        _ = (Finset.univ.erase H0).card * 3 := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ 12 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ H0), Finset.card_univ, ← Nat.card_eq_fintype_card]
              omega
    omega

private lemma case_36_min_trans_n3_4 {G : Type} [Group G] [Finite G] [Group.IsSolvable G]
    (H : Subgroup G) (hG72 : Nat.card G = 72) (hH : H.index = 36) (hH2 : Nat.card H = 2)
    (h4 : Nat.card (Sylow 3 G) = 4) :
    Nat.card {K : Subgroup G // H ≤ K} ≤ 78 := by
  classical
  have h3 : Nat.Prime 3 := by decide
  let : Fact (Nat.Prime 3) := ⟨h3⟩
  obtain ⟨Z, hZnorm, hZ3, hn3bar⟩ := order72_n3_4_normal_order3 hG72 h4
  have hHZ : H ⊓ Z = ⊥ := by
    have d1 : Nat.card (H ⊓ Z : Subgroup G) ∣ 2 := hH2 ▸ Subgroup.card_dvd_of_le inf_le_left
    have d2 : Nat.card (H ⊓ Z : Subgroup G) ∣ 3 := hZ3 ▸ Subgroup.card_dvd_of_le inf_le_right
    exact Subgroup.card_eq_one.mp (Nat.dvd_one.mp (Nat.dvd_gcd d1 d2))
  let π := QuotientGroup.mk' Z
  let Hbar := H.map π
  have hGZ24 : Nat.card (G ⧸ Z) = 24 := by have := Z.card_mul_index; rw [hZ3, hG72] at this; change Z.index = 24; omega
  have hHbar12 : Hbar.index = 12 := by have := map_index_mul_card_of_disj Z H hHZ; rw [hZ3, hH] at this; dsimp only [Hbar, π] at this ⊢; omega
  have hHbar2 : Nat.card Hbar = 2 := by have := Hbar.card_mul_index; rw [hHbar12, hGZ24] at this; omega
  have hHbar_card : Nat.card {J : Subgroup (G ⧸ Z) // Hbar ≤ J} ≤ 16 := card_interval_12_le Hbar hHbar12
  let C := Subgroup.centralizer (Z : Set G)
  obtain ⟨hCnorm, hCdvd⟩ := centralizer_normal_and_index_dvd_pred Z h3 hZ3
  have hC2 : C.index ≤ 2 := Nat.le_of_dvd (by decide) hCdvd
  let : Fintype {J : Subgroup (G ⧸ Z) // Hbar ≤ J} := Fintype.ofFinite _
  rw [card_interval_by_quotient Z H]
  have hfac_le1 (J : {J : Subgroup (G ⧸ Z) // Hbar ≤ J}) : (Hbar.relIndex J.val).factorization 3 ≤ 1 := by
    have hd : Hbar.relIndex J.val ∣ 12 := hHbar12 ▸ ⟨J.val.index, (Subgroup.relIndex_mul_index J.property).symm⟩
    have hle := (Nat.factorization_le_iff_dvd Subgroup.index_ne_zero_of_finite (by decide : 12 ≠ 0)).mpr hd 3
    have h12 : (12 : ℕ).factorization 3 = 1 :=
      nat_factorization_eq h3 (by decide) (by decide) (by decide)
    change (Hbar.relIndex J.val).factorization 3 ≤ _ at hle; omega
  by_cases htriv : C = ⊤ ∨ ¬ H ≤ C
  · -- Every J ∈ [Hbar, G/Z] (≤ 16) has fiber ≤ 1 + 1 * 3 = 4 => ≤ 64 ≤ 78!
    calc (∑ J : {J : Subgroup (G ⧸ Z) // Hbar ≤ J}, _)
        ≤ ∑ _J : {J : Subgroup (G ⧸ Z) // Hbar ≤ J}, 4 := Finset.sum_le_sum fun J _ => by
            obtain ⟨hf1, hf2⟩ := prime_order_normal_layer_fiber_bound Z h3 hZ3 H hHZ J.val J.property
            have hc : J.val.comap π ≤ C ∨ ¬ H ≤ C := by
              rcases htriv with htop | hnot
              · exact Or.inl (htop ▸ le_top)
              · exact Or.inr hnot
            rw [if_pos hc, one_mul] at hf2
            have hpow : 3 ^ (Hbar.relIndex J.val).factorization 3 ≤ 3 := by
              calc 3 ^ _ ≤ 3 ^ 1 := Nat.pow_le_pow_right (by decide) (hfac_le1 J)
                _ = 3 := pow_one 3
            dsimp only [Hbar, π] at hf1 hf2 hpow ⊢; omega
      _ = Nat.card {J : Subgroup (G ⧸ Z) // Hbar ≤ J} * 4 := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
      _ ≤ 78 := by omega
  · push Not at htriv
    have hCeq2 : C.index = 2 := by
      have hne1 : C.index ≠ 1 := fun h => htriv.1 (Subgroup.index_eq_one.mp h)
      have hpos : 0 < C.index := Nat.pos_of_ne_zero C.index_ne_zero_of_finite
      omega
    let Cbar := C.map π
    have hZleC : Z ≤ C := le_centralizer_of_prime_card Z h3 hZ3
    have hCbar_comap : Cbar.comap π = C := by
      rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr hZleC]
    have : Cbar.Normal := Subgroup.Normal.map hCnorm π (QuotientGroup.mk'_surjective Z)
    have hCbar_idx : Cbar.index = 2 := by
      rw [← Subgroup.index_comap_of_surjective Cbar (QuotientGroup.mk'_surjective Z), hCbar_comap, hCeq2]
    have hCbar12 : Nat.card Cbar = 12 := by have := Cbar.card_mul_index; rw [hCbar_idx, hGZ24] at this; omega
    have hHCbar : Hbar ≤ Cbar := Subgroup.map_mono htriv.2
    -- All 4 Sylow 3-subgroups of G/Z lie in Cbar (index 2 => order 3 is odd => inside Cbar), so n_3(Cbar) = 4!
    have hn3_Cbar : Nat.card (Sylow 3 Cbar) = 4 := by
      have hSyl_le (P : Sylow 3 (G ⧸ Z)) : (P : Subgroup (G ⧸ Z)) ≤ Cbar := fun x hx => by
        have hord : orderOf x ∣ 3 := by
          have hP3 : Nat.card (P : Subgroup (G ⧸ Z)) = 3 := by
            rw [P.card_eq_multiplicity, hGZ24,
              nat_factorization_eq (k := 1) h3 (by decide) (by decide) (by decide), pow_one]
          have h := Subgroup.orderOf_dvd_natCard (P : Subgroup (G ⧸ Z)) hx
          rwa [hP3] at h
        have hx3 : x ^ 3 = 1 := orderOf_dvd_iff_pow_eq_one.mp hord
        have hq3 : (x : (G ⧸ Z) ⧸ Cbar) ^ 3 = 1 := by
          change (QuotientGroup.mk' Cbar x) ^ 3 = 1; rw [← map_pow, hx3, map_one]
        have hq2 : (x : (G ⧸ Z) ⧸ Cbar) ^ 2 = 1 := by
          let : Fintype ((G ⧸ Z) ⧸ Cbar) := Fintype.ofFinite _
          rw [← hCbar_idx]; change _ ^ Nat.card ((G ⧸ Z) ⧸ Cbar) = 1
          rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one
        have hq1 : (x : (G ⧸ Z) ⧸ Cbar) = 1 := by
          have hm : (x : (G ⧸ Z) ⧸ Cbar) ^ 2 * (x : (G ⧸ Z) ⧸ Cbar) = 1 := by simpa [pow_succ] using hq3
          rwa [hq2, one_mul] at hm
        exact (QuotientGroup.eq_one_iff x).mp hq1
      have hfac3C : (Nat.card Cbar).factorization 3 = 1 := by
        rw [hCbar12]; exact nat_factorization_eq h3 (by decide) (by decide) (by decide)
      let g : Sylow 3 (G ⧸ Z) → Sylow 3 Cbar := fun P =>
        Sylow.ofCard ((P : Subgroup (G ⧸ Z)).subgroupOf Cbar) (by
          rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe (hSyl_le P)).toEquiv,
            P.card_eq_multiplicity, hGZ24, hfac3C,
            nat_factorization_eq (k := 1) h3 (by decide) (by decide) (by decide)])
      have hg : Function.Injective g := fun a b h => by
        have hsub := Subgroup.subgroupOf_inj.mp (congrArg (fun S : Sylow 3 Cbar => (S : Subgroup Cbar)) h)
        rw [inf_eq_left.mpr (hSyl_le a), inf_eq_left.mpr (hSyl_le b)] at hsub
        exact Sylow.ext hsub
      have hge : 4 ≤ Nat.card (Sylow 3 Cbar) := hn3bar ▸ Nat.card_le_card_of_injective g hg
      have hdvd : Nat.card (Sylow 3 Cbar) ∣ 4 := by
        obtain ⟨S0⟩ := (inferInstance : Nonempty (Sylow 3 Cbar))
        have h1 : Nat.card (Sylow 3 Cbar) ∣ 12 := hCbar12 ▸ (S0.card_eq_index_normalizer ▸ Subgroup.index_dvd_card _)
        have hcop : Nat.Coprime (Nat.card (Sylow 3 Cbar)) 3 :=
          (h3.coprime_iff_not_dvd.mpr (not_dvd_card_sylow 3 Cbar)).symm
        exact hcop.dvd_of_dvd_mul_right (show Nat.card (Sylow 3 Cbar) ∣ 4 * 3 from h1)
      exact le_antisymm (Nat.le_of_dvd (by decide) hdvd) hge
    obtain ⟨⟨VC, _, hVC4, _, hord2C⟩, _⟩ := card_subgroup_order12_n3_4 hCbar12 hn3_Cbar
    have hHbar_sub2 : Nat.card (Hbar.subgroupOf Cbar) = 2 := by
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hHCbar).toEquiv, hHbar2]
    obtain ⟨_, _, hJ_opts_C⟩ := hord2C (Hbar.subgroupOf Cbar) hHbar_sub2
    let V : Subgroup (G ⧸ Z) := VC.map Cbar.subtype
    have hVleC : V ≤ Cbar := fun _ ⟨x, _, hx⟩ => hx ▸ x.property
    have hV4 : Nat.card V = 4 := by
      rw [Nat.card_congr (Subgroup.equivMapOfInjective _ _ Cbar.subtype_injective).toEquiv.symm, hVC4]
    have hU_opts (U : Subgroup (G ⧸ Z)) (hHU : Hbar ≤ U) (hUC : U ≤ Cbar) :
        U = Hbar ∨ U = V ∨ U = Cbar := by
      rcases hJ_opts_C (U.subgroupOf Cbar) (Subgroup.subgroupOf_mono Cbar hHU) with hH' | hV' | hTop'
      · left; have hsub := Subgroup.subgroupOf_inj.mp hH'
        rwa [inf_eq_left.mpr hUC, inf_eq_left.mpr hHCbar] at hsub
      · right; left
        have hVsub : V.subgroupOf Cbar = VC := by
          ext ⟨x, hx⟩; simp only [V, Subgroup.mem_subgroupOf, Subgroup.mem_map, Subgroup.coe_subtype]
          exact ⟨fun ⟨⟨a, _⟩, ha, hax⟩ => by dsimp only at hax; subst hax; exact ha,
            fun hxVC => ⟨⟨x, hx⟩, hxVC, rfl⟩⟩
        have hsub := Subgroup.subgroupOf_inj.mp (hV'.trans hVsub.symm)
        rwa [inf_eq_left.mpr hUC, inf_eq_left.mpr hVleC] at hsub
      · right; right
        have hsub := Subgroup.subgroupOf_inj.mp (hTop'.trans (Subgroup.subgroupOf_self Cbar).symm)
        rwa [inf_eq_left.mpr hUC, inf_idem] at hsub
    -- Split J ∈ [Hbar, G/Z] into 4 disjoint sets: J ≤ Cbar (≤ 3, each ≤ 4 => ≤ 12),
    --   ¬ J ≤ Cbar & J ⊓ Cbar = Cbar (1, J = ⊤, ≤ 10),
    --   ¬ J ≤ Cbar & J ⊓ Cbar = V (≤ 3, |J| = 8, 3 ∤ [J:Hbar]=4 => ≤ 4 each => ≤ 12),
    --   ¬ J ≤ Cbar & J ⊓ Cbar = Hbar (≤ 6, |J| = 4, 3 ∤ [J:Hbar]=2 => ≤ 4 each => ≤ 24)!
    -- Total ≤ 12 + 10 + 12 + 24 = 58 ≤ 78!
    let S_in := Finset.univ.filter (fun J : {J : Subgroup (G ⧸ Z) // Hbar ≤ J} => J.val ≤ Cbar)
    let S_C := Finset.univ.filter (fun J : {J : Subgroup (G ⧸ Z) // Hbar ≤ J} => ¬ J.val ≤ Cbar ∧ J.val ⊓ Cbar = Cbar)
    let S_V := Finset.univ.filter (fun J : {J : Subgroup (G ⧸ Z) // Hbar ≤ J} => ¬ J.val ≤ Cbar ∧ J.val ⊓ Cbar = V)
    let S_H := Finset.univ.filter (fun J : {J : Subgroup (G ⧸ Z) // Hbar ≤ J} => ¬ J.val ≤ Cbar ∧ J.val ⊓ Cbar = Hbar)
    have hHneV : Hbar ≠ V := fun h => by rw [h, hV4] at hHbar2; omega
    have hHneC : Hbar ≠ Cbar := fun h => by rw [h, hCbar12] at hHbar2; omega
    have hVneC : V ≠ Cbar := fun h => by rw [h, hCbar12] at hV4; omega
    have hunion : S_in ∪ S_C ∪ S_V ∪ S_H = Finset.univ := by
      ext J; simp only [S_in, S_C, S_V, S_H, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      by_cases hle : J.val ≤ Cbar
      · exact Or.inl (Or.inl (Or.inl hle))
      · rcases hU_opts (J.val ⊓ Cbar) (le_inf J.property hHCbar) inf_le_right with h | h | h
        · exact Or.inr ⟨hle, h⟩
        · exact Or.inl (Or.inr ⟨hle, h⟩)
        · exact Or.inl (Or.inl (Or.inr ⟨hle, h⟩))
    have d1 : Disjoint S_in S_C := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2.1 h1
    have d2 : Disjoint (S_in ∪ S_C) S_V := by
      rw [Finset.disjoint_left]; intro J hJ hJV
      simp only [S_in, S_C, S_V, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hJ hJV
      rcases hJ with h | ⟨_, hC'⟩; exact hJV.1 h; exact hVneC (hJV.2.symm.trans hC')
    have d3 : Disjoint (S_in ∪ S_C ∪ S_V) S_H := by
      rw [Finset.disjoint_left]; intro J hJ hJH
      simp only [S_in, S_C, S_V, S_H, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hJ hJH
      rcases hJ with (h | ⟨_, hC'⟩) | ⟨_, hV'⟩
      · exact hJH.1 h
      · exact hHneC (hJH.2.symm.trans hC')
      · exact hHneV (hJH.2.symm.trans hV')
    rw [← hunion, Finset.sum_union d3, Finset.sum_union d2, Finset.sum_union d1]
    let fZ (J : {J : Subgroup (G ⧸ Z) // Hbar ≤ J}) : ℕ :=
      Nat.card {K : Subgroup G // H ≤ K ∧ K.map π = J.val ∧ Z ≤ K} +
      Nat.card {K : Subgroup G // H ≤ K ∧ K.map π = J.val ∧ ¬ Z ≤ K}
    change (∑ J ∈ S_in, fZ J) + (∑ J ∈ S_C, fZ J) + (∑ J ∈ S_V, fZ J) + (∑ J ∈ S_H, fZ J) ≤ _
    have hfib_le (J : {J : Subgroup (G ⧸ Z) // Hbar ≤ J}) :
        fZ J ≤ 1 + (if J.val ≤ Cbar then 1 else 3) * 3 ^ (Hbar.relIndex J.val).factorization 3 := by
      obtain ⟨hf1, hf2⟩ := prime_order_normal_layer_fiber_bound Z h3 hZ3 H hHZ J.val J.property
      have hiff : J.val.comap π ≤ C ↔ J.val ≤ Cbar :=
        ⟨fun hle => by have h1 := Subgroup.map_mono (f := π) hle
                       rwa [Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective Z) J.val] at h1,
         fun hle => hCbar_comap ▸ Subgroup.comap_mono hle⟩
      have hcond : (J.val.comap π ≤ C ∨ ¬ H ≤ C) ↔ J.val ≤ Cbar := by
        simp [hiff, htriv.2]
      dsimp only [π, C] at hcond; simp only [hcond] at hf2; dsimp only [fZ, Hbar, π] at hf1 hf2 ⊢; omega
    have sIn : (∑ J ∈ S_in, fZ J) ≤ 12 := by
      have hSin_le : S_in.card ≤ 3 := by
        have hsub : S_in ⊆ {⟨Hbar, le_rfl⟩, ⟨V, by
            have h1 := (hord2C (Hbar.subgroupOf Cbar) hHbar_sub2).1
            intro x hx; exact ⟨⟨x, hHCbar hx⟩, h1 hx, rfl⟩⟩, ⟨Cbar, hHCbar⟩} := fun J hJ => by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases hU_opts J.val J.property (Finset.mem_filter.mp hJ).2 with h | h | h
          · left; exact Subtype.ext h
          · right; left; exact Subtype.ext h
          · right; right; exact Subtype.ext h
        exact (Finset.card_le_card hsub).trans (by
          refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
          exact (Finset.card_insert_le _ _).trans (by simp))
      calc (∑ J ∈ S_in, fZ J) ≤ ∑ _J ∈ S_in, 4 := Finset.sum_le_sum fun J hJ => by
              have h := hfib_le J; rw [if_pos (Finset.mem_filter.mp hJ).2, one_mul] at h
              have hpow : 3 ^ (Hbar.relIndex J.val).factorization 3 ≤ 3 := by
                calc 3 ^ _ ≤ 3 ^ 1 := Nat.pow_le_pow_right (by decide) (hfac_le1 J)
                  _ = 3 := pow_one 3
              omega
        _ ≤ 12 := by rw [Finset.sum_const, smul_eq_mul]; omega
    have sC : (∑ J ∈ S_C, fZ J) ≤ 10 := by
      have hSC_le : S_C.card ≤ 1 := by
        let e : {J : {J : Subgroup (G ⧸ Z) // Hbar ≤ J} // ¬ J.val ≤ Cbar ∧ J.val ⊓ Cbar = Cbar} →
            {K : Subgroup (G ⧸ Z) // K ⊓ Cbar = Cbar ∧ ¬ K ≤ Cbar} := fun J =>
          ⟨J.val.val, J.property.2, J.property.1⟩
        have he : Function.Injective e := fun a b h => Subtype.ext (Subtype.ext (congrArg (fun x => x.val) h))
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
        refine (Nat.card_le_card_of_injective e he).trans ?_
        have h := normal_prime_index_fiber_le_normalizer Cbar Nat.prime_two hCbar_idx Cbar le_rfl
        rwa [inf_eq_right.mpr Subgroup.le_normalizer, Subgroup.relIndex_self] at h
      calc (∑ J ∈ S_C, fZ J) ≤ ∑ _J ∈ S_C, 10 := Finset.sum_le_sum fun J _ => by
              have h := hfib_le J
              have hpow : 3 ^ (Hbar.relIndex J.val).factorization 3 ≤ 3 := by
                calc 3 ^ _ ≤ 3 ^ 1 := Nat.pow_le_pow_right (by decide) (hfac_le1 J)
                  _ = 3 := pow_one 3
              split_ifs at h <;> omega
        _ ≤ 10 := by rw [Finset.sum_const, smul_eq_mul]; omega
    have sV : (∑ J ∈ S_V, fZ J) ≤ 12 := by
      have hSV_le : S_V.card ≤ 3 := by
        let e : {J : {J : Subgroup (G ⧸ Z) // Hbar ≤ J} // ¬ J.val ≤ Cbar ∧ J.val ⊓ Cbar = V} →
            {K : Subgroup (G ⧸ Z) // K ⊓ Cbar = V ∧ ¬ K ≤ Cbar} := fun J =>
          ⟨J.val.val, J.property.2, J.property.1⟩
        have he : Function.Injective e := fun a b h => Subtype.ext (Subtype.ext (congrArg (fun x => x.val) h))
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
        refine (Nat.card_le_card_of_injective e he).trans ?_
        have h := normal_prime_index_fiber_le_normalizer Cbar Nat.prime_two hCbar_idx V hVleC
        have hm := Subgroup.relIndex_mul_relIndex V (Subgroup.normalizer (V : Set (G ⧸ Z)) ⊓ Cbar) Cbar
          (le_inf Subgroup.le_normalizer hVleC) inf_le_right
        have hVrel3 : V.relIndex Cbar = 3 := by
          have hm2 := (V.subgroupOf Cbar).card_mul_index
          rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hVleC).toEquiv, hV4, hCbar12] at hm2
          change 4 * V.relIndex Cbar = 12 at hm2; omega
        have hpos : 0 < (Subgroup.normalizer (V : Set (G ⧸ Z)) ⊓ Cbar).relIndex Cbar :=
          Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
        rw [hVrel3] at hm; nlinarith
      calc (∑ J ∈ S_V, fZ J) ≤ ∑ _J ∈ S_V, 4 := Finset.sum_le_sum fun J hJ => by
              have hJprop := (Finset.mem_filter.mp hJ).2
              have hrel2 := (le_normalizer_and_relIndex_of_inf_eq Cbar Nat.prime_two hCbar_idx hJprop.2 hJprop.1).2
              have hJ8 : Nat.card J.val = 8 := by
                have hm := (V.subgroupOf J.val).card_mul_index
                have hVleJ : V ≤ J.val := hJprop.2.symm.trans_le inf_le_left
                rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hVleJ).toEquiv, hV4] at hm
                change 4 * V.relIndex J.val = Nat.card J.val at hm; omega
              have hHrel4 : Hbar.relIndex J.val = 4 := by
                have hm := (Hbar.subgroupOf J.val).card_mul_index
                rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe J.property).toEquiv, hHbar2, hJ8] at hm
                change 2 * Hbar.relIndex J.val = 8 at hm; omega
              have h := hfib_le J
              have h4f : (4 : ℕ).factorization 3 = 0 :=
                nat_factorization_eq h3 (by decide) (by decide) (by decide)
              rw [hHrel4, h4f, pow_zero, mul_one] at h
              split_ifs at h <;> omega
        _ ≤ 12 := by rw [Finset.sum_const, smul_eq_mul]; omega
    have sH : (∑ J ∈ S_H, fZ J) ≤ 24 := by
      have hSH_le : S_H.card ≤ 6 := by
        let e : {J : {J : Subgroup (G ⧸ Z) // Hbar ≤ J} // ¬ J.val ≤ Cbar ∧ J.val ⊓ Cbar = Hbar} →
            {K : Subgroup (G ⧸ Z) // K ⊓ Cbar = Hbar ∧ ¬ K ≤ Cbar} := fun J =>
          ⟨J.val.val, J.property.2, J.property.1⟩
        have he : Function.Injective e := fun a b h => Subtype.ext (Subtype.ext (congrArg (fun x => x.val) h))
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
        refine (Nat.card_le_card_of_injective e he).trans ?_
        have h := normal_prime_index_fiber_le_normalizer Cbar Nat.prime_two hCbar_idx Hbar hHCbar
        have hm := Subgroup.relIndex_mul_relIndex Hbar (Subgroup.normalizer (Hbar : Set (G ⧸ Z)) ⊓ Cbar) Cbar
          (le_inf Subgroup.le_normalizer hHCbar) inf_le_right
        have hHrel6 : Hbar.relIndex Cbar = 6 := by
          have hm2 := (Hbar.subgroupOf Cbar).card_mul_index
          rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hHCbar).toEquiv, hHbar2, hCbar12] at hm2
          change 2 * Hbar.relIndex Cbar = 12 at hm2; omega
        have hpos : 0 < (Subgroup.normalizer (Hbar : Set (G ⧸ Z)) ⊓ Cbar).relIndex Cbar :=
          Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
        rw [hHrel6] at hm; nlinarith
      calc (∑ J ∈ S_H, fZ J) ≤ ∑ _J ∈ S_H, 4 := Finset.sum_le_sum fun J hJ => by
              have hJprop := (Finset.mem_filter.mp hJ).2
              have hrel2 := (le_normalizer_and_relIndex_of_inf_eq Cbar Nat.prime_two hCbar_idx hJprop.2 hJprop.1).2
              have h := hfib_le J
              have h2f : (2 : ℕ).factorization 3 = 0 :=
                nat_factorization_eq h3 (by decide) (by decide) (by decide)
              rw [hrel2, h2f, pow_zero, mul_one] at h
              split_ifs at h <;> omega
        _ ≤ 24 := by rw [Finset.sum_const, smul_eq_mul]; omega
    omega


lemma case_36_min_trans {G : Type} [Group G] [Finite G] [Group.IsSolvable G]
    (H : Subgroup G) (hG : Nat.card G ≤ 100) (hH : H.index = 36) (hnot : ¬ H.Normal) :
    Nat.card {K : Subgroup G // H ≤ K} ≤ 78 := by
  classical
  have h3 : Nat.Prime 3 := by decide
  let : Fact (Nat.Prime 3) := ⟨h3⟩
  have hH_ne1 : Nat.card H ≠ 1 := fun h1 => hnot (by rw [Subgroup.card_eq_one.mp h1]; infer_instance)
  have hH_pos : 0 < Nat.card H := Nat.card_pos
  have hmulG := H.card_mul_index; rw [hH] at hmulG
  have hH2 : Nat.card H = 2 := by omega
  have hG72 : Nat.card G = 72 := by omega
  have hn3_dvd : Nat.card (Sylow 3 G) ∣ 8 := by
    obtain ⟨Q₀⟩ := (inferInstance : Nonempty (Sylow 3 G))
    have h1 : Nat.card (Sylow 3 G) ∣ 72 := hG72 ▸ (Q₀.card_eq_index_normalizer ▸ Subgroup.index_dvd_card _)
    have hcop : Nat.Coprime (Nat.card (Sylow 3 G)) 3 :=
      (h3.coprime_iff_not_dvd.mpr (not_dvd_card_sylow 3 G)).symm
    exact (hcop.pow_right 2).dvd_of_dvd_mul_right (show Nat.card (Sylow 3 G) ∣ 8 * 3 ^ 2 from h1)
  have hn3_mod : Nat.card (Sylow 3 G) ≡ 1 [MOD 3] := card_sylow_modEq_one 3 G
  have hn3_cases : Nat.card (Sylow 3 G) = 1 ∨ Nat.card (Sylow 3 G) = 4 := by
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (show Nat.card (Sylow 3 G) ∣ 2 ^ 3 from hn3_dvd)
    interval_cases k
    · left; exact hk
    · exfalso; rw [hk] at hn3_mod; revert hn3_mod; decide
    · right; exact hk
    · exfalso; rw [hk] at hn3_mod; revert hn3_mod; decide
  rcases hn3_cases with h1 | h4
  · -- Subcase n_3 = 1: unique Sylow 3-subgroup P ⊴ G (|P| = 9, abelian!).
    let P0 : Sylow 3 G := default
    let P : Subgroup G := (P0 : Subgroup G)
    have hPnorm : P.Normal := by
      apply Subgroup.normalizer_eq_top_iff.mp
      change Subgroup.normalizer (P0 : Set G) = ⊤
      apply Subgroup.index_eq_one.mp
      rw [← P0.card_eq_index_normalizer, h1]
    have hP9 : Nat.card P = 9 := by
      rw [P0.card_eq_multiplicity, hG72, nat_factorization_eq (k := 2) h3 (by decide) (by decide) (by decide)]; norm_num
    have : IsMulCommutative P := isMulCommutative_of_card_sq_prime h3 (by rw [hP9]; norm_num)
    have hHP : H ⊓ P = ⊥ := by
      have d1 : Nat.card (H ⊓ P : Subgroup G) ∣ 2 := by
        have h := Subgroup.card_dvd_of_le (inf_le_left : H ⊓ P ≤ H); rwa [hH2] at h
      have d2 : Nat.card (H ⊓ P : Subgroup G) ∣ 9 := by
        have h := Subgroup.card_dvd_of_le (inf_le_right : H ⊓ P ≤ P); rwa [hP9] at h
      exact Subgroup.card_eq_one.mp (Nat.dvd_one.mp (Nat.dvd_gcd d1 d2))
    let π := QuotientGroup.mk' P
    let Hbar := H.map π
    have hGbar8 : Nat.card (G ⧸ P) = 8 := by
      have hm := P.card_mul_index; rw [hP9, hG72] at hm; change P.index = 8; omega
    have hHbar4 : Hbar.index = 4 := by
      have hm := map_index_mul_card_of_disj P H hHP; rw [hP9, hH] at hm; dsimp only [π, Hbar] at hm ⊢; omega
    have hHbar_card : Nat.card {J : Subgroup (G ⧸ P) // Hbar ≤ J} ≤ 5 :=
      (card_interval_p2 Hbar Nat.prime_two (by rw [hHbar4]; norm_num)).2
    -- Partition {K | H ≤ K} by |K ⊓ P| ∈ {9, 3, 1}!
    have hKP_opts (K : Subgroup G) :
        Nat.card (K ⊓ P : Subgroup G) = 9 ∨ Nat.card (K ⊓ P : Subgroup G) = 3 ∨
        Nat.card (K ⊓ P : Subgroup G) = 1 := by
      have hd : Nat.card (K ⊓ P : Subgroup G) ∣ 9 := by
        have h := Subgroup.card_dvd_of_le (inf_le_right : K ⊓ P ≤ P); rwa [hP9] at h
      obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow h3).mp
        (show Nat.card (K ⊓ P : Subgroup G) ∣ 3 ^ 2 by rw [show 3 ^ 2 = 9 by norm_num]; exact hd)
      interval_cases k <;> norm_num at hk <;> simp [hk]
    let T9 := {K : Subgroup G // H ≤ K ∧ Nat.card (K ⊓ P : Subgroup G) = 9}
    let T3 := {K : Subgroup G // H ≤ K ∧ Nat.card (K ⊓ P : Subgroup G) = 3}
    let T1 := {K : Subgroup G // H ≤ K ∧ Nat.card (K ⊓ P : Subgroup G) = 1}
    have hsplit : Nat.card {K : Subgroup G // H ≤ K} ≤ Nat.card T9 + Nat.card T3 + Nat.card T1 := by
      let f : {K : Subgroup G // H ≤ K} → T9 ⊕ T3 ⊕ T1 := fun K =>
        if h9 : Nat.card (K.val ⊓ P : Subgroup G) = 9 then Sum.inl ⟨K.val, K.property, h9⟩
        else if h3' : Nat.card (K.val ⊓ P : Subgroup G) = 3 then Sum.inr (Sum.inl ⟨K.val, K.property, h3'⟩)
        else Sum.inr (Sum.inr ⟨K.val, K.property, ((hKP_opts K.val).resolve_left h9).resolve_left h3'⟩)
      have hf : Function.Injective f := fun a b h => by
        dsimp only [f] at h
        split_ifs at h <;> try (exfalso; simp at h; done)
        · exact Subtype.ext (congrArg (fun x => x.val) (Sum.inl.inj h))
        · exact Subtype.ext (congrArg (fun x => x.val) (Sum.inl.inj (Sum.inr.inj h)))
        · exact Subtype.ext (congrArg (fun x => x.val) (Sum.inr.inj (Sum.inr.inj h)))
      have hle := Nat.card_le_card_of_injective f hf
      rw [Nat.card_sum, Nat.card_sum] at hle; omega
    -- Part 1: |T9| ≤ 5 (P ≤ K => K = (K.map π).comap π)
    have hT9 : Nat.card T9 ≤ 5 := by
      let g : T9 → {J : Subgroup (G ⧸ P) // Hbar ≤ J} := fun K => ⟨K.val.map π, Subgroup.map_mono K.property.1⟩
      have hg : Function.Injective g := fun a b h => by
        have hP_le (K : T9) : P ≤ K.val :=
          (Subgroup.eq_of_le_of_card_ge (inf_le_right : K.val ⊓ P ≤ P) (by rw [K.property.2, hP9])).symm.trans_le inf_le_left
        have h1 := congrArg (Subgroup.comap π) (congrArg Subtype.val h)
        rw [Subgroup.comap_map_eq, Subgroup.comap_map_eq, QuotientGroup.ker_mk',
          sup_eq_left.mpr (hP_le a), sup_eq_left.mpr (hP_le b)] at h1
        exact Subtype.ext h1
      exact (Nat.card_le_card_of_injective g hg).trans hHbar_card
    have hT3 : Nat.card T3 ≤ 44 := case_36_min_trans_T3 H P hG72 hH2 hP9 hHP
    have hT1 : Nat.card T1 ≤ 29 := case_36_min_trans_T1 H P hG72 hH hP9 hHP
    omega
  · exact case_36_min_trans_n3_4 H hG72 hH hH2 h4

/-- Helper for `m = 24` when there is a normal subgroup `M ⊴ G` of index `3` containing `H`. -/
lemma case_24_of_normal_index3 {G : Type} [Group G] [Finite G]
    (M H : Subgroup G) [M.Normal] (hM : M.index = 3) (hHM : H ≤ M) (hH : H.index = 24)
    (hnot : ¬ H.Normal) :
    Nat.card {K : Subgroup G // H ≤ K} ≤ 54 := by
  classical
  have h3 : Nat.Prime 3 := by decide
  have hHrel8 : H.relIndex M = 8 := by have := Subgroup.relIndex_mul_index hHM; rw [hM, hH] at this; omega
  let : Fintype {U : Subgroup G // H ≤ U ∧ U ≤ M} := Fintype.ofFinite _
  rw [normal_prime_index_interval_sum M H hHM]
  let S1 := Finset.univ.filter (fun U : {U : Subgroup G // H ≤ U ∧ U ≤ M} => U.val.relIndex M = 1)
  let S2 := Finset.univ.filter (fun U : {U : Subgroup G // H ≤ U ∧ U ≤ M} => U.val.relIndex M = 2)
  let S4 := Finset.univ.filter (fun U : {U : Subgroup G // H ≤ U ∧ U ≤ M} => U.val.relIndex M = 4)
  let S8 := Finset.univ.filter (fun U : {U : Subgroup G // H ≤ U ∧ U ≤ M} => U.val.relIndex M = 8)
  have hopts (U : {U : Subgroup G // H ≤ U ∧ U ≤ M}) :
      U.val.relIndex M = 1 ∨ U.val.relIndex M = 2 ∨ U.val.relIndex M = 4 ∨ U.val.relIndex M = 8 := by
    have hm := Subgroup.relIndex_mul_relIndex H U.val M U.property.1 U.property.2
    rw [hHrel8] at hm
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (show U.val.relIndex M ∣ 2 ^ 3 from ⟨H.relIndex U.val, by linarith⟩)
    interval_cases k <;> simp_all
  have hunion : S1 ∪ S2 ∪ S4 ∪ S8 = Finset.univ := by
    ext U; simp only [S1, S2, S4, S8, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases hopts U with h | h | h | h <;> simp [h]
  have d1 : Disjoint S1 S2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have d2 : Disjoint (S1 ∪ S2) S4 := by
    rw [Finset.disjoint_left]; intro U hU hU4
    simp only [S1, S2, S4, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hU hU4; omega
  have d3 : Disjoint (S1 ∪ S2 ∪ S4) S8 := by
    rw [Finset.disjoint_left]; intro U hU hU8
    simp only [S1, S2, S4, S8, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hU hU8; omega
  rw [← hunion, Finset.sum_union d3, Finset.sum_union d2, Finset.sum_union d1]
  let fU (U : {U : Subgroup G // H ≤ U ∧ U ≤ M}) : ℕ :=
    1 + Nat.card {K : Subgroup G // K ⊓ M = U.val ∧ ¬ K ≤ M}
  change (∑ U ∈ S1, fU U) + (∑ U ∈ S2, fU U) + (∑ U ∈ S4, fU U) + (∑ U ∈ S8, fU U) ≤ _
  have hc1 : S1.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => Subtype.ext (
    (le_antisymm a.property.2 (Subgroup.relIndex_eq_one.mp (Finset.mem_filter.mp ha).2)).trans
      (le_antisymm b.property.2 (Subgroup.relIndex_eq_one.mp (Finset.mem_filter.mp hb).2)).symm)
  have hc8 : S8.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => Subtype.ext (by
    have haH : a.val = H := by
      have hm := Subgroup.relIndex_mul_relIndex H a.val M a.property.1 a.property.2
      rw [(Finset.mem_filter.mp ha).2, hHrel8] at hm; exact le_antisymm (Subgroup.relIndex_eq_one.mp (by omega)) a.property.1
    have hbH : b.val = H := by
      have hm := Subgroup.relIndex_mul_relIndex H b.val M b.property.1 b.property.2
      rw [(Finset.mem_filter.mp hb).2, hHrel8] at hm; exact le_antisymm (Subgroup.relIndex_eq_one.mp (by omega)) b.property.1
    exact haH.trans hbH.symm)
  have hc4 : S4.card ≤ 7 := by
    let e : {U : {U : Subgroup G // H ≤ U ∧ U ≤ M} // U.val.relIndex M = 4} ≃
        {U : Subgroup M // H.subgroupOf M ≤ U ∧ U.index = 4} :=
      { toFun := fun x => ⟨x.val.val.subgroupOf M, Subgroup.subgroupOf_mono M x.val.property.1, x.property⟩
        invFun := fun x => ⟨(intervalSubgroupOfEquiv M H hHM).symm ⟨x.val, x.property.1⟩, by
          have : ((intervalSubgroupOfEquiv M H hHM).symm ⟨x.val, x.property.1⟩).val.subgroupOf M = x.val :=
            congrArg Subtype.val ((intervalSubgroupOfEquiv M H hHM).right_inv ⟨x.val, x.property.1⟩)
          change (((intervalSubgroupOfEquiv M H hHM).symm ⟨x.val, x.property.1⟩).val.subgroupOf M).index = 4
          rw [this]; exact x.property.2⟩
        left_inv := fun x => Subtype.ext ((intervalSubgroupOfEquiv M H hHM).left_inv x.val)
        right_inv := fun x => Subtype.ext (by
          change ((intervalSubgroupOfEquiv M H hHM).toFun ((intervalSubgroupOfEquiv M H hHM).invFun ⟨x.val, x.property.1⟩)).val = x.val
          rw [(intervalSubgroupOfEquiv M H hHM).right_inv]) }
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr e]
    exact (card_interval_8 (H.subgroupOf M) hHrel8).2.1
  have hfib_syl (U : {U : Subgroup G // H ≤ U ∧ U ≤ M}) :
      Nat.card {K : Subgroup G // K ⊓ M = U.val ∧ ¬ K ≤ M} ≤
        if U.val.relIndex M ≤ 2 then 1 else 4 := by
    have hm1 := Subgroup.relIndex_mul_relIndex H U.val M U.property.1 U.property.2
    have hm2 := Subgroup.relIndex_mul_relIndex U.val (Subgroup.normalizer (U.val : Set G) ⊓ M) M
      (le_inf Subgroup.le_normalizer U.property.2) inf_le_right
    rw [hHrel8] at hm1
    have hd8 : U.val.relIndex (Subgroup.normalizer (U.val : Set G) ⊓ M) ∣ 8 :=
      dvd_trans ⟨_, hm2.symm⟩ ⟨H.relIndex U.val, by linarith⟩
    have hndvd3 : ¬ 3 ∣ U.val.relIndex (Subgroup.normalizer (U.val : Set G) ⊓ M) := fun h =>
      (by decide : ¬ 3 ∣ 8) (h.trans hd8)
    rcases normal_prime_index_fiber_sylow M h3 hM U.val U.property.2 hndvd3 with h0 | ⟨n, hle, hdn, hmod⟩
    · split_ifs <;> omega
    · have hn8 : n ∣ 8 := hdn.trans hd8
      have hnle_U : n ≤ U.val.relIndex M :=
        (Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) hdn).trans
          (Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) ⟨_, hm2.symm⟩)
      have hnle8 := Nat.le_of_dvd (by decide) hn8
      have hnpos : 0 < n := Nat.pos_of_ne_zero (fun h0 => by rw [h0] at hn8; revert hn8; decide)
      interval_cases n
      · split_ifs <;> omega
      · exfalso; revert hmod; decide
      · exfalso; revert hn8; decide
      · split_ifs with h2 <;> [omega; exact hle]
      · exfalso; revert hn8; decide
      · exfalso; revert hn8; decide
      · exfalso; revert hn8; decide
      · exfalso; revert hmod; decide
  have s1 : (∑ U ∈ S1, fU U) ≤ 2 := by
    calc (∑ U ∈ S1, fU U) ≤ ∑ _U ∈ S1, 2 := Finset.sum_le_sum fun U hU => by
            have := hfib_syl U; rw [if_pos (by have := (Finset.mem_filter.mp hU).2; omega)] at this; dsimp only [fU]; omega
      _ ≤ 2 := by rw [Finset.sum_const, smul_eq_mul]; omega
  have s4 : (∑ U ∈ S4, fU U) ≤ 35 := by
    calc (∑ U ∈ S4, fU U) ≤ ∑ _U ∈ S4, 5 := Finset.sum_le_sum fun U _ => by
            have := hfib_syl U; dsimp only [fU]; split_ifs at this <;> omega
      _ ≤ 35 := by rw [Finset.sum_const, smul_eq_mul]; omega
  by_cases hHnormM : (H.subgroupOf M).Normal
  · -- H ⊴ M => f_out(H) = 0, S2 ≤ 7 => 2 + 14 + 35 + 1 = 52 ≤ 54!
    have hc2 : S2.card ≤ 7 := by
      let e : {U : {U : Subgroup G // H ≤ U ∧ U ≤ M} // U.val.relIndex M = 2} ≃
          {U : Subgroup M // H.subgroupOf M ≤ U ∧ U.index = 2} :=
        { toFun := fun x => ⟨x.val.val.subgroupOf M, Subgroup.subgroupOf_mono M x.val.property.1, x.property⟩
          invFun := fun x => ⟨(intervalSubgroupOfEquiv M H hHM).symm ⟨x.val, x.property.1⟩, by
            have : ((intervalSubgroupOfEquiv M H hHM).symm ⟨x.val, x.property.1⟩).val.subgroupOf M = x.val :=
              congrArg Subtype.val ((intervalSubgroupOfEquiv M H hHM).right_inv ⟨x.val, x.property.1⟩)
            change (((intervalSubgroupOfEquiv M H hHM).symm ⟨x.val, x.property.1⟩).val.subgroupOf M).index = 2
            rw [this]; exact x.property.2⟩
          left_inv := fun x => Subtype.ext ((intervalSubgroupOfEquiv M H hHM).left_inv x.val)
          right_inv := fun x => Subtype.ext (by
            change ((intervalSubgroupOfEquiv M H hHM).toFun ((intervalSubgroupOfEquiv M H hHM).invFun ⟨x.val, x.property.1⟩)).val = x.val
            rw [(intervalSubgroupOfEquiv M H hHM).right_inv]) }
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr e]
      exact (card_interval_8 (H.subgroupOf M) hHrel8).1
    have s2 : (∑ U ∈ S2, fU U) ≤ 14 := by
      calc (∑ U ∈ S2, fU U) ≤ ∑ _U ∈ S2, 2 := Finset.sum_le_sum fun U hU => by
              have := hfib_syl U; rw [if_pos (by have := (Finset.mem_filter.mp hU).2; omega)] at this; dsimp only [fU]; omega
        _ ≤ 14 := by rw [Finset.sum_const, smul_eq_mul]; omega
    have s8 : (∑ U ∈ S8, fU U) ≤ 1 := by
      calc (∑ U ∈ S8, fU U) ≤ ∑ _U ∈ S8, 1 := Finset.sum_le_sum fun U hU => by
              have hUH : U.val = H := by
                have hm := Subgroup.relIndex_mul_relIndex H U.val M U.property.1 U.property.2
                rw [(Finset.mem_filter.mp hU).2, hHrel8] at hm
                exact le_antisymm (Subgroup.relIndex_eq_one.mp (by omega)) U.property.1
              have hMN : M ≤ Subgroup.normalizer (H : Set G) := fun m hm =>
                Subgroup.mem_normalizer_iff.mpr fun h =>
                  ⟨fun hh => hHnormM.conj_mem ⟨h, hHM hh⟩ hh ⟨m, hm⟩,
                   fun hconj => by
                     have hinv := hHnormM.conj_mem ⟨m * h * m⁻¹, hHM hconj⟩ hconj ⟨m⁻¹, M.inv_mem hm⟩
                     have heq : m⁻¹ * (m * h * m⁻¹) * (m⁻¹)⁻¹ = h := by group
                     exact heq ▸ hinv⟩
              dsimp only [fU]
              rw [hUH, normal_prime_index_fiber_zero_of_normal_not_normal M h3 hM H hHM hMN hnot]
        _ ≤ 1 := by rw [Finset.sum_const, smul_eq_mul]; omega
    omega
  · -- ¬ H ⊴ M => S2 ≤ 3 (by non_normal_index2_count_le_8), S8 ≤ 5 => 2 + 6 + 35 + 5 = 48 ≤ 54!
    have hc2 : S2.card ≤ 3 := by
      let e : {U : {U : Subgroup G // H ≤ U ∧ U ≤ M} // U.val.relIndex M = 2} ≃
          {U : Subgroup M // H.subgroupOf M ≤ U ∧ U.index = 2} :=
        { toFun := fun x => ⟨x.val.val.subgroupOf M, Subgroup.subgroupOf_mono M x.val.property.1, x.property⟩
          invFun := fun x => ⟨(intervalSubgroupOfEquiv M H hHM).symm ⟨x.val, x.property.1⟩, by
            have : ((intervalSubgroupOfEquiv M H hHM).symm ⟨x.val, x.property.1⟩).val.subgroupOf M = x.val :=
              congrArg Subtype.val ((intervalSubgroupOfEquiv M H hHM).right_inv ⟨x.val, x.property.1⟩)
            change (((intervalSubgroupOfEquiv M H hHM).symm ⟨x.val, x.property.1⟩).val.subgroupOf M).index = 2
            rw [this]; exact x.property.2⟩
          left_inv := fun x => Subtype.ext ((intervalSubgroupOfEquiv M H hHM).left_inv x.val)
          right_inv := fun x => Subtype.ext (by
            change ((intervalSubgroupOfEquiv M H hHM).toFun ((intervalSubgroupOfEquiv M H hHM).invFun ⟨x.val, x.property.1⟩)).val = x.val
            rw [(intervalSubgroupOfEquiv M H hHM).right_inv]) }
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr e]
      exact non_normal_index2_count_le_8 (H.subgroupOf M) hHrel8 hHnormM
    have s2 : (∑ U ∈ S2, fU U) ≤ 6 := by
      calc (∑ U ∈ S2, fU U) ≤ ∑ _U ∈ S2, 2 := Finset.sum_le_sum fun U hU => by
              have := hfib_syl U; rw [if_pos (by have := (Finset.mem_filter.mp hU).2; omega)] at this; dsimp only [fU]; omega
        _ ≤ 6 := by rw [Finset.sum_const, smul_eq_mul]; omega
    have s8 : (∑ U ∈ S8, fU U) ≤ 5 := by
      calc (∑ U ∈ S8, fU U) ≤ ∑ _U ∈ S8, 5 := Finset.sum_le_sum fun U _ => by
              have := hfib_syl U; dsimp only [fU]; split_ifs at this <;> omega
        _ ≤ 5 := by rw [Finset.sum_const, smul_eq_mul]; omega
    omega

/-- Case `m = 24`: `|G| ≤ 100`, solvable, non-normal, core-free, minimally transitive `H` ⇒ `|[H, G]| ≤ 54`. -/
private lemma case_24_min_trans_48 {G : Type} [Group G] [Finite G] [Group.IsSolvable G]
    (H : Subgroup G) (hG48 : Nat.card G = 48) (hH : H.index = 24) (hH2 : Nat.card H = 2)
    (hnot : ¬ H.Normal) (hmin : ∀ P : Subgroup G, (∀ g : G, ∃ x ∈ P, ∃ h ∈ H, x * h = g) → P = ⊤) :
    Nat.card {K : Subgroup G // H ≤ K} ≤ 54 := by
  classical
  have h3 : Nat.Prime 3 := by decide
  let : Fact (Nat.Prime 3) := ⟨h3⟩
  have hn3_dvd : Nat.card (Sylow 3 G) ∣ 16 := by
    obtain ⟨Q₀⟩ := (inferInstance : Nonempty (Sylow 3 G))
    have h1 : Nat.card (Sylow 3 G) ∣ 48 := hG48 ▸ (Q₀.card_eq_index_normalizer ▸ Subgroup.index_dvd_card _)
    have hcop : Nat.Coprime (Nat.card (Sylow 3 G)) 3 :=
      (h3.coprime_iff_not_dvd.mpr (not_dvd_card_sylow 3 G)).symm
    exact hcop.dvd_of_dvd_mul_right (show Nat.card (Sylow 3 G) ∣ 16 * 3 from h1)
  have hn3_mod : Nat.card (Sylow 3 G) ≡ 1 [MOD 3] := card_sylow_modEq_one 3 G
  have hn3_cases : Nat.card (Sylow 3 G) = 1 ∨ Nat.card (Sylow 3 G) = 4 ∨ Nat.card (Sylow 3 G) = 16 := by
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (show Nat.card (Sylow 3 G) ∣ 2 ^ 4 from hn3_dvd)
    interval_cases k
    · left; exact hk
    · exfalso; rw [hk] at hn3_mod; revert hn3_mod; decide
    · right; left; exact hk
    · exfalso; rw [hk] at hn3_mod; revert hn3_mod; decide
    · right; right; exact hk
  rcases hn3_cases with h1 | h4 | h16
  · let Q0 : Sylow 3 G := default
    have hQnorm : (Q0 : Subgroup G).Normal := by
      apply Subgroup.normalizer_eq_top_iff.mp
      change Subgroup.normalizer (Q0 : Set G) = ⊤
      apply Subgroup.index_eq_one.mp
      rw [← Q0.card_eq_index_normalizer, h1]
    have hQ3 : Nat.card (Q0 : Subgroup G) = 3 := by
      rw [Q0.card_eq_multiplicity, hG48,
        nat_factorization_eq (k := 1) h3 (by decide) (by decide) (by decide), pow_one]
    have hHQ : H ⊓ (Q0 : Subgroup G) = ⊥ := by
      have d1 := Subgroup.card_dvd_of_le (inf_le_left : H ⊓ (Q0 : Subgroup G) ≤ H)
      rw [hH2] at d1
      have d2 := Subgroup.card_dvd_of_le (inf_le_right : H ⊓ (Q0 : Subgroup G) ≤ (Q0 : Subgroup G))
      rw [hQ3] at d2
      exact Subgroup.card_eq_one.mp (Nat.dvd_one.mp (Nat.dvd_gcd d1 d2))
    have hC2 : (Subgroup.centralizer ((Q0 : Subgroup G) : Set G)).index ≤ 2 :=
      Nat.le_of_dvd (by decide) (centralizer_normal_and_index_dvd_pred (Q0 : Subgroup G) h3 hQ3).2
    exact normal_prime_order_bound_8q (Q0 : Subgroup G) h3 (by decide) hQ3 H hHQ (by omega) hC2
  · -- (48, 2), n_3 = 4: action φ : G →* Perm(Sylow 3 G), [G : K] ∈ {12, 24}!
    let φ : G →* Equiv.Perm (Sylow 3 G) := MulAction.toPermHom G (Sylow 3 G)
    let K := φ.ker
    have : K.Normal := MonoidHom.normal_ker φ
    let : Fintype (Sylow 3 G) := Fintype.ofFinite _
    have hPerm24 : Nat.card (Equiv.Perm (Sylow 3 G)) = 24 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, ← Nat.card_eq_fintype_card, h4]; decide
    have hKidx_dvd24 : K.index ∣ 24 := by
      have heq := QuotientGroup.quotientKerEquivRange φ
      change Nat.card (G ⧸ K) ∣ 24
      rw [Nat.card_congr heq.toEquiv]; exact hPerm24 ▸ Subgroup.card_subgroup_dvd_card φ.range
    have h4dvd : 4 ∣ K.index := by
      let Q0 : Sylow 3 G := default
      have hKleN : K ≤ Subgroup.normalizer (Q0 : Set G) := fun g hg =>
        Sylow.smul_eq_iff_mem_normalizer.mp (congrArg (fun f : Equiv.Perm (Sylow 3 G) => f Q0) hg)
      have := Subgroup.index_dvd_of_le hKleN
      rwa [← Q0.card_eq_index_normalizer, h4] at this
    have h3ndvdK : ¬ 3 ∣ Nat.card K := by
      intro h3K
      obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := K) 3 h3K
      have hxp : IsPGroup 3 (Subgroup.zpowers (x : G)) :=
        IsPGroup.iff_card.mpr ⟨1, by rw [Nat.card_zpowers, orderOf_coe, hx, pow_one]⟩
      obtain ⟨P, hP⟩ := hxp.exists_le_sylow
      have hP3 : Nat.card (P : Subgroup G) = 3 := by
        rw [P.card_eq_multiplicity, hG48,
          nat_factorization_eq (k := 1) h3 (by decide) (by decide) (by decide), pow_one]
      have hPeq : (P : Subgroup G) = Subgroup.zpowers (x : G) :=
        (Subgroup.eq_of_le_of_card_ge hP (by rw [Nat.card_zpowers, orderOf_coe, hx, hP3])).symm
      have hPleK : (P : Subgroup G) ≤ K := by rw [hPeq, Subgroup.zpowers_le]; exact x.property
      have hall : ∀ Q : Sylow 3 G, P = Q := fun Q => by
        have hPleN : (P : Subgroup G) ≤ Subgroup.normalizer (Q : Set G) := fun g hg =>
          Sylow.smul_eq_iff_mem_normalizer.mp (congrArg (fun f : Equiv.Perm (Sylow 3 G) => f Q) (hPleK hg))
        have hinf := P.isPGroup'.inf_normalizer_sylow Q
        rw [inf_eq_left.mpr hPleN] at hinf
        exact Sylow.ext (Subgroup.eq_of_le_of_card_ge (hinf ▸ inf_le_right)
          (by rw [hP3, Q.card_eq_multiplicity, hG48,
            nat_factorization_eq (k := 1) h3 (by decide) (by decide) (by decide), pow_one]))
      have : Subsingleton (Sylow 3 G) := ⟨fun a b => (hall a).symm.trans (hall b)⟩
      rw [Nat.card_unique] at h4; omega
    have h3dvd : 3 ∣ K.index := by
      have hm := K.card_mul_index; rw [hG48] at hm
      have h3_48 : 3 ∣ Nat.card K * K.index := by rw [hm]; decide
      exact (h3.dvd_mul.mp h3_48).resolve_left h3ndvdK
    have hKidx_cases : K.index = 12 ∨ K.index = 24 := by
      have h12 : 12 ∣ K.index := (show Nat.Coprime 4 3 by decide).mul_dvd_of_dvd_of_dvd h4dvd h3dvd
      obtain ⟨t, ht⟩ := h12
      have ht2 : t ∣ 2 := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 12) (ht ▸ hKidx_dvd24)
      have htle := Nat.le_of_dvd (by decide) ht2
      have htpos : 0 < t := by have := Nat.pos_of_ne_zero K.index_ne_zero_of_finite; omega
      interval_cases t
      · left; omega
      · right; omega
    rcases hKidx_cases with hK12 | hK24
    · -- K.index = 12 => G/K has order 12 and n_3 = 4 => normal V of index 3 => pull back to M ⊴ G of index 3!
      have hGK12 : Nat.card (G ⧸ K) = 12 := hK12
      have hn3_bar : Nat.card (Sylow 3 (G ⧸ K)) = 4 := by
        let π := QuotientGroup.mk' K
        have hfac3b : (Nat.card (G ⧸ K)).factorization 3 = 1 := by
          rw [hGK12]; exact nat_factorization_eq h3 (by decide) (by decide) (by decide)
        let g : Sylow 3 G → Sylow 3 (G ⧸ K) := fun P =>
          Sylow.ofCard ((P : Subgroup G).map π) (by
            have hP3 : Nat.card (P : Subgroup G) = 3 := by
              rw [P.card_eq_multiplicity, hG48,
                nat_factorization_eq (k := 1) h3 (by decide) (by decide) (by decide), pow_one]
            have hdisj : (P : Subgroup G) ⊓ K = ⊥ := by
              have d1 := Subgroup.card_dvd_of_le (inf_le_left : (P : Subgroup G) ⊓ K ≤ (P : Subgroup G))
              rw [hP3] at d1
              rcases h3.eq_one_or_self_of_dvd _ d1 with h1 | h3'
              · exact Subgroup.card_eq_one.mp h1
              · exfalso; exact h3ndvdK (h3' ▸ Subgroup.card_dvd_of_le inf_le_right)
            have hm := map_index_mul_card_of_disj K (P : Subgroup G) hdisj
            have hK4 : Nat.card K = 4 := by have := K.card_mul_index; rw [hK12, hG48] at this; omega
            have hPidx : (P : Subgroup G).index = 16 := by have := (P : Subgroup G).card_mul_index; rw [hP3, hG48] at this; omega
            rw [hK4, hPidx] at hm
            have hmap_idx : ((P : Subgroup G).map π).index = 4 := by dsimp only [π] at hm ⊢; omega
            have := ((P : Subgroup G).map π).card_mul_index; rw [hmap_idx, hGK12] at this
            rw [hfac3b, pow_one]; omega)
        have hg : Function.Injective g := fun P₁ P₂ he => by
          have hmap : (P₁ : Subgroup G).map π = (P₂ : Subgroup G).map π :=
            congrArg (fun S : Sylow 3 (G ⧸ K) => (S : Subgroup (G ⧸ K))) he
          have hsup : (P₁ : Subgroup G) ⊔ K = (P₂ : Subgroup G) ⊔ K := by
            have := congrArg (Subgroup.comap π) hmap
            simpa [π, Subgroup.comap_map_eq, QuotientGroup.ker_mk'] using this
          have hP2le : (P₂ : Subgroup G) ≤ (P₁ : Subgroup G) ⊔ K := hsup ▸ le_sup_left
          have hP2N : (P₂ : Subgroup G) ≤ Subgroup.normalizer (P₁ : Set G) := fun x hx => by
            obtain ⟨y, hy1, k, hk, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp (hP2le hx)
            exact Subgroup.mul_mem _ (Subgroup.le_normalizer hy1)
              (Sylow.smul_eq_iff_mem_normalizer.mp (congrArg (fun f : Equiv.Perm (Sylow 3 G) => f P₁) hk))
          have hinf := P₂.isPGroup'.inf_normalizer_sylow P₁
          rw [inf_eq_left.mpr hP2N] at hinf
          exact (Sylow.ext (Subgroup.eq_of_le_of_card_ge (hinf ▸ inf_le_right)
            (by rw [P₁.card_eq_multiplicity, P₂.card_eq_multiplicity]))).symm
        have hge : 4 ≤ Nat.card (Sylow 3 (G ⧸ K)) := h4 ▸ Nat.card_le_card_of_injective g hg
        have hdvd : Nat.card (Sylow 3 (G ⧸ K)) ∣ 4 := by
          obtain ⟨S0⟩ := (inferInstance : Nonempty (Sylow 3 (G ⧸ K)))
          have h1 : Nat.card (Sylow 3 (G ⧸ K)) ∣ 12 := hGK12 ▸ (S0.card_eq_index_normalizer ▸ Subgroup.index_dvd_card _)
          have hcop : Nat.Coprime (Nat.card (Sylow 3 (G ⧸ K))) 3 :=
            (h3.coprime_iff_not_dvd.mpr (not_dvd_card_sylow 3 (G ⧸ K))).symm
          exact hcop.dvd_of_dvd_mul_right (show Nat.card (Sylow 3 (G ⧸ K)) ∣ 4 * 3 from h1)
        exact le_antisymm (Nat.le_of_dvd (by decide) hdvd) hge
      obtain ⟨⟨V, hVnorm, hV4, _, _⟩, _⟩ := card_subgroup_order12_n3_4 hGK12 hn3_bar
      have hVidx : V.index = 3 := by have := V.card_mul_index; rw [hV4, hGK12] at this; omega
      let M := V.comap (QuotientGroup.mk' K)
      have : M.Normal := Subgroup.Normal.comap hVnorm _
      have hMidx : M.index = 3 := by
        rw [Subgroup.index_comap_of_surjective V (QuotientGroup.mk'_surjective K), hVidx]
      exact case_24_of_normal_index3 M H hMidx (le_normal_prime_index_of_min_trans h3 hMidx hmin) hH hnot
    · -- K.index = 24 => |K| = 2, K ⊴ G, C_G(K) = G, H ⊓ K = ⊥ (since H.normalCore = ⊥ and K ≠ H)!
      -- G/K ≃* Perm(Sylow 3 G) (order 24), Mbar = (sign ∘ φbar).ker ⊴ G/K has |Mbar| = 12, n_3 = 4, Hbar ≤ Mbar!
      -- Partition J ∈ [Hbar, G/K] via Mbar:
      --   J ≤ Mbar: {Hbar (≤ 2), V (≤ 3), Mbar (≤ 3)} => ≤ 8
      --   J ≰ Mbar: J ⊓ Mbar = Mbar (1, ≤ 5), V (≤ 3, ≤ 5 each => ≤ 15), Hbar (≤ 6, ≤ 3 each => ≤ 18) => ≤ 38
      -- Total ≤ 8 + 38 = 46 ≤ 54!
      have hK2 : Nat.card K = 2 := by have := K.card_mul_index; rw [hK24, hG48] at this; omega
      have hHK_disj : H ⊓ K = ⊥ := by
        have hd : Nat.card (H ⊓ K : Subgroup G) ∣ 2 := hK2 ▸ Subgroup.card_dvd_of_le inf_le_right
        rcases Nat.prime_two.eq_one_or_self_of_dvd _ hd with h1 | h2
        · exact Subgroup.card_eq_one.mp h1
        · exfalso
          have hKeqH : K = H := (Subgroup.eq_of_le_of_card_ge (inf_le_right : H ⊓ K ≤ K) (by rw [h2, hK2])).symm.trans
            (Subgroup.eq_of_le_of_card_ge (inf_le_left : H ⊓ K ≤ H) (by rw [h2, hH2]))
          exact hnot (hKeqH ▸ inferInstance)
      have hCK : Subgroup.centralizer (K : Set G) = ⊤ :=
        Subgroup.index_eq_one.mp (Nat.dvd_one.mp (centralizer_normal_and_index_dvd_pred K Nat.prime_two hK2).2)
      have hφsurj : Function.Surjective φ := by
        have hrg : Nat.card φ.range = 24 := by
          have heq := QuotientGroup.quotientKerEquivRange φ
          rw [← Nat.card_congr heq.toEquiv]; exact hK24
        have htop := Subgroup.eq_top_of_card_eq φ.range (hrg.trans hPerm24.symm)
        intro σ; have hmem : σ ∈ φ.range := htop ▸ Subgroup.mem_top σ; exact hmem
      let sgn : G →* ℤˣ := Equiv.Perm.sign.comp φ
      let M := sgn.ker
      have : M.Normal := MonoidHom.normal_ker sgn
      have hsgn_surj : Function.Surjective sgn := by
        have h2 : ∃ a b : Sylow 3 G, a ≠ b := by
          by_contra h; push Not at h; have : Subsingleton (Sylow 3 G) := ⟨h⟩; rw [Nat.card_unique] at h4; omega
        obtain ⟨a, b, hab⟩ := h2
        obtain ⟨g, hg⟩ := hφsurj (Equiv.swap a b)
        intro u; rcases Int.units_eq_one_or u with rfl | rfl
        · exact ⟨1, map_one sgn⟩
        · exact ⟨g, by change Equiv.Perm.sign (φ g) = -1; rw [hg, Equiv.Perm.sign_swap hab]⟩
      have hMidx : M.index = 2 := by
        have heq := QuotientGroup.quotientKerEquivOfSurjective sgn hsgn_surj
        change Nat.card (G ⧸ M) = 2
        rw [Nat.card_congr heq.toEquiv, card_int_units]
      have hHM : H ≤ M := le_normal_prime_index_of_min_trans Nat.prime_two hMidx hmin
      have hKleM : K ≤ M := fun g hg => by change Equiv.Perm.sign (φ g) = 1; rw [hg, map_one]
      let π := QuotientGroup.mk' K
      let Hbar := H.map π
      let Mbar := M.map π
      have hGK24 : Nat.card (G ⧸ K) = 24 := hK24
      have hHbar12 : Hbar.index = 12 := by have := map_index_mul_card_of_disj K H hHK_disj; rw [hK2, hH] at this; dsimp only [Hbar, π] at this ⊢; omega
      have hHbar2 : Nat.card Hbar = 2 := by have := Hbar.card_mul_index; rw [hHbar12, hGK24] at this; omega
      have : Mbar.Normal := Subgroup.Normal.map inferInstance π (QuotientGroup.mk'_surjective K)
      have hMbar_idx : Mbar.index = 2 := by
        rw [← Subgroup.index_comap_of_surjective Mbar (QuotientGroup.mk'_surjective K),
          Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr hKleM, hMidx]
      have hMbar12 : Nat.card Mbar = 12 := by have := Mbar.card_mul_index; rw [hMbar_idx, hGK24] at this; omega
      have hHMbar : Hbar ≤ Mbar := Subgroup.map_mono hHM
      -- Show n_3(Mbar) = 4
      have hSyl_le_M (P : Sylow 3 G) : (P : Subgroup G) ≤ M := fun x hx => by
        have hord : orderOf x ∣ 3 := by
          have hP3 : Nat.card (P : Subgroup G) = 3 := by
            rw [P.card_eq_multiplicity, hG48,
              nat_factorization_eq (k := 1) h3 (by decide) (by decide) (by decide), pow_one]
          have h := Subgroup.orderOf_dvd_natCard (P : Subgroup G) hx
          rwa [hP3] at h
        have hx3 : x ^ 3 = 1 := orderOf_dvd_iff_pow_eq_one.mp hord
        have h1 : (sgn x) ^ 3 = 1 := by rw [← map_pow, hx3, map_one]
        rcases Int.units_eq_one_or (sgn x) with h | h; exact h; exfalso; rw [h] at h1; revert h1; decide
      have hn3_Mbar : Nat.card (Sylow 3 Mbar) = 4 := by
        have hfac3M : (Nat.card Mbar).factorization 3 = 1 := by
          rw [hMbar12]; exact nat_factorization_eq h3 (by decide) (by decide) (by decide)
        let g : Sylow 3 G → Sylow 3 Mbar := fun P =>
          Sylow.ofCard (((P : Subgroup G).map π).subgroupOf Mbar) (by
            have hP3 : Nat.card (P : Subgroup G) = 3 := by
              rw [P.card_eq_multiplicity, hG48,
                nat_factorization_eq (k := 1) h3 (by decide) (by decide) (by decide), pow_one]
            have hdisj : (P : Subgroup G) ⊓ K = ⊥ := by
              have d1 := Subgroup.card_dvd_of_le (inf_le_left : (P : Subgroup G) ⊓ K ≤ (P : Subgroup G))
              rw [hP3] at d1
              have d2 := Subgroup.card_dvd_of_le (inf_le_right : (P : Subgroup G) ⊓ K ≤ K)
              rw [hK2] at d2
              exact Subgroup.card_eq_one.mp (Nat.dvd_one.mp (Nat.dvd_gcd d1 d2))
            rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe (Subgroup.map_mono (hSyl_le_M P))).toEquiv]
            have hm := map_index_mul_card_of_disj K (P : Subgroup G) hdisj
            have hPidx : (P : Subgroup G).index = 16 := by have := (P : Subgroup G).card_mul_index; rw [hP3, hG48] at this; omega
            rw [hK2, hPidx] at hm
            have hmap_idx : ((P : Subgroup G).map π).index = 8 := by dsimp only [π] at hm ⊢; omega
            have := ((P : Subgroup G).map π).card_mul_index; rw [hmap_idx, hGK24] at this
            rw [hfac3M, pow_one]; omega)
        have hg : Function.Injective g := fun P₁ P₂ he => by
          have hsub := Subgroup.subgroupOf_inj.mp (congrArg (fun S : Sylow 3 Mbar => (S : Subgroup Mbar)) he)
          rw [inf_eq_left.mpr (Subgroup.map_mono (hSyl_le_M P₁)), inf_eq_left.mpr (Subgroup.map_mono (hSyl_le_M P₂))] at hsub
          have hsup : (P₁ : Subgroup G) ⊔ K = (P₂ : Subgroup G) ⊔ K := by
            have := congrArg (Subgroup.comap π) hsub
            simpa [π, Subgroup.comap_map_eq, QuotientGroup.ker_mk'] using this
          have hP2le : (P₂ : Subgroup G) ≤ (P₁ : Subgroup G) ⊔ K := hsup ▸ le_sup_left
          have hP2N : (P₂ : Subgroup G) ≤ Subgroup.normalizer (P₁ : Set G) := fun x hx => by
            obtain ⟨y, hy1, k, hk, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp (hP2le hx)
            exact Subgroup.mul_mem _ (Subgroup.le_normalizer hy1)
              (Sylow.smul_eq_iff_mem_normalizer.mp (congrArg (fun f : Equiv.Perm (Sylow 3 G) => f P₁) hk))
          have hinf := P₂.isPGroup'.inf_normalizer_sylow P₁
          rw [inf_eq_left.mpr hP2N] at hinf
          exact (Sylow.ext (Subgroup.eq_of_le_of_card_ge (hinf ▸ inf_le_right)
            (by rw [P₁.card_eq_multiplicity, P₂.card_eq_multiplicity]))).symm
        have hge : 4 ≤ Nat.card (Sylow 3 Mbar) := h4 ▸ Nat.card_le_card_of_injective g hg
        have hdvd : Nat.card (Sylow 3 Mbar) ∣ 4 := by
          obtain ⟨S0⟩ := (inferInstance : Nonempty (Sylow 3 Mbar))
          have h1 : Nat.card (Sylow 3 Mbar) ∣ 12 := hMbar12 ▸ (S0.card_eq_index_normalizer ▸ Subgroup.index_dvd_card _)
          have hcop : Nat.Coprime (Nat.card (Sylow 3 Mbar)) 3 :=
            (h3.coprime_iff_not_dvd.mpr (not_dvd_card_sylow 3 Mbar)).symm
          exact hcop.dvd_of_dvd_mul_right (show Nat.card (Sylow 3 Mbar) ∣ 4 * 3 from h1)
        exact le_antisymm (Nat.le_of_dvd (by decide) hdvd) hge
      obtain ⟨⟨VM, _, hVM4, _, hord2M⟩, _⟩ := card_subgroup_order12_n3_4 hMbar12 hn3_Mbar
      have hHbar_sub2 : Nat.card (Hbar.subgroupOf Mbar) = 2 := by
        rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hHMbar).toEquiv, hHbar2]
      obtain ⟨hHleVM, _, hJ_opts_M⟩ := hord2M (Hbar.subgroupOf Mbar) hHbar_sub2
      let V : Subgroup (G ⧸ K) := VM.map Mbar.subtype
      have hVleM : V ≤ Mbar := fun _ ⟨x, _, hx⟩ => hx ▸ x.property
      have hV4 : Nat.card V = 4 := by
        rw [Nat.card_congr (Subgroup.equivMapOfInjective _ _ Mbar.subtype_injective).toEquiv.symm, hVM4]
      have hHleV : Hbar ≤ V := fun x hx => ⟨⟨x, hHMbar hx⟩, hHleVM hx, rfl⟩
      have hU_opts (U : Subgroup (G ⧸ K)) (hHU : Hbar ≤ U) (hUM : U ≤ Mbar) :
          U = Hbar ∨ U = V ∨ U = Mbar := by
        rcases hJ_opts_M (U.subgroupOf Mbar) (Subgroup.subgroupOf_mono Mbar hHU) with hH' | hV' | hTop'
        · left; have hsub := Subgroup.subgroupOf_inj.mp hH'
          rwa [inf_eq_left.mpr hUM, inf_eq_left.mpr hHMbar] at hsub
        · right; left
          have hVsub : V.subgroupOf Mbar = VM := by
            ext ⟨x, hx⟩; simp only [V, Subgroup.mem_subgroupOf, Subgroup.mem_map, Subgroup.coe_subtype]
            exact ⟨fun ⟨⟨a, _⟩, ha, hax⟩ => by dsimp only at hax; subst hax; exact ha,
              fun hxVM => ⟨⟨x, hx⟩, hxVM, rfl⟩⟩
          have hsub := Subgroup.subgroupOf_inj.mp (hV'.trans hVsub.symm)
          rwa [inf_eq_left.mpr hUM, inf_eq_left.mpr hVleM] at hsub
        · right; right
          have hsub := Subgroup.subgroupOf_inj.mp (hTop'.trans (Subgroup.subgroupOf_self Mbar).symm)
          rwa [inf_eq_left.mpr hUM, inf_idem] at hsub
      let : Fintype {J : Subgroup (G ⧸ K) // Hbar ≤ J} := Fintype.ofFinite _
      rw [card_interval_by_quotient K H]
      have hfib_K (J : {J : Subgroup (G ⧸ K) // Hbar ≤ J}) :
          Nat.card {L : Subgroup G // H ≤ L ∧ L.map π = J.val ∧ K ≤ L} +
          Nat.card {L : Subgroup G // H ≤ L ∧ L.map π = J.val ∧ ¬ K ≤ L} ≤
            1 + 2 ^ (Hbar.relIndex J.val).factorization 2 := by
        obtain ⟨hf1, hf2⟩ := prime_order_normal_layer_fiber_bound K Nat.prime_two hK2 H hHK_disj J.val J.property
        rw [hCK, if_pos (Or.inl le_top), one_mul] at hf2; dsimp only [Hbar, π] at hf1 hf2 ⊢; omega
      let S_in := Finset.univ.filter (fun J : {J : Subgroup (G ⧸ K) // Hbar ≤ J} => J.val ≤ Mbar)
      let S_M := Finset.univ.filter (fun J : {J : Subgroup (G ⧸ K) // Hbar ≤ J} => ¬ J.val ≤ Mbar ∧ J.val ⊓ Mbar = Mbar)
      let S_V := Finset.univ.filter (fun J : {J : Subgroup (G ⧸ K) // Hbar ≤ J} => ¬ J.val ≤ Mbar ∧ J.val ⊓ Mbar = V)
      let S_H := Finset.univ.filter (fun J : {J : Subgroup (G ⧸ K) // Hbar ≤ J} => ¬ J.val ≤ Mbar ∧ J.val ⊓ Mbar = Hbar)
      have hHneV : Hbar ≠ V := fun h => by rw [h, hV4] at hHbar2; omega
      have hHneM : Hbar ≠ Mbar := fun h => by rw [h, hMbar12] at hHbar2; omega
      have hVneM : V ≠ Mbar := fun h => by rw [h, hMbar12] at hV4; omega
      have hunion : S_in ∪ S_M ∪ S_V ∪ S_H = Finset.univ := by
        ext J; simp only [S_in, S_M, S_V, S_H, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        by_cases hle : J.val ≤ Mbar
        · exact Or.inl (Or.inl (Or.inl hle))
        · rcases hU_opts (J.val ⊓ Mbar) (le_inf J.property hHMbar) inf_le_right with h | h | h
          · exact Or.inr ⟨hle, h⟩
          · exact Or.inl (Or.inr ⟨hle, h⟩)
          · exact Or.inl (Or.inl (Or.inr ⟨hle, h⟩))
      have d1 : Disjoint S_in S_M := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2.1 h1
      have d2 : Disjoint (S_in ∪ S_M) S_V := by
        rw [Finset.disjoint_left]; intro J hJ hJV
        simp only [S_in, S_M, S_V, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hJ hJV
        rcases hJ with h | ⟨_, hM'⟩; exact hJV.1 h; exact hVneM (hJV.2.symm.trans hM')
      have d3 : Disjoint (S_in ∪ S_M ∪ S_V) S_H := by
        rw [Finset.disjoint_left]; intro J hJ hJH
        simp only [S_in, S_M, S_V, S_H, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hJ hJH
        rcases hJ with (h | ⟨_, hM'⟩) | ⟨_, hV'⟩
        · exact hJH.1 h
        · exact hHneM (hJH.2.symm.trans hM')
        · exact hHneV (hJH.2.symm.trans hV')
      rw [← hunion, Finset.sum_union d3, Finset.sum_union d2, Finset.sum_union d1]
      let fK (J : {J : Subgroup (G ⧸ K) // Hbar ≤ J}) : ℕ :=
        Nat.card {L : Subgroup G // H ≤ L ∧ L.map π = J.val ∧ K ≤ L} +
        Nat.card {L : Subgroup G // H ≤ L ∧ L.map π = J.val ∧ ¬ K ≤ L}
      change (∑ J ∈ S_in, fK J) + (∑ J ∈ S_M, fK J) + (∑ J ∈ S_V, fK J) + (∑ J ∈ S_H, fK J) ≤ _
      have sIn : (∑ J ∈ S_in, fK J) ≤ 9 := by
        have hSin_le : S_in.card ≤ 3 := by
          have hsub : S_in ⊆ {⟨Hbar, le_rfl⟩, ⟨V, hHleV⟩, ⟨Mbar, hHMbar⟩} := fun J hJ => by
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rcases hU_opts J.val J.property (Finset.mem_filter.mp hJ).2 with h | h | h
            · left; exact Subtype.ext h
            · right; left; exact Subtype.ext h
            · right; right; exact Subtype.ext h
          exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1))
        calc (∑ J ∈ S_in, fK J) ≤ ∑ _J ∈ S_in, 3 := Finset.sum_le_sum fun J hJ => by
                have h := hfib_K J
                have hrel_dvd6 : Hbar.relIndex J.val ∣ 6 := by
                  have hm := (Hbar.subgroupOf J.val).card_mul_index
                  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe J.property).toEquiv, hHbar2] at hm
                  have hd : Nat.card J.val ∣ 12 := hMbar12 ▸ Subgroup.card_dvd_of_le (Finset.mem_filter.mp hJ).2
                  exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) (hm ▸ hd)
                have hfac : (Hbar.relIndex J.val).factorization 2 ≤ 1 := by
                  have hle := (Nat.factorization_le_iff_dvd Subgroup.index_ne_zero_of_finite (by decide : 6 ≠ 0)).mpr hrel_dvd6 2
                  have h6 : (6 : ℕ).factorization 2 = 1 :=
                    nat_factorization_eq Nat.prime_two (by decide) (by decide) (by decide)
                  change (Hbar.relIndex J.val).factorization 2 ≤ _ at hle; omega
                have hpow : 2 ^ (Hbar.relIndex J.val).factorization 2 ≤ 2 := by
                  calc 2 ^ _ ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) hfac
                    _ = 2 := pow_one 2
                dsimp only [fK]; omega
          _ ≤ 9 := by rw [Finset.sum_const, smul_eq_mul]; omega
      have sM : (∑ J ∈ S_M, fK J) ≤ 5 := by
        have hSM_le : S_M.card ≤ 1 := by
          let e : {J : {J : Subgroup (G ⧸ K) // Hbar ≤ J} // ¬ J.val ≤ Mbar ∧ J.val ⊓ Mbar = Mbar} →
              {L : Subgroup (G ⧸ K) // L ⊓ Mbar = Mbar ∧ ¬ L ≤ Mbar} := fun J => ⟨J.val.val, J.property.2, J.property.1⟩
          have he : Function.Injective e := fun a b h => Subtype.ext (Subtype.ext (congrArg (fun x => x.val) h))
          rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
          refine (Nat.card_le_card_of_injective e he).trans ?_
          have h := normal_prime_index_fiber_le_normalizer Mbar Nat.prime_two hMbar_idx Mbar le_rfl
          rwa [inf_eq_right.mpr Subgroup.le_normalizer, Subgroup.relIndex_self] at h
        calc (∑ J ∈ S_M, fK J) ≤ ∑ _J ∈ S_M, 5 := Finset.sum_le_sum fun J _ => by
                have h := hfib_K J
                have hd12 : Hbar.relIndex J.val ∣ 12 := hHbar12 ▸ ⟨J.val.index, (Subgroup.relIndex_mul_index J.property).symm⟩
                have hfac : (Hbar.relIndex J.val).factorization 2 ≤ 2 := by
                  have hle := (Nat.factorization_le_iff_dvd Subgroup.index_ne_zero_of_finite (by decide : 12 ≠ 0)).mpr hd12 2
                  have h12 : (12 : ℕ).factorization 2 = 2 :=
                    nat_factorization_eq Nat.prime_two (by decide) (by decide) (by decide)
                  change (Hbar.relIndex J.val).factorization 2 ≤ _ at hle; omega
                have hpow : 2 ^ (Hbar.relIndex J.val).factorization 2 ≤ 4 := by
                  calc 2 ^ _ ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) hfac
                    _ = 4 := by norm_num
                dsimp only [fK]; omega
          _ ≤ 5 := by rw [Finset.sum_const, smul_eq_mul]; omega
      have sV : (∑ J ∈ S_V, fK J) ≤ 15 := by
        have hSV_le : S_V.card ≤ 3 := by
          let e : {J : {J : Subgroup (G ⧸ K) // Hbar ≤ J} // ¬ J.val ≤ Mbar ∧ J.val ⊓ Mbar = V} →
              {L : Subgroup (G ⧸ K) // L ⊓ Mbar = V ∧ ¬ L ≤ Mbar} := fun J => ⟨J.val.val, J.property.2, J.property.1⟩
          have he : Function.Injective e := fun a b h => Subtype.ext (Subtype.ext (congrArg (fun x => x.val) h))
          rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
          refine (Nat.card_le_card_of_injective e he).trans ?_
          have h := normal_prime_index_fiber_le_normalizer Mbar Nat.prime_two hMbar_idx V hVleM
          have hm := Subgroup.relIndex_mul_relIndex V (Subgroup.normalizer (V : Set (G ⧸ K)) ⊓ Mbar) Mbar
            (le_inf Subgroup.le_normalizer hVleM) inf_le_right
          have hVrel3 : V.relIndex Mbar = 3 := by
            have hm2 := (V.subgroupOf Mbar).card_mul_index
            rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hVleM).toEquiv, hV4, hMbar12] at hm2
            change 4 * V.relIndex Mbar = 12 at hm2; omega
          have hpos : 0 < (Subgroup.normalizer (V : Set (G ⧸ K)) ⊓ Mbar).relIndex Mbar :=
            Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
          rw [hVrel3] at hm; nlinarith
        calc (∑ J ∈ S_V, fK J) ≤ ∑ _J ∈ S_V, 5 := Finset.sum_le_sum fun J _ => by
                have h := hfib_K J
                have hd12 : Hbar.relIndex J.val ∣ 12 := hHbar12 ▸ ⟨J.val.index, (Subgroup.relIndex_mul_index J.property).symm⟩
                have hfac : (Hbar.relIndex J.val).factorization 2 ≤ 2 := by
                  have hle := (Nat.factorization_le_iff_dvd Subgroup.index_ne_zero_of_finite (by decide : 12 ≠ 0)).mpr hd12 2
                  have h12 : (12 : ℕ).factorization 2 = 2 :=
                    nat_factorization_eq Nat.prime_two (by decide) (by decide) (by decide)
                  change (Hbar.relIndex J.val).factorization 2 ≤ _ at hle; omega
                have hpow : 2 ^ (Hbar.relIndex J.val).factorization 2 ≤ 4 := by
                  calc 2 ^ _ ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) hfac
                    _ = 4 := by norm_num
                dsimp only [fK]; omega
          _ ≤ 15 := by rw [Finset.sum_const, smul_eq_mul]; omega
      have sH : (∑ J ∈ S_H, fK J) ≤ 18 := by
        have hSH_le : S_H.card ≤ 6 := by
          let e : {J : {J : Subgroup (G ⧸ K) // Hbar ≤ J} // ¬ J.val ≤ Mbar ∧ J.val ⊓ Mbar = Hbar} →
              {L : Subgroup (G ⧸ K) // L ⊓ Mbar = Hbar ∧ ¬ L ≤ Mbar} := fun J => ⟨J.val.val, J.property.2, J.property.1⟩
          have he : Function.Injective e := fun a b h => Subtype.ext (Subtype.ext (congrArg (fun x => x.val) h))
          rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
          refine (Nat.card_le_card_of_injective e he).trans ?_
          have h := normal_prime_index_fiber_le_normalizer Mbar Nat.prime_two hMbar_idx Hbar hHMbar
          have hm := Subgroup.relIndex_mul_relIndex Hbar (Subgroup.normalizer (Hbar : Set (G ⧸ K)) ⊓ Mbar) Mbar
            (le_inf Subgroup.le_normalizer hHMbar) inf_le_right
          have hHrel6 : Hbar.relIndex Mbar = 6 := by
            have hm2 := (Hbar.subgroupOf Mbar).card_mul_index
            rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hHMbar).toEquiv, hHbar2, hMbar12] at hm2
            change 2 * Hbar.relIndex Mbar = 12 at hm2; omega
          have hpos : 0 < (Subgroup.normalizer (Hbar : Set (G ⧸ K)) ⊓ Mbar).relIndex Mbar :=
            Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
          rw [hHrel6] at hm; nlinarith
        calc (∑ J ∈ S_H, fK J) ≤ ∑ _J ∈ S_H, 3 := Finset.sum_le_sum fun J hJ => by
                have hJprop := (Finset.mem_filter.mp hJ).2
                have hrel2 := (le_normalizer_and_relIndex_of_inf_eq Mbar Nat.prime_two hMbar_idx hJprop.2 hJprop.1).2
                have h := hfib_K J
                have h2f : (2 : ℕ).factorization 2 = 1 :=
                  nat_factorization_eq Nat.prime_two (by decide) (by decide) (by decide)
                rw [hrel2, h2f, pow_one] at h; exact h
          _ ≤ 18 := by rw [Finset.sum_const, smul_eq_mul]; omega
      omega
  · -- (48, 2), n_3 = 16: unique Sylow 2-subgroup P ⊴ G (P.index = 3) => case_24_of_normal_index3!
    obtain ⟨P, hPnorm, _, hPidx⟩ :=
      unique_sylow2_of_max_sylow_odd (G := G) h3 (by decide) hG48 ⟨4, by norm_num⟩ h16
    exact case_24_of_normal_index3 P H hPidx (le_normal_prime_index_of_min_trans h3 hPidx hmin) hH hnot

private lemma case_24_min_trans_72 {G : Type} [Group G] [Finite G] [Group.IsSolvable G]
    (H : Subgroup G) (hG72 : Nat.card G = 72) (hH : H.index = 24) (hH3 : Nat.card H = 3)
    (hnot : ¬ H.Normal) :
    Nat.card {K : Subgroup G // H ≤ K} ≤ 54 := by
  classical
  have h3 : Nat.Prime 3 := by decide
  let : Fact (Nat.Prime 3) := ⟨h3⟩
  have hn3_dvd : Nat.card (Sylow 3 G) ∣ 8 := by
    obtain ⟨Q₀⟩ := (inferInstance : Nonempty (Sylow 3 G))
    have h1 : Nat.card (Sylow 3 G) ∣ 72 := hG72 ▸ (Q₀.card_eq_index_normalizer ▸ Subgroup.index_dvd_card _)
    have hcop : Nat.Coprime (Nat.card (Sylow 3 G)) 3 :=
      (h3.coprime_iff_not_dvd.mpr (not_dvd_card_sylow 3 G)).symm
    exact (hcop.pow_right 2).dvd_of_dvd_mul_right (show Nat.card (Sylow 3 G) ∣ 8 * 3 ^ 2 from h1)
  have hn3_mod : Nat.card (Sylow 3 G) ≡ 1 [MOD 3] := card_sylow_modEq_one 3 G
  have hn3_cases : Nat.card (Sylow 3 G) = 1 ∨ Nat.card (Sylow 3 G) = 4 := by
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (show Nat.card (Sylow 3 G) ∣ 2 ^ 3 from hn3_dvd)
    interval_cases k
    · left; exact hk
    · exfalso; rw [hk] at hn3_mod; revert hn3_mod; decide
    · right; exact hk
    · exfalso; rw [hk] at hn3_mod; revert hn3_mod; decide
  rcases hn3_cases with h1 | h4
  · -- n_3 = 1: unique P ⊴ G (|P| = 9, abelian), H < P!
    -- Split K ∈ [H, G] into P ≤ K (≤ |Subgroup(G/P)| ≤ 16) and ¬ P ≤ K (K ⊓ P = H => K ≤ N_G(H) < G, |[H, N_G(H)]| ≤ 16) => ≤ 32 ≤ 54!
    let P0 : Sylow 3 G := default
    let P : Subgroup G := (P0 : Subgroup G)
    have hPnorm : P.Normal := by
      apply Subgroup.normalizer_eq_top_iff.mp
      change Subgroup.normalizer (P0 : Set G) = ⊤
      apply Subgroup.index_eq_one.mp
      rw [← P0.card_eq_index_normalizer, h1]
    have hP9 : Nat.card P = 9 := by
      rw [P0.card_eq_multiplicity, hG72,
        nat_factorization_eq (k := 2) h3 (by decide) (by decide) (by decide)]; norm_num
    have : IsMulCommutative P := isMulCommutative_of_card_sq_prime h3 (by norm_num; exact hP9)
    have hHP : H ≤ P := by
      have hHp : IsPGroup 3 H := IsPGroup.iff_card.mpr ⟨1, by rw [hH3, pow_one]⟩
      obtain ⟨Q, hHQ⟩ := hHp.exists_le_sylow
      have : Subsingleton (Sylow 3 G) := Finite.card_le_one_iff_subsingleton.mp h1.le
      have hQP : (Q : Subgroup G) = P := congrArg (fun S : Sylow 3 G => (S : Subgroup G)) (Subsingleton.elim Q P0)
      exact hQP ▸ hHQ
    let T1 := {K : Subgroup G // H ≤ K ∧ P ≤ K}
    let T2 := {K : Subgroup G // H ≤ K ∧ ¬ P ≤ K}
    have hsplit : Nat.card {K : Subgroup G // H ≤ K} = Nat.card T1 + Nat.card T2 := by
      let e : {K : Subgroup G // H ≤ K} ≃ T1 ⊕ T2 :=
        { toFun := fun K => if h : P ≤ K.val then Sum.inl ⟨K.val, K.property, h⟩ else Sum.inr ⟨K.val, K.property, h⟩
          invFun := Sum.elim (fun K => ⟨K.val, K.property.1⟩) (fun K => ⟨K.val, K.property.1⟩)
          left_inv := fun K => by by_cases h : P ≤ K.val <;> simp [h]
          right_inv := fun s => by rcases s with ⟨K, _, h⟩ | ⟨K, _, h⟩ <;> simp [h] }
      rw [Nat.card_congr e, Nat.card_sum]
    have hT1 : Nat.card T1 ≤ 16 := by
      let π := QuotientGroup.mk' P
      let g : T1 → {J : Subgroup (G ⧸ P) // (⊥ : Subgroup (G ⧸ P)) ≤ J} := fun K => ⟨K.val.map π, bot_le⟩
      have hg : Function.Injective g := fun a b h => by
        have h1 := congrArg (Subgroup.comap π) (congrArg Subtype.val h)
        rw [Subgroup.comap_map_eq, Subgroup.comap_map_eq, QuotientGroup.ker_mk',
          sup_eq_left.mpr a.property.2, sup_eq_left.mpr b.property.2] at h1
        exact Subtype.ext h1
      have hGP8 : (⊥ : Subgroup (G ⧸ P)).index = 8 := by
        rw [Subgroup.index_bot]; have := P.card_mul_index; rw [hP9, hG72] at this; change P.index = 8; omega
      exact (Nat.card_le_card_of_injective g hg).trans (card_interval_8 (⊥ : Subgroup (G ⧸ P)) hGP8).2.2
    have hT2 : Nat.card T2 ≤ 16 := by
      let N := Subgroup.normalizer (H : Set G)
      have hHN : H ≤ N := Subgroup.le_normalizer
      have hNne : N ≠ ⊤ := fun h => hnot (Subgroup.normalizer_eq_top_iff.mp h)
      have hPleN : P ≤ N := fun p hp => Subgroup.mem_normalizer_iff.mpr fun h => by
        have hcomm (y : G) (hy : y ∈ P) : p * y * p⁻¹ = y := by
          have h1 := congrArg Subtype.val (isMulCommutative_iff.mp (inferInstance : IsMulCommutative P) ⟨p, hp⟩ ⟨y, hy⟩)
          change p * y = y * p at h1; rw [h1]; group
        constructor
        · intro hh; rw [hcomm h (hHP hh)]; exact hh
        · intro hconj
          have hhP : h ∈ P := by
            have : h = p⁻¹ * (p * h * p⁻¹) * p := by group
            rw [this]; exact by simpa using hPnorm.conj_mem _ (hHP hconj) p⁻¹
          rwa [hcomm h hhP] at hconj
      have hKleN (K : T2) : K.val ≤ N := by
        have hKP_eq : K.val ⊓ P = H := by
          have hd : Nat.card (K.val ⊓ P : Subgroup G) ∣ 9 := hP9 ▸ Subgroup.card_dvd_of_le inf_le_right
          have h3dvd : 3 ∣ Nat.card (K.val ⊓ P : Subgroup G) := hH3 ▸ Subgroup.card_dvd_of_le (le_inf K.property.1 hHP)
          have hne9 : Nat.card (K.val ⊓ P : Subgroup G) ≠ 9 := fun h9 =>
            K.property.2 ((Subgroup.eq_of_le_of_card_ge (inf_le_right : K.val ⊓ P ≤ P) (by rw [h9, hP9])).symm.trans_le inf_le_left)
          obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow h3).mp
            (show Nat.card (K.val ⊓ P : Subgroup G) ∣ 3 ^ 2 from by rw [show (3 : ℕ) ^ 2 = 9 by norm_num]; exact hd)
          interval_cases k
          · rw [hk] at h3dvd; exact absurd h3dvd (by decide)
          · exact (Subgroup.eq_of_le_of_card_ge (le_inf K.property.1 hHP) (by rw [hk, pow_one, hH3])).symm
          · exfalso; exact hne9 (by simpa using hk)
        intro k hk; rw [Subgroup.mem_normalizer_iff]; intro h; rw [← hKP_eq]
        constructor
        · intro hh; exact ⟨K.val.mul_mem (K.val.mul_mem hk hh.1) (K.val.inv_mem hk), hPnorm.conj_mem h hh.2 k⟩
        · intro hconj
          have heq : h = k⁻¹ * (k * h * k⁻¹) * k := by group
          rw [heq]; exact ⟨K.val.mul_mem (K.val.mul_mem (K.val.inv_mem hk) hconj.1) hk,
            by simpa using hPnorm.conj_mem _ hconj.2 k⁻¹⟩
      -- Pass to N ⧸ H.subgroupOf N! Its order is |N| / 3 ∈ {3, 6, 12}, so |Subgroup| ≤ 16!
      let HN : Subgroup N := H.subgroupOf N
      have : HN.Normal := Subgroup.normal_in_normalizer
      let πH := QuotientGroup.mk' HN
      let g : T2 → Subgroup (N ⧸ HN) := fun K => (K.val.subgroupOf N).map πH
      have hg : Function.Injective g := fun a b h => by
        have h1 := congrArg (Subgroup.comap πH) h
        rw [Subgroup.comap_map_eq, Subgroup.comap_map_eq, QuotientGroup.ker_mk',
          sup_eq_left.mpr (Subgroup.subgroupOf_mono N a.property.1),
          sup_eq_left.mpr (Subgroup.subgroupOf_mono N b.property.1)] at h1
        have hinf := Subgroup.subgroupOf_inj.mp h1
        rw [inf_eq_left.mpr (hKleN a), inf_eq_left.mpr (hKleN b)] at hinf
        exact Subtype.ext hinf
      refine (Nat.card_le_card_of_injective g hg).trans ?_
      have hNidx_dvd8 : N.index ∣ 8 := by
        have hPidx : P.index = 8 := by have := P.card_mul_index; rw [hP9, hG72] at this; omega
        exact hPidx ▸ Subgroup.index_dvd_of_le hPleN
      have hNidx_ne1 : N.index ≠ 1 := fun h => hNne (Subgroup.index_eq_one.mp h)
      have hNH_card : Nat.card (N ⧸ HN) * (3 * N.index) = 72 := by
        have h1 := HN.card_mul_index
        have h2 := N.card_mul_index
        have hHN3 : Nat.card HN = 3 := by
          rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hHN).toEquiv, hH3]
        rw [hHN3] at h1; rw [hG72] at h2; change 3 * Nat.card (N ⧸ HN) = Nat.card N at h1; nlinarith
      obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
        (show N.index ∣ 2 ^ 3 from by rw [show (2 : ℕ) ^ 3 = 8 by norm_num]; exact hNidx_dvd8)
      interval_cases k
      · exact absurd hk hNidx_ne1
      · rw [hk, pow_one] at hNH_card; exact card_subgroup_order12 (by omega)
      · rw [hk] at hNH_card
        have hb := card_subgroup_pq_le Nat.prime_two h3 (by decide) (by omega : Nat.card (N ⧸ HN) = 2 * 3)
        exact (by simpa using hb : Nat.card (Subgroup (N ⧸ HN)) ≤ 6).trans (by omega)
      · rw [hk] at hNH_card
        let e0 : Subgroup (N ⧸ HN) ≃ {K : Subgroup (N ⧸ HN) // (⊥ : Subgroup (N ⧸ HN)) ≤ K} :=
          { toFun := fun K => ⟨K, bot_le⟩, invFun := fun K => K.val, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        rw [Nat.card_congr e0, card_interval_prime (⊥ : Subgroup (N ⧸ HN)) h3 (by rw [Subgroup.index_bot]; omega)]; omega
    omega
  · -- (72, 3), n_3 = 4: Z ⊴ G of order 3, Z ≠ H (as H.normalCore = ⊥), so H ⊓ Z = ⊥ => normal_prime_order_bound_8q!
    obtain ⟨Z, hZnorm, hZ3, _⟩ := order72_n3_4_normal_order3 hG72 h4
    have hHZ : H ⊓ Z = ⊥ := by
      have hd : Nat.card (H ⊓ Z : Subgroup G) ∣ 3 := hZ3 ▸ Subgroup.card_dvd_of_le inf_le_right
      rcases h3.eq_one_or_self_of_dvd _ hd with h1 | h3'
      · exact Subgroup.card_eq_one.mp h1
      · exfalso
        have hZeqH : Z = H := (Subgroup.eq_of_le_of_card_ge (inf_le_right : H ⊓ Z ≤ Z) (by rw [h3', hZ3])).symm.trans
          (Subgroup.eq_of_le_of_card_ge (inf_le_left : H ⊓ Z ≤ H) (by rw [h3', hH3]))
        exact hnot (hZeqH ▸ hZnorm)
    have hC2 : (Subgroup.centralizer (Z : Set G)).index ≤ 2 :=
      Nat.le_of_dvd (by decide) (centralizer_normal_and_index_dvd_pred Z h3 hZ3).2
    exact normal_prime_order_bound_8q Z h3 (by decide) hZ3 H hHZ (by omega) hC2

private lemma case_24_min_trans_96_A1 {G : Type} [Group G] [Finite G]
    (P₀ M H : Subgroup G) [hP₀norm : P₀.Normal] [hMnorm : M.Normal]
    (hP₀leM : P₀ ≤ M) (hP₀16 : Nat.card P₀ = 16) (hM2 : M.index = 2) (hP₀relM : (P₀.subgroupOf M).index = 3)
    (hG96 : Nat.card G = 96) (hH4 : Nat.card H = 4) (hnot : ¬ H.Normal)
    (hHM : H ≤ M) (hHP₀ : H ≤ P₀) (hHrel4 : (H.subgroupOf P₀).index = 4)
    (hHnormP₀ : (H.subgroupOf P₀).Normal) :
    Nat.card {K : Subgroup G // H ≤ K} ≤ 54 := by
  classical
  have h3 : Nat.Prime 3 := by decide
  let : Fact (Nat.Prime 3) := ⟨h3⟩
  -- G / P₀ has order 6 and NO normal index-3 subgroup => 3 subgroups of order 2 (M₁/P₀, M₂/P₀, M₃/P₀)!
  --   J = ⊥ (K ≤ P₀): ≤ 5
  --   J = M/P₀ (K ≤ M, K ≰ P₀): ≤ 1 + 3 + 4 = 8
  --   J of order 2 (3 of them): at most ONE normalizes H (≤ 11), the other two have f_out(H) = 0 (≤ 7 each) => ≤ 25!
  --   J = ⊤: normalClosure H ≤ K, |W| ∈ {8, 16} => [G : W] ∈ {6, 12} => |[W, G]| ≤ 16!
  -- Total ≤ 5 + 8 + 25 + 16 = 54!!
  let π₀ := QuotientGroup.mk' P₀
  have hGP₀6 : Nat.card (G ⧸ P₀) = 6 := by have := P₀.card_mul_index; rw [hP₀16, hG96] at this; change P₀.index = 6; omega
  have hMbar_card : Nat.card (M.map π₀) = 3 := by
    have hcomap : (M.map π₀).comap π₀ = M := by rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr hP₀leM]
    have hidx : (M.map π₀).index = 2 := by
      rw [← Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective P₀), hcomap, hM2]
    have := (M.map π₀).card_mul_index; rw [hidx, hGP₀6] at this; omega
  let : Fintype (Subgroup (G ⧸ P₀)) := Fintype.ofFinite _
  let : ∀ J : Subgroup (G ⧸ P₀), Fintype {K : Subgroup G // H ≤ K ∧ K.map π₀ = J} := fun _ => Fintype.ofFinite _
  let eJ : {K : Subgroup G // H ≤ K} ≃ (J : Subgroup (G ⧸ P₀)) × {K : Subgroup G // H ≤ K ∧ K.map π₀ = J} :=
    { toFun := fun K => ⟨K.val.map π₀, ⟨K.val, K.property, rfl⟩⟩
      invFun := fun ⟨_, K⟩ => ⟨K.val, K.property.1⟩
      left_inv := fun _ => rfl
      right_inv := fun ⟨J, ⟨K, hHK, hmap⟩⟩ => by subst hmap; rfl }
  rw [Nat.card_congr eJ, Nat.card_eq_fintype_card, Fintype.card_sigma]
  let J1 := Finset.univ.filter (fun J : Subgroup (G ⧸ P₀) => Nat.card J = 1)
  let J2 := Finset.univ.filter (fun J : Subgroup (G ⧸ P₀) => Nat.card J = 2)
  let J3 := Finset.univ.filter (fun J : Subgroup (G ⧸ P₀) => Nat.card J = 3)
  let J6 := Finset.univ.filter (fun J : Subgroup (G ⧸ P₀) => Nat.card J = 6)
  have hJ_opts (J : Subgroup (G ⧸ P₀)) :
      Nat.card J = 1 ∨ Nat.card J = 2 ∨ Nat.card J = 3 ∨ Nat.card J = 6 := by
    have hd : Nat.card J ∣ 6 := hGP₀6 ▸ Subgroup.card_subgroup_dvd_card J
    have hle := Nat.le_of_dvd (by decide) hd; have hpos : 0 < Nat.card J := Nat.card_pos
    interval_cases h : Nat.card J
    · left; rfl
    · right; left; rfl
    · right; right; left; rfl
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · right; right; right; rfl
  have hunion : J1 ∪ J2 ∪ J3 ∪ J6 = Finset.univ := by
    ext J; simp only [J1, J2, J3, J6, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases hJ_opts J with h | h | h | h <;> simp [h]
  have d1 : Disjoint J1 J2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have d2 : Disjoint (J1 ∪ J2) J3 := by
    rw [Finset.disjoint_left]; intro J hJ hJ3
    simp only [J1, J2, J3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hJ hJ3; omega
  have d3 : Disjoint (J1 ∪ J2 ∪ J3) J6 := by
    rw [Finset.disjoint_left]; intro J hJ hJ6
    simp only [J1, J2, J3, J6, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hJ hJ6; omega
  rw [← hunion, Finset.sum_union d3, Finset.sum_union d2, Finset.sum_union d1]
  let fJ (J : Subgroup (G ⧸ P₀)) : ℕ := Fintype.card {K : Subgroup G // H ≤ K ∧ K.map π₀ = J}
  change (∑ J ∈ J1, fJ J) + (∑ J ∈ J2, fJ J) + (∑ J ∈ J3, fJ J) + (∑ J ∈ J6, fJ J) ≤ _
  -- Bucket J1 (J = ⊥, K ≤ P₀): ≤ 5
  have s1 : (∑ J ∈ J1, fJ J) ≤ 5 := by
    have hc1 : J1.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb =>
      (Subgroup.card_eq_one.mp (Finset.mem_filter.mp ha).2).trans (Subgroup.card_eq_one.mp (Finset.mem_filter.mp hb).2).symm
    calc (∑ J ∈ J1, fJ J) ≤ ∑ _J ∈ J1, 5 := Finset.sum_le_sum fun J hJ => by
            dsimp only [fJ]; rw [← Nat.card_eq_fintype_card]
            have hJbot : J = ⊥ := Subgroup.card_eq_one.mp (Finset.mem_filter.mp hJ).2
            let g : {K : Subgroup G // H ≤ K ∧ K.map π₀ = J} → {U : Subgroup P₀ // H.subgroupOf P₀ ≤ U} :=
              fun K => ⟨K.val.subgroupOf P₀, Subgroup.subgroupOf_mono P₀ K.property.1⟩
            have hKle (K : {K : Subgroup G // H ≤ K ∧ K.map π₀ = J}) : K.val ≤ P₀ := fun x hx => by
              have hmem : π₀ x ∈ (⊥ : Subgroup (G ⧸ P₀)) := by
                rw [← hJbot, ← K.property.2]; exact Subgroup.mem_map_of_mem π₀ hx
              exact (QuotientGroup.eq_one_iff x).mp (Subgroup.mem_bot.mp hmem)
            have hg : Function.Injective g := fun a b h => by
              have hsub := Subgroup.subgroupOf_inj.mp (congrArg Subtype.val h)
              rw [inf_eq_left.mpr (hKle a), inf_eq_left.mpr (hKle b)] at hsub; exact Subtype.ext hsub
            exact (Nat.card_le_card_of_injective g hg).trans
              (card_interval_p2 (H.subgroupOf P₀) Nat.prime_two (by rw [hHrel4]; norm_num)).2
      _ ≤ 5 := by rw [Finset.sum_const, smul_eq_mul]; omega
  -- Bucket J3 (unique J = M.map π₀, K ≤ M ∧ ¬ K ≤ P₀): ≤ 1 + 3 + 4 = 8!
  have s3 : (∑ J ∈ J3, fJ J) ≤ 8 := by
    have hc3 : J3.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
      have hfac3 : (Nat.card (G ⧸ P₀)).factorization 3 = 1 := by
        rw [hGP₀6]; exact nat_factorization_eq h3 (by decide) (by decide) (by decide)
      have hn3_1 : Nat.card (Sylow 3 (G ⧸ P₀)) = 1 := by
        obtain ⟨S0⟩ := (inferInstance : Nonempty (Sylow 3 (G ⧸ P₀)))
        have hd : Nat.card (Sylow 3 (G ⧸ P₀)) ∣ 2 := by
          have h1 : Nat.card (Sylow 3 (G ⧸ P₀)) ∣ 6 := hGP₀6 ▸ (S0.card_eq_index_normalizer ▸ Subgroup.index_dvd_card _)
          exact (h3.coprime_iff_not_dvd.mpr (not_dvd_card_sylow 3 (G ⧸ P₀))).symm.dvd_of_dvd_mul_right (show _ ∣ 2 * 3 from h1)
        have hmod := card_sylow_modEq_one 3 (G ⧸ P₀)
        have hle := Nat.le_of_dvd (by decide) hd; have hpos : 0 < Nat.card (Sylow 3 (G ⧸ P₀)) := Nat.card_pos
        interval_cases h : Nat.card (Sylow 3 (G ⧸ P₀))
        · rfl
        · exfalso; revert hmod; decide
      have : Subsingleton (Sylow 3 (G ⧸ P₀)) := Finite.card_le_one_iff_subsingleton.mp hn3_1.le
      exact congrArg (fun S : Sylow 3 (G ⧸ P₀) => (S : Subgroup (G ⧸ P₀)))
        (Subsingleton.elim (Sylow.ofCard a (by rw [(Finset.mem_filter.mp ha).2, hfac3, pow_one]))
          (Sylow.ofCard b (by rw [(Finset.mem_filter.mp hb).2, hfac3, pow_one])))
    calc (∑ J ∈ J3, fJ J) ≤ ∑ _J ∈ J3, 8 := Finset.sum_le_sum fun J hJ => by
            dsimp only [fJ]; rw [← Nat.card_eq_fintype_card]
            have hJeqM : J = M.map π₀ := by
              have hmemM : M.map π₀ ∈ J3 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hMbar_card⟩
              exact Finset.card_le_one.mp hc3 J hJ (M.map π₀) hmemM
            -- Map {K | H ≤ K ∧ K.map π₀ = M.map π₀} injectively into {L : Subgroup M // H.subgroupOf M ≤ L ∧ ¬ L ≤ P₀.subgroupOf M}!
            have hKleM (K : Subgroup G) (hmap : K.map π₀ = J) : K ≤ M := fun x hx => by
              have h1 : π₀ x ∈ M.map π₀ := hJeqM ▸ hmap ▸ Subgroup.mem_map_of_mem π₀ hx
              have hcomap : (M.map π₀).comap π₀ = M := by rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr hP₀leM]
              exact hcomap ▸ h1
            have hnotP₀ (K : Subgroup G) (hmap : K.map π₀ = J) : ¬ K ≤ P₀ := fun hle => by
              have hbot : K.map π₀ = ⊥ := eq_bot_iff.mpr (by rintro _ ⟨x, hx, rfl⟩; exact (QuotientGroup.eq_one_iff x).mpr (hle hx))
              have h1 := (Finset.mem_filter.mp hJ).2; rw [← hmap, hbot, Subgroup.card_bot] at h1; omega
            let : Fintype {U : Subgroup M // H.subgroupOf M ≤ U ∧ U ≤ P₀.subgroupOf M} := Fintype.ofFinite _
            let : ∀ U : {U : Subgroup M // H.subgroupOf M ≤ U ∧ U ≤ P₀.subgroupOf M},
                Fintype {L : Subgroup M // L ⊓ P₀.subgroupOf M = U.val ∧ ¬ L ≤ P₀.subgroupOf M} := fun _ => Fintype.ofFinite _
            let f : {K : Subgroup G // H ≤ K ∧ K.map π₀ = J} →
                (U : {U : Subgroup M // H.subgroupOf M ≤ U ∧ U ≤ P₀.subgroupOf M}) ×
                  {L : Subgroup M // L ⊓ P₀.subgroupOf M = U.val ∧ ¬ L ≤ P₀.subgroupOf M} := fun K =>
              ⟨⟨K.val.subgroupOf M ⊓ P₀.subgroupOf M, le_inf (Subgroup.subgroupOf_mono M K.property.1) (Subgroup.subgroupOf_mono M hHP₀), inf_le_right⟩,
               ⟨K.val.subgroupOf M, rfl, fun hle => hnotP₀ K.val K.property.2 (fun x hx => hle (show (⟨x, hKleM K.val K.property.2 hx⟩ : M) ∈ K.val.subgroupOf M from hx))⟩⟩
            have hf : Function.Injective f := fun a b h => by
              have h2 := congrArg (fun x : (U : {U : Subgroup M // H.subgroupOf M ≤ U ∧ U ≤ P₀.subgroupOf M}) ×
                  {L : Subgroup M // L ⊓ P₀.subgroupOf M = U.val ∧ ¬ L ≤ P₀.subgroupOf M} => x.2.val) h
              have hsub := Subgroup.subgroupOf_inj.mp h2
              rw [inf_eq_left.mpr (hKleM a.val a.property.2), inf_eq_left.mpr (hKleM b.val b.property.2)] at hsub
              exact Subtype.ext hsub
            refine (Nat.card_le_card_of_injective f hf).trans ?_
            rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
            have hP₀normM : (P₀.subgroupOf M).Normal := Subgroup.Normal.subgroupOf hP₀norm M
            -- Transfer sum to U ∈ [H.subgroupOf P₀, P₀] via index ∈ {1, 2, 4}: 1 + 3*1 + 4 = 8!
            let PM := P₀.subgroupOf M
            let HM := H.subgroupOf M
            have hHM_rel4 : HM.relIndex PM = 4 := by
              let eP : PM ≃* P₀ := Subgroup.subgroupOfEquivOfLe hP₀leM
              have hmap : (HM.subgroupOf PM).map eP.toMonoidHom = H.subgroupOf P₀ := by
                ext ⟨x, hx⟩; simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, MulEquiv.coe_toMonoidHom, eP,
                  subgroupOfEquivOfLe_apply', HM]
                exact ⟨fun ⟨⟨⟨y, _⟩, _⟩, ha, hax⟩ => by have : y = x := congrArg Subtype.val hax; subst this; exact ha, fun hxH => ⟨⟨⟨x, hP₀leM hx⟩, hx⟩, hxH, rfl⟩⟩
              change (HM.subgroupOf PM).index = 4
              exact (Subgroup.index_map_equiv _ eP).symm.trans (by change (Subgroup.map eP.toMonoidHom _).index = _; rw [hmap]; exact hHrel4)
            let A1 := Finset.univ.filter (fun U : {U : Subgroup M // HM ≤ U ∧ U ≤ PM} => U.val.relIndex PM = 1)
            let A2 := Finset.univ.filter (fun U : {U : Subgroup M // HM ≤ U ∧ U ≤ PM} => U.val.relIndex PM = 2)
            let A4 := Finset.univ.filter (fun U : {U : Subgroup M // HM ≤ U ∧ U ≤ PM} => U.val.relIndex PM = 4)
            have ha_opts (U : {U : Subgroup M // HM ≤ U ∧ U ≤ PM}) :
                U.val.relIndex PM = 1 ∨ U.val.relIndex PM = 2 ∨ U.val.relIndex PM = 4 := by
              have hm := Subgroup.relIndex_mul_relIndex HM U.val PM U.property.1 U.property.2
              rw [hHM_rel4] at hm
              obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (show U.val.relIndex PM ∣ 2 ^ 2 from ⟨HM.relIndex U.val, by linarith⟩)
              interval_cases k <;> norm_num at hk <;> simp [hk]
            have ha_union : A1 ∪ A2 ∪ A4 = Finset.univ := by
              ext U; simp only [A1, A2, A4, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
              rcases ha_opts U with h | h | h <;> simp [h]
            have ha_d1 : Disjoint A1 A2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
            have ha_d2 : Disjoint (A1 ∪ A2) A4 := by
              rw [Finset.disjoint_left]; intro U hU hU4
              simp only [A1, A2, A4, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hU hU4; omega
            rw [← ha_union, Finset.sum_union ha_d2, Finset.sum_union ha_d1]
            let fUM (U : {U : Subgroup M // HM ≤ U ∧ U ≤ PM}) : ℕ :=
              Fintype.card {L : Subgroup M // L ⊓ PM = U.val ∧ ¬ L ≤ PM}
            change (∑ U ∈ A1, fUM U) + (∑ U ∈ A2, fUM U) + (∑ U ∈ A4, fUM U) ≤ _
            have hfibM (U : {U : Subgroup M // HM ≤ U ∧ U ≤ PM}) :
                fUM U ≤ if U.val.relIndex PM ≤ 2 then 1 else 4 := by
              dsimp only [fUM]; rw [← Nat.card_eq_fintype_card]
              have hm1 := Subgroup.relIndex_mul_relIndex HM U.val PM U.property.1 U.property.2
              have hm2 := Subgroup.relIndex_mul_relIndex U.val (Subgroup.normalizer (U.val : Set M) ⊓ PM) PM
                (le_inf Subgroup.le_normalizer U.property.2) inf_le_right
              rw [hHM_rel4] at hm1
              have hd4 : U.val.relIndex (Subgroup.normalizer (U.val : Set M) ⊓ PM) ∣ 4 :=
                dvd_trans ⟨_, hm2.symm⟩ ⟨HM.relIndex U.val, by linarith⟩
              have hndvd3 : ¬ 3 ∣ U.val.relIndex (Subgroup.normalizer (U.val : Set M) ⊓ PM) := fun h =>
                (by decide : ¬ 3 ∣ 4) (h.trans hd4)
              rcases normal_prime_index_fiber_sylow PM h3 hP₀relM U.val U.property.2 hndvd3 with h0 | ⟨n, hle, hdn, hmod⟩
              · split_ifs <;> omega
              · have hn4 : n ∣ 4 := hdn.trans hd4
                have hnle_U : n ≤ U.val.relIndex PM :=
                  (Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) hdn).trans
                    (Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) ⟨_, hm2.symm⟩)
                have hnle4 := Nat.le_of_dvd (by decide) hn4
                have hnpos : 0 < n := Nat.pos_of_ne_zero (fun h0 => by rw [h0] at hn4; revert hn4; decide)
                interval_cases n
                · split_ifs <;> omega
                · exfalso; revert hmod; decide
                · exfalso; revert hn4; decide
                · split_ifs with h2 <;> [omega; exact hle]
            have hA1 : A1.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => Subtype.ext (
              (le_antisymm a.property.2 (Subgroup.relIndex_eq_one.mp (Finset.mem_filter.mp ha).2)).trans
                (le_antisymm b.property.2 (Subgroup.relIndex_eq_one.mp (Finset.mem_filter.mp hb).2)).symm)
            have hA4 : A4.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => Subtype.ext (by
              have haH : a.val = HM := by
                have hm := Subgroup.relIndex_mul_relIndex HM a.val PM a.property.1 a.property.2
                rw [(Finset.mem_filter.mp ha).2, hHM_rel4] at hm; exact le_antisymm (Subgroup.relIndex_eq_one.mp (by omega)) a.property.1
              have hbH : b.val = HM := by
                have hm := Subgroup.relIndex_mul_relIndex HM b.val PM b.property.1 b.property.2
                rw [(Finset.mem_filter.mp hb).2, hHM_rel4] at hm; exact le_antisymm (Subgroup.relIndex_eq_one.mp (by omega)) b.property.1
              exact haH.trans hbH.symm)
            have hA2 : A2.card ≤ 3 := by
              let e2' : {U : {U : Subgroup M // HM ≤ U ∧ U ≤ PM} // U.val.relIndex PM = 2} ≃
                  {U : Subgroup PM // HM.subgroupOf PM ≤ U ∧ U.index = 2} :=
                { toFun := fun x => ⟨x.val.val.subgroupOf PM, Subgroup.subgroupOf_mono PM x.val.property.1, x.property⟩
                  invFun := fun x => ⟨(intervalSubgroupOfEquiv PM HM (Subgroup.subgroupOf_mono M hHP₀)).symm ⟨x.val, x.property.1⟩, by
                    have : ((intervalSubgroupOfEquiv PM HM (Subgroup.subgroupOf_mono M hHP₀)).symm ⟨x.val, x.property.1⟩).val.subgroupOf PM = x.val :=
                      congrArg Subtype.val ((intervalSubgroupOfEquiv PM HM (Subgroup.subgroupOf_mono M hHP₀)).right_inv ⟨x.val, x.property.1⟩)
                    change (((intervalSubgroupOfEquiv PM HM (Subgroup.subgroupOf_mono M hHP₀)).symm ⟨x.val, x.property.1⟩).val.subgroupOf PM).index = 2
                    rw [this]; exact x.property.2⟩
                  left_inv := fun x => Subtype.ext ((intervalSubgroupOfEquiv PM HM (Subgroup.subgroupOf_mono M hHP₀)).left_inv x.val)
                  right_inv := fun x => Subtype.ext (by
                    change ((intervalSubgroupOfEquiv PM HM (Subgroup.subgroupOf_mono M hHP₀)).toFun ((intervalSubgroupOfEquiv PM HM (Subgroup.subgroupOf_mono M hHP₀)).invFun ⟨x.val, x.property.1⟩)).val = x.val
                    rw [(intervalSubgroupOfEquiv PM HM (Subgroup.subgroupOf_mono M hHP₀)).right_inv]) }
              rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr e2']
              exact (card_interval_p2 (HM.subgroupOf PM) Nat.prime_two (by rw [show (HM.subgroupOf PM).index = 4 from hHM_rel4]; norm_num)).1
            have sa1 : (∑ U ∈ A1, fUM U) ≤ 1 := by
              calc (∑ U ∈ A1, fUM U) ≤ ∑ _U ∈ A1, 1 := Finset.sum_le_sum fun U hU => by
                      have := hfibM U; rw [if_pos (by have := (Finset.mem_filter.mp hU).2; omega)] at this; exact this
                _ ≤ 1 := by rw [Finset.sum_const, smul_eq_mul]; omega
            have sa2 : (∑ U ∈ A2, fUM U) ≤ 3 := by
              calc (∑ U ∈ A2, fUM U) ≤ ∑ _U ∈ A2, 1 := Finset.sum_le_sum fun U hU => by
                      have := hfibM U; rw [if_pos (by have := (Finset.mem_filter.mp hU).2; omega)] at this; exact this
                _ ≤ 3 := by rw [Finset.sum_const, smul_eq_mul]; omega
            have sa4 : (∑ U ∈ A4, fUM U) ≤ 4 := by
              calc (∑ U ∈ A4, fUM U) ≤ ∑ _U ∈ A4, 4 := Finset.sum_le_sum fun U _ => by
                      have := hfibM U; split_ifs at this <;> omega
                _ ≤ 4 := by rw [Finset.sum_const, smul_eq_mul]; omega
            omega
      _ ≤ 8 := by rw [Finset.sum_const, smul_eq_mul]; omega
  -- Bucket J2 (at most 3 subgroups of order 2 in G/P₀):
  -- For each J ∈ J2, let M_J := J.comap π₀ (|M_J| = 32, P₀ ⊴ M_J of index 2).
  --   At most ONE J ∈ J2 has M_J ≤ N_G(H) (since two distinct index-3 subgroups generate G, contradicting ¬ H.Normal!).
  --   If M_J ≤ N_G(H): ≤ sum_index_interval_4 = 11.
  --   If ¬ M_J ≤ N_G(H): f_out(H) = 0 in M_J (since H ⊴ P₀!), saving 4 => ≤ 11 - 4 = 7!
  -- Total for J2 ≤ 11 + 7 + 7 = 25!
  have s2 : (∑ J ∈ J2, fJ J) ≤ 25 := by
    have hJ2_card : J2.card ≤ 3 := by
      have hfac2 : (Nat.card (G ⧸ P₀)).factorization 2 = 1 := by
        rw [hGP₀6]; exact nat_factorization_eq Nat.prime_two (by decide) (by decide) (by decide)
      let g : {J : Subgroup (G ⧸ P₀) // Nat.card J = 2} → Sylow 2 (G ⧸ P₀) := fun J =>
        Sylow.ofCard J.val (by rw [J.property, hfac2, pow_one])
      have hg : Function.Injective g := fun a b h => Subtype.ext (congrArg (fun S : Sylow 2 (G ⧸ P₀) => (S : Subgroup (G ⧸ P₀))) h)
      have hn2_le3 : Nat.card (Sylow 2 (G ⧸ P₀)) ≤ 3 := by
        obtain ⟨S0⟩ := (inferInstance : Nonempty (Sylow 2 (G ⧸ P₀)))
        have h1 : Nat.card (Sylow 2 (G ⧸ P₀)) ∣ 6 := hGP₀6 ▸ (S0.card_eq_index_normalizer ▸ Subgroup.index_dvd_card _)
        have hcop : Nat.Coprime (Nat.card (Sylow 2 (G ⧸ P₀))) 2 :=
          (Nat.prime_two.coprime_iff_not_dvd.mpr (not_dvd_card_sylow 2 (G ⧸ P₀))).symm
        exact Nat.le_of_dvd (by decide) (hcop.dvd_of_dvd_mul_left (show _ ∣ 2 * 3 from h1))
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      exact (Nat.card_le_card_of_injective g hg).trans hn2_le3
    let J2N := J2.filter (fun J => J.comap π₀ ≤ Subgroup.normalizer (H : Set G))
    let J2O := J2.filter (fun J => ¬ J.comap π₀ ≤ Subgroup.normalizer (H : Set G))
    have hJ2_disj : Disjoint J2N J2O := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hJ2_union : J2N ∪ J2O = J2 := finset_filter_union_not _ _
    have hJ2_card_eq : J2N.card + J2O.card = J2.card := by
      rw [← Finset.card_union_of_disjoint hJ2_disj, hJ2_union]
    have hJ2N_le1 : J2N.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
      by_contra hne
      have ha2 : Nat.card a = 2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
      have hb2 : Nat.card b = 2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
      have ha_idx : (a.comap π₀).index = 3 := by
        rw [Subgroup.index_comap_of_surjective a (QuotientGroup.mk'_surjective P₀)]
        have := a.card_mul_index; rw [ha2, hGP₀6] at this; omega
      have hnotle : ¬ b.comap π₀ ≤ a.comap π₀ := fun hle => by
        have h1 := Subgroup.map_mono (f := π₀) hle
        rw [Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective P₀),
          Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective P₀)] at h1
        exact hne (Subgroup.eq_of_le_of_card_ge h1 (by rw [ha2, hb2])).symm
      have hsup_top : a.comap π₀ ⊔ b.comap π₀ = ⊤ := by
        have hd : (a.comap π₀ ⊔ b.comap π₀).index ∣ 3 := ha_idx ▸ Subgroup.index_dvd_of_le le_sup_left
        rcases h3.eq_one_or_self_of_dvd _ hd with h1 | h3'
        · exact Subgroup.index_eq_one.mp h1
        · exfalso; have heq := subgroup_eq_of_le_of_index_eq le_sup_left (h3'.trans ha_idx.symm)
          exact hnotle (le_sup_right.trans heq.le)
      have htopN : Subgroup.normalizer (H : Set G) = ⊤ :=
        top_le_iff.mp (hsup_top ▸ sup_le (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2)
      exact hnot (Subgroup.normalizer_eq_top_iff.mp htopN)
    have hfib_J2 (J : Subgroup (G ⧸ P₀)) (hJ2 : Nat.card J = 2) :
        fJ J ≤ if J.comap π₀ ≤ Subgroup.normalizer (H : Set G) then 11 else 7 := by
      dsimp only [fJ]; rw [← Nat.card_eq_fintype_card]
      let MJ := J.comap π₀
      have hP₀leMJ : P₀ ≤ MJ := fun p hp => Subgroup.mem_comap.mpr (by
        rw [show π₀ p = (p : G ⧸ P₀) from rfl, (QuotientGroup.eq_one_iff p).mpr hp]; exact J.one_mem)
      have hHleMJ : H ≤ MJ := hHP₀.trans hP₀leMJ
      have hP₀idxMJ : (P₀.subgroupOf MJ).index = 2 := by
        have hMJidx : MJ.index = 3 := by
          rw [Subgroup.index_comap_of_surjective J (QuotientGroup.mk'_surjective P₀)]
          have := J.card_mul_index; rw [hJ2, hGP₀6] at this; omega
        have hP₀idx : P₀.index = 6 := by have := P₀.card_mul_index; rw [hP₀16, hG96] at this; omega
        have hm := Subgroup.relIndex_mul_index hP₀leMJ; rw [hMJidx, hP₀idx] at hm
        change (P₀.subgroupOf MJ).index * 3 = 6 at hm; omega
      have hP₀normMJ : (P₀.subgroupOf MJ).Normal := Subgroup.Normal.subgroupOf hP₀norm MJ
      -- Map {K | H ≤ K ∧ K.map π₀ = J} injectively into {L : Subgroup MJ // H.subgroupOf MJ ≤ L ∧ ¬ L ≤ P₀.subgroupOf MJ}!
      have hKleMJ (K : Subgroup G) (hmap : K.map π₀ = J) : K ≤ MJ := fun x hx => by
        change π₀ x ∈ J; rw [← hmap]; exact Subgroup.mem_map_of_mem π₀ hx
      have hnotP₀ (K : Subgroup G) (hmap : K.map π₀ = J) : ¬ K ≤ P₀ := fun hle => by
        have hbot : K.map π₀ = ⊥ := eq_bot_iff.mpr (by rintro _ ⟨x, hx, rfl⟩; exact (QuotientGroup.eq_one_iff x).mpr (hle hx))
        rw [hbot] at hmap; rw [← hmap, Subgroup.card_bot] at hJ2; omega
      let PM := P₀.subgroupOf MJ
      let HM := H.subgroupOf MJ
      let : Fintype {U : Subgroup MJ // HM ≤ U ∧ U ≤ PM} := Fintype.ofFinite _
      let : ∀ U : {U : Subgroup MJ // HM ≤ U ∧ U ≤ PM},
          Fintype {L : Subgroup MJ // L ⊓ PM = U.val ∧ ¬ L ≤ PM} := fun _ => Fintype.ofFinite _
      let f : {K : Subgroup G // H ≤ K ∧ K.map π₀ = J} →
          (U : {U : Subgroup MJ // HM ≤ U ∧ U ≤ PM}) × {L : Subgroup MJ // L ⊓ PM = U.val ∧ ¬ L ≤ PM} := fun K =>
        ⟨⟨K.val.subgroupOf MJ ⊓ PM, le_inf (Subgroup.subgroupOf_mono MJ K.property.1) (Subgroup.subgroupOf_mono MJ hHP₀), inf_le_right⟩,
         ⟨K.val.subgroupOf MJ, rfl, fun hle => hnotP₀ K.val K.property.2 (fun x hx => hle (show (⟨x, hKleMJ K.val K.property.2 hx⟩ : MJ) ∈ K.val.subgroupOf MJ from hx))⟩⟩
      have hf : Function.Injective f := fun a b h => by
        have h2 := congrArg (fun x : (U : {U : Subgroup MJ // HM ≤ U ∧ U ≤ PM}) × {L : Subgroup MJ // L ⊓ PM = U.val ∧ ¬ L ≤ PM} => x.2.val) h
        have hsub := Subgroup.subgroupOf_inj.mp h2
        rw [inf_eq_left.mpr (hKleMJ a.val a.property.2), inf_eq_left.mpr (hKleMJ b.val b.property.2)] at hsub
        exact Subtype.ext hsub
      refine (Nat.card_le_card_of_injective f hf).trans ?_
      rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
      have hHM_rel4 : (HM.subgroupOf PM).index = 4 := by
        let eP : PM ≃* P₀ := Subgroup.subgroupOfEquivOfLe hP₀leMJ
        have hmap : (HM.subgroupOf PM).map eP.toMonoidHom = H.subgroupOf P₀ := by
          ext ⟨x, hx⟩; simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, MulEquiv.coe_toMonoidHom, eP,
            subgroupOfEquivOfLe_apply', HM]
          exact ⟨fun ⟨⟨⟨y, _⟩, _⟩, ha, hax⟩ => by have : y = x := congrArg Subtype.val hax; subst this; exact ha, fun hxH => ⟨⟨⟨x, hP₀leMJ hx⟩, hx⟩, hxH, rfl⟩⟩
        exact (Subgroup.index_map_equiv _ eP).symm.trans (by change (Subgroup.map eP.toMonoidHom _).index = _; rw [hmap]; exact hHrel4)
      have hfib_le (U : {U : Subgroup MJ // HM ≤ U ∧ U ≤ PM}) :
          Fintype.card {L : Subgroup MJ // L ⊓ PM = U.val ∧ ¬ L ≤ PM} ≤ U.val.relIndex PM := by
        rw [← Nat.card_eq_fintype_card]
        have h1 := normal_prime_index_fiber_le_normalizer PM Nat.prime_two hP₀idxMJ U.val U.property.2
        have hm := Subgroup.relIndex_mul_relIndex U.val (Subgroup.normalizer (U.val : Set MJ) ⊓ PM) PM
          (le_inf Subgroup.le_normalizer U.property.2) inf_le_right
        have hpos : 0 < (Subgroup.normalizer (U.val : Set MJ) ⊓ PM).relIndex PM :=
          Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
        exact h1.trans (by nlinarith)
      let : Fintype {U : Subgroup PM // HM.subgroupOf PM ≤ U} := Fintype.ofFinite _
      have hsum_le11 : (∑ U : {U : Subgroup MJ // HM ≤ U ∧ U ≤ PM}, U.val.relIndex PM) ≤ 11 := by
        rw [Fintype.sum_equiv (intervalSubgroupOfEquiv PM HM (Subgroup.subgroupOf_mono MJ hHP₀))
          (fun U => U.val.relIndex PM) (fun U => U.val.index) (fun _ => rfl)]
        exact sum_index_interval_4 (HM.subgroupOf PM) hHM_rel4
      split_ifs with hnormMJ
      · exact (Finset.sum_le_sum fun U _ => hfib_le U).trans hsum_le11
      · -- ¬ MJ ≤ N_G(H), while H ⊴ P₀ => f_out(HM) = 0 in MJ!
        let H0 : {U : Subgroup MJ // HM ≤ U ∧ U ≤ PM} := ⟨HM, le_rfl, Subgroup.subgroupOf_mono MJ hHP₀⟩
        have hsplit0 : (Finset.univ : Finset {U : Subgroup MJ // HM ≤ U ∧ U ≤ PM}) =
            insert H0 (Finset.univ.erase H0) := (Finset.insert_erase (Finset.mem_univ H0)).symm
        have hzero : Fintype.card {L : Subgroup MJ // L ⊓ PM = H0.val ∧ ¬ L ≤ PM} = 0 := by
          rw [← Nat.card_eq_fintype_card]
          have hPMleN : PM ≤ Subgroup.normalizer (HM : Set MJ) := fun p hp =>
            Subgroup.mem_normalizer_iff.mpr fun h =>
              ⟨fun hh => hHnormP₀.conj_mem ⟨h.val, hHP₀ hh⟩ hh ⟨p.val, hp⟩,
               fun hconj => by
                 have hinv := hHnormP₀.conj_mem ⟨p.val * h.val * p.val⁻¹, hHP₀ hconj⟩ hconj ⟨p.val⁻¹, P₀.inv_mem hp⟩
                 have heq : p.val⁻¹ * (p.val * h.val * p.val⁻¹) * (p.val⁻¹)⁻¹ = h.val := by group
                 change h.val ∈ H; exact heq ▸ hinv⟩
          have hnotHM : ¬ HM.Normal := fun hn => hnormMJ (fun m hm =>
            Subgroup.mem_normalizer_iff.mpr fun h =>
              ⟨fun hh => hn.conj_mem ⟨h, hHleMJ hh⟩ hh ⟨m, hm⟩,
               fun hconj => by
                 have hinv := hn.conj_mem ⟨m * h * m⁻¹, hHleMJ hconj⟩ hconj ⟨m⁻¹, MJ.inv_mem hm⟩
                 have heq : m⁻¹ * (m * h * m⁻¹) * (m⁻¹)⁻¹ = h := by group
                 exact heq ▸ hinv⟩)
          exact normal_prime_index_fiber_zero_of_normal_not_normal PM Nat.prime_two hP₀idxMJ HM
            (Subgroup.subgroupOf_mono MJ hHP₀) hPMleN hnotHM
        rw [hsplit0, Finset.sum_insert (Finset.notMem_erase H0 _)]
        rw [hzero, zero_add]
        have hrest : (∑ U ∈ Finset.univ.erase H0, Fintype.card {L : Subgroup MJ // L ⊓ PM = U.val ∧ ¬ L ≤ PM}) ≤
            ∑ U ∈ Finset.univ.erase H0, U.val.relIndex PM := Finset.sum_le_sum fun U _ => hfib_le U
        have hsum_split : (∑ U : {U : Subgroup MJ // HM ≤ U ∧ U ≤ PM}, U.val.relIndex PM) =
            HM.relIndex PM + ∑ U ∈ Finset.univ.erase H0, U.val.relIndex PM := by
          conv_lhs => rw [hsplit0, Finset.sum_insert (Finset.notMem_erase H0 _)]
        have hHM4 : HM.relIndex PM = 4 := hHM_rel4
        omega
    rw [← hJ2_union, Finset.sum_union hJ2_disj]
    have sN : (∑ J ∈ J2N, fJ J) ≤ J2N.card * 11 := by
      calc (∑ J ∈ J2N, fJ J) ≤ ∑ _J ∈ J2N, 11 := Finset.sum_le_sum fun J hJ => by
              have h := hfib_J2 J (Finset.mem_filter.mp (Finset.mem_filter.mp hJ).1).2
              rw [if_pos (Finset.mem_filter.mp hJ).2] at h; exact h
        _ = J2N.card * 11 := by rw [Finset.sum_const, smul_eq_mul]
    have sO : (∑ J ∈ J2O, fJ J) ≤ J2O.card * 7 := by
      calc (∑ J ∈ J2O, fJ J) ≤ ∑ _J ∈ J2O, 7 := Finset.sum_le_sum fun J hJ => by
              have h := hfib_J2 J (Finset.mem_filter.mp (Finset.mem_filter.mp hJ).1).2
              rw [if_neg (Finset.mem_filter.mp hJ).2] at h; exact h
        _ = J2O.card * 7 := by rw [Finset.sum_const, smul_eq_mul]
    omega
  -- Bucket J6 (J = ⊤): normalClosure H ≤ K, |W| ∈ {8, 16} => |[W, G]| ≤ 16!
  have s6 : (∑ J ∈ J6, fJ J) ≤ 16 := by
    have hc6 : J6.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb =>
      (Subgroup.eq_top_of_card_eq a ((Finset.mem_filter.mp ha).2.trans hGP₀6.symm)).trans
        (Subgroup.eq_top_of_card_eq b ((Finset.mem_filter.mp hb).2.trans hGP₀6.symm)).symm
    calc (∑ J ∈ J6, fJ J) ≤ ∑ _J ∈ J6, 16 := Finset.sum_le_sum fun J hJ => by
            dsimp only [fJ]; rw [← Nat.card_eq_fintype_card]
            have hJtop : J = ⊤ := Subgroup.eq_top_of_card_eq J ((Finset.mem_filter.mp hJ).2.trans hGP₀6.symm)
            let W := Subgroup.normalClosure (H : Set G)
            have hWnorm : W.Normal := Subgroup.normalClosure_normal
            have hHW : H ≤ W := Subgroup.le_normalClosure
            have hWleP₀ : W ≤ P₀ := Subgroup.normalClosure_le_normal hHP₀
            have hWneH : W ≠ H := fun h => hnot (h ▸ hWnorm)
            -- Every K with H ≤ K and K.map π₀ = ⊤ contains W!
            have hWleK (K : Subgroup G) (hHK : H ≤ K) (hmap : K.map π₀ = J) : W ≤ K := by
              have hsup : K ⊔ P₀ = ⊤ := by
                have := congrArg (Subgroup.comap π₀) (hJtop ▸ hmap)
                simpa [π₀, Subgroup.comap_map_eq, QuotientGroup.ker_mk'] using this
              dsimp only [W]; rw [Subgroup.normalClosure, Subgroup.closure_le]
              intro x hx
              obtain ⟨h, hhH, hconj⟩ := Group.mem_conjugatesOfSet_iff.mp hx
              obtain ⟨g, rfl⟩ := isConj_iff.mp hconj
              obtain ⟨k, hk, p, hp, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp (hsup ▸ Subgroup.mem_top g)
              have hpH : p * h * p⁻¹ ∈ H := hHnormP₀.conj_mem ⟨h, hHP₀ hhH⟩ hhH ⟨p, hp⟩
              have heq : (k * p) * h * (k * p)⁻¹ = k * (p * h * p⁻¹) * k⁻¹ := by group
              rw [heq]; exact K.mul_mem (K.mul_mem hk (hHK hpH)) (K.inv_mem hk)
            let πW := QuotientGroup.mk' W
            let g : {K : Subgroup G // H ≤ K ∧ K.map π₀ = J} → Subgroup (G ⧸ W) := fun K => K.val.map πW
            have hg : Function.Injective g := fun a b h => by
              have h1 := congrArg (Subgroup.comap πW) h
              rw [Subgroup.comap_map_eq, Subgroup.comap_map_eq, QuotientGroup.ker_mk',
                sup_eq_left.mpr (hWleK a.val a.property.1 a.property.2),
                sup_eq_left.mpr (hWleK b.val b.property.1 b.property.2)] at h1
              exact Subtype.ext h1
            refine (Nat.card_le_card_of_injective g hg).trans ?_
            have hW_dvd16 : Nat.card W ∣ 16 := hP₀16 ▸ Subgroup.card_dvd_of_le hWleP₀
            have h4dvdW : 4 ∣ Nat.card W := hH4 ▸ Subgroup.card_dvd_of_le hHW
            have hWne4 : Nat.card W ≠ 4 := fun h4 => hWneH (Subgroup.eq_of_le_of_card_ge hHW (by rw [h4, hH4])).symm
            have hW_opts : Nat.card W = 8 ∨ Nat.card W = 16 := by
              obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
                (show Nat.card W ∣ 2 ^ 4 from by rw [show (2 : ℕ) ^ 4 = 16 by norm_num]; exact hW_dvd16)
              interval_cases k
              · rw [hk] at h4dvdW; exact absurd h4dvdW (by decide)
              · rw [hk] at h4dvdW; exact absurd h4dvdW (by decide)
              · exact absurd (by simpa using hk) hWne4
              · left; exact hk
              · right; exact hk
            rcases hW_opts with h8 | h16
            · have hGW12 : Nat.card (G ⧸ W) = 12 := by have := W.card_mul_index; rw [h8, hG96] at this; change W.index = 12; omega
              exact card_subgroup_order12 hGW12
            · have hGW6 : Nat.card (G ⧸ W) = 6 := by have := W.card_mul_index; rw [h16, hG96] at this; change W.index = 6; omega
              have hb := card_subgroup_pq_le Nat.prime_two h3 (by decide) (by omega : Nat.card (G ⧸ W) = 2 * 3)
              exact (by simpa using hb : Nat.card (Subgroup (G ⧸ W)) ≤ 6).trans (by omega)
      _ ≤ 16 := by rw [Finset.sum_const, smul_eq_mul]; omega
  omega

private lemma case_24_min_trans_96_A2 {G : Type} [Group G] [Finite G]
    (P₀ M H : Subgroup G) [hP₀norm : P₀.Normal] [hMnorm : M.Normal]
    (hP₀leM : P₀ ≤ M) (hM2 : M.index = 2) (hP₀relM : (P₀.subgroupOf M).index = 3)
    (hH : H.index = 24) (hHM : H ≤ M) (hHP₀ : H ≤ P₀) (hHrel4 : (H.subgroupOf P₀).index = 4)
    (hHnormP₀ : ¬ (H.subgroupOf P₀).Normal) :
    Nat.card {K : Subgroup G // H ≤ K} ≤ 54 := by
  classical
  have h3 : Nat.Prime 3 := by decide
  -- In P₀ (|P₀| = 16, [P₀ : H] = 4, ¬ H ⊴ P₀): every index-2 U in [H, P₀] satisfies U = N_{P₀}(H)!
  -- Wait: H < N_{P₀}(H) < P₀ (in a 2-group, normalizer grows!), so N_{P₀}(H) is the UNIQUE intermediate subgroup in [H, P₀]!
  -- Hence |[H, P₀]| = 3 ({P₀, N, H}), so in M (P₀ ⊴ M, index 3):
  --   P₀ -> 1 (M, idx 1 in M), N -> ≤ 1 (idx 2 in M), H -> ≤ 1 (since [N_{P₀}(H):H]=2 => n_3∣2 => n_3=1, idx 4 in M)!
  -- Total |[H, M]| ≤ 6, with indices in M: {1 (1), 2 (≤ 1), 3 (1), 4 (≤ 1), 6 (1), 12 (1)}!
  -- Using M ⊴ G (index 2): sum of (1 + U.relIndex M) ≤ (1+1) + (1+2) + (1+3) + (1+4) + (1+6) + (1+12) = 34 ≤ 54!
  let NP₀ := Subgroup.normalizer ((H.subgroupOf P₀ : Subgroup P₀) : Set P₀)
  have hNP₀_neTop : NP₀ ≠ ⊤ := fun h => hHnormP₀ (Subgroup.normalizer_eq_top_iff.mp h)
  -- Every U ∈ [H.subgroupOf P₀, P₀] of index 2 equals NP₀ (since [U : H] = 2 => H ⊴ U => U ≤ NP₀ < P₀)!
  have hU2_eq (U : Subgroup P₀) (hHU : H.subgroupOf P₀ ≤ U) (hU2 : U.index = 2) : U = NP₀ := by
    have hHrel2 : ((H.subgroupOf P₀).subgroupOf U).index = 2 := by
      have hm := Subgroup.relIndex_mul_index hHU; rw [hU2, hHrel4] at hm
      change ((H.subgroupOf P₀).subgroupOf U).index * 2 = 4 at hm; omega
    have hHnU := normal_of_index_two ((H.subgroupOf P₀).subgroupOf U) hHrel2
    have hUleN : U ≤ NP₀ := fun u hu => Subgroup.mem_normalizer_iff.mpr fun h =>
      ⟨fun hh => hHnU.conj_mem ⟨h, hHU hh⟩ hh ⟨u, hu⟩,
       fun hconj => by
         have hinv := hHnU.conj_mem ⟨u * h * u⁻¹, hHU hconj⟩ hconj ⟨u⁻¹, U.inv_mem hu⟩
         have heq : u⁻¹ * (u * h * u⁻¹) * (u⁻¹)⁻¹ = h := by group
         exact heq ▸ hinv⟩
    have hd : NP₀.index ∣ 2 := hU2 ▸ Subgroup.index_dvd_of_le hUleN
    rcases Nat.prime_two.eq_one_or_self_of_dvd _ hd with h1 | h2
    · exact absurd (Subgroup.index_eq_one.mp h1) hNP₀_neTop
    · exact (subgroup_eq_of_le_of_index_eq hUleN (h2.trans hU2.symm)).symm
  -- Therefore [H, P₀] has at most 1 index-1, at most 1 index-2, at most 1 index-4 subgroup!
  let : Fintype {U : Subgroup G // H ≤ U ∧ U ≤ M} := Fintype.ofFinite _
  rw [normal_prime_index_interval_sum M H hHM]
  have hHrelM12 : H.relIndex M = 12 := by have := Subgroup.relIndex_mul_index hHM; rw [hM2, hH] at this; omega
  have hfib2 (U : {U : Subgroup G // H ≤ U ∧ U ≤ M}) :
      1 + Nat.card {K : Subgroup G // K ⊓ M = U.val ∧ ¬ K ≤ M} ≤ 1 + U.val.relIndex M := by
    have hf := normal_prime_index_fiber_le_normalizer M Nat.prime_two hM2 U.val U.property.2
    have hm := Subgroup.relIndex_mul_relIndex U.val (Subgroup.normalizer (U.val : Set G) ⊓ M) M
      (le_inf Subgroup.le_normalizer U.property.2) inf_le_right
    have hpos : 0 < (Subgroup.normalizer (U.val : Set G) ⊓ M).relIndex M :=
      Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
    have : U.val.relIndex (Subgroup.normalizer (U.val : Set G) ⊓ M) ≤ U.val.relIndex M := by nlinarith
    omega
  -- Partition U ∈ [H, M] into U ≤ P₀ (at most 3 subgroups, each ≤ 1 + 12 = 13? Wait: indices 3, 6, 12 => 4+7+13 = 24)
  -- and ¬ U ≤ P₀ (for each V = U ⊓ P₀ ∈ [H, P₀], U.relIndex M = V.relIndex P₀ ∈ {1, 2, 4}, and n_3 ∣ [N_{P₀}(V) : V] ≤ 2 => at most 1 each! => 2+3+5 = 10)!
  -- Total ≤ 24 + 10 = 34 ≤ 54!
  let Pin := Finset.univ.filter (fun U : {U : Subgroup G // H ≤ U ∧ U ≤ M} => U.val ≤ P₀)
  let Pout := Finset.univ.filter (fun U : {U : Subgroup G // H ≤ U ∧ U ≤ M} => ¬ U.val ≤ P₀)
  have hPdisj : Disjoint Pin Pout := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  have hPunion : Pin ∪ Pout = Finset.univ := finset_filter_union_not _ _
  rw [← hPunion, Finset.sum_union hPdisj]
  let fU (U : {U : Subgroup G // H ≤ U ∧ U ≤ M}) : ℕ :=
    1 + Nat.card {K : Subgroup G // K ⊓ M = U.val ∧ ¬ K ≤ M}
  change (∑ U ∈ Pin, fU U) + (∑ U ∈ Pout, fU U) ≤ _
  have hPin_card : Pin.card ≤ 3 := by
    let e : {U : {U : Subgroup G // H ≤ U ∧ U ≤ M} // U.val ≤ P₀} →
        Fin 3 := fun U =>
      if (U.val.val.subgroupOf P₀).index = 1 then 0
      else if (U.val.val.subgroupOf P₀).index = 2 then 1
      else 2
    have he : Function.Injective e := fun a b h => by
      have hd (x : {U : {U : Subgroup G // H ≤ U ∧ U ≤ M} // U.val ≤ P₀}) :
          (x.val.val.subgroupOf P₀).index = 1 ∨ (x.val.val.subgroupOf P₀).index = 2 ∨
          (x.val.val.subgroupOf P₀).index = 4 := by
        have hm := Subgroup.relIndex_mul_index (Subgroup.subgroupOf_mono P₀ x.val.property.1)
        rw [hHrel4] at hm
        obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
          (show (x.val.val.subgroupOf P₀).index ∣ 2 ^ 2 from ⟨(H.subgroupOf P₀).relIndex (x.val.val.subgroupOf P₀), by linarith⟩)
        interval_cases k <;> norm_num at hk <;> simp [hk]
      have heq_sub (hsub : a.val.val.subgroupOf P₀ = b.val.val.subgroupOf P₀) : a = b := by
        have hinf := Subgroup.subgroupOf_inj.mp hsub
        rw [inf_eq_left.mpr a.property, inf_eq_left.mpr b.property] at hinf
        exact Subtype.ext (Subtype.ext hinf)
      dsimp only [e] at h; split_ifs at h <;> try (exfalso; simp at h; done)
      · exact heq_sub ((Subgroup.index_eq_one.mp ‹_›).trans (Subgroup.index_eq_one.mp ‹_›).symm)
      · exact heq_sub ((hU2_eq _ (Subgroup.subgroupOf_mono P₀ a.val.property.1) ‹_›).trans
          (hU2_eq _ (Subgroup.subgroupOf_mono P₀ b.val.property.1) ‹_›).symm)
      · have ha4 : (a.val.val.subgroupOf P₀).index = 4 := ((hd a).resolve_left ‹_›).resolve_left ‹_›
        have hb4 : (b.val.val.subgroupOf P₀).index = 4 := ((hd b).resolve_left ‹_›).resolve_left ‹_›
        exact heq_sub ((subgroup_eq_of_le_of_index_eq (Subgroup.subgroupOf_mono P₀ a.val.property.1) (ha4.trans hHrel4.symm)).trans
          (subgroup_eq_of_le_of_index_eq (Subgroup.subgroupOf_mono P₀ b.val.property.1) (hb4.trans hHrel4.symm)).symm)
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact (Nat.card_le_card_of_injective e he).trans (by rw [Nat.card_fin])
  have sIn : (∑ U ∈ Pin, fU U) ≤ 39 := by
    calc (∑ U ∈ Pin, fU U) ≤ ∑ _U ∈ Pin, 13 := Finset.sum_le_sum fun U _ => by
            have h := hfib2 U
            have hm := Subgroup.relIndex_mul_relIndex H U.val M U.property.1 U.property.2
            rw [hHrelM12] at hm
            have hpos : 0 < H.relIndex U.val := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
            have : U.val.relIndex M ≤ 12 := by nlinarith
            dsimp only [fU]; omega
      _ ≤ 39 := by rw [Finset.sum_const, smul_eq_mul]; omega
  -- For Pout: each U ∈ Pout has V = U ⊓ P₀ ∈ [H, P₀], U.relIndex M = V.relIndex P₀ ≤ 4, and at most 1 U per V (since [N_{P₀}(V):V] ≤ 2 => n_3 = 1)!
  -- So Pout.card ≤ 3, each contributes ≤ 1 + 4 = 5 => ≤ 15!
  -- Total ≤ 39 + 15 = 54!!
  have hPout_card : Pout.card ≤ 3 := by
    have hP₀normM : (P₀.subgroupOf M).Normal := Subgroup.Normal.subgroupOf hP₀norm M
    -- Show map U ↦ U ⊓ P₀ is injective on Pout!
    let g : {U : {U : Subgroup G // H ≤ U ∧ U ≤ M} // ¬ U.val ≤ P₀} →
        {U : {U : Subgroup G // H ≤ U ∧ U ≤ M} // U.val ≤ P₀} := fun U =>
      ⟨⟨U.val.val ⊓ P₀, le_inf U.val.property.1 hHP₀, inf_le_right.trans hP₀leM⟩, inf_le_right⟩
    have hg : Function.Injective g := fun a b h => by
      have hVeq : a.val.val ⊓ P₀ = b.val.val ⊓ P₀ := congrArg (fun x => x.val.val) h
      let V := (a.val.val ⊓ P₀).subgroupOf M
      let PM := P₀.subgroupOf M
      -- Show [N_PM(V) : V] ≤ 2!
      -- Since V ≤ PM and H ≤ V ≤ PM:
      --   if V.relIndex PM = 1 => [N:V] = 1
      --   if V.relIndex PM = 2 => [N:V] ≤ 2
      --   if V.relIndex PM = 4 (V = H) => N_{P₀}(H) < P₀ so [N_{P₀}(H) : H] ≤ 2!
      have hNV_le2 : V.relIndex (Subgroup.normalizer (V : Set M) ⊓ PM) ≤ 2 := by
        let VP := (a.val.val ⊓ P₀).subgroupOf P₀
        have hle_eq : V.relIndex (Subgroup.normalizer (V : Set M) ⊓ PM) =
            VP.relIndex (Subgroup.normalizer (VP : Set P₀)) := by
          let eP : PM ≃* P₀ := Subgroup.subgroupOfEquivOfLe hP₀leM
          have hNmap : ((Subgroup.normalizer (V : Set M) ⊓ PM).subgroupOf PM).map eP.toMonoidHom =
              Subgroup.normalizer (VP : Set P₀) := by
            ext ⟨p, hp⟩
            simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, MulEquiv.coe_toMonoidHom, eP,
              subgroupOfEquivOfLe_apply', Subgroup.mem_inf, Subgroup.mem_normalizer_iff]
            constructor
            · rintro ⟨⟨⟨x, hxM⟩, hxP⟩, ⟨hxN, _⟩, hxe⟩ y
              have hxp : x = p := congrArg Subtype.val hxe
              subst hxp
              exact hxN ⟨y.val, hP₀leM y.property⟩
            · intro hpN
              refine ⟨⟨⟨p, hP₀leM hp⟩, hp⟩, ⟨fun m => ?_, hp⟩, rfl⟩
              constructor
              · intro hmV
                have hmP : m.val ∈ P₀ := hmV.2
                exact (hpN ⟨m.val, hmP⟩).mp hmV
              · intro hconj
                have hmP : m.val ∈ P₀ := by
                  have : m.val = p⁻¹ * (p * m.val * p⁻¹) * p := by group
                  rw [this]; exact P₀.mul_mem (P₀.mul_mem (P₀.inv_mem hp) hconj.2) hp
                exact (hpN ⟨m.val, hmP⟩).mpr hconj
          -- Both equal the index of VP in N_{P₀}(VP)!
          have hcard1 : Nat.card (Subgroup.normalizer (V : Set M) ⊓ PM : Subgroup M) =
              Nat.card (Subgroup.normalizer (VP : Set P₀)) := by
            rw [← hNmap, Nat.card_congr (Subgroup.equivMapOfInjective _ _ eP.injective).toEquiv.symm,
              Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inf_le_right : Subgroup.normalizer (V : Set M) ⊓ PM ≤ PM)).toEquiv]
          have hcardV : Nat.card V = Nat.card VP := by
            rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inf_le_right.trans hP₀leM)).toEquiv,
              Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inf_le_right : a.val.val ⊓ P₀ ≤ P₀)).toEquiv]
          have hm1 := (V.subgroupOf (Subgroup.normalizer (V : Set M) ⊓ PM)).card_mul_index
          have hm2 := (VP.subgroupOf (Subgroup.normalizer (VP : Set P₀))).card_mul_index
          rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe (le_inf Subgroup.le_normalizer (Subgroup.subgroupOf_mono M inf_le_right))).toEquiv,
            hcard1, hcardV] at hm1
          rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe Subgroup.le_normalizer).toEquiv] at hm2
          exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (hm1.trans hm2.symm)
        rw [hle_eq]
        have hd : VP.index ∣ 4 := hHrel4 ▸ Subgroup.index_dvd_of_le (Subgroup.subgroupOf_mono P₀ (le_inf a.val.property.1 hHP₀))
        obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (show VP.index ∣ 2 ^ 2 from hd)
        have hm := Subgroup.relIndex_mul_index (Subgroup.le_normalizer : VP ≤ Subgroup.normalizer (VP : Set P₀))
        interval_cases k
        · rw [hk, pow_zero] at hm; have hpos : 0 < (Subgroup.normalizer (VP : Set P₀)).index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite; nlinarith
        · rw [hk, pow_one] at hm; have hpos : 0 < (Subgroup.normalizer (VP : Set P₀)).index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite; nlinarith
        · have hVPeqH : VP = H.subgroupOf P₀ :=
            subgroup_eq_of_le_of_index_eq (Subgroup.subgroupOf_mono P₀ (le_inf a.val.property.1 hHP₀))
              (by norm_num at hk; exact hk.trans hHrel4.symm)
          rw [hVPeqH] at hm ⊢
          have hne1 : NP₀.index ≠ 1 := fun h1 => hNP₀_neTop (Subgroup.index_eq_one.mp h1)
          have hpos : 0 < NP₀.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
          have hge2 : 2 ≤ NP₀.index := by omega
          rw [hHrel4] at hm; nlinarith
      have hndvd3 : ¬ 3 ∣ V.relIndex (Subgroup.normalizer (V : Set M) ⊓ PM) := by
        have hpos : 0 < V.relIndex (Subgroup.normalizer (V : Set M) ⊓ PM) := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
        omega
      have hfib1 : Nat.card {L : Subgroup M // L ⊓ PM = V ∧ ¬ L ≤ PM} ≤ 1 := by
        rcases normal_prime_index_fiber_sylow PM h3 hP₀relM V (Subgroup.subgroupOf_mono M inf_le_right) hndvd3 with h0 | ⟨n, hle, hdn, hmod⟩
        · omega
        · have hnle : n ≤ 2 := (Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) hdn).trans hNV_le2
          have hnpos : 0 < n := Nat.pos_of_ne_zero (fun h0 => by rw [h0] at hdn; exact Subgroup.index_ne_zero_of_finite (zero_dvd_iff.mp hdn))
          interval_cases n
          · exact hle
          · exfalso; revert hmod; decide
      have : Subsingleton {L : Subgroup M // L ⊓ PM = V ∧ ¬ L ≤ PM} := Finite.card_le_one_iff_subsingleton.mp hfib1
      have hma : a.val.val.subgroupOf M ⊓ PM = V ∧ ¬ a.val.val.subgroupOf M ≤ PM :=
        ⟨by ext x; simp [V, PM, Subgroup.mem_inf, Subgroup.mem_subgroupOf], fun h => a.property (fun x hx => h (show (⟨x, a.val.property.2 hx⟩ : M) ∈ a.val.val.subgroupOf M from hx))⟩
      have hmb : b.val.val.subgroupOf M ⊓ PM = V ∧ ¬ b.val.val.subgroupOf M ≤ PM :=
        ⟨by ext ⟨x, _⟩; exact (Subgroup.ext_iff.mp hVeq x).symm, fun h => b.property (fun x hx => h (show (⟨x, b.val.property.2 hx⟩ : M) ∈ b.val.val.subgroupOf M from hx))⟩
      have heqM := congrArg Subtype.val (Subsingleton.elim (⟨a.val.val.subgroupOf M, hma⟩ : {L : Subgroup M // L ⊓ PM = V ∧ ¬ L ≤ PM}) ⟨b.val.val.subgroupOf M, hmb⟩)
      have hinf := Subgroup.subgroupOf_inj.mp heqM
      rw [inf_eq_left.mpr a.val.property.2, inf_eq_left.mpr b.val.property.2] at hinf
      exact Subtype.ext (Subtype.ext hinf)
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    refine (Nat.card_le_card_of_injective g hg).trans ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; exact hPin_card
  have sOut : (∑ U ∈ Pout, fU U) ≤ 15 := by
    calc (∑ U ∈ Pout, fU U) ≤ ∑ _U ∈ Pout, 5 := Finset.sum_le_sum fun U hU => by
            have h := hfib2 U
            -- Since ¬ U ≤ P₀ and [M : P₀] = 3 is prime, U.relIndex M = (U ⊓ P₀).relIndex P₀ ∣ 4 => ≤ 4!
            have hP₀normM : (P₀.subgroupOf M).Normal := Subgroup.Normal.subgroupOf hP₀norm M
            have hrel3 : (U.val.subgroupOf M ⊓ P₀.subgroupOf M).relIndex (U.val.subgroupOf M) = 3 := by
              rw [Subgroup.inf_relIndex_left]
              have hd : (P₀.subgroupOf M).relIndex (U.val.subgroupOf M) ∣ 3 :=
                hP₀relM ▸ Subgroup.relIndex_dvd_index_of_normal (P₀.subgroupOf M) (U.val.subgroupOf M)
              rcases h3.eq_one_or_self_of_dvd _ hd with h1 | h3'
              · exfalso; exact (Finset.mem_filter.mp hU).2 (fun x hx =>
                  (Subgroup.relIndex_eq_one.mp h1) (show (⟨x, U.property.2 hx⟩ : M) ∈ U.val.subgroupOf M from hx))
              · exact h3'
            have hm1 := Subgroup.relIndex_mul_index (inf_le_left : U.val.subgroupOf M ⊓ P₀.subgroupOf M ≤ U.val.subgroupOf M)
            rw [hrel3] at hm1
            have h3U : 3 * U.val.relIndex M ∣ 12 := by
              rw [show U.val.relIndex M = (U.val.subgroupOf M).index from rfl, hm1]
              exact hHrelM12 ▸ Subgroup.index_dvd_of_le (le_inf (Subgroup.subgroupOf_mono M U.property.1) (Subgroup.subgroupOf_mono M hHP₀))
            have hU4 : U.val.relIndex M ≤ 4 := Nat.le_of_dvd (by decide) (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) h3U)
            dsimp only [fU]; omega
      _ ≤ 15 := by rw [Finset.sum_const, smul_eq_mul]; omega
  omega


lemma case_24_min_trans {G : Type} [Group G] [Finite G] [Group.IsSolvable G]
    (H : Subgroup G) (hG : Nat.card G ≤ 100) (hH : H.index = 24)
    (hnot : ¬ H.Normal) (_hcore : H.normalCore = ⊥)
    (hmin : ∀ P : Subgroup G, (∀ g : G, ∃ x ∈ P, ∃ h ∈ H, x * h = g) → P = ⊤) :
    Nat.card {K : Subgroup G // H ≤ K} ≤ 54 := by
  classical
  have h3 : Nat.Prime 3 := by decide
  let : Fact (Nat.Prime 3) := ⟨h3⟩
  have hH_ne1 : Nat.card H ≠ 1 := fun h1 => hnot (by rw [Subgroup.card_eq_one.mp h1]; infer_instance)
  have hH_pos : 0 < Nat.card H := Nat.card_pos
  have hmulG := H.card_mul_index; rw [hH] at hmulG
  have hH_cases : (Nat.card G = 48 ∧ Nat.card H = 2) ∨ (Nat.card G = 72 ∧ Nat.card H = 3) ∨
      (Nat.card G = 96 ∧ Nat.card H = 4) := by
    have : Nat.card H = 2 ∨ Nat.card H = 3 ∨ Nat.card H = 4 := by omega
    rcases this with h | h | h
    · left; exact ⟨by omega, h⟩
    · right; left; exact ⟨by omega, h⟩
    · right; right; exact ⟨by omega, h⟩
  rcases hH_cases with ⟨hG48, hH2⟩ | ⟨hG72, hH3⟩ | ⟨hG96, hH4⟩
  · exact case_24_min_trans_48 H hG48 hH hH2 hnot hmin
  · exact case_24_min_trans_72 H hG72 hH hH3 hnot
  · -- Subcase (96, 4): apply order96_structure!
    rcases order96_structure hG96 with ⟨Q, hQnorm, hQ3⟩ | ⟨M, hMnorm, hM3⟩ |
        ⟨P₀, M, hP₀norm, hMnorm, hP₀leM, hP₀16, hM2, hP₀relM, hno3⟩
    · have hHQ : H ⊓ Q = ⊥ := by
        have d1 : Nat.card (H ⊓ Q : Subgroup G) ∣ 4 := hH4 ▸ Subgroup.card_dvd_of_le inf_le_left
        have d2 : Nat.card (H ⊓ Q : Subgroup G) ∣ 3 := hQ3 ▸ Subgroup.card_dvd_of_le inf_le_right
        exact Subgroup.card_eq_one.mp (Nat.dvd_one.mp (Nat.dvd_gcd d1 d2))
      have hC2 : (Subgroup.centralizer (Q : Set G)).index ≤ 2 :=
        Nat.le_of_dvd (by decide) (centralizer_normal_and_index_dvd_pred Q h3 hQ3).2
      exact normal_prime_order_bound_8q Q h3 (by decide) hQ3 H hHQ (by omega) hC2
    · exact case_24_of_normal_index3 M H hM3 (le_normal_prime_index_of_min_trans h3 hM3 hmin) hH hnot
    · -- P₀ ⊴ G, M ⊴ G, P₀ ≤ M, |P₀| = 16, M.index = 2, [M : P₀] = 3, no normal index-3!
      have hHM : H ≤ M := le_normal_prime_index_of_min_trans Nat.prime_two hM2 hmin
      have hHP₀ : H ≤ P₀ := by
        -- H ≤ M and |H| = 4 while [M : P₀] = 3 (coprime to 4), so H ≤ P₀!
        have hP₀normM : (P₀.subgroupOf M).Normal := Subgroup.Normal.subgroupOf hP₀norm M
        have hrel1 : (P₀.subgroupOf M).relIndex (H.subgroupOf M) = 1 := by
          have hd_3 : (P₀.subgroupOf M).relIndex (H.subgroupOf M) ∣ 3 :=
            hP₀relM ▸ Subgroup.relIndex_dvd_index_of_normal (P₀.subgroupOf M) (H.subgroupOf M)
          have hd_4 : (P₀.subgroupOf M).relIndex (H.subgroupOf M) ∣ 4 := by
            have hc : Nat.card (H.subgroupOf M) = 4 := by
              rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hHM).toEquiv, hH4]
            exact hc ▸ Subgroup.index_dvd_card _
          exact Nat.dvd_one.mp (Nat.dvd_gcd hd_3 hd_4)
        have hle := Subgroup.relIndex_eq_one.mp hrel1
        intro h hh; exact hle (show (⟨h, hHM hh⟩ : M) ∈ H.subgroupOf M from hh)
      have hHrel4 : (H.subgroupOf P₀).index = 4 := by
        have hm := (H.subgroupOf P₀).card_mul_index
        rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hHP₀).toEquiv, hH4, hP₀16] at hm; omega
      by_cases hHnormP₀ : (H.subgroupOf P₀).Normal
      · exact case_24_min_trans_96_A1 P₀ M H hP₀leM hP₀16 hM2 hP₀relM hG96 hH4 hnot hHM hHP₀ hHrel4 hHnormP₀
      · exact case_24_min_trans_96_A2 P₀ M H hP₀leM hM2 hP₀relM hH hHM hHP₀ hHrel4 hHnormP₀

/-- Unconditional bound: for ANY finite solvable `G` of order `≤ 100` and `H.index = 24`, `|[H, G]| ≤ 54`. -/
lemma card_interval_24_le {G : Type} [Group G] [Finite G] [Group.IsSolvable G]
    (H : Subgroup G) (hG : Nat.card G ≤ 100) (hH : H.index = 24) :
    Nat.card {K : Subgroup G // H ≤ K} ≤ 54 := by
  classical
  suffices h : ∀ n (G : Type) [Group G] [Finite G] [Group.IsSolvable G] (H : Subgroup G),
      Nat.card G = n → n ≤ 100 → H.index = 24 → Nat.card {K : Subgroup G // H ≤ K} ≤ 54 from
    h (Nat.card G) G H rfl hG hH
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ _ _ H hG hn100 hH
    by_cases hnorm : H.Normal
    · let π := QuotientGroup.mk' H
      let e : {K : Subgroup G // H ≤ K} ≃ Subgroup (G ⧸ H) :=
        { toFun := fun K => K.val.map π
          invFun := fun J => ⟨J.comap π, fun h hh => Subgroup.mem_comap.mpr (by
            rw [show π h = (h : G ⧸ H) from rfl, (QuotientGroup.eq_one_iff h).mpr hh]; exact J.one_mem)⟩
          left_inv := fun K => Subtype.ext (by
            dsimp only; rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr K.property])
          right_inv := fun J => Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective H) J }
      rw [Nat.card_congr e]; exact card_subgroup_order24 hH
    · by_cases hcore : H.normalCore ≠ ⊥
      · have hNlt : Nat.card (G ⧸ H.normalCore) < n := by
          have hm := H.normalCore.card_mul_index
          have hgt1 : 1 < Nat.card H.normalCore := by
            have hpos : 0 < Nat.card H.normalCore := Nat.card_pos
            have hne1 : Nat.card H.normalCore ≠ 1 := fun h => hcore (Subgroup.card_eq_one.mp h)
            omega
          have hpos : 0 < H.normalCore.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
          change H.normalCore.index < n; rw [← hG, ← hm]; nlinarith
        obtain ⟨hidx, hcard⟩ := normal_core_quotient_equiv H.normalCore H H.normalCore_le
        rw [hcard]
        exact ih (Nat.card (G ⧸ H.normalCore)) hNlt (G ⧸ H.normalCore)
          (H.map (QuotientGroup.mk' H.normalCore)) rfl (by omega) (hidx.trans hH)
      · push Not at hcore
        by_cases hmin : ∀ P : Subgroup G, (∀ g : G, ∃ x ∈ P, ∃ h ∈ H, x * h = g) → P = ⊤
        · exact case_24_min_trans H (hG ▸ hn100) hH hnorm hcore hmin
        · push Not at hmin
          obtain ⟨P, htrans, hPne⟩ := hmin
          have hPlt : Nat.card P < n := by
            have hm := P.card_mul_index
            have hne1 : P.index ≠ 1 := fun h => hPne (Subgroup.index_eq_one.mp h)
            have hpos : 0 < P.index := Nat.pos_of_ne_zero P.index_ne_zero_of_finite
            have hPpos : 0 < Nat.card P := Nat.card_pos
            have hP2 : 2 ≤ P.index := by omega
            rw [← hG, ← hm]; nlinarith
          obtain ⟨hidx, hle⟩ := trans_restrict P H htrans
          exact hle.trans (ih (Nat.card P) hPlt P (H.subgroupOf P) rfl (by omega) (hidx.trans hH))

/-- Helper for `m = 48` when there is a normal subgroup `M ⊴ G` of index `3` containing `H`. -/
lemma case_48_of_normal_index3 {G : Type} [Group G] [Finite G]
    (M H : Subgroup G) [M.Normal] (hG : Nat.card G = 96) (hM : M.index = 3) (hHM : H ≤ M)
    (hH : H.index = 48) (hnot : ¬ H.Normal) :
    Nat.card {K : Subgroup G // H ≤ K} ≤ 236 := by
  classical
  have h3 : Nat.Prime 3 := by decide
  have hH2 : Nat.card H = 2 := by have := H.card_mul_index; rw [hH, hG] at this; omega
  have hM32 : Nat.card M = 32 := by have := M.card_mul_index; rw [hM, hG] at this; omega
  have hHrel16 : H.relIndex M = 16 := by have := Subgroup.relIndex_mul_index hHM; rw [hM, hH] at this; omega
  by_cases hHnormM : (H.subgroupOf M).Normal
  · -- H ⊴ M: K ≤ M gives ≤ 67; K ≰ M contains W = normalClosure H (|W| ∈ {4, 8, 16, 32} => |G/W| ∈ {24, 12, 6, 3} => ≤ 54)!
    -- Total ≤ 67 + 54 = 121 ≤ 236!
    let T1 := {K : Subgroup G // H ≤ K ∧ K ≤ M}
    let T2 := {K : Subgroup G // H ≤ K ∧ ¬ K ≤ M}
    have hsplit : Nat.card {K : Subgroup G // H ≤ K} = Nat.card T1 + Nat.card T2 := by
      let e : {K : Subgroup G // H ≤ K} ≃ T1 ⊕ T2 :=
        { toFun := fun K => if h : K.val ≤ M then Sum.inl ⟨K.val, K.property, h⟩ else Sum.inr ⟨K.val, K.property, h⟩
          invFun := Sum.elim (fun K => ⟨K.val, K.property.1⟩) (fun K => ⟨K.val, K.property.1⟩)
          left_inv := fun K => by by_cases h : K.val ≤ M <;> simp [h]
          right_inv := fun s => by rcases s with ⟨K, _, h⟩ | ⟨K, _, h⟩ <;> simp [h] }
      rw [Nat.card_congr e, Nat.card_sum]
    have hT1 : Nat.card T1 ≤ 67 := by
      rw [Nat.card_congr (intervalSubgroupOfEquiv M H hHM)]
      exact (card_interval_16 (H.subgroupOf M) hHrel16).2.2.2
    have hT2 : Nat.card T2 ≤ 54 := by
      let W := Subgroup.normalClosure (H : Set G)
      have hWnorm : W.Normal := Subgroup.normalClosure_normal
      have hHW : H ≤ W := Subgroup.le_normalClosure
      have hWleM : W ≤ M := Subgroup.normalClosure_le_normal hHM
      have hWneH : W ≠ H := fun h => hnot (h ▸ hWnorm)
      have hWleK (K : T2) : W ≤ K.val := by
        have hsup : K.val ⊔ M = ⊤ := by
          have hd : (K.val ⊔ M).index ∣ 3 := hM ▸ Subgroup.index_dvd_of_le le_sup_right
          rcases h3.eq_one_or_self_of_dvd _ hd with h1 | h3'
          · exact Subgroup.index_eq_one.mp h1
          · exfalso; have heq := subgroup_eq_of_le_of_index_eq le_sup_right (h3'.trans hM.symm)
            exact K.property.2 (le_sup_left.trans heq.le)
        dsimp only [W]; rw [Subgroup.normalClosure, Subgroup.closure_le]
        intro x hx
        obtain ⟨h, hhH, hconj⟩ := Group.mem_conjugatesOfSet_iff.mp hx
        obtain ⟨g, rfl⟩ := isConj_iff.mp hconj
        obtain ⟨k, hk, m, hm, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp (hsup ▸ Subgroup.mem_top g)
        have hmH : m * h * m⁻¹ ∈ H := hHnormM.conj_mem ⟨h, hHM hhH⟩ hhH ⟨m, hm⟩
        have heq : (k * m) * h * (k * m)⁻¹ = k * (m * h * m⁻¹) * k⁻¹ := by group
        rw [heq]; exact K.val.mul_mem (K.val.mul_mem hk (K.property.1 hmH)) (K.val.inv_mem hk)
      let πW := QuotientGroup.mk' W
      let g : T2 → Subgroup (G ⧸ W) := fun K => K.val.map πW
      have hg : Function.Injective g := fun a b h => by
        have h1 := congrArg (Subgroup.comap πW) h
        rw [Subgroup.comap_map_eq, Subgroup.comap_map_eq, QuotientGroup.ker_mk',
          sup_eq_left.mpr (hWleK a), sup_eq_left.mpr (hWleK b)] at h1
        exact Subtype.ext h1
      refine (Nat.card_le_card_of_injective g hg).trans ?_
      have hW_dvd32 : Nat.card W ∣ 32 := hM32 ▸ Subgroup.card_dvd_of_le hWleM
      have h2dvdW : 2 ∣ Nat.card W := hH2 ▸ Subgroup.card_dvd_of_le hHW
      have hWne2 : Nat.card W ≠ 2 := fun h2 => hWneH (Subgroup.eq_of_le_of_card_ge hHW (by rw [h2, hH2])).symm
      obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
        (show Nat.card W ∣ 2 ^ 5 from by rw [show (2 : ℕ) ^ 5 = 32 by norm_num]; exact hW_dvd32)
      interval_cases k
      · rw [hk] at h2dvdW; exact absurd h2dvdW (by decide)
      · exact absurd (by simpa using hk) hWne2
      · have hGW24 : Nat.card (G ⧸ W) = 24 := by have := W.card_mul_index; rw [hk, hG] at this; change W.index = 24; omega
        exact card_subgroup_order24 hGW24
      · have hGW12 : Nat.card (G ⧸ W) = 12 := by have := W.card_mul_index; rw [hk, hG] at this; change W.index = 12; omega
        exact (card_subgroup_order12 hGW12).trans (by omega)
      · have hGW6 : Nat.card (G ⧸ W) = 6 := by have := W.card_mul_index; rw [hk, hG] at this; change W.index = 6; omega
        have hb := card_subgroup_pq_le Nat.prime_two h3 (by decide) (by omega : Nat.card (G ⧸ W) = 2 * 3)
        exact (by simpa using hb : Nat.card (Subgroup (G ⧸ W)) ≤ 6).trans (by omega)
      · have hGW3 : Nat.card (G ⧸ W) = 3 := by have := W.card_mul_index; rw [hk, hG] at this; change W.index = 3; omega
        let e0 : Subgroup (G ⧸ W) ≃ {K : Subgroup (G ⧸ W) // (⊥ : Subgroup (G ⧸ W)) ≤ K} :=
          { toFun := fun K => ⟨K, bot_le⟩, invFun := fun K => K.val, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        rw [Nat.card_congr e0, card_interval_prime (⊥ : Subgroup (G ⧸ W)) h3 (by rw [Subgroup.index_bot, hGW3])]; omega
    omega
  · -- ¬ H ⊴ M: S1 ≤ 1 (≤ 2), S2 ≤ 7 (≤ 14), S4 ≤ 35 (≤ 175), S8 ≤ 7 (≤ 35), S16 ≤ 1 (≤ 5) => 231 ≤ 236!
    let : Fintype {U : Subgroup G // H ≤ U ∧ U ≤ M} := Fintype.ofFinite _
    rw [normal_prime_index_interval_sum M H hHM]
    let S1 := Finset.univ.filter (fun U : {U : Subgroup G // H ≤ U ∧ U ≤ M} => U.val.relIndex M = 1)
    let S2 := Finset.univ.filter (fun U : {U : Subgroup G // H ≤ U ∧ U ≤ M} => U.val.relIndex M = 2)
    let S4 := Finset.univ.filter (fun U : {U : Subgroup G // H ≤ U ∧ U ≤ M} => U.val.relIndex M = 4)
    let S8 := Finset.univ.filter (fun U : {U : Subgroup G // H ≤ U ∧ U ≤ M} => U.val.relIndex M = 8)
    let S16 := Finset.univ.filter (fun U : {U : Subgroup G // H ≤ U ∧ U ≤ M} => U.val.relIndex M = 16)
    have hopts (U : {U : Subgroup G // H ≤ U ∧ U ≤ M}) :
        U.val.relIndex M = 1 ∨ U.val.relIndex M = 2 ∨ U.val.relIndex M = 4 ∨
        U.val.relIndex M = 8 ∨ U.val.relIndex M = 16 := by
      have hm := Subgroup.relIndex_mul_relIndex H U.val M U.property.1 U.property.2
      rw [hHrel16] at hm
      obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (show U.val.relIndex M ∣ 2 ^ 4 from ⟨H.relIndex U.val, by linarith⟩)
      interval_cases k <;> simp_all
    have hunion : S1 ∪ S2 ∪ S4 ∪ S8 ∪ S16 = Finset.univ := by
      ext U; simp only [S1, S2, S4, S8, S16, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases hopts U with h | h | h | h | h <;> simp [h]
    have d1 : Disjoint S1 S2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    have d2 : Disjoint (S1 ∪ S2) S4 := by
      rw [Finset.disjoint_left]; intro U hU hU4
      simp only [S1, S2, S4, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hU hU4; omega
    have d3 : Disjoint (S1 ∪ S2 ∪ S4) S8 := by
      rw [Finset.disjoint_left]; intro U hU hU8
      simp only [S1, S2, S4, S8, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hU hU8; omega
    have d4 : Disjoint (S1 ∪ S2 ∪ S4 ∪ S8) S16 := by
      rw [Finset.disjoint_left]; intro U hU hU16
      simp only [S1, S2, S4, S8, S16, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hU hU16; omega
    rw [← hunion, Finset.sum_union d4, Finset.sum_union d3, Finset.sum_union d2, Finset.sum_union d1]
    let fU (U : {U : Subgroup G // H ≤ U ∧ U ≤ M}) : ℕ :=
      1 + Nat.card {K : Subgroup G // K ⊓ M = U.val ∧ ¬ K ≤ M}
    change (∑ U ∈ S1, fU U) + (∑ U ∈ S2, fU U) + (∑ U ∈ S4, fU U) + (∑ U ∈ S8, fU U) + (∑ U ∈ S16, fU U) ≤ _
    have hfib_syl (U : {U : Subgroup G // H ≤ U ∧ U ≤ M}) :
        Nat.card {K : Subgroup G // K ⊓ M = U.val ∧ ¬ K ≤ M} ≤
          if U.val.relIndex M ≤ 2 then 1 else 4 := by
      have hm1 := Subgroup.relIndex_mul_relIndex H U.val M U.property.1 U.property.2
      have hm2 := Subgroup.relIndex_mul_relIndex U.val (Subgroup.normalizer (U.val : Set G) ⊓ M) M
        (le_inf Subgroup.le_normalizer U.property.2) inf_le_right
      rw [hHrel16] at hm1
      have hNM_le8 : U.val.relIndex (Subgroup.normalizer (U.val : Set G) ⊓ M) ∣ 8 := by
        by_cases hUH : U.val = H
        · -- Since ¬ H ⊴ M, [N_M(H) : H] is a proper divisor of 16, hence divides 8!
          rw [hUH] at hm2 ⊢
          have hNM_ne16 : H.relIndex (Subgroup.normalizer (H : Set G) ⊓ M) ≠ 16 := fun h16 => by
            rw [h16, hHrel16] at hm2
            have hMle : M ≤ Subgroup.normalizer (H : Set G) ⊓ M := Subgroup.relIndex_eq_one.mp (by omega)
            apply hHnormM; constructor; intro ⟨h, hhM⟩ hh ⟨m, hm⟩
            exact (Subgroup.mem_normalizer_iff.mp (hMle hm).1 h).mp hh
          have hd16 : H.relIndex (Subgroup.normalizer (H : Set G) ⊓ M) ∣ 16 := hHrel16 ▸ ⟨_, hm2.symm⟩
          obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (show _ ∣ 2 ^ 4 from hd16)
          interval_cases k
          · rw [hk]; decide
          · rw [hk]; decide
          · rw [hk]; decide
          · rw [hk]; decide
          · exact absurd (by simpa using hk) hNM_ne16
        · have hHU_ne1 : H.relIndex U.val ≠ 1 := fun h1 => hUH (le_antisymm (Subgroup.relIndex_eq_one.mp h1) U.property.1)
          have hHU_pos : 0 < H.relIndex U.val := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
          have hU_dvd8 : U.val.relIndex M ∣ 8 := by
            obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (show U.val.relIndex M ∣ 2 ^ 4 from ⟨H.relIndex U.val, by linarith⟩)
            interval_cases k
            · rw [hk]; decide
            · rw [hk]; decide
            · rw [hk]; decide
            · rw [hk]; decide
            · exfalso; rw [hk] at hm1; omega
          exact dvd_trans ⟨_, hm2.symm⟩ hU_dvd8
      have hndvd3 : ¬ 3 ∣ U.val.relIndex (Subgroup.normalizer (U.val : Set G) ⊓ M) := fun h =>
        (by decide : ¬ 3 ∣ 8) (h.trans hNM_le8)
      rcases normal_prime_index_fiber_sylow M h3 hM U.val U.property.2 hndvd3 with h0 | ⟨n, hle, hdn, hmod⟩
      · split_ifs <;> omega
      · have hn8 : n ∣ 8 := hdn.trans hNM_le8
        have hnle_U : n ≤ U.val.relIndex M :=
          (Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) hdn).trans
            (Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) ⟨_, hm2.symm⟩)
        have hnle8 := Nat.le_of_dvd (by decide) hn8
        have hnpos : 0 < n := Nat.pos_of_ne_zero (fun h0 => by rw [h0] at hn8; revert hn8; decide)
        interval_cases n
        · split_ifs <;> omega
        · exfalso; revert hmod; decide
        · exfalso; revert hn8; decide
        · split_ifs with h2 <;> [omega; exact hle]
        · exfalso; revert hn8; decide
        · exfalso; revert hn8; decide
        · exfalso; revert hn8; decide
        · exfalso; revert hmod; decide
    have hc1 : S1.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => Subtype.ext (
      (le_antisymm a.property.2 (Subgroup.relIndex_eq_one.mp (Finset.mem_filter.mp ha).2)).trans
        (le_antisymm b.property.2 (Subgroup.relIndex_eq_one.mp (Finset.mem_filter.mp hb).2)).symm)
    have hc16 : S16.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => Subtype.ext (by
      have haH : a.val = H := by
        have hm := Subgroup.relIndex_mul_relIndex H a.val M a.property.1 a.property.2
        rw [(Finset.mem_filter.mp ha).2, hHrel16] at hm; exact le_antisymm (Subgroup.relIndex_eq_one.mp (by omega)) a.property.1
      have hbH : b.val = H := by
        have hm := Subgroup.relIndex_mul_relIndex H b.val M b.property.1 b.property.2
        rw [(Finset.mem_filter.mp hb).2, hHrel16] at hm; exact le_antisymm (Subgroup.relIndex_eq_one.mp (by omega)) b.property.1
      exact haH.trans hbH.symm)
    have hidx_equiv (d : ℕ) :
        (Finset.univ.filter (fun U : {U : Subgroup G // H ≤ U ∧ U ≤ M} => U.val.relIndex M = d)).card =
          Nat.card {U : Subgroup M // H.subgroupOf M ≤ U ∧ U.index = d} := by
      let e : {U : {U : Subgroup G // H ≤ U ∧ U ≤ M} // U.val.relIndex M = d} ≃
          {U : Subgroup M // H.subgroupOf M ≤ U ∧ U.index = d} :=
        { toFun := fun x => ⟨x.val.val.subgroupOf M, Subgroup.subgroupOf_mono M x.val.property.1, x.property⟩
          invFun := fun x => ⟨(intervalSubgroupOfEquiv M H hHM).symm ⟨x.val, x.property.1⟩, by
            have : ((intervalSubgroupOfEquiv M H hHM).symm ⟨x.val, x.property.1⟩).val.subgroupOf M = x.val :=
              congrArg Subtype.val ((intervalSubgroupOfEquiv M H hHM).right_inv ⟨x.val, x.property.1⟩)
            change (((intervalSubgroupOfEquiv M H hHM).symm ⟨x.val, x.property.1⟩).val.subgroupOf M).index = d
            rw [this]; exact x.property.2⟩
          left_inv := fun x => Subtype.ext ((intervalSubgroupOfEquiv M H hHM).left_inv x.val)
          right_inv := fun x => Subtype.ext (by
            change ((intervalSubgroupOfEquiv M H hHM).toFun ((intervalSubgroupOfEquiv M H hHM).invFun ⟨x.val, x.property.1⟩)).val = x.val
            rw [(intervalSubgroupOfEquiv M H hHM).right_inv]) }
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr e]
    have hc2 : S2.card ≤ 7 := (hidx_equiv 2).symm ▸ non_normal_index2_count_le_16 (H.subgroupOf M) hHrel16 hHnormM
    have hc4 : S4.card ≤ 35 := (hidx_equiv 4).symm ▸ (card_interval_16 (H.subgroupOf M) hHrel16).2.1
    have hc8 : S8.card ≤ 7 := (hidx_equiv 8).symm ▸ non_normal_index_half_count_le_16 (H.subgroupOf M) hHrel16 hHnormM
    have s1 : (∑ U ∈ S1, fU U) ≤ 2 := by
      calc (∑ U ∈ S1, fU U) ≤ ∑ _U ∈ S1, 2 := Finset.sum_le_sum fun U hU => by
              have := hfib_syl U; rw [if_pos (by have := (Finset.mem_filter.mp hU).2; omega)] at this; dsimp only [fU]; omega
        _ ≤ 2 := by rw [Finset.sum_const, smul_eq_mul]; omega
    have s2 : (∑ U ∈ S2, fU U) ≤ 14 := by
      calc (∑ U ∈ S2, fU U) ≤ ∑ _U ∈ S2, 2 := Finset.sum_le_sum fun U hU => by
              have := hfib_syl U; rw [if_pos (by have := (Finset.mem_filter.mp hU).2; omega)] at this; dsimp only [fU]; omega
        _ ≤ 14 := by rw [Finset.sum_const, smul_eq_mul]; omega
    have s4 : (∑ U ∈ S4, fU U) ≤ 175 := by
      calc (∑ U ∈ S4, fU U) ≤ ∑ _U ∈ S4, 5 := Finset.sum_le_sum fun U _ => by
              have := hfib_syl U; dsimp only [fU]; split_ifs at this <;> omega
        _ ≤ 175 := by rw [Finset.sum_const, smul_eq_mul]; omega
    have s8 : (∑ U ∈ S8, fU U) ≤ 35 := by
      calc (∑ U ∈ S8, fU U) ≤ ∑ _U ∈ S8, 5 := Finset.sum_le_sum fun U _ => by
              have := hfib_syl U; dsimp only [fU]; split_ifs at this <;> omega
        _ ≤ 35 := by rw [Finset.sum_const, smul_eq_mul]; omega
    have s16 : (∑ U ∈ S16, fU U) ≤ 5 := by
      calc (∑ U ∈ S16, fU U) ≤ ∑ _U ∈ S16, 5 := Finset.sum_le_sum fun U _ => by
              have := hfib_syl U; dsimp only [fU]; split_ifs at this <;> omega
        _ ≤ 5 := by rw [Finset.sum_const, smul_eq_mul]; omega
    omega

/-- Case `m = 48`: `|G| ≤ 100`, solvable, non-normal minimally transitive `H` ⇒ `|[H, G]| ≤ 236`. -/
private lemma case_48_min_trans_norm {G : Type} [Group G] [Finite G] [Group.IsSolvable G]
    (P₀ M H : Subgroup G) [hP₀norm : P₀.Normal] [hMnorm : M.Normal]
    (hP₀leM : P₀ ≤ M) (hP₀16 : Nat.card P₀ = 16) (hM2 : M.index = 2)
    (hG96 : Nat.card G = 96) (hH : H.index = 48) (hH2 : Nat.card H = 2) (hnot : ¬ H.Normal)
    (hHM : H ≤ M) (hHP₀ : H ≤ P₀) (hHrel8 : (H.subgroupOf P₀).index = 8) (hM48 : Nat.card M = 48)
    (hGP₀6 : Nat.card (G ⧸ P₀) = 6)
    (hJ2_card : Nat.card {J : Subgroup (G ⧸ P₀) // Nat.card J = 2} ≤ 3)
    (hHnormP₀ : (H.subgroupOf P₀).Normal) :
    Nat.card {K : Subgroup G // H ≤ K ∧ K ≤ M} +
      Nat.card {K : Subgroup G // H ≤ K ∧ Nat.card (K.map (QuotientGroup.mk' P₀)) = 2} +
      Nat.card {K : Subgroup G // H ≤ K ∧ K.map (QuotientGroup.mk' P₀) = ⊤} ≤ 236 := by
  classical
  have h3 : Nat.Prime 3 := by decide
  let π₀ := QuotientGroup.mk' P₀
  let BM := {K : Subgroup G // H ≤ K ∧ K ≤ M}
  let B2 := {K : Subgroup G // H ≤ K ∧ Nat.card (K.map π₀) = 2}
  let Btop := {K : Subgroup G // H ≤ K ∧ K.map π₀ = ⊤}
  change Nat.card BM + Nat.card B2 + Nat.card Btop ≤ 236
  --   |BM| ≤ 54 (by card_interval_24_le on M of order 48!),
  --   |B2| ≤ 3 * 51 = 153 (by sum_index_interval_8),
  --   |Btop| ≤ 16 (via W = normalClosure H, |W| ∈ {4, 8, 16}; |W| = 4 uses order24_surj_S3_count_le_11 ≤ 11!)
  -- Total ≤ 54 + 153 + 16 = 223 ≤ 236!!
  have hBM : Nat.card BM ≤ 54 := by
    rw [Nat.card_congr (intervalSubgroupOfEquiv M H hHM)]
    have hHrel24 : (H.subgroupOf M).index = 24 := by
      have hm := Subgroup.relIndex_mul_index hHM; rw [hM2, hH] at hm
      change (H.subgroupOf M).index * 2 = 48 at hm; omega
    exact card_interval_24_le (H.subgroupOf M) (by omega) hHrel24
  have hB2 : Nat.card B2 ≤ 153 := by
    let J2 := {J : Subgroup (G ⧸ P₀) // Nat.card J = 2}
    let : Fintype J2 := Fintype.ofFinite _
    let : ∀ J : J2, Fintype {K : Subgroup G // H ≤ K ∧ K.map π₀ = J.val} := fun _ => Fintype.ofFinite _
    let e2 : B2 ≃ (J : J2) × {K : Subgroup G // H ≤ K ∧ K.map π₀ = J.val} :=
      { toFun := fun K => ⟨⟨K.val.map π₀, K.property.2⟩, ⟨K.val, K.property.1, rfl⟩⟩
        invFun := fun ⟨J, K⟩ => ⟨K.val, K.property.1, K.property.2.symm ▸ J.property⟩
        left_inv := fun _ => rfl
        right_inv := fun ⟨⟨J, hJ⟩, ⟨K, hHK, hmap⟩⟩ => by dsimp only at hmap; subst hmap; rfl }
    rw [Nat.card_congr e2, Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hfib51 (J : J2) : Fintype.card {K : Subgroup G // H ≤ K ∧ K.map π₀ = J.val} ≤ 51 := by
      rw [← Nat.card_eq_fintype_card]
      let MJ := J.val.comap π₀
      have hP₀leMJ : P₀ ≤ MJ := fun p hp => Subgroup.mem_comap.mpr (by
        rw [show π₀ p = (p : G ⧸ P₀) from rfl, (QuotientGroup.eq_one_iff p).mpr hp]; exact J.val.one_mem)
      have hP₀idxMJ : (P₀.subgroupOf MJ).index = 2 := by
        have hMJidx : MJ.index = 3 := by
          rw [Subgroup.index_comap_of_surjective J.val (QuotientGroup.mk'_surjective P₀)]
          have := J.val.card_mul_index; rw [J.property, hGP₀6] at this; omega
        have hP₀idx : P₀.index = 6 := by have := P₀.card_mul_index; rw [hP₀16, hG96] at this; omega
        have hm := Subgroup.relIndex_mul_index hP₀leMJ; rw [hMJidx, hP₀idx] at hm; change (P₀.subgroupOf MJ).index * 3 = 6 at hm; omega
      have hP₀normMJ : (P₀.subgroupOf MJ).Normal := Subgroup.Normal.subgroupOf hP₀norm MJ
      have hKleMJ (K : Subgroup G) (hmap : K.map π₀ = J.val) : K ≤ MJ := fun x hx => by
        change π₀ x ∈ J.val; rw [← hmap]; exact Subgroup.mem_map_of_mem π₀ hx
      have hnotP₀ (K : Subgroup G) (hmap : K.map π₀ = J.val) : ¬ K ≤ P₀ := fun hle => by
        have hbot : K.map π₀ = ⊥ := eq_bot_iff.mpr (by rintro _ ⟨x, hx, rfl⟩; exact (QuotientGroup.eq_one_iff x).mpr (hle hx))
        have h1 := J.property; rw [← hmap, hbot, Subgroup.card_bot] at h1; omega
      let g : {K : Subgroup G // H ≤ K ∧ K.map π₀ = J.val} →
          {L : Subgroup MJ // H.subgroupOf MJ ≤ L ∧ ¬ L ≤ P₀.subgroupOf MJ} := fun K =>
        ⟨K.val.subgroupOf MJ, Subgroup.subgroupOf_mono MJ K.property.1,
         fun hle => hnotP₀ K.val K.property.2 (fun x hx => hle (show (⟨x, hKleMJ K.val K.property.2 hx⟩ : MJ) ∈ K.val.subgroupOf MJ from hx))⟩
      have hg : Function.Injective g := fun a b h => by
        have hsub := Subgroup.subgroupOf_inj.mp (congrArg Subtype.val h)
        rw [inf_eq_left.mpr (hKleMJ a.val a.property.2), inf_eq_left.mpr (hKleMJ b.val b.property.2)] at hsub
        exact Subtype.ext hsub
      let : Fintype {U : Subgroup (P₀.subgroupOf MJ) // (H.subgroupOf MJ).subgroupOf (P₀.subgroupOf MJ) ≤ U} := Fintype.ofFinite _
      have hidx8 : ((H.subgroupOf MJ).subgroupOf (P₀.subgroupOf MJ)).index = 8 := by
        let eP : P₀.subgroupOf MJ ≃* P₀ := Subgroup.subgroupOfEquivOfLe hP₀leMJ
        have hmap : ((H.subgroupOf MJ).subgroupOf (P₀.subgroupOf MJ)).map eP.toMonoidHom = H.subgroupOf P₀ := by
          ext ⟨x, hx⟩; simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, MulEquiv.coe_toMonoidHom, eP,
            subgroupOfEquivOfLe_apply']
          exact ⟨fun ⟨⟨⟨y, _⟩, _⟩, ha, hax⟩ => by have : y = x := congrArg Subtype.val hax; subst this; exact ha, fun hxH => ⟨⟨⟨x, hP₀leMJ hx⟩, hx⟩, hxH, rfl⟩⟩
        exact (Subgroup.index_map_equiv _ eP).symm.trans (by change (Subgroup.map eP.toMonoidHom _).index = _; rw [hmap]; exact hHrel8)
      exact ((Nat.card_le_card_of_injective g hg).trans
        (card_out_of_index_two_le_sum (P₀.subgroupOf MJ) (H.subgroupOf MJ) hP₀idxMJ (Subgroup.subgroupOf_mono MJ hHP₀))).trans
        (sum_index_interval_8 _ hidx8)
    calc (∑ J : J2, Fintype.card {K : Subgroup G // H ≤ K ∧ K.map π₀ = J.val}) ≤ ∑ _J : J2, 51 := Finset.sum_le_sum fun J _ => hfib51 J
      _ = Nat.card J2 * 51 := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
      _ ≤ 153 := by dsimp only [J2] at *; omega
  have hBtop : Nat.card Btop ≤ 16 := by
    let W := Subgroup.normalClosure (H : Set G)
    have hWnorm : W.Normal := Subgroup.normalClosure_normal
    have hHW : H ≤ W := Subgroup.le_normalClosure
    have hWleP₀ : W ≤ P₀ := Subgroup.normalClosure_le_normal hHP₀
    have hWneH : W ≠ H := fun h => hnot (h ▸ hWnorm)
    have hWleK (K : Btop) : W ≤ K.val := by
      have hsup : K.val ⊔ P₀ = ⊤ := by
        have := congrArg (Subgroup.comap π₀) K.property.2
        simpa [π₀, Subgroup.comap_map_eq, QuotientGroup.ker_mk'] using this
      dsimp only [W]; rw [Subgroup.normalClosure, Subgroup.closure_le]
      intro x hx
      obtain ⟨h, hhH, hconj⟩ := Group.mem_conjugatesOfSet_iff.mp hx
      obtain ⟨g, rfl⟩ := isConj_iff.mp hconj
      obtain ⟨k, hk, p, hp, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp (hsup ▸ Subgroup.mem_top g)
      have hpH : p * h * p⁻¹ ∈ H := hHnormP₀.conj_mem ⟨h, hHP₀ hhH⟩ hhH ⟨p, hp⟩
      have heq : (k * p) * h * (k * p)⁻¹ = k * (p * h * p⁻¹) * k⁻¹ := by group
      rw [heq]; exact K.val.mul_mem (K.val.mul_mem hk (K.property.1 hpH)) (K.val.inv_mem hk)
    let πW := QuotientGroup.mk' W
    have hW_dvd16 : Nat.card W ∣ 16 := hP₀16 ▸ Subgroup.card_dvd_of_le hWleP₀
    have h2dvdW : 2 ∣ Nat.card W := hH2 ▸ Subgroup.card_dvd_of_le hHW
    have hWne2 : Nat.card W ≠ 2 := fun h2 => hWneH (Subgroup.eq_of_le_of_card_ge hHW (by rw [h2, hH2])).symm
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
      (show Nat.card W ∣ 2 ^ 4 from by rw [show (2 : ℕ) ^ 4 = 16 by norm_num]; exact hW_dvd16)
    interval_cases k
    · rw [hk] at h2dvdW; exact absurd h2dvdW (by decide)
    · exact absurd (by simpa using hk) hWne2
    · -- |W| = 4: |G / W| = 24, apply order24_surj_S3_count_le_11 to (P₀/W, M/W, G/W)!
      have hGW24 : Nat.card (G ⧸ W) = 24 := by have := W.card_mul_index; rw [hk, hG96] at this; change W.index = 24; omega
      let VW := P₀.map πW
      let MW := M.map πW
      have : VW.Normal := Subgroup.Normal.map hP₀norm πW (QuotientGroup.mk'_surjective W)
      have : MW.Normal := Subgroup.Normal.map hMnorm πW (QuotientGroup.mk'_surjective W)
      have hVW_le : VW ≤ MW := Subgroup.map_mono hP₀leM
      have hVW4 : Nat.card VW = 4 := by
        have hcomap : VW.comap πW = P₀ := by rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr hWleP₀]
        have hidx : VW.index = 6 := by
          rw [← Subgroup.index_comap_of_surjective VW (QuotientGroup.mk'_surjective W), hcomap]
          have := P₀.card_mul_index; rw [hP₀16, hG96] at this; omega
        have := VW.card_mul_index; rw [hidx, hGW24] at this; omega
      have hMW2 : MW.index = 2 := by
        have hcomap : MW.comap πW = M := by rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr (hWleP₀.trans hP₀leM)]
        rw [← Subgroup.index_comap_of_surjective MW (QuotientGroup.mk'_surjective W), hcomap, hM2]
      let g : Btop → {L : Subgroup (G ⧸ W) // L.map (QuotientGroup.mk' VW) = ⊤} := fun K =>
        ⟨K.val.map πW, by
          rw [eq_top_iff]; intro q _
          obtain ⟨qW, rfl⟩ := QuotientGroup.mk'_surjective VW q
          obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective W qW
          have hsup : K.val ⊔ P₀ = ⊤ := by
            have := congrArg (Subgroup.comap π₀) K.property.2
            simpa [π₀, Subgroup.comap_map_eq, QuotientGroup.ker_mk'] using this
          obtain ⟨k, hk, p, hp, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp (hsup ▸ Subgroup.mem_top x)
          refine ⟨πW k, Subgroup.mem_map_of_mem πW hk, ?_⟩
          show (πW k : (G ⧸ W) ⧸ VW) = (πW (k * p) : (G ⧸ W) ⧸ VW)
          rw [map_mul, QuotientGroup.eq, inv_mul_cancel_left]
          exact Subgroup.mem_map_of_mem πW hp⟩
      have hg : Function.Injective g := fun a b h => by
        have h1 := congrArg (Subgroup.comap πW) (congrArg Subtype.val h)
        rw [Subgroup.comap_map_eq, Subgroup.comap_map_eq, QuotientGroup.ker_mk',
          sup_eq_left.mpr (hWleK a), sup_eq_left.mpr (hWleK b)] at h1
        exact Subtype.ext h1
      exact ((Nat.card_le_card_of_injective g hg).trans
        (order24_surj_S3_count_le_11 VW MW hVW_le hGW24 hVW4 hMW2)).trans (by omega)
    · -- |W| = 8 => |G / W| = 12 => ≤ 16!
      let g : Btop → Subgroup (G ⧸ W) := fun K => K.val.map πW
      have hg : Function.Injective g := fun a b h => by
        have h1 := congrArg (Subgroup.comap πW) h
        rw [Subgroup.comap_map_eq, Subgroup.comap_map_eq, QuotientGroup.ker_mk',
          sup_eq_left.mpr (hWleK a), sup_eq_left.mpr (hWleK b)] at h1
        exact Subtype.ext h1
      have hGW12 : Nat.card (G ⧸ W) = 12 := by have := W.card_mul_index; rw [hk, hG96] at this; change W.index = 12; omega
      exact (Nat.card_le_card_of_injective g hg).trans (card_subgroup_order12 hGW12)
    · -- |W| = 16 => |G / W| = 6 => ≤ 6 ≤ 16!
      let g : Btop → Subgroup (G ⧸ W) := fun K => K.val.map πW
      have hg : Function.Injective g := fun a b h => by
        have h1 := congrArg (Subgroup.comap πW) h
        rw [Subgroup.comap_map_eq, Subgroup.comap_map_eq, QuotientGroup.ker_mk',
          sup_eq_left.mpr (hWleK a), sup_eq_left.mpr (hWleK b)] at h1
        exact Subtype.ext h1
      have hGW6 : Nat.card (G ⧸ W) = 6 := by have := W.card_mul_index; rw [hk, hG96] at this; change W.index = 6; omega
      have hb := card_subgroup_pq_le Nat.prime_two h3 (by decide) (by omega : Nat.card (G ⧸ W) = 2 * 3)
      exact (Nat.card_le_card_of_injective g hg).trans ((by simpa using hb : Nat.card (Subgroup (G ⧸ W)) ≤ 6).trans (by omega))
  omega

private lemma case_48_min_trans_not_norm_B2 {G : Type} [Group G] [Finite G]
    (P₀ H : Subgroup G) [hP₀norm : P₀.Normal]
    (hP₀16 : Nat.card P₀ = 16) (hG96 : Nat.card G = 96)
    (hHP₀ : H ≤ P₀) (hGP₀6 : Nat.card (G ⧸ P₀) = 6)
    (hJ2_card : Nat.card {J : Subgroup (G ⧸ P₀) // Nat.card J = 2} ≤ 3)
    (hsum_N_le23 : ∀ [Fintype {U : Subgroup P₀ // H.subgroupOf P₀ ≤ U}],
      (∑ U : {U : Subgroup P₀ // H.subgroupOf P₀ ≤ U},
        U.val.relIndex (Subgroup.normalizer (U.val : Set P₀))) ≤ 23) :
    Nat.card {K : Subgroup G // H ≤ K ∧ Nat.card (K.map (QuotientGroup.mk' P₀)) = 2} ≤ 69 := by
  classical
  let π₀ := QuotientGroup.mk' P₀
  let B2 := {K : Subgroup G // H ≤ K ∧ Nat.card (K.map π₀) = 2}
  change Nat.card B2 ≤ 69
  let J2 := {J : Subgroup (G ⧸ P₀) // Nat.card J = 2}
  let : Fintype J2 := Fintype.ofFinite _
  let : ∀ J : J2, Fintype {K : Subgroup G // H ≤ K ∧ K.map π₀ = J.val} := fun _ => Fintype.ofFinite _
  let e2 : B2 ≃ (J : J2) × {K : Subgroup G // H ≤ K ∧ K.map π₀ = J.val} :=
    { toFun := fun K => ⟨⟨K.val.map π₀, K.property.2⟩, ⟨K.val, K.property.1, rfl⟩⟩
      invFun := fun ⟨J, K⟩ => ⟨K.val, K.property.1, K.property.2.symm ▸ J.property⟩
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨J, hJ⟩, ⟨K, hHK, hmap⟩⟩ => by dsimp only at hmap; subst hmap; rfl }
  rw [Nat.card_congr e2, Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hfib23 (J : J2) : Fintype.card {K : Subgroup G // H ≤ K ∧ K.map π₀ = J.val} ≤ 23 := by
    rw [← Nat.card_eq_fintype_card]
    let MJ := J.val.comap π₀
    have hP₀leMJ : P₀ ≤ MJ := fun p hp => Subgroup.mem_comap.mpr (by
      rw [show π₀ p = (p : G ⧸ P₀) from rfl, (QuotientGroup.eq_one_iff p).mpr hp]; exact J.val.one_mem)
    have hP₀idxMJ : (P₀.subgroupOf MJ).index = 2 := by
      have hMJidx : MJ.index = 3 := by
        rw [Subgroup.index_comap_of_surjective J.val (QuotientGroup.mk'_surjective P₀)]
        have := J.val.card_mul_index; rw [J.property, hGP₀6] at this; omega
      have hP₀idx : P₀.index = 6 := by have := P₀.card_mul_index; rw [hP₀16, hG96] at this; omega
      have hm := Subgroup.relIndex_mul_index hP₀leMJ; rw [hMJidx, hP₀idx] at hm; change (P₀.subgroupOf MJ).index * 3 = 6 at hm; omega
    have hP₀normMJ : (P₀.subgroupOf MJ).Normal := Subgroup.Normal.subgroupOf hP₀norm MJ
    have hKleMJ (K : Subgroup G) (hmap : K.map π₀ = J.val) : K ≤ MJ := fun x hx => by
      change π₀ x ∈ J.val; rw [← hmap]; exact Subgroup.mem_map_of_mem π₀ hx
    have hnotP₀ (K : Subgroup G) (hmap : K.map π₀ = J.val) : ¬ K ≤ P₀ := fun hle => by
      have hbot : K.map π₀ = ⊥ := eq_bot_iff.mpr (by rintro _ ⟨x, hx, rfl⟩; exact (QuotientGroup.eq_one_iff x).mpr (hle hx))
      have h1 := J.property; rw [← hmap, hbot, Subgroup.card_bot] at h1; omega
    let PM := P₀.subgroupOf MJ
    let HM := H.subgroupOf MJ
    let : Fintype {U : Subgroup MJ // HM ≤ U ∧ U ≤ PM} := Fintype.ofFinite _
    let : ∀ U : {U : Subgroup MJ // HM ≤ U ∧ U ≤ PM},
        Fintype {L : Subgroup MJ // L ⊓ PM = U.val ∧ ¬ L ≤ PM} := fun _ => Fintype.ofFinite _
    let f : {K : Subgroup G // H ≤ K ∧ K.map π₀ = J.val} →
        (U : {U : Subgroup MJ // HM ≤ U ∧ U ≤ PM}) × {L : Subgroup MJ // L ⊓ PM = U.val ∧ ¬ L ≤ PM} := fun K =>
      ⟨⟨K.val.subgroupOf MJ ⊓ PM, le_inf (Subgroup.subgroupOf_mono MJ K.property.1) (Subgroup.subgroupOf_mono MJ hHP₀), inf_le_right⟩,
       ⟨K.val.subgroupOf MJ, rfl, fun hle => hnotP₀ K.val K.property.2 (fun x hx => hle (show (⟨x, hKleMJ K.val K.property.2 hx⟩ : MJ) ∈ K.val.subgroupOf MJ from hx))⟩⟩
    have hf : Function.Injective f := fun a b h => by
      have h2 := congrArg (fun x : (U : {U : Subgroup MJ // HM ≤ U ∧ U ≤ PM}) × {L : Subgroup MJ // L ⊓ PM = U.val ∧ ¬ L ≤ PM} => x.2.val) h
      have hsub := Subgroup.subgroupOf_inj.mp h2
      rw [inf_eq_left.mpr (hKleMJ a.val a.property.2), inf_eq_left.mpr (hKleMJ b.val b.property.2)] at hsub
      exact Subtype.ext hsub
    refine (Nat.card_le_card_of_injective f hf).trans ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    -- Transfer sum to U ∈ [H.subgroupOf P₀, P₀] and bound each term by U.relIndex (N_{P₀}(U))!
    let eP : PM ≃* P₀ := Subgroup.subgroupOfEquivOfLe hP₀leMJ
    let eInt : {U : Subgroup MJ // HM ≤ U ∧ U ≤ PM} ≃ {U : Subgroup P₀ // H.subgroupOf P₀ ≤ U} :=
      { toFun := fun U => ⟨(U.val.subgroupOf PM).map eP.toMonoidHom, fun ⟨x, hx⟩ hxH =>
          ⟨⟨⟨x, hP₀leMJ hx⟩, hx⟩, U.property.1 hxH, rfl⟩⟩
        invFun := fun U => ⟨(U.val.map eP.symm.toMonoidHom).map PM.subtype,
          fun ⟨x, hxM⟩ hxH => ⟨⟨⟨x, hxM⟩, hHP₀ hxH⟩, ⟨⟨x, hHP₀ hxH⟩, U.property hxH, rfl⟩, rfl⟩,
          fun _ ⟨y, _, hy⟩ => hy ▸ y.property⟩
        left_inv := fun U => Subtype.ext (by
          ext ⟨x, hxM⟩; simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, MulEquiv.coe_toMonoidHom,
            Subgroup.coe_subtype, eP, subgroupOfEquivOfLe_apply']
          constructor
          · rintro ⟨⟨⟨a, haM⟩, haP⟩, ⟨⟨b, hbP⟩, ⟨⟨⟨c, hcM⟩, hcP⟩, hcU, hcb⟩, hba⟩, hax⟩
            have h1 : b = c := (congrArg Subtype.val hcb).symm
            have h2 : a = b := congrArg (fun y : PM => y.val.val) hba.symm
            have h3 : a = x := congrArg Subtype.val hax
            subst h3; subst h2; subst h1; exact hcU
          · intro hxU
            have hxP : x ∈ P₀ := U.property.2 hxU
            exact ⟨⟨⟨x, hxM⟩, hxP⟩, ⟨⟨x, hxP⟩, ⟨⟨⟨x, hxM⟩, hxP⟩, hxU, rfl⟩, rfl⟩, rfl⟩)
        right_inv := fun U => Subtype.ext (by
          ext ⟨x, hxP⟩; simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, MulEquiv.coe_toMonoidHom,
            Subgroup.coe_subtype, eP, subgroupOfEquivOfLe_apply']
          constructor
          · rintro ⟨⟨⟨a, haM⟩, haP⟩, ⟨⟨⟨b, hbM⟩, hbP⟩, ⟨⟨c, hcP⟩, hcU, hcb⟩, hba⟩, hax⟩
            have h1 : b = c := congrArg (fun y : PM => y.val.val) hcb.symm
            have h2 : a = b := congrArg Subtype.val hba.symm
            have h3 : a = x := congrArg Subtype.val hax
            subst h3; subst h2; subst h1; exact hcU
          · intro hxU
            exact ⟨⟨⟨x, hP₀leMJ hxP⟩, hxP⟩, ⟨⟨⟨x, hP₀leMJ hxP⟩, hxP⟩, ⟨⟨x, hxP⟩, hxU, rfl⟩, rfl⟩, rfl⟩) }
    let : Fintype {U : Subgroup P₀ // H.subgroupOf P₀ ≤ U} := Fintype.ofFinite _
    have hstep : (∑ U : {U : Subgroup MJ // HM ≤ U ∧ U ≤ PM}, Fintype.card {L : Subgroup MJ // L ⊓ PM = U.val ∧ ¬ L ≤ PM}) ≤
        ∑ U : {U : Subgroup MJ // HM ≤ U ∧ U ≤ PM}, (eInt U).val.relIndex (Subgroup.normalizer ((eInt U).val : Set P₀)) := by
      refine Finset.sum_le_sum fun U _ => ?_
      rw [← Nat.card_eq_fintype_card]
      have hf1 := normal_prime_index_fiber_le_normalizer PM Nat.prime_two hP₀idxMJ U.val U.property.2
      refine hf1.trans_eq ?_
      -- Show U.val.relIndex (N_MJ(U) ⊓ PM) = (eInt U).val.relIndex (N_{P₀}(eInt U))!
      have hNcard : Nat.card (Subgroup.normalizer (U.val : Set MJ) ⊓ PM : Subgroup MJ) =
          Nat.card (Subgroup.normalizer ((eInt U).val : Set P₀)) := by
        let eN : (Subgroup.normalizer (U.val : Set MJ) ⊓ PM : Subgroup MJ) ≃
            Subgroup.normalizer ((eInt U).val : Set P₀) :=
          { toFun := fun ⟨⟨x, hxM⟩, hxN, hxP⟩ => ⟨⟨x, hxP⟩, Subgroup.mem_normalizer_iff.mpr fun ⟨y, hyP⟩ => by
              have hmem (z : G) (hzP : z ∈ P₀) : (⟨z, hzP⟩ : P₀) ∈ (eInt U).val ↔ (⟨z, hP₀leMJ hzP⟩ : MJ) ∈ U.val := by
                simp only [eInt, Equiv.coe_fn_mk, Subgroup.mem_map, Subgroup.mem_subgroupOf, MulEquiv.coe_toMonoidHom,
                  eP, subgroupOfEquivOfLe_apply']
                exact ⟨fun ⟨⟨⟨a, _⟩, _⟩, ha, hax⟩ => by have : a = z := congrArg Subtype.val hax; subst this; exact ha,
                  fun hzU => ⟨⟨⟨z, hP₀leMJ hzP⟩, hzP⟩, hzU, rfl⟩⟩
              change (⟨y, hyP⟩ : P₀) ∈ (eInt U).val ↔
                (⟨x * y * x⁻¹, P₀.mul_mem (P₀.mul_mem hxP hyP) (P₀.inv_mem hxP)⟩ : P₀) ∈ (eInt U).val
              rw [hmem y hyP, hmem (x * y * x⁻¹) (P₀.mul_mem (P₀.mul_mem hxP hyP) (P₀.inv_mem hxP))]
              exact Subgroup.mem_normalizer_iff.mp hxN ⟨y, hP₀leMJ hyP⟩⟩
            invFun := fun ⟨⟨x, hxP⟩, hxN⟩ => ⟨⟨x, hP₀leMJ hxP⟩, Subgroup.mem_normalizer_iff.mpr fun ⟨y, hyM⟩ => by
              have hmem (z : G) (hzP : z ∈ P₀) : (⟨z, hzP⟩ : P₀) ∈ (eInt U).val ↔ (⟨z, hP₀leMJ hzP⟩ : MJ) ∈ U.val := by
                simp only [eInt, Equiv.coe_fn_mk, Subgroup.mem_map, Subgroup.mem_subgroupOf, MulEquiv.coe_toMonoidHom,
                  eP, subgroupOfEquivOfLe_apply']
                exact ⟨fun ⟨⟨⟨a, _⟩, _⟩, ha, hax⟩ => by have : a = z := congrArg Subtype.val hax; subst this; exact ha,
                  fun hzU => ⟨⟨⟨z, hP₀leMJ hzP⟩, hzP⟩, hzU, rfl⟩⟩
              constructor
              · intro hyU; have hyP : y ∈ P₀ := U.property.2 hyU
                exact (hmem _ (P₀.mul_mem (P₀.mul_mem hxP hyP) (P₀.inv_mem hxP))).mp ((Subgroup.mem_normalizer_iff.mp hxN ⟨y, hyP⟩).mp ((hmem y hyP).mpr hyU))
              · intro hconj; have hcp : x * y * x⁻¹ ∈ P₀ := U.property.2 hconj
                have hyP : y ∈ P₀ := by
                  have : y = x⁻¹ * (x * y * x⁻¹) * x := by group
                  rw [this]; exact P₀.mul_mem (P₀.mul_mem (P₀.inv_mem hxP) hcp) hxP
                exact (hmem y hyP).mp ((Subgroup.mem_normalizer_iff.mp hxN ⟨y, hyP⟩).mpr ((hmem _ hcp).mpr hconj)),
              hxP⟩
            left_inv := by rintro ⟨⟨x, hxM⟩, hxN, hxP⟩; rfl
            right_inv := by rintro ⟨⟨x, hxP⟩, hxN⟩; rfl }
        exact Nat.card_congr eN
      have hUcard : Nat.card U.val = Nat.card (eInt U).val := by
        rw [← Nat.card_congr (Subgroup.subgroupOfEquivOfLe U.property.2).toEquiv,
          Nat.card_congr (Subgroup.equivMapOfInjective (U.val.subgroupOf PM) eP.toMonoidHom eP.injective).toEquiv]
        rfl
      have hm1 := (U.val.subgroupOf (Subgroup.normalizer (U.val : Set MJ) ⊓ PM)).card_mul_index
      have hm2 := ((eInt U).val.subgroupOf (Subgroup.normalizer ((eInt U).val : Set P₀))).card_mul_index
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe (le_inf Subgroup.le_normalizer U.property.2)).toEquiv,
        hNcard, hUcard] at hm1
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe Subgroup.le_normalizer).toEquiv] at hm2
      exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (hm1.trans hm2.symm)
    refine hstep.trans ?_
    rw [Fintype.sum_equiv eInt _ (fun U => U.val.relIndex (Subgroup.normalizer (U.val : Set P₀))) (fun _ => rfl)]
    exact hsum_N_le23
  calc (∑ J : J2, Fintype.card {K : Subgroup G // H ≤ K ∧ K.map π₀ = J.val}) ≤ ∑ _J : J2, 23 := Finset.sum_le_sum fun J _ => hfib23 J
    _ = Nat.card J2 * 23 := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
    _ ≤ 69 := by dsimp only [J2] at *; omega

private lemma case_48_min_trans_not_norm_BM_Btop {G : Type} [Group G] [Finite G]
    (P₀ M H : Subgroup G) [hP₀norm : P₀.Normal] [hMnorm : M.Normal]
    (hP₀leM : P₀ ≤ M) (hP₀16 : Nat.card P₀ = 16) (hM2 : M.index = 2) (hP₀relM : (P₀.subgroupOf M).index = 3)
    (hG96 : Nat.card G = 96) (hHM : H ≤ M) (hHP₀ : H ≤ P₀) (hHrel8 : (H.subgroupOf P₀).index = 8)
    (hc2_P₀ : Nat.card {U : Subgroup P₀ // H.subgroupOf P₀ ≤ U ∧ U.index = 2} ≤ 3)
    (hc4_P₀ : Nat.card {U : Subgroup P₀ // H.subgroupOf P₀ ≤ U ∧ U.index = 4} ≤ 3)
    (hN_le4 : (H.subgroupOf P₀).relIndex (Subgroup.normalizer ((H.subgroupOf P₀ : Subgroup P₀) : Set P₀)) ≤ 4) :
    Nat.card {K : Subgroup G // H ≤ K ∧ K ≤ M} +
      Nat.card {K : Subgroup G // H ≤ K ∧ K.map (QuotientGroup.mk' P₀) = ⊤} ≤ 115 := by
  classical
  have h3 : Nat.Prime 3 := by decide
  let π₀ := QuotientGroup.mk' P₀
  let BM := {K : Subgroup G // H ≤ K ∧ K ≤ M}
  let Btop := {K : Subgroup G // H ≤ K ∧ K.map π₀ = ⊤}
  -- 2) & 3): Bound |BM| ≤ 28 and |Btop| ≤ 87 simultaneously by partitioning BM_out = {U ∈ BM | ¬ U ≤ P₀} by U ⊓ P₀!
  -- Wait: every K ∈ BM either has K ≤ P₀ (≤ 1 + 3 + 3 + 1 = 8 subgroups!) OR K ∈ BM_out (¬ K ≤ P₀)!
  -- And every K ∈ Btop satisfies ¬ K ≤ M and U' = K ⊓ M ∈ BM_out, with fiber over U' of size ≤ U'.relIndex M = (U' ⊓ P₀).relIndex P₀!
  -- Let's compute BOTH |BM| ≤ 28 AND |Btop| ≤ 87 via the fiber sizes over U ∈ [H.subgroupOf P₀, P₀] in M!
  have hP₀normM : (P₀.subgroupOf M).Normal := Subgroup.Normal.subgroupOf hP₀norm M
  let PM := P₀.subgroupOf M
  let HM := H.subgroupOf M
  let ePM : PM ≃* P₀ := Subgroup.subgroupOfEquivOfLe hP₀leM
  have hfibM_syl (U : Subgroup P₀) (hHU : H.subgroupOf P₀ ≤ U) :
      Nat.card {L : Subgroup M // L ⊓ PM = (U.map ePM.symm.toMonoidHom).map PM.subtype ∧ ¬ L ≤ PM} ≤
        if U.index ≤ 2 then 1 else 4 := by
    let UM : Subgroup M := (U.map ePM.symm.toMonoidHom).map PM.subtype
    change Nat.card {L : Subgroup M // L ⊓ PM = UM ∧ ¬ L ≤ PM} ≤ if U.index ≤ 2 then 1 else 4
    have hUM_le : UM ≤ PM := fun _ ⟨y, _, hy⟩ => hy ▸ y.property
    have hU_rel_eq : UM.relIndex (Subgroup.normalizer (UM : Set M) ⊓ PM) =
        U.relIndex (Subgroup.normalizer (U : Set P₀)) := by
      let eN : (Subgroup.normalizer (UM : Set M) ⊓ PM : Subgroup M) ≃ Subgroup.normalizer (U : Set P₀) :=
        { toFun := fun ⟨⟨x, hxM⟩, hxN, hxP⟩ => ⟨⟨x, hxP⟩, Subgroup.mem_normalizer_iff.mpr fun ⟨y, hyP⟩ => by
            have hmem (z : G) (hzP : z ∈ P₀) : (⟨z, hzP⟩ : P₀) ∈ U ↔ (⟨z, hP₀leM hzP⟩ : M) ∈ UM := by
              simp only [UM, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, Subgroup.coe_subtype, ePM, subgroupOfEquivOfLe_symm_apply']
              exact ⟨fun hzU => ⟨⟨⟨z, hP₀leM hzP⟩, hzP⟩, ⟨⟨z, hzP⟩, hzU, rfl⟩, rfl⟩,
                fun ⟨_, ⟨⟨a, _⟩, haU, hab⟩, hbx⟩ => by
                  have : a = z := (congrArg (fun q : PM => q.val.val) hab).trans (congrArg Subtype.val hbx)
                  subst this; exact haU⟩
            change (⟨y, hyP⟩ : P₀) ∈ U ↔
              (⟨x * y * x⁻¹, P₀.mul_mem (P₀.mul_mem hxP hyP) (P₀.inv_mem hxP)⟩ : P₀) ∈ U
            rw [hmem y hyP, hmem (x * y * x⁻¹) (P₀.mul_mem (P₀.mul_mem hxP hyP) (P₀.inv_mem hxP))]
            exact Subgroup.mem_normalizer_iff.mp hxN ⟨y, hP₀leM hyP⟩⟩
          invFun := fun ⟨⟨x, hxP⟩, hxN⟩ => ⟨⟨x, hP₀leM hxP⟩, Subgroup.mem_normalizer_iff.mpr fun ⟨y, hyM⟩ => by
            have hmem (z : G) (hzP : z ∈ P₀) : (⟨z, hzP⟩ : P₀) ∈ U ↔ (⟨z, hP₀leM hzP⟩ : M) ∈ UM := by
              simp only [UM, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, Subgroup.coe_subtype, ePM, subgroupOfEquivOfLe_symm_apply']
              exact ⟨fun hzU => ⟨⟨⟨z, hP₀leM hzP⟩, hzP⟩, ⟨⟨z, hzP⟩, hzU, rfl⟩, rfl⟩,
                fun ⟨_, ⟨⟨a, _⟩, haU, hab⟩, hbx⟩ => by
                  have : a = z := (congrArg (fun q : PM => q.val.val) hab).trans (congrArg Subtype.val hbx)
                  subst this; exact haU⟩
            constructor
            · intro hyU; have hyP : y ∈ P₀ := hUM_le hyU
              exact (hmem _ (P₀.mul_mem (P₀.mul_mem hxP hyP) (P₀.inv_mem hxP))).mp ((Subgroup.mem_normalizer_iff.mp hxN ⟨y, hyP⟩).mp ((hmem y hyP).mpr hyU))
            · intro hconj; have hcp : x * y * x⁻¹ ∈ P₀ := hUM_le hconj
              have hyP : y ∈ P₀ := by
                have : y = x⁻¹ * (x * y * x⁻¹) * x := by group
                rw [this]; exact P₀.mul_mem (P₀.mul_mem (P₀.inv_mem hxP) hcp) hxP
              exact (hmem y hyP).mp ((Subgroup.mem_normalizer_iff.mp hxN ⟨y, hyP⟩).mpr ((hmem _ hcp).mpr hconj)),
            hxP⟩
          left_inv := fun ⟨⟨_, _⟩, _, _⟩ => rfl, right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
      have hUMcard : Nat.card UM = Nat.card U := by
        rw [Nat.card_congr (Subgroup.equivMapOfInjective _ _ PM.subtype_injective).toEquiv.symm,
          Nat.card_congr (Subgroup.equivMapOfInjective _ _ ePM.symm.injective).toEquiv.symm]
      have hm1 := (UM.subgroupOf (Subgroup.normalizer (UM : Set M) ⊓ PM)).card_mul_index
      have hm2 := (U.subgroupOf (Subgroup.normalizer (U : Set P₀))).card_mul_index
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe (le_inf Subgroup.le_normalizer hUM_le)).toEquiv,
        Nat.card_congr eN, hUMcard] at hm1
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe Subgroup.le_normalizer).toEquiv] at hm2
      exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (hm1.trans hm2.symm)
    have hN_dvd4 : U.relIndex (Subgroup.normalizer (U : Set P₀)) ∣ 4 := by
      have hd8 : U.index ∣ 8 := hHrel8 ▸ Subgroup.index_dvd_of_le hHU
      have hm := Subgroup.relIndex_mul_index (Subgroup.le_normalizer : U ≤ Subgroup.normalizer (U : Set P₀))
      have hrel_dvd : U.relIndex (Subgroup.normalizer (U : Set P₀)) ∣ U.index := ⟨_, hm.symm⟩
      by_cases hU8 : U.index = 8
      · have hUeq : U = H.subgroupOf P₀ := subgroup_eq_of_le_of_index_eq hHU (hU8.trans hHrel8.symm)
        rw [hUeq]; rw [hUeq] at hrel_dvd; rw [hHrel8] at hrel_dvd
        obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (show _ ∣ 2 ^ 3 from hrel_dvd)
        interval_cases k
        · rw [hk]; decide
        · rw [hk]; decide
        · rw [hk]; decide
        · exfalso; have := hN_le4; omega
      · obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (show U.index ∣ 2 ^ 3 from hd8)
        interval_cases k
        · exact hrel_dvd.trans (by rw [hk]; decide)
        · exact hrel_dvd.trans (by rw [hk]; decide)
        · exact hrel_dvd.trans (by rw [hk]; decide)
        · exact absurd (by simpa using hk) hU8
    have hndvd3 : ¬ 3 ∣ UM.relIndex (Subgroup.normalizer (UM : Set M) ⊓ PM) := by
      rw [hU_rel_eq]; intro hd; exact (by decide : ¬ 3 ∣ 4) (hd.trans hN_dvd4)
    rcases normal_prime_index_fiber_sylow PM h3 hP₀relM UM hUM_le hndvd3 with h0 | ⟨n, hle, hdn, hmod⟩
    · split_ifs <;> omega
    · rw [hU_rel_eq] at hdn
      have hn4 : n ∣ 4 := hdn.trans hN_dvd4
      have hnleU : n ≤ U.index := by
        have hm := Subgroup.relIndex_mul_index (Subgroup.le_normalizer : U ≤ Subgroup.normalizer (U : Set P₀))
        exact (Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) hdn).trans
          (Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) ⟨_, hm.symm⟩)
      have hnle4 := Nat.le_of_dvd (by decide) hn4
      have hnpos : 0 < n := Nat.pos_of_ne_zero (fun h0 => by rw [h0] at hn4; revert hn4; decide)
      interval_cases n
      · split_ifs <;> omega
      · exfalso; revert hmod; decide
      · exfalso; revert hn4; decide
      · split_ifs with h2 <;> [omega; exact hle]
  -- Combine BM and Btop: sum over U ∈ [H.subgroupOf P₀, P₀]!
  -- For each U, let f_M(U) = #{L ≤ M | L ⊓ PM = U_M ∧ ¬ L ≤ PM}.
  -- Then |BM| = ∑_U (1 + f_M(U)), and |Btop| ≤ ∑_U (f_M(U) * U.index)!
  -- Wait: check the combined sum |BM| + |Btop| ≤ ∑_U (1 + f_M(U) * (1 + U.index))!!
  --   U.index = 1 (1): 1 + 1 * 2 = 3
  --   U.index = 2 (≤ 3): 1 + 1 * 3 = 4 => 3 * 4 = 12
  --   U.index = 4 (≤ 3): 1 + 4 * 5 = 21 => 3 * 21 = 63
  --   U.index = 8 (1): 1 + 4 * 9 = 37 => 37
  --   Sum = 3 + 12 + 63 + 37 = 115!!
  --   Plus |B2| ≤ 69 => 115 + 69 = 184 ≤ 236!!
  -- OMG! Combining |BM| + |Btop| into ONE sum over U ∈ [H.subgroupOf P₀, P₀] is SO CLEAN!
  have hBM_Btop : Nat.card BM + Nat.card Btop ≤ 115 := by
    let : Fintype {U : Subgroup P₀ // H.subgroupOf P₀ ≤ U} := Fintype.ofFinite _
    let toUM (U : Subgroup P₀) : Subgroup M := (U.map ePM.symm.toMonoidHom).map PM.subtype
    let : ∀ U : {U : Subgroup P₀ // H.subgroupOf P₀ ≤ U},
        Fintype {L : Subgroup M // L ⊓ PM = toUM U.val ∧ ¬ L ≤ PM} := fun _ => Fintype.ofFinite _
    -- 1) |BM| = ∑_U (1 + #{L ≤ M | L ⊓ PM = toUM U ∧ ¬ L ≤ PM})
    have hBM_eq : Nat.card BM = ∑ U : {U : Subgroup P₀ // H.subgroupOf P₀ ≤ U},
        (1 + Fintype.card {L : Subgroup M // L ⊓ PM = toUM U.val ∧ ¬ L ≤ PM}) := by
      rw [Nat.card_congr (intervalSubgroupOfEquiv M H hHM)]
      let : Fintype {V : Subgroup M // HM ≤ V ∧ V ≤ PM} := Fintype.ofFinite _
      rw [normal_prime_index_interval_sum PM HM (Subgroup.subgroupOf_mono M hHP₀)]
      let eV : {U : Subgroup P₀ // H.subgroupOf P₀ ≤ U} ≃ {V : Subgroup M // HM ≤ V ∧ V ≤ PM} :=
        { toFun := fun U => ⟨toUM U.val,
            fun ⟨x, hxM⟩ hxH => ⟨⟨⟨x, hxM⟩, hHP₀ hxH⟩, ⟨⟨x, hHP₀ hxH⟩, U.property hxH, rfl⟩, rfl⟩,
            fun _ ⟨y, _, hy⟩ => hy ▸ y.property⟩
          invFun := fun V => ⟨(V.val.subgroupOf PM).map ePM.toMonoidHom, fun ⟨x, hx⟩ hxH =>
            ⟨⟨⟨x, hP₀leM hx⟩, hx⟩, V.property.1 hxH, rfl⟩⟩
          left_inv := fun U => Subtype.ext (by
            ext ⟨x, hxP⟩; simp only [toUM, Subgroup.mem_map, Subgroup.mem_subgroupOf, MulEquiv.coe_toMonoidHom,
              Subgroup.coe_subtype, ePM, subgroupOfEquivOfLe_apply', subgroupOfEquivOfLe_symm_apply']
            constructor
            · rintro ⟨⟨⟨a, _⟩, _⟩, ⟨_, ⟨⟨b, _⟩, hbU, hba⟩, hab⟩, hax⟩
              have : b = x := (congrArg (fun q : PM => q.val.val) hba).trans ((congrArg Subtype.val hab).trans (congrArg Subtype.val hax))
              subst this; exact hbU
            · intro hxU; exact ⟨⟨⟨x, hP₀leM hxP⟩, hxP⟩, ⟨⟨⟨x, hP₀leM hxP⟩, hxP⟩, ⟨⟨x, hxP⟩, hxU, rfl⟩, rfl⟩, rfl⟩)
          right_inv := fun V => Subtype.ext (by
            ext ⟨x, hxM⟩; simp only [toUM, Subgroup.mem_map, Subgroup.mem_subgroupOf, MulEquiv.coe_toMonoidHom,
              Subgroup.coe_subtype, ePM, subgroupOfEquivOfLe_apply', subgroupOfEquivOfLe_symm_apply']
            constructor
            · rintro ⟨_, ⟨⟨a, _⟩, ⟨⟨⟨b, _⟩, _⟩, hbV, hba⟩, hab⟩, hbx⟩
              have : b = x := (congrArg Subtype.val hba).trans ((congrArg (fun q : PM => q.val.val) hab).trans (congrArg Subtype.val hbx))
              subst this; exact hbV
            · intro hxV; have hxP : x ∈ P₀ := V.property.2 hxV
              exact ⟨⟨⟨x, hxM⟩, hxP⟩, ⟨⟨x, hxP⟩, ⟨⟨⟨x, hxM⟩, hxP⟩, hxV, rfl⟩, rfl⟩, rfl⟩) }
      symm
      exact Fintype.sum_equiv eV
        (fun U => 1 + Fintype.card {L : Subgroup M // L ⊓ PM = toUM U.val ∧ ¬ L ≤ PM})
        (fun V => 1 + Nat.card {L : Subgroup M // L ⊓ PM = V.val ∧ ¬ L ≤ PM})
        (fun U => by simp [eV, Nat.card_eq_fintype_card])
    -- 2) |Btop| ≤ ∑_U (f_M(U) * U.index)!
    have hBtop_le : Nat.card Btop ≤ ∑ U : {U : Subgroup P₀ // H.subgroupOf P₀ ≤ U},
        Fintype.card {L : Subgroup M // L ⊓ PM = toUM U.val ∧ ¬ L ≤ PM} * U.val.index := by
      -- Every K ∈ Btop satisfies ¬ K ≤ M and (K ⊓ M).subgroupOf M ≰ PM!
      have hprops (K : Btop) : ¬ K.val ≤ M ∧ ¬ (K.val ⊓ M).subgroupOf M ≤ PM := by
        have hsup : K.val ⊔ P₀ = ⊤ := by
          have := congrArg (Subgroup.comap π₀) K.property.2
          simpa [π₀, Subgroup.comap_map_eq, QuotientGroup.ker_mk'] using this
        have hnotM : ¬ K.val ≤ M := fun hle => by
          have htop : M = ⊤ := top_le_iff.mp (hsup ▸ sup_le hle hP₀leM)
          rw [htop, Subgroup.index_top] at hM2; omega
        have hnotP : ¬ (K.val ⊓ M).subgroupOf M ≤ PM := fun hle => by
          have hleP₀ : K.val ⊓ M ≤ P₀ := fun x hx => hle (show (⟨x, hx.2⟩ : M) ∈ (K.val ⊓ M).subgroupOf M from hx)
          have htrans : ∀ g : G, ∃ p ∈ P₀, ∃ k ∈ K.val, p * k = g := fun g =>
            Subgroup.mem_sup_of_normal_left.mp (by rw [sup_comm, hsup]; exact Subgroup.mem_top g)
          have hKidx_dvd16 : K.val.index ∣ 16 := by
            rw [← (trans_restrict P₀ K.val htrans).1, ← hP₀16]; exact Subgroup.index_dvd_card _
          have hKM_idx : (K.val ⊓ M).index = 2 * K.val.index := by
            have hm := Subgroup.relIndex_mul_index (inf_le_left : K.val ⊓ M ≤ K.val)
            have hrel2 : (K.val ⊓ M).relIndex K.val = 2 := by
              rw [Subgroup.inf_relIndex_left]
              have hd : M.relIndex K.val ∣ 2 := hM2 ▸ Subgroup.relIndex_dvd_index_of_normal M K.val
              rcases Nat.prime_two.eq_one_or_self_of_dvd _ hd with h1 | h2
              · exact absurd (Subgroup.relIndex_eq_one.mp h1) hnotM
              · exact h2
            rw [hrel2] at hm; exact hm.symm
          have hKM_dvd32 : (K.val ⊓ M).index ∣ 32 := by rw [hKM_idx]; exact mul_dvd_mul_left 2 hKidx_dvd16
          have h3dvd : 3 ∣ Nat.card (K.val ⊓ M : Subgroup G) := by
            have hm := (K.val ⊓ M).card_mul_index; rw [hG96] at hm
            have h3_96 : 3 ∣ Nat.card (K.val ⊓ M : Subgroup G) * (K.val ⊓ M).index := by rw [hm]; decide
            have h3n32 : ¬ 3 ∣ (K.val ⊓ M).index := fun h => (by decide : ¬ 3 ∣ 32) (h.trans hKM_dvd32)
            exact (h3.dvd_mul.mp h3_96).resolve_right h3n32
          exact (by decide : ¬ 3 ∣ 16) (h3dvd.trans (hP₀16 ▸ Subgroup.card_dvd_of_le hleP₀))
        exact ⟨hnotM, hnotP⟩
      -- Map Btop injectively into Σ U, Σ L : {L ≤ M | L ⊓ PM = toUM U ∧ ¬ L ≤ PM}, {K | K ⊓ M = L.map M.subtype ∧ ¬ K ≤ M}!
      let S_out := {L : Subgroup M // HM ≤ L ∧ ¬ L ≤ PM}
      let : Fintype S_out := Fintype.ofFinite _
      let : ∀ L : S_out, Fintype {K : Subgroup G // K ⊓ M = L.val.map M.subtype ∧ ¬ K ≤ M} := fun _ => Fintype.ofFinite _
      let f1 : Btop → (L : S_out) × {K : Subgroup G // K ⊓ M = L.val.map M.subtype ∧ ¬ K ≤ M} := fun K =>
        ⟨⟨(K.val ⊓ M).subgroupOf M, Subgroup.subgroupOf_mono M (le_inf K.property.1 hHM), (hprops K).2⟩,
         ⟨K.val, by
           ext g; simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, Subgroup.coe_subtype, Subgroup.mem_inf]
           exact ⟨fun ⟨hgK, hgM⟩ => ⟨⟨g, hgM⟩, ⟨hgK, hgM⟩, rfl⟩, fun ⟨⟨a, haM⟩, ⟨haK, _⟩, hag⟩ => by subst hag; exact ⟨haK, haM⟩⟩,
          (hprops K).1⟩⟩
      have hf1 : Function.Injective f1 := fun a b h => Subtype.ext (congrArg (fun x => x.2.val) h)
      refine (Nat.card_le_card_of_injective f1 hf1).trans ?_
      rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
      -- Each L ∈ S_out has fiber ≤ (L.map M.subtype).relIndex M = L.index = (L ⊓ PM).relIndex PM!
      have hstep1 : (∑ L : S_out, Fintype.card {K : Subgroup G // K ⊓ M = L.val.map M.subtype ∧ ¬ K ≤ M}) ≤
          ∑ L : S_out, L.val.index := Finset.sum_le_sum fun L _ => by
        rw [← Nat.card_eq_fintype_card]
        have hLm_le : L.val.map M.subtype ≤ M := fun _ ⟨x, _, hx⟩ => hx ▸ x.property
        have hf := normal_prime_index_fiber_le_normalizer M Nat.prime_two hM2 (L.val.map M.subtype) hLm_le
        have hm := Subgroup.relIndex_mul_relIndex (L.val.map M.subtype) (Subgroup.normalizer ((L.val.map M.subtype : Subgroup G) : Set G) ⊓ M) M
          (le_inf Subgroup.le_normalizer hLm_le) inf_le_right
        have hpos : 0 < (Subgroup.normalizer ((L.val.map M.subtype : Subgroup G) : Set G) ⊓ M).relIndex M :=
          Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
        have hsub : (L.val.map M.subtype).subgroupOf M = L.val := by
          ext ⟨x, hx⟩; simp only [Subgroup.mem_subgroupOf, Subgroup.mem_map, Subgroup.coe_subtype]
          exact ⟨fun ⟨⟨a, _⟩, ha, hax⟩ => by dsimp only at hax; subst hax; exact ha,
            fun hxL => ⟨⟨x, hx⟩, hxL, rfl⟩⟩
        have hrel_eq : (L.val.map M.subtype).relIndex M = L.val.index := by change ((L.val.map M.subtype).subgroupOf M).index = _; rw [hsub]
        have hle1 : (L.val.map M.subtype).relIndex (Subgroup.normalizer ((L.val.map M.subtype : Subgroup G) : Set G) ⊓ M) ≤ L.val.index := by
          rw [← hrel_eq]; nlinarith
        exact hf.trans hle1
      refine hstep1.trans ?_
      -- Group S_out by U = ((L ⊓ PM).subgroupOf PM).map ePM!
      let eOut : S_out ≃ (U : {U : Subgroup P₀ // H.subgroupOf P₀ ≤ U}) ×
          {L : Subgroup M // L ⊓ PM = toUM U.val ∧ ¬ L ≤ PM} :=
        { toFun := fun L => ⟨⟨((L.val ⊓ PM).subgroupOf PM).map ePM.toMonoidHom, fun ⟨x, hx⟩ hxH =>
            ⟨⟨⟨x, hP₀leM hx⟩, hx⟩, ⟨L.property.1 hxH, hx⟩, rfl⟩⟩,
            ⟨L.val, by
              ext ⟨x, hxM⟩; simp only [toUM, Subgroup.mem_map, Subgroup.mem_subgroupOf, MulEquiv.coe_toMonoidHom,
                Subgroup.coe_subtype, ePM, subgroupOfEquivOfLe_apply', subgroupOfEquivOfLe_symm_apply', Subgroup.mem_inf]
              constructor
              · intro ⟨hxL, hxP⟩; exact ⟨⟨⟨x, hxM⟩, hxP⟩, ⟨⟨x, hxP⟩, ⟨⟨⟨x, hxM⟩, hxP⟩, ⟨hxL, hxP⟩, rfl⟩, rfl⟩, rfl⟩
              · rintro ⟨_, ⟨⟨a, _⟩, ⟨⟨⟨b, _⟩, _⟩, ⟨hbL, hbP⟩, hba⟩, hab⟩, hbx⟩
                have : b = x := (congrArg Subtype.val hba).trans ((congrArg (fun q : PM => q.val.val) hab).trans (congrArg Subtype.val hbx))
                subst this; exact ⟨hbL, hbP⟩, L.property.2⟩⟩
          invFun := fun ⟨U, L⟩ => ⟨L.val, fun ⟨x, hxM⟩ hxH => by
            have hmem : (⟨x, hxM⟩ : M) ∈ toUM U.val := ⟨⟨⟨x, hxM⟩, hHP₀ hxH⟩, ⟨⟨x, hHP₀ hxH⟩, U.property hxH, rfl⟩, rfl⟩
            exact (L.property.1.symm ▸ hmem).1, L.property.2⟩
          left_inv := fun _ => rfl
          right_inv := fun ⟨⟨U, hU⟩, ⟨L, hinf, hnot⟩⟩ => by
            have hUeq : ((L ⊓ PM).subgroupOf PM).map ePM.toMonoidHom = U := by
              ext ⟨x, hxP⟩; simp only [toUM, Subgroup.mem_map, Subgroup.mem_subgroupOf, MulEquiv.coe_toMonoidHom,
                Subgroup.coe_subtype, ePM, subgroupOfEquivOfLe_apply', subgroupOfEquivOfLe_symm_apply']
              constructor
              · rintro ⟨⟨⟨a, haM⟩, haP⟩, haL, hax⟩
                have hmem : (⟨a, haM⟩ : M) ∈ toUM U := hinf ▸ haL
                rcases hmem with ⟨_, ⟨⟨b, _⟩, hbU, hba⟩, hab⟩
                have : b = x := (congrArg (fun q : PM => q.val.val) hba).trans ((congrArg Subtype.val hab).trans (congrArg Subtype.val hax))
                subst this; exact hbU
              · intro hxU; refine ⟨⟨⟨x, hP₀leM hxP⟩, hxP⟩, ?_, rfl⟩
                rw [hinf]; exact ⟨⟨⟨x, hP₀leM hxP⟩, hxP⟩, ⟨⟨x, hxP⟩, hxU, rfl⟩, rfl⟩
            subst hUeq; rfl }
      rw [Fintype.sum_equiv eOut (fun L => L.val.index) (fun p => p.2.val.index) (fun _ => rfl), Fintype.sum_sigma]
      refine Finset.sum_le_sum fun U _ => ?_
      -- For every L with L ⊓ PM = toUM U and ¬ L ≤ PM, L.index = U.index!
      have hLidx (L : {L : Subgroup M // L ⊓ PM = toUM U.val ∧ ¬ L ≤ PM}) : L.val.index = U.val.index := by
        have hrel3 := (le_normalizer_and_relIndex_of_inf_eq PM h3 hP₀relM L.property.1 L.property.2).2
        have hm1 := Subgroup.relIndex_mul_index (L.property.1.symm.trans_le inf_le_left : toUM U.val ≤ L.val)
        have hm2 := Subgroup.relIndex_mul_index (fun _ ⟨y, _, hy⟩ => hy ▸ y.property : toUM U.val ≤ PM)
        rw [hrel3] at hm1
        rw [hP₀relM] at hm2
        have hUM_rel : (toUM U.val).relIndex PM = U.val.index := by
          have hmap : ((toUM U.val).subgroupOf PM).map ePM.toMonoidHom = U.val := by
            ext ⟨x, hxP⟩; simp only [toUM, Subgroup.mem_map, Subgroup.mem_subgroupOf, MulEquiv.coe_toMonoidHom,
              Subgroup.coe_subtype, ePM, subgroupOfEquivOfLe_apply', subgroupOfEquivOfLe_symm_apply']
            constructor
            · rintro ⟨_, ⟨_, ⟨⟨a, _⟩, haU, hab⟩, hbc⟩, hcx⟩
              have : a = x := (congrArg (fun q : PM => q.val.val) hab).trans ((congrArg Subtype.val hbc).trans (congrArg Subtype.val hcx))
              subst this; exact haU
            · intro hxU; exact ⟨⟨⟨x, hP₀leM hxP⟩, hxP⟩, ⟨⟨⟨x, hP₀leM hxP⟩, hxP⟩, ⟨⟨x, hxP⟩, hxU, rfl⟩, rfl⟩, rfl⟩
          change ((toUM U.val).subgroupOf PM).index = U.val.index
          exact (Subgroup.index_map_equiv _ ePM).symm.trans (by change (Subgroup.map ePM.toMonoidHom _).index = _; rw [hmap])
        rw [hUM_rel] at hm2; omega
      rw [Finset.sum_congr rfl (fun L _ => hLidx L), Finset.sum_const, Finset.card_univ, smul_eq_mul]
    -- Combine hBM_eq and hBtop_le!
    have hcomb : Nat.card BM + Nat.card Btop ≤
        ∑ U : {U : Subgroup P₀ // H.subgroupOf P₀ ≤ U},
          (1 + (if U.val.index ≤ 2 then 1 else 4) * (1 + U.val.index)) := by
      have h1 : Nat.card BM + Nat.card Btop ≤
          ∑ U : {U : Subgroup P₀ // H.subgroupOf P₀ ≤ U},
            ((1 + Fintype.card {L : Subgroup M // L ⊓ PM = toUM U.val ∧ ¬ L ≤ PM}) +
              Fintype.card {L : Subgroup M // L ⊓ PM = toUM U.val ∧ ¬ L ≤ PM} * U.val.index) := by
        rw [Finset.sum_add_distrib]; exact Nat.add_le_add hBM_eq.le hBtop_le
      refine h1.trans (Finset.sum_le_sum fun U _ => ?_)
      have hf := hfibM_syl U.val U.property
      change Nat.card {L : Subgroup M // L ⊓ PM = toUM U.val ∧ ¬ L ≤ PM} ≤ _ at hf
      rw [Nat.card_eq_fintype_card] at hf
      have hmul := Nat.mul_le_mul_right (1 + U.val.index) hf
      have halg : (1 + Fintype.card {L : Subgroup M // L ⊓ PM = toUM U.val ∧ ¬ L ≤ PM}) +
          Fintype.card {L : Subgroup M // L ⊓ PM = toUM U.val ∧ ¬ L ≤ PM} * U.val.index =
          1 + Fintype.card {L : Subgroup M // L ⊓ PM = toUM U.val ∧ ¬ L ≤ PM} * (1 + U.val.index) := by ring
      omega
    refine hcomb.trans ?_
    let A1 := Finset.univ.filter (fun U : {U : Subgroup P₀ // H.subgroupOf P₀ ≤ U} => U.val.index = 1)
    let A2 := Finset.univ.filter (fun U : {U : Subgroup P₀ // H.subgroupOf P₀ ≤ U} => U.val.index = 2)
    let A4 := Finset.univ.filter (fun U : {U : Subgroup P₀ // H.subgroupOf P₀ ≤ U} => U.val.index = 4)
    let A8 := Finset.univ.filter (fun U : {U : Subgroup P₀ // H.subgroupOf P₀ ≤ U} => U.val.index = 8)
    have hopts (U : {U : Subgroup P₀ // H.subgroupOf P₀ ≤ U}) :
        U.val.index = 1 ∨ U.val.index = 2 ∨ U.val.index = 4 ∨ U.val.index = 8 := by
      obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
        (show U.val.index ∣ 2 ^ 3 from by rw [show (2 : ℕ) ^ 3 = 8 by norm_num, ← hHrel8]; exact Subgroup.index_dvd_of_le U.property)
      interval_cases k <;> norm_num at hk <;> simp [hk]
    have hunion : A1 ∪ A2 ∪ A4 ∪ A8 = Finset.univ := by
      ext U; simp only [A1, A2, A4, A8, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases hopts U with h | h | h | h <;> simp [h]
    have d1 : Disjoint A1 A2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    have d2 : Disjoint (A1 ∪ A2) A4 := by
      rw [Finset.disjoint_left]; intro U hU hU4
      simp only [A1, A2, A4, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hU hU4; omega
    have d3 : Disjoint (A1 ∪ A2 ∪ A4) A8 := by
      rw [Finset.disjoint_left]; intro U hU hU8
      simp only [A1, A2, A4, A8, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hU hU8; omega
    rw [← hunion, Finset.sum_union d3, Finset.sum_union d2, Finset.sum_union d1]
    let fU (U : {U : Subgroup P₀ // H.subgroupOf P₀ ≤ U}) : ℕ :=
      1 + (if U.val.index ≤ 2 then 1 else 4) * (1 + U.val.index)
    change (∑ U ∈ A1, fU U) + (∑ U ∈ A2, fU U) + (∑ U ∈ A4, fU U) + (∑ U ∈ A8, fU U) ≤ _
    have hA1 : A1.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => Subtype.ext (
      (Subgroup.index_eq_one.mp (Finset.mem_filter.mp ha).2).trans (Subgroup.index_eq_one.mp (Finset.mem_filter.mp hb).2).symm)
    have hA8 : A8.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => Subtype.ext (
      (subgroup_eq_of_le_of_index_eq a.property ((Finset.mem_filter.mp ha).2.trans hHrel8.symm)).trans
        (subgroup_eq_of_le_of_index_eq b.property ((Finset.mem_filter.mp hb).2.trans hHrel8.symm)).symm)
    have hA2 : A2.card ≤ 3 := by
      let e : {U : {U : Subgroup P₀ // H.subgroupOf P₀ ≤ U} // U.val.index = 2} ≃
          {U : Subgroup P₀ // H.subgroupOf P₀ ≤ U ∧ U.index = 2} :=
        { toFun := fun x => ⟨x.val.val, x.val.property, x.property⟩
          invFun := fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr e]; exact hc2_P₀
    have hA4 : A4.card ≤ 3 := by
      let e : {U : {U : Subgroup P₀ // H.subgroupOf P₀ ≤ U} // U.val.index = 4} ≃
          {U : Subgroup P₀ // H.subgroupOf P₀ ≤ U ∧ U.index = 4} :=
        { toFun := fun x => ⟨x.val.val, x.val.property, x.property⟩
          invFun := fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr e]; exact hc4_P₀
    have s1 : (∑ U ∈ A1, fU U) ≤ 3 := by
      calc (∑ U ∈ A1, fU U) ≤ ∑ _U ∈ A1, 3 := Finset.sum_le_sum fun U hU => by dsimp only [fU]; rw [(Finset.mem_filter.mp hU).2]; norm_num
        _ ≤ 3 := by rw [Finset.sum_const, smul_eq_mul]; omega
    have s2 : (∑ U ∈ A2, fU U) ≤ 12 := by
      calc (∑ U ∈ A2, fU U) ≤ ∑ _U ∈ A2, 4 := Finset.sum_le_sum fun U hU => by dsimp only [fU]; rw [(Finset.mem_filter.mp hU).2]; norm_num
        _ ≤ 12 := by rw [Finset.sum_const, smul_eq_mul]; omega
    have s4 : (∑ U ∈ A4, fU U) ≤ 63 := by
      calc (∑ U ∈ A4, fU U) ≤ ∑ _U ∈ A4, 21 := Finset.sum_le_sum fun U hU => by dsimp only [fU]; rw [(Finset.mem_filter.mp hU).2]; norm_num
        _ ≤ 63 := by rw [Finset.sum_const, smul_eq_mul]; omega
    have s8 : (∑ U ∈ A8, fU U) ≤ 37 := by
      calc (∑ U ∈ A8, fU U) ≤ ∑ _U ∈ A8, 37 := Finset.sum_le_sum fun U hU => by dsimp only [fU]; rw [(Finset.mem_filter.mp hU).2]; norm_num
        _ ≤ 37 := by rw [Finset.sum_const, smul_eq_mul]; omega
    omega
  exact hBM_Btop

lemma case_48_min_trans {G : Type} [Group G] [Finite G] [Group.IsSolvable G]
    (H : Subgroup G) (hG : Nat.card G ≤ 100) (hH : H.index = 48) (hnot : ¬ H.Normal)
    (hmin : ∀ P : Subgroup G, (∀ g : G, ∃ x ∈ P, ∃ h ∈ H, x * h = g) → P = ⊤) :
    Nat.card {K : Subgroup G // H ≤ K} ≤ 236 := by
  classical
  have h3 : Nat.Prime 3 := by decide
  let : Fact (Nat.Prime 3) := ⟨h3⟩
  have hH_ne1 : Nat.card H ≠ 1 := fun h1 => hnot (by rw [Subgroup.card_eq_one.mp h1]; infer_instance)
  have hH_pos : 0 < Nat.card H := Nat.card_pos
  have hmulG := H.card_mul_index; rw [hH] at hmulG
  have hH2 : Nat.card H = 2 := by omega
  have hG96 : Nat.card G = 96 := by omega
  rcases order96_structure hG96 with ⟨Q, hQnorm, hQ3⟩ | ⟨M, hMnorm, hM3⟩ |
      ⟨P₀, M, hP₀norm, hMnorm, hP₀leM, hP₀16, hM2, hP₀relM, hno3⟩
  · have hHQ : H ⊓ Q = ⊥ := by
      have d1 : Nat.card (H ⊓ Q : Subgroup G) ∣ 2 := hH2 ▸ Subgroup.card_dvd_of_le inf_le_left
      have d2 : Nat.card (H ⊓ Q : Subgroup G) ∣ 3 := hQ3 ▸ Subgroup.card_dvd_of_le inf_le_right
      exact Subgroup.card_eq_one.mp (Nat.dvd_one.mp (Nat.dvd_gcd d1 d2))
    exact normal_prime_order_bound_48 Q hQ3 H hHQ hH
  · exact case_48_of_normal_index3 M H hG96 hM3 (le_normal_prime_index_of_min_trans h3 hM3 hmin) hH hnot
  · -- P₀ ⊴ G, M ⊴ G, P₀ ≤ M, |P₀| = 16, M.index = 2, [M : P₀] = 3!
    have hHM : H ≤ M := le_normal_prime_index_of_min_trans Nat.prime_two hM2 hmin
    have hHP₀ : H ≤ P₀ := by
      have hP₀normM : (P₀.subgroupOf M).Normal := Subgroup.Normal.subgroupOf hP₀norm M
      have hd_3 : (P₀.subgroupOf M).relIndex (H.subgroupOf M) ∣ 3 :=
        hP₀relM ▸ Subgroup.relIndex_dvd_index_of_normal (P₀.subgroupOf M) (H.subgroupOf M)
      have hd_2 : (P₀.subgroupOf M).relIndex (H.subgroupOf M) ∣ 2 := by
        have hc : Nat.card (H.subgroupOf M) = 2 := by
          rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hHM).toEquiv, hH2]
        exact hc ▸ Subgroup.index_dvd_card _
      have hle := Subgroup.relIndex_eq_one.mp (Nat.dvd_one.mp (Nat.dvd_gcd hd_3 hd_2))
      intro h hh; exact hle (show (⟨h, hHM hh⟩ : M) ∈ H.subgroupOf M from hh)
    have hHrel8 : (H.subgroupOf P₀).index = 8 := by
      have hm := (H.subgroupOf P₀).card_mul_index
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hHP₀).toEquiv, hH2, hP₀16] at hm; omega
    have hM48 : Nat.card M = 48 := by have := M.card_mul_index; rw [hM2, hG96] at this; omega
    let π₀ := QuotientGroup.mk' P₀
    have hGP₀6 : Nat.card (G ⧸ P₀) = 6 := by have := P₀.card_mul_index; rw [hP₀16, hG96] at this; change P₀.index = 6; omega
    have hMbar_card : Nat.card (M.map π₀) = 3 := by
      have hcomap : (M.map π₀).comap π₀ = M := by rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr hP₀leM]
      have hidx : (M.map π₀).index = 2 := by
        rw [← Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective P₀), hcomap, hM2]
      have := (M.map π₀).card_mul_index; rw [hidx, hGP₀6] at this; omega
    -- Partition {K | H ≤ K} into three parts via K.map π₀:
    --   B_M := {K | H ≤ K ∧ K ≤ M}  (covers J = ⊥ and J = M/P₀)
    --   B_2 := {K | H ≤ K ∧ Nat.card (K.map π₀) = 2} (3 subgroups M_i)
    --   B_top := {K | H ≤ K ∧ K.map π₀ = ⊤}
    let BM := {K : Subgroup G // H ≤ K ∧ K ≤ M}
    let B2 := {K : Subgroup G // H ≤ K ∧ Nat.card (K.map π₀) = 2}
    let Btop := {K : Subgroup G // H ≤ K ∧ K.map π₀ = ⊤}
    have hsplit3 : Nat.card {K : Subgroup G // H ≤ K} ≤ Nat.card BM + Nat.card B2 + Nat.card Btop := by
      have hJ_opts (K : Subgroup G) : K ≤ M ∨ Nat.card (K.map π₀) = 2 ∨ K.map π₀ = ⊤ := by
        have hd : Nat.card (K.map π₀) ∣ 6 := hGP₀6 ▸ Subgroup.card_subgroup_dvd_card (K.map π₀)
        have hle := Nat.le_of_dvd (by decide) hd; have hpos : 0 < Nat.card (K.map π₀) := Nat.card_pos
        interval_cases h : Nat.card (K.map π₀)
        · left
          have hbot := Subgroup.card_eq_one.mp h
          intro x hx; exact hP₀leM ((QuotientGroup.eq_one_iff x).mp (Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_map_of_mem π₀ hx)))
        · right; left; rfl
        · left
          -- Unique order-3 subgroup in G/P₀ is M.map π₀!
          have hfac3 : (Nat.card (G ⧸ P₀)).factorization 3 = 1 := by
            rw [hGP₀6]; exact nat_factorization_eq h3 (by decide) (by decide) (by decide)
          have hn3_1 : Nat.card (Sylow 3 (G ⧸ P₀)) = 1 := by
            obtain ⟨S0⟩ := (inferInstance : Nonempty (Sylow 3 (G ⧸ P₀)))
            have hd2 : Nat.card (Sylow 3 (G ⧸ P₀)) ∣ 2 := by
              have h1 : Nat.card (Sylow 3 (G ⧸ P₀)) ∣ 6 := hGP₀6 ▸ (S0.card_eq_index_normalizer ▸ Subgroup.index_dvd_card _)
              exact (h3.coprime_iff_not_dvd.mpr (not_dvd_card_sylow 3 (G ⧸ P₀))).symm.dvd_of_dvd_mul_right (show _ ∣ 2 * 3 from h1)
            have hmod := card_sylow_modEq_one 3 (G ⧸ P₀)
            have hle2 := Nat.le_of_dvd (by decide) hd2; have hpos2 : 0 < Nat.card (Sylow 3 (G ⧸ P₀)) := Nat.card_pos
            interval_cases h' : Nat.card (Sylow 3 (G ⧸ P₀))
            · rfl
            · exfalso; revert hmod; decide
          have : Subsingleton (Sylow 3 (G ⧸ P₀)) := Finite.card_le_one_iff_subsingleton.mp hn3_1.le
          have hEq : K.map π₀ = M.map π₀ := congrArg (fun S : Sylow 3 (G ⧸ P₀) => (S : Subgroup (G ⧸ P₀)))
            (Subsingleton.elim (Sylow.ofCard (K.map π₀) (by rw [h, hfac3, pow_one]))
              (Sylow.ofCard (M.map π₀) (by rw [hMbar_card, hfac3, pow_one])))
          have hcomap : (M.map π₀).comap π₀ = M := by rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr hP₀leM]
          intro x hx; exact hcomap ▸ (hEq ▸ Subgroup.mem_map_of_mem π₀ hx)
        · exfalso; revert hd; decide
        · exfalso; revert hd; decide
        · right; right; exact Subgroup.eq_top_of_card_eq _ (h.trans hGP₀6.symm)
      let f : {K : Subgroup G // H ≤ K} → BM ⊕ B2 ⊕ Btop := fun K =>
        if h1 : K.val ≤ M then Sum.inl ⟨K.val, K.property, h1⟩
        else if h2 : Nat.card (K.val.map π₀) = 2 then Sum.inr (Sum.inl ⟨K.val, K.property, h2⟩)
        else Sum.inr (Sum.inr ⟨K.val, K.property, ((hJ_opts K.val).resolve_left h1).resolve_left h2⟩)
      have hf : Function.Injective f := fun a b h => by
        dsimp only [f] at h
        split_ifs at h <;> try (exfalso; simp at h; done)
        · exact Subtype.ext (congrArg (fun x => x.val) (Sum.inl.inj h))
        · exact Subtype.ext (congrArg (fun x => x.val) (Sum.inl.inj (Sum.inr.inj h)))
        · exact Subtype.ext (congrArg (fun x => x.val) (Sum.inr.inj (Sum.inr.inj h)))
      have hle := Nat.card_le_card_of_injective f hf
      rw [Nat.card_sum, Nat.card_sum] at hle; omega
    have hJ2_card : Nat.card {J : Subgroup (G ⧸ P₀) // Nat.card J = 2} ≤ 3 := by
      have hfac2 : (Nat.card (G ⧸ P₀)).factorization 2 = 1 := by
        rw [hGP₀6]; exact nat_factorization_eq Nat.prime_two (by decide) (by decide) (by decide)
      let g : {J : Subgroup (G ⧸ P₀) // Nat.card J = 2} → Sylow 2 (G ⧸ P₀) := fun J =>
        Sylow.ofCard J.val (by rw [J.property, hfac2, pow_one])
      have hg : Function.Injective g := fun a b h => Subtype.ext (congrArg (fun S : Sylow 2 (G ⧸ P₀) => (S : Subgroup (G ⧸ P₀))) h)
      have hn2_le3 : Nat.card (Sylow 2 (G ⧸ P₀)) ≤ 3 := by
        obtain ⟨S0⟩ := (inferInstance : Nonempty (Sylow 2 (G ⧸ P₀)))
        have h1 : Nat.card (Sylow 2 (G ⧸ P₀)) ∣ 6 := hGP₀6 ▸ (S0.card_eq_index_normalizer ▸ Subgroup.index_dvd_card _)
        have hcop : Nat.Coprime (Nat.card (Sylow 2 (G ⧸ P₀))) 2 :=
          (Nat.prime_two.coprime_iff_not_dvd.mpr (not_dvd_card_sylow 2 (G ⧸ P₀))).symm
        exact Nat.le_of_dvd (by decide) (hcop.dvd_of_dvd_mul_left (show _ ∣ 2 * 3 from h1))
      exact (Nat.card_le_card_of_injective g hg).trans hn2_le3
    by_cases hHnormP₀ : (H.subgroupOf P₀).Normal
    · have hsum := case_48_min_trans_norm P₀ M H hP₀leM hP₀16 hM2 hG96 hH hH2 hnot hHM hHP₀ hHrel8 hM48 hGP₀6 hJ2_card hHnormP₀
      exact hsplit3.trans hsum
    · -- Subcase ¬ H ⊴ P₀:
      -- In [H.subgroupOf P₀, P₀] (index 8, non-normal):
      --   index 1: 1, index 2: ≤ 3 (non_normal_index2_count_le_8), index 4: ≤ 3 (non_normal_index_half_count_le_8),
      --   index 8: 1 with [N_{P₀}(H) : H] ≤ 4!
      -- Therefore:
      --   1) ∑_{U ∈ [H, P₀]} [N_{P₀}(U) : U] ≤ 1 + 3*2 + 3*4 + 4 = 23 => |B2| ≤ 3 * 23 = 69!
      --   2) |BM| (via P₀ ⊴ M of index 3): ≤ 2 + 3*2 + 3*5 + 5 = 28!
      --   3) |Btop| (each K ∈ Btop has ¬ K ≤ M and U' = K ⊓ M ∈ BM with ¬ U' ≤ P₀):
      --        U' ⊓ P₀ idx 1 (1 U', U'.relIndex M = 1) => 1
      --        U' ⊓ P₀ idx 2 (≤ 3*1 = 3 U', idx 2) => ≤ 6
      --        U' ⊓ P₀ idx 4 (≤ 3*4 = 12 U', idx 4) => ≤ 48
      --        U' ⊓ P₀ idx 8 (≤ 4 U', idx 8) => ≤ 32
      --        Total |Btop| ≤ 1 + 6 + 48 + 32 = 87!
      --   Grand total: 28 + 69 + 87 = 184 ≤ 236!!
      have hc2_P₀ : Nat.card {U : Subgroup P₀ // H.subgroupOf P₀ ≤ U ∧ U.index = 2} ≤ 3 :=
        non_normal_index2_count_le_8 (H.subgroupOf P₀) hHrel8 hHnormP₀
      have hc4_P₀ : Nat.card {U : Subgroup P₀ // H.subgroupOf P₀ ≤ U ∧ U.index = 4} ≤ 3 :=
        non_normal_index_half_count_le_8 (H.subgroupOf P₀) hHrel8 hHnormP₀
      have hN_le4 : (H.subgroupOf P₀).relIndex (Subgroup.normalizer ((H.subgroupOf P₀ : Subgroup P₀) : Set P₀)) ≤ 4 := by
        have hm := Subgroup.relIndex_mul_index (Subgroup.le_normalizer : H.subgroupOf P₀ ≤ Subgroup.normalizer ((H.subgroupOf P₀ : Subgroup P₀) : Set P₀))
        rw [hHrel8] at hm
        have hne1 : (Subgroup.normalizer ((H.subgroupOf P₀ : Subgroup P₀) : Set P₀)).index ≠ 1 :=
          fun h1 => hHnormP₀ (Subgroup.normalizer_eq_top_iff.mp (Subgroup.index_eq_one.mp h1))
        have hpos : 0 < (Subgroup.normalizer ((H.subgroupOf P₀ : Subgroup P₀) : Set P₀)).index :=
          Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
        have hge2 : 2 ≤ (Subgroup.normalizer ((H.subgroupOf P₀ : Subgroup P₀) : Set P₀)).index := by omega
        nlinarith
      -- Sum of [N_{P₀}(U) : U] over U ∈ [H.subgroupOf P₀, P₀] is ≤ 23!
      have hsum_N_le23 : ∀ [Fintype {U : Subgroup P₀ // H.subgroupOf P₀ ≤ U}],
          (∑ U : {U : Subgroup P₀ // H.subgroupOf P₀ ≤ U},
            U.val.relIndex (Subgroup.normalizer (U.val : Set P₀))) ≤ 23 := by
        intro _
        let A1 := Finset.univ.filter (fun U : {U : Subgroup P₀ // H.subgroupOf P₀ ≤ U} => U.val.index = 1)
        let A2 := Finset.univ.filter (fun U : {U : Subgroup P₀ // H.subgroupOf P₀ ≤ U} => U.val.index = 2)
        let A4 := Finset.univ.filter (fun U : {U : Subgroup P₀ // H.subgroupOf P₀ ≤ U} => U.val.index = 4)
        let A8 := Finset.univ.filter (fun U : {U : Subgroup P₀ // H.subgroupOf P₀ ≤ U} => U.val.index = 8)
        have hopts (U : {U : Subgroup P₀ // H.subgroupOf P₀ ≤ U}) :
            U.val.index = 1 ∨ U.val.index = 2 ∨ U.val.index = 4 ∨ U.val.index = 8 := by
          obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
            (show U.val.index ∣ 2 ^ 3 from by rw [show (2 : ℕ) ^ 3 = 8 by norm_num, ← hHrel8]; exact Subgroup.index_dvd_of_le U.property)
          interval_cases k <;> norm_num at hk <;> simp [hk]
        have hunion : A1 ∪ A2 ∪ A4 ∪ A8 = Finset.univ := by
          ext U; simp only [A1, A2, A4, A8, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          rcases hopts U with h | h | h | h <;> simp [h]
        have d1 : Disjoint A1 A2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
        have d2 : Disjoint (A1 ∪ A2) A4 := by
          rw [Finset.disjoint_left]; intro U hU hU4
          simp only [A1, A2, A4, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hU hU4; omega
        have d3 : Disjoint (A1 ∪ A2 ∪ A4) A8 := by
          rw [Finset.disjoint_left]; intro U hU hU8
          simp only [A1, A2, A4, A8, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hU hU8; omega
        rw [← hunion, Finset.sum_union d3, Finset.sum_union d2, Finset.sum_union d1]
        let fU (U : {U : Subgroup P₀ // H.subgroupOf P₀ ≤ U}) : ℕ :=
          U.val.relIndex (Subgroup.normalizer (U.val : Set P₀))
        change (∑ U ∈ A1, fU U) + (∑ U ∈ A2, fU U) + (∑ U ∈ A4, fU U) + (∑ U ∈ A8, fU U) ≤ _
        have hrel_le (U : Subgroup P₀) : U.relIndex (Subgroup.normalizer (U : Set P₀)) ≤ U.index := by
          have hm := Subgroup.relIndex_mul_index (Subgroup.le_normalizer : U ≤ Subgroup.normalizer (U : Set P₀))
          have hpos : 0 < (Subgroup.normalizer (U : Set P₀)).index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
          nlinarith
        have hA1 : A1.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => Subtype.ext (
          (Subgroup.index_eq_one.mp (Finset.mem_filter.mp ha).2).trans (Subgroup.index_eq_one.mp (Finset.mem_filter.mp hb).2).symm)
        have hA8 : A8.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => Subtype.ext (
          (subgroup_eq_of_le_of_index_eq a.property ((Finset.mem_filter.mp ha).2.trans hHrel8.symm)).trans
            (subgroup_eq_of_le_of_index_eq b.property ((Finset.mem_filter.mp hb).2.trans hHrel8.symm)).symm)
        have hA2 : A2.card ≤ 3 := by
          let e : {U : {U : Subgroup P₀ // H.subgroupOf P₀ ≤ U} // U.val.index = 2} ≃
              {U : Subgroup P₀ // H.subgroupOf P₀ ≤ U ∧ U.index = 2} :=
            { toFun := fun x => ⟨x.val.val, x.val.property, x.property⟩
              invFun := fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
          rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr e]; exact hc2_P₀
        have hA4 : A4.card ≤ 3 := by
          let e : {U : {U : Subgroup P₀ // H.subgroupOf P₀ ≤ U} // U.val.index = 4} ≃
              {U : Subgroup P₀ // H.subgroupOf P₀ ≤ U ∧ U.index = 4} :=
            { toFun := fun x => ⟨x.val.val, x.val.property, x.property⟩
              invFun := fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
          rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr e]; exact hc4_P₀
        have s1 : (∑ U ∈ A1, fU U) ≤ 1 := by
          calc (∑ U ∈ A1, fU U) ≤ ∑ _U ∈ A1, 1 := Finset.sum_le_sum fun U hU => (hrel_le U.val).trans (by rw [(Finset.mem_filter.mp hU).2])
            _ ≤ 1 := by rw [Finset.sum_const, smul_eq_mul]; omega
        have s2 : (∑ U ∈ A2, fU U) ≤ 6 := by
          calc (∑ U ∈ A2, fU U) ≤ ∑ _U ∈ A2, 2 := Finset.sum_le_sum fun U hU => (hrel_le U.val).trans (by rw [(Finset.mem_filter.mp hU).2])
            _ ≤ 6 := by rw [Finset.sum_const, smul_eq_mul]; omega
        have s4 : (∑ U ∈ A4, fU U) ≤ 12 := by
          calc (∑ U ∈ A4, fU U) ≤ ∑ _U ∈ A4, 4 := Finset.sum_le_sum fun U hU => (hrel_le U.val).trans (by rw [(Finset.mem_filter.mp hU).2])
            _ ≤ 12 := by rw [Finset.sum_const, smul_eq_mul]; omega
        have s8 : (∑ U ∈ A8, fU U) ≤ 4 := by
          calc (∑ U ∈ A8, fU U) ≤ ∑ _U ∈ A8, 4 := Finset.sum_le_sum fun U hU => by
                  have hUeq : U.val = H.subgroupOf P₀ := subgroup_eq_of_le_of_index_eq U.property ((Finset.mem_filter.mp hU).2.trans hHrel8.symm)
                  dsimp only [fU]; rw [hUeq]; exact hN_le4
            _ ≤ 4 := by rw [Finset.sum_const, smul_eq_mul]; omega
        omega
      have hB2 : Nat.card B2 ≤ 69 := case_48_min_trans_not_norm_B2 P₀ H hP₀16 hG96 hHP₀ hGP₀6 hJ2_card hsum_N_le23
      have hBM_Btop : Nat.card BM + Nat.card Btop ≤ 115 := case_48_min_trans_not_norm_BM_Btop P₀ M H hP₀leM hP₀16 hM2 hP₀relM hG96 hHM hHP₀ hHrel8 hc2_P₀ hc4_P₀ hN_le4
      omega

end HardCases

-- ============================================================================
-- Section 6: Master Theorem for Solvable Groups of Order ≤ 100
-- ============================================================================

section MasterSolvable

/-- Helper: exact `Nat.card (AddSubgroup (Fin 3 → ZMod 2)) = 16` and `Fin 4 → ZMod 2 = 67`. -/
lemma card_addSubgroup_fin3_zmod2 : Nat.card (AddSubgroup (Fin 3 → ZMod 2)) = 16 := by
  classical
  have h8 : Nat.card (Fin 3 → ZMod 2) = 8 := by rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]; norm_num
  have hbot : (⊥ : Subgroup (Multiplicative (Fin 3 → ZMod 2))).index = 8 := by
    rw [Subgroup.index_bot]; exact h8
  -- Direct exact count via card_addSubgroup_mod_2_index2 and card_addSubgroup_mod_2_card2!
  have hi2 : Nat.card {W : AddSubgroup (Fin 3 → ZMod 2) // W.index = 2} = 7 := by
    rw [card_addSubgroup_mod_2_index2, h8]
  have hi4 : Nat.card {W : AddSubgroup (Fin 3 → ZMod 2) // W.index = 4} = 7 := by
    let e : {W : AddSubgroup (Fin 3 → ZMod 2) // W.index = 4} ≃ {W : AddSubgroup (Fin 3 → ZMod 2) // Nat.card W = 2} :=
      { toFun := fun W => ⟨W.val, by have := W.val.card_mul_index; rw [h8, W.property] at this; omega⟩
        invFun := fun W => ⟨W.val, by have := W.val.card_mul_index; rw [h8, W.property] at this; omega⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [Nat.card_congr e, card_addSubgroup_mod_2_card2, h8]
  let g : AddSubgroup (Fin 3 → ZMod 2) ≃ Bool ⊕ {W : AddSubgroup (Fin 3 → ZMod 2) // W.index = 2} ⊕
      {W : AddSubgroup (Fin 3 → ZMod 2) // W.index = 4} :=
    { toFun := fun W =>
        if h1 : W.index = 1 then Sum.inl true
        else if h2 : W.index = 2 then Sum.inr (Sum.inl ⟨W, h2⟩)
        else if h4 : W.index = 4 then Sum.inr (Sum.inr ⟨W, h4⟩)
        else Sum.inl false
      invFun := fun s => match s with
        | Sum.inl true => ⊤ | Sum.inl false => ⊥
        | Sum.inr (Sum.inl W) => W.val | Sum.inr (Sum.inr W) => W.val
      left_inv := fun W => by
        obtain ⟨k, _, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
          (show W.index ∣ 2 ^ 3 from by rw [show (2 : ℕ) ^ 3 = 8 by norm_num, ← h8]; exact W.index_dvd_card)
        interval_cases k
        · simp only [pow_zero] at he; simp [AddSubgroup.index_eq_one.mp he]
        · simp only [pow_one] at he; simp [he]
        · norm_num at he; simp [he]
        · norm_num at he
          have hc1 : Nat.card W = 1 := by have := W.card_mul_index; rw [he, h8] at this; omega
          simp [he, (AddSubgroup.card_eq_one.mp hc1).symm]
      right_inv := fun s => by
        rcases s with b | ⟨W, hW⟩ | ⟨W, hW⟩
        · cases b
          · simp [AddSubgroup.index_bot]
          · simp [AddSubgroup.index_top]
        · simp [hW]
        · simp [hW] }
  rw [Nat.card_congr g, Nat.card_sum, Nat.card_sum, card_bool_eq, hi2, hi4]

lemma card_addSubgroup_fin4_zmod2 : Nat.card (AddSubgroup (Fin 4 → ZMod 2)) = 67 :=
  (card_addSubgroup_mod_2_16 (V := Fin 4 → ZMod 2) (by rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]; norm_num)).2.2.2

/-- Master theorem: for EVERY finite solvable group `G` of order `≤ 100` and EVERY subgroup `H ≤ G`,
    there exists a group `Γ` of order `H.index` with `|[H, G]| ≤ |Subgroup Γ|`. -/
theorem solvable_le_100 {G : Type} [Group G] [Finite G] [Group.IsSolvable G]
    (hG : Nat.card G ≤ 100) (H : Subgroup G) :
    ∃ (Γ : Type) (_ : Group Γ), Nat.card Γ = H.index ∧
      Nat.card {K : Subgroup G // H ≤ K} ≤ Nat.card (Subgroup Γ) := by
  classical
  suffices h : ∀ n (G : Type) [Group G] [Finite G] [Group.IsSolvable G],
      Nat.card G = n → n ≤ 100 → ∀ H : Subgroup G,
      ∃ (Γ : Type) (_ : Group Γ), Nat.card Γ = H.index ∧
        Nat.card {K : Subgroup G // H ≤ K} ≤ Nat.card (Subgroup Γ) from
    h (Nat.card G) G rfl hG H
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ _ _ hG hn100 H
    -- 1. If H is normal, Γ = G / H works immediately!
    by_cases hnorm : H.Normal
    · exact normal_subgroup_witness H
    -- 2. If H.normalCore ≠ ⊥, quotient by H.normalCore!
    by_cases hcore : H.normalCore ≠ ⊥
    · have hNlt : Nat.card (G ⧸ H.normalCore) < n := by
        have hm := H.normalCore.card_mul_index
        have hgt1 : 1 < Nat.card H.normalCore := by
          have hpos : 0 < Nat.card H.normalCore := Nat.card_pos
          have hne1 : Nat.card H.normalCore ≠ 1 := fun h => hcore (Subgroup.card_eq_one.mp h)
          omega
        have hpos : 0 < H.normalCore.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
        change H.normalCore.index < n; rw [← hG, ← hm]; nlinarith
      obtain ⟨hidx, hcard⟩ := normal_core_quotient_equiv H.normalCore H H.normalCore_le
      obtain ⟨Γ, _, hΓcard, hΓle⟩ := ih (Nat.card (G ⧸ H.normalCore)) hNlt (G ⧸ H.normalCore) rfl (by omega)
        (H.map (QuotientGroup.mk' H.normalCore))
      exact ⟨Γ, inferInstance, hΓcard.trans hidx, hcard ▸ hΓle⟩
    push Not at hcore
    -- 3. If not minimally transitive, restrict to proper P < ⊤!
    by_cases hmin : ∀ P : Subgroup G, (∀ g : G, ∃ x ∈ P, ∃ h ∈ H, x * h = g) → P = ⊤
    · -- 4. Minimally transitive, core-free, non-normal H: |H| ≥ 2, so 2 ≤ H.index ≤ 50!
      have hH_ge2 : 2 ≤ Nat.card H := by
        have hpos : 0 < Nat.card H := Nat.card_pos
        have hne1 : Nat.card H ≠ 1 := fun h1 => hnorm (by rw [Subgroup.card_eq_one.mp h1]; infer_instance)
        omega
      have hidx_ge2 : 2 ≤ H.index := by
        have hpos : 0 < H.index := Nat.pos_of_ne_zero H.index_ne_zero_of_finite
        have hne1 : H.index ≠ 1 := fun h1 => hnorm (by rw [Subgroup.index_eq_one.mp h1]; infer_instance)
        omega
      have hidx_le50 : H.index ≤ 50 := by
        have hm := H.card_mul_index; rw [hG] at hm; nlinarith
      -- Helper tactics for prime powers, p*q, 4*q, 2*p^2
      have do_ppow (p k : ℕ) (hp : p.Prime) (heq : H.index = p ^ k) :
          ∃ (Γ : Type) (_ : Group Γ), Nat.card Γ = H.index ∧
            Nat.card {K : Subgroup G // H ≤ K} ≤ Nat.card (Subgroup Γ) := by
        let : Fact p.Prime := ⟨hp⟩
        exact prime_power_comparison p k H heq
      have do_pq (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (heq : H.index = p * q) :
          ∃ (Γ : Type) (_ : Group Γ), Nat.card Γ = H.index ∧
            Nat.card {K : Subgroup G // H ≤ K} ≤ Nat.card (Subgroup Γ) := by
        let : NeZero p := ⟨hp.ne_zero⟩
        let : NeZero q := ⟨hq.ne_zero⟩
        obtain ⟨Γ, _, hΓc, hΓ4⟩ := witness_pq_ge_4 p q hp.two_le hq.two_le
        exact ⟨Γ, inferInstance, hΓc.trans heq.symm, (case_pq_min_trans H hp hq hpq heq hnorm hmin).trans hΓ4⟩
      have do_4q (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (heq : H.index = 4 * q) :
          ∃ (Γ : Type) (_ : Group Γ), Nat.card Γ = H.index ∧
            Nat.card {K : Subgroup G // H ≤ K} ≤ Nat.card (Subgroup Γ) := by
        let : NeZero q := ⟨hq.ne_zero⟩
        obtain ⟨Γ, _, hΓc, hΓge⟩ := witness_4q q hq.two_le
        exact ⟨Γ, inferInstance, hΓc.trans heq.symm, (case_4q_min_trans H hq hq2 heq hnorm hmin).trans hΓge⟩
      have do_2p2 (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (heq : H.index = 2 * p ^ 2) :
          ∃ (Γ : Type) (_ : Group Γ), Nat.card Γ = H.index ∧
            Nat.card {K : Subgroup G // H ≤ K} ≤ Nat.card (Subgroup Γ) := by
        let : Fact p.Prime := ⟨hp⟩
        obtain ⟨Γ, _, hΓc, hΓge⟩ := witness_2p2 p
        exact ⟨Γ, inferInstance, hΓc.trans heq.symm, (case_2p2_min_trans H hp hp2 heq hnorm hmin).trans hΓge⟩
      interval_cases hidx : H.index
      · exact do_ppow 2 1 (by decide) (by omega)
      · exact do_ppow 3 1 (by decide) (by omega)
      · exact do_ppow 2 2 (by decide) (by omega)
      · exact do_ppow 5 1 (by decide) (by omega)
      · exact do_pq 2 3 (by decide) (by decide) (by decide) (by omega)
      · exact do_ppow 7 1 (by decide) (by omega)
      · exact do_ppow 2 3 (by decide) (by omega)
      · exact do_ppow 3 2 (by decide) (by omega)
      · exact do_pq 2 5 (by decide) (by decide) (by decide) (by omega)
      · exact do_ppow 11 1 (by decide) (by omega)
      · exact do_4q 3 (by decide) (by decide) (by omega)
      · exact do_ppow 13 1 (by decide) (by omega)
      · exact do_pq 2 7 (by decide) (by decide) (by decide) (by omega)
      · exact do_pq 3 5 (by decide) (by decide) (by decide) (by omega)
      · exact do_ppow 2 4 (by decide) (by omega)
      · exact do_ppow 17 1 (by decide) (by omega)
      · exact do_2p2 3 (by decide) (by decide) (by omega)
      · exact do_ppow 19 1 (by decide) (by omega)
      · exact do_4q 5 (by decide) (by decide) (by omega)
      · exact do_pq 3 7 (by decide) (by decide) (by decide) (by omega)
      · exact do_pq 2 11 (by decide) (by decide) (by decide) (by omega)
      · exact do_ppow 23 1 (by decide) (by omega)
      · obtain ⟨Γ, _, hΓc, hΓge⟩ := witness_8q 3 (by decide) card_addSubgroup_fin3_zmod2
        exact ⟨Γ, inferInstance, by omega, (case_24_min_trans H (hG ▸ hn100) hidx hnorm hcore hmin).trans (by omega)⟩
      · exact do_ppow 5 2 (by decide) (by omega)
      · exact do_pq 2 13 (by decide) (by decide) (by decide) (by omega)
      · exact do_ppow 3 3 (by decide) (by omega)
      · exact do_4q 7 (by decide) (by decide) (by omega)
      · exact do_ppow 29 1 (by decide) (by omega)
      · obtain ⟨Γ, _, hΓc, hΓge⟩ := witness_30
        exact ⟨Γ, inferInstance, by omega, (case_30_min_trans H hidx hnorm hmin).trans hΓge⟩
      · exact do_ppow 31 1 (by decide) (by omega)
      · exact do_ppow 2 5 (by decide) (by omega)
      · exact do_pq 3 11 (by decide) (by decide) (by decide) (by omega)
      · exact do_pq 2 17 (by decide) (by decide) (by decide) (by omega)
      · exact do_pq 5 7 (by decide) (by decide) (by decide) (by omega)
      · obtain ⟨Γ, _, hΓc, hΓge⟩ := witness_36
        exact ⟨Γ, inferInstance, by omega, (case_36_min_trans H (hG ▸ hn100) hidx hnorm).trans hΓge⟩
      · exact do_ppow 37 1 (by decide) (by omega)
      · exact do_pq 2 19 (by decide) (by decide) (by decide) (by omega)
      · exact do_pq 3 13 (by decide) (by decide) (by decide) (by omega)
      · obtain ⟨Γ, _, hΓc, hΓge⟩ := witness_8q 5 (by decide) card_addSubgroup_fin3_zmod2
        exact ⟨Γ, inferInstance, by omega, (case_40_min_trans H (hG ▸ hn100) hidx hnorm hmin).trans (by omega)⟩
      · exact do_ppow 41 1 (by decide) (by omega)
      · obtain ⟨Γ, _, hΓc, hΓge⟩ := witness_42
        exact ⟨Γ, inferInstance, by omega, (case_42_min_trans H hidx hnorm hmin).trans hΓge⟩
      · exact do_ppow 43 1 (by decide) (by omega)
      · exact do_4q 11 (by decide) (by decide) (by omega)
      · obtain ⟨Γ, _, hΓc, hΓge⟩ := witness_45
        exact ⟨Γ, inferInstance, by omega, (case_45_min_trans H hidx hnorm hmin).trans hΓge⟩
      · exact do_pq 2 23 (by decide) (by decide) (by decide) (by omega)
      · exact do_ppow 47 1 (by decide) (by omega)
      · obtain ⟨Γ, _, hΓc, hΓge⟩ := witness_16q 3 (by decide) card_addSubgroup_fin3_zmod2 card_addSubgroup_fin4_zmod2
        exact ⟨Γ, inferInstance, by omega, (case_48_min_trans H (hG ▸ hn100) hidx hnorm hmin).trans (by omega)⟩
      · exact do_ppow 7 2 (by decide) (by omega)
      · exact do_2p2 5 (by decide) (by decide) (by omega)
    · push Not at hmin
      obtain ⟨P, htrans, hPne⟩ := hmin
      have hPlt : Nat.card P < n := by
        have hm := P.card_mul_index
        have hne1 : P.index ≠ 1 := fun h => hPne (Subgroup.index_eq_one.mp h)
        have hpos : 0 < P.index := Nat.pos_of_ne_zero P.index_ne_zero_of_finite
        have hPpos : 0 < Nat.card P := Nat.card_pos
        have hP2 : 2 ≤ P.index := by omega
        rw [← hG, ← hm]; nlinarith
      obtain ⟨hidx, hle⟩ := trans_restrict P H htrans
      obtain ⟨Γ, _, hΓc, hΓle⟩ := ih (Nat.card P) hPlt P rfl (by omega) (H.subgroupOf P)
      exact ⟨Γ, inferInstance, hΓc.trans hidx, hle.trans hΓle⟩

end MasterSolvable

end MO242Le100


namespace MO242Le100

lemma card_A5 : Nat.card (alternatingGroup (Fin 5)) = 60 := by
  have h1 : 2 * Nat.card (alternatingGroup (Fin 5)) = Nat.card (Equiv.Perm (Fin 5)) := by
    have hsurj : Function.Surjective (Equiv.Perm.sign : Equiv.Perm (Fin 5) →* ℤˣ) := by
      intro u
      rcases Int.units_eq_one_or u with rfl | rfl
      · exact ⟨1, map_one _⟩
      · exact ⟨Equiv.swap 0 1, Equiv.Perm.sign_swap (by decide)⟩
    have hidx : (alternatingGroup (Fin 5)).index = 2 := by
      change Nat.card (Equiv.Perm (Fin 5) ⧸ Equiv.Perm.sign.ker) = 2
      rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ hsurj).toEquiv, card_int_units]
    have hm := (alternatingGroup (Fin 5)).card_mul_index
    rw [hidx, mul_comm] at hm
    exact hm
  have h2 : Nat.card (Equiv.Perm (Fin 5)) = 120 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    norm_num
  omega

/-- Every finite group of order `≤ 100` is either solvable or isomorphic to `A₅`. -/
lemma solvable_or_iso_A5_of_card_le_100 {G : Type} [Group G] [Finite G]
    (hG : Nat.card G ≤ 100) :
    Group.IsSolvable G ∨ Nonempty (G ≃* alternatingGroup (Fin 5)) := by
  classical
  suffices h : ∀ n (G : Type) [Group G] [Finite G], Nat.card G = n → n ≤ 100 →
      Group.IsSolvable G ∨ Nonempty (G ≃* alternatingGroup (Fin 5)) from
    h (Nat.card G) G rfl hG
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ _ hcard hn
    by_cases hsub : Subsingleton G
    · left; exact inferInstance
    · have : Nontrivial G := not_subsingleton_iff_nontrivial.mp hsub
      by_cases hsimp : ∀ N : Subgroup G, N.Normal → N = ⊥ ∨ N = ⊤
      · have : IsSimpleGroup G := { eq_bot_or_eq_top_of_normal := hsimp }
        by_cases hcomm : IsMulCommutative G
        · left; exact Group.isSolvable_of_comm (isMulCommutative_iff.mp hcomm)
        · right; exact Erdos1160SimpleGroupsLe300.identify hcomm (hcard ▸ hn)
      · push Not at hsimp
        obtain ⟨N, hNnorm, hNbot, hNtop⟩ := hsimp
        have hN_gt1 : 1 < Nat.card N := by
          have hpos : 0 < Nat.card N := Nat.card_pos
          have hne1 : Nat.card N ≠ 1 := fun h1 => hNbot (Subgroup.card_eq_one.mp h1)
          omega
        have hQ_gt1 : 1 < Nat.card (G ⧸ N) := by
          have hpos : 0 < N.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
          have hne1 : N.index ≠ 1 := fun h1 => hNtop (Subgroup.index_eq_one.mp h1)
          change 1 < N.index; omega
        have hmul : Nat.card N * Nat.card (G ⧸ N) = n := by
          rw [← hcard]; exact N.card_mul_index
        have hN_lt : Nat.card N < n := by nlinarith
        have hQ_lt : Nat.card (G ⧸ N) < n := by nlinarith
        have hN_le50 : Nat.card N ≤ 50 := by nlinarith
        have hQ_le50 : Nat.card (G ⧸ N) ≤ 50 := by nlinarith
        have hN_solv : Group.IsSolvable N := by
          rcases ih (Nat.card N) hN_lt N rfl (by omega) with hs | hne
          · exact hs
          · exfalso; obtain ⟨e⟩ := hne; have := Nat.card_congr e.toEquiv; rw [card_A5] at this; omega
        have hQ_solv : Group.IsSolvable (G ⧸ N) := by
          rcases ih (Nat.card (G ⧸ N)) hQ_lt (G ⧸ N) rfl (by omega) with hs | hne
          · exact hs
          · exfalso; obtain ⟨e⟩ := hne; have := Nat.card_congr e.toEquiv; rw [card_A5] at this; omega
        left
        exact (Group.isSolvable_iff_subgroup_quotient N).mpr ⟨hN_solv, hQ_solv⟩

end MO242Le100

theorem OMA.solution : OMA.R_mo_242299_R2_H2_R1_H2_R1.H1 := by
  intro G _ _ H hG _ _ _ N hNnorm hHlt hltTop
  have hNbot : N ≠ ⊥ := by
    intro hbot
    rw [hbot, bot_sup_eq] at hHlt
    exact lt_irrefl H hHlt
  have hNtop : N ≠ ⊤ := by
    intro htop
    rw [htop, top_sup_eq] at hltTop
    exact lt_irrefl ⊤ hltTop
  have hN_gt1 : 1 < Nat.card N := by
    have hpos : 0 < Nat.card N := Nat.card_pos
    have hne1 : Nat.card N ≠ 1 := fun h1 => hNbot (Subgroup.card_eq_one.mp h1)
    omega
  have hQ_gt1 : 1 < Nat.card (G ⧸ N) := by
    have hpos : 0 < N.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
    have hne1 : N.index ≠ 1 := fun h1 => hNtop (Subgroup.index_eq_one.mp h1)
    change 1 < N.index; omega
  have hmul : Nat.card N * Nat.card (G ⧸ N) = Nat.card G := N.card_mul_index
  have hN_le50 : Nat.card N ≤ 50 := by nlinarith
  have hQ_le50 : Nat.card (G ⧸ N) ≤ 50 := by nlinarith
  have hN_solv : Group.IsSolvable N := by
    rcases MO242Le100.solvable_or_iso_A5_of_card_le_100 (by omega : Nat.card N ≤ 100) with hs | hne
    · exact hs
    · exfalso; obtain ⟨e⟩ := hne; have := Nat.card_congr e.toEquiv; rw [MO242Le100.card_A5] at this; omega
  have hQ_solv : Group.IsSolvable (G ⧸ N) := by
    rcases MO242Le100.solvable_or_iso_A5_of_card_le_100 (by omega : Nat.card (G ⧸ N) ≤ 100) with hs | hne
    · exact hs
    · exfalso; obtain ⟨e⟩ := hne; have := Nat.card_congr e.toEquiv; rw [MO242Le100.card_A5] at this; omega
  have : Group.IsSolvable G := (Group.isSolvable_iff_subgroup_quotient N).mpr ⟨hN_solv, hQ_solv⟩
  exact MO242Le100.solvable_le_100 hG H
