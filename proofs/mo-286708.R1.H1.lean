import OMAReductions.R_mo_286708_R1

-- Step mo-286708.R1.H1: hypothesis H1 of reduction mo-286708.R1
-- Credit: @PythonProgrammer77
-- Proved via Gabriel-Roiter measure and Auslander-Reiten sequences over finite rings
-- (C. M. Ringel, Gabriel-Roiter inclusions and Auslander-Reiten theory, Corollary 2.4).

namespace OMA_mo_286708_R1_H1

open scoped BigOperators

/-! ### Section 1: Composition length and cardinality bounds for finite modules -/

section LengthBasics

variable {B : Type} [Ring B]

private lemma finite_submodule (M : Type) [AddCommGroup M] [Module B M] [Finite M] :
    Finite (Submodule B M) :=
  Finite.of_injective (fun U : Submodule B M => (U : Set M)) SetLike.coe_injective

private lemma finite_quotient {M : Type} [AddCommGroup M] [Module B M] [Finite M]
    (U : Submodule B M) : Finite (M ⧸ U) :=
  Finite.of_surjective _ (Submodule.mkQ_surjective U)

private lemma finite_addMonoidHom {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [Finite M] [Finite N] : Finite (M →+ N) :=
  Finite.of_injective DFunLike.coe DFunLike.coe_injective

private lemma finite_mulOpposite {R : Type} [Finite R] : Finite Rᵐᵒᵖ :=
  Finite.of_equiv R MulOpposite.opEquiv

private lemma bijective_of_injective_of_card_eq {α β : Type*} [Finite α] [Finite β]
    {f : α → β} (hf : Function.Injective f) (hcard : Nat.card α = Nat.card β) :
    Function.Bijective f := by
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype β := Fintype.ofFinite β
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard
  exact (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, hcard⟩

private lemma isNoetherian_of_finite (M : Type) [AddCommGroup M] [Module B M] [Finite M] :
    IsNoetherian B M := by
  have : Finite (Submodule B M) := finite_submodule M
  rw [isNoetherian_iff]
  exact Finite.wellFounded_of_trans_of_irrefl _

private lemma isArtinian_of_finite (M : Type) [AddCommGroup M] [Module B M] [Finite M] :
    IsArtinian B M := by
  have : Finite (Submodule B M) := finite_submodule M
  rw [isArtinian_iff]
  exact Finite.wellFounded_of_trans_of_irrefl _

private noncomputable def mlen (B : Type) [Ring B] (M : Type) [AddCommGroup M] [Module B M] : ℕ :=
  (Module.length B M).toNat

private lemma module_length_ne_top_of_finite (M : Type) [AddCommGroup M] [Module B M] [Finite M] :
    Module.length B M ≠ ⊤ := by
  have : IsNoetherian B M := isNoetherian_of_finite M
  have : IsArtinian B M := isArtinian_of_finite M
  exact Module.length_ne_top

private lemma mlen_coe (M : Type) [AddCommGroup M] [Module B M] [Finite M] :
    (mlen B M : ℕ∞) = Module.length B M :=
  ENat.natCast_toNat (module_length_ne_top_of_finite M)

private lemma mlen_eq_zero_iff (M : Type) [AddCommGroup M] [Module B M] [Finite M] :
    mlen B M = 0 ↔ Subsingleton M := by
  rw [← ENat.natCast_inj, mlen_coe, Nat.cast_zero, Module.length_eq_zero_iff]

private lemma mlen_pos_iff (M : Type) [AddCommGroup M] [Module B M] [Finite M] :
    0 < mlen B M ↔ Nontrivial M := by
  rw [Nat.pos_iff_ne_zero, ne_eq, mlen_eq_zero_iff, not_subsingleton_iff_nontrivial]

private lemma mlen_eq_one_iff (M : Type) [AddCommGroup M] [Module B M] [Finite M] :
    mlen B M = 1 ↔ IsSimpleModule B M := by
  rw [← ENat.natCast_inj, mlen_coe, Nat.cast_one, Module.length_eq_one_iff]

private lemma mlen_eq_of_equiv {M N : Type} [AddCommGroup M] [Module B M] [Finite M]
    [AddCommGroup N] [Module B N] [Finite N] (e : M ≃ₗ[B] N) :
    mlen B M = mlen B N := by
  rw [← ENat.natCast_inj, mlen_coe, mlen_coe]
  exact e.length_eq

private lemma mlen_eq_add_of_exact {N M P : Type}
    [AddCommGroup N] [Module B N] [Finite N]
    [AddCommGroup M] [Module B M] [Finite M]
    [AddCommGroup P] [Module B P] [Finite P]
    (f : N →ₗ[B] M) (g : M →ₗ[B] P)
    (hf : Function.Injective f) (hg : Function.Surjective g) (H : Function.Exact f g) :
    mlen B M = mlen B N + mlen B P := by
  rw [← ENat.natCast_inj, mlen_coe, Nat.cast_add, mlen_coe, mlen_coe]
  exact Module.length_eq_add_of_exact f g hf hg H

private lemma mlen_le_of_injective {N M : Type}
    [AddCommGroup N] [Module B N] [Finite N]
    [AddCommGroup M] [Module B M] [Finite M]
    (f : N →ₗ[B] M) (hf : Function.Injective f) :
    mlen B N ≤ mlen B M := by
  rw [← ENat.natCast_le_natCast, mlen_coe, mlen_coe]
  exact Module.length_le_of_injective f hf

private lemma mlen_le_of_surjective {M P : Type}
    [AddCommGroup M] [Module B M] [Finite M]
    [AddCommGroup P] [Module B P] [Finite P]
    (g : M →ₗ[B] P) (hg : Function.Surjective g) :
    mlen B P ≤ mlen B M := by
  rw [← ENat.natCast_le_natCast, mlen_coe, mlen_coe]
  exact Module.length_le_of_surjective g hg

private lemma mlen_submodule_lt {M : Type} [AddCommGroup M] [Module B M] [Finite M]
    {U : Submodule B M} (hU : U < ⊤) :
    mlen B U < mlen B M := by
  have : IsNoetherian B M := isNoetherian_of_finite M
  have : IsArtinian B M := isArtinian_of_finite M
  rw [← ENat.natCast_lt_natCast, mlen_coe, mlen_coe]
  exact Submodule.length_lt hU.ne

private lemma mlen_submodule_lt_of_lt {M : Type} [AddCommGroup M] [Module B M] [Finite M]
    {U V : Submodule B M} (hUV : U < V) :
    mlen B U < mlen B V := by
  let U' : Submodule B V := Submodule.comap V.subtype U
  have hlt : U' < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    apply hUV.not_ge
    intro x hx
    have hmem : (⟨x, hx⟩ : V) ∈ U' := htop.symm ▸ Submodule.mem_top
    exact hmem
  have heq : mlen B U = mlen B U' := by
    refine mlen_eq_of_equiv
      { toFun := fun x => ⟨⟨x.1, hUV.le x.2⟩, x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun y => ⟨y.1.1, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [heq]
  exact mlen_submodule_lt hlt

private lemma mlen_prod (M N : Type) [AddCommGroup M] [Module B M] [Finite M]
    [AddCommGroup N] [Module B N] [Finite N] :
    mlen B (M × N) = mlen B M + mlen B N := by
  rw [← ENat.natCast_inj, mlen_coe, Nat.cast_add, mlen_coe, mlen_coe]
  exact Module.length_prod B M N

private lemma mlen_pi {ι : Type} [Fintype ι] (M : ι → Type)
    [∀ i, AddCommGroup (M i)] [∀ i, Module B (M i)] [∀ i, Finite (M i)] :
    mlen B (∀ i, M i) = ∑ i, mlen B (M i) := by
  rw [← ENat.natCast_inj, mlen_coe, Nat.cast_sum]
  simp_rw [mlen_coe]
  exact Module.length_pi_of_fintype B M

private lemma bijective_of_injective_of_mlen_eq {M N : Type}
    [AddCommGroup M] [Module B M] [Finite M]
    [AddCommGroup N] [Module B N] [Finite N]
    (f : M →ₗ[B] N) (hf : Function.Injective f) (hlen : mlen B M = mlen B N) :
    Function.Bijective f := by
  have : Finite (N ⧸ LinearMap.range f) := finite_quotient (LinearMap.range f)
  refine ⟨hf, ?_⟩
  have hadd := mlen_eq_add_of_exact f (LinearMap.range f).mkQ hf
    (Submodule.mkQ_surjective _) (LinearMap.exact_map_mkQ_range f)
  have hq0 : mlen B (N ⧸ LinearMap.range f) = 0 := by omega
  have hsub : Subsingleton (N ⧸ LinearMap.range f) := (mlen_eq_zero_iff _).mp hq0
  intro y
  have h0 : (LinearMap.range f).mkQ y = 0 := Subsingleton.elim _ _
  exact (Submodule.Quotient.mk_eq_zero _).mp h0

private lemma bijective_of_surjective_of_mlen_eq {M N : Type}
    [AddCommGroup M] [Module B M] [Finite M]
    [AddCommGroup N] [Module B N] [Finite N]
    (f : M →ₗ[B] N) (hf : Function.Surjective f) (hlen : mlen B M = mlen B N) :
    Function.Bijective f := by
  refine ⟨?_, hf⟩
  have hadd := mlen_eq_add_of_exact (LinearMap.ker f).subtype f
    (Submodule.subtype_injective _) hf (LinearMap.exact_subtype_ker_map f)
  have hk0 : mlen B (LinearMap.ker f) = 0 := by omega
  have hsub : Subsingleton (LinearMap.ker f) := (mlen_eq_zero_iff _).mp hk0
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  have h0 : (⟨x, hx⟩ : LinearMap.ker f) = 0 := Subsingleton.elim _ _
  exact congrArg Subtype.val h0

private lemma card_exact_mul {N M P : Type}
    [AddCommGroup N] [Module B N] [Finite N]
    [AddCommGroup M] [Module B M] [Finite M]
    [AddCommGroup P] [Module B P] [Finite P]
    (f : N →ₗ[B] M) (g : M →ₗ[B] P)
    (hf : Function.Injective f) (hg : Function.Surjective g) (H : Function.Exact f g) :
    Nat.card M = Nat.card N * Nat.card P := by
  have h1 : Nat.card (LinearMap.ker g) = Nat.card N := by
    have hr : LinearMap.range f = LinearMap.ker g := (LinearMap.exact_iff.mp H).symm
    let e : N ≃ₗ[B] LinearMap.ker g :=
      (LinearEquiv.ofInjective f hf).trans (LinearEquiv.ofEq _ _ hr)
    exact (Nat.card_congr e.toEquiv).symm
  have h2 : Nat.card (M ⧸ LinearMap.ker g) = Nat.card P :=
    Nat.card_congr (g.quotKerEquivOfSurjective hg).toEquiv
  have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (LinearMap.ker g).toAddSubgroup
  rw [mul_comm] at hlag
  calc Nat.card M = Nat.card (LinearMap.ker g).toAddSubgroup *
        Nat.card (M ⧸ (LinearMap.ker g).toAddSubgroup) := hlag
  _ = Nat.card N * Nat.card P := by
    rw [← h1, ← h2]
    rfl

private lemma card_le_ring_of_simple [Finite B] {S : Type}
    [AddCommGroup S] [Module B S] [Finite S] (hS : IsSimpleModule B S) :
    Nat.card S ≤ Nat.card B := by
  have : IsSimpleModule B S := hS
  have : Nontrivial S := IsSimpleModule.nontrivial B S
  obtain ⟨s, hs⟩ := exists_ne (0 : S)
  let f : B →ₗ[B] S := LinearMap.toSpanSingleton B S s
  have hne : LinearMap.range f ≠ ⊥ := by
    intro hbot
    have hmem : s ∈ LinearMap.range f := ⟨1, by simp [f]⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact hs hmem
  have htop : LinearMap.range f = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top _).resolve_left hne
  have hsurj : Function.Surjective f := LinearMap.range_eq_top.mp htop
  exact Nat.card_le_card_of_surjective f hsurj

private lemma exists_simple_submodule {M : Type} [AddCommGroup M] [Module B M] [Finite M]
    [Nontrivial M] : ∃ S : Submodule B M, IsSimpleModule B S := by
  classical
  have hex : ∃ n : ℕ, ∃ S : Submodule B M, S ≠ ⊥ ∧ Nat.card S = n :=
    ⟨Nat.card (⊤ : Submodule B M), ⊤, top_ne_bot, rfl⟩
  let n₀ := Nat.find hex
  obtain ⟨S, hSne, hScard⟩ := Nat.find_spec hex
  refine ⟨S, ?_⟩
  rw [isSimpleModule_iff]
  have hnt : Nontrivial (Submodule B S) := by
    refine ⟨⟨⊥, ⊤, ?_⟩⟩
    intro hbot
    apply hSne
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hmem : (⟨x, hx⟩ : S) ∈ (⊥ : Submodule B S) := hbot.symm ▸ Submodule.mem_top
    exact congrArg Subtype.val ((Submodule.mem_bot B).mp hmem)
  exact ⟨fun U => by
    by_cases hU : U = ⊥
    · left; exact hU
    · right
      let U' : Submodule B M := U.map S.subtype
      have hU'ne : U' ≠ ⊥ := by
        intro hbot
        apply hU
        rw [Submodule.eq_bot_iff]
        intro x hx
        have : (x : M) ∈ U' := ⟨x, hx, rfl⟩
        rw [hbot, Submodule.mem_bot] at this
        exact Subtype.ext this
      have hle : U' ≤ S := by
        rintro _ ⟨x, _, rfl⟩
        exact x.2
      have hcard_le : Nat.card U' ≤ Nat.card S :=
        Nat.card_le_card_of_injective (Submodule.inclusion hle)
          (Submodule.inclusion_injective hle)
      have hmin : n₀ ≤ Nat.card U' := Nat.find_min' hex ⟨U', hU'ne, rfl⟩
      have hcard_eq : Nat.card U' = Nat.card S := le_antisymm hcard_le (hScard ▸ hmin)
      have hbij : Function.Bijective (Submodule.inclusion hle) :=
        bijective_of_injective_of_card_eq (Submodule.inclusion_injective hle) hcard_eq
      rw [eq_top_iff]
      intro x _
      obtain ⟨⟨y, hy⟩, hyx⟩ := hbij.2 x
      obtain ⟨u, hu, huy⟩ := hy
      have : u = x := Subtype.ext (huy.trans (congrArg Subtype.val hyx))
      exact this ▸ hu⟩

private lemma card_bounds_of_mlen [Finite B] :
    ∀ n : ℕ, ∀ (M : Type) [AddCommGroup M] [Module B M] [Finite M],
      mlen B M = n →
      2 ^ n ≤ Nat.card M ∧ Nat.card M ≤ Nat.card B ^ n := by
  intro n
  induction n with
  | zero =>
    intro M _ _ _ h0
    have : Subsingleton M := (mlen_eq_zero_iff M).mp h0
    simp [Nat.card_unique]
  | succ n ih =>
    intro M _ _ _ hsn
    have : Nontrivial M := (mlen_pos_iff M).mp (by rw [hsn]; exact Nat.succ_pos n)
    obtain ⟨S, hS⟩ := exists_simple_submodule (B := B) (M := M)
    have : Finite (M ⧸ S) := finite_quotient S
    have hSlen : mlen B S = 1 := (mlen_eq_one_iff S).mpr hS
    have hadd := mlen_eq_add_of_exact S.subtype S.mkQ (Submodule.subtype_injective S)
      (Submodule.mkQ_surjective S) (LinearMap.exact_subtype_mkQ S)
    have hQlen : mlen B (M ⧸ S) = n := by omega
    obtain ⟨hQ1, hQ2⟩ := ih (M ⧸ S) hQlen
    have hmul := card_exact_mul S.subtype S.mkQ (Submodule.subtype_injective S)
      (Submodule.mkQ_surjective S) (LinearMap.exact_subtype_mkQ S)
    have : IsSimpleModule B S := hS
    have : Nontrivial S := IsSimpleModule.nontrivial B S
    have hS2 : 2 ≤ Nat.card S := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
    have hSB : Nat.card S ≤ Nat.card B := card_le_ring_of_simple hS
    constructor
    · rw [hmul, pow_succ']
      exact Nat.mul_le_mul hS2 hQ1
    · rw [hmul, pow_succ']
      exact Nat.mul_le_mul hSB hQ2

private lemma mlen_ring_le_log [Finite B] :
    mlen B B ≤ Nat.log 2 (Nat.card B) := by
  have hpow := (card_bounds_of_mlen (B := B) (mlen B B) B rfl).1
  exact Nat.le_log_of_pow_le (by omega) hpow

end LengthBasics

/-! ### Section 2: Indecomposability, Fitting lemma, and local endomorphism rings -/

section IndecFitting

variable {B : Type} [Ring B]

private def IsLocalEnd (B M : Type) [Ring B] [AddCommGroup M] [Module B M] : Prop :=
  ∀ f g : M →ₗ[B] M, Function.Injective (f + g) → Function.Injective f ∨ Function.Injective g

private def IsIndec (B M : Type) [Ring B] [AddCommGroup M] [Module B M] : Prop :=
  Nontrivial M ∧ ∀ U V : Submodule B M, U ⊓ V = ⊥ → U ⊔ V = ⊤ → U = ⊥ ∨ V = ⊥

private lemma end_bijective_of_injective {M : Type} [AddCommGroup M] [Module B M] [Finite M]
    (f : M →ₗ[B] M) (hf : Function.Injective f) : Function.Bijective f :=
  Finite.injective_iff_bijective.mp hf

private lemma fitting_decomp {M : Type} [AddCommGroup M] [Module B M] [Finite M]
    (f : M →ₗ[B] M) :
    ∃ k : ℕ, 0 < k ∧
      LinearMap.ker (f ^ k) ⊓ LinearMap.range (f ^ k) = ⊥ ∧
      LinearMap.ker (f ^ k) ⊔ LinearMap.range (f ^ k) = ⊤ := by
  have hanti : ∀ k : ℕ, LinearMap.range (f ^ (k + 1)) ≤ LinearMap.range (f ^ k) := by
    intro k
    rintro _ ⟨x, rfl⟩
    exact ⟨f x, by rw [pow_succ]; rfl⟩
  have hcard_le : ∀ k : ℕ,
      Nat.card (LinearMap.range (f ^ (k + 1))) ≤ Nat.card (LinearMap.range (f ^ k)) := by
    intro k
    exact Nat.card_le_card_of_injective (Submodule.inclusion (hanti k))
      (Submodule.inclusion_injective (hanti k))
  have hex : ∃ k : ℕ, LinearMap.range (f ^ (k + 1)) = LinearMap.range (f ^ k) := by
    by_contra! hne
    have hlt : ∀ k : ℕ,
        Nat.card (LinearMap.range (f ^ (k + 1))) < Nat.card (LinearMap.range (f ^ k)) := by
      intro k
      refine lt_of_le_of_ne (hcard_le k) ?_
      intro heq
      apply hne k
      apply le_antisymm (hanti k)
      have hbij := bijective_of_injective_of_card_eq
        (Submodule.inclusion_injective (hanti k)) heq
      intro x hx
      obtain ⟨y, hy⟩ := hbij.2 ⟨x, hx⟩
      have : y.1 = x := congrArg Subtype.val hy
      exact this ▸ y.2
    have hdesc : ∀ k : ℕ,
        Nat.card (LinearMap.range (f ^ k)) + k ≤ Nat.card (LinearMap.range (f ^ 0)) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => have := hlt k; omega
    have := hdesc (Nat.card (LinearMap.range (f ^ 0)) + 1)
    omega
  obtain ⟨k₀, hk₀⟩ := hex
  have hstab : ∀ m : ℕ, LinearMap.range (f ^ (k₀ + m)) = LinearMap.range (f ^ k₀) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← add_assoc]
      apply le_antisymm
      · exact (hanti (k₀ + m)).trans ih.le
      · intro y hy
        rw [← hk₀] at hy
        obtain ⟨x, rfl⟩ := hy
        have hfx : (f ^ k₀) x ∈ LinearMap.range (f ^ (k₀ + m)) := ih.symm ▸ ⟨x, rfl⟩
        obtain ⟨z, hz⟩ := hfx
        exact ⟨z, by
          calc (f ^ (k₀ + m + 1)) z = f ((f ^ (k₀ + m)) z) := by rw [pow_succ']; rfl
          _ = f ((f ^ k₀) x) := by rw [hz]
          _ = (f ^ (k₀ + 1)) x := by rw [pow_succ']; rfl⟩
  let k : ℕ := k₀ + 1
  have h2k : LinearMap.range (f ^ (k + k)) = LinearMap.range (f ^ k) := by
    have h1 : k + k = k₀ + (k₀ + 2) := by omega
    rw [h1, hstab (k₀ + 2), ← hstab 1]
  refine ⟨k, Nat.succ_pos k₀, ?_, ?_⟩
  · rw [eq_bot_iff]
    intro x ⟨hxker, hxran⟩
    have hsurj : Function.Surjective
        (fun y : LinearMap.range (f ^ k) =>
          (⟨(f ^ k) y.1, ⟨y.1, rfl⟩⟩ : LinearMap.range (f ^ k))) := by
      rintro ⟨y, hy⟩
      rw [← h2k] at hy
      obtain ⟨z, rfl⟩ := hy
      refine ⟨⟨(f ^ k) z, ⟨z, rfl⟩⟩, Subtype.ext ?_⟩
      change ((f ^ k) * (f ^ k)) z = (f ^ (k + k)) z
      rw [← pow_add]
    have hinj := Finite.surjective_iff_bijective.mp hsurj |>.1
    have heq : (⟨x, hxran⟩ : LinearMap.range (f ^ k)) = ⟨0, Submodule.zero_mem _⟩ := by
      apply hinj
      apply Subtype.ext
      simpa [LinearMap.mem_ker] using hxker
    exact congrArg Subtype.val heq
  · rw [eq_top_iff]
    intro x _
    have hmem : (f ^ k) x ∈ LinearMap.range (f ^ (k + k)) := h2k.symm ▸ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := hmem
    have hker : x - (f ^ k) y ∈ LinearMap.ker (f ^ k) := by
      rw [LinearMap.mem_ker, map_sub]
      have hy' : (f ^ k) ((f ^ k) y) = (f ^ k) x := by
        calc (f ^ k) ((f ^ k) y) = ((f ^ k) * (f ^ k)) y := rfl
        _ = (f ^ (k + k)) y := by rw [← pow_add]
        _ = (f ^ k) x := hy
      rw [hy', sub_self]
    have hsum : x = (x - (f ^ k) y) + (f ^ k) y := by abel
    rw [hsum]
    exact Submodule.add_mem_sup hker ⟨y, rfl⟩

private lemma isLocalEnd_of_isIndec {M : Type} [AddCommGroup M] [Module B M] [Finite M]
    (hM : IsIndec B M) : IsLocalEnd B M := by
  have : Nontrivial M := hM.1
  intro f g hfg
  have hbij := end_bijective_of_injective (f + g) hfg
  let h : M →ₗ[B] M := (LinearEquiv.ofBijective (f + g) hbij).symm.toLinearMap
  have hcomp : h.comp (f + g) = LinearMap.id := by
    ext x
    exact (LinearEquiv.ofBijective (f + g) hbij).symm_apply_apply x
  let u : M →ₗ[B] M := h.comp f
  let v : M →ₗ[B] M := h.comp g
  have huv : u + v = 1 := by
    ext x
    have := congrArg (fun L : M →ₗ[B] M => L x) hcomp
    simpa [u, v] using this
  obtain ⟨k, hkpos, hinf, hsup⟩ := fitting_decomp u
  rcases hM.2 _ _ hinf hsup with hker | hran
  · left
    have huk : Function.Injective (u ^ k) := LinearMap.ker_eq_bot.mp hker
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hkpos)
    have hu : Function.Injective u := by
      intro x y hxy
      apply huk
      change (u ^ (k' + 1)) x = (u ^ (k' + 1)) y
      rw [pow_succ]
      change (u ^ k') (u x) = (u ^ k') (u y)
      rw [hxy]
    intro x y hxy
    apply hu
    change h (f x) = h (f y)
    rw [hxy]
  · right
    have huk0 : u ^ k = 0 := by
      ext x
      have hx : (u ^ k) x ∈ (⊥ : Submodule B M) := hran ▸ ⟨x, rfl⟩
      exact (Submodule.mem_bot B).mp hx
    let w : M →ₗ[B] M := ∑ i ∈ Finset.range k, u ^ i
    have hv_eq : v = 1 - u := eq_sub_of_add_eq' huv
    have hwv : w * v = 1 := by
      rw [hv_eq, mul_sub, mul_one]
      have htele : w - w * u = 1 - u ^ k := by
        dsimp [w]
        rw [Finset.sum_mul]
        have hpow : ∀ i, u ^ i * u = u ^ (i + 1) := fun i => (pow_succ u i).symm
        simp_rw [hpow]
        have := Finset.sum_range_sub' (fun i => u ^ i) k
        simpa [pow_zero] using this
      rw [htele, huk0, sub_zero]
    have hv : Function.Injective v := by
      intro x y hxy
      calc x = (w * v) x := by rw [hwv]; rfl
      _ = w (v x) := rfl
      _ = w (v y) := by rw [hxy]
      _ = (w * v) y := rfl
      _ = y := by rw [hwv]; rfl
    intro x y hxy
    apply hv
    change h (g x) = h (g y)
    rw [hxy]

private lemma isIndec_of_isLocalEnd {M : Type} [AddCommGroup M] [Module B M] [Finite M]
    [Nontrivial M] (hloc : IsLocalEnd B M) : IsIndec B M := by
  refine ⟨inferInstance, ?_⟩
  intro U V hinf hsup
  let e : (U × V) ≃ₗ[B] M :=
    Submodule.prodEquivOfIsCompl U V ⟨disjoint_iff.mpr hinf, codisjoint_iff.mpr hsup⟩
  let pU : M →ₗ[B] M := U.subtype.comp ((LinearMap.fst B U V).comp e.symm.toLinearMap)
  let pV : M →ₗ[B] M := V.subtype.comp ((LinearMap.snd B U V).comp e.symm.toLinearMap)
  have hsum : pU + pV = LinearMap.id := by
    ext x
    obtain ⟨⟨u, v⟩, rfl⟩ := e.surjective x
    simp [pU, pV, e]
  have hinj : Function.Injective (pU + pV) := by
    rw [hsum]
    exact Function.injective_id
  rcases hloc pU pV hinj with hU | hV
  · right
    rw [Submodule.eq_bot_iff]
    intro v hv
    apply hU
    have hev : e (0, ⟨v, hv⟩) = v := by simp [e]
    have hpU : pU v = 0 := by
      rw [← hev]
      simp [pU]
    rw [hpU, map_zero]
  · left
    rw [Submodule.eq_bot_iff]
    intro u hu
    apply hV
    have heu : e (⟨u, hu⟩, 0) = u := by simp [e]
    have hpV : pV u = 0 := by
      rw [← heu]
      simp [pV]
    rw [hpV, map_zero]

private lemma isLocalEnd_finset_sum {M : Type} [AddCommGroup M] [Module B M] [Finite M]
    [Nontrivial M] (hloc : IsLocalEnd B M) {ι : Type*} (s : Finset ι)
    (f : ι → (M →ₗ[B] M)) (hinj : Function.Injective (∑ i ∈ s, f i : M →ₗ[B] M)) :
    ∃ i ∈ s, Function.Injective (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exfalso
    rw [Finset.sum_empty] at hinj
    obtain ⟨x, hx⟩ := exists_ne (0 : M)
    exact hx (hinj (by simp))
  | insert a s ha ih =>
    have hsplit : (∑ i ∈ insert a s, f i : M →ₗ[B] M) = f a + ∑ i ∈ s, f i :=
      Finset.sum_insert ha
    rw [hsplit] at hinj
    rcases hloc (f a) (∑ i ∈ s, f i) hinj with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, hfi⟩ := ih h2
      exact ⟨i, Finset.mem_insert_of_mem hi, hfi⟩

private lemma isIndec_of_equiv {M N : Type} [AddCommGroup M] [Module B M] [Finite M]
    [AddCommGroup N] [Module B N] [Finite N] (e : M ≃ₗ[B] N) (hM : IsIndec B M) :
    IsIndec B N := by
  have : Nontrivial M := hM.1
  have : Nontrivial N := e.injective.nontrivial
  refine isIndec_of_isLocalEnd fun f g hfg => ?_
  have hloc := isLocalEnd_of_isIndec hM
  let f' : M →ₗ[B] M := e.symm.toLinearMap.comp (f.comp e.toLinearMap)
  let g' : M →ₗ[B] M := e.symm.toLinearMap.comp (g.comp e.toLinearMap)
  have hsum : f' + g' = e.symm.toLinearMap.comp ((f + g).comp e.toLinearMap) := by
    ext x; simp [f', g']
  have hfg' : Function.Injective (f' + g') := by
    rw [hsum]
    exact e.symm.injective.comp (hfg.comp e.injective)
  rcases hloc f' g' hfg' with hf | hg
  · left
    intro x y hxy
    have := hf (a₁ := e.symm x) (a₂ := e.symm y) (by simp [f', hxy])
    exact e.symm.injective this
  · right
    intro x y hxy
    have := hg (a₁ := e.symm x) (a₂ := e.symm y) (by simp [g', hxy])
    exact e.symm.injective this

private lemma exists_indec_decomp :
    ∀ n : ℕ, ∀ (M : Type) [AddCommGroup M] [Module B M] [Finite M],
      mlen B M ≤ n →
      ∃ (r : ℕ) (U : Fin r → Submodule B M),
        (∀ i, IsIndec B (U i)) ∧ Nonempty (M ≃ₗ[B] (i : Fin r) → U i) := by
  intro n
  induction n with
  | zero =>
    intro M _ _ _ hle
    have h0 : mlen B M = 0 := Nat.eq_zero_of_le_zero hle
    have : Subsingleton M := (mlen_eq_zero_iff M).mp h0
    refine ⟨0, Fin.elim0, fun i => i.elim0, ⟨?_⟩⟩
    exact
      { toFun := fun _ i => i.elim0
        map_add' := fun _ _ => funext fun i => i.elim0
        map_smul' := fun _ _ => funext fun i => i.elim0
        invFun := fun _ => 0
        left_inv := fun x => Subsingleton.elim 0 x
        right_inv := fun f => funext fun i => i.elim0 }
  | succ n ih =>
    intro M _ _ _ hle
    by_cases hsub : Subsingleton M
    · have h0 : mlen B M = 0 := (mlen_eq_zero_iff M).mpr hsub
      exact ih M (by omega)
    · have : Nontrivial M := not_subsingleton_iff_nontrivial.mp hsub
      by_cases hind : IsIndec B M
      · refine ⟨1, fun _ => ⊤, fun _ => isIndec_of_equiv Submodule.topEquiv.symm hind, ⟨?_⟩⟩
        exact
          { toFun := fun x _ => ⟨x, trivial⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            invFun := fun f => (f 0).1
            left_inv := fun _ => rfl
            right_inv := fun f => funext fun i => by
              have hi : i = 0 := Subsingleton.elim i 0
              subst hi; rfl }
      · unfold IsIndec at hind
        push Not at hind
        obtain ⟨U, V, hinf, hsup, hUne, hVne⟩ := hind inferInstance
        have hUlt : U < ⊤ := by
          rw [lt_top_iff_ne_top]
          intro hUtop
          apply hVne
          rw [← inf_top_eq V, ← hUtop, inf_comm, hinf]
        have hVlt : V < ⊤ := by
          rw [lt_top_iff_ne_top]
          intro hVtop
          apply hUne
          rw [← inf_top_eq U, ← hVtop, hinf]
        have hUlen : mlen B U ≤ n := Nat.lt_succ_iff.mp (lt_of_lt_of_le (mlen_submodule_lt hUlt) hle)
        have hVlen : mlen B V ≤ n := Nat.lt_succ_iff.mp (lt_of_lt_of_le (mlen_submodule_lt hVlt) hle)
        obtain ⟨r₁, W₁, hW₁, ⟨e₁⟩⟩ := ih U hUlen
        obtain ⟨r₂, W₂, hW₂, ⟨e₂⟩⟩ := ih V hVlen
        let eUV : M ≃ₗ[B] U × V :=
          (Submodule.prodEquivOfIsCompl U V ⟨disjoint_iff.mpr hinf, codisjoint_iff.mpr hsup⟩).symm
        let W : Fin (r₁ + r₂) → Submodule B M :=
          Fin.addCases (fun i => (W₁ i).map U.subtype) (fun j => (W₂ j).map V.subtype)
        let f₁ : (i : Fin r₁) → W₁ i ≃ₗ[B] W (Fin.castAdd r₂ i) := fun i =>
          (LinearEquiv.ofInjective (U.subtype.comp (W₁ i).subtype)
            ((Submodule.subtype_injective U).comp (Submodule.subtype_injective (W₁ i)))).trans
            (LinearEquiv.ofEq _ _ (by
              simp only [W, Fin.addCases_left]
              ext x; simp [Submodule.mem_map]))
        let f₂ : (j : Fin r₂) → W₂ j ≃ₗ[B] W (Fin.natAdd r₁ j) := fun j =>
          (LinearEquiv.ofInjective (V.subtype.comp (W₂ j).subtype)
            ((Submodule.subtype_injective V).comp (Submodule.subtype_injective (W₂ j)))).trans
            (LinearEquiv.ofEq _ _ (by
              simp only [W, Fin.addCases_right]
              ext x; simp [Submodule.mem_map]))
        have hWind : ∀ k, IsIndec B (W k) := by
          refine Fin.addCases (fun i => ?_) (fun j => ?_)
          · exact isIndec_of_equiv (f₁ i) (hW₁ i)
          · exact isIndec_of_equiv (f₂ j) (hW₂ j)
        refine ⟨r₁ + r₂, W, hWind, ⟨?_⟩⟩
        let eProd : (((i : Fin r₁) → W₁ i) × ((j : Fin r₂) → W₂ j)) ≃ₗ[B]
            ((k : Fin (r₁ + r₂)) → W k) :=
          { toFun := fun p => Fin.addCases (fun i => f₁ i (p.1 i)) (fun j => f₂ j (p.2 j))
            map_add' := fun p q => by
              ext k
              refine Fin.addCases (fun i => ?_) (fun j => ?_) k
              · simp [Fin.addCases_left]
              · simp [Fin.addCases_right]
            map_smul' := fun b p => by
              ext k
              refine Fin.addCases (fun i => ?_) (fun j => ?_) k
              · simp [Fin.addCases_left]
              · simp [Fin.addCases_right]
            invFun := fun g =>
              (fun i => (f₁ i).symm (g (Fin.castAdd r₂ i)),
               fun j => (f₂ j).symm (g (Fin.natAdd r₁ j)))
            left_inv := fun p => by
              ext i
              · simp [Fin.addCases_left]
              · simp [Fin.addCases_right]
            right_inv := fun g => by
              ext k
              refine Fin.addCases (fun i => ?_) (fun j => ?_) k
              · simp [Fin.addCases_left]
              · simp [Fin.addCases_right] }
        exact eUV.trans ((e₁.prodCongr e₂).trans eProd)

end IndecFitting

/-! ### Section 3: Exact Pontryagin duality over ZMod N -/

section ZModDuality

private lemma ring_card_nsmul_eq_zero {B : Type} [Ring B] [Finite B] (x : B) :
    Nat.card B • x = 0 := by
  let _ : Fintype B := Fintype.ofFinite B
  rw [Nat.card_eq_fintype_card]
  exact card_nsmul_eq_zero (x := x)

private lemma module_ring_card_nsmul_eq_zero {B M : Type} [Ring B] [Finite B]
    [AddCommGroup M] [Module B M] (x : M) :
    Nat.card B • x = 0 := by
  calc Nat.card B • x = Nat.card B • ((1 : B) • x) := by rw [one_smul]
  _ = (Nat.card B • (1 : B)) • x := by rw [smul_assoc]
  _ = (0 : B) • x := by rw [ring_card_nsmul_eq_zero]
  _ = 0 := zero_smul B x

private lemma zmod_extend_one {N : ℕ} [NeZero N] {G : Type} [AddCommGroup G]
    (hG : ∀ x : G, N • x = 0) (K : AddSubgroup G) (φ : K →+ ZMod N) (x : G) :
    ∃ ψ : ↥(K ⊔ AddSubgroup.zmultiples x) →+ ZMod N,
      ∀ k : K, ψ ⟨k.1, AddSubgroup.mem_sup_left k.2⟩ = φ k := by
  classical
  have hNpos : 0 < N := NeZero.pos N
  have hex : ∃ d : ℕ, 0 < d ∧ d • x ∈ K := ⟨N, hNpos, by rw [hG x]; exact K.zero_mem⟩
  let d : ℕ := Nat.find hex
  have hd_pos : 0 < d := (Nat.find_spec hex).1
  have hdx : d • x ∈ K := (Nat.find_spec hex).2
  have hd_dvd_iff : ∀ m : ℤ, m • x ∈ K ↔ (d : ℤ) ∣ m := by
    intro m
    constructor
    · intro hm
      let r : ℤ := m % (d : ℤ)
      have hr_nonneg : 0 ≤ r := Int.emod_nonneg m (by positivity)
      have hr_lt : r < d := Int.emod_lt_of_pos m (by positivity)
      have hrmem : r.toNat • x ∈ K := by
        have h1 : (m / d) • (d • x) ∈ K := K.zsmul_mem hdx (m / d)
        have h2 : r • x = m • x - (m / d) • (d • x) := by
          have heq : m = d * (m / d) + r := (Int.mul_ediv_add_emod m d).symm
          have hsub : r = m - (m / d) * d := by linarith
          rw [hsub, sub_zsmul, mul_zsmul, natCast_zsmul, sub_eq_add_neg]
        have hr_eq : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr_nonneg
        rw [← natCast_zsmul, hr_eq, h2]
        exact K.sub_mem hm h1
      have hr0 : r.toNat = 0 := by
        by_contra hne
        have hpos : 0 < r.toNat := Nat.pos_of_ne_zero hne
        have hlt_nat : r.toNat < d := by omega
        exact Nat.find_min hex hlt_nat ⟨hpos, hrmem⟩
      have hr_int0 : r = 0 := by omega
      exact Int.dvd_of_emod_eq_zero hr_int0
    · rintro ⟨q, rfl⟩
      rw [mul_comm, mul_zsmul, natCast_zsmul]
      exact K.zsmul_mem hdx q
  have hd_dvd_N : d ∣ N := by
    have h1 : (d : ℤ) ∣ (N : ℤ) := (hd_dvd_iff N).mp (by rw [natCast_zsmul, hG x]; exact K.zero_mem)
    exact Int.natCast_dvd_natCast.mp h1
  let z : ZMod N := φ ⟨d • x, hdx⟩
  have hqz : (N / d) • z = 0 := by
    rw [← map_nsmul]
    have hmul : (N / d) • (⟨d • x, hdx⟩ : K) = 0 := by
      apply Subtype.ext
      change (N / d) • (d • x) = 0
      rw [← mul_nsmul', Nat.div_mul_cancel hd_dvd_N, hG x]
    rw [hmul, map_zero]
  have hd_dvd_zval : d ∣ z.val := by
    have h0 : (((N / d) * z.val : ℕ) : ZMod N) = 0 := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul]
      exact hqz
    have hNdvd : N ∣ (N / d) * z.val := (ZMod.natCast_eq_zero_iff _ _).mp h0
    obtain ⟨t, ht⟩ := hNdvd
    have hNmul : N = (N / d) * d := (Nat.div_mul_cancel hd_dvd_N).symm
    have hqpos : 0 < N / d := Nat.div_pos (Nat.le_of_dvd hNpos hd_dvd_N) hd_pos
    have : z.val = d * t := by
      have : (N / d) * z.val = (N / d) * (d * t) := by
        calc (N / d) * z.val = N * t := ht
        _ = ((N / d) * d) * t := congrArg (· * t) hNmul
        _ = (N / d) * (d * t) := by ring
      exact Nat.eq_of_mul_eq_mul_left hqpos this
    exact ⟨t, this⟩
  let y : ZMod N := ((z.val / d : ℕ) : ZMod N)
  have hdy : d • y = z := by
    rw [nsmul_eq_mul]
    dsimp [y]
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hd_dvd_zval, ZMod.natCast_zmod_val]
  have hmem_rep : ∀ w : ↥(K ⊔ AddSubgroup.zmultiples x),
      ∃ (k : K) (m : ℤ), (w : G) = k.1 + m • x := by
    intro w
    obtain ⟨k, hk, u, hu, hku⟩ := AddSubgroup.mem_sup.mp w.2
    obtain ⟨m, rfl⟩ := hu
    exact ⟨⟨k, hk⟩, m, hku.symm⟩
  have hwell : ∀ (k₁ k₂ : K) (m₁ m₂ : ℤ),
      k₁.1 + m₁ • x = k₂.1 + m₂ • x → φ k₁ + m₁ • y = φ k₂ + m₂ • y := by
    intro k₁ k₂ m₁ m₂ heq
    have hdiff : (m₁ - m₂) • x = k₂.1 - k₁.1 := by
      rw [sub_zsmul, ← sub_eq_add_neg]
      exact eq_sub_of_add_eq (by
        calc (m₁ • x - m₂ • x) + k₁.1 = (k₁.1 + m₁ • x) - m₂ • x := by abel
        _ = (k₂.1 + m₂ • x) - m₂ • x := by rw [heq]
        _ = k₂.1 := by abel)
    have hmem : (m₁ - m₂) • x ∈ K := hdiff ▸ K.sub_mem k₂.2 k₁.2
    obtain ⟨q, hq⟩ := (hd_dvd_iff (m₁ - m₂)).mp hmem
    have hkeq : k₂ - k₁ = q • (⟨d • x, hdx⟩ : K) := by
      apply Subtype.ext
      change k₂.1 - k₁.1 = q • (d • x)
      rw [← hdiff, hq, mul_comm, mul_zsmul, natCast_zsmul]
    have hφ : φ k₂ - φ k₁ = (m₁ - m₂) • y := by
      calc φ k₂ - φ k₁ = φ (k₂ - k₁) := (map_sub φ k₂ k₁).symm
      _ = φ (q • (⟨d • x, hdx⟩ : K)) := by rw [hkeq]
      _ = q • z := map_zsmul φ q _
      _ = q • ((d : ℤ) • y) := by rw [natCast_zsmul, hdy]
      _ = (q * d) • y := by rw [← mul_zsmul]
      _ = (m₁ - m₂) • y := by rw [mul_comm, ← hq]
    rw [sub_zsmul, ← sub_eq_add_neg] at hφ
    exact eq_of_sub_eq_zero (by
      calc (φ k₁ + m₁ • y) - (φ k₂ + m₂ • y) = (m₁ • y - m₂ • y) - (φ k₂ - φ k₁) := by abel
      _ = 0 := by rw [hφ, sub_self])
  let repK (w : ↥(K ⊔ AddSubgroup.zmultiples x)) : K := (hmem_rep w).choose
  let repM (w : ↥(K ⊔ AddSubgroup.zmultiples x)) : ℤ := (hmem_rep w).choose_spec.choose
  have hrep (w : ↥(K ⊔ AddSubgroup.zmultiples x)) :
      (w : G) = (repK w).1 + repM w • x := (hmem_rep w).choose_spec.choose_spec
  let ψ : ↥(K ⊔ AddSubgroup.zmultiples x) →+ ZMod N :=
    { toFun := fun w => φ (repK w) + repM w • y
      map_zero' := by
        have h0 : (repK 0).1 + repM 0 • x = (0 : K).1 + (0 : ℤ) • x := by
          rw [← hrep 0]; simp
        rw [hwell (repK 0) 0 (repM 0) 0 h0]
        simp
      map_add' := fun a b => by
        have hadd : (repK (a + b)).1 + repM (a + b) • x =
            (repK a + repK b).1 + (repM a + repM b) • x := by
          rw [← hrep (a + b), AddSubgroup.coe_add, hrep a, hrep b, AddSubgroup.coe_add, add_zsmul]
          abel
        rw [hwell (repK (a + b)) (repK a + repK b) (repM (a + b)) (repM a + repM b) hadd,
          map_add, add_zsmul]
        abel }
  refine ⟨ψ, fun k => ?_⟩
  have hk : (repK ⟨k.1, AddSubgroup.mem_sup_left k.2⟩).1 +
      repM ⟨k.1, AddSubgroup.mem_sup_left k.2⟩ • x = k.1 + (0 : ℤ) • x := by
    rw [← hrep]; simp
  change φ (repK ⟨k.1, AddSubgroup.mem_sup_left k.2⟩) +
      repM ⟨k.1, AddSubgroup.mem_sup_left k.2⟩ • y = φ k
  rw [hwell _ k _ 0 hk]
  simp

private lemma zmod_extend {N : ℕ} [NeZero N] {G : Type} [AddCommGroup G] [Finite G]
    (hG : ∀ x : G, N • x = 0) (K : AddSubgroup G) (φ : K →+ ZMod N) :
    ∃ ψ : G →+ ZMod N, ∀ k : K, ψ k.1 = φ k := by
  suffices ∀ n : ℕ, ∀ (K : AddSubgroup G) (φ : K →+ ZMod N),
      Nat.card G - Nat.card K ≤ n → ∃ ψ : G →+ ZMod N, ∀ k : K, ψ k.1 = φ k by
    exact this (Nat.card G - Nat.card K) K φ le_rfl
  intro n
  induction n with
  | zero =>
    intro K φ hle
    have hcard_le : Nat.card K ≤ Nat.card G :=
      Nat.card_le_card_of_injective K.subtype Subtype.val_injective
    have hcard_eq : Nat.card K = Nat.card G := by omega
    have hbij := bijective_of_injective_of_card_eq
      (Subtype.val_injective : Function.Injective K.subtype) hcard_eq
    have htop : K = ⊤ := by
      rw [eq_top_iff]
      intro x _
      obtain ⟨y, rfl⟩ := hbij.2 x
      exact y.2
    refine ⟨φ.comp { toFun := fun x => ⟨x, htop.symm ▸ trivial⟩, map_zero' := rfl, map_add' := fun _ _ => rfl }, fun k => rfl⟩
  | succ n ih =>
    intro K φ hle
    by_cases htop : K = ⊤
    · refine ⟨φ.comp { toFun := fun x => ⟨x, htop.symm ▸ trivial⟩, map_zero' := rfl, map_add' := fun _ _ => rfl }, fun k => rfl⟩
    · have hex : ∃ x : G, x ∉ K := by
        by_contra! hall
        apply htop
        rw [eq_top_iff]
        exact fun x _ => hall x
      obtain ⟨x, hx⟩ := hex
      obtain ⟨ψ₁, hψ₁⟩ := zmod_extend_one hG K φ x
      let K' : AddSubgroup G := K ⊔ AddSubgroup.zmultiples x
      have hlt : Nat.card K < Nat.card K' := by
        have hinj : Function.Injective (AddSubgroup.inclusion (le_sup_left : K ≤ K')) :=
          AddSubgroup.inclusion_injective le_sup_left
        refine lt_of_le_of_ne (Nat.card_le_card_of_injective _ hinj) ?_
        intro heq
        have hbij := bijective_of_injective_of_card_eq hinj heq
        have hxK' : x ∈ K' := AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples x)
        obtain ⟨k, hk⟩ := hbij.2 ⟨x, hxK'⟩
        have : k.1 = x := congrArg Subtype.val hk
        exact hx (this ▸ k.2)
      have hcard_K' : Nat.card K' ≤ Nat.card G :=
        Nat.card_le_card_of_injective K'.subtype Subtype.val_injective
      obtain ⟨ψ, hψ⟩ := ih K' ψ₁ (by omega)
      refine ⟨ψ, fun k => ?_⟩
      calc ψ k.1 = ψ₁ ⟨k.1, AddSubgroup.mem_sup_left k.2⟩ := hψ ⟨k.1, AddSubgroup.mem_sup_left k.2⟩
      _ = φ k := hψ₁ k

private lemma zmod_separate {N : ℕ} [NeZero N] {G : Type} [AddCommGroup G] [Finite G]
    (hG : ∀ x : G, N • x = 0) {x : G} (hx : x ≠ 0) :
    ∃ ψ : G →+ ZMod N, ψ x ≠ 0 := by
  classical
  have hNpos : 0 < N := NeZero.pos N
  have hex : ∃ d : ℕ, 0 < d ∧ d • x = 0 := ⟨N, hNpos, hG x⟩
  let d : ℕ := Nat.find hex
  have hd_pos : 0 < d := (Nat.find_spec hex).1
  have hdx : d • x = 0 := (Nat.find_spec hex).2
  have hd2 : 2 ≤ d := by
    by_contra hlt
    have hd1 : d = 1 := by omega
    rw [hd1, one_nsmul] at hdx
    exact hx hdx
  have hd_dvd_iff : ∀ m : ℤ, m • x = 0 ↔ (d : ℤ) ∣ m := by
    intro m
    constructor
    · intro hm
      let r : ℤ := m % (d : ℤ)
      have hr_nonneg : 0 ≤ r := Int.emod_nonneg m (by positivity)
      have hr_lt : r < d := Int.emod_lt_of_pos m (by positivity)
      have hrx : r.toNat • x = 0 := by
        have hsub : r = m - (m / d) * d := by
          have := Int.mul_ediv_add_emod m d; linarith
        have hr_eq : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr_nonneg
        rw [← natCast_zsmul, hr_eq, hsub, sub_zsmul, mul_zsmul, natCast_zsmul, hm, hdx, smul_zero, neg_zero, add_zero]
      have hr0 : r.toNat = 0 := by
        by_contra hne
        exact Nat.find_min hex (by omega) ⟨Nat.pos_of_ne_zero hne, hrx⟩
      exact Int.dvd_of_emod_eq_zero (by omega)
    · rintro ⟨q, rfl⟩
      rw [mul_comm, mul_zsmul, natCast_zsmul, hdx, smul_zero]
  have hd_dvd_N : d ∣ N :=
    Int.natCast_dvd_natCast.mp ((hd_dvd_iff N).mp (by rw [natCast_zsmul]; exact hG x))
  let y : ZMod N := ((N / d : ℕ) : ZMod N)
  have hdy : d • y = 0 := by
    rw [nsmul_eq_mul]
    dsimp [y]
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hd_dvd_N, ZMod.natCast_self]
  have hy_ne : y ≠ 0 := by
    intro h0
    have hNdvd : N ∣ N / d := (ZMod.natCast_eq_zero_iff _ _).mp h0
    have hqpos : 0 < N / d := Nat.div_pos (Nat.le_of_dvd hNpos hd_dvd_N) hd_pos
    have hle : N ≤ N / d := Nat.le_of_dvd hqpos hNdvd
    have hlt : N / d < N := Nat.div_lt_self hNpos (by omega)
    omega
  have hwell : ∀ m₁ m₂ : ℤ, m₁ • x = m₂ • x → m₁ • y = m₂ • y := by
    intro m₁ m₂ heq
    have h0 : (m₁ - m₂) • x = 0 := by rw [sub_zsmul, heq, add_neg_cancel]
    obtain ⟨q, hq⟩ := (hd_dvd_iff (m₁ - m₂)).mp h0
    have h0y : (m₁ - m₂) • y = 0 := by
      rw [hq, mul_comm, mul_zsmul, natCast_zsmul, hdy, smul_zero]
    rw [sub_zsmul, ← sub_eq_add_neg] at h0y
    exact sub_eq_zero.mp h0y
  let K := AddSubgroup.zmultiples x
  let repM (w : K) : ℤ := w.2.choose
  have hrep (w : K) : repM w • x = w.1 := w.2.choose_spec
  let φ : K →+ ZMod N :=
    { toFun := fun w => repM w • y
      map_zero' := by
        have h0 : repM 0 • x = (0 : ℤ) • x := by rw [hrep 0]; simp
        rw [hwell _ 0 h0, zero_zsmul]
      map_add' := fun a b => by
        have hadd : repM (a + b) • x = (repM a + repM b) • x := by
          rw [hrep (a + b), AddSubgroup.coe_add, add_zsmul, hrep a, hrep b]
        rw [hwell _ _ hadd, add_zsmul] }
  obtain ⟨ψ, hψ⟩ := zmod_extend hG K φ
  refine ⟨ψ, ?_⟩
  have hxK : x ∈ K := AddSubgroup.mem_zmultiples x
  rw [hψ ⟨x, hxK⟩]
  change repM ⟨x, hxK⟩ • y ≠ 0
  have h1 : repM ⟨x, hxK⟩ • x = (1 : ℤ) • x := by rw [hrep]; simp
  rw [hwell _ 1 h1, one_zsmul]
  exact hy_ne

private lemma card_addMonoidHom_zmod_cyclic {N : ℕ} [NeZero N] {G : Type} [AddCommGroup G] [Finite G]
    (hG : ∀ x : G, N • x = 0) (x : G) :
    Nat.card (↥(AddSubgroup.zmultiples x) →+ ZMod N) = Nat.card ↥(AddSubgroup.zmultiples x) := by
  classical
  have hNpos : 0 < N := NeZero.pos N
  have hex : ∃ d : ℕ, 0 < d ∧ d • x = 0 := ⟨N, hNpos, hG x⟩
  let d : ℕ := Nat.find hex
  have hd_pos : 0 < d := (Nat.find_spec hex).1
  have hdx : d • x = 0 := (Nat.find_spec hex).2
  have hd_dvd_iff : ∀ m : ℤ, m • x = 0 ↔ (d : ℤ) ∣ m := by
    intro m
    constructor
    · intro hm
      let r : ℤ := m % (d : ℤ)
      have hr_nonneg : 0 ≤ r := Int.emod_nonneg m (by positivity)
      have hr_lt : r < d := Int.emod_lt_of_pos m (by positivity)
      have hrx : r.toNat • x = 0 := by
        have hsub : r = m - (m / d) * d := by
          have := Int.mul_ediv_add_emod m d; linarith
        have hr_eq : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr_nonneg
        rw [← natCast_zsmul, hr_eq, hsub, sub_zsmul, mul_zsmul, natCast_zsmul, hm, hdx, smul_zero, neg_zero, add_zero]
      have hr0 : r.toNat = 0 := by
        by_contra hne
        exact Nat.find_min hex (by omega) ⟨Nat.pos_of_ne_zero hne, hrx⟩
      exact Int.dvd_of_emod_eq_zero (by omega)
    · rintro ⟨q, rfl⟩
      rw [mul_comm, mul_zsmul, natCast_zsmul, hdx, smul_zero]
  have hd_dvd_N : d ∣ N :=
    Int.natCast_dvd_natCast.mp ((hd_dvd_iff N).mp (by rw [natCast_zsmul]; exact hG x))
  let K := AddSubgroup.zmultiples x
  let repM (w : K) : ℤ := w.2.choose
  have hrep (w : K) : repM w • x = w.1 := w.2.choose_spec
  have hKcard : Nat.card K = d := by
    let e : Fin d ≃ K :=
      { toFun := fun i => ⟨i.1 • x, ⟨i.1, by simp⟩⟩
        invFun := fun w => ⟨(repM w % (d : ℤ)).toNat, by
          have h1 := Int.emod_nonneg (repM w) (by positivity : (d : ℤ) ≠ 0)
          have h2 := Int.emod_lt_of_pos (repM w) (by positivity : (0 : ℤ) < d)
          omega⟩
        left_inv := fun i => by
          apply Fin.ext
          dsimp
          set m := repM ⟨i.1 • x, ⟨i.1, by simp⟩⟩
          have hm : m • x = i.1 • x := hrep ⟨i.1 • x, ⟨i.1, by simp⟩⟩
          have h0 : (m - (i.1 : ℤ)) • x = 0 := by rw [sub_zsmul, hm, natCast_zsmul, add_neg_cancel]
          obtain ⟨q, hq⟩ := (hd_dvd_iff (m - i.1)).mp h0
          have hm_eq : m = (i.1 : ℤ) + (d : ℤ) * q := by linarith
          rw [hm_eq, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
          omega
        right_inv := fun w => by
          apply Subtype.ext
          dsimp
          set m := repM w
          have hm : m • x = w.1 := hrep w
          have h1 := Int.emod_nonneg m (by positivity : (d : ℤ) ≠ 0)
          have heq : ((m % (d : ℤ)).toNat : ℤ) = m % (d : ℤ) := Int.toNat_of_nonneg h1
          have hdiff : m = (d : ℤ) * (m / (d : ℤ)) + m % (d : ℤ) := (Int.mul_ediv_add_emod m d).symm
          rw [← natCast_zsmul, heq, ← hm]
          conv_rhs => rw [hdiff]
          rw [add_zsmul, mul_comm, mul_zsmul, natCast_zsmul, hdx, smul_zero, zero_add] }
    rw [← Nat.card_congr e, Nat.card_fin]
  have hmul_zero : ∀ k : ℕ, d • (((k * (N / d) : ℕ) : ZMod N)) = 0 := by
    intro k
    rw [nsmul_eq_mul, ← Nat.cast_mul]
    have hmul : d * (k * (N / d)) = N * k := by
      calc d * (k * (N / d)) = k * (d * (N / d)) := by ring
      _ = k * N := by rw [Nat.mul_div_cancel' hd_dvd_N]
      _ = N * k := by ring
    rw [hmul, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  have hHcard : Nat.card (K →+ ZMod N) = d := by
    let e : Fin d ≃ (K →+ ZMod N) :=
      { toFun := fun i =>
          let y : ZMod N := ((i.1 * (N / d) : ℕ) : ZMod N)
          have hdy : d • y = 0 := hmul_zero i.1
          have hwell : ∀ m₁ m₂ : ℤ, m₁ • x = m₂ • x → m₁ • y = m₂ • y := by
            intro m₁ m₂ heq
            obtain ⟨q, hq⟩ := (hd_dvd_iff (m₁ - m₂)).mp (by rw [sub_zsmul, heq, add_neg_cancel])
            have h0y : (m₁ - m₂) • y = 0 := by
              rw [hq, mul_comm, mul_zsmul, natCast_zsmul, hdy, smul_zero]
            rw [sub_zsmul, ← sub_eq_add_neg] at h0y
            exact sub_eq_zero.mp h0y
          { toFun := fun w => repM w • y
            map_zero' := by
              have h0 : repM 0 • x = (0 : ℤ) • x := by rw [hrep 0]; simp
              rw [hwell _ 0 h0, zero_zsmul]
            map_add' := fun a b => by
              have ha : repM (a + b) • x = (repM a + repM b) • x := by
                rw [hrep (a + b), AddSubgroup.coe_add, add_zsmul, hrep a, hrep b]
              rw [hwell _ _ ha, add_zsmul] }
        invFun := fun φ =>
          let z : ZMod N := φ ⟨x, AddSubgroup.mem_zmultiples x⟩
          have hqpos : 0 < N / d := Nat.div_pos (Nat.le_of_dvd hNpos hd_dvd_N) hd_pos
          ⟨z.val / (N / d), by
            have hzlt : z.val < N := ZMod.val_lt z
            have hNmul : N = (N / d) * d := (Nat.div_mul_cancel hd_dvd_N).symm
            rw [Nat.div_lt_iff_lt_mul hqpos]
            rw [mul_comm]
            exact hNmul ▸ hzlt⟩
        left_inv := fun i => by
          apply Fin.ext
          dsimp
          set m := repM ⟨x, AddSubgroup.mem_zmultiples x⟩
          have hm : m • x = (1 : ℤ) • x := by rw [hrep]; simp
          obtain ⟨q, hq⟩ := (hd_dvd_iff (m - 1)).mp (by rw [sub_zsmul, hm, add_neg_cancel])
          have hqpos : 0 < N / d := Nat.div_pos (Nat.le_of_dvd hNpos hd_dvd_N) hd_pos
          have hlt : i.1 * (N / d) < N := by
            have hNmul : d * (N / d) = N := Nat.mul_div_cancel' hd_dvd_N
            calc i.1 * (N / d) < d * (N / d) := Nat.mul_lt_mul_of_pos_right i.2 hqpos
            _ = N := hNmul
          have hy_eq : m • ((i.1 * (N / d) : ℕ) : ZMod N) = ((i.1 * (N / d) : ℕ) : ZMod N) := by
            have hm_eq : m = 1 + (d : ℤ) * q := by linarith
            rw [hm_eq, add_zsmul, one_zsmul, mul_comm (d : ℤ) q, mul_zsmul, natCast_zsmul,
              hmul_zero i.1, smul_zero, add_zero]
          rw [hy_eq, ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel i.1 hqpos]
        right_inv := fun φ => by
          ext w
          dsimp
          set z : ZMod N := φ ⟨x, AddSubgroup.mem_zmultiples x⟩
          have hdz : d • z = 0 := by
            rw [← map_nsmul]
            have : d • (⟨x, AddSubgroup.mem_zmultiples x⟩ : K) = 0 := Subtype.ext hdx
            rw [this, map_zero]
          have hq_dvd : (N / d) ∣ z.val := by
            have h0 : ((d * z.val : ℕ) : ZMod N) = 0 := by
              rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul]
              exact hdz
            obtain ⟨t, ht⟩ := (ZMod.natCast_eq_zero_iff _ _).mp h0
            have hmul : d * z.val = d * ((N / d) * t) := by
              calc d * z.val = N * t := ht
              _ = (d * (N / d)) * t := by rw [Nat.mul_div_cancel' hd_dvd_N]
              _ = d * ((N / d) * t) := by ring
            exact ⟨t, Nat.eq_of_mul_eq_mul_left hd_pos hmul⟩
          have hz_eq : (((z.val / (N / d) * (N / d) : ℕ) : ZMod N)) = z := by
            rw [Nat.div_mul_cancel hq_dvd, ZMod.natCast_zmod_val]
          rw [hz_eq]
          have hw_eq : w = repM w • (⟨x, AddSubgroup.mem_zmultiples x⟩ : K) :=
            Subtype.ext (hrep w).symm
          conv_rhs => rw [hw_eq, map_zsmul] }
    rw [← Nat.card_congr e, Nat.card_fin]
  rw [hKcard, hHcard]

private lemma card_addMonoidHom_zmod {N : ℕ} [NeZero N] :
    ∀ n : ℕ, ∀ (G : Type) [AddCommGroup G] [Finite G],
      (∀ x : G, N • x = 0) → Nat.card G ≤ n →
      Nat.card (G →+ ZMod N) = Nat.card G := by
  intro n
  induction n with
  | zero =>
    intro G _ _ _ hle
    have hpos : 0 < Nat.card G := Nat.card_pos
    omega
  | succ n ih =>
    intro G _ _ hG hle
    by_cases hsub : Subsingleton G
    · have h1 : Nat.card G = 1 := Nat.card_unique
      have : Subsingleton (G →+ ZMod N) :=
        ⟨fun f g => by ext x; rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
      rw [h1, Nat.card_unique]
    · have : Nontrivial G := not_subsingleton_iff_nontrivial.mp hsub
      obtain ⟨x, hx⟩ := exists_ne (0 : G)
      let K : AddSubgroup G := AddSubgroup.zmultiples x
      have hK2 : 2 ≤ Nat.card K := by
        have : Nontrivial K :=
          ⟨⟨⟨x, AddSubgroup.mem_zmultiples x⟩, 0, fun h => hx (congrArg Subtype.val h)⟩⟩
        exact Finite.one_lt_card_iff_nontrivial.mpr inferInstance
      let q : G →+ G ⧸ K := QuotientAddGroup.mk' K
      have : Finite (G ⧸ K) := Finite.of_surjective _ (QuotientAddGroup.mk'_surjective K)
      have hQ_ann : ∀ y : G ⧸ K, N • y = 0 := by
        intro y
        obtain ⟨g, rfl⟩ := QuotientAddGroup.mk'_surjective K y
        rw [← map_nsmul, hG g, map_zero]
      have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup K
      have hQlt : Nat.card (G ⧸ K) < Nat.card G := by
        have hpos : 0 < Nat.card (G ⧸ K) := Nat.card_pos
        nlinarith
      have hQcard : Nat.card ((G ⧸ K) →+ ZMod N) = Nat.card (G ⧸ K) :=
        ih (G ⧸ K) hQ_ann (by omega)
      have hKcard : Nat.card (K →+ ZMod N) = Nat.card K := card_addMonoidHom_zmod_cyclic hG x
      let res : (G →+ ZMod N) →+ (K →+ ZMod N) :=
        { toFun := fun ψ => ψ.comp K.subtype
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      have hres_surj : Function.Surjective res := fun φ => by
        obtain ⟨ψ, hψ⟩ := zmod_extend hG K φ
        exact ⟨ψ, by ext k; exact hψ k⟩
      let pull : ((G ⧸ K) →+ ZMod N) →+ (G →+ ZMod N) :=
        { toFun := fun θ => θ.comp q
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      have hpull_inj : Function.Injective pull := by
        intro θ₁ θ₂ heq
        ext g
        exact congrArg (fun f : G →+ ZMod N => f g) heq
      have hker_eq : res.ker = pull.range := by
        ext ψ
        constructor
        · intro hψ
          have hvan : ∀ g ∈ K, ψ g = 0 := fun g hg =>
            congrArg (fun f : K →+ ZMod N => f ⟨g, hg⟩) hψ
          refine ⟨QuotientAddGroup.lift K ψ hvan, ?_⟩
          ext g
          rfl
        · rintro ⟨θ, rfl⟩
          ext ⟨g, hg⟩
          change θ (QuotientAddGroup.mk' K g) = 0
          have : QuotientAddGroup.mk' K g = 0 := (QuotientAddGroup.eq_zero_iff g).mpr hg
          rw [this, map_zero]
      have h1 : Nat.card res.ker = Nat.card ((G ⧸ K) →+ ZMod N) := by
        rw [hker_eq]
        let e : ((G ⧸ K) →+ ZMod N) ≃ pull.range := Equiv.ofBijective
          (fun θ => ⟨pull θ, ⟨θ, rfl⟩⟩)
          ⟨fun a b h => hpull_inj (congrArg Subtype.val h), fun ⟨_, θ, hθ⟩ => ⟨θ, Subtype.ext hθ⟩⟩
        exact (Nat.card_congr e).symm
      have h2 : Nat.card ((G →+ ZMod N) ⧸ res.ker) = Nat.card (K →+ ZMod N) :=
        Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective res hres_surj).toEquiv
      have hlag2 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup res.ker
      rw [hlag2, h1, h2, hQcard, hKcard, mul_comm, ← hlag]

/-- Wrapper for Pontryagin dual sending left B-modules to left Bᵐᵒᵖ-modules. -/
private structure Dual (B : Type) (N : ℕ) (M : Type) [AddCommGroup M] where
  toFun : M →+ ZMod N

/-- Wrapper for Pontryagin dual sending left Bᵐᵒᵖ-modules to left B-modules. -/
private structure DualOp (B : Type) (N : ℕ) (M : Type) [AddCommGroup M] where
  toFun : M →+ ZMod N

private def dualEquivHom (B : Type) (N : ℕ) (M : Type) [AddCommGroup M] :
    Dual B N M ≃ (M →+ ZMod N) where
  toFun := Dual.toFun
  invFun := Dual.mk
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private def dualOpEquivHom (B : Type) (N : ℕ) (M : Type) [AddCommGroup M] :
    DualOp B N M ≃ (M →+ ZMod N) where
  toFun := DualOp.toFun
  invFun := DualOp.mk
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private instance instAddCommGroupDual (B : Type) (N : ℕ) (M : Type) [AddCommGroup M] :
    AddCommGroup (Dual B N M) :=
  (dualEquivHom B N M).addCommGroup

private instance instAddCommGroupDualOp (B : Type) (N : ℕ) (M : Type) [AddCommGroup M] :
    AddCommGroup (DualOp B N M) :=
  (dualOpEquivHom B N M).addCommGroup

private instance instFiniteDual (B : Type) (N : ℕ) [NeZero N] (M : Type) [AddCommGroup M] [Finite M] :
    Finite (Dual B N M) := by
  have : Finite (M →+ ZMod N) := finite_addMonoidHom
  exact Finite.of_equiv (M →+ ZMod N) (dualEquivHom B N M).symm

private instance instFiniteDualOp (B : Type) (N : ℕ) [NeZero N] (M : Type) [AddCommGroup M] [Finite M] :
    Finite (DualOp B N M) := by
  have : Finite (M →+ ZMod N) := finite_addMonoidHom
  exact Finite.of_equiv (M →+ ZMod N) (dualOpEquivHom B N M).symm

private instance instModuleDual (B : Type) [Ring B] (N : ℕ) (M : Type) [AddCommGroup M] [Module B M] :
    Module Bᵐᵒᵖ (Dual B N M) where
  smul b φ := ⟨{
    toFun := fun x => φ.toFun (MulOpposite.unop b • x)
    map_zero' := by rw [smul_zero, map_zero]
    map_add' := fun x y => by rw [smul_add, map_add] }⟩
  one_smul φ := by
    apply (dualEquivHom B N M).injective
    ext x
    change φ.toFun ((1 : B) • x) = φ.toFun x
    rw [one_smul]
  mul_smul a b φ := by
    apply (dualEquivHom B N M).injective
    ext x
    change φ.toFun ((MulOpposite.unop b * MulOpposite.unop a) • x) =
      φ.toFun (MulOpposite.unop b • (MulOpposite.unop a • x))
    rw [mul_smul]
  smul_zero a := by
    apply (dualEquivHom B N M).injective
    ext x
    change (0 : M →+ ZMod N) (MulOpposite.unop a • x) = 0
    rfl
  smul_add a φ ψ := by
    apply (dualEquivHom B N M).injective
    ext x
    change (φ.toFun + ψ.toFun) (MulOpposite.unop a • x) =
      φ.toFun (MulOpposite.unop a • x) + ψ.toFun (MulOpposite.unop a • x)
    rfl
  add_smul a b φ := by
    apply (dualEquivHom B N M).injective
    ext x
    change φ.toFun ((MulOpposite.unop a + MulOpposite.unop b) • x) =
      φ.toFun (MulOpposite.unop a • x) + φ.toFun (MulOpposite.unop b • x)
    rw [add_smul, map_add]
  zero_smul φ := by
    apply (dualEquivHom B N M).injective
    ext x
    change φ.toFun ((0 : B) • x) = 0
    rw [zero_smul, map_zero]

private instance instModuleDualOp (B : Type) [Ring B] (N : ℕ) (M : Type)
    [AddCommGroup M] [Module Bᵐᵒᵖ M] :
    Module B (DualOp B N M) where
  smul b φ := ⟨{
    toFun := fun x => φ.toFun (MulOpposite.op b • x)
    map_zero' := by rw [smul_zero, map_zero]
    map_add' := fun x y => by rw [smul_add, map_add] }⟩
  one_smul φ := by
    apply (dualOpEquivHom B N M).injective
    ext x
    change φ.toFun ((1 : Bᵐᵒᵖ) • x) = φ.toFun x
    rw [one_smul]
  mul_smul a b φ := by
    apply (dualOpEquivHom B N M).injective
    ext x
    change φ.toFun ((MulOpposite.op b * MulOpposite.op a) • x) =
      φ.toFun (MulOpposite.op b • (MulOpposite.op a • x))
    rw [mul_smul]
  smul_zero a := by
    apply (dualOpEquivHom B N M).injective
    ext x
    change (0 : M →+ ZMod N) (MulOpposite.op a • x) = 0
    rfl
  smul_add a φ ψ := by
    apply (dualOpEquivHom B N M).injective
    ext x
    change (φ.toFun + ψ.toFun) (MulOpposite.op a • x) =
      φ.toFun (MulOpposite.op a • x) + ψ.toFun (MulOpposite.op a • x)
    rfl
  add_smul a b φ := by
    apply (dualOpEquivHom B N M).injective
    ext x
    change φ.toFun ((MulOpposite.op a + MulOpposite.op b) • x) =
      φ.toFun (MulOpposite.op a • x) + φ.toFun (MulOpposite.op b • x)
    rw [add_smul, map_add]
  zero_smul φ := by
    apply (dualOpEquivHom B N M).injective
    ext x
    change φ.toFun ((0 : Bᵐᵒᵖ) • x) = 0
    rw [zero_smul, map_zero]

private def dualMap {B : Type} [Ring B] {N : ℕ} {M P : Type}
    [AddCommGroup M] [Module B M] [AddCommGroup P] [Module B P]
    (f : M →ₗ[B] P) : Dual B N P →ₗ[Bᵐᵒᵖ] Dual B N M where
  toFun φ := ⟨φ.toFun.comp f.toAddMonoidHom⟩
  map_add' _ _ := by
    apply (dualEquivHom B N M).injective
    ext x; rfl
  map_smul' b φ := by
    apply (dualEquivHom B N M).injective
    ext x
    change φ.toFun (MulOpposite.unop b • f x) = φ.toFun (f (MulOpposite.unop b • x))
    rw [f.map_smul]

private def dualOpMap {B : Type} [Ring B] {N : ℕ} {M P : Type}
    [AddCommGroup M] [Module Bᵐᵒᵖ M] [AddCommGroup P] [Module Bᵐᵒᵖ P]
    (f : M →ₗ[Bᵐᵒᵖ] P) : DualOp B N P →ₗ[B] DualOp B N M where
  toFun φ := ⟨φ.toFun.comp f.toAddMonoidHom⟩
  map_add' _ _ := by
    apply (dualOpEquivHom B N M).injective
    ext x; rfl
  map_smul' b φ := by
    apply (dualOpEquivHom B N M).injective
    ext x
    change φ.toFun (MulOpposite.op b • f x) = φ.toFun (f (MulOpposite.op b • x))
    rw [f.map_smul]

private lemma card_dual {B : Type} [Ring B] [Finite B] {N : ℕ} [NeZero N]
    (hBN : N = Nat.card B) (M : Type) [AddCommGroup M] [Module B M] [Finite M] :
    Nat.card (Dual B N M) = Nat.card M := by
  rw [Nat.card_congr (dualEquivHom B N M)]
  refine card_addMonoidHom_zmod (Nat.card M) M (fun x => ?_) le_rfl
  rw [hBN]
  exact module_ring_card_nsmul_eq_zero x

private lemma card_dualOp {B : Type} [Ring B] [Finite B] {N : ℕ} [NeZero N]
    (hBN : N = Nat.card B) (M : Type) [AddCommGroup M] [Module Bᵐᵒᵖ M] [Finite M] :
    Nat.card (DualOp B N M) = Nat.card M := by
  have : Finite Bᵐᵒᵖ := finite_mulOpposite
  rw [Nat.card_congr (dualOpEquivHom B N M)]
  refine card_addMonoidHom_zmod (Nat.card M) M (fun x => ?_) le_rfl
  have hcard : Nat.card Bᵐᵒᵖ = Nat.card B := Nat.card_congr MulOpposite.opEquiv.symm
  rw [hBN, ← hcard]
  exact module_ring_card_nsmul_eq_zero (B := Bᵐᵒᵖ) x

private noncomputable def evalDualEquiv {B : Type} [Ring B] [Finite B] {N : ℕ} [NeZero N]
    (hBN : N = Nat.card B) (M : Type) [AddCommGroup M] [Module B M] [Finite M] :
    M ≃ₗ[B] DualOp B N (Dual B N M) := by
  let ev : M →ₗ[B] DualOp B N (Dual B N M) :=
    { toFun := fun x => ⟨{
        toFun := fun φ => φ.toFun x
        map_zero' := rfl
        map_add' := fun _ _ => rfl }⟩
      map_add' := fun x y => by
        apply (dualOpEquivHom B N _).injective
        ext φ
        exact map_add φ.toFun x y
      map_smul' := fun _ _ => by
        apply (dualOpEquivHom B N _).injective
        ext φ
        rfl }
  have hinj : Function.Injective ev := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hne
    have hann : ∀ y : M, N • y = 0 := fun y => hBN ▸ module_ring_card_nsmul_eq_zero y
    obtain ⟨ψ, hψ⟩ := zmod_separate hann hne
    have h0 : (ev x).toFun ⟨ψ⟩ = 0 := by rw [hx]; rfl
    exact hψ h0
  have hcard : Nat.card M = Nat.card (DualOp B N (Dual B N M)) := by
    rw [card_dualOp hBN, card_dual hBN]
  exact LinearEquiv.ofBijective ev (bijective_of_injective_of_card_eq hinj hcard)

private noncomputable def evalDualOpEquiv {B : Type} [Ring B] [Finite B] {N : ℕ} [NeZero N]
    (hBN : N = Nat.card B) (M : Type) [AddCommGroup M] [Module Bᵐᵒᵖ M] [Finite M] :
    M ≃ₗ[Bᵐᵒᵖ] Dual B N (DualOp B N M) := by
  have : Finite Bᵐᵒᵖ := finite_mulOpposite
  let ev : M →ₗ[Bᵐᵒᵖ] Dual B N (DualOp B N M) :=
    { toFun := fun x => ⟨{
        toFun := fun φ => φ.toFun x
        map_zero' := rfl
        map_add' := fun _ _ => rfl }⟩
      map_add' := fun x y => by
        apply (dualEquivHom B N _).injective
        ext φ
        exact map_add φ.toFun x y
      map_smul' := fun _ _ => by
        apply (dualEquivHom B N _).injective
        ext φ
        rfl }
  have hinj : Function.Injective ev := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hne
    have hcardB : Nat.card Bᵐᵒᵖ = Nat.card B := Nat.card_congr MulOpposite.opEquiv.symm
    have hann : ∀ y : M, N • y = 0 := fun y =>
      hBN ▸ hcardB ▸ module_ring_card_nsmul_eq_zero (B := Bᵐᵒᵖ) y
    obtain ⟨ψ, hψ⟩ := zmod_separate hann hne
    have h0 : (ev x).toFun ⟨ψ⟩ = 0 := by rw [hx]; rfl
    exact hψ h0
  have hcard : Nat.card M = Nat.card (Dual B N (DualOp B N M)) := by
    rw [card_dual hBN, card_dualOp hBN]
  exact LinearEquiv.ofBijective ev (bijective_of_injective_of_card_eq hinj hcard)

private lemma dualMap_exact {B : Type} [Ring B] [Finite B] {N : ℕ} [NeZero N]
    (hBN : N = Nat.card B) {M P Q : Type}
    [AddCommGroup M] [Module B M] [Finite M]
    [AddCommGroup P] [Module B P] [Finite P]
    [AddCommGroup Q] [Module B Q] [Finite Q]
    (f : M →ₗ[B] P) (g : P →ₗ[B] Q)
    (hf : Function.Injective f) (hg : Function.Surjective g) (H : Function.Exact f g) :
    Function.Injective (dualMap (N := N) g) ∧
    Function.Surjective (dualMap (N := N) f) ∧
    Function.Exact (dualMap (N := N) g) (dualMap (N := N) f) := by
  refine ⟨?_, ?_, ?_⟩
  · intro φ₁ φ₂ heq
    apply (dualEquivHom B N Q).injective
    ext q
    obtain ⟨p, rfl⟩ := hg q
    exact congrArg (fun ψ : Dual B N P => ψ.toFun p) heq
  · intro φ
    let K : AddSubgroup P := (LinearMap.range f).toAddSubgroup
    let φ' : K →+ ZMod N :=
      { toFun := fun y => φ.toFun (Classical.choose y.2)
        map_zero' := by
          have h0 : f (Classical.choose (0 : K).2) = 0 := Classical.choose_spec (0 : K).2
          have : Classical.choose (0 : K).2 = 0 := hf (by rw [h0, map_zero])
          rw [this, map_zero]
        map_add' := fun a b => by
          have hab : f (Classical.choose (a + b).2) =
              f (Classical.choose a.2 + Classical.choose b.2) := by
            rw [map_add, Classical.choose_spec (a + b).2, Classical.choose_spec a.2,
              Classical.choose_spec b.2]
            rfl
          rw [hf hab, map_add] }
    have hann : ∀ p : P, N • p = 0 := fun p => hBN ▸ module_ring_card_nsmul_eq_zero p
    obtain ⟨ψ, hψ⟩ := zmod_extend hann K φ'
    refine ⟨⟨ψ⟩, ?_⟩
    apply (dualEquivHom B N M).injective
    ext m
    have hm : f m ∈ K := ⟨m, rfl⟩
    change ψ (f m) = φ.toFun m
    rw [hψ ⟨f m, hm⟩]
    change φ.toFun (Classical.choose hm) = φ.toFun m
    have hch : Classical.choose hm = m := hf (Classical.choose_spec hm)
    rw [hch]
  · rw [LinearMap.exact_iff]
    ext φ
    constructor
    · intro hker
      have hvan : ∀ p ∈ LinearMap.ker g, φ.toFun p = 0 := by
        intro p hp
        have hmem : p ∈ LinearMap.range f := (LinearMap.exact_iff.mp H).symm ▸ hp
        obtain ⟨m, rfl⟩ := hmem
        exact congrArg (fun ψ : Dual B N M => ψ.toFun m) hker
      let θ : Q →+ ZMod N :=
        { toFun := fun q => φ.toFun (Classical.choose (hg q))
          map_zero' := by
            have h0 : Classical.choose (hg 0) ∈ LinearMap.ker g := Classical.choose_spec (hg 0)
            exact hvan _ h0
          map_add' := fun q₁ q₂ => by
            have hdiff : Classical.choose (hg (q₁ + q₂)) -
                (Classical.choose (hg q₁) + Classical.choose (hg q₂)) ∈ LinearMap.ker g := by
              rw [LinearMap.mem_ker, map_sub, map_add, Classical.choose_spec (hg (q₁ + q₂)),
                Classical.choose_spec (hg q₁), Classical.choose_spec (hg q₂), sub_self]
            have h0 := hvan _ hdiff
            rw [map_sub, map_add] at h0
            exact sub_eq_zero.mp h0 }
      refine ⟨⟨θ⟩, ?_⟩
      apply (dualEquivHom B N P).injective
      ext p
      have hdiff : Classical.choose (hg (g p)) - p ∈ LinearMap.ker g := by
        rw [LinearMap.mem_ker, map_sub, Classical.choose_spec (hg (g p)), sub_self]
      have h0 := hvan _ hdiff
      rw [map_sub] at h0
      exact sub_eq_zero.mp h0
    · rintro ⟨θ, rfl⟩
      rw [LinearMap.mem_ker]
      apply (dualEquivHom B N M).injective
      ext m
      change θ.toFun (g (f m)) = 0
      rw [H.apply_apply_eq_zero m, map_zero]

private lemma dualOpMap_exact {B : Type} [Ring B] [Finite B] {N : ℕ} [NeZero N]
    (hBN : N = Nat.card B) {M P Q : Type}
    [AddCommGroup M] [Module Bᵐᵒᵖ M] [Finite M]
    [AddCommGroup P] [Module Bᵐᵒᵖ P] [Finite P]
    [AddCommGroup Q] [Module Bᵐᵒᵖ Q] [Finite Q]
    (f : M →ₗ[Bᵐᵒᵖ] P) (g : P →ₗ[Bᵐᵒᵖ] Q)
    (hf : Function.Injective f) (hg : Function.Surjective g) (H : Function.Exact f g) :
    Function.Injective (dualOpMap (N := N) g) ∧
    Function.Surjective (dualOpMap (N := N) f) ∧
    Function.Exact (dualOpMap (N := N) g) (dualOpMap (N := N) f) := by
  have : Finite Bᵐᵒᵖ := finite_mulOpposite
  refine ⟨?_, ?_, ?_⟩
  · intro φ₁ φ₂ heq
    apply (dualOpEquivHom B N Q).injective
    ext q
    obtain ⟨p, rfl⟩ := hg q
    exact congrArg (fun ψ : DualOp B N P => ψ.toFun p) heq
  · intro φ
    let K : AddSubgroup P := (LinearMap.range f).toAddSubgroup
    let φ' : K →+ ZMod N :=
      { toFun := fun y => φ.toFun (Classical.choose y.2)
        map_zero' := by
          have h0 : f (Classical.choose (0 : K).2) = 0 := Classical.choose_spec (0 : K).2
          have : Classical.choose (0 : K).2 = 0 := hf (by rw [h0, map_zero])
          rw [this, map_zero]
        map_add' := fun a b => by
          have hab : f (Classical.choose (a + b).2) =
              f (Classical.choose a.2 + Classical.choose b.2) := by
            rw [map_add, Classical.choose_spec (a + b).2, Classical.choose_spec a.2,
              Classical.choose_spec b.2]
            rfl
          rw [hf hab, map_add] }
    have hcardB : Nat.card Bᵐᵒᵖ = Nat.card B := Nat.card_congr MulOpposite.opEquiv.symm
    have hann : ∀ p : P, N • p = 0 := fun p =>
      hBN ▸ hcardB ▸ module_ring_card_nsmul_eq_zero (B := Bᵐᵒᵖ) p
    obtain ⟨ψ, hψ⟩ := zmod_extend hann K φ'
    refine ⟨⟨ψ⟩, ?_⟩
    apply (dualOpEquivHom B N M).injective
    ext m
    have hm : f m ∈ K := ⟨m, rfl⟩
    change ψ (f m) = φ.toFun m
    rw [hψ ⟨f m, hm⟩]
    change φ.toFun (Classical.choose hm) = φ.toFun m
    have hch : Classical.choose hm = m := hf (Classical.choose_spec hm)
    rw [hch]
  · rw [LinearMap.exact_iff]
    ext φ
    constructor
    · intro hker
      have hvan : ∀ p ∈ LinearMap.ker g, φ.toFun p = 0 := by
        intro p hp
        have hmem : p ∈ LinearMap.range f := (LinearMap.exact_iff.mp H).symm ▸ hp
        obtain ⟨m, rfl⟩ := hmem
        exact congrArg (fun ψ : DualOp B N M => ψ.toFun m) hker
      let θ : Q →+ ZMod N :=
        { toFun := fun q => φ.toFun (Classical.choose (hg q))
          map_zero' := by
            have h0 : Classical.choose (hg 0) ∈ LinearMap.ker g := Classical.choose_spec (hg 0)
            exact hvan _ h0
          map_add' := fun q₁ q₂ => by
            have hdiff : Classical.choose (hg (q₁ + q₂)) -
                (Classical.choose (hg q₁) + Classical.choose (hg q₂)) ∈ LinearMap.ker g := by
              rw [LinearMap.mem_ker, map_sub, map_add, Classical.choose_spec (hg (q₁ + q₂)),
                Classical.choose_spec (hg q₁), Classical.choose_spec (hg q₂), sub_self]
            have h0 := hvan _ hdiff
            rw [map_sub, map_add] at h0
            exact sub_eq_zero.mp h0 }
      refine ⟨⟨θ⟩, ?_⟩
      apply (dualOpEquivHom B N P).injective
      ext p
      have hdiff : Classical.choose (hg (g p)) - p ∈ LinearMap.ker g := by
        rw [LinearMap.mem_ker, map_sub, Classical.choose_spec (hg (g p)), sub_self]
      have h0 := hvan _ hdiff
      rw [map_sub] at h0
      exact sub_eq_zero.mp h0
    · rintro ⟨θ, rfl⟩
      rw [LinearMap.mem_ker]
      apply (dualOpEquivHom B N M).injective
      ext m
      change θ.toFun (g (f m)) = 0
      rw [H.apply_apply_eq_zero m, map_zero]

private lemma mlen_le_mlen_dual {B : Type} [Ring B] [Finite B] {N : ℕ} [NeZero N]
    (hBN : N = Nat.card B) :
    ∀ n : ℕ, ∀ (M : Type) [AddCommGroup M] [Module B M] [Finite M],
      mlen B M = n → n ≤ mlen Bᵐᵒᵖ (Dual B N M) := by
  intro n
  induction n with
  | zero => intro M _ _ _ _; exact Nat.zero_le _
  | succ n ih =>
    intro M _ _ _ hsn
    have : Nontrivial M := (mlen_pos_iff M).mp (by rw [hsn]; exact Nat.succ_pos n)
    obtain ⟨S, hS⟩ := exists_simple_submodule (B := B) (M := M)
    have : Finite (M ⧸ S) := finite_quotient S
    have hSlen : mlen B S = 1 := (mlen_eq_one_iff S).mpr hS
    have hadd := mlen_eq_add_of_exact S.subtype S.mkQ (Submodule.subtype_injective S)
      (Submodule.mkQ_surjective S) (LinearMap.exact_subtype_mkQ S)
    have hQlen : mlen B (M ⧸ S) = n := by omega
    have hQle := ih (M ⧸ S) hQlen
    obtain ⟨hinj, hsurj, hex⟩ := dualMap_exact hBN S.subtype S.mkQ
      (Submodule.subtype_injective S) (Submodule.mkQ_surjective S) (LinearMap.exact_subtype_mkQ S)
    have hDadd := mlen_eq_add_of_exact (B := Bᵐᵒᵖ) (dualMap S.mkQ) (dualMap S.subtype) hinj hsurj hex
    have : IsSimpleModule B S := hS
    have : Nontrivial S := IsSimpleModule.nontrivial B S
    have hDS_card : 1 < Nat.card (Dual B N S) := by
      rw [card_dual hBN]
      exact Finite.one_lt_card_iff_nontrivial.mpr inferInstance
    have : Nontrivial (Dual B N S) := Finite.one_lt_card_iff_nontrivial.mp hDS_card
    have hDS_pos : 0 < mlen Bᵐᵒᵖ (Dual B N S) := (mlen_pos_iff _).mpr inferInstance
    omega

private lemma mlen_le_mlen_dualOp {B : Type} [Ring B] [Finite B] {N : ℕ} [NeZero N]
    (hBN : N = Nat.card B) :
    ∀ n : ℕ, ∀ (M : Type) [AddCommGroup M] [Module Bᵐᵒᵖ M] [Finite M],
      mlen Bᵐᵒᵖ M = n → n ≤ mlen B (DualOp B N M) := by
  intro n
  induction n with
  | zero => intro M _ _ _ _; exact Nat.zero_le _
  | succ n ih =>
    intro M _ _ _ hsn
    have : Nontrivial M := (mlen_pos_iff M).mp (by rw [hsn]; exact Nat.succ_pos n)
    obtain ⟨S, hS⟩ := exists_simple_submodule (B := Bᵐᵒᵖ) (M := M)
    have : Finite (M ⧸ S) := finite_quotient S
    have hSlen : mlen Bᵐᵒᵖ S = 1 := (mlen_eq_one_iff S).mpr hS
    have hadd := mlen_eq_add_of_exact S.subtype S.mkQ (Submodule.subtype_injective S)
      (Submodule.mkQ_surjective S) (LinearMap.exact_subtype_mkQ S)
    have hQlen : mlen Bᵐᵒᵖ (M ⧸ S) = n := by omega
    have hQle := ih (M ⧸ S) hQlen
    obtain ⟨hinj, hsurj, hex⟩ := dualOpMap_exact hBN S.subtype S.mkQ
      (Submodule.subtype_injective S) (Submodule.mkQ_surjective S) (LinearMap.exact_subtype_mkQ S)
    have hDadd := mlen_eq_add_of_exact (B := B) (dualOpMap S.mkQ) (dualOpMap S.subtype) hinj hsurj hex
    have : IsSimpleModule Bᵐᵒᵖ S := hS
    have : Nontrivial S := IsSimpleModule.nontrivial Bᵐᵒᵖ S
    have hDS_card : 1 < Nat.card (DualOp B N S) := by
      rw [card_dualOp hBN]
      exact Finite.one_lt_card_iff_nontrivial.mpr inferInstance
    have : Nontrivial (DualOp B N S) := Finite.one_lt_card_iff_nontrivial.mp hDS_card
    have hDS_pos : 0 < mlen B (DualOp B N S) := (mlen_pos_iff _).mpr inferInstance
    omega

private lemma mlen_dual {B : Type} [Ring B] [Finite B] {N : ℕ} [NeZero N]
    (hBN : N = Nat.card B) (M : Type) [AddCommGroup M] [Module B M] [Finite M] :
    mlen Bᵐᵒᵖ (Dual B N M) = mlen B M := by
  apply le_antisymm
  · have h1 := mlen_le_mlen_dualOp hBN (mlen Bᵐᵒᵖ (Dual B N M)) (Dual B N M) rfl
    have h2 := mlen_eq_of_equiv (evalDualEquiv hBN M)
    omega
  · exact mlen_le_mlen_dual hBN (mlen B M) M rfl

private lemma mlen_dualOp {B : Type} [Ring B] [Finite B] {N : ℕ} [NeZero N]
    (hBN : N = Nat.card B) (M : Type) [AddCommGroup M] [Module Bᵐᵒᵖ M] [Finite M] :
    mlen B (DualOp B N M) = mlen Bᵐᵒᵖ M := by
  apply le_antisymm
  · have h1 := mlen_le_mlen_dual hBN (mlen B (DualOp B N M)) (DualOp B N M) rfl
    have h2 := mlen_eq_of_equiv (evalDualOpEquiv hBN M)
    omega
  · exact mlen_le_mlen_dualOp hBN (mlen Bᵐᵒᵖ M) M rfl

private lemma isIndec_dual {B : Type} [Ring B] [Finite B] {N : ℕ} [NeZero N]
    (hBN : N = Nat.card B) {M : Type} [AddCommGroup M] [Module B M] [Finite M]
    (hM : IsIndec B M) : IsIndec Bᵐᵒᵖ (Dual B N M) := by
  have : Finite Bᵐᵒᵖ := finite_mulOpposite
  have : Nontrivial M := hM.1
  have hcard : 1 < Nat.card (Dual B N M) := by
    rw [card_dual hBN]
    exact Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  have : Nontrivial (Dual B N M) := Finite.one_lt_card_iff_nontrivial.mp hcard
  refine isIndec_of_isLocalEnd ?_
  have hloc := isLocalEnd_of_isIndec hM
  intro f g hfg
  let ev := evalDualEquiv hBN M
  let f' : M →ₗ[B] M := ev.symm.toLinearMap.comp ((dualOpMap f).comp ev.toLinearMap)
  let g' : M →ₗ[B] M := ev.symm.toLinearMap.comp ((dualOpMap g).comp ev.toLinearMap)
  have hbij : Function.Bijective (f + g) := end_bijective_of_injective (f + g) hfg
  have hsum : f' + g' = ev.symm.toLinearMap.comp ((dualOpMap (f + g)).comp ev.toLinearMap) := by
    ext x
    apply ev.injective
    simp only [f', g', LinearMap.add_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      map_add, LinearEquiv.apply_symm_apply]
    apply (dualOpEquivHom B N _).injective
    ext φ; rfl
  have hfg' : Function.Injective (f' + g') := by
    rw [hsum]
    have hdinj : Function.Injective (dualOpMap (N := N) (f + g)) := by
      intro α β heq
      apply (dualOpEquivHom B N _).injective
      ext φ
      obtain ⟨ψ, rfl⟩ := hbij.2 φ
      exact congrArg (fun γ : DualOp B N (Dual B N M) => γ.toFun ψ) heq
    exact ev.symm.injective.comp (hdinj.comp ev.injective)
  rcases hloc f' g' hfg' with hf' | hg'
  · left
    have hf'_bij := end_bijective_of_injective f' hf'
    have hdf_surj : Function.Surjective (dualOpMap (N := N) f) := by
      intro α
      obtain ⟨x, hx⟩ := hf'_bij.2 (ev.symm α)
      refine ⟨ev x, ?_⟩
      have := congrArg ev hx
      simpa [f'] using this
    intro φ₁ φ₂ heq
    by_contra hne
    have hdiff : φ₁ - φ₂ ≠ 0 := sub_ne_zero.mpr hne
    have hcardB : Nat.card Bᵐᵒᵖ = Nat.card B := Nat.card_congr MulOpposite.opEquiv.symm
    have hann : ∀ φ : Dual B N M, N • φ = 0 := fun φ => by
      apply (dualEquivHom B N M).injective
      ext x
      change (N • φ.toFun) x = 0
      change N • φ.toFun x = 0
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    obtain ⟨ψ, hψ⟩ := zmod_separate hann hdiff
    obtain ⟨α, hα⟩ := hdf_surj ⟨ψ⟩
    have h0 : (dualOpMap f α).toFun (φ₁ - φ₂) = 0 := by
      change α.toFun (f (φ₁ - φ₂)) = 0
      rw [map_sub, heq, sub_self, map_zero]
    rw [hα] at h0
    exact hψ h0
  · right
    have hg'_bij := end_bijective_of_injective g' hg'
    have hdg_surj : Function.Surjective (dualOpMap (N := N) g) := by
      intro α
      obtain ⟨x, hx⟩ := hg'_bij.2 (ev.symm α)
      refine ⟨ev x, ?_⟩
      have := congrArg ev hx
      simpa [g'] using this
    intro φ₁ φ₂ heq
    by_contra hne
    have hdiff : φ₁ - φ₂ ≠ 0 := sub_ne_zero.mpr hne
    have hcardB : Nat.card Bᵐᵒᵖ = Nat.card B := Nat.card_congr MulOpposite.opEquiv.symm
    have hann : ∀ φ : Dual B N M, N • φ = 0 := fun φ => by
      apply (dualEquivHom B N M).injective
      ext x
      change (N • φ.toFun) x = 0
      change N • φ.toFun x = 0
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    obtain ⟨ψ, hψ⟩ := zmod_separate hann hdiff
    obtain ⟨α, hα⟩ := hdg_surj ⟨ψ⟩
    have h0 : (dualOpMap g α).toFun (φ₁ - φ₂) = 0 := by
      change α.toFun (g (φ₁ - φ₂)) = 0
      rw [map_sub, heq, sub_self, map_zero]
    rw [hα] at h0
    exact hψ h0

end ZModDuality

/-! ### Section 4: Gabriel-Roiter measure and its main property -/

section GabrielRoiter

variable {B : Type} [Ring B]

private def IsGRChain {M : Type} [AddCommGroup M] [Module B M]
    (S : Finset (Submodule B M)) : Prop :=
  (∀ U ∈ S, IsIndec B U) ∧ (∀ U ∈ S, ∀ V ∈ S, U ≤ V ∨ V ≤ U)

private noncomputable def grVal {M : Type} [AddCommGroup M] [Module B M]
    (S : Finset (Submodule B M)) : ℚ :=
  ∑ U ∈ S, ((1 : ℚ) / 2) ^ mlen B U

private noncomputable def grChains (B : Type) [Ring B] (M : Type)
    [AddCommGroup M] [Module B M] [Finite M] : Finset (Finset (Submodule B M)) := by
  classical
  have : Finite (Submodule B M) := finite_submodule M
  let _ : Fintype (Submodule B M) := Fintype.ofFinite (Submodule B M)
  exact Finset.univ.filter (IsGRChain (B := B))

private lemma mem_grChains {M : Type} [AddCommGroup M] [Module B M] [Finite M]
    {S : Finset (Submodule B M)} :
    S ∈ grChains B M ↔ IsGRChain (B := B) S := by
  classical
  simp [grChains]

private lemma empty_mem_grChains {M : Type} [AddCommGroup M] [Module B M] [Finite M] :
    (∅ : Finset (Submodule B M)) ∈ grChains B M := by
  rw [mem_grChains]
  exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩

private lemma grChains_nonempty (B : Type) [Ring B] (M : Type)
    [AddCommGroup M] [Module B M] [Finite M] :
    (grChains B M).Nonempty :=
  ⟨∅, empty_mem_grChains⟩

private noncomputable def mu (B : Type) [Ring B] (M : Type)
    [AddCommGroup M] [Module B M] [Finite M] : ℚ :=
  (grChains B M).sup' (grChains_nonempty B M) (grVal (B := B))

private lemma grVal_le_mu {M : Type} [AddCommGroup M] [Module B M] [Finite M]
    {S : Finset (Submodule B M)} (hS : IsGRChain (B := B) S) :
    grVal (B := B) S ≤ mu B M :=
  Finset.le_sup' (grVal (B := B)) (mem_grChains.mpr hS)

private lemma exists_grChain_eq_mu (M : Type) [AddCommGroup M] [Module B M] [Finite M] :
    ∃ S : Finset (Submodule B M), IsGRChain (B := B) S ∧ grVal (B := B) S = mu B M := by
  obtain ⟨S, hSm, hSeq⟩ := Finset.exists_mem_eq_sup' (grChains_nonempty B M) (grVal (B := B))
  exact ⟨S, mem_grChains.mp hSm, hSeq.symm⟩

private lemma mu_nonneg (M : Type) [AddCommGroup M] [Module B M] [Finite M] :
    0 ≤ mu B M := by
  have h := grVal_le_mu (B := B) (M := M) (S := ∅) (mem_grChains.mp empty_mem_grChains)
  simpa [grVal] using h

private lemma mu_mono_of_injective {M N : Type}
    [AddCommGroup M] [Module B M] [Finite M]
    [AddCommGroup N] [Module B N] [Finite N]
    (f : M →ₗ[B] N) (hf : Function.Injective f) :
    mu B M ≤ mu B N := by
  classical
  obtain ⟨S, hS, hSval⟩ := exists_grChain_eq_mu (B := B) M
  let S' : Finset (Submodule B N) := S.image (Submodule.map f)
  have heq_sub : ∀ U : Submodule B M, Nonempty (U ≃ₗ[B] (U.map f)) := fun U =>
    ⟨(LinearEquiv.ofInjective (f.comp U.subtype) (hf.comp (Submodule.subtype_injective U))).trans
      (LinearEquiv.ofEq _ _ (by ext y; simp [Submodule.mem_map]))⟩
  have hS' : IsGRChain (B := B) S' := by
    refine ⟨?_, ?_⟩
    · intro V hV
      obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hV
      obtain ⟨e⟩ := heq_sub U
      exact isIndec_of_equiv e (hS.1 U hU)
    · intro V₁ hV₁ V₂ hV₂
      obtain ⟨U₁, hU₁, rfl⟩ := Finset.mem_image.mp hV₁
      obtain ⟨U₂, hU₂, rfl⟩ := Finset.mem_image.mp hV₂
      rcases hS.2 U₁ hU₁ U₂ hU₂ with h | h
      · left; exact Submodule.map_mono h
      · right; exact Submodule.map_mono h
  have hinj_map : Function.Injective (Submodule.map f) := Submodule.map_injective_of_injective hf
  have hval : grVal (B := B) S' = grVal (B := B) S := by
    dsimp [grVal, S']
    rw [Finset.sum_image (fun U₁ _ U₂ _ h => hinj_map h)]
    refine Finset.sum_congr rfl fun U _ => ?_
    obtain ⟨e⟩ := heq_sub U
    rw [mlen_eq_of_equiv e]
  rw [← hSval, ← hval]
  exact grVal_le_mu hS'

private lemma mu_eq_of_equiv {M N : Type}
    [AddCommGroup M] [Module B M] [Finite M]
    [AddCommGroup N] [Module B N] [Finite N]
    (e : M ≃ₗ[B] N) : mu B M = mu B N :=
  le_antisymm (mu_mono_of_injective e.toLinearMap e.injective)
    (mu_mono_of_injective e.symm.toLinearMap e.symm.injective)

private lemma mu_eq_zero_of_subsingleton {M : Type} [AddCommGroup M] [Module B M] [Finite M]
    [Subsingleton M] : mu B M = 0 := by
  obtain ⟨S, hS, hSval⟩ := exists_grChain_eq_mu (B := B) M
  have hSempty : S = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro U hU
    have : Nontrivial U := (hS.1 U hU).1
    obtain ⟨a, b, hab⟩ := exists_pair_ne U
    exact hab (Subtype.ext (Subsingleton.elim a.1 b.1))
  rw [← hSval, hSempty]
  simp [grVal]

private lemma mu_simple {M : Type} [AddCommGroup M] [Module B M] [Finite M]
    (hS : IsSimpleModule B M) : mu B M = (1 : ℚ) / 2 := by
  have : IsSimpleModule B M := hS
  have : Nontrivial M := IsSimpleModule.nontrivial B M
  have hlen1 : mlen B M = 1 := (mlen_eq_one_iff M).mpr hS
  have hM_indec : IsIndec B M := by
    refine ⟨inferInstance, fun U V hinf hsup => ?_⟩
    rcases IsSimpleOrder.eq_bot_or_eq_top U with rfl | rfl
    · left; rfl
    · right; rw [top_inf_eq] at hinf; exact hinf
  have htop_indec : IsIndec B (⊤ : Submodule B M) :=
    isIndec_of_equiv Submodule.topEquiv.symm hM_indec
  apply le_antisymm
  · obtain ⟨S, hSc, hSval⟩ := exists_grChain_eq_mu (B := B) M
    have hsub : S ⊆ {⊤} := by
      intro U hU
      rw [Finset.mem_singleton]
      rcases IsSimpleOrder.eq_bot_or_eq_top U with rfl | rfl
      · exfalso
        have : Nontrivial (⊥ : Submodule B M) := (hSc.1 ⊥ hU).1
        obtain ⟨a, b, hab⟩ := exists_pair_ne (⊥ : Submodule B M)
        have ha : a.1 = 0 := (Submodule.mem_bot B).mp a.2
        have hb : b.1 = 0 := (Submodule.mem_bot B).mp b.2
        exact hab (Subtype.ext (ha.trans hb.symm))
      · rfl
    rw [← hSval]
    have hle : grVal (B := B) S ≤ grVal (B := B) ({⊤} : Finset (Submodule B M)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    refine hle.trans_eq ?_
    simp [grVal, mlen_eq_of_equiv (Submodule.topEquiv : (⊤ : Submodule B M) ≃ₗ[B] M), hlen1]
  · have hchain : IsGRChain (B := B) ({⊤} : Finset (Submodule B M)) :=
      ⟨fun U hU => by rw [Finset.mem_singleton.mp hU]; exact htop_indec,
       fun U hU V hV => by rw [Finset.mem_singleton.mp hU, Finset.mem_singleton.mp hV]; left; exact le_rfl⟩
    have h := grVal_le_mu hchain
    simpa [grVal, mlen_eq_of_equiv (Submodule.topEquiv : (⊤ : Submodule B M) ≃ₗ[B] M), hlen1] using h

private lemma mu_submodule_add_le_of_isIndec {M : Type} [AddCommGroup M] [Module B M] [Finite M]
    (hM : IsIndec B M) {U : Submodule B M} (hU : U < ⊤) :
    mu B U + ((1 : ℚ) / 2) ^ mlen B M ≤ mu B M := by
  classical
  obtain ⟨S, hS, hSval⟩ := exists_grChain_eq_mu (B := B) U
  let S' : Finset (Submodule B M) := S.image (Submodule.map U.subtype)
  have heq_sub : ∀ W : Submodule B U, Nonempty (W ≃ₗ[B] (W.map U.subtype)) := fun W =>
    ⟨(LinearEquiv.ofInjective (U.subtype.comp W.subtype)
      ((Submodule.subtype_injective U).comp (Submodule.subtype_injective W))).trans
      (LinearEquiv.ofEq _ _ (by ext y; simp [Submodule.mem_map]))⟩
  have htop_notMem : (⊤ : Submodule B M) ∉ S' := by
    intro hmem
    obtain ⟨W, _, hW⟩ := Finset.mem_image.mp hmem
    have hle : W.map U.subtype ≤ U := by rintro _ ⟨x, _, rfl⟩; exact x.2
    rw [hW] at hle
    exact hU.not_ge hle
  have htop_indec : IsIndec B (⊤ : Submodule B M) :=
    isIndec_of_equiv Submodule.topEquiv.symm hM
  have hchain : IsGRChain (B := B) (insert ⊤ S') := by
    refine ⟨?_, ?_⟩
    · intro V hV
      rcases Finset.mem_insert.mp hV with rfl | hV'
      · exact htop_indec
      · obtain ⟨W, hW, rfl⟩ := Finset.mem_image.mp hV'
        obtain ⟨e⟩ := heq_sub W
        exact isIndec_of_equiv e (hS.1 W hW)
    · intro V₁ hV₁ V₂ hV₂
      rcases Finset.mem_insert.mp hV₁ with rfl | hV₁'
      · right; exact le_top
      · rcases Finset.mem_insert.mp hV₂ with rfl | hV₂'
        · left; exact le_top
        · obtain ⟨W₁, hW₁, rfl⟩ := Finset.mem_image.mp hV₁'
          obtain ⟨W₂, hW₂, rfl⟩ := Finset.mem_image.mp hV₂'
          rcases hS.2 W₁ hW₁ W₂ hW₂ with h | h
          · left; exact Submodule.map_mono h
          · right; exact Submodule.map_mono h
  have hinj_map : Function.Injective (Submodule.map U.subtype) :=
    Submodule.map_injective_of_injective (Submodule.subtype_injective U)
  have hvalS' : grVal (B := B) S' = grVal (B := B) S := by
    dsimp [grVal, S']
    rw [Finset.sum_image (fun W₁ _ W₂ _ h => hinj_map h)]
    refine Finset.sum_congr rfl fun W _ => ?_
    obtain ⟨e⟩ := heq_sub W
    rw [mlen_eq_of_equiv e]
  have hval : grVal (B := B) (insert ⊤ S') = mu B U + ((1 : ℚ) / 2) ^ mlen B M := by
    dsimp [grVal]
    rw [Finset.sum_insert htop_notMem, add_comm,
      mlen_eq_of_equiv (Submodule.topEquiv : (⊤ : Submodule B M) ≃ₗ[B] M)]
    change grVal (B := B) S' + ((1 : ℚ) / 2) ^ mlen B M = _
    rw [hvalS', hSval]
  rw [← hval]
  exact grVal_le_mu hchain

private lemma exists_max_of_finset_chain {α : Type*} [PartialOrder α]
    {S : Finset α} (hS : S.Nonempty) (hchain : ∀ a ∈ S, ∀ b ∈ S, a ≤ b ∨ b ≤ a) :
    ∃ m ∈ S, ∀ a ∈ S, a ≤ m := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd hS (by simp)
  | insert x s hx ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨m, hm, hmax⟩ := ih hs fun a ha b hb =>
        hchain a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb)
      rcases hchain x (Finset.mem_insert_self x s) m (Finset.mem_insert_of_mem hm) with hxm | hmx
      · refine ⟨m, Finset.mem_insert_of_mem hm, fun a ha => ?_⟩
        rcases Finset.mem_insert.mp ha with rfl | ha'
        · exact hxm
        · exact hmax a ha'
      · refine ⟨x, Finset.mem_insert_self x s, fun a ha => ?_⟩
        rcases Finset.mem_insert.mp ha with rfl | ha'
        · exact le_rfl
        · exact (hmax a ha').trans hmx
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      exact ⟨x, Finset.mem_singleton_self x, fun a ha => by rw [Finset.mem_singleton.mp ha]⟩

private lemma exists_proper_sub_mu_eq {M : Type} [AddCommGroup M] [Module B M] [Finite M]
    (hM : IsIndec B M) :
    ∃ U : Submodule B M, U < ⊤ ∧
      mu B M = mu B U + ((1 : ℚ) / 2) ^ mlen B M ∧
      ∀ V : Submodule B M, V < ⊤ → mu B V ≤ mu B U := by
  classical
  obtain ⟨S, hS, hSval⟩ := exists_grChain_eq_mu (B := B) M
  have htop_indec : IsIndec B (⊤ : Submodule B M) :=
    isIndec_of_equiv Submodule.topEquiv.symm hM
  have htop_mem : (⊤ : Submodule B M) ∈ S := by
    by_contra hnot
    have hchain : IsGRChain (B := B) (insert ⊤ S) := by
      refine ⟨?_, ?_⟩
      · intro V hV
        rcases Finset.mem_insert.mp hV with rfl | hV'
        · exact htop_indec
        · exact hS.1 V hV'
      · intro V₁ hV₁ V₂ hV₂
        rcases Finset.mem_insert.mp hV₁ with rfl | hV₁'
        · right; exact le_top
        · rcases Finset.mem_insert.mp hV₂ with rfl | hV₂'
          · left; exact le_top
          · exact hS.2 V₁ hV₁' V₂ hV₂'
    have hle := grVal_le_mu hchain
    have hval : grVal (B := B) (insert ⊤ S) = grVal (B := B) S + ((1 : ℚ) / 2) ^ mlen B M := by
      dsimp [grVal]
      rw [Finset.sum_insert hnot, add_comm,
        mlen_eq_of_equiv (Submodule.topEquiv : (⊤ : Submodule B M) ≃ₗ[B] M)]
    rw [hval, hSval] at hle
    have hpos : (0 : ℚ) < ((1 : ℚ) / 2) ^ mlen B M := by positivity
    linarith
  let S' : Finset (Submodule B M) := S.erase ⊤
  have hSval' : mu B M = grVal (B := B) S' + ((1 : ℚ) / 2) ^ mlen B M := by
    rw [← hSval]
    dsimp [grVal, S']
    rw [← Finset.add_sum_erase S _ htop_mem, add_comm,
      mlen_eq_of_equiv (Submodule.topEquiv : (⊤ : Submodule B M) ≃ₗ[B] M)]
  by_cases hne : S'.Nonempty
  · obtain ⟨U, hUmem, hUmax⟩ := exists_max_of_finset_chain hne fun a ha b hb =>
      hS.2 a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)
    have hUlt : U < ⊤ := lt_top_iff_ne_top.mpr (Finset.ne_of_mem_erase hUmem)
    let S_U : Finset (Submodule B U) := S'.image (Submodule.comap U.subtype)
    have heq_comap : ∀ W ∈ S', Nonempty ((W.comap U.subtype) ≃ₗ[B] W) := fun W hW => by
      have hWU : W ≤ U := hUmax W hW
      exact ⟨{
        toFun := fun x => ⟨x.1.1, x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun y => ⟨⟨y.1, hWU y.2⟩, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }⟩
    have hS_U : IsGRChain (B := B) S_U := by
      refine ⟨?_, ?_⟩
      · intro W' hW'
        obtain ⟨W, hW, rfl⟩ := Finset.mem_image.mp hW'
        obtain ⟨e⟩ := heq_comap W hW
        exact isIndec_of_equiv e.symm (hS.1 W (Finset.mem_of_mem_erase hW))
      · intro W₁' hW₁' W₂' hW₂'
        obtain ⟨W₁, hW₁, rfl⟩ := Finset.mem_image.mp hW₁'
        obtain ⟨W₂, hW₂, rfl⟩ := Finset.mem_image.mp hW₂'
        rcases hS.2 W₁ (Finset.mem_of_mem_erase hW₁) W₂ (Finset.mem_of_mem_erase hW₂) with h | h
        · left; exact Submodule.comap_mono h
        · right; exact Submodule.comap_mono h
    have hinjOn : Set.InjOn (Submodule.comap U.subtype) (S' : Set (Submodule B M)) := by
      intro W₁ hW₁ W₂ hW₂ heq
      ext x
      constructor
      · intro hx
        have hxU : x ∈ U := hUmax W₁ hW₁ hx
        have : (⟨x, hxU⟩ : U) ∈ W₁.comap U.subtype := hx
        rw [heq] at this
        exact this
      · intro hx
        have hxU : x ∈ U := hUmax W₂ hW₂ hx
        have : (⟨x, hxU⟩ : U) ∈ W₂.comap U.subtype := hx
        rw [← heq] at this
        exact this
    have hval_eq : grVal (B := B) S_U = grVal (B := B) S' := by
      dsimp [grVal, S_U]
      rw [Finset.sum_image hinjOn]
      refine Finset.sum_congr rfl fun W hW => ?_
      obtain ⟨e⟩ := heq_comap W hW
      rw [mlen_eq_of_equiv e]
    have hle1 : grVal (B := B) S' ≤ mu B U := hval_eq ▸ grVal_le_mu hS_U
    have hle2 : mu B U + ((1 : ℚ) / 2) ^ mlen B M ≤ mu B M :=
      mu_submodule_add_le_of_isIndec hM hUlt
    have hmuU : mu B U = grVal (B := B) S' := by linarith
    refine ⟨U, hUlt, by linarith, fun V hV => ?_⟩
    have hVle := mu_submodule_add_le_of_isIndec hM hV
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hval0 : grVal (B := B) S' = 0 := by rw [hne]; simp [grVal]
    have : Nontrivial M := hM.1
    have hbot_lt : (⊥ : Submodule B M) < ⊤ := bot_lt_top
    have : Subsingleton (⊥ : Submodule B M) := ⟨fun a b =>
      Subtype.ext (((Submodule.mem_bot B).mp a.2).trans ((Submodule.mem_bot B).mp b.2).symm)⟩
    have hmu_bot : mu B (⊥ : Submodule B M) = 0 := mu_eq_zero_of_subsingleton
    refine ⟨⊥, hbot_lt, by linarith, fun V hV => ?_⟩
    have hVle := mu_submodule_add_le_of_isIndec hM hV
    linarith

private lemma exists_gr_submodule {M : Type} [AddCommGroup M] [Module B M] [Finite M]
    (hM : IsIndec B M) (hlen : 2 ≤ mlen B M) :
    ∃ U : Submodule B M, U < ⊤ ∧ IsIndec B U ∧
      mu B M = mu B U + ((1 : ℚ) / 2) ^ mlen B M ∧
      ∀ V : Submodule B M, V < ⊤ → mu B V ≤ mu B U := by
  classical
  have : Nontrivial M := hM.1
  obtain ⟨S₀, hS₀_simple⟩ := exists_simple_submodule (B := B) (M := M)
  have hS₀_len : mlen B S₀ = 1 := (mlen_eq_one_iff S₀).mpr hS₀_simple
  have hS₀_lt : S₀ < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    have : mlen B S₀ = mlen B M := by
      rw [htop]
      exact mlen_eq_of_equiv Submodule.topEquiv
    omega
  have hS₀_mu : mu B S₀ = (1 : ℚ) / 2 := mu_simple hS₀_simple
  obtain ⟨U₀, hU₀lt, hU₀eq, hU₀max⟩ := exists_proper_sub_mu_eq hM
  have hU₀pos : (1 : ℚ) / 2 ≤ mu B U₀ := hS₀_mu ▸ hU₀max S₀ hS₀_lt
  obtain ⟨S, hS, hSval⟩ := exists_grChain_eq_mu (B := B) U₀
  have hSne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp] at hSval
    simp [grVal] at hSval
    linarith
  obtain ⟨W, hWmem, hWmax⟩ := exists_max_of_finset_chain hSne hS.2
  let U : Submodule B M := W.map U₀.subtype
  have hUle : U ≤ U₀ := by rintro _ ⟨x, _, rfl⟩; exact x.2
  have hUlt : U < ⊤ := lt_of_le_of_lt hUle hU₀lt
  have eWU : W ≃ₗ[B] U :=
    (LinearEquiv.ofInjective (U₀.subtype.comp W.subtype)
      ((Submodule.subtype_injective U₀).comp (Submodule.subtype_injective W))).trans
      (LinearEquiv.ofEq _ _ (by ext y; simp [U, Submodule.mem_map]))
  have hUindec : IsIndec B U := isIndec_of_equiv eWU (hS.1 W hWmem)
  have hmuW_ge : mu B U₀ ≤ mu B W := by
    let S_W : Finset (Submodule B W) := S.image (Submodule.comap W.subtype)
    have heq_comap : ∀ V ∈ S, Nonempty ((V.comap W.subtype) ≃ₗ[B] V) := fun V hV =>
      ⟨{ toFun := fun x => ⟨x.1.1, x.2⟩
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl
         invFun := fun y => ⟨⟨y.1, hWmax V hV y.2⟩, y.2⟩
         left_inv := fun _ => rfl
         right_inv := fun _ => rfl }⟩
    have hS_W : IsGRChain (B := B) S_W := by
      refine ⟨?_, ?_⟩
      · intro V' hV'
        obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hV'
        obtain ⟨e⟩ := heq_comap V hV
        exact isIndec_of_equiv e.symm (hS.1 V hV)
      · intro V₁' hV₁' V₂' hV₂'
        obtain ⟨V₁, hV₁, rfl⟩ := Finset.mem_image.mp hV₁'
        obtain ⟨V₂, hV₂, rfl⟩ := Finset.mem_image.mp hV₂'
        rcases hS.2 V₁ hV₁ V₂ hV₂ with h | h
        · left; exact Submodule.comap_mono h
        · right; exact Submodule.comap_mono h
    have hinjOn : Set.InjOn (Submodule.comap W.subtype) (S : Set (Submodule B U₀)) := by
      intro V₁ hV₁ V₂ hV₂ heq
      ext x
      constructor
      · intro hx
        have hxW : x ∈ W := hWmax V₁ hV₁ hx
        have : (⟨x, hxW⟩ : W) ∈ V₁.comap W.subtype := hx
        rw [heq] at this; exact this
      · intro hx
        have hxW : x ∈ W := hWmax V₂ hV₂ hx
        have : (⟨x, hxW⟩ : W) ∈ V₂.comap W.subtype := hx
        rw [← heq] at this; exact this
    have hval_eq : grVal (B := B) S_W = grVal (B := B) S := by
      dsimp [grVal, S_W]
      rw [Finset.sum_image hinjOn]
      refine Finset.sum_congr rfl fun V hV => ?_
      obtain ⟨e⟩ := heq_comap V hV
      rw [mlen_eq_of_equiv e]
    rw [← hSval, ← hval_eq]
    exact grVal_le_mu hS_W
  have hmuU_eq : mu B U = mu B U₀ := by
    apply le_antisymm
    · exact hU₀max U hUlt
    · rw [← mu_eq_of_equiv eWU]; exact hmuW_ge
  refine ⟨U, hUlt, hUindec, hmuU_eq ▸ hU₀eq, fun V hV => hmuU_eq ▸ hU₀max V hV⟩

/-! #### 2-adic parity lemmas for Gabriel-Roiter measure -/

private lemma two_pow_mul_mu_nat {M : Type} [AddCommGroup M] [Module B M] [Finite M]
    {L : ℕ} (hL : mlen B M ≤ L) :
    ∃ k : ℕ, (2 : ℚ) ^ L * mu B M = k := by
  obtain ⟨S, _, hSval⟩ := exists_grChain_eq_mu (B := B) M
  refine ⟨∑ U ∈ S, 2 ^ (L - mlen B U), ?_⟩
  rw [← hSval]
  dsimp [grVal]
  rw [Finset.mul_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun U _ => ?_
  have hUle : mlen B U ≤ L := (mlen_le_of_injective U.subtype (Submodule.subtype_injective U)).trans hL
  rw [Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow]
  have hpow : (2 : ℚ) ^ L = (2 : ℚ) ^ (L - mlen B U) * (2 : ℚ) ^ mlen B U := by
    rw [← pow_add, Nat.sub_add_cancel hUle]
  rw [hpow, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]

private lemma two_pow_mul_mu_odd {M : Type} [AddCommGroup M] [Module B M] [Finite M]
    (hM : IsIndec B M) :
    ∃ k : ℕ, (2 : ℚ) ^ mlen B M * mu B M = 2 * k + 1 := by
  have : Nontrivial M := hM.1
  have hpos : 1 ≤ mlen B M := (mlen_pos_iff M).mpr inferInstance
  obtain ⟨U, hUlt, hUeq, _⟩ := exists_proper_sub_mu_eq hM
  have hUlen : mlen B U ≤ mlen B M - 1 := Nat.le_sub_one_of_lt (mlen_submodule_lt hUlt)
  obtain ⟨k, hk⟩ := two_pow_mul_mu_nat (B := B) (M := U) hUlen
  refine ⟨k, ?_⟩
  rw [hUeq, mul_add]
  have hpow : (2 : ℚ) ^ mlen B M = 2 * (2 : ℚ) ^ (mlen B M - 1) := by
    have : mlen B M = (mlen B M - 1) + 1 := (Nat.sub_add_cancel hpos).symm
    conv_lhs => rw [this, pow_succ']
  have h1 : (2 : ℚ) ^ mlen B M * mu B U = 2 * k := by
    rw [hpow, mul_assoc, hk]
  have h2 : (2 : ℚ) ^ mlen B M * ((1 : ℚ) / 2) ^ mlen B M = 1 := by
    rw [one_div, inv_pow, mul_inv_cancel₀ (by positivity)]
  rw [h1, h2]

private lemma mu_lt_of_len_gt {M : Type} [AddCommGroup M] [Module B M] [Finite M]
    (hM : IsIndec B M) {L : ℕ} (hL : L < mlen B M) {q : ℚ}
    (hq : ∃ k : ℕ, (2 : ℚ) ^ L * q = k) (hle : mu B M ≤ q) :
    mu B M < q := by
  refine lt_of_le_of_ne hle ?_
  intro heq
  obtain ⟨k, hk⟩ := hq
  obtain ⟨r, hr⟩ := two_pow_mul_mu_odd hM
  have hpow : (2 : ℚ) ^ mlen B M = (2 : ℚ) ^ (mlen B M - L) * (2 : ℚ) ^ L := by
    rw [← pow_add, Nat.sub_add_cancel hL.le]
  have hmul : (2 : ℚ) ^ mlen B M * mu B M = ((2 ^ (mlen B M - L) * k : ℕ) : ℚ) := by
    rw [heq, hpow, mul_assoc, hk, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [hr] at hmul
  have hnat : 2 * r + 1 = 2 ^ (mlen B M - L) * k := by exact_mod_cast hmul
  have hpos : 1 ≤ mlen B M - L := by omega
  have heven : 2 ∣ 2 ^ (mlen B M - L) * k :=
    dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) k
  omega

private lemma mu_le_of_lt_add_inv_pow {a b : ℚ} {L : ℕ}
    (ha : ∃ k : ℕ, (2 : ℚ) ^ L * a = k) (hb : ∃ k : ℕ, (2 : ℚ) ^ L * b = k)
    (hlt : a < b + ((1 : ℚ) / 2) ^ L) : a ≤ b := by
  obtain ⟨ka, hka⟩ := ha
  obtain ⟨kb, hkb⟩ := hb
  have hpos : (0 : ℚ) < (2 : ℚ) ^ L := by positivity
  have hmul : (2 : ℚ) ^ L * a < (2 : ℚ) ^ L * (b + ((1 : ℚ) / 2) ^ L) :=
    mul_lt_mul_of_pos_left hlt hpos
  rw [mul_add, hka, hkb, one_div, inv_pow, mul_inv_cancel₀ hpos.ne'] at hmul
  have hnat : ka < kb + 1 := by exact_mod_cast hmul
  have hle_nat : (ka : ℚ) ≤ (kb : ℚ) := by exact_mod_cast (show ka ≤ kb by omega)
  rw [← hka, ← hkb] at hle_nat
  exact le_of_mul_le_mul_left hle_nat hpos

private lemma mu_le_of_le_add_half {a b : ℚ} {L : ℕ} (hL : 1 ≤ L)
    (ha : ∃ k : ℕ, (2 : ℚ) ^ (L - 1) * a = k) (hb : ∃ k : ℕ, (2 : ℚ) ^ (L - 1) * b = k)
    (hle : a ≤ b + ((1 : ℚ) / 2) ^ L) : a ≤ b := by
  obtain ⟨ka, hka⟩ := ha
  obtain ⟨kb, hkb⟩ := hb
  have hpos : (0 : ℚ) < (2 : ℚ) ^ (L - 1) := by positivity
  have hmul : (2 : ℚ) ^ (L - 1) * a ≤ (2 : ℚ) ^ (L - 1) * (b + ((1 : ℚ) / 2) ^ L) :=
    mul_le_mul_of_nonneg_left hle hpos.le
  have hhalf : (2 : ℚ) ^ (L - 1) * ((1 : ℚ) / 2) ^ L = (1 : ℚ) / 2 := by
    have hpow : ((1 : ℚ) / 2) ^ L = ((1 : ℚ) / 2) ^ (L - 1) * ((1 : ℚ) / 2) := by
      conv_lhs => rw [← Nat.sub_add_cancel hL, pow_succ]
    rw [hpow, ← mul_assoc, one_div, inv_pow, mul_inv_cancel₀ hpos.ne', one_mul]
  rw [mul_add, hka, hkb, hhalf] at hmul
  have h2 : (2 * ka : ℚ) ≤ (2 * kb + 1 : ℚ) := by linarith
  have hnat : 2 * ka ≤ 2 * kb + 1 := by exact_mod_cast h2
  have hle_nat : (ka : ℚ) ≤ (kb : ℚ) := by exact_mod_cast (show ka ≤ kb by omega)
  rw [← hka, ← hkb] at hle_nat
  exact le_of_mul_le_mul_left hle_nat hpos

/-! #### Main Property of the Gabriel-Roiter measure -/

private lemma gr_main_property :
    ∀ n : ℕ, ∀ (X : Type) [AddCommGroup X] [Module B X] [Finite X],
      IsIndec B X → mlen B X ≤ n →
      ∀ (t : ℕ) (M : Fin t → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module B (M i)]
        [∀ i, Finite (M i)],
        (∀ i, IsIndec B (M i)) →
        ∀ f : X →ₗ[B] ((i : Fin t) → M i), Function.Injective f →
        (∀ i, mu B (M i) ≤ mu B X) →
        ∃ i : Fin t, Function.Bijective ((LinearMap.proj i).comp f) := by
  intro n
  induction n with
  | zero =>
    intro X _ _ _ hX hle
    have : Nontrivial X := hX.1
    have : 0 < mlen B X := (mlen_pos_iff X).mpr inferInstance
    omega
  | succ n ih =>
    intro X _ _ _ hX hXle t M _ _ _ hM f hf hmu
    have : Nontrivial X := hX.1
    have hXpos : 1 ≤ mlen B X := (mlen_pos_iff X).mpr inferInstance
    by_cases hX1 : mlen B X = 1
    · have hXsimp : IsSimpleModule B X := (mlen_eq_one_iff X).mp hX1
      have hmuX : mu B X = (1 : ℚ) / 2 := mu_simple hXsimp
      have hM1 : ∀ i : Fin t, mlen B (M i) = 1 := by
        intro i
        have : Nontrivial (M i) := (hM i).1
        have hpos : 1 ≤ mlen B (M i) := (mlen_pos_iff (M i)).mpr inferInstance
        by_contra hne
        have hge2 : 2 ≤ mlen B (M i) := by omega
        obtain ⟨U, _, _, hUeq, hUmax⟩ := exists_gr_submodule (hM i) hge2
        obtain ⟨S₀, hS₀s⟩ := exists_simple_submodule (B := B) (M := M i)
        have hS₀lt : S₀ < ⊤ := by
          rw [lt_top_iff_ne_top]
          intro htop
          have : mlen B S₀ = mlen B (M i) := by
            rw [htop]; exact mlen_eq_of_equiv Submodule.topEquiv
          have : mlen B S₀ = 1 := (mlen_eq_one_iff S₀).mpr hS₀s
          omega
        have hge : (1 : ℚ) / 2 ≤ mu B U := (mu_simple hS₀s) ▸ hUmax S₀ hS₀lt
        have hpos_pow : (0 : ℚ) < ((1 : ℚ) / 2) ^ mlen B (M i) := by positivity
        have := hmu i
        linarith
      obtain ⟨x, hx⟩ := exists_ne (0 : X)
      have hfx : f x ≠ 0 := fun h0 => hx (hf (by rw [h0, map_zero]))
      have hex_i : ∃ i : Fin t, f x i ≠ 0 := by
        by_contra! hall
        exact hfx (funext hall)
      obtain ⟨i, hi⟩ := hex_i
      refine ⟨i, ?_⟩
      let g : X →ₗ[B] M i := (LinearMap.proj i).comp f
      have hker_ne_top : LinearMap.ker g ≠ ⊤ := by
        intro htop
        have hxmem : x ∈ LinearMap.ker g := htop.symm ▸ Submodule.mem_top
        exact hi hxmem
      have : IsSimpleModule B X := hXsimp
      have hker_bot : LinearMap.ker g = ⊥ :=
        (IsSimpleOrder.eq_bot_or_eq_top _).resolve_right hker_ne_top
      have hginj : Function.Injective g := LinearMap.ker_eq_bot.mp hker_bot
      exact bijective_of_injective_of_mlen_eq g hginj (hX1.trans (hM1 i).symm)
    · have hXge2 : 2 ≤ mlen B X := by omega
      obtain ⟨X', hX'lt, hX'ind, hX'mu, _⟩ := exists_gr_submodule hX hXge2
      have hX'len_lt : mlen B X' < mlen B X := mlen_submodule_lt hX'lt
      have hX'len_le : mlen B X' ≤ n := by omega
      by_contra! hnot_bij
      let U : (i : Fin t) → Submodule B (M i) := fun i =>
        LinearMap.range ((LinearMap.proj i).comp f)
      have hU_mu : ∀ i : Fin t, mu B (U i) ≤ mu B X' := by
        intro i
        have hUi_len : mlen B (U i) ≤ mlen B X := by
          let g : X →ₗ[B] U i :=
            { toFun := fun x => ⟨f x i, ⟨x, rfl⟩⟩
              map_add' := fun x y => Subtype.ext (by simp)
              map_smul' := fun b x => Subtype.ext (by simp) }
          have hgsurj : Function.Surjective g := by rintro ⟨_, x, rfl⟩; exact ⟨x, rfl⟩
          exact mlen_le_of_surjective g hgsurj
        have hUi_le_Mi : mu B (U i) ≤ mu B (M i) :=
          mu_mono_of_injective (U i).subtype (Submodule.subtype_injective _)
        rcases lt_trichotomy (mlen B (M i)) (mlen B X) with hlt | heq | hgt
        · have hMi_le : mu B (M i) ≤ mu B X' := by
            refine mu_le_of_le_add_half hXpos ?_ ?_ (hX'mu ▸ hmu i)
            · exact two_pow_mul_mu_nat (Nat.le_sub_one_of_lt hlt)
            · exact two_pow_mul_mu_nat (Nat.le_sub_one_of_lt hX'len_lt)
          exact hUi_le_Mi.trans hMi_le
        · have hUi_lt : U i < ⊤ := by
            rw [lt_top_iff_ne_top]
            intro htop
            have hsurj : Function.Surjective ((LinearMap.proj i).comp f) :=
              LinearMap.range_eq_top.mp htop
            exact hnot_bij i (bijective_of_surjective_of_mlen_eq _ hsurj heq.symm)
          have hle1 := mu_submodule_add_le_of_isIndec (hM i) hUi_lt
          have hle2 := hmu i
          rw [heq] at hle1
          linarith
        · have hMi_lt : mu B (M i) < mu B X' + ((1 : ℚ) / 2) ^ mlen B X := by
            refine mu_lt_of_len_gt (hM i) hgt ?_ (hX'mu ▸ hmu i)
            obtain ⟨k, hk⟩ := two_pow_mul_mu_nat (B := B) (M := X') hX'len_lt.le
            refine ⟨k + 1, ?_⟩
            rw [mul_add, hk, one_div, inv_pow, mul_inv_cancel₀ (by positivity), Nat.cast_add, Nat.cast_one]
          have hUi_lt : mu B (U i) < mu B X' + ((1 : ℚ) / 2) ^ mlen B X :=
            lt_of_le_of_lt hUi_le_Mi hMi_lt
          exact mu_le_of_lt_add_inv_pow (two_pow_mul_mu_nat hUi_len)
            (two_pow_mul_mu_nat hX'len_lt.le) hUi_lt
      have hdecomp : ∀ i : Fin t,
          ∃ (r : ℕ) (W : Fin r → Submodule B (U i)),
            (∀ j, IsIndec B (W j)) ∧ Nonempty (U i ≃ₗ[B] (j : Fin r) → W j) := fun i =>
        exists_indec_decomp (mlen B (U i)) (U i) le_rfl
      let r : Fin t → ℕ := fun i => (hdecomp i).choose
      let W : (i : Fin t) → Fin (r i) → Submodule B (U i) :=
        fun i => (hdecomp i).choose_spec.choose
      have hWind : ∀ i j, IsIndec B (W i j) :=
        fun i => (hdecomp i).choose_spec.choose_spec.1
      let eU : (i : Fin t) → (U i ≃ₗ[B] ((j : Fin (r i)) → W i j)) :=
        fun i => Classical.choice (hdecomp i).choose_spec.choose_spec.2
      let ι := (i : Fin t) × Fin (r i)
      let eIdx : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
      let V : Fin (Fintype.card ι) → Type := fun k => W (eIdx.symm k).1 (eIdx.symm k).2
      let fU : X →ₗ[B] ((k : Fin (Fintype.card ι)) → V k) :=
        { toFun := fun x k => eU (eIdx.symm k).1 ⟨f x (eIdx.symm k).1, ⟨x, rfl⟩⟩ (eIdx.symm k).2
          map_add' := fun x y => funext fun k => by
            dsimp [V]
            have hadd : (⟨f (x + y) (eIdx.symm k).1, ⟨x + y, rfl⟩⟩ : U (eIdx.symm k).1) =
                ⟨f x (eIdx.symm k).1, ⟨x, rfl⟩⟩ + ⟨f y (eIdx.symm k).1, ⟨y, rfl⟩⟩ :=
              Subtype.ext (by simp)
            rw [hadd, map_add]; rfl
          map_smul' := fun b x => funext fun k => by
            dsimp [V]
            have hsmul : (⟨f (b • x) (eIdx.symm k).1, ⟨b • x, rfl⟩⟩ : U (eIdx.symm k).1) =
                b • ⟨f x (eIdx.symm k).1, ⟨x, rfl⟩⟩ :=
              Subtype.ext (by simp)
            rw [hsmul, map_smul]; rfl }
      have hfU_inj : Function.Injective fU := by
        intro x y hxy
        apply hf
        ext i
        have hi : (⟨f x i, ⟨x, rfl⟩⟩ : U i) = ⟨f y i, ⟨y, rfl⟩⟩ := by
          apply (eU i).injective
          funext j
          have hpeq : ∀ (k : Fin (Fintype.card ι)) (p : ι), eIdx.symm k = p →
              (eU p.1) ⟨f x p.1, ⟨x, rfl⟩⟩ p.2 = (eU p.1) ⟨f y p.1, ⟨y, rfl⟩⟩ p.2 := by
            intro k p hp
            have hk := congrFun hxy k
            dsimp [fU] at hk
            subst hp
            exact hk
          exact hpeq (eIdx ⟨i, j⟩) ⟨i, j⟩ (eIdx.symm_apply_apply ⟨i, j⟩)
        exact congrArg Subtype.val hi
      have hV_mu : ∀ k : Fin (Fintype.card ι), mu B (V k) ≤ mu B X' := fun k => by
        have h1 : mu B (V k) ≤ mu B (U (eIdx.symm k).1) :=
          mu_mono_of_injective (W (eIdx.symm k).1 (eIdx.symm k).2).subtype
            (Submodule.subtype_injective _)
        exact h1.trans (hU_mu (eIdx.symm k).1)
      let g : X' →ₗ[B] ((k : Fin (Fintype.card ι)) → V k) := fU.comp X'.subtype
      have hginj : Function.Injective g := hfU_inj.comp (Submodule.subtype_injective X')
      obtain ⟨k, hkbij⟩ := ih X' hX'ind hX'len_le (Fintype.card ι) V
        (fun k => hWind (eIdx.symm k).1 (eIdx.symm k).2) g hginj hV_mu
      let q : V k ≃ₗ[B] X' := (LinearEquiv.ofBijective ((LinearMap.proj k).comp g) hkbij).symm
      let ret : X →ₗ[B] X' := q.toLinearMap.comp ((LinearMap.proj k).comp fU)
      have hret_sub : ∀ x : X', ret x.1 = x := fun x =>
        (LinearEquiv.ofBijective ((LinearMap.proj k).comp g) hkbij).symm_apply_apply x
      have hinf : X' ⊓ LinearMap.ker ret = ⊥ := by
        rw [eq_bot_iff]
        intro x ⟨hx1, hx2⟩
        have h0 : (⟨x, hx1⟩ : X') = 0 := by
          calc (⟨x, hx1⟩ : X') = ret x := (hret_sub ⟨x, hx1⟩).symm
          _ = 0 := hx2
        exact congrArg Subtype.val h0
      have hsup : X' ⊔ LinearMap.ker ret = ⊤ := by
        rw [eq_top_iff]
        intro x _
        have hker : x - (ret x).1 ∈ LinearMap.ker ret := by
          rw [LinearMap.mem_ker, map_sub, hret_sub (ret x), sub_self]
        have hsum : x = (ret x).1 + (x - (ret x).1) := by abel
        rw [hsum]
        exact Submodule.add_mem_sup (ret x).2 hker
      rcases hX.2 X' (LinearMap.ker ret) hinf hsup with hX'bot | hkerbot
      · have : Nontrivial X' := hX'ind.1
        obtain ⟨a, b, hab⟩ := exists_pair_ne X'
        have ha : a.1 = 0 := (Submodule.mem_bot B).mp (hX'bot ▸ a.2)
        have hb : b.1 = 0 := (Submodule.mem_bot B).mp (hX'bot ▸ b.2)
        exact hab (Subtype.ext (ha.trans hb.symm))
      · have hret_inj : Function.Injective ret := LinearMap.ker_eq_bot.mp hkerbot
        have hlen_le : mlen B X ≤ mlen B X' := mlen_le_of_injective ret hret_inj
        omega

private lemma gr_split_of_mu_le {X U : Type}
    [AddCommGroup X] [Module B X] [Finite X]
    [AddCommGroup U] [Module B U] [Finite U]
    (hX : IsIndec B X) (f : X →ₗ[B] U) (hf : Function.Injective f)
    (hmu : mu B U ≤ mu B X) :
    ∃ r : U →ₗ[B] X, r.comp f = LinearMap.id := by
  obtain ⟨t, W, hWind, ⟨e⟩⟩ := exists_indec_decomp (B := B) (mlen B U) U le_rfl
  have hWmu : ∀ i : Fin t, mu B (W i) ≤ mu B X := fun i =>
    (mu_mono_of_injective (W i).subtype (Submodule.subtype_injective _)).trans hmu
  obtain ⟨i, hbij⟩ := gr_main_property (mlen B X) X hX le_rfl t (fun i => (W i : Type))
    hWind (e.toLinearMap.comp f) (e.injective.comp hf) hWmu
  let q : W i ≃ₗ[B] X :=
    (LinearEquiv.ofBijective ((LinearMap.proj i).comp (e.toLinearMap.comp f)) hbij).symm
  refine ⟨q.toLinearMap.comp ((LinearMap.proj i).comp e.toLinearMap), ?_⟩
  ext x
  exact (LinearEquiv.ofBijective ((LinearMap.proj i).comp (e.toLinearMap.comp f)) hbij).symm_apply_apply x

end GabrielRoiter

/-! ### Section 5: Tensor-free Auslander-Reiten right almost split sequences -/

section AuslanderReiten

/-- A finite projective module: a direct summand of a finite free module. -/
private def IsFinProj (B : Type) [Ring B] (P : Type) [AddCommGroup P] [Module B P] : Prop :=
  ∃ (k : ℕ) (i : P →ₗ[B] (Fin k → B)) (p : (Fin k → B) →ₗ[B] P), p.comp i = LinearMap.id

private lemma isFinProj_of_retract {B : Type} [Ring B] {P Q : Type}
    [AddCommGroup P] [Module B P] [AddCommGroup Q] [Module B Q]
    (i : Q →ₗ[B] P) (p : P →ₗ[B] Q) (hpi : p.comp i = LinearMap.id)
    (hP : IsFinProj B P) : IsFinProj B Q := by
  obtain ⟨k, i₀, p₀, h₀⟩ := hP
  refine ⟨k, i₀.comp i, p.comp p₀, ?_⟩
  ext x
  change p (p₀ (i₀ (i x))) = x
  have h1 : p₀ (i₀ (i x)) = i x := congrArg (fun L : P →ₗ[B] P => L (i x)) h₀
  rw [h1]
  exact congrArg (fun L : Q →ₗ[B] Q => L x) hpi

private lemma isFinProj_of_equiv {B : Type} [Ring B] {P Q : Type}
    [AddCommGroup P] [Module B P] [AddCommGroup Q] [Module B Q]
    (e : P ≃ₗ[B] Q) (hP : IsFinProj B P) : IsFinProj B Q :=
  isFinProj_of_retract e.symm.toLinearMap e.toLinearMap (by ext x; simp) hP

private lemma isFinProj_fin_fun (B : Type) [Ring B] (k : ℕ) : IsFinProj B (Fin k → B) :=
  ⟨k, LinearMap.id, LinearMap.id, rfl⟩

private lemma fin_fun_eq_sum_single {B : Type} [Ring B] {k : ℕ} (v : Fin k → B) :
    v = ∑ j : Fin k, v j • LinearMap.single B (fun _ => B) j 1 := by
  ext j
  simp [Finset.sum_apply, Pi.smul_apply, LinearMap.single_apply, Pi.single_apply,
    mul_ite, mul_one, mul_zero]

private lemma split_epi_of_isFinProj {B : Type} [Ring B] {P M : Type}
    [AddCommGroup P] [Module B P] [AddCommGroup M] [Module B M]
    (hP : IsFinProj B P) {q : M →ₗ[B] P} (hq : Function.Surjective q) :
    ∃ s : P →ₗ[B] M, q.comp s = LinearMap.id := by
  obtain ⟨k, i, p, hpi⟩ := hP
  let liftVal : Fin k → M := fun j => Classical.choose (hq (p (LinearMap.single B (fun _ => B) j 1)))
  have hliftVal : ∀ j : Fin k, q (liftVal j) = p (LinearMap.single B (fun _ => B) j 1) :=
    fun j => Classical.choose_spec (hq (p (LinearMap.single B (fun _ => B) j 1)))
  let lift : (Fin k → B) →ₗ[B] M :=
    { toFun := fun v => ∑ j : Fin k, v j • liftVal j
      map_add' := fun u v => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun b v => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  have hqlift : q.comp lift = p := by
    refine LinearMap.ext fun v => ?_
    change q (∑ j : Fin k, v j • liftVal j) = p v
    rw [map_sum]
    conv_rhs => rw [fin_fun_eq_sum_single v, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, hliftVal j, map_smul]
  refine ⟨lift.comp i, ?_⟩
  rw [← LinearMap.comp_assoc, hqlift, hpi]

/-- Wrapper for the ring-dual `P* = Hom_B(P, B)` as a left `Bᵐᵒᵖ`-module. -/
private structure PStar (B : Type) [Ring B] (P : Type) [AddCommGroup P] [Module B P] where
  toFun : P →ₗ[B] B

private def pStarEquiv (B : Type) [Ring B] (P : Type) [AddCommGroup P] [Module B P] :
    PStar B P ≃ (P →ₗ[B] B) where
  toFun := PStar.toFun
  invFun := PStar.mk
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private instance instAddCommGroupPStar (B : Type) [Ring B] (P : Type) [AddCommGroup P] [Module B P] :
    AddCommGroup (PStar B P) :=
  (pStarEquiv B P).addCommGroup

private instance instFinitePStar (B : Type) [Ring B] [Finite B] (P : Type)
    [AddCommGroup P] [Module B P] [Finite P] : Finite (PStar B P) := by
  have : Finite (P →ₗ[B] B) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  exact Finite.of_equiv (P →ₗ[B] B) (pStarEquiv B P).symm

private instance instModulePStar (B : Type) [Ring B] (P : Type) [AddCommGroup P] [Module B P] :
    Module Bᵐᵒᵖ (PStar B P) where
  smul b φ := ⟨{
    toFun := fun x => φ.toFun x * MulOpposite.unop b
    map_add' := fun x y => by rw [map_add, add_mul]
    map_smul' := fun c x => by
      simp only [RingHom.id_apply, map_smul, smul_eq_mul, mul_assoc] }⟩
  one_smul φ := by
    apply (pStarEquiv B P).injective
    ext x
    change φ.toFun x * (1 : B) = φ.toFun x
    rw [mul_one]
  mul_smul a b φ := by
    apply (pStarEquiv B P).injective
    ext x
    change φ.toFun x * (MulOpposite.unop b * MulOpposite.unop a) =
      (φ.toFun x * MulOpposite.unop b) * MulOpposite.unop a
    rw [mul_assoc]
  smul_zero a := by
    apply (pStarEquiv B P).injective
    ext x
    change (0 : B) * MulOpposite.unop a = 0
    rw [zero_mul]
  smul_add a φ ψ := by
    apply (pStarEquiv B P).injective
    ext x
    change (φ.toFun x + ψ.toFun x) * MulOpposite.unop a =
      φ.toFun x * MulOpposite.unop a + ψ.toFun x * MulOpposite.unop a
    rw [add_mul]
  add_smul a b φ := by
    apply (pStarEquiv B P).injective
    ext x
    change φ.toFun x * (MulOpposite.unop a + MulOpposite.unop b) =
      φ.toFun x * MulOpposite.unop a + φ.toFun x * MulOpposite.unop b
    rw [mul_add]
  zero_smul φ := by
    apply (pStarEquiv B P).injective
    ext x
    change φ.toFun x * (0 : B) = 0
    rw [mul_zero]

private def pStarMap {B : Type} [Ring B] {P Q : Type}
    [AddCommGroup P] [Module B P] [AddCommGroup Q] [Module B Q]
    (f : P →ₗ[B] Q) : PStar B Q →ₗ[Bᵐᵒᵖ] PStar B P where
  toFun φ := ⟨φ.toFun.comp f⟩
  map_add' _ _ := by
    apply (pStarEquiv B P).injective
    ext x; rfl
  map_smul' _ _ := by
    apply (pStarEquiv B P).injective
    ext x; rfl

private def pStarRingEquiv (B : Type) [Ring B] : PStar B B ≃ₗ[Bᵐᵒᵖ] Bᵐᵒᵖ where
  toFun φ := MulOpposite.op (φ.toFun 1)
  map_add' _ _ := rfl
  map_smul' b φ := by
    change MulOpposite.op (φ.toFun 1 * MulOpposite.unop b) = b * MulOpposite.op (φ.toFun 1)
    rw [MulOpposite.op_mul, MulOpposite.op_unop]
  invFun x := ⟨{
    toFun := fun c => c * MulOpposite.unop x
    map_add' := fun c₁ c₂ => add_mul c₁ c₂ _
    map_smul' := fun c₁ c₂ => by simp [smul_eq_mul, mul_assoc] }⟩
  left_inv φ := by
    apply (pStarEquiv B B).injective
    refine LinearMap.ext fun c => ?_
    change c * φ.toFun 1 = φ.toFun c
    have := φ.toFun.map_smul c (1 : B)
    simpa [smul_eq_mul] using this.symm
  right_inv x := by
    change MulOpposite.op ((1 : B) * MulOpposite.unop x) = x
    rw [one_mul, MulOpposite.op_unop]

private def pStarPiEquiv {B : Type} [Ring B] {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : ι → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module B (M i)] :
    PStar B ((i : ι) → M i) ≃ₗ[Bᵐᵒᵖ] ((i : ι) → PStar B (M i)) where
  toFun φ i := ⟨φ.toFun.comp (LinearMap.single B M i)⟩
  map_add' _ _ := funext fun i => by apply (pStarEquiv B (M i)).injective; ext x; rfl
  map_smul' _ _ := funext fun i => by apply (pStarEquiv B (M i)).injective; ext x; rfl
  invFun g := ⟨{
    toFun := fun v => ∑ i : ι, (g i).toFun (v i)
    map_add' := fun u v => by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
    map_smul' := fun b v => by
      simp only [Pi.smul_apply, map_smul, smul_eq_mul, RingHom.id_apply, Finset.mul_sum] }⟩
  left_inv φ := by
    apply (pStarEquiv B _).injective
    refine LinearMap.ext fun v => ?_
    change ∑ i : ι, φ.toFun (LinearMap.single B M i (v i)) = φ.toFun v
    rw [← map_sum]
    congr 1
    ext j
    simp [Finset.sum_apply, LinearMap.single_apply]
  right_inv g := by
    funext i
    apply (pStarEquiv B (M i)).injective
    refine LinearMap.ext fun x => ?_
    change ∑ j : ι, (g j).toFun (LinearMap.single B M i x j) = (g i).toFun x
    rw [Finset.sum_eq_single i]
    · simp [LinearMap.single_apply]
    · intro j _ hji
      simp [LinearMap.single_apply, hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma indec_finProj_retract_ring {B : Type} [Ring B] {Q : Type}
    [AddCommGroup Q] [Module B Q] [Finite Q]
    (hQind : IsIndec B Q) (hQproj : IsFinProj B Q) :
    ∃ (i : Q →ₗ[B] B) (p : B →ₗ[B] Q), p.comp i = LinearMap.id := by
  classical
  have : Nontrivial Q := hQind.1
  have hloc := isLocalEnd_of_isIndec hQind
  obtain ⟨k, i₀, p₀, hpi⟩ := hQproj
  let term : Fin k → (Q →ₗ[B] Q) := fun j =>
    (p₀.comp (LinearMap.single B (fun _ => B) j)).comp ((LinearMap.proj j).comp i₀)
  have hsum : (∑ j : Fin k, term j : Q →ₗ[B] Q) = LinearMap.id := by
    ext x
    simp only [LinearMap.coe_sum, Finset.sum_apply, term, LinearMap.comp_apply,
      LinearMap.proj_apply, LinearMap.id_apply]
    rw [← map_sum]
    have hvec : (∑ j : Fin k, LinearMap.single B (fun _ => B) j (i₀ x j)) = i₀ x := by
      ext j
      simp [Finset.sum_apply, LinearMap.single_apply]
    rw [hvec]
    exact congrArg (fun L : Q →ₗ[B] Q => L x) hpi
  have hinj : Function.Injective (∑ j : Fin k, term j : Q →ₗ[B] Q) := by
    rw [hsum]; exact Function.injective_id
  obtain ⟨j, _, hj_inj⟩ := isLocalEnd_finset_sum hloc Finset.univ term hinj
  have hj_bij := end_bijective_of_injective (term j) hj_inj
  let e : Q ≃ₗ[B] Q := LinearEquiv.ofBijective (term j) hj_bij
  refine ⟨(LinearMap.proj j).comp i₀, e.symm.toLinearMap.comp (p₀.comp (LinearMap.single B (fun _ => B) j)), ?_⟩
  ext x
  exact e.symm_apply_apply x

private lemma mlen_le_ring_of_indec_finProj {B : Type} [Ring B] [Finite B] {Q : Type}
    [AddCommGroup Q] [Module B Q] [Finite Q]
    (hQind : IsIndec B Q) (hQproj : IsFinProj B Q) :
    mlen B Q ≤ mlen B B := by
  obtain ⟨i, p, hpi⟩ := indec_finProj_retract_ring hQind hQproj
  have hinj : Function.Injective i := Function.HasLeftInverse.injective ⟨p, fun x =>
    congrArg (fun L : Q →ₗ[B] Q => L x) hpi⟩
  exact mlen_le_of_injective i hinj

private lemma mlen_pStar_le_ringOp_of_indec_finProj {B : Type} [Ring B] [Finite B] {Q : Type}
    [AddCommGroup Q] [Module B Q] [Finite Q]
    (hQind : IsIndec B Q) (hQproj : IsFinProj B Q) :
    mlen Bᵐᵒᵖ (PStar B Q) ≤ mlen Bᵐᵒᵖ Bᵐᵒᵖ := by
  have : Finite Bᵐᵒᵖ := finite_mulOpposite
  obtain ⟨i, p, hpi⟩ := indec_finProj_retract_ring hQind hQproj
  have hcomp : (pStarMap i).comp (pStarMap p) = LinearMap.id := by
    refine LinearMap.ext fun φ => ?_
    apply (pStarEquiv B Q).injective
    refine LinearMap.ext fun x => ?_
    change φ.toFun (p (i x)) = φ.toFun x
    have hx : p (i x) = x := congrArg (fun L : Q →ₗ[B] Q => L x) hpi
    rw [hx]
  have hinj : Function.Injective (pStarMap p) := Function.HasLeftInverse.injective
    ⟨pStarMap i, fun φ => congrArg (fun L : PStar B Q →ₗ[Bᵐᵒᵖ] PStar B Q => L φ) hcomp⟩
  have hle := mlen_le_of_injective (pStarMap p) hinj
  rw [mlen_eq_of_equiv (pStarRingEquiv B)] at hle
  exact hle

private lemma exists_min_proj_cover {B : Type} [Ring B] [Finite B]
    (M : Type) [AddCommGroup M] [Module B M] [Finite M] :
    ∃ (P : Type) (_ : AddCommGroup P) (_ : Module B P) (_ : Finite P),
      IsFinProj B P ∧
      (∃ p : P →ₗ[B] M, Function.Surjective p) ∧
      mlen B P ≤ mlen B B * mlen B M ∧
      mlen Bᵐᵒᵖ (PStar B P) ≤ mlen Bᵐᵒᵖ Bᵐᵒᵖ * mlen B M := by
  classical
  have : Finite Bᵐᵒᵖ := finite_mulOpposite
  let F := Fin (Nat.card M) → B
  let eM : Fin (Nat.card M) ≃ M :=
    let _ : Fintype M := Fintype.ofFinite M
    (Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm)).symm
  let pF : (Fin (Nat.card M) → B) →ₗ[B] M :=
    { toFun := fun v => ∑ j : Fin (Nat.card M), v j • eM j
      map_add' := fun u v => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun b v => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  have hpF : Function.Surjective pF := fun x => by
    refine ⟨LinearMap.single B (fun _ => B) (eM.symm x) 1, ?_⟩
    change ∑ j : Fin (Nat.card M), LinearMap.single B (fun _ => B) (eM.symm x) 1 j • eM j = x
    rw [Finset.sum_eq_single (eM.symm x)]
    · simp [LinearMap.single_apply]
    · intro j _ hj; simp [LinearMap.single_apply, hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hex : ∃ n : ℕ, ∃ (U : Submodule B (Fin (Nat.card M) → B)),
      IsFinProj B U ∧ (∃ p : U →ₗ[B] M, Function.Surjective p) ∧ Nat.card U = n :=
    ⟨Nat.card (⊤ : Submodule B (Fin (Nat.card M) → B)), ⊤,
      isFinProj_of_equiv Submodule.topEquiv.symm (isFinProj_fin_fun B (Nat.card M)),
      ⟨pF.comp Submodule.topEquiv.toLinearMap, hpF.comp Submodule.topEquiv.surjective⟩, rfl⟩
  let n₀ := Nat.find hex
  obtain ⟨U, hUproj, ⟨p, hp⟩, hUcard⟩ := Nat.find_spec hex
  obtain ⟨r, Q, hQind, ⟨e⟩⟩ := exists_indec_decomp (B := B) (mlen B U) U le_rfl
  have hQproj : ∀ i : Fin r, IsFinProj B (Q i) := fun i =>
    isFinProj_of_retract
      (e.symm.toLinearMap.comp (LinearMap.single B (fun j => (Q j : Type)) i))
      ((LinearMap.proj i).comp e.toLinearMap)
      (LinearMap.ext fun x => by simp) hUproj
  have hr_le : r ≤ mlen B M := by
    let im : Fin r → Submodule B M := fun i =>
      LinearMap.range (p.comp (e.symm.toLinearMap.comp (LinearMap.single B (fun j => (Q j : Type)) i)))
    let chain : ℕ → Submodule B M := fun k => ⨆ (i : Fin r) (_ : i.1 < k), im i
    have hchain_mono : ∀ k : ℕ, k < r → chain k < chain (k + 1) := by
      intro k hk
      refine lt_of_le_of_ne ?_ ?_
      · refine iSup_le fun i => iSup_le fun hi => ?_
        exact le_iSup₂_of_le i (Nat.lt_succ_of_lt hi) le_rfl
      · intro heq
        let i₀ : Fin r := ⟨k, hk⟩
        have him_le : im i₀ ≤ chain k := by
          rw [heq]
          exact le_iSup₂_of_le i₀ (Nat.lt_succ_self k) le_rfl
        let U' : Submodule B U := LinearMap.ker ((LinearMap.proj i₀).comp e.toLinearMap)
        let U'' : Submodule B F := U'.map U.subtype
        have eU'U'' : U' ≃ₗ[B] U'' :=
          (LinearEquiv.ofInjective (U.subtype.comp U'.subtype)
            ((Submodule.subtype_injective U).comp (Submodule.subtype_injective U'))).trans
            (LinearEquiv.ofEq _ _ (by ext y; simp [U'', Submodule.mem_map]))
        let kill : U →ₗ[B] U' :=
          { toFun := fun u =>
              ⟨e.symm (Function.update (e u) i₀ 0), by
                rw [LinearMap.mem_ker]
                change (e (e.symm (Function.update (e u) i₀ 0))) i₀ = 0
                rw [e.apply_symm_apply, Function.update_self]⟩
            map_add' := fun u v => Subtype.ext (by
              change e.symm (Function.update (e (u + v)) i₀ 0) =
                e.symm (Function.update (e u) i₀ 0) + e.symm (Function.update (e v) i₀ 0)
              rw [← map_add]
              congr 1; ext j
              by_cases hj : j = i₀
              · subst hj; simp
              · simp [hj])
            map_smul' := fun b u => Subtype.ext (by
              change e.symm (Function.update (e (b • u)) i₀ 0) =
                b • e.symm (Function.update (e u) i₀ 0)
              rw [← map_smul]
              congr 1; ext j
              by_cases hj : j = i₀
              · subst hj; simp
              · simp [hj]) }
        have hret : kill.comp U'.subtype = LinearMap.id := by
          refine LinearMap.ext fun u => ?_
          apply Subtype.ext
          change e.symm (Function.update (e u.1) i₀ 0) = u.1
          apply e.injective
          rw [e.apply_symm_apply]
          funext j
          by_cases hj : j = i₀
          · subst hj
            have h0 : (e u.1) i₀ = 0 := u.2
            simp [h0]
          · simp [hj]
        have hU'proj : IsFinProj B U' := isFinProj_of_retract U'.subtype kill hret hUproj
        have hU''proj : IsFinProj B U'' := isFinProj_of_equiv eU'U'' hU'proj
        have hsurjU' : Function.Surjective (p.comp U'.subtype) := by
          intro m
          obtain ⟨u, rfl⟩ := hp m
          have hmem_im : p (e.symm (LinearMap.single B (fun j => (Q j : Type)) i₀ (e u i₀))) ∈ chain k :=
            him_le ⟨e u i₀, rfl⟩
          have hchain_le : chain k ≤ LinearMap.range (p.comp U'.subtype) := by
            refine iSup_le fun i => iSup_le fun hi => ?_
            rintro _ ⟨q, rfl⟩
            have hne : i ≠ i₀ := fun h => by
              have : i.1 = k := congrArg Fin.val h
              omega
            refine ⟨⟨e.symm (LinearMap.single B (fun j => (Q j : Type)) i q), ?_⟩, rfl⟩
            rw [LinearMap.mem_ker]
            change (e (e.symm (LinearMap.single B (fun j => (Q j : Type)) i q))) i₀ = 0
            rw [e.apply_symm_apply, LinearMap.single_apply, Pi.single_eq_of_ne hne.symm]
          obtain ⟨w, hw⟩ := hchain_le hmem_im
          refine ⟨kill u + w, ?_⟩
          change p ((kill u).1 + w.1) = p u
          rw [map_add]
          have hw' : p w.1 = p (e.symm (LinearMap.single B (fun j => (Q j : Type)) i₀ (e u i₀))) := hw
          rw [hw']
          have hdecomp_u : u = (kill u).1 +
              e.symm (LinearMap.single B (fun j => (Q j : Type)) i₀ (e u i₀)) := by
            apply e.injective
            rw [map_add]
            change e u = e (e.symm (Function.update (e u) i₀ 0)) +
              e (e.symm (LinearMap.single B (fun j => (Q j : Type)) i₀ (e u i₀)))
            rw [e.apply_symm_apply, e.apply_symm_apply]
            ext j
            by_cases hj : j = i₀
            · subst hj; simp [LinearMap.single_apply]
            · simp [hj, LinearMap.single_apply]
          conv_rhs => rw [hdecomp_u, map_add]
        have hsurjU'' : Function.Surjective ((p.comp U'.subtype).comp eU'U''.symm.toLinearMap) :=
          hsurjU'.comp eU'U''.symm.surjective
        have hlt_card : Nat.card U'' < Nat.card U := by
          rw [← Nat.card_congr eU'U''.toEquiv]
          have hinj : Function.Injective U'.subtype := Submodule.subtype_injective U'
          refine lt_of_le_of_ne (Nat.card_le_card_of_injective _ hinj) ?_
          intro hceq
          have hbij := bijective_of_injective_of_card_eq hinj hceq
          have : Nontrivial (Q i₀) := (hQind i₀).1
          obtain ⟨q, hq⟩ := exists_ne (0 : Q i₀)
          let u₀ : U := e.symm (LinearMap.single B (fun j => (Q j : Type)) i₀ q)
          obtain ⟨w, hw⟩ := hbij.2 u₀
          have h0 : (e u₀) i₀ = 0 := hw ▸ w.2
          have hq0 : q = 0 := by
            have : (e u₀) i₀ = q := by
              change (e (e.symm (LinearMap.single B (fun j => (Q j : Type)) i₀ q))) i₀ = q
              rw [e.apply_symm_apply, LinearMap.single_apply, Pi.single_eq_same]
            exact this.symm.trans h0
          exact hq hq0
        exact Nat.find_min hex (hUcard ▸ hlt_card) ⟨U'', hU''proj, ⟨_, hsurjU''⟩, rfl⟩
    have hstep : ∀ k : ℕ, k ≤ r → k ≤ mlen B (chain k) := by
      intro k hk
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have hlt := mlen_submodule_lt_of_lt (hchain_mono k (by omega))
        have := ih (by omega)
        omega
    have hle1 := hstep r le_rfl
    have hle2 : mlen B (chain r) ≤ mlen B M :=
      mlen_le_of_injective (chain r).subtype (Submodule.subtype_injective _)
    omega
  refine ⟨U, inferInstance, inferInstance, inferInstance, hUproj, ⟨p, hp⟩, ?_, ?_⟩
  · calc mlen B U = mlen B ((i : Fin r) → Q i) := mlen_eq_of_equiv e
    _ = ∑ i : Fin r, mlen B (Q i) := mlen_pi (fun i => (Q i : Type))
    _ ≤ ∑ _i : Fin r, mlen B B := Finset.sum_le_sum fun i _ =>
        mlen_le_ring_of_indec_finProj (hQind i) (hQproj i)
    _ = r * mlen B B := by simp
    _ = mlen B B * r := mul_comm _ _
    _ ≤ mlen B B * mlen B M := Nat.mul_le_mul_left _ hr_le
  · let eStar : PStar B U ≃ₗ[Bᵐᵒᵖ] ((i : Fin r) → PStar B (Q i)) :=
      { toFun := fun φ => pStarPiEquiv (fun i => (Q i : Type)) (pStarMap e.symm.toLinearMap φ)
        map_add' := fun _ _ => by simp
        map_smul' := fun _ _ => by simp
        invFun := fun g => pStarMap e.toLinearMap ((pStarPiEquiv (fun i => (Q i : Type))).symm g)
        left_inv := fun φ => by
          dsimp
          rw [LinearEquiv.symm_apply_apply]
          apply (pStarEquiv B U).injective
          refine LinearMap.ext fun u => ?_
          change φ.toFun (e.symm (e u)) = φ.toFun u
          rw [e.symm_apply_apply]
        right_inv := fun g => by
          dsimp
          have h1 : pStarMap e.symm.toLinearMap (pStarMap e.toLinearMap
              ((pStarPiEquiv (fun i => (Q i : Type))).symm g)) =
              (pStarPiEquiv (fun i => (Q i : Type))).symm g := by
            apply (pStarEquiv B _).injective
            refine LinearMap.ext fun v => ?_
            change ((pStarPiEquiv (fun i => (Q i : Type))).symm g).toFun (e (e.symm v)) =
              ((pStarPiEquiv (fun i => (Q i : Type))).symm g).toFun v
            rw [e.apply_symm_apply]
          rw [h1, LinearEquiv.apply_symm_apply] }
    calc mlen Bᵐᵒᵖ (PStar B U) = mlen Bᵐᵒᵖ ((i : Fin r) → PStar B (Q i)) :=
        mlen_eq_of_equiv eStar
    _ = ∑ i : Fin r, mlen Bᵐᵒᵖ (PStar B (Q i)) := mlen_pi (fun i => PStar B (Q i))
    _ ≤ ∑ _i : Fin r, mlen Bᵐᵒᵖ Bᵐᵒᵖ := Finset.sum_le_sum fun i _ =>
        mlen_pStar_le_ringOp_of_indec_finProj (hQind i) (hQproj i)
    _ = r * mlen Bᵐᵒᵖ Bᵐᵒᵖ := by simp
    _ = mlen Bᵐᵒᵖ Bᵐᵒᵖ * r := mul_comm _ _
    _ ≤ mlen Bᵐᵒᵖ Bᵐᵒᵖ * mlen B M := Nat.mul_le_mul_left _ hr_le

/-! #### Tensor-free natural map `theta : D(Hom_B(P, W)) -> Hom_B(W, D(P*))` -/

private def rank1 {B : Type} [Ring B] {P W : Type}
    [AddCommGroup P] [Module B P] [AddCommGroup W] [Module B W]
    (φ : PStar B P) (w : W) : P →ₗ[B] W where
  toFun x := φ.toFun x • w
  map_add' x y := by rw [map_add, add_smul]
  map_smul' b x := by simp only [RingHom.id_apply, map_smul, smul_eq_mul, mul_smul]

private def theta {B : Type} [Ring B] {N : ℕ} (P W : Type)
    [AddCommGroup P] [Module B P] [AddCommGroup W] [Module B W] :
    ((P →ₗ[B] W) →+ ZMod N) →+ (W →ₗ[B] DualOp B N (PStar B P)) where
  toFun η :=
    { toFun := fun w => ⟨{
        toFun := fun φ => η (rank1 φ w)
        map_zero' := by
          have h0 : rank1 (0 : PStar B P) w = 0 := LinearMap.ext fun x => by
            change (0 : B) • w = 0
            exact zero_smul B w
          rw [h0, map_zero]
        map_add' := fun φ ψ => by
          have hadd : rank1 (φ + ψ) w = rank1 φ w + rank1 ψ w := by
            ext x; change (φ.toFun x + ψ.toFun x) • w = φ.toFun x • w + ψ.toFun x • w
            rw [add_smul]
          rw [hadd, map_add] }⟩
      map_add' := fun w₁ w₂ => by
        apply (dualOpEquivHom B N _).injective
        ext φ
        have hadd : rank1 φ (w₁ + w₂) = rank1 φ w₁ + rank1 φ w₂ := by
          ext x; simp [rank1, smul_add]
        change η (rank1 φ (w₁ + w₂)) = η (rank1 φ w₁) + η (rank1 φ w₂)
        rw [hadd, map_add]
      map_smul' := fun b w => by
        apply (dualOpEquivHom B N _).injective
        ext φ
        have hsmul : rank1 φ (b • w) = rank1 (MulOpposite.op b • φ) w := by
          ext x
          change φ.toFun x • (b • w) = (φ.toFun x * b) • w
          rw [mul_smul]
        change η (rank1 φ (b • w)) = η (rank1 (MulOpposite.op b • φ) w)
        rw [hsmul] }
  map_zero' := by
    ext w
    apply (dualOpEquivHom B N _).injective
    ext φ; rfl
  map_add' _ _ := by
    ext w
    apply (dualOpEquivHom B N _).injective
    ext φ; rfl

private def compRightAddHom {B : Type} [Ring B] {P₁ P₀ W : Type}
    [AddCommGroup P₁] [Module B P₁] [AddCommGroup P₀] [Module B P₀]
    [AddCommGroup W] [Module B W] (u : P₁ →ₗ[B] P₀) :
    (P₀ →ₗ[B] W) →+ (P₁ →ₗ[B] W) where
  toFun f := f.comp u
  map_zero' := by ext x; simp
  map_add' _ _ := by ext x; simp

private def compLeftAddHom {B : Type} [Ring B] {P W₁ W₂ : Type}
    [AddCommGroup P] [Module B P] [AddCommGroup W₁] [Module B W₁]
    [AddCommGroup W₂] [Module B W₂] (h : W₁ →ₗ[B] W₂) :
    (P →ₗ[B] W₁) →+ (P →ₗ[B] W₂) where
  toFun f := h.comp f
  map_zero' := by ext x; simp
  map_add' _ _ := by ext x; simp

private lemma theta_natural_P {B : Type} [Ring B] {N : ℕ} {P₁ P₀ W : Type}
    [AddCommGroup P₁] [Module B P₁] [AddCommGroup P₀] [Module B P₀]
    [AddCommGroup W] [Module B W]
    (u : P₁ →ₗ[B] P₀) (η : (P₁ →ₗ[B] W) →+ ZMod N) :
    (dualOpMap (N := N) (pStarMap u)).comp (theta P₁ W η) =
      theta P₀ W (η.comp (compRightAddHom u)) := by
  ext w
  apply (dualOpEquivHom B N _).injective
  ext φ
  rfl

private lemma theta_natural_W {B : Type} [Ring B] {N : ℕ} {P W₁ W₂ : Type}
    [AddCommGroup P] [Module B P] [AddCommGroup W₁] [Module B W₁]
    [AddCommGroup W₂] [Module B W₂]
    (h : W₁ →ₗ[B] W₂) (η : (P →ₗ[B] W₂) →+ ZMod N) :
    (theta P W₂ η).comp h = theta P W₁ (η.comp (compLeftAddHom h)) := by
  ext w
  apply (dualOpEquivHom B N _).injective
  ext φ
  have hr : rank1 φ (h w) = h.comp (rank1 φ w) := by
    ext x; simp [rank1, map_smul]
  change η (rank1 φ (h w)) = η (h.comp (rank1 φ w))
  rw [hr]

private lemma theta_bijective_fin_fun {B : Type} [Ring B] {N : ℕ} (k : ℕ) (W : Type)
    [AddCommGroup W] [Module B W] :
    Function.Bijective (theta (B := B) (N := N) (Fin k → B) W) := by
  classical
  let inv : (W →ₗ[B] DualOp B N (PStar B (Fin k → B))) → (((Fin k → B) →ₗ[B] W) →+ ZMod N) :=
    fun F =>
      { toFun := fun f =>
          ∑ j : Fin k, (F (f (LinearMap.single B (fun _ => B) j 1))).toFun ⟨LinearMap.proj j⟩
        map_zero' := by
          simp only [LinearMap.zero_apply, map_zero]
          exact Finset.sum_const_zero
        map_add' := fun f g => by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          change (F (f _ + g _)).toFun _ = (F (f _)).toFun _ + (F (g _)).toFun _
          rw [map_add]; rfl }
  refine Function.bijective_iff_has_inverse.mpr ⟨inv, ?_, ?_⟩
  · intro η
    ext f
    change ∑ j : Fin k, η (rank1 ⟨LinearMap.proj j⟩ (f (LinearMap.single B (fun _ => B) j 1))) = η f
    rw [← map_sum]
    congr 1
    refine LinearMap.ext fun v => ?_
    change (∑ j : Fin k, rank1 ⟨LinearMap.proj j⟩ (f (LinearMap.single B (fun _ => B) j 1))) v = f v
    rw [LinearMap.sum_apply]
    conv_rhs => rw [fin_fun_eq_sum_single v, map_sum]
    refine Finset.sum_congr rfl fun j _ => by
      change v j • f (LinearMap.single B (fun _ => B) j 1) = f (v j • LinearMap.single B (fun _ => B) j 1)
      exact (map_smul f (v j) _).symm
  · intro F
    refine LinearMap.ext fun w => ?_
    apply (dualOpEquivHom B N _).injective
    ext φ
    change ∑ j : Fin k, (F (φ.toFun (LinearMap.single B (fun _ => B) j 1) • w)).toFun
      ⟨LinearMap.proj j⟩ = (F w).toFun φ
    have hterm : ∀ j : Fin k,
        (F (φ.toFun (LinearMap.single B (fun _ => B) j 1) • w)).toFun ⟨LinearMap.proj j⟩ =
        (F w).toFun (MulOpposite.op (φ.toFun (LinearMap.single B (fun _ => B) j 1)) •
          ⟨LinearMap.proj j⟩) := fun j => by
      rw [map_smul]; rfl
    simp_rw [hterm]
    rw [← map_sum]
    congr 1
    apply (pStarEquiv B _).injective
    refine LinearMap.ext fun v => ?_
    have hsum_apply : ∀ s : Finset (Fin k),
        ((∑ j ∈ s, MulOpposite.op (φ.toFun (LinearMap.single B (fun _ => B) j 1)) •
          (⟨LinearMap.proj j⟩ : PStar B (Fin k → B))) : PStar B (Fin k → B)).toFun v =
        ∑ j ∈ s, v j * φ.toFun (LinearMap.single B (fun _ => B) j 1) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty, Finset.sum_empty]
        rfl
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        change (v a * φ.toFun (LinearMap.single B (fun _ => B) a 1)) +
          ((∑ j ∈ s, MulOpposite.op (φ.toFun (LinearMap.single B (fun _ => B) j 1)) •
            (⟨LinearMap.proj j⟩ : PStar B (Fin k → B))) : PStar B (Fin k → B)).toFun v = _
        rw [ih]
    change ((∑ j : Fin k, MulOpposite.op (φ.toFun (LinearMap.single B (fun _ => B) j 1)) •
      (⟨LinearMap.proj j⟩ : PStar B (Fin k → B))) : PStar B (Fin k → B)).toFun v = φ.toFun v
    rw [hsum_apply Finset.univ]
    conv_rhs => rw [fin_fun_eq_sum_single v, map_sum]
    refine Finset.sum_congr rfl fun j _ => by
      rw [map_smul, smul_eq_mul]

private lemma theta_bijective_finProj {B : Type} [Ring B] {N : ℕ} {P W : Type}
    [AddCommGroup P] [Module B P] [AddCommGroup W] [Module B W]
    (hP : IsFinProj B P) :
    Function.Bijective (theta (B := B) (N := N) P W) := by
  obtain ⟨k, i, p, hpi⟩ := hP
  have hbij := theta_bijective_fin_fun (B := B) (N := N) k W
  constructor
  · intro η₁ η₂ heq
    have h1 := congrArg (fun F => (dualOpMap (N := N) (pStarMap i)).comp F) heq
    rw [theta_natural_P i η₁, theta_natural_P i η₂] at h1
    have h2 : η₁.comp (compRightAddHom i) = η₂.comp (compRightAddHom i) := hbij.1 h1
    ext f
    have hf : f = (f.comp p).comp i := by
      refine LinearMap.ext fun x => ?_
      change f x = f (p (i x))
      have hx : p (i x) = x := congrArg (fun L : P →ₗ[B] P => L x) hpi
      rw [hx]
    rw [hf]
    exact congrArg (fun g : ((Fin k → B) →ₗ[B] W) →+ ZMod N => g (f.comp p)) h2
  · intro F
    obtain ⟨ζ, hζ⟩ := hbij.2 ((dualOpMap (N := N) (pStarMap i)).comp F)
    refine ⟨ζ.comp (compRightAddHom p), ?_⟩
    rw [← theta_natural_P p ζ, hζ]
    refine LinearMap.ext fun w => ?_
    apply (dualOpEquivHom B N _).injective
    ext φ
    change (F w).toFun ⟨(φ.toFun.comp p).comp i⟩ = (F w).toFun φ
    congr 1
    apply (pStarEquiv B P).injective
    refine LinearMap.ext fun x => ?_
    change φ.toFun (p (i x)) = φ.toFun x
    have hx : p (i x) = x := congrArg (fun L : P →ₗ[B] P => L x) hpi
    rw [hx]

/-! #### Direct construction of the right almost split sequence -/

private lemma exists_right_almost_split {B : Type} [Ring B] [Finite B] {N : ℕ} [NeZero N]
    (hBN : N = Nat.card B) {C : Type} [AddCommGroup C] [Module B C] [Finite C]
    (hCind : IsIndec B C) (hCnotProj : ¬ IsFinProj B C) :
    ∃ (E' : Type) (_ : AddCommGroup E') (_ : Module B E') (_ : Finite E') (v : E' →ₗ[B] C),
      (¬ ∃ s : C →ₗ[B] E', v.comp s = LinearMap.id) ∧
      (∀ (W : Type) [AddCommGroup W] [Module B W] [Finite W] (h : W →ₗ[B] C),
        (¬ ∃ s : C →ₗ[B] W, h.comp s = LinearMap.id) → ∃ u : W →ₗ[B] E', v.comp u = h) ∧
      mlen B E' ≤ mlen B C + mlen Bᵐᵒᵖ Bᵐᵒᵖ * (mlen B B - 1) * mlen B C := by
  classical
  have : Finite Bᵐᵒᵖ := finite_mulOpposite
  have : Nontrivial C := hCind.1
  have hlocC := isLocalEnd_of_isIndec hCind
  -- Step 1: Minimal projective presentation P₁ -d-> P₀ -p₀-> C -> 0
  obtain ⟨P₀, _, _, _, hP₀proj, ⟨p₀, hp₀⟩, hP₀len, _⟩ := exists_min_proj_cover (B := B) C
  let K₀ : Submodule B P₀ := LinearMap.ker p₀
  have hK₀add := mlen_eq_add_of_exact K₀.subtype p₀ (Submodule.subtype_injective K₀) hp₀
    (LinearMap.exact_subtype_ker_map p₀)
  have hK₀len : mlen B K₀ ≤ (mlen B B - 1) * mlen B C := by
    have hBpos : 1 ≤ mlen B B := by
      have : Nontrivial B := by
        obtain ⟨c, hc⟩ := exists_ne (0 : C)
        exact ⟨⟨0, 1, fun h01 => hc (by calc c = (1 : B) • c := (one_smul B c).symm
          _ = (0 : B) • c := by rw [h01]
          _ = 0 := zero_smul B c)⟩⟩
      exact (mlen_pos_iff B).mpr inferInstance
    have hmul : (mlen B B - 1) * mlen B C + mlen B C = mlen B B * mlen B C := by
      calc (mlen B B - 1) * mlen B C + mlen B C = (mlen B B - 1 + 1) * mlen B C := by ring
      _ = mlen B B * mlen B C := by rw [Nat.sub_add_cancel hBpos]
    omega
  obtain ⟨P₁, _, _, _, hP₁proj, ⟨p₁, hp₁⟩, _, hP₁star⟩ := exists_min_proj_cover (B := B) K₀
  let d : P₁ →ₗ[B] P₀ := K₀.subtype.comp p₁
  have hdp₀ : p₀.comp d = 0 := by
    ext x
    exact (p₁ x).2
  -- Step 2: Exact sequences 0 -> PStar C -> PStar P₀ -> L -> 0 and 0 -> L -> PStar P₁
  let L : Submodule Bᵐᵒᵖ (PStar B P₁) := LinearMap.range (pStarMap d)
  let q : PStar B P₀ →ₗ[Bᵐᵒᵖ] L :=
    { toFun := fun φ => ⟨pStarMap d φ, ⟨φ, rfl⟩⟩
      map_add' := fun _ _ => Subtype.ext (map_add (pStarMap d) _ _)
      map_smul' := fun b φ => Subtype.ext (map_smul (pStarMap d) b φ) }
  have hq_surj : Function.Surjective q := by rintro ⟨_, φ, rfl⟩; exact ⟨φ, rfl⟩
  have hp₀star_inj : Function.Injective (pStarMap p₀) := by
    intro φ₁ φ₂ heq
    apply (pStarEquiv B C).injective
    ext c
    obtain ⟨x, rfl⟩ := hp₀ c
    exact congrArg (fun ψ : PStar B P₀ => ψ.toFun x) heq
  have hex_star : Function.Exact (pStarMap p₀) q := by
    rw [LinearMap.exact_iff]
    ext φ
    constructor
    · intro hker
      have hd0 : ∀ x : P₁, φ.toFun (d x) = 0 := fun x =>
        congrArg (fun ψ : PStar B P₁ => ψ.toFun x) (congrArg Subtype.val hker)
      have hvan : ∀ y ∈ K₀, φ.toFun y = 0 := by
        intro y hy
        obtain ⟨x, hx⟩ := hp₁ ⟨y, hy⟩
        have hdx : d x = y := congrArg Subtype.val hx
        rw [← hdx]
        exact hd0 x
      let ψ : PStar B C := ⟨{
        toFun := fun c => φ.toFun (Classical.choose (hp₀ c))
        map_add' := fun c₁ c₂ => by
          have hdiff : Classical.choose (hp₀ (c₁ + c₂)) -
              (Classical.choose (hp₀ c₁) + Classical.choose (hp₀ c₂)) ∈ K₀ := by
            rw [LinearMap.mem_ker, map_sub, map_add, Classical.choose_spec (hp₀ (c₁ + c₂)),
              Classical.choose_spec (hp₀ c₁), Classical.choose_spec (hp₀ c₂), sub_self]
          have h0 := hvan _ hdiff
          rw [map_sub, map_add] at h0
          exact sub_eq_zero.mp h0
        map_smul' := fun b c => by
          have hdiff : Classical.choose (hp₀ (b • c)) - b • Classical.choose (hp₀ c) ∈ K₀ := by
            rw [LinearMap.mem_ker, map_sub, map_smul, Classical.choose_spec (hp₀ (b • c)),
              Classical.choose_spec (hp₀ c), sub_self]
          have h0 := hvan _ hdiff
          rw [map_sub, map_smul] at h0
          exact sub_eq_zero.mp h0 }⟩
      refine ⟨ψ, ?_⟩
      apply (pStarEquiv B P₀).injective
      ext x
      have hdiff : Classical.choose (hp₀ (p₀ x)) - x ∈ K₀ := by
        rw [LinearMap.mem_ker, map_sub, Classical.choose_spec (hp₀ (p₀ x)), sub_self]
      have h0 := hvan _ hdiff
      rw [map_sub] at h0
      exact sub_eq_zero.mp h0
    · rintro ⟨ψ, rfl⟩
      rw [LinearMap.mem_ker]
      apply Subtype.ext
      apply (pStarEquiv B P₁).injective
      ext x
      change ψ.toFun (p₀ (d x)) = 0
      have : p₀ (d x) = 0 := congrArg (fun L : P₁ →ₗ[B] C => L x) hdp₀
      rw [this, map_zero]
  -- Dualize via DualOp to left B-modules
  let γ : DualOp B N L →ₗ[B] DualOp B N (PStar B P₀) := dualOpMap (N := N) q
  let π : DualOp B N (PStar B P₀) →ₗ[B] DualOp B N (PStar B C) := dualOpMap (N := N) (pStarMap p₀)
  let β : DualOp B N (PStar B P₁) →ₗ[B] DualOp B N L := dualOpMap (N := N) L.subtype
  obtain ⟨hγ_inj, _, hγπ_ex⟩ := dualOpMap_exact hBN (pStarMap p₀) q hp₀star_inj hq_surj hex_star
  have hβ_surj : Function.Surjective β := by
    have : Finite (PStar B P₁ ⧸ L) := finite_quotient L
    exact (dualOpMap_exact hBN L.subtype L.mkQ (Submodule.subtype_injective L)
      (Submodule.mkQ_surjective L) (LinearMap.exact_subtype_mkQ L)).2.1
  have hγβ_eq : γ.comp β = dualOpMap (N := N) (pStarMap d) := by
    ext α
    apply (dualOpEquivHom B N _).injective
    ext φ; rfl
  -- Step 3: Build η₀ : End_B(C) ->+ ZMod N vanishing on non-injective endomorphisms with η₀(id) ≠ 0
  let J : AddSubgroup (C →ₗ[B] C) :=
    { carrier := {f | ¬ Function.Injective f}
      zero_mem' := fun h0 => by
        obtain ⟨c, hc⟩ := exists_ne (0 : C)
        exact hc (h0 (by simp))
      add_mem' := fun {f g} hf hg hfg => (hlocC f g hfg).elim hf hg
      neg_mem' := fun {f} hf hneg => hf fun x y hxy => hneg (by simp [hxy]) }
  have hid_notMem : (LinearMap.id : C →ₗ[B] C) ∉ J := fun h => h Function.injective_id
  let qJ : (C →ₗ[B] C) →+ (C →ₗ[B] C) ⧸ J := QuotientAddGroup.mk' J
  have : Finite (C →ₗ[B] C) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  have : Finite ((C →ₗ[B] C) ⧸ J) := Finite.of_surjective _ (QuotientAddGroup.mk'_surjective J)
  have hQ_ann : ∀ y : (C →ₗ[B] C) ⧸ J, N • y = 0 := by
    intro y
    obtain ⟨f, rfl⟩ := QuotientAddGroup.mk'_surjective J y
    rw [← map_nsmul]
    have hf0 : N • f = 0 := by
      ext c
      change N • f c = 0
      rw [hBN]
      exact module_ring_card_nsmul_eq_zero (f c)
    rw [hf0, map_zero]
  have hid_ne : qJ LinearMap.id ≠ 0 := fun h0 => hid_notMem ((QuotientAddGroup.eq_zero_iff _).mp h0)
  obtain ⟨ηbar, hηbar⟩ := zmod_separate hQ_ann hid_ne
  let η₀ : (C →ₗ[B] C) →+ ZMod N := ηbar.comp qJ
  have hη₀_id : η₀ LinearMap.id ≠ 0 := hηbar
  have hη₀_van : ∀ f : C →ₗ[B] C, ¬ Function.Injective f → η₀ f = 0 := fun f hf => by
    change ηbar (qJ f) = 0
    have h0 : qJ f = 0 := (QuotientAddGroup.eq_zero_iff f).mpr hf
    rw [h0, map_zero]
  -- Step 4: Extend η₀ along compRightAddHom p₀ : (C →ₗ[B] C) ↪ (P₀ →ₗ[B] C)
  have hp₀_cr_inj : Function.Injective (compRightAddHom (W := C) p₀) := by
    intro f₁ f₂ heq
    ext c
    obtain ⟨x, rfl⟩ := hp₀ c
    exact congrArg (fun L : P₀ →ₗ[B] C => L x) heq
  let K_cr : AddSubgroup (P₀ →ₗ[B] C) := (compRightAddHom (W := C) p₀).range
  let η_K : K_cr →+ ZMod N :=
    { toFun := fun y => η₀ (Classical.choose y.2)
      map_zero' := by
        have h0 : Classical.choose (0 : K_cr).2 = 0 :=
          hp₀_cr_inj (by rw [Classical.choose_spec (0 : K_cr).2, map_zero]; rfl)
        rw [h0, map_zero]
      map_add' := fun a b => by
        have hab : Classical.choose (a + b).2 = Classical.choose a.2 + Classical.choose b.2 := by
          apply hp₀_cr_inj
          rw [map_add, Classical.choose_spec (a + b).2, Classical.choose_spec a.2,
            Classical.choose_spec b.2]
          rfl
        rw [hab, map_add] }
  have : Finite (P₀ →ₗ[B] C) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  have hann_P₀C : ∀ f : P₀ →ₗ[B] C, N • f = 0 := fun f => by
    ext x
    change N • f x = 0
    rw [hBN]
    exact module_ring_card_nsmul_eq_zero (f x)
  obtain ⟨ηhat, hηhat⟩ := zmod_extend hann_P₀C K_cr η_K
  have hηhat_comp : ηhat.comp (compRightAddHom p₀) = η₀ := by
    ext f
    have hm : f.comp p₀ ∈ K_cr := ⟨f, rfl⟩
    change ηhat (f.comp p₀) = η₀ f
    rw [hηhat ⟨f.comp p₀, hm⟩]
    change η₀ (Classical.choose hm) = η₀ f
    rw [hp₀_cr_inj (Classical.choose_spec hm)]
  -- Step 5: Construct G₀ = theta P₀ C ηhat and lift along γ to g : C →ₗ[B] DualOp B N L
  let G₀ : C →ₗ[B] DualOp B N (PStar B P₀) := theta P₀ C ηhat
  have hπG₀ : π.comp G₀ = 0 := by
    have hnat := theta_natural_P (N := N) (W := C) p₀ ηhat
    change (dualOpMap (N := N) (pStarMap p₀)).comp (theta P₀ C ηhat) = 0
    rw [hnat, hηhat_comp]
    ext c
    apply (dualOpEquivHom B N _).injective
    ext φ
    change η₀ (rank1 φ c) = 0
    apply hη₀_van
    intro hinj
    have hbij := end_bijective_of_injective (rank1 φ c) hinj
    let e := LinearEquiv.ofBijective (rank1 φ c) hbij
    apply hCnotProj
    refine ⟨1,
      { toFun := fun y _ => φ.toFun y
        map_add' := fun _ _ => funext fun _ => map_add _ _ _
        map_smul' := fun b y => funext fun _ => map_smul _ _ _ },
      { toFun := fun v => e.symm (v 0 • c)
        map_add' := fun u v => by simp [add_smul, map_add]
        map_smul' := fun b v => by simp [smul_eq_mul, mul_smul, map_smul] },
      ?_⟩
    ext y
    exact e.symm_apply_apply y
  have hG₀_mem : ∀ c : C, G₀ c ∈ LinearMap.range γ := fun c => by
    rw [← LinearMap.exact_iff.mp hγπ_ex, LinearMap.mem_ker]
    exact congrArg (fun F : C →ₗ[B] DualOp B N (PStar B C) => F c) hπG₀
  let g : C →ₗ[B] DualOp B N L :=
    { toFun := fun c => Classical.choose (hG₀_mem c)
      map_add' := fun c₁ c₂ => hγ_inj (by
        calc γ (Classical.choose (hG₀_mem (c₁ + c₂))) = G₀ (c₁ + c₂) :=
              Classical.choose_spec (hG₀_mem (c₁ + c₂))
        _ = G₀ c₁ + G₀ c₂ := map_add G₀ c₁ c₂
        _ = γ (Classical.choose (hG₀_mem c₁)) + γ (Classical.choose (hG₀_mem c₂)) := by
              rw [Classical.choose_spec (hG₀_mem c₁), Classical.choose_spec (hG₀_mem c₂)]
        _ = γ (Classical.choose (hG₀_mem c₁) + Classical.choose (hG₀_mem c₂)) :=
              (map_add γ _ _).symm)
      map_smul' := fun b c => hγ_inj (by
        calc γ (Classical.choose (hG₀_mem (b • c))) = G₀ (b • c) :=
              Classical.choose_spec (hG₀_mem (b • c))
        _ = b • G₀ c := map_smul G₀ b c
        _ = b • γ (Classical.choose (hG₀_mem c)) := by rw [Classical.choose_spec (hG₀_mem c)]
        _ = γ (b • Classical.choose (hG₀_mem c)) := (map_smul γ b _).symm) }
  have hγg : γ.comp g = G₀ := by
    ext c
    exact Classical.choose_spec (hG₀_mem c)
  -- Step 6: Form the pullback E' = {(x, c) | β x = g c}
  let E' : Submodule B (DualOp B N (PStar B P₁) × C) :=
    LinearMap.ker (β.comp (LinearMap.fst B _ _) - g.comp (LinearMap.snd B _ _))
  let v : E' →ₗ[B] C := (LinearMap.snd B _ _).comp E'.subtype
  have hv_surj : Function.Surjective v := by
    intro c
    obtain ⟨x, hx⟩ := hβ_surj (g c)
    refine ⟨⟨(x, c), ?_⟩, rfl⟩
    rw [LinearMap.mem_ker]
    change β x - g c = 0
    rw [hx, sub_self]
  refine ⟨E', inferInstance, inferInstance, inferInstance, v, ?_, ?_, ?_⟩
  · -- Property 1: v is not a split epimorphism
    rintro ⟨s, hs⟩
    let gtilde : C →ₗ[B] DualOp B N (PStar B P₁) :=
      (LinearMap.fst B _ _).comp (E'.subtype.comp s)
    have hβgt : β.comp gtilde = g := by
      ext c
      have hmem : (s c).1 ∈ E' := (s c).2
      have h0 : β (s c).1.1 - g (s c).1.2 = 0 := hmem
      have hsc : (s c).1.2 = c := congrArg (fun L : C →ₗ[B] C => L c) hs
      rw [hsc] at h0
      exact sub_eq_zero.mp h0
    obtain ⟨ζ, hζ⟩ := (theta_bijective_finProj (N := N) (W := C) hP₁proj).2 gtilde
    have hth_eq : theta (N := N) P₀ C ηhat = theta (N := N) P₀ C (ζ.comp (compRightAddHom d)) := by
      calc theta (N := N) P₀ C ηhat = G₀ := rfl
      _ = γ.comp g := hγg.symm
      _ = γ.comp (β.comp gtilde) := by rw [hβgt]
      _ = (γ.comp β).comp gtilde := rfl
      _ = (dualOpMap (N := N) (pStarMap d)).comp (theta (N := N) P₁ C ζ) := by rw [hγβ_eq, hζ]
      _ = theta (N := N) P₀ C (ζ.comp (compRightAddHom d)) := theta_natural_P d ζ
    have hη_eq : ηhat = ζ.comp (compRightAddHom d) :=
      (theta_bijective_finProj (N := N) (W := C) hP₀proj).1 hth_eq
    have heval := congrArg (fun f : (P₀ →ₗ[B] C) →+ ZMod N => f p₀) hη_eq
    have hlhs : ηhat p₀ = η₀ LinearMap.id := by
      have := congrArg (fun f : (C →ₗ[B] C) →+ ZMod N => f LinearMap.id) hηhat_comp
      simpa [compRightAddHom] using this
    have hrhs : (ζ.comp (compRightAddHom d)) p₀ = 0 := by
      change ζ (p₀.comp d) = 0
      rw [hdp₀, map_zero]
    rw [hlhs, hrhs] at heval
    exact hη₀_id heval
  · -- Property 2: Every non-split epimorphism h : W →ₗ[B] C factors through v
    intro W _ _ _ h hnot_split
    let ξ : (P₀ →ₗ[B] W) →+ ZMod N := ηhat.comp (compLeftAddHom h)
    have hξ_ker : ∀ f : P₀ →ₗ[B] W, f.comp d = 0 → ξ f = 0 := by
      intro f hfd
      have hvan : ∀ y ∈ K₀, f y = 0 := by
        intro y hy
        obtain ⟨x, hx⟩ := hp₁ ⟨y, hy⟩
        have hdx : d x = y := congrArg Subtype.val hx
        rw [← hdx]
        exact congrArg (fun L : P₁ →ₗ[B] W => L x) hfd
      let ψ : C →ₗ[B] W :=
        { toFun := fun c => f (Classical.choose (hp₀ c))
          map_add' := fun c₁ c₂ => by
            have hdiff : Classical.choose (hp₀ (c₁ + c₂)) -
                (Classical.choose (hp₀ c₁) + Classical.choose (hp₀ c₂)) ∈ K₀ := by
              rw [LinearMap.mem_ker, map_sub, map_add, Classical.choose_spec (hp₀ (c₁ + c₂)),
                Classical.choose_spec (hp₀ c₁), Classical.choose_spec (hp₀ c₂), sub_self]
            have h0 := hvan _ hdiff
            rw [map_sub, map_add] at h0
            exact sub_eq_zero.mp h0
          map_smul' := fun b c => by
            have hdiff : Classical.choose (hp₀ (b • c)) - b • Classical.choose (hp₀ c) ∈ K₀ := by
              rw [LinearMap.mem_ker, map_sub, map_smul, Classical.choose_spec (hp₀ (b • c)),
                Classical.choose_spec (hp₀ c), sub_self]
            have h0 := hvan _ hdiff
            rw [map_sub, map_smul] at h0
            exact sub_eq_zero.mp h0 }
      have hf_eq : f = ψ.comp p₀ := by
        ext x
        have hdiff : Classical.choose (hp₀ (p₀ x)) - x ∈ K₀ := by
          rw [LinearMap.mem_ker, map_sub, Classical.choose_spec (hp₀ (p₀ x)), sub_self]
        have h0 := hvan _ hdiff
        rw [map_sub] at h0
        exact (sub_eq_zero.mp h0).symm
      have hξ_val : ξ f = η₀ (h.comp ψ) := by
        change ηhat (h.comp f) = η₀ (h.comp ψ)
        rw [hf_eq, ← LinearMap.comp_assoc]
        exact congrArg (fun F : (C →ₗ[B] C) →+ ZMod N => F (h.comp ψ)) hηhat_comp
      rw [hξ_val]
      apply hη₀_van
      intro hinj
      have hbij := end_bijective_of_injective (h.comp ψ) hinj
      let e := LinearEquiv.ofBijective (h.comp ψ) hbij
      apply hnot_split
      refine ⟨ψ.comp e.symm.toLinearMap, ?_⟩
      ext c
      exact e.apply_symm_apply c
    let K_d : AddSubgroup (P₁ →ₗ[B] W) := (compRightAddHom (W := W) d).range
    have hK_d_spec : ∀ y : K_d, (Classical.choose y.2).comp d = y.1 := fun y =>
      Classical.choose_spec y.2
    let ξ_K : K_d →+ ZMod N :=
      { toFun := fun y => ξ (Classical.choose y.2)
        map_zero' := by
          apply hξ_ker
          exact hK_d_spec 0
        map_add' := fun a b => by
          have hdiff : (Classical.choose (a + b).2 -
              (Classical.choose a.2 + Classical.choose b.2)).comp d = 0 := by
            rw [LinearMap.sub_comp, LinearMap.add_comp, hK_d_spec (a + b), hK_d_spec a, hK_d_spec b]
            exact sub_self _
          have h0 := hξ_ker _ hdiff
          rw [map_sub, map_add] at h0
          exact sub_eq_zero.mp h0 }
    have : Finite (P₁ →ₗ[B] W) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
    have hann_P₁W : ∀ f : P₁ →ₗ[B] W, N • f = 0 := fun f => by
      ext x
      change N • f x = 0
      rw [hBN]
      exact module_ring_card_nsmul_eq_zero (f x)
    obtain ⟨ζ, hζ⟩ := zmod_extend hann_P₁W K_d ξ_K
    have hζd : ζ.comp (compRightAddHom d) = ξ := by
      ext f
      have hm : f.comp d ∈ K_d := ⟨f, rfl⟩
      change ζ (f.comp d) = ξ f
      rw [hζ ⟨f.comp d, hm⟩]
      change ξ (Classical.choose hm) = ξ f
      have hdiff : (Classical.choose hm - f).comp d = 0 := by
        rw [LinearMap.sub_comp, hK_d_spec ⟨f.comp d, hm⟩, sub_self]
      have h0 := hξ_ker _ hdiff
      rw [map_sub] at h0
      exact sub_eq_zero.mp h0
    let htilde : W →ₗ[B] DualOp B N (PStar B P₁) := theta (N := N) P₁ W ζ
    have hβht : β.comp htilde = g.comp h := by
      ext w
      apply hγ_inj
      change (γ.comp (β.comp htilde)) w = (γ.comp (g.comp h)) w
      have hcomp : γ.comp (β.comp htilde) = γ.comp (g.comp h) := by
        calc γ.comp (β.comp htilde) = (γ.comp β).comp htilde := (LinearMap.comp_assoc _ _ _).symm
        _ = (dualOpMap (N := N) (pStarMap d)).comp (theta (N := N) P₁ W ζ) := by rw [hγβ_eq]
        _ = theta (N := N) P₀ W (ζ.comp (compRightAddHom d)) := theta_natural_P d ζ
        _ = theta (N := N) P₀ W ξ := by rw [hζd]
        _ = (theta (N := N) P₀ C ηhat).comp h := (theta_natural_W h ηhat).symm
        _ = (γ.comp g).comp h := by rw [hγg]
        _ = γ.comp (g.comp h) := LinearMap.comp_assoc _ _ _
      exact congrArg (fun F : W →ₗ[B] DualOp B N (PStar B P₀) => F w) hcomp
    let u : W →ₗ[B] E' :=
      { toFun := fun w => ⟨(htilde w, h w), by
          rw [LinearMap.mem_ker]
          change β (htilde w) - g (h w) = 0
          have hw := congrArg (fun F : W →ₗ[B] DualOp B N L => F w) hβht
          change β (htilde w) = g (h w) at hw
          rw [hw, sub_self]⟩
        map_add' := fun _ _ => Subtype.ext (Prod.ext (map_add _ _ _) (map_add _ _ _))
        map_smul' := fun _ _ => Subtype.ext (Prod.ext (map_smul _ _ _) (map_smul _ _ _)) }
    exact ⟨u, rfl⟩
  · -- Length bound on E'
    let Kv : Submodule B E' := LinearMap.ker v
    have hE'add : mlen B E' = mlen B Kv + mlen B C := by
      rw [← ENat.natCast_inj, mlen_coe, Nat.cast_add, mlen_coe, mlen_coe]
      exact Module.length_eq_add_of_exact Kv.subtype v
        (Submodule.subtype_injective Kv) hv_surj (LinearMap.exact_subtype_ker_map v)
    let incl : Kv →ₗ[B] DualOp B N (PStar B P₁) :=
      (LinearMap.fst B _ _).comp (E'.subtype.comp Kv.subtype)
    have hincl_inj : Function.Injective incl := by
      intro a b hab
      apply Subtype.ext; apply Subtype.ext
      apply Prod.ext hab
      have ha : a.1.1.2 = 0 := a.2
      have hb : b.1.1.2 = 0 := b.2
      exact ha.trans hb.symm
    have hker_le : mlen B Kv ≤ mlen B (DualOp B N (PStar B P₁)) :=
      mlen_le_of_injective incl hincl_inj
    have hDlen : mlen B (DualOp B N (PStar B P₁)) = mlen Bᵐᵒᵖ (PStar B P₁) :=
      mlen_dualOp hBN (PStar B P₁)
    have hmul_le : mlen Bᵐᵒᵖ Bᵐᵒᵖ * mlen B K₀ ≤
        mlen Bᵐᵒᵖ Bᵐᵒᵖ * ((mlen B B - 1) * mlen B C) :=
      Nat.mul_le_mul_left _ hK₀len
    rw [← mul_assoc] at hmul_le
    omega

end AuslanderReiten

/-! ### Section 6: Ringel's Corollary 2.2/2.4 and proof of H1 -/

section RingelBound

private lemma ringel_gr_length_bound {A : Type} [Ring A] [Finite A]
    (hA2 : 2 ≤ Nat.card A) {X : Type} [AddCommGroup X] [Module A X] [Finite X]
    (hXind : IsIndec A X)
    {Y : Submodule A X} (hYlt : Y < ⊤) (hYind : IsIndec A Y)
    (hYmax : ∀ V : Submodule A X, V < ⊤ → mu A V ≤ mu A Y) :
    mlen A X ≤ (Nat.log 2 (Nat.card A)) ^ 2 * mlen A Y := by
  let N : ℕ := Nat.card A
  have : NeZero N := ⟨by omega⟩
  have hAN : N = Nat.card A := rfl
  have : Finite Aᵐᵒᵖ := finite_mulOpposite
  have : Finite Aᵐᵒᵖᵐᵒᵖ := finite_mulOpposite
  let C := Dual A N Y
  have hCind : IsIndec Aᵐᵒᵖ C := isIndec_dual hAN hYind
  have hCnotProj : ¬ IsFinProj Aᵐᵒᵖ C := by
    intro hCproj
    have : Finite (X ⧸ Y) := finite_quotient Y
    have hq_surj : Function.Surjective (dualMap (N := N) Y.subtype) :=
      (dualMap_exact hAN Y.subtype Y.mkQ (Submodule.subtype_injective Y)
        (Submodule.mkQ_surjective Y) (LinearMap.exact_subtype_mkQ Y)).2.1
    obtain ⟨s, hs⟩ := split_epi_of_isFinProj hCproj hq_surj
    let evY := evalDualEquiv hAN Y
    let evX := evalDualEquiv hAN X
    let ret : X →ₗ[A] Y := evY.symm.toLinearMap.comp ((dualOpMap (N := N) s).comp evX.toLinearMap)
    have hret_sub : ∀ y : Y, ret y.1 = y := fun y => by
      apply evY.injective
      simp only [ret, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
      apply (dualOpEquivHom A N _).injective
      ext φ
      change (s φ).toFun y.1 = φ.toFun y
      have hφ := congrArg (fun L : C →ₗ[Aᵐᵒᵖ] C => L φ) hs
      exact congrArg (fun ψ : Dual A N Y => ψ.toFun y) hφ
    have hinf : Y ⊓ LinearMap.ker ret = ⊥ := by
      rw [eq_bot_iff]
      intro x ⟨hx1, hx2⟩
      have h0 : (⟨x, hx1⟩ : Y) = 0 := (hret_sub ⟨x, hx1⟩).symm.trans hx2
      exact congrArg Subtype.val h0
    have hsup : Y ⊔ LinearMap.ker ret = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hker : x - (ret x).1 ∈ LinearMap.ker ret := by
        rw [LinearMap.mem_ker, map_sub, hret_sub (ret x), sub_self]
      have hsum : x = (ret x).1 + (x - (ret x).1) := by abel
      rw [hsum]
      exact Submodule.add_mem_sup (ret x).2 hker
    rcases hXind.2 Y (LinearMap.ker ret) hinf hsup with hYbot | hkerbot
    · have : Nontrivial Y := hYind.1
      obtain ⟨a, b, hab⟩ := exists_pair_ne Y
      have ha : a.1 = 0 := (Submodule.mem_bot A).mp (hYbot ▸ a.2)
      have hb : b.1 = 0 := (Submodule.mem_bot A).mp (hYbot ▸ b.2)
      exact hab (Subtype.ext (ha.trans hb.symm))
    · have hret_inj : Function.Injective ret := LinearMap.ker_eq_bot.mp hkerbot
      have hle : mlen A X ≤ mlen A Y := mlen_le_of_injective ret hret_inj
      have hlt : mlen A Y < mlen A X := mlen_submodule_lt hYlt
      omega
  have hBN : N = Nat.card Aᵐᵒᵖ := (Nat.card_congr MulOpposite.opEquiv.symm).symm
  obtain ⟨E', _, _, _, v, hv_not_split, hv_ras, hE'len⟩ :=
    exists_right_almost_split (B := Aᵐᵒᵖ) (N := N) hBN hCind hCnotProj
  let E := DualOp A N E'
  let evY := evalDualEquiv hAN Y
  let u : Y →ₗ[A] E := (dualOpMap (N := N) v).comp evY.toLinearMap
  -- Show u is not a split monomorphism
  have hu_not_split : ¬ ∃ r : E →ₗ[A] Y, r.comp u = LinearMap.id := by
    rintro ⟨r, hr⟩
    let evE' := evalDualOpEquiv hAN E'
    let s : C →ₗ[Aᵐᵒᵖ] E' := evE'.symm.toLinearMap.comp (dualMap (N := N) r)
    apply hv_not_split
    refine ⟨s, LinearMap.ext fun φ => ?_⟩
    apply (dualEquivHom A N Y).injective
    ext y
    change (v (s φ)).toFun y = φ.toFun y
    have h1 : (evE' (s φ)).toFun (u y) = (dualMap (N := N) r φ).toFun (u y) := by
      simp [s]
    have h2 : (evE' (s φ)).toFun (u y) = (u y).toFun (s φ) := rfl
    have h3 : (u y).toFun (s φ) = (v (s φ)).toFun y := rfl
    have h4 : (dualMap (N := N) r φ).toFun (u y) = φ.toFun (r (u y)) := rfl
    have hry : r (u y) = y := congrArg (fun L : Y →ₗ[A] Y => L y) hr
    rw [h3.symm, h2.symm, h1, h4, hry]
  -- Show Y.subtype is not a split monomorphism
  have hsub_not_split : ¬ ∃ r : X →ₗ[A] Y, r.comp Y.subtype = LinearMap.id := by
    rintro ⟨r, hr⟩
    have hinf : Y ⊓ LinearMap.ker r = ⊥ := by
      rw [eq_bot_iff]
      intro x ⟨hx1, hx2⟩
      have h0 : (⟨x, hx1⟩ : Y) = 0 :=
        (congrArg (fun L : Y →ₗ[A] Y => L ⟨x, hx1⟩) hr).symm.trans hx2
      exact congrArg Subtype.val h0
    have hsup : Y ⊔ LinearMap.ker r = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hker : x - (r x).1 ∈ LinearMap.ker r := by
        rw [LinearMap.mem_ker, map_sub]
        have : r (r x).1 = r x := congrArg (fun L : Y →ₗ[A] Y => L (r x)) hr
        rw [this, sub_self]
      have hsum : x = (r x).1 + (x - (r x).1) := by abel
      rw [hsum]
      exact Submodule.add_mem_sup (r x).2 hker
    rcases hXind.2 Y (LinearMap.ker r) hinf hsup with hYbot | hkerbot
    · have : Nontrivial Y := hYind.1
      obtain ⟨a, b, hab⟩ := exists_pair_ne Y
      have ha : a.1 = 0 := (Submodule.mem_bot A).mp (hYbot ▸ a.2)
      have hb : b.1 = 0 := (Submodule.mem_bot A).mp (hYbot ▸ b.2)
      exact hab (Subtype.ext (ha.trans hb.symm))
    · have hrinj : Function.Injective r := LinearMap.ker_eq_bot.mp hkerbot
      have hle : mlen A X ≤ mlen A Y := mlen_le_of_injective r hrinj
      have hlt : mlen A Y < mlen A X := mlen_submodule_lt hYlt
      omega
  -- Therefore dualMap Y.subtype : Dual A N X →ₗ[Aᵐᵒᵖ] C is not a split epimorphism
  have hdsub_not_split : ¬ ∃ s : C →ₗ[Aᵐᵒᵖ] Dual A N X,
      (dualMap (N := N) Y.subtype).comp s = LinearMap.id := by
    rintro ⟨s, hs⟩
    apply hsub_not_split
    let evX := evalDualEquiv hAN X
    refine ⟨evY.symm.toLinearMap.comp ((dualOpMap (N := N) s).comp evX.toLinearMap),
      LinearMap.ext fun y => ?_⟩
    apply evY.injective
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      LinearMap.id_apply]
    apply (dualOpEquivHom A N _).injective
    ext φ
    change (s φ).toFun y.1 = φ.toFun y
    have hφ := congrArg (fun L : C →ₗ[Aᵐᵒᵖ] C => L φ) hs
    exact congrArg (fun ψ : Dual A N Y => ψ.toFun y) hφ
  -- Factor dualMap Y.subtype through v, and dualize back to factor Y.subtype through u
  obtain ⟨w, hw⟩ := hv_ras (Dual A N X) (dualMap (N := N) Y.subtype) hdsub_not_split
  let evX := evalDualEquiv hAN X
  let f : E →ₗ[A] X := evX.symm.toLinearMap.comp (dualOpMap (N := N) w)
  have hfu : f.comp u = Y.subtype := by
    ext y
    apply evX.injective
    simp only [f, u, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    apply (dualOpEquivHom A N _).injective
    ext φ
    change (v (w φ)).toFun y = φ.toFun y.1
    have hφ := congrArg (fun L : Dual A N X →ₗ[Aᵐᵒᵖ] C => L φ) hw
    exact congrArg (fun ψ : Dual A N Y => ψ.toFun y) hφ
  -- Show f is surjective using the Gabriel-Roiter Main Property!
  have hf_surj : Function.Surjective f := by
    by_contra hnot_surj
    let U : Submodule A X := LinearMap.range f
    have hUlt : U < ⊤ := lt_top_iff_ne_top.mpr fun htop =>
      hnot_surj (LinearMap.range_eq_top.mp htop)
    have hY_le_U : Y ≤ U := by
      intro x hx
      refine ⟨u ⟨x, hx⟩, ?_⟩
      exact congrArg (fun L : Y →ₗ[A] X => L ⟨x, hx⟩) hfu
    have hmuU : mu A U ≤ mu A Y := hYmax U hUlt
    let incYU : Y →ₗ[A] U := Submodule.inclusion hY_le_U
    obtain ⟨r, hr⟩ := gr_split_of_mu_le hYind incYU (Submodule.inclusion_injective hY_le_U) hmuU
    let f' : E →ₗ[A] U :=
      { toFun := fun e => ⟨f e, ⟨e, rfl⟩⟩
        map_add' := fun _ _ => Subtype.ext (map_add f _ _)
        map_smul' := fun _ _ => Subtype.ext (map_smul f _ _) }
    apply hu_not_split
    refine ⟨r.comp f', LinearMap.ext fun y => ?_⟩
    have hf'u : f' (u y) = incYU y := Subtype.ext (congrArg (fun L : Y →ₗ[A] X => L y) hfu)
    change r (f' (u y)) = y
    rw [hf'u]
    exact congrArg (fun L : Y →ₗ[A] Y => L y) hr
  -- Combine length bounds!
  have hX_le_E : mlen A X ≤ mlen A E := mlen_le_of_surjective f hf_surj
  have hE_eq : mlen A E = mlen Aᵐᵒᵖ E' := mlen_dualOp hAN E'
  have hC_eq : mlen Aᵐᵒᵖ C = mlen A Y := mlen_dual hAN Y
  let ℓ := Nat.log 2 (Nat.card A)
  have hℓ1 : mlen Aᵐᵒᵖ Aᵐᵒᵖ ≤ ℓ := by
    have h := mlen_ring_le_log (B := Aᵐᵒᵖ)
    rwa [← hBN] at h
  have hℓ2 : mlen Aᵐᵒᵖᵐᵒᵖ Aᵐᵒᵖᵐᵒᵖ ≤ ℓ := by
    have h := mlen_ring_le_log (B := Aᵐᵒᵖᵐᵒᵖ)
    have hc : Nat.card Aᵐᵒᵖᵐᵒᵖ = Nat.card A := by
      calc Nat.card Aᵐᵒᵖᵐᵒᵖ = Nat.card Aᵐᵒᵖ := Nat.card_congr MulOpposite.opEquiv.symm
      _ = Nat.card A := Nat.card_congr MulOpposite.opEquiv.symm
    rwa [hc] at h
  have hℓpos : 1 ≤ ℓ := by
    have : 2 ^ 1 ≤ Nat.card A := by simpa using hA2
    exact Nat.le_log_of_pow_le (by omega) this
  have hE_le : mlen Aᵐᵒᵖ E' ≤ ℓ ^ 2 * mlen A Y := by
    have h1 : mlen Aᵐᵒᵖᵐᵒᵖ Aᵐᵒᵖᵐᵒᵖ * (mlen Aᵐᵒᵖ Aᵐᵒᵖ - 1) ≤ ℓ * (ℓ - 1) :=
      Nat.mul_le_mul hℓ2 (Nat.sub_le_sub_right hℓ1 1)
    have h2 : mlen Aᵐᵒᵖᵐᵒᵖ Aᵐᵒᵖᵐᵒᵖ * (mlen Aᵐᵒᵖ Aᵐᵒᵖ - 1) * mlen A Y ≤
        ℓ * (ℓ - 1) * mlen A Y :=
      Nat.mul_le_mul_right _ h1
    have h3 : 1 + ℓ * (ℓ - 1) ≤ ℓ ^ 2 := by
      have hsq : ℓ * (ℓ - 1) + ℓ = ℓ ^ 2 := by
        calc ℓ * (ℓ - 1) + ℓ = ℓ * (ℓ - 1 + 1) := by ring
        _ = ℓ * ℓ := by rw [Nat.sub_add_cancel hℓpos]
        _ = ℓ ^ 2 := by ring
      omega
    rw [hC_eq] at hE'len
    calc mlen Aᵐᵒᵖ E' ≤ mlen A Y + mlen Aᵐᵒᵖᵐᵒᵖ Aᵐᵒᵖᵐᵒᵖ * (mlen Aᵐᵒᵖ Aᵐᵒᵖ - 1) * mlen A Y := hE'len
    _ ≤ mlen A Y + ℓ * (ℓ - 1) * mlen A Y := Nat.add_le_add_left h2 _
    _ = (1 + ℓ * (ℓ - 1)) * mlen A Y := by ring
    _ ≤ ℓ ^ 2 * mlen A Y := Nat.mul_le_mul_right _ h3
  dsimp only [ℓ] at hE_le
  omega

end RingelBound

end OMA_mo_286708_R1_H1

theorem OMA.solution : OMA.R_mo_286708_R1.H1 := by
  intro A _ _ m hm X _ hloc
  classical
  -- Degenerate case: |A| ≤ 1 (subsingleton ring)
  by_cases hA1 : Nat.card A ≤ 1
  · left
    have hApos : 0 < Nat.card A := Nat.card_pos
    have hAeq1 : Nat.card A = 1 := by omega
    have hsubA : Subsingleton A := Finite.card_le_one_iff_subsingleton.mp hA1
    have hsubX : Subsingleton X := ⟨fun x y => by
      have h01 : (0 : A) = 1 := Subsingleton.elim 0 1
      calc x = (1 : A) • x := (one_smul A x).symm
      _ = (0 : A) • x := by rw [← h01]
      _ = 0 := zero_smul A x
      _ = (0 : A) • y := (zero_smul A y).symm
      _ = (1 : A) • y := by rw [h01]
      _ = y := one_smul A y⟩
    rw [Nat.card_unique, hAeq1, one_pow]
  -- Now 2 ≤ |A|, so Nat.log 2 |A| ≥ 1
  have hA2 : 2 ≤ Nat.card A := by omega
  have hℓpos : 1 ≤ Nat.log 2 (Nat.card A) := by
    have : 2 ^ 1 ≤ Nat.card A := by simpa using hA2
    exact Nat.le_log_of_pow_le (by omega) this
  -- Degenerate case: Subsingleton X
  by_cases hsubX : Subsingleton X
  · left
    rw [Nat.card_unique]
    exact Nat.one_le_pow _ _ (by omega)
  have : Nontrivial X := not_subsingleton_iff_nontrivial.mp hsubX
  have hXind : OMA_mo_286708_R1_H1.IsIndec A X := OMA_mo_286708_R1_H1.isIndec_of_isLocalEnd hloc
  have hXpos : 1 ≤ OMA_mo_286708_R1_H1.mlen A X :=
    (OMA_mo_286708_R1_H1.mlen_pos_iff X).mpr inferInstance
  -- Simple case: mlen A X = 1
  by_cases hX1 : OMA_mo_286708_R1_H1.mlen A X = 1
  · left
    have hXleA : Nat.card X ≤ Nat.card A ^ 1 :=
      (OMA_mo_286708_R1_H1.card_bounds_of_mlen (B := A) 1 X hX1).2
    have hexp : 1 ≤ (Nat.log 2 (Nat.card A)) ^ 2 * (Nat.log 2 m + 1) := by
      have hsq : 1 ≤ (Nat.log 2 (Nat.card A)) ^ 2 := by nlinarith
      nlinarith
    exact hXleA.trans (Nat.pow_le_pow_right (by omega) hexp)
  -- Non-simple indecomposable case: 2 ≤ mlen A X
  have hXge2 : 2 ≤ OMA_mo_286708_R1_H1.mlen A X := by omega
  obtain ⟨Y, hYlt, hYind, _, hYmax⟩ := OMA_mo_286708_R1_H1.exists_gr_submodule hXind hXge2
  by_cases hYm : m < Nat.card Y
  · right
    have hYltX : Nat.card Y < Nat.card X := by
      refine lt_of_le_of_ne
        (Nat.card_le_card_of_injective Y.subtype (Submodule.subtype_injective Y)) ?_
      intro hceq
      have hbij := OMA_mo_286708_R1_H1.bijective_of_injective_of_card_eq
        (Submodule.subtype_injective Y) hceq
      apply hYlt.ne
      rw [eq_top_iff]
      intro x _
      obtain ⟨y, rfl⟩ := hbij.2 x
      exact y.2
    exact ⟨ModuleCat.of A Y, inferInstance, hYm, hYltX,
      OMA_mo_286708_R1_H1.isLocalEnd_of_isIndec hYind⟩
  · left
    have hYle_m : Nat.card Y ≤ m := by omega
    have hYpow : 2 ^ OMA_mo_286708_R1_H1.mlen A Y ≤ Nat.card Y :=
      (OMA_mo_286708_R1_H1.card_bounds_of_mlen (B := A) _ Y rfl).1
    have hYlen_le : OMA_mo_286708_R1_H1.mlen A Y ≤ Nat.log 2 m + 1 := by
      have hle : OMA_mo_286708_R1_H1.mlen A Y ≤ Nat.log 2 m :=
        Nat.le_log_of_pow_le (by omega) (hYpow.trans hYle_m)
      omega
    have hXlen_le : OMA_mo_286708_R1_H1.mlen A X ≤
        (Nat.log 2 (Nat.card A)) ^ 2 * (Nat.log 2 m + 1) := by
      have hringel := OMA_mo_286708_R1_H1.ringel_gr_length_bound hA2 hXind hYlt hYind hYmax
      exact hringel.trans (Nat.mul_le_mul_left _ hYlen_le)
    have hXcard : Nat.card X ≤ Nat.card A ^ OMA_mo_286708_R1_H1.mlen A X :=
      (OMA_mo_286708_R1_H1.card_bounds_of_mlen (B := A) _ X rfl).2
    exact hXcard.trans (Nat.pow_le_pow_right (by omega) hXlen_le)
