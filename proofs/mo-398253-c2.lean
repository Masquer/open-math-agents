import OMAStatements.S_mo_398253_c2
import Mathlib

namespace P398253
open OMA.S_mo_398253_c2 Module

section
variable {F : Type} [Field F] {n k : ℕ}

lemma bdd (α : Fin k → LinearMap.BilinForm F (Fin n → F)) :
    BddAbove {r | ∃ W, IsIsotropic α W ∧ finrank F W = r} := by
  refine ⟨n, ?_⟩
  rintro _ ⟨W, -, rfl⟩
  simpa using W.finrank_le

lemma iso_span (α : Fin k → LinearMap.BilinForm F (Fin n → F)) (ha : ∀ i x, α i x x = 0)
    (u v : Fin n → F) (h : ∀ i, α i u v = 0) : IsIsotropic α (Submodule.span F {u, v}) := by
  intro i x hx y hy
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hx
  obtain ⟨c, e, rfl⟩ := Submodule.mem_span_pair.1 hy
  have hvu : α i v u = 0 := by
    have := ha i (u + v)
    simpa [ha, h] using this
  simp [ha, h, hvu]

lemma one_le (hn : 1 ≤ n) (α : Fin k → LinearMap.BilinForm F (Fin n → F)) (ha : ∀ i x, α i x x = 0) :
    1 ≤ m α := by
  let u : Fin n → F := Pi.single ⟨0, hn⟩ 1
  have hu : u ≠ 0 := by simp [u]
  refine le_csSup (bdd α) ⟨Submodule.span F {u, u}, iso_span α ha u u fun i => ha i u, ?_⟩
  rw [Set.pair_eq_singleton, finrank_span_singleton hu]

lemma two_le (hk : k + 2 ≤ n) (α : Fin k → LinearMap.BilinForm F (Fin n → F)) (ha : ∀ i x, α i x x = 0) :
    2 ≤ m α := by
  let u : Fin n → F := Pi.single ⟨0, by omega⟩ 1
  have hu : u ≠ 0 := by simp [u]
  let L : (Fin n → F) →ₗ[F] (Fin k → F) := LinearMap.pi fun i => α i u
  have h1 := L.finrank_range_add_finrank_ker
  have h2 := (LinearMap.range L).finrank_le
  rw [finrank_fin_fun] at h1 h2
  have h3 : ¬ LinearMap.ker L ≤ Submodule.span F {u} := by
    intro h
    have := Submodule.finrank_mono h
    rw [finrank_span_singleton hu] at this
    omega
  obtain ⟨v, hv, hvu⟩ := SetLike.not_le_iff_exists.1 h3
  have hi : LinearIndependent F ![u, v] := by
    rw [LinearIndependent.pair_iff' hu]
    rintro a rfl
    exact hvu (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u))
  have hz : ∀ i, α i u v = 0 := fun i => congrFun (LinearMap.mem_ker.1 hv) i
  refine le_csSup (bdd α) ⟨Submodule.span F {u, v}, iso_span α ha u v hz, ?_⟩
  have := finrank_span_eq_card hi
  rwa [Matrix.range_cons_cons_empty, Fintype.card_fin] at this

lemma le_one (α : Fin k → LinearMap.BilinForm F (Fin n → F))
    (h : ∀ u v, (∀ i, α i u v = 0) → u ≠ 0 → ∃ a : F, a • u = v) : m α ≤ 1 := by
  refine csSup_le ⟨0, ⊥, ?_, by simp⟩ ?_
  · intro i x hx y hy
    rw [(Submodule.mem_bot F).1 hx, map_zero]; rfl
  · rintro _ ⟨W, hW, rfl⟩
    by_cases hb : W = ⊥
    · rw [hb, finrank_bot]; exact Nat.zero_le 1
    obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
    have : W ≤ Submodule.span F {u} := fun v hv => by
      obtain ⟨a, rfl⟩ := h u v (fun i => hW i u hu v hv) hu0
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)
    have := Submodule.finrank_mono this
    rwa [finrank_span_singleton hu0] at this

lemma d_ge (r : ℕ) (h : ∀ α : Fin k → LinearMap.BilinForm F (Fin n → F), (∀ i x, α i x x = 0) → r ≤ m α) :
    r ≤ d F n k := by
  refine le_csInf ⟨_, (fun _ => 0 : Fin k → LinearMap.BilinForm F (Fin n → F)), fun _ _ => rfl, rfl⟩ ?_
  rintro _ ⟨α, ha, rfl⟩
  exact h α ha

lemma d_one (hn : 1 ≤ n) (α : Fin k → LinearMap.BilinForm F (Fin n → F)) (ha : ∀ i x, α i x x = 0)
    (h : m α ≤ 1) : d F n k = 1 :=
  le_antisymm ((Nat.sInf_le (show m α ∈ {r | ∃ α : Fin k → LinearMap.BilinForm F (Fin n → F),
    (∀ i x, α i x x = 0) ∧ m α = r} from ⟨α, ha, rfl⟩)).trans h) (d_ge 1 (one_le hn))

lemma d_mono {k' : ℕ} (hn : 1 ≤ n) (hk : k ≤ k') (h : d F n k = 1) : d F n k' = 1 := by
  have hne : {r | ∃ α : Fin k → LinearMap.BilinForm F (Fin n → F), (∀ i x, α i x x = 0) ∧ m α = r}.Nonempty :=
    ⟨_, (fun _ => 0 : Fin k → LinearMap.BilinForm F (Fin n → F)), fun _ _ => rfl, rfl⟩
  obtain ⟨α, ha, hm⟩ := Nat.sInf_mem hne
  have hm' : m α = 1 := hm.trans h
  refine d_one hn (fun i => if hi : (i : ℕ) < k then α ⟨i, hi⟩ else 0) (fun i x => ?_) ?_
  · by_cases hi : (i : ℕ) < k <;> simp [hi, ha]
  · rw [← hm']
    refine csSup_le ⟨0, ⊥, ?_, by simp⟩ ?_
    · intro i x hx y hy
      rw [(Submodule.mem_bot F).1 hx, map_zero]; rfl
    · rintro _ ⟨W, hW, rfl⟩
      refine le_csSup (bdd α) ⟨W, fun i x hx y hy => ?_, rfl⟩
      have := hW ⟨i, i.2.trans_le hk⟩ x hx y hy
      simpa using this

lemma uniq_lt {r r' : ℕ} (hn : 1 ≤ n) (h : IsS F n r) (h' : IsS F n r') : r' ≤ r := by
  by_contra hlt
  have := d_mono hn (by omega : r ≤ r' - 1) h.2.1
  have := h'.2.2
  omega

/-- the Pluecker coordinate form -/
def P (i j : Fin n) : LinearMap.BilinForm F (Fin n → F) :=
  LinearMap.mk₂ F (fun x y => x i * y j - x j * y i) (by intros; simp; ring) (by intros; simp; ring)
    (by intros; simp; ring) (by intros; simp; ring)

lemma P_apply (i j : Fin n) (x y : Fin n → F) : P i j x y = x i * y j - x j * y i := rfl

lemma dep (u v : Fin n → F) (h : ∀ i j, u i * v j - u j * v i = 0) (hu : u ≠ 0) : ∃ a : F, a • u = v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
  simp only [Pi.zero_apply] at hi
  refine ⟨v i / u i, ?_⟩
  ext j
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp
  linear_combination -h i j
end

section
variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

lemma sumsq {ι : Type} [Fintype ι] (f : ι → ι → F) (h : ∑ i, ∑ j, f i j ^ 2 = 0) : ∀ i j, f i j = 0 := by
  intro i j
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (f i j)).1 h i
    (Finset.mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (f i j)).1 h1 j (Finset.mem_univ _)
  exact pow_eq_zero_iff (two_ne_zero) |>.1 h2

def Q4 : Fin 3 → LinearMap.BilinForm F (Fin 4 → F) :=
  ![P 0 1 + P 2 3, P 0 2 + P 3 1, P 0 3 + P 1 2]

lemma s4 : IsS F 4 3 := by
  refine ⟨by norm_num, d_one (by norm_num) Q4 ?_ (le_one _ ?_), d_ge 2 (two_le (by norm_num))⟩
  · intro i x
    fin_cases i <;> simp [Q4, P_apply] <;> ring
  · intro u v h hu
    refine dep u v (sumsq (fun i j => u i * v j - u j * v i) ?_) hu
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    simp only [Q4, Matrix.cons_val, LinearMap.add_apply, P_apply] at h0 h1 h2
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    simp only [Fin.isValue, Fin.reduceSucc]
    linear_combination (2 * (u 0 * v 1 - u 1 * v 0 + (u 2 * v 3 - u 3 * v 2))) * h0 +
      (2 * (u 0 * v 2 - u 2 * v 0 + (u 3 * v 1 - u 1 * v 3))) * h1 +
      (2 * (u 0 * v 3 - u 3 * v 0 + (u 1 * v 2 - u 2 * v 1))) * h2

def Q8 : Fin 7 → LinearMap.BilinForm F (Fin 8 → F) :=
  ![P 0 1 + P 2 4 + P 3 7 + P 5 6,
    P 0 2 + P 3 5 + P 4 1 + P 6 7,
    P 0 3 + P 4 6 + P 5 2 + P 7 1,
    P 0 4 + P 5 7 + P 6 3 + P 1 2,
    P 0 5 + P 6 1 + P 7 4 + P 2 3,
    P 0 6 + P 7 2 + P 1 5 + P 3 4,
    P 0 7 + P 1 3 + P 2 6 + P 4 5]

set_option maxHeartbeats 1600000 in
lemma s8 : IsS F 8 7 := by
  refine ⟨by norm_num, d_one (by norm_num) Q8 ?_ (le_one _ ?_), d_ge 2 (two_le (by norm_num))⟩
  · intro i x
    fin_cases i <;> simp [Q8, P_apply] <;> ring
  · intro u v h hu
    refine dep u v (sumsq (fun i j => u i * v j - u j * v i) ?_) hu
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    have h4 := h 4
    have h5 := h 5
    have h6 := h 6
    simp only [Q8, Matrix.cons_val, LinearMap.add_apply, P_apply] at h0 h1 h2 h3 h4 h5 h6
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    simp only [Fin.isValue, Fin.reduceSucc]
    have sq0 := congrArg (fun t => t ^ 2) h0
    have sq1 := congrArg (fun t => t ^ 2) h1
    have sq2 := congrArg (fun t => t ^ 2) h2
    have sq3 := congrArg (fun t => t ^ 2) h3
    have sq4 := congrArg (fun t => t ^ 2) h4
    have sq5 := congrArg (fun t => t ^ 2) h5
    have sq6 := congrArg (fun t => t ^ 2) h6
    linear_combination 2 * (sq0 + sq1 + sq2 + sq3 + sq4 + sq5 + sq6)
end

section
variable {F K : Type} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K]

/-- `u σ(v) - v σ(u)` as an `F`-bilinear map. -/
noncomputable def B (σ : K ≃ₐ[F] K) : K →ₗ[F] K →ₗ[F] K :=
  LinearMap.mk₂ F (fun u v => u * σ v - v * σ u) (by intros; simp; ring)
    (by intro c u v; simp [Algebra.smul_def]; ring)
    (by intros; simp; ring) (by intro c u v; simp [Algebra.smul_def]; ring)

lemma cyc [IsGalois F K] [IsCyclic (K ≃ₐ[F] K)] (h2 : 2 ≤ finrank F K) :
    d F (finrank F K) (finrank F K) = 1 := by
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := K ≃ₐ[F] K)
  let b := finBasis F K
  let e : K ≃ₗ[F] (Fin (finrank F K) → F) := b.equivFun
  let α : Fin (finrank F K) → LinearMap.BilinForm F (Fin (finrank F K) → F) := fun i =>
    ((B σ).compl₁₂ e.symm.toLinearMap e.symm.toLinearMap).compr₂ ((LinearMap.proj i).comp e.toLinearMap)
  have hα : ∀ i x y, α i x y = e (e.symm x * σ (e.symm y) - e.symm y * σ (e.symm x)) i := fun i x y => rfl
  refine d_one (by omega) α (fun i x => by rw [hα]; simp) (le_one _ fun u v h hu => ?_)
  have h0 : e.symm u * σ (e.symm v) - e.symm v * σ (e.symm u) = 0 := by
    apply e.injective
    ext i
    rw [← hα, h i, map_zero]; rfl
  have hu' : e.symm u ≠ 0 := by simpa using hu
  have hs : σ (e.symm u) ≠ 0 := by simpa using hu
  have hfix : σ (e.symm v / e.symm u) = e.symm v / e.symm u := by
    rw [map_div₀, div_eq_div_iff hs hu']; linear_combination h0
  have hall : ∀ f : K ≃ₐ[F] K, f (e.symm v / e.symm u) = e.symm v / e.symm u := by
    have hle : Subgroup.zpowers σ ≤ MulAction.stabilizer (K ≃ₐ[F] K) (e.symm v / e.symm u) :=
      (Subgroup.zpowers_le).2 hfix
    exact fun f => hle (hσ f)
  obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1 ((IsGalois.mem_bot_iff_fixed _).2 hall)
  refine ⟨a, e.symm.injective ?_⟩
  rw [map_smul, Algebra.smul_def, ha]
  field_simp

lemma cyc' [IsGalois F K] [IsCyclic (K ≃ₐ[F] K)] (h2 : 2 ≤ finrank F K) :
    IsS F (finrank F K) (finrank F K - 1) ∨ IsS F (finrank F K) (finrank F K) := by
  by_cases h : d F (finrank F K) (finrank F K - 1) = 1
  · exact Or.inl ⟨by omega, h, d_ge 2 (two_le (by omega))⟩
  · refine Or.inr ⟨by omega, cyc h2, ?_⟩
    have : 1 ≤ d F (finrank F K) (finrank F K - 1) := d_ge 1 (one_le (by omega))
    omega
end

lemma rat (n : ℕ) (h2 : 2 ≤ n) (hp : (n + 1).Prime) : IsS ℚ n (n - 1) ∨ IsS ℚ n n := by
  have : Fact (n + 1).Prime := ⟨hp⟩
  let K := CyclotomicField (n + 1) ℚ
  have hK : IsCyclotomicExtension {n + 1} ℚ K := CyclotomicField.isCyclotomicExtension _ _
  have hf : finrank ℚ K = n := by
    rw [IsCyclotomicExtension.Rat.finrank (n + 1) K, Nat.totient_prime hp]; rfl
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {n + 1} ℚ K
  have hc := ZMod.isCyclic_units_prime hp
  have : IsCyclic (K ≃ₐ[ℚ] K) :=
    isCyclic_of_surjective _ (IsCyclotomicExtension.autEquivPow K
      (Polynomial.cyclotomic.irreducible_rat (n := n + 1) (by omega))).symm.surjective
  have := cyc' (F := ℚ) (K := K) (by omega)
  rwa [hf] at this

end P398253

theorem OMA.solution : type_of% @OMA.S_mo_398253_c2.main :=
  ⟨fun _ _ _ _ _ hn h h' => le_antisymm (P398253.uniq_lt hn h' h) (P398253.uniq_lt hn h h'),
    fun _ _ _ _ => ⟨P398253.s4, P398253.s8⟩, fun _ _ _ _ _ _ _ _ h2 => P398253.cyc' h2,
    P398253.rat, P398253.rat 6 (by norm_num) (by norm_num)⟩
