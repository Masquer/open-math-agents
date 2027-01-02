import OMAStatements.S_arxiv_2111_05698_c2
import Mathlib

open scoped ComplexConjugate Matrix ComplexOrder

namespace MubGap

section abstractHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {d : ℕ}

def A (P : Fin d → Fin d → H) (J : H) : Submodule ℂ H where
  carrier := {X | ∀ i a, inner ℂ (P i a) X = inner ℂ J X / d}
  add_mem' := by
    intro x y hx hy i a
    simp only [Set.mem_setOf_eq] at hx hy
    rw [inner_add_right, inner_add_right, hx, hy]; ring
  zero_mem' := by intro i a; simp
  smul_mem' := by
    intro c x hx i a
    simp only [Set.mem_setOf_eq] at hx
    rw [inner_smul_right, inner_smul_right, hx]; ring

lemma mem_A {P : Fin d → Fin d → H} {J X : H} :
    X ∈ A P J ↔ ∀ i a, inner ℂ (P i a) X = inner ℂ J X / d := Iff.rfl

noncomputable def L (P : Fin d → Fin d → H) (J X : H) : H :=
  X + inner ℂ J X • J - ∑ i, ∑ a, inner ℂ (P i a) X • P i a

variable {P : Fin d → Fin d → H} {J : H}

lemma sumP (h1 : ∀ i, ∑ a, P i a = J) (i : Fin d) (X : H) :
    ∑ a, inner ℂ (P i a) X = inner ℂ J X := by
  rw [← sum_inner, h1]

lemma L_mem (hd : (d : ℂ) ≠ 0) (h1 : ∀ i, ∑ a, P i a = J)
    (h2 : ∀ i a j c, inner ℂ (P i a) (P j c) = if i = j then (if a = c then (1:ℂ) else 0) else 1 / d)
    (h3 : inner ℂ J J = (d : ℂ)) (h4 : ∀ i a, inner ℂ (P i a) J = 1) (X : H) :
    L P J X ∈ A P J := by
  have h4' : ∀ i a, inner ℂ J (P i a) = 1 := fun i a => by
    rw [← inner_conj_symm, h4]; simp
  have e1 : inner ℂ J (L P J X) = inner ℂ J X := by
    simp only [L, inner_sub_right, inner_add_right, inner_smul_right, inner_sum, h3, h4', mul_one,
      sumP h1]
    simp; ring
  intro j c
  rw [e1]
  simp only [L, inner_sub_right, inner_add_right, inner_smul_right, inner_sum, h2, h4, mul_one]
  have : ∀ i, ∑ a, inner ℂ (P i a) X * (if j = i then (if c = a then (1:ℂ) else 0) else 1 / d)
      = inner ℂ J X / d + if j = i then inner ℂ (P j c) X - inner ℂ J X / d else 0 := by
    intro i
    by_cases h : j = i
    · subst h; simp
    · simp only [h, if_false, ← Finset.sum_mul, sumP h1]; ring
  simp only [this, Finset.sum_add_distrib]
  simp
  field_simp
  ring

lemma L_orth (hd : (d : ℂ) ≠ 0) (h1 : ∀ i, ∑ a, P i a = J) (X Y : H) (hY : Y ∈ A P J) :
    inner ℂ (X - L P J X) Y = 0 := by
  have hY := mem_A.1 hY
  have : X - L P J X = ∑ i, ∑ a, inner ℂ (P i a) X • P i a - inner ℂ J X • J := by
    simp only [L]; abel
  rw [this]
  simp only [inner_sub_left, sum_inner, inner_smul_left, hY, ← Finset.sum_mul, ← map_sum, sumP h1]
  simp; field_simp; ring

lemma L_eq [FiniteDimensional ℂ H] (hd : (d : ℂ) ≠ 0) (h1 : ∀ i, ∑ a, P i a = J)
    (h2 : ∀ i a j c, inner ℂ (P i a) (P j c) = if i = j then (if a = c then (1:ℂ) else 0) else 1 / d)
    (h3 : inner ℂ J J = (d : ℂ)) (h4 : ∀ i a, inner ℂ (P i a) J = 1)
    {κ : Type*} [Fintype κ] (B : OrthonormalBasis κ ℂ (A P J)) (X : H) :
    ∑ k, inner ℂ (B k : H) X • (B k : H) = L P J X := by
  have hm := L_mem hd h1 h2 h3 h4 X
  have h := B.sum_repr ⟨L P J X, hm⟩
  have h' := congrArg (Subtype.val) h
  simp only [Submodule.coe_sum, Submodule.coe_smul] at h'
  rw [← h']
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  rw [B.repr_apply_apply]
  have := L_orth hd h1 X (B k) (B k).2
  rw [← inner_conj_symm, map_eq_zero, inner_sub_right, sub_eq_zero] at this
  rw [this]; rfl

end abstractHilbert

/-- The commutation argument. -/
lemma comm_of_kraus {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ] (B : κ → Matrix n n ℂ)
    (X : Matrix n n ℂ) (h1 : ∑ k, B k * (B k)ᴴ = 1) (h2 : ∑ k, (B k)ᴴ * B k = 1)
    (hX : ∑ k, B k * X * (B k)ᴴ = X) (k : κ) : X * B k = B k * X := by
  have key : ∑ k, ((X * B k - B k * X)ᴴ * (X * B k - B k * X)).trace = 0 := by
    have e : ∀ k, ((X * B k - B k * X)ᴴ * (X * B k - B k * X)).trace =
        (Xᴴ * X * (B k * (B k)ᴴ)).trace - (Xᴴ * (B k * X * (B k)ᴴ)).trace
        - star (Xᴴ * (B k * X * (B k)ᴴ)).trace + (Xᴴ * ((B k)ᴴ * B k) * X).trace := by
      intro k
      rw [← Matrix.trace_conjTranspose]
      simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.trace_sub, Matrix.conjTranspose_conjTranspose]
      have a1 : ((B k)ᴴ * Xᴴ * (X * B k)).trace = (Xᴴ * X * (B k * (B k)ᴴ)).trace := by
        rw [Matrix.mul_assoc, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
      have a2 : ((B k)ᴴ * Xᴴ * (B k * X)).trace = (Xᴴ * (B k * X * (B k)ᴴ)).trace := by
        rw [Matrix.mul_assoc, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
      have a3 : (Xᴴ * (B k)ᴴ * (X * B k)).trace = (B k * (Xᴴ * (B k)ᴴ) * X).trace := by
        rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
      rw [a1, a2, a3]; simp only [Matrix.mul_assoc]; ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← star_sum, ← Matrix.trace_sum,
      ← Matrix.mul_sum, ← Matrix.sum_mul, h1, h2, hX]
    rw [← Matrix.trace_conjTranspose]
    simp
  have nn : ∀ k, 0 ≤ ((X * B k - B k * X)ᴴ * (X * B k - B k * X)).trace := fun k =>
    (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg
  have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => nn k).1 key k (Finset.mem_univ _)
  exact sub_eq_zero.1 (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.1 this)

/-- Joint diagonalization of a commuting family of hermitian matrices. -/
lemma joint {d : ℕ} {ι : Type*} (T : ι → Matrix (Fin d) (Fin d) ℂ) (hT : ∀ i, (T i).IsHermitian)
    (hc : ∀ i j, T i * T j = T j * T i) :
    ∃ e : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)), ∀ i a, ∃ z : ℂ,
      Matrix.toEuclideanLin (T i) (e a) = z • e a := by
  classical
  let S : ι → Module.End ℂ (EuclideanSpace ℂ (Fin d)) := fun i => Matrix.toEuclideanLin (T i)
  have hS : ∀ i, (S i).IsSymmetric := fun i => Matrix.isSymmetric_toEuclideanLin_iff.2 (hT i)
  have hC : Pairwise (Function.onFun Commute S) := fun i j _ => by
    have : ∀ M N : Matrix (Fin d) (Fin d) ℂ, Matrix.toEuclideanLin (M * N)
        = Matrix.toEuclideanLin M ∘ₗ Matrix.toEuclideanLin N := by
      intro M N; ext x a; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    change S i * S j = S j * S i
    change Matrix.toEuclideanLin (T i) ∘ₗ Matrix.toEuclideanLin (T j) =
      Matrix.toEuclideanLin (T j) ∘ₗ Matrix.toEuclideanLin (T i)
    rw [← this, ← this, hc]
  have hI := LinearMap.IsSymmetric.directSum_isInternal_of_pairwise_commute hS hC
  have hO := LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces hS
  have hf := WellFoundedGT.finite_ne_bot_of_iSupIndep hI.submodule_iSupIndep
  have hI' := (DirectSum.isInternal_ne_bot_iff).2 hI
  haveI : Fintype {χ : ι → ℂ // (⨅ j, Module.End.eigenspace (S j) (χ j)) ≠ ⊥} := hf.fintype
  have hO' := hO.comp (Subtype.val_injective
    (p := fun χ : ι → ℂ => (⨅ j, Module.End.eigenspace (S j) (χ j)) ≠ ⊥))
  have hn : Module.finrank ℂ (EuclideanSpace ℂ (Fin d)) = d := by simp
  refine ⟨hI'.subordinateOrthonormalBasis hn hO', fun i a => ?_⟩
  have hm := hI'.subordinateOrthonormalBasis_subordinate hn a hO'
  exact ⟨_, Module.End.mem_eigenspace_iff.1 ((Submodule.mem_iInf _).1 hm i)⟩

abbrev E (d : ℕ) := EuclideanSpace ℂ (Fin d)
abbrev HH (d : ℕ) := EuclideanSpace ℂ (Fin d × Fin d)

noncomputable def rk {d : ℕ} (v : E d) : HH d := WithLp.toLp 2 fun p => v p.1 * conj (v p.2)
noncomputable def JJ (d : ℕ) : HH d := WithLp.toLp 2 fun p => if p.1 = p.2 then 1 else 0
def mt {d : ℕ} (X : HH d) : Matrix (Fin d) (Fin d) ℂ := fun a b => X (a, b)

lemma inner_rk {d : ℕ} (v w : E d) : inner ℂ (rk v) (rk w) = ((‖inner ℂ v w‖ ^ 2 : ℝ) : ℂ) := by
  have : ((‖inner ℂ v w‖ ^ 2 : ℝ) : ℂ) = inner ℂ v w * conj (inner ℂ v w) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [this]
  simp only [PiLp.inner_apply, rk, RCLike.inner_apply, Fintype.sum_prod_type, map_sum, map_mul,
    Complex.conj_conj, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma inner_JJ {d : ℕ} (X : HH d) : inner ℂ (JJ d) X = ∑ a, X (a, a) := by
  simp [PiLp.inner_apply, JJ, Fintype.sum_prod_type, apply_ite]

lemma complete {d : ℕ} (b : OrthonormalBasis (Fin d) ℂ (E d)) (x y : Fin d) :
    ∑ a, b a x * conj (b a y) = if x = y then 1 else 0 := by
  have h := b.sum_repr (EuclideanSpace.single y 1)
  have h' := congrArg (fun z : E d => z x) h
  simp only [b.repr_apply_apply] at h'
  simp [EuclideanSpace.inner_single_right] at h'
  rw [← h']
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

lemma sum_rk {d : ℕ} (b : OrthonormalBasis (Fin d) ℂ (E d)) : ∑ a, rk (b a) = JJ d := by
  ext p
  simpa [rk, JJ] using complete b p.1 p.2

lemma inner_rk_JJ {d : ℕ} (v : E d) (hv : ‖v‖ = 1) : inner ℂ (rk v) (JJ d) = 1 := by
  rw [← inner_conj_symm, inner_JJ]
  have h : inner ℂ v v = (1:ℂ) := by rw [inner_self_eq_norm_sq_to_K, hv]; simp
  have : ∑ a, (rk v) (a, a) = (1:ℂ) := by
    rw [← h, PiLp.inner_apply]; rfl
  rw [this]; simp

end MubGap

open MubGap OMA.S_arxiv_2111_05698_c2

set_option maxHeartbeats 2000000 in
theorem MubGap.extend (d : ℕ) (hd : 1 ≤ d)
    (b : Fin d → OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d))) (hb : MutuallyUnbiased b) :
    ∃ c : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)),
      ∀ i a j, ‖inner ℂ (b i a) (c j)‖ ^ 2 = 1 / (d : ℝ) := by
  classical
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  let P : Fin d → Fin d → HH d := fun i a => rk (b i a)
  have h1 : ∀ i, ∑ a, P i a = JJ d := fun i => sum_rk (b i)
  have h2 : ∀ i a j c, inner ℂ (P i a) (P j c) =
      if i = j then (if a = c then (1:ℂ) else 0) else 1 / d := by
    intro i a j c
    change inner ℂ (rk _) (rk _) = _
    rw [inner_rk]
    split_ifs with h h'
    · subst h; subst h'; simp
    · subst h; rw [(b i).orthonormal.2 h']; simp
    · rw [hb i j h]; simp
  have h3 : inner ℂ (JJ d) (JJ d) = (d : ℂ) := by rw [inner_JJ]; simp [JJ]
  have h4 : ∀ i a, inner ℂ (P i a) (JJ d) = 1 := fun i a => inner_rk_JJ _ ((b i).orthonormal.1 a)
  obtain ⟨B⟩ : Nonempty (OrthonormalBasis (Fin (Module.finrank ℂ (A P (JJ d)))) ℂ (A P (JJ d))) :=
    ⟨stdOrthonormalBasis ℂ (A P (JJ d))⟩
  have hL := L_eq hd0 h1 h2 h3 h4 B
  -- kernel
  have hK : ∀ x y z w, ∑ k, mt (B k : HH d) x y * conj (mt (B k : HH d) z w) =
      (if x = z ∧ y = w then 1 else 0) + (if x = y then 1 else 0) * (if z = w then 1 else 0)
        - ∑ i, ∑ a, (b i a x * conj (b i a y)) * conj (b i a z * conj (b i a w)) := by
    intro x y z w
    have h := congrArg (fun u : HH d => u (x, y)) (hL (EuclideanSpace.single (z, w) 1))
    simp only [L, inner_JJ] at h
    simp [EuclideanSpace.inner_single_right, P, rk, JJ, Prod.ext_iff] at h
    simp only [mt]
    refine (Finset.sum_congr rfl fun k _ => mul_comm _ _).trans (h.trans ?_)
    congr 1
    · congr 1
      by_cases h1 : x = y
      · subst h1
        by_cases h2 : z = w
        · subst h2; simp [Finset.filter_eq']
        · have : Finset.filter (fun t => t = z ∧ t = w) Finset.univ = (∅ : Finset (Fin d)) := by
            ext t; simp; rintro rfl; exact h2
          simp [this, h2]
      · simp [h1]
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
      simp; ring
  have hswap : ∀ x y z w, ∑ k, mt (B k : HH d) x y * conj (mt (B k : HH d) z w) =
      ∑ k, mt (B k : HH d) x z * conj (mt (B k : HH d) y w) := by
    intro x y z w
    rw [hK, hK]
    congr 1
    · by_cases h1 : x = y <;> by_cases h2 : z = w <;> by_cases h3 : x = z <;> by_cases h4 : y = w <;>
        simp_all
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
      simp; ring
  have hdiag : ∀ x y, ∑ c, ∑ k, mt (B k : HH d) c x * conj (mt (B k : HH d) c y) =
      if x = y then 1 else 0 := by
    intro x y
    have n1 : ∀ i a, ∑ c, b i a c * conj (b i a c) = 1 := by
      intro i a
      have h : inner ℂ (b i a) (b i a) = (1:ℂ) := by
        rw [inner_self_eq_norm_sq_to_K, (b i).orthonormal.1 a]; simp
      rw [← h, PiLp.inner_apply]; rfl
    simp only [hK, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have t : ∑ c, ∑ i, ∑ a, (b i a c * conj (b i a x)) * conj (b i a c * conj (b i a y)) =
        ∑ i : Fin d, if x = y then (1:ℂ) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm, eq_comm, ← ite_congr (propext eq_comm) (fun _ => rfl) (fun _ => rfl), ← complete (b i) y x]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← one_mul (b i a y * _), ← n1 i a, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp; ring
    rw [t]
    by_cases h : x = y
    · subst h; simp
    · have : ∑ c, (if c = x then (1:ℂ) else 0) * (if c = y then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun c _ => ?_
        by_cases h1 : c = x
        · subst h1; simp [h]
        · simp [h1]
      rw [this]
      simp [h]
  have hJ : JJ d ∈ A P (JJ d) := by
    intro i a; rw [h4, h3, div_self hd0]
  have hfix : ∀ X ∈ A P (JJ d), ∀ x y, ∑ k, (∑ z, ∑ w, conj (mt (B k : HH d) z w) * mt X z w) * mt (B k : HH d) x y = mt X x y := by
    intro X hX x y
    have h := congrArg Subtype.val (B.sum_repr ⟨X, hX⟩)
    have h := congrArg (fun u : HH d => u (x, y)) h
    simp only [B.repr_apply_apply] at h
    simp [PiLp.inner_apply, Fintype.sum_prod_type] at h
    simp only [mt]
    rw [← h]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => mul_comm _ _
  have hkr : ∀ X ∈ A P (JJ d), ∑ k, mt (B k : HH d) * mt X * (mt (B k : HH d))ᴴ = mt X := by
    intro X hX
    ext x y
    rw [← hfix X hX x y]
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
    have l : ∀ z w, ∑ k, mt (B k : HH d) x z * mt X z w * star (mt (B k : HH d) y w) =
        ∑ k, conj (mt (B k : HH d) z w) * mt X z w * mt (B k : HH d) x y := by
      intro z w
      have := congrArg (· * mt X z w) (hswap x z y w)
      simp only [Finset.sum_mul] at this
      refine (Finset.sum_congr rfl fun k _ => ?_).trans (this.trans (Finset.sum_congr rfl fun k _ => ?_))
      · simp; ring
      · ring
    calc _ = ∑ z, ∑ w, ∑ k, mt (B k : HH d) x z * mt X z w * star (mt (B k : HH d) y w) := by
            rw [Finset.sum_comm]; 
            conv_rhs => rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [Finset.sum_comm]
      _ = _ := by
            simp only [l]
            rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun _ => Finset.univ) (by simp)]
            conv_rhs => rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [Finset.sum_comm]
  have hmJ : mt (JJ d) = 1 := by ext x y; simp [mt, JJ, Matrix.one_apply]
  have k1 : ∑ k, mt (B k : HH d) * (mt (B k : HH d))ᴴ = 1 := by
    have := hkr _ hJ
    simpa [hmJ] using this
  have k2 : ∑ k, (mt (B k : HH d))ᴴ * mt (B k : HH d) = 1 := by
    ext x y
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Finset.sum_comm, Matrix.one_apply]
    have := hdiag y x
    simp only [eq_comm (a := y)] at this
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => mul_comm _ _
  have hcB : ∀ X ∈ A P (JJ d), ∀ k, mt X * mt (B k : HH d) = mt (B k : HH d) * mt X :=
    fun X hX k => comm_of_kraus (fun k => mt (B k : HH d)) _ k1 k2 (hkr X hX) k
  have hc : ∀ X ∈ A P (JJ d), ∀ Y ∈ A P (JJ d), mt X * mt Y = mt Y * mt X := by
    intro X hX Y hY
    have h := congrArg Subtype.val (B.sum_repr ⟨Y, hY⟩)
    have hY' : mt Y = ∑ k, (B.repr ⟨Y, hY⟩ k) • mt (B k : HH d) := by
      ext x y
      have h := congrArg (fun u : HH d => u (x, y)) h
      simpa [mt, Matrix.sum_apply] using h.symm
    rw [hY', Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by rw [Matrix.mul_smul, Matrix.smul_mul, hcB X hX]
  -- dimension
  have hdim : Module.finrank ℂ (A P (JJ d)) = d := by
    have n1 : ∀ i a, ∑ c, b i a c * conj (b i a c) = 1 := by
      intro i a
      have h : inner ℂ (b i a) (b i a) = (1:ℂ) := by
        rw [inner_self_eq_norm_sq_to_K, (b i).orthonormal.1 a]; simp
      rw [← h, PiLp.inner_apply]; rfl
    have q1 : ∑ x, ∑ y, ∑ k, mt (B k : HH d) x y * conj (mt (B k : HH d) x y) =
        (Module.finrank ℂ (A P (JJ d)) : ℂ) := by
      have : ∀ k, ∑ x, ∑ y, mt (B k : HH d) x y * conj (mt (B k : HH d) x y) = 1 := by
        intro k
        have h : inner ℂ (B k : HH d) (B k : HH d) = (1:ℂ) := by
          rw [inner_self_eq_norm_sq_to_K]
          have := B.orthonormal.1 k
          rw [Submodule.norm_coe] at *
          rw [this]; simp
        rw [← h, PiLp.inner_apply, Fintype.sum_prod_type]; rfl
      calc _ = ∑ k, ∑ x, ∑ y, mt (B k : HH d) x y * conj (mt (B k : HH d) x y) := by
            rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun _ => Finset.univ) (by simp)]
            rw [Finset.sum_comm]
            conv_rhs => rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_comm]
        _ = _ := by simp [this]
    have t : ∑ x, ∑ y, ∑ i, ∑ a, (b i a x * conj (b i a y)) * conj (b i a x * conj (b i a y)) =
        ∑ i : Fin d, ∑ a : Fin d, (1:ℂ) := by
      have : ∀ i a, ∑ x, ∑ y, (b i a x * conj (b i a y)) * conj (b i a x * conj (b i a y)) = 1 := by
        intro i a
        rw [← one_mul (1:ℂ)]
        nth_rw 1 [← n1 i a]
        rw [← n1 i a, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        simp; ring
      have c1 : ∀ x, ∑ y, ∑ i, ∑ a, (b i a x * conj (b i a y)) * conj (b i a x * conj (b i a y)) =
          ∑ i, ∑ a, ∑ y, (b i a x * conj (b i a y)) * conj (b i a x * conj (b i a y)) := by
        intro x
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
      simp only [c1]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm.trans
        (Finset.sum_congr rfl fun a _ => this i a)
    simp only [hK, Finset.sum_sub_distrib, Finset.sum_add_distrib, t] at q1
    simp at q1
    exact_mod_cast q1.symm
  -- star closed
  let st : HH d → HH d := fun X => WithLp.toLp 2 fun p => conj (X (p.2, p.1))
  have hst : ∀ X ∈ A P (JJ d), st X ∈ A P (JJ d) := by
    intro X hX i a
    have h := congrArg conj (mem_A.1 hX i a)
    rw [inner_JJ] at h ⊢
    simp only [map_div₀, map_sum] at h
    simp only [PiLp.inner_apply, P, rk, st, Fintype.sum_prod_type, map_sum] at h ⊢
    rw [Finset.sum_comm]
    simp at h ⊢
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
    ring
  have hmst : ∀ X, mt (st X) = (mt X)ᴴ := by intro X; ext x y; simp [mt, st]
  let T : {X : HH d // X ∈ A P (JJ d) ∧ (mt X).IsHermitian} → Matrix (Fin d) (Fin d) ℂ := fun X => mt X.1
  obtain ⟨e, he⟩ := joint T (fun X => X.2.2) (fun X Y => hc _ X.2.1 _ Y.2.1)
  have heig : ∀ X ∈ A P (JJ d), ∀ a, ∃ z : ℂ, Matrix.toEuclideanLin (mt X) (e a) = z • e a := by
    intro X hX a
    have hs := hst X hX
    obtain ⟨z1, hz1⟩ := he ⟨X + st X, add_mem hX hs, by
      have : mt (X + st X) = mt X + mt (st X) := rfl
      rw [this, hmst]; simp [Matrix.IsHermitian, add_comm]⟩ a
    obtain ⟨z2, hz2⟩ := he ⟨Complex.I • (X - st X), Submodule.smul_mem _ _ (sub_mem hX hs), by
      have : mt (Complex.I • (X - st X)) = Complex.I • (mt X - mt (st X)) := rfl
      rw [this, hmst]; simp [Matrix.IsHermitian, ← smul_neg]⟩ a
    refine ⟨(z1 - Complex.I * z2) / 2, ?_⟩
    have : mt X = (1/2 : ℂ) • (mt (X + st X) - Complex.I • mt (Complex.I • (X - st X))) := by
      ext x y
      simp only [mt, Matrix.smul_apply, Matrix.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      linear_combination ((1/2) * (X (x,y) - st X (x,y))) * Complex.I_mul_I
    rw [this]
    simp only [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply]
    simp only [T] at hz1 hz2
    rw [hz1, hz2]
    module
  have hle : A P (JJ d) ≤ Submodule.span ℂ (Set.range fun a => rk (e a)) := by
    intro X hX
    choose z hz using heig X hX
    have : X = ∑ a, z a • rk (e a) := by
      ext p
      obtain ⟨x, y⟩ := p
      have h : ∀ a, ∑ w, X (x, w) * e a w = z a * e a x := by
        intro a
        have := congrArg (fun u : E d => u x) (hz a)
        simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mt] using this
      have h' : ∑ a, (∑ w, X (x, w) * e a w) * conj (e a y) = X (x, y) := by
        simp only [Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, complete]
        simp
      rw [← h']
      simp [h, rk, mul_assoc]
    rw [this]
    exact sum_mem fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  have heq := Submodule.eq_of_le_of_finrank_le hle (by
    rw [hdim]
    exact (finrank_range_le_card _).trans (by simp))
  refine ⟨e, fun i a j => ?_⟩
  have hmem : rk (e j) ∈ A P (JJ d) := by rw [heq]; exact Submodule.subset_span ⟨j, rfl⟩
  have h := mem_A.1 hmem i a
  rw [← inner_conj_symm (JJ d), inner_rk_JJ _ (e.orthonormal.1 j)] at h
  change inner ℂ (rk _) (rk _) = _ at h
  rw [inner_rk] at h
  apply Complex.ofReal_injective
  rw [h]; simp

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_05698_c2.main := by
  intro d hd
  have ext1 : ∀ b : Fin d → OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)), MutuallyUnbiased b →
      ∃ c : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)),
        MutuallyUnbiased (Fin.snoc b c :
          Fin (d + 1) → OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d))) := by
    intro b hb
    obtain ⟨c, hc⟩ := MubGap.extend d hd b hb
    refine ⟨c, fun i j => ?_⟩
    refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
    · intro h; exact absurd rfl h
    · intro _ a c'
      simp only [Fin.snoc_last, Fin.snoc_castSucc]
      rw [norm_inner_symm]; exact hc _ _ _
    · intro _ a c'
      simp only [Fin.snoc_last, Fin.snoc_castSucc]
      exact hc _ _ _
    · intro h a c'
      simp only [Fin.snoc_castSucc]
      exact hb i j (fun h' => h (by rw [h'])) a c'
  refine ⟨ext1, ?_, ?_⟩
  · rintro ⟨b, hb⟩
    exact ⟨fun i => b i.castSucc, fun i j h => hb _ _ (fun h' => h (Fin.castSucc_injective _ h'))⟩
  · rintro ⟨b, hb⟩
    obtain ⟨c, hc⟩ := ext1 b hb
    exact ⟨_, hc⟩
