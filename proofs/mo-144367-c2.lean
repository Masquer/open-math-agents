import OMAStatements.S_mo_144367_c2
import Mathlib

namespace OMA.MO144367C2

open OMA.S_mo_144367_c2

open OMA.S_mo_144367_c2

theorem sq_two_aux : ∀ n : ℕ, ∀ x b : ℤ, x.natAbs + b.natAbs ≤ n → x ^ 2 = 2 * b ^ 2 →
    x = 0 ∧ b = 0 := by
  intro n
  induction n with
  | zero =>
    intro x b h _
    omega
  | succ n ih =>
    intro x b h hP
    have hx : Even x := by
      have h2 : Even (x ^ 2) := ⟨b ^ 2, by linear_combination hP⟩
      exact (Int.even_pow.1 h2).1
    obtain ⟨x', rfl⟩ := hx
    have h1 : b ^ 2 = 2 * x' ^ 2 := by
      have e : (2 : ℤ) * (b ^ 2 - 2 * x' ^ 2) = 0 := by linear_combination -hP
      have e2 := (mul_eq_zero.1 e).resolve_left (by norm_num)
      linarith
    have hb : Even b := by
      have h2 : Even (b ^ 2) := ⟨x' ^ 2, by linear_combination h1⟩
      exact (Int.even_pow.1 h2).1
    obtain ⟨b', rfl⟩ := hb
    have h3 : x' ^ 2 = 2 * b' ^ 2 := by
      have e : (2 : ℤ) * (x' ^ 2 - 2 * b' ^ 2) = 0 := by linear_combination -h1
      have e2 := (mul_eq_zero.1 e).resolve_left (by norm_num)
      linarith
    obtain ⟨hx0, hb0⟩ := ih x' b' (by omega) h3
    subst hx0 hb0
    simp

theorem n3step (p q r : ℤ) (h : p ^ 3 + 2 * q ^ 3 + 4 * r ^ 3 - 6 * p * q * r = 0) :
    ∃ p' : ℤ, p = 2 * p' ∧ q ^ 3 + 2 * r ^ 3 + 4 * p' ^ 3 - 6 * q * r * p' = 0 := by
  have hp : Even p := by
    have h2 : Even (p ^ 3) := ⟨-q ^ 3 - 2 * r ^ 3 + 3 * p * q * r, by linear_combination h⟩
    exact (Int.even_pow.1 h2).1
  obtain ⟨p', rfl⟩ := hp
  refine ⟨p', by ring, ?_⟩
  have e : (2 : ℤ) * (q ^ 3 + 2 * r ^ 3 + 4 * p' ^ 3 - 6 * q * r * p') = 0 := by
    linear_combination h
  exact (mul_eq_zero.1 e).resolve_left (by norm_num)

theorem n3 : ∀ n : ℕ, ∀ p q r : ℤ, p.natAbs + q.natAbs + r.natAbs ≤ n →
    p ^ 3 + 2 * q ^ 3 + 4 * r ^ 3 - 6 * p * q * r = 0 → p = 0 ∧ q = 0 ∧ r = 0 := by
  intro n
  induction n with
  | zero =>
    intro p q r h _
    omega
  | succ n ih =>
    intro p q r h hP
    obtain ⟨p', rfl, h1⟩ := n3step p q r hP
    obtain ⟨q', rfl, h2⟩ := n3step q r p' h1
    obtain ⟨r', rfl, h3⟩ := n3step r p' q' h2
    obtain ⟨hp, hq, hr⟩ := ih p' q' r' (by omega) h3
    subst hp hq hr
    simp

theorem det_zpow_q {r : ℕ} (A : Matrix (Fin r) (Fin r) ℚ) (z : ℤ) :
    (A ^ z).det = A.det ^ z := by
  obtain ⟨k, hk | hk⟩ := Int.eq_nat_or_neg z
  · rw [hk, zpow_natCast, zpow_natCast, Matrix.det_pow]
  · rw [hk, Matrix.zpow_neg_natCast, _root_.zpow_neg, zpow_natCast, Matrix.det_nonsing_inv,
      Matrix.det_pow, Ring.inverse_eq_inv]

theorem berend_gen {r : ℕ} (hr : 0 < r) (U D : Matrix (Fin r) (Fin r) ℤ)
    (hD : D = Matrix.diagonal (fun _ => (2 : ℤ)))
    (hdet : U.det = 1 ∨ U.det = -1)
    (hirr : ∀ n : ℕ, 1 ≤ n → Irreducible (U ^ n).charpoly)
    (hinf : ∀ n : ℕ, 1 ≤ n → U ^ n ≠ 1) :
    IsBerend (Submonoid.closure {U, D}) := by
  have hUS : U ∈ Submonoid.closure ({U, D} : Set (Matrix (Fin r) (Fin r) ℤ)) :=
    Submonoid.subset_closure (by simp)
  have hDS : D ∈ Submonoid.closure ({U, D} : Set (Matrix (Fin r) (Fin r) ℤ)) :=
    Submonoid.subset_closure (by simp)
  have hDc : ∀ A : Matrix (Fin r) (Fin r) ℤ, D * A = A * D := by
    intro A
    rw [hD]
    ext i j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]
  have h1 : Submonoid.closure ({U, D} : Set (Matrix (Fin r) (Fin r) ℤ)) ≤
      Submonoid.centralizer ({U, D} : Set (Matrix (Fin r) (Fin r) ℤ)) := by
    rw [Submonoid.closure_le]
    intro x hx
    rw [SetLike.mem_coe, Submonoid.mem_centralizer_iff]
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hg
    rcases hx with hx | hx <;> rcases hg with hg | hg
    · rw [hx, hg]
    · rw [hx, hg]
      exact hDc U
    · rw [hx, hg]
      exact (hDc U).symm
    · rw [hx, hg]
  have h2 : Submonoid.closure ({U, D} : Set (Matrix (Fin r) (Fin r) ℤ)) ≤
      Submonoid.centralizer
        (Submonoid.closure ({U, D} : Set (Matrix (Fin r) (Fin r) ℤ)) : Set (Matrix (Fin r) (Fin r) ℤ)) := by
    rw [Submonoid.closure_le]
    intro x hx
    rw [SetLike.mem_coe, Submonoid.mem_centralizer_iff]
    intro g hg
    exact ((Submonoid.mem_centralizer_iff.1 (h1 hg)) x hx).symm
  have hdq : (U.map (Int.cast : ℤ → ℚ)).det = ((U.det : ℤ) : ℚ) := (Int.cast_det U).symm
  have habs : |(U.map (Int.cast : ℤ → ℚ)).det| = 1 := by
    rw [hdq]
    rcases hdet with h | h <;> rw [h] <;> simp
  have hq : ∀ k : ℕ, 1 ≤ k → (U.map (Int.cast : ℤ → ℚ)) ^ k ≠ 1 := by
    intro k hk hc
    apply hinf k hk
    have e1 : (U.map (Int.cast : ℤ → ℚ)) ^ k = (Int.castRingHom ℚ).mapMatrix (U ^ k) := by
      rw [map_pow]
      rfl
    rw [e1] at hc
    have e2 : (Int.castRingHom ℚ).mapMatrix (U ^ k) = (Int.castRingHom ℚ).mapMatrix 1 := by
      rw [hc, map_one]
    exact Matrix.map_injective (RingHom.injective_int (Int.castRingHom ℚ)) e2
  refine { comm := ?_, nonsingular := ?_, irreducible := ?_, expanding := ?_, independent := ?_ }
  · intro A hA B hB
    exact (Submonoid.mem_centralizer_iff.1 (h2 hB)) A hA
  · intro A hA
    induction hA using Submonoid.closure_induction with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with hx | hx
      · rw [hx]
        rcases hdet with h | h <;> rw [h] <;> norm_num
      · rw [hx, hD, Matrix.det_diagonal]
        exact Finset.prod_ne_zero_iff.2 (fun _ _ => by norm_num)
    | one => simp
    | mul x y _ _ hx hy =>
      rw [Matrix.det_mul]
      exact mul_ne_zero hx hy
  · exact ⟨U, hUS, hirr⟩
  · intro v _ _
    refine ⟨D, hDS, 2, ?_, by norm_num⟩
    rw [hD, Matrix.diagonal_map Int.cast_zero]
    funext i
    rw [Matrix.mulVec_diagonal]
    simp
  · refine ⟨U, hUS, D, hDS, ?_⟩
    intro m n h
    have hDq : D.map (Int.cast : ℤ → ℚ) = Matrix.diagonal (fun _ => (2 : ℚ)) := by
      rw [hD, Matrix.diagonal_map Int.cast_zero]
      simp
    rw [hDq] at h
    have hdet2 : (Matrix.diagonal (fun _ : Fin r => (2 : ℚ))).det = 2 ^ r := by
      rw [Matrix.det_diagonal]
      simp
    have hd := congrArg Matrix.det h
    rw [det_zpow_q, det_zpow_q, hdet2] at hd
    have hd' := congrArg abs hd
    rw [abs_zpow, habs, one_zpow, abs_zpow, abs_of_nonneg (show (0 : ℚ) ≤ 2 ^ r by positivity)] at hd'
    have hne : (2 : ℚ) ^ r ≠ 1 := (one_lt_pow₀ (by norm_num : (1 : ℚ) < 2) hr.ne').ne'
    have hn : n = 0 := (zpow_eq_one_iff_right₀ (by positivity) hne).1 hd'.symm
    subst hn
    rw [zpow_zero] at h
    refine ⟨?_, rfl⟩
    obtain ⟨k, hk | hk⟩ := Int.eq_nat_or_neg m
    · rw [hk, zpow_natCast] at h
      rw [hk]
      by_contra hk0
      exact hq k (by omega) h
    · rw [hk, Matrix.zpow_neg_natCast] at h
      rw [hk]
      by_contra hk0
      have hu : IsUnit ((U.map (Int.cast : ℤ → ℚ)) ^ k).det := by
        rw [Matrix.det_pow]
        refine isUnit_iff_ne_zero.2 (pow_ne_zero _ ?_)
        intro h0
        rw [h0] at habs
        simp at habs
      have h3 := Matrix.mul_nonsing_inv _ hu
      rw [h, mul_one] at h3
      exact hq k (by omega) h3

theorem m2eq (a b c d a' b' c' d' : ℤ) (h1 : a = a') (h2 : b = b') (h3 : c = c') (h4 : d = d') :
    (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℤ) = !![a', b'; c', d'] := by
  subst h1 h2 h3 h4
  rfl

theorem m3eq (a b c d e f g h i a' b' c' d' e' f' g' h' i' : ℤ) (h1 : a = a') (h2 : b = b')
    (h3 : c = c') (h4 : d = d') (h5 : e = e') (h6 : f = f') (h7 : g = g') (h8 : h = h')
    (h9 : i = i') :
    (!![a, b, c; d, e, f; g, h, i] : Matrix (Fin 3) (Fin 3) ℤ) =
      !![a', b', c'; d', e', f'; g', h', i'] := by
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9
  rfl

theorem U2pow : ∀ n : ℕ, ∃ a b : ℤ, 0 < a ∧ 0 ≤ b ∧ (1 ≤ n → 0 < b) ∧
    (!![1, 2; 1, 1] : Matrix (Fin 2) (Fin 2) ℤ) ^ n = !![a, 2 * b; b, a] := by
  intro n
  induction n with
  | zero =>
    refine ⟨1, 0, by norm_num, le_rfl, by omega, ?_⟩
    rw [pow_zero, Matrix.one_fin_two]
    exact m2eq _ _ _ _ _ _ _ _ rfl (by ring) rfl rfl
  | succ n ih =>
    obtain ⟨a, b, ha, hb, _, h⟩ := ih
    refine ⟨a + 2 * b, a + b, by omega, by omega, fun _ => by omega, ?_⟩
    rw [pow_succ, h, Matrix.mul_fin_two]
    exact m2eq _ _ _ _ _ _ _ _ (by ring) (by ring) (by ring) (by ring)

theorem U3pow : ∀ n : ℕ, ∃ x y z : ℤ, 0 < x ∧ 0 ≤ y ∧ 0 ≤ z ∧ (1 ≤ n → 0 < y) ∧
    (!![1, 2, 2; 1, 1, 2; 1, 1, 1] : Matrix (Fin 3) (Fin 3) ℤ) ^ n =
      !![x, 2 * z, 2 * y; y, x, 2 * z; z, y, x] := by
  intro n
  induction n with
  | zero =>
    refine ⟨1, 0, 0, by norm_num, le_rfl, le_rfl, by omega, ?_⟩
    rw [pow_zero, Matrix.one_fin_three]
    exact m3eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl (by ring) (by ring) rfl rfl (by ring) rfl rfl rfl
  | succ n ih =>
    obtain ⟨x, y, z, hx, hy, hz, _, h⟩ := ih
    refine ⟨x + 2 * y + 2 * z, x + y + 2 * z, x + y + z, by omega, by omega, by omega,
      fun _ => by omega, ?_⟩
    rw [pow_succ, h, Matrix.mul_fin_three]
    exact m3eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by ring) (by ring) (by ring) (by ring) (by ring)
      (by ring) (by ring) (by ring) (by ring)

theorem det2 (t a b : ℤ) :
    (Matrix.scalar (Fin 2) t - (!![a, 2 * b; b, a] : Matrix (Fin 2) (Fin 2) ℤ)).det =
      (t - a) ^ 2 - 2 * b ^ 2 := by
  rw [Matrix.det_fin_two, Matrix.scalar_apply]
  simp
  ring

theorem det3 (t x y z : ℤ) :
    (Matrix.scalar (Fin 3) t -
      (!![x, 2 * z, 2 * y; y, x, 2 * z; z, y, x] : Matrix (Fin 3) (Fin 3) ℤ)).det =
      (t - x) ^ 3 + 2 * (-y) ^ 3 + 4 * (-z) ^ 3 - 6 * (t - x) * (-y) * (-z) := by
  rw [Matrix.det_fin_three, Matrix.scalar_apply]
  simp
  ring

theorem irr2 (n : ℕ) (hn : 1 ≤ n) :
    Irreducible ((!![1, 2; 1, 1] : Matrix (Fin 2) (Fin 2) ℤ) ^ n).charpoly := by
  obtain ⟨a, b, _, _, hb, h⟩ := U2pow n
  have hb' := hb hn
  rw [h]
  have hm := Matrix.charpoly_monic (!![a, 2 * b; b, a] : Matrix (Fin 2) (Fin 2) ℤ)
  rw [Polynomial.Monic.irreducible_iff_roots_eq_zero_of_degree_le_three hm
    (by rw [Matrix.charpoly_natDegree_eq_dim]; simp)
    (by rw [Matrix.charpoly_natDegree_eq_dim]; simp)]
  apply Multiset.eq_zero_of_forall_notMem
  intro t ht
  rw [Polynomial.mem_roots hm.ne_zero, Polynomial.IsRoot.def, Matrix.eval_charpoly, det2] at ht
  have h2 : (t - a) ^ 2 = 2 * b ^ 2 := by linarith
  have h3 := (sq_two_aux _ _ _ le_rfl h2).2
  omega

theorem irr3 (n : ℕ) (hn : 1 ≤ n) :
    Irreducible ((!![1, 2, 2; 1, 1, 2; 1, 1, 1] : Matrix (Fin 3) (Fin 3) ℤ) ^ n).charpoly := by
  obtain ⟨x, y, z, _, _, _, hy, h⟩ := U3pow n
  have hy' := hy hn
  rw [h]
  have hm := Matrix.charpoly_monic
    (!![x, 2 * z, 2 * y; y, x, 2 * z; z, y, x] : Matrix (Fin 3) (Fin 3) ℤ)
  rw [Polynomial.Monic.irreducible_iff_roots_eq_zero_of_degree_le_three hm
    (by rw [Matrix.charpoly_natDegree_eq_dim]; simp)
    (by rw [Matrix.charpoly_natDegree_eq_dim]; simp)]
  apply Multiset.eq_zero_of_forall_notMem
  intro t ht
  rw [Polynomial.mem_roots hm.ne_zero, Polynomial.IsRoot.def, Matrix.eval_charpoly, det3] at ht
  have h3 := (n3 _ _ _ _ le_rfl ht).2.1
  omega

theorem inf2 (n : ℕ) (hn : 1 ≤ n) : (!![1, 2; 1, 1] : Matrix (Fin 2) (Fin 2) ℤ) ^ n ≠ 1 := by
  obtain ⟨a, b, _, _, hb, h⟩ := U2pow n
  have hb' := hb hn
  intro hc
  rw [h] at hc
  have h10 := congrFun (congrFun hc 1) 0
  simp at h10
  omega

theorem inf3 (n : ℕ) (hn : 1 ≤ n) :
    (!![1, 2, 2; 1, 1, 2; 1, 1, 1] : Matrix (Fin 3) (Fin 3) ℤ) ^ n ≠ 1 := by
  obtain ⟨x, y, z, _, _, _, hy, h⟩ := U3pow n
  have hy' := hy hn
  intro hc
  rw [h] at hc
  have h10 := congrFun (congrFun hc 1) 0
  simp at h10
  omega

theorem main' : 
    IsBerend (Submonoid.closure {!![1, 2; 1, 1], !![2, 0; 0, 2]}) ∧
    IsBerend (Submonoid.closure
      {!![1, 2, 2; 1, 1, 2; 1, 1, 1], !![2, 0, 0; 0, 2, 0; 0, 0, 2]})
    := by
  refine ⟨?_, ?_⟩
  · refine berend_gen (by norm_num) _ _ ?_ (Or.inr ?_) irr2 inf2
    · ext i j
      fin_cases i <;> fin_cases j <;> rfl
    · rw [Matrix.det_fin_two_of]
      norm_num
  · refine berend_gen (by norm_num) _ _ ?_ (Or.inl ?_) irr3 inf3
    · ext i j
      fin_cases i <;> fin_cases j <;> rfl
    · rw [Matrix.det_fin_three]
      simp

end OMA.MO144367C2

theorem OMA.solution : type_of% @OMA.S_mo_144367_c2.main := by
  exact OMA.MO144367C2.main'
