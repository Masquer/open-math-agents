import OMAStatements.S_mo_484138
import Mathlib

namespace OMA.MO484138

open OMA.S_mo_484138

open OMA.S_mo_484138

theorem ker_mk {R : Type} [Ring R] (I : TwoSidedIdeal R) (x : R) :
    I.ringCon.mk' x = 0 ↔ x ∈ I := by
  have h := TwoSidedIdeal.mem_ker I.ringCon.mk' (x := x)
  rw [TwoSidedIdeal.ker_ringCon_mk'] at h
  exact h.symm

theorem tr_neg {A : Type} [Ring A] (gr : ℤ → AddSubgroup A) (d : A →+ A) (n : ℤ) (h : n < 0) :
    truncLe0 A gr d n = gr n := by
  unfold truncLe0
  rw [if_pos h]

theorem tr_zero {A : Type} [Ring A] (gr : ℤ → AddSubgroup A) (d : A →+ A) (x : A) :
    x ∈ truncLe0 A gr d 0 ↔ (x ∈ gr 0 ∧ d x = 0) := by
  unfold truncLe0
  rw [if_neg (lt_irrefl 0), if_pos rfl]
  exact Iff.rfl

theorem tr_pos {A : Type} [Ring A] (gr : ℤ → AddSubgroup A) (d : A →+ A) (n : ℤ) (h : 0 < n) :
    truncLe0 A gr d n = ⊥ := by
  unfold truncLe0
  rw [if_neg (not_lt.mpr h.le), if_neg (ne_of_gt h)]

theorem tr_pos_zero {A : Type} [Ring A] (gr : ℤ → AddSubgroup A) (d : A →+ A) (n : ℤ)
    (h : 0 < n) (x : A) (hx : x ∈ truncLe0 A gr d n) : x = 0 := by
  rw [tr_pos gr d n h] at hx
  exact (AddSubgroup.mem_bot).mp hx

theorem tr_le {A : Type} [Ring A] (gr : ℤ → AddSubgroup A) (d : A →+ A) (n : ℤ) (x : A)
    (hx : x ∈ truncLe0 A gr d n) : x ∈ gr n := by
  rcases lt_trichotomy n 0 with h | h | h
  · rwa [tr_neg gr d n h] at hx
  · subst h
    exact ((tr_zero gr d x).mp hx).1
  · rw [tr_pos_zero gr d n h x hx]
    exact zero_mem _

theorem d_one {A : Type} [Ring A] (gr : ℤ → AddSubgroup A) (d : A →+ A)
    (h : IsDGAlgebra A gr d) : d 1 = 0 := by
  obtain ⟨h1, -, -, -, hl⟩ := h
  have h2 := hl 0 1 1 h1
  rw [if_pos (by norm_num)] at h2
  simp only [mul_one, one_mul] at h2
  have h3 : d 1 + d 1 = d 1 + 0 := by
    rw [add_zero]
    exact h2.symm
  exact add_left_cancel h3

def Z0 {A : Type} [Ring A] (gr : ℤ → AddSubgroup A) (d : A →+ A) (h : IsDGAlgebra A gr d) :
    Subring A where
  carrier := {x | x ∈ gr 0 ∧ d x = 0}
  mul_mem' := by
    intro a b ha hb
    refine ⟨?_, ?_⟩
    · have h2 := h.2.1 0 0 a b ha.1 hb.1
      rwa [add_zero] at h2
    · have h2 := h.2.2.2.2 0 a b ha.1
      rw [if_pos (by norm_num), ha.2, hb.2, zero_mul, mul_zero, add_zero] at h2
      exact h2
  one_mem' := ⟨h.1, d_one gr d h⟩
  add_mem' := by
    intro a b ha hb
    exact ⟨add_mem ha.1 hb.1, by rw [map_add, ha.2, hb.2, add_zero]⟩
  zero_mem' := ⟨zero_mem _, map_zero _⟩
  neg_mem' := by
    intro a ha
    exact ⟨neg_mem ha.1, by rw [map_neg, ha.2, neg_zero]⟩

theorem z0_mem {A : Type} [Ring A] (gr : ℤ → AddSubgroup A) (d : A →+ A)
    (h : IsDGAlgebra A gr d) (x : A) : x ∈ Z0 gr d h ↔ (x ∈ gr 0 ∧ d x = 0) := Iff.rfl

def BI {A : Type} [Ring A] (gr : ℤ → AddSubgroup A) (d : A →+ A) (h : IsDGAlgebra A gr d) :
    TwoSidedIdeal (Z0 gr d h) :=
  TwoSidedIdeal.mk' {z | ∃ y, y ∈ gr (-1) ∧ d y = z.1}
    ⟨0, zero_mem _, map_zero _⟩
    (by
      rintro x y ⟨a, ha, hax⟩ ⟨b, hb, hby⟩
      exact ⟨a + b, add_mem ha hb, by rw [Subring.coe_add, map_add, hax, hby]⟩)
    (by
      rintro x ⟨a, ha, hax⟩
      exact ⟨-a, neg_mem ha, by rw [Subring.coe_neg, map_neg, hax]⟩)
    (by
      rintro x y ⟨b, hb, hby⟩
      have hx := (z0_mem gr d h x.1).mp x.2
      refine ⟨x.1 * b, ?_, ?_⟩
      · have h2 := h.2.1 0 (-1) x.1 b hx.1 hb
        rwa [zero_add] at h2
      · have h2 := h.2.2.2.2 0 x.1 b hx.1
        rw [if_pos (by norm_num), hx.2, zero_mul, zero_add, hby] at h2
        rw [Subring.coe_mul]
        exact h2)
    (by
      rintro x y ⟨a, ha, hax⟩
      have hy := (z0_mem gr d h y.1).mp y.2
      refine ⟨a * y.1, ?_, ?_⟩
      · have h2 := h.2.1 (-1) 0 a y.1 ha hy.1
        rwa [add_zero] at h2
      · have h2 := h.2.2.2.2 (-1) a y.1 ha
        rw [hy.2, mul_zero, neg_zero, ite_self, add_zero, hax] at h2
        rw [Subring.coe_mul]
        exact h2)

theorem bi_mem {A : Type} [Ring A] (gr : ℤ → AddSubgroup A) (d : A →+ A)
    (h : IsDGAlgebra A gr d) (z : Z0 gr d h) :
    z ∈ BI gr d h ↔ ∃ y, y ∈ gr (-1) ∧ d y = z.1 :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ z

theorem main' : 
    (∀ (A : Type) [Ring A] (gr : ℤ → AddSubgroup A) (d : A →+ A),
       IsDGAlgebra A gr d →
       (∀ n : ℤ, n ≠ 0 → IsSubAcyclicAt A gr d n) →
       IsDGAlgebra A (truncLe0 A gr d) d ∧
       IsDGMorphism A A (truncLe0 A gr d) d gr d (RingHom.id A) ∧
       (∀ n : ℤ, IsCohomIsoAt A A (truncLe0 A gr d) d gr d (RingHom.id A) n) ∧
       ∃ (Z0 : Subring A) (H0 : Type) (_ : Ring H0) (π : Z0 →+* H0),
         (∀ x : A, x ∈ Z0 ↔ x ∈ truncLe0 A gr d 0) ∧
         (∀ x : Z0, ∀ y : A, y ∈ gr (-1) →
           ∃ dy : Z0, (dy : A) = d y ∧ π (x + dy) = π x) ∧
         (∀ x : Z0, π x = 0 → ∃ y : A, y ∈ gr (-1) ∧ d y = (x : A)) ∧
         (∀ h : H0, ∃ x : Z0, π x = h) ∧
         (∀ n : ℤ, n ≠ 0 → IsSubAcyclicAt A (truncLe0 A gr d) d n ∧
           IsSubAcyclicAt H0 (concDeg0 H0) 0 n)) ∧
    (∃ (A : Type) (_ : Ring A) (gr : ℤ → AddSubgroup A) (d : A →+ A),
       IsDGAlgebra A gr d ∧
       ¬ IsSubAcyclicAt A gr d 1 ∧
       ∀ (H0 : Type) [Ring H0] (φ : A →+* H0),
         IsDGMorphism A H0 gr d (concDeg0 H0) 0 φ →
         ¬ IsCohomIsoAt A H0 gr d (concDeg0 H0) 0 φ 1) ∧
    (∀ (R : Type) [CommRing R]
       (B C : ℤ → Type)
       [∀ n, AddCommGroup (B n)] [∀ n, Module R (B n)]
       [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)]
       (dB : ∀ n : ℤ, B n →ₗ[R] B (n + 1))
       (dC : ∀ n : ℤ, C n →ₗ[R] C (n + 1))
       (p : ∀ n : ℤ, B n →ₗ[R] C n)
       (σ : ∀ n : ℤ, C n →ₗ[R] B n),
       (∀ n (x : B n), dB (n + 1) (dB n x) = 0) →
       (∀ n (x : C n), dC (n + 1) (dC n x) = 0) →
       (∀ n (x : B n), p (n + 1) (dB n x) = dC n (p n x)) →
       (∀ n (c : C n), p n (σ n c) = c) →
       IsContractible R C dC →
       (∀ n (c : C (n + 1)), dC (n + 1) c = 0 → ∃ u : C n, dC n u = c) ∧
       ∃ σ' : ∀ n : ℤ, C (n + 1) →ₗ[R] B (n + 1),
         (∀ n (c : C (n + 1)), p (n + 1) (σ' n c) = c) ∧
         (∀ n (c : C (n + 1)), dB (n + 1) (σ' n c) = σ' (n + 1) (dC (n + 1) c)))
    := by
  refine ⟨?_, ?_, ?_⟩
  · intro A _ gr d h hac
    obtain ⟨h1, hmul, hdd, hdeg, hleib⟩ := id h
    refine ⟨⟨?_, ?_, hdd, ?_, ?_⟩, ⟨fun n x hx => tr_le gr d n x hx, fun x => rfl⟩, ?_, ?_⟩
    · exact (tr_zero gr d 1).mpr ⟨h1, d_one gr d h⟩
    · intro m n a b ha hb
      rcases lt_or_ge 0 m with hm | hm
      · rw [tr_pos_zero gr d m hm a ha, zero_mul]
        exact zero_mem _
      rcases lt_or_ge 0 n with hn | hn
      · rw [tr_pos_zero gr d n hn b hb, mul_zero]
        exact zero_mem _
      have hab := hmul m n a b (tr_le gr d m a ha) (tr_le gr d n b hb)
      rcases lt_or_ge (m + n) 0 with hmn | hmn
      · rw [tr_neg gr d (m + n) hmn]
        exact hab
      · have hm0 : m = 0 := by omega
        have hn0 : n = 0 := by omega
        subst hm0
        subst hn0
        have ha' := (tr_zero gr d a).mp ha
        have hb' := (tr_zero gr d b).mp hb
        rw [add_zero] at hab ⊢
        refine (tr_zero gr d (a * b)).mpr ⟨hab, ?_⟩
        have h2 := hleib 0 a b ha'.1
        rw [if_pos (by norm_num), ha'.2, hb'.2, zero_mul, mul_zero, add_zero] at h2
        exact h2
    · intro n x hx
      rcases lt_trichotomy n (-1) with hn | hn | hn
      · rw [tr_neg gr d (n + 1) (by omega)]
        rw [tr_neg gr d n (by omega)] at hx
        exact hdeg n x hx
      · subst hn
        rw [tr_neg gr d (-1) (by norm_num)] at hx
        have h2 := hdeg (-1) x hx
        rw [show (-1 : ℤ) + 1 = 0 from by norm_num] at h2 ⊢
        exact (tr_zero gr d (d x)).mpr ⟨h2, hdd x⟩
      · rcases lt_or_ge 0 n with hn0 | hn0
        · rw [tr_pos_zero gr d n hn0 x hx, map_zero]
          exact zero_mem _
        · have hn1 : n = 0 := by omega
          subst hn1
          rw [((tr_zero gr d x).mp hx).2]
          exact zero_mem _
    · intro m a b ha
      exact hleib m a b (tr_le gr d m a ha)
    · intro n
      refine ⟨?_, ?_⟩
      · rintro x hx - ⟨y', hy', hy'x⟩
        rcases lt_or_ge 0 n with hn | hn
        · refine ⟨0, zero_mem _, ?_⟩
          rw [map_zero, tr_pos_zero gr d n hn x hx]
        · refine ⟨y', ?_, hy'x⟩
          rw [tr_neg gr d (n - 1) (by omega)]
          exact hy'
      · intro x' hx' hdx'
        rcases lt_trichotomy n 0 with hn | hn | hn
        · refine ⟨x', ?_, hdx', 0, zero_mem _, ?_⟩
          · rw [tr_neg gr d n hn]
            exact hx'
          · rw [map_zero]
            exact sub_self x'
        · subst hn
          refine ⟨x', (tr_zero gr d x').mpr ⟨hx', hdx'⟩, hdx', 0, zero_mem _, ?_⟩
          rw [map_zero]
          exact sub_self x'
        · obtain ⟨y, hy, hdy⟩ := hac n (by omega) x' hx' hdx'
          refine ⟨0, zero_mem _, map_zero d, y, hy, ?_⟩
          rw [map_zero, sub_zero]
          exact hdy.symm
    · refine ⟨Z0 gr d h, (BI gr d h).ringCon.Quotient, inferInstance, (BI gr d h).ringCon.mk',
        ?_, ?_, ?_, ?_, ?_⟩
      · intro x
        rw [tr_zero]
        exact z0_mem gr d h x
      · intro x y hy
        have hy0 : d y ∈ gr 0 := by
          have h2 := hdeg (-1) y hy
          rwa [show (-1 : ℤ) + 1 = 0 from by norm_num] at h2
        have hmem : d y ∈ Z0 gr d h := (z0_mem gr d h _).mpr ⟨hy0, hdd y⟩
        have hk : (BI gr d h).ringCon.mk' ⟨d y, hmem⟩ = 0 :=
          (ker_mk _ _).mpr ((bi_mem gr d h _).mpr ⟨y, hy, rfl⟩)
        refine ⟨⟨d y, hmem⟩, rfl, ?_⟩
        rw [map_add, hk, add_zero]
      · intro x hx
        exact (bi_mem gr d h x).mp ((ker_mk _ _).mp hx)
      · intro q
        exact (BI gr d h).ringCon.mk'_surjective q
      · intro n hn
        refine ⟨?_, ?_⟩
        · intro x hx hdx
          rcases lt_or_ge 0 n with hn0 | hn0
          · refine ⟨0, zero_mem _, ?_⟩
            rw [map_zero, tr_pos_zero gr d n hn0 x hx]
          · have hn1 : n < 0 := by omega
            rw [tr_neg gr d n hn1] at hx
            obtain ⟨y, hy, hdy⟩ := hac n hn x hx hdx
            refine ⟨y, ?_, hdy⟩
            rw [tr_neg gr d (n - 1) (by omega)]
            exact hy
        · intro x hx _
          have hx0 : x = 0 := by
            unfold concDeg0 at hx
            rw [if_neg hn] at hx
            exact (AddSubgroup.mem_bot).mp hx
          subst hx0
          exact ⟨0, zero_mem _, rfl⟩
  · refine ⟨ℤ, inferInstance, fun _ => ⊤, 0, ?_, ?_, ?_⟩
    · refine ⟨AddSubgroup.mem_top _, fun _ _ _ _ _ _ => AddSubgroup.mem_top _, fun _ => rfl,
        fun _ _ _ => AddSubgroup.mem_top _, ?_⟩
      intro m a b _
      simp
    · intro hsub
      obtain ⟨y, -, hy⟩ := hsub 1 (AddSubgroup.mem_top _) rfl
      have hy' : (0 : ℤ) = 1 := hy
      omega
    · intro H0 _ φ hφ hiso
      have h1 : φ 1 = 0 := by
        have h2 := hφ.1 1 1 (AddSubgroup.mem_top _)
        unfold concDeg0 at h2
        rw [if_neg (by norm_num)] at h2
        exact (AddSubgroup.mem_bot).mp h2
      obtain ⟨y, -, hy⟩ := hiso.1 1 (AddSubgroup.mem_top _) rfl ⟨0, zero_mem _, h1.symm⟩
      have hy' : (0 : ℤ) = 1 := hy
      omega
  · intro R _ B C _ _ _ _ dB dC p σ hB hC hp hσ hcon
    obtain ⟨s, hs⟩ := hcon
    refine ⟨?_, fun n => (dB n).comp ((σ n).comp (s n)) +
      (σ (n + 1)).comp ((s (n + 1)).comp (dC (n + 1))), ?_, ?_⟩
    · intro n c hc
      have h2 := hs n c
      rw [hc, map_zero, add_zero] at h2
      exact ⟨s n c, h2⟩
    · intro n c
      simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add]
      rw [hp, hσ, hσ]
      exact hs n c
    · intro n c
      simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add]
      rw [hB, hC, map_zero, map_zero, zero_add, add_zero]

end OMA.MO484138

theorem OMA.solution : type_of% @OMA.S_mo_484138.main := by
  exact OMA.MO484138.main'
