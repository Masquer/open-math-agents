import OMAStatements.S_mo_445894
import Mathlib

namespace OMA.MO445894

open OMA.S_mo_445894

open OMA.S_mo_445894

open OMA.S_mo_445894
theorem main' : 
    ∀ {K A : Type} [Field K] [CharZero K] [Ring A] [Algebra K A]
    (F : Tower K A) (q : ℤ),
    (∀ x, UnionPart F q x → F.d x = 0 → ∃ a y, a ∈ F.T 0 q ∧ F.d a = 0 ∧
      UnionPart F (q-1) y ∧ x = a + F.d y) ∧
    (∀ a, a ∈ F.T 0 q → (∃ y, UnionPart F (q-1) y ∧ F.d y = a) →
      ∃ z, z ∈ F.T 0 (q-1) ∧ F.d z = a)
    := by
  intro K A _ _ _ _ F q0
  have hO_add : ∀ (u v : A) (r : ℕ) (x y : A), O u v r (x + y) = O u v r x + O u v r y := fun u v r x y => mul_add _ _ _
  have hidx : ∀ (n : ℕ) (p p2 : ℤ) (x : A), p = p2 → x ∈ F.T n p → x ∈ F.T n p2 := by
    intro n p p2 x h hx
    rw [← h]
    exact hx
  have hd : ∀ (n : ℕ) (a : A) (m : ℕ) (b c : Fin m → A), F.d (poly (F.u n) (F.v n) a b c) = poly (F.u n) (F.v n) (F.d a) (fun r => F.d (b r)) (fun r => ((r.val : K) + 1) • b r - F.d (c r)) := by
    intro n a m b c
    unfold poly
    rw [map_add, map_sum]
    congr 1
    refine Finset.sum_congr rfl (fun r _ => ?_)
    show F.d (E (F.u n) r.val (b r) + O (F.u n) (F.v n) r.val (c r)) = E (F.u n) r.val (F.d (b r)) + O (F.u n) (F.v n) r.val (((r.val : K) + 1) • b r - F.d (c r))
    rw [map_add, F.de, F.do', sub_eq_add_neg, hO_add, add_assoc]
  have hco : ∀ (n : ℕ) (q : ℤ) (m : ℕ) (b c : Fin m → A), Coeff (F.T n) q b c → Coeff (F.T n) (q + 1) (fun r => F.d (b r)) (fun r => ((r.val : K) + 1) • b r - F.d (c r)) := by
    intro n q m b c h r
    obtain ⟨hb, hc⟩ := h r
    refine And.intro ?_ ?_
    · exact hidx n _ _ _ (by ring) (F.diff n _ _ hb)
    · exact (F.T n _).sub_mem ((F.T n _).smul_mem _ (hidx n _ _ _ (by ring) hb)) (hidx n _ _ _ (by ring) (F.diff n _ _ hc))
  have hstep : ∀ (n : ℕ) (q : ℤ) (x : A), x ∈ F.T (n + 1) q → ∀ t : A, t ∈ F.T n (q + 1) → F.d x = t → ∃ (a : A) (m : ℕ) (b c : Fin m → A), a ∈ F.T n q ∧ Coeff (F.T n) q b c ∧ x = poly (F.u n) (F.v n) a b c ∧ F.d a = t ∧ (∀ r, F.d (b r) = 0) ∧ ∀ r, ((r.val : K) + 1) • b r = F.d (c r) := by
    intro n q x hx t ht hdx
    obtain ⟨a, m, b, c, ha, hbc, rfl⟩ := F.expand n q x hx
    have h0 : poly (F.u n) (F.v n) (F.d a - t) (fun r => F.d (b r)) (fun r => ((r.val : K) + 1) • b r - F.d (c r)) = 0 := by
      have e : poly (F.u n) (F.v n) (F.d a - t) (fun r => F.d (b r)) (fun r => ((r.val : K) + 1) • b r - F.d (c r)) = poly (F.u n) (F.v n) (F.d a) (fun r => F.d (b r)) (fun r => ((r.val : K) + 1) • b r - F.d (c r)) - t := by
        unfold poly
        abel
      rw [e, ← hd n a m b c, hdx, sub_self]
    obtain ⟨h1, h2, h3⟩ := F.free n (q + 1) (F.d a - t) _ _ ((F.T n _).sub_mem (F.diff n q a ha) ht) (hco n q m b c hbc) h0
    exact ⟨a, m, b, c, ha, hbc, rfl, sub_eq_zero.mp h1, h2, fun r => sub_eq_zero.mp (h3 r)⟩
  have h1step : ∀ (n : ℕ) (q : ℤ) (x : A), x ∈ F.T (n + 1) q → F.d x = 0 → ∃ a y, a ∈ F.T n q ∧ F.d a = 0 ∧ y ∈ F.T (n + 1) (q - 1) ∧ x = a + F.d y := by
    intro n q x hx hdx
    obtain ⟨a, m, b, c, ha, hbc, rfl, hda, -, hdc⟩ := hstep n q x hx 0 (F.T n _).zero_mem hdx
    refine ⟨a, ∑ r : Fin m, E (F.u n) r.val ((((r.val : K) + 1)⁻¹) • c r), ha, hda, ?_, ?_⟩
    · refine (F.T (n + 1) _).sum_mem (fun r _ => ?_)
      exact F.evenMem n (q - 1) r.val _ ((F.T n _).smul_mem _ (hidx n _ _ _ (by ring) (hbc r).2))
    · unfold poly
      rw [map_sum]
      congr 1
      refine Finset.sum_congr rfl (fun r _ => ?_)
      have hne : ((r.val : K) + 1) ≠ 0 := Nat.cast_add_one_ne_zero r.val
      rw [F.de, map_smul, ← hdc r, smul_smul, smul_smul, inv_mul_cancel₀ hne, mul_inv_cancel₀ hne, one_smul, one_smul]
  have hnest : ∀ (n : ℕ) (q : ℤ), F.T 0 q ≤ F.T n q := by
    intro n q
    induction n with
    | zero => exact le_rfl
    | succ k ih => exact ih.trans (F.nested k q)
  have h1all : ∀ (n : ℕ) (q : ℤ) (x : A), x ∈ F.T n q → F.d x = 0 → ∃ a y, a ∈ F.T 0 q ∧ F.d a = 0 ∧ y ∈ F.T n (q - 1) ∧ x = a + F.d y := by
    intro n
    induction n with
    | zero =>
      intro q x hx hdx
      exact ⟨x, 0, hx, hdx, (F.T 0 _).zero_mem, by rw [map_zero, add_zero]⟩
    | succ k ih =>
      intro q x hx hdx
      obtain ⟨a1, y1, ha1, hda1, hy1, rfl⟩ := h1step k q x hx hdx
      obtain ⟨a, y, ha, hda, hy, rfl⟩ := ih q a1 ha1 hda1
      exact ⟨a, y + y1, ha, hda, (F.T (k + 1) _).add_mem (F.nested k _ hy) hy1, by rw [map_add, add_assoc]⟩
  have h2step : ∀ (n : ℕ) (q : ℤ) (a y : A), a ∈ F.T n q → y ∈ F.T (n + 1) (q - 1) → F.d y = a → ∃ z, z ∈ F.T n (q - 1) ∧ F.d z = a := by
    intro n q a y ha hy hdy
    obtain ⟨z, _, _, _, hz, -, -, hdz, -, -⟩ := hstep n (q - 1) y hy a (hidx n _ _ _ (by ring) ha) hdy
    exact ⟨z, hz, hdz⟩
  have h2all : ∀ (n : ℕ) (q : ℤ) (a y : A), a ∈ F.T 0 q → y ∈ F.T n (q - 1) → F.d y = a → ∃ z, z ∈ F.T 0 (q - 1) ∧ F.d z = a := by
    intro n
    induction n with
    | zero =>
      intro q a y _ hy hdy
      exact ⟨y, hy, hdy⟩
    | succ k ih =>
      intro q a y ha hy hdy
      obtain ⟨z, hz, hdz⟩ := h2step k q a y (hnest k q ha) hy hdy
      exact ih q a z ha hz hdz
  refine ⟨?_, ?_⟩
  · rintro x ⟨n, hx⟩ hdx
    obtain ⟨a, y, ha, hda, hy, hxy⟩ := h1all n q0 x hx hdx
    exact ⟨a, y, ha, hda, Exists.intro n hy, hxy⟩
  · rintro a ha ⟨y, ⟨n, hy⟩, hdy⟩
    exact h2all n q0 a y ha hy hdy

end OMA.MO445894

theorem OMA.solution : type_of% @OMA.S_mo_445894.main := by
  exact OMA.MO445894.main'
