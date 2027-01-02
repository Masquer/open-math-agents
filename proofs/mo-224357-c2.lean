import OMAStatements.S_mo_224357_c2
import Mathlib

namespace OMA.MO224357C2

open OMA.S_mo_224357_c2

open OMA.S_mo_224357_c2

theorem w224_pt (a b c : ZMod 2) :
    (-1 : ℝ) ^ ((a + b).val * c.val) = (-1 : ℝ) ^ (a.val * c.val) * (-1 : ℝ) ^ (b.val * c.val) := by
  rw [← pow_add, neg_one_pow_eq_pow_mod_two ((a + b).val * c.val),
    neg_one_pow_eq_pow_mod_two (a.val * c.val + b.val * c.val)]
  congr 1
  revert a b c
  decide

theorem w224_add {m : ℕ} (x y u : Fin m → ZMod 2) : chi (x + y) u = chi x u * chi y u := by
  unfold chi dot2
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun i _ => w224_pt (x i) (y i) (u i))

theorem w224_symm {m : ℕ} (x u : Fin m → ZMod 2) : chi x u = chi u x := by
  unfold chi dot2
  congr 1
  exact Finset.sum_congr rfl (fun i _ => Nat.mul_comm _ _)

theorem w224_sq {m : ℕ} (x u : Fin m → ZMod 2) : chi x u * chi x u = 1 := by
  unfold chi
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

theorem w224_one {m : ℕ} (f g : (Fin m → ZMod 2) → ℝ) (u : Fin m → ZMod 2) :
    wht (corr2 f g) u = wht f u * wht g u := by
  have hL : wht (corr2 f g) u =
      ∑ x : Fin m → ZMod 2, ∑ a : Fin m → ZMod 2, chi a u * (f x * g (x + a)) := by
    unfold wht corr2
    simp only [Finset.mul_sum]
    exact Finset.sum_comm
  rw [hL]
  unfold wht
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  have h : ∀ a : Fin m → ZMod 2, chi a u * (f x * g (x + a)) =
      (chi x u * f x) * (chi (x + a) u * g (x + a)) := by
    intro a
    have h2 := w224_sq x u
    rw [w224_add x a u]
    linear_combination (-(chi a u * f x * g (x + a))) * h2
  have h3 : ∑ a : Fin m → ZMod 2, chi a u * (f x * g (x + a)) =
      ∑ a : Fin m → ZMod 2, (chi x u * f x) * (chi (x + a) u * g (x + a)) :=
    Finset.sum_congr rfl (fun a _ => h a)
  rw [h3, ← Finset.mul_sum]
  congr 1
  exact Equiv.sum_comp (Equiv.addLeft x) (fun b => chi b u * g b)

theorem w224_zero {m : ℕ} : ∑ u : Fin m → ZMod 2, chi (0 : Fin m → ZMod 2) u = (2 : ℝ) ^ m := by
  have h : ∀ u : Fin m → ZMod 2, chi (0 : Fin m → ZMod 2) u = 1 := by
    intro u
    unfold chi dot2
    simp
  rw [Finset.sum_congr rfl (fun u _ => h u), Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, ZMod.card, Fintype.card_fin]
  simp

theorem w224_p1 : ∀ p : ZMod 2, p ≠ 0 → p = 1 := by decide

theorem w224_v1 : (1 : ZMod 2).val = 1 := by decide

theorem w224_e {m : ℕ} (z : Fin m → ZMod 2) (i : Fin m) (h1 : z i = 1) :
    chi z (Pi.single i (1 : ZMod 2)) = -1 := by
  have hd : dot2 z (Pi.single i (1 : ZMod 2)) = 1 := by
    unfold dot2
    rw [Finset.sum_eq_single i]
    · rw [Pi.single_eq_same, h1, w224_v1]
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj, ZMod.val_zero, Nat.mul_zero]
    · intro h
      exact absurd (Finset.mem_univ i) h
  unfold chi
  rw [hd, pow_one]

theorem w224_ne {m : ℕ} (z : Fin m → ZMod 2) (hz : z ≠ 0) :
    ∑ u : Fin m → ZMod 2, chi z u = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hz
  rw [Pi.zero_apply] at hi
  have he := w224_e z i (w224_p1 (z i) hi)
  have hshift := Equiv.sum_comp (Equiv.addRight (Pi.single i (1 : ZMod 2))) (fun u => chi z u)
  have hmul : ∀ u : Fin m → ZMod 2,
      chi z ((Equiv.addRight (Pi.single i (1 : ZMod 2))) u) = -chi z u := by
    intro u
    rw [Equiv.coe_addRight]
    show chi z (u + Pi.single i (1 : ZMod 2)) = -chi z u
    have e1 : chi z (u + Pi.single i (1 : ZMod 2)) = chi (u + Pi.single i (1 : ZMod 2)) z :=
      w224_symm _ _
    have e2 : chi (u + Pi.single i (1 : ZMod 2)) z =
        chi u z * chi (Pi.single i (1 : ZMod 2)) z := w224_add _ _ _
    have e3 : chi u z = chi z u := w224_symm _ _
    have e4 : chi (Pi.single i (1 : ZMod 2)) z = chi z (Pi.single i (1 : ZMod 2)) :=
      w224_symm _ _
    rw [e1, e2, e3, e4, he]
    ring
  rw [Finset.sum_congr rfl (fun u _ => hmul u), Finset.sum_neg_distrib] at hshift
  linarith

theorem w224_inv {m : ℕ} (F : (Fin m → ZMod 2) → ℝ) (a : Fin m → ZMod 2) :
    ∑ u : Fin m → ZMod 2, chi a u * wht F u = (2 : ℝ) ^ m * F a := by
  have hL : ∑ u : Fin m → ZMod 2, chi a u * wht F u =
      ∑ x : Fin m → ZMod 2, ∑ u : Fin m → ZMod 2, chi a u * (chi x u * F x) := by
    unfold wht
    simp only [Finset.mul_sum]
    exact Finset.sum_comm
  have hx : ∀ x : Fin m → ZMod 2, ∑ u : Fin m → ZMod 2, chi a u * (chi x u * F x) =
      (∑ u : Fin m → ZMod 2, chi (a + x) u) * F x := by
    intro x
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun u _ => by rw [w224_add a x u]; ring)
  rw [hL, Finset.sum_congr rfl (fun x _ => hx x), Finset.sum_eq_single a]
  · have haa : a + a = 0 := by
      funext i
      have hd : ∀ p : ZMod 2, p + p = 0 := by decide
      exact hd (a i)
    rw [haa, w224_zero]
  · intro x _ hxa
    have hne : a + x ≠ 0 := by
      intro h0
      apply hxa
      funext i
      have hd : ∀ p q : ZMod 2, p + q = 0 → q = p := by decide
      exact hd (a i) (x i) (congrFun h0 i)
    rw [w224_ne (a + x) hne, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ a) h

theorem main' : 
    (∀ (m : ℕ) (f g : (Fin m → ZMod 2) → ℝ) (u : Fin m → ZMod 2),
      wht (corr2 f g) u = wht f u * wht g u) ∧
    (∀ (m : ℕ) (f g : (Fin m → ZMod 2) → ℝ) (a : Fin m → ZMod 2),
      corr2 f g a = (1 / (2 : ℝ) ^ m) * ∑ u : Fin m → ZMod 2, chi a u * wht f u * wht g u) ∧
    (∀ (m : ℕ) (f : (Fin m → ZMod 2) → ℝ) (a : Fin m → ZMod 2),
      corr2 f f a ≤ corr2 f f 0) ∧
    (∀ (n : ℕ) (a b : Fin n → ℝ), Monotone a → Monotone b →
      ∀ σ : Equiv.Perm (Fin n), (∑ i, a i * b (σ i)) ≤ ∑ i, a i * b i)
    := by
  refine ⟨fun m f g u => w224_one f g u, fun m f g a => ?_, fun m f a => ?_,
    fun n a b ha hb σ => (ha.monovary hb).sum_mul_comp_perm_le_sum_mul⟩
  · have h1 : ∑ u : Fin m → ZMod 2, chi a u * wht f u * wht g u =
        ∑ u : Fin m → ZMod 2, chi a u * wht (corr2 f g) u :=
      Finset.sum_congr rfl (fun u _ => by rw [w224_one f g u, mul_assoc])
    rw [h1, w224_inv (corr2 f g) a]
    have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
    field_simp
  · unfold corr2
    have h1 : ∑ x : Fin m → ZMod 2, f (x + a) * f (x + a) = ∑ x : Fin m → ZMod 2, f x * f x :=
      Equiv.sum_comp (Equiv.addRight a) (fun y => f y * f y)
    have h2 : ∀ x : Fin m → ZMod 2,
        f x * f (x + a) ≤ (f x * f x + f (x + a) * f (x + a)) / 2 := fun x => by
      nlinarith [sq_nonneg (f x - f (x + a))]
    calc ∑ x : Fin m → ZMod 2, f x * f (x + a)
        ≤ ∑ x : Fin m → ZMod 2, (f x * f x + f (x + a) * f (x + a)) / 2 :=
          Finset.sum_le_sum (fun x _ => h2 x)
      _ = ∑ x : Fin m → ZMod 2, f x * f x := by
          rw [← Finset.sum_div, Finset.sum_add_distrib, h1]
          ring
      _ = ∑ x : Fin m → ZMod 2, f x * f (x + 0) := by simp

end OMA.MO224357C2

theorem OMA.solution : type_of% @OMA.S_mo_224357_c2.main := by
  exact OMA.MO224357C2.main'
