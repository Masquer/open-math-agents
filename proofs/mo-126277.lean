import OMAStatements.S_mo_126277
import Mathlib

namespace OMA.MO126277

open OMA.S_mo_126277

open OMA.S_mo_126277

theorem fmul_zero (F : OMA.S_mo_126277.Field) (x : F.K) : F.mul x F.zero = F.zero := by
  have h : F.mul x F.zero = F.add (F.mul x F.zero) (F.mul x F.zero) := by
    rw [← F.left_distrib, F.zero_add]
  calc F.mul x F.zero = F.add F.zero (F.mul x F.zero) := (F.zero_add _).symm
    _ = F.add (F.add (F.neg (F.mul x F.zero)) (F.mul x F.zero)) (F.mul x F.zero) := by rw [F.neg_add]
    _ = F.add (F.neg (F.mul x F.zero)) (F.add (F.mul x F.zero) (F.mul x F.zero)) := F.add_assoc _ _ _
    _ = F.add (F.neg (F.mul x F.zero)) (F.mul x F.zero) := by rw [← h]
    _ = F.zero := F.neg_add _

theorem nzd (F : OMA.S_mo_126277.Field) (x y : F.K) (h : F.mul x y = F.zero) :
    x = F.zero ∨ y = F.zero := by
  by_cases hx : x = F.zero
  · exact Or.inl hx
  · right
    calc y = F.mul F.one y := (F.one_mul y).symm
      _ = F.mul (F.mul (F.inv x) x) y := by rw [F.inv_mul x hx]
      _ = F.mul (F.inv x) (F.mul x y) := F.mul_assoc _ _ _
      _ = F.mul (F.inv x) F.zero := by rw [h]
      _ = F.zero := fmul_zero F _

def fnsmul (F : OMA.S_mo_126277.Field) : ℕ → F.K → F.K
  | 0, _ => F.zero
  | n + 1, x => F.add (fnsmul F n x) x

def fzsmul (F : OMA.S_mo_126277.Field) : ℤ → F.K → F.K
  | Int.ofNat n, x => fnsmul F n x
  | Int.negSucc n, x => F.neg (fnsmul F (n + 1) x)

abbrev toCR (F : OMA.S_mo_126277.Field) : CommRing F.K where
  add := F.add
  zero := F.zero
  neg := F.neg
  mul := F.mul
  one := F.one
  add_assoc := F.add_assoc
  zero_add := F.zero_add
  add_zero := fun x => (F.add_comm x F.zero).trans (F.zero_add x)
  add_comm := F.add_comm
  neg_add_cancel := F.neg_add
  mul_assoc := F.mul_assoc
  one_mul := F.one_mul
  mul_one := fun x => (F.mul_comm x F.one).trans (F.one_mul x)
  mul_comm := F.mul_comm
  left_distrib := F.left_distrib
  right_distrib := fun x y z => by
    show F.mul (F.add x y) z = F.add (F.mul x z) (F.mul y z)
    rw [F.mul_comm, F.left_distrib, F.mul_comm z x, F.mul_comm z y]
  zero_mul := fun x => by
    show F.mul F.zero x = F.zero
    rw [F.mul_comm]; exact fmul_zero F x
  mul_zero := fun x => fmul_zero F x
  nsmul := fnsmul F
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul := fzsmul F
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl
  sub := fun x y => F.add x (F.neg y)
  sub_eq_add_neg := fun _ _ => rfl

def gsum {K : Type} [CommRing K] {X : Type} : (n : ℕ) → (Fin n → K) → (Fin n → X → K) → X → K
  | 0, _, _, _ => 0
  | n + 1, c, χ, a =>
      gsum n (fun i => c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (fun i => χ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) a
      + c ⟨n, Nat.lt_succ_self n⟩ * χ ⟨n, Nat.lt_succ_self n⟩ a

theorem gsum_eq_sum {K : Type} [CommRing K] {X : Type} :
    ∀ (n : ℕ) (c : Fin n → K) (χ : Fin n → X → K) (a : X), gsum n c χ a = ∑ i, c i * χ i a
  | 0, _, _, _ => by simp [gsum]
  | n + 1, c, χ, a => by
      rw [Fin.sum_univ_castSucc]
      show gsum n _ _ a + _ = _
      rw [gsum_eq_sum n]
      rfl

theorem charSum_eq (M : OMA.S_mo_126277.Monoid) (F : OMA.S_mo_126277.Field) :
    ∀ (n : ℕ) (c : Fin n → F.K) (χ : Fin n → Character M F) (a : M.M),
      charSum M F n c χ a = @gsum F.K (toCR F) M.M n c (fun i => (χ i).toFun) a
  | 0, _, _, _ => rfl
  | n + 1, c, χ, a => by
      have ih := charSum_eq M F n (fun i => c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (fun i => χ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) a
      show F.add (charSum M F n _ _ a) (F.mul _ _) = _
      rw [ih]
      rfl

theorem generic {K : Type} [CommRing K] [IsDomain K] {X : Type}
    (one : X) (mul : X → X → X) (n : ℕ)
    (c : Fin n → K) (χ : Fin n → X → K) (h1 : ∀ i, χ i one = 1)
    (hm : ∀ i x y, χ i (mul x y) = χ i x * χ i y)
    (hd : ∀ i j, i ≠ j → ∃ a, χ i a ≠ χ j a)
    (hs : ∀ a, ∑ i, c i * χ i a = 0) : ∀ i, c i = 0 := by
  have hex : ∀ l : FreeMonoid X, ∃ a : X, ∀ i, (FreeMonoid.lift (χ i)) l = χ i a := by
    intro l
    induction l using FreeMonoid.inductionOn' with
    | one => exact ⟨one, fun i => by rw [map_one, h1]⟩
    | of_mul x xs ih =>
      obtain ⟨a', ha'⟩ := ih
      exact ⟨mul x a', fun i => by rw [map_mul, ha', hm, FreeMonoid.lift_eval_of]⟩
  have hinj : Function.Injective (fun i : Fin n => (FreeMonoid.lift (χ i) : FreeMonoid X →* K)) := by
    intro i j hij
    by_contra hne
    obtain ⟨a, ha⟩ := hd i j hne
    apply ha
    have h2 := congrArg (fun f : FreeMonoid X →* K => f (FreeMonoid.of a)) hij
    simpa using h2
  have hli := (linearIndependent_monoidHom (FreeMonoid X) K).comp _ hinj
  rw [Fintype.linearIndependent_iff] at hli
  refine hli c ?_
  funext l
  obtain ⟨a, ha⟩ := hex l
  have h3 := hs a
  simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul, Pi.zero_apply]
  rw [← h3]
  exact Finset.sum_congr rfl (fun i _ => by rw [ha i])

theorem part2 (M : OMA.S_mo_126277.Monoid) (F : OMA.S_mo_126277.Field) (n : ℕ) (c : Fin n → F.K)
    (χ : Fin n → Character M F) (hd : PairwiseDistinct χ)
    (hs : ∀ a : M.M, charSum M F n c χ a = F.zero) : ∀ i : Fin n, c i = F.zero := by
  let i1 : CommRing F.K := toCR F
  have i2 : Nontrivial F.K := ⟨⟨F.zero, F.one, F.zero_ne_one⟩⟩
  have i3 : NoZeroDivisors F.K := ⟨fun {a b} h => nzd F a b h⟩
  have i4 : IsDomain F.K := NoZeroDivisors.to_isDomain F.K
  exact generic (K := F.K) M.one M.mul n c (fun i => (χ i).toFun) (fun i => (χ i).map_one)
    (fun i x y => (χ i).map_mul x y) hd
    (fun a => (gsum_eq_sum n c (fun i => (χ i).toFun) a).symm.trans
      ((charSum_eq M F n c χ a).symm.trans (hs a)))

theorem ps_ge (f : ℕ → ℤ) (hf : ∀ n, f n ≥ 0) (N : ℕ) : partialSumNat f (N + 1) ≥ f 0 := by
  induction N with
  | zero => simp [partialSumNat]
  | succ k ih =>
    have h1 : partialSumNat f (k + 1 + 1) = partialSumNat f (k + 1) + f (k + 1) := rfl
    have h2 := hf (k + 1)
    omega

theorem main' : 
    (∀ (f : Nat → Int), (∀ n : Nat, f n ≥ 0) → f 0 > 0 →
      (∀ N : Nat, N ≥ 1 → partialSumNat f N ≥ f 0) ∧
      (∀ L : Int, IsSeriesLimit f L → L > 0)) ∧
    (∀ (M : Monoid) (F : Field) (n : Nat) (c : Fin n → F.K) (χ : Fin n → Character M F),
      PairwiseDistinct χ →
      (∀ a : M.M, charSum M F n c χ a = F.zero) →
      ∀ i : Fin n, c i = F.zero) ∧
    (∀ (M : Monoid) (F : Field) (m : Nat) (E : ConstantTermData M F m),
      ∃ a : M.M, charSum M F (m + 1) E.coeff E.char a ≠ F.zero)
    := by
  refine ⟨fun f hf h0 => ⟨fun N hN => ?_, fun L hL => ?_⟩, fun M F n c χ hd hs => part2 M F n c χ hd hs,
    fun M F m E => ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
    exact ps_ge f hf k
  · have h1 := hL 1 (le_refl 1)
    have h2 : partialSumNat f 1 ≥ f 0 := ps_ge f hf 0
    omega
  · by_contra hne
    have h' : ∀ a : M.M, charSum M F (m + 1) E.coeff E.char a = F.zero :=
      fun a => by_contra (fun h => hne ⟨a, h⟩)
    exact E.leading_ne_zero (part2 M F (m + 1) E.coeff E.char E.distinct h' ⟨0, Nat.zero_lt_succ m⟩)

end OMA.MO126277

theorem OMA.solution : type_of% @OMA.S_mo_126277.main := by
  exact OMA.MO126277.main'
