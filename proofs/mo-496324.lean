import OMAStatements.S_mo_496324
import Mathlib

namespace OMA.MO496324

open OMA.S_mo_496324

open OMA.S_mo_496324

open OMA.S_mo_496324
theorem main' : 
    ∀ {T A B U V : Type} (Y : Chart T A B) (X : Chart T U V)
    (p : A → U) (q : B → V),
    (∀ x y, q x = q y → x = y) →
    q Y.zero = X.zero →
    (∀ x y, p (Y.add x y) = X.add (p x) (p y)) →
    (∀ x y, q (Y.sub x y) = X.sub (q x) (q y)) →
    (∀ x, q (Y.L x) = X.L (q x)) →
    (∀ x, p (Y.D x) = X.D (q x)) →
    (∀ x y, q (Y.bracket x y) = X.bracket (p x) (p y)) →
    (∀ t, p (Y.param t) = X.param t) →
    (∀ x, Y.small x → X.small (p x)) →
    (∀ s t, quad X s t = q (quad Y s t)) ∧
    (∀ t, kur X t = q (kur Y t)) ∧
    (∀ t, kur X t = X.zero ↔ kur Y t = Y.zero) ∧
    (∀ t, quad X t t = X.zero ↔ quad Y t t = Y.zero)
    := by
  intro T A B U V Y X p q hinj hzero hadd hsub hL hD hbr hparam hsmall
  have hH : ∀ b, X.H (q b) = q (Y.H b) := by
    intro b
    apply X.project
    · rw [← hL, Y.harm, hzero]
    · refine ⟨q (Y.G b), ?_⟩
      rw [← hL, Y.split, hsub]
  have hG : ∀ b, q (Y.G b) = X.G (q b) := by
    intro b
    apply X.uniqueG
    · rw [← hL, Y.split, hsub, X.split, hH]
    · rw [hH, Y.normG, hzero]
    · exact X.normG (q b)
  have hsol : ∀ t, X.sol t = p (Y.sol t) := by
    intro t
    apply X.unique t (p (Y.sol t)) (hsmall _ (Y.inBall t))
    rw [← hbr, ← hG, ← hD, ← hparam, ← hadd, ← Y.fix]
  have hq : ∀ s t, quad X s t = q (quad Y s t) := by
    intro s t
    show X.H (X.bracket (X.param s) (X.param t)) = q (Y.H (Y.bracket (Y.param s) (Y.param t)))
    rw [← hparam s, ← hparam t, ← hbr, hH]
  have hk : ∀ t, kur X t = q (kur Y t) := by
    intro t
    show X.H (X.bracket (X.sol t) (X.sol t)) = q (Y.H (Y.bracket (Y.sol t) (Y.sol t)))
    rw [hsol, ← hbr, hH]
  refine ⟨hq, hk, ?_, ?_⟩
  · intro t
    rw [hk, ← hzero]
    exact ⟨fun h => hinj _ _ h, fun h => by rw [h]⟩
  · intro t
    rw [hq, ← hzero]
    exact ⟨fun h => hinj _ _ h, fun h => by rw [h]⟩

end OMA.MO496324

theorem OMA.solution : type_of% @OMA.S_mo_496324.main := by
  exact OMA.MO496324.main'
