import OMAStatements.S_mo_263525
import Mathlib

namespace OMA.MO263525

open OMA.S_mo_263525

open OMA.S_mo_263525

theorem ab_idem (B : AbGroup) (a : B.carrier) (h : a = B.add a a) : a = B.zero := by
  have t : B.add (B.add a a) (B.neg a) = B.add a (B.neg a) := by rw [← h]
  rw [B.add_assoc, B.add_neg, B.add_zero] at t
  exact t

theorem hom_zero {A B : AbGroup} (f : AbHom A B) : f.toFun A.zero = B.zero := by
  apply ab_idem
  have t := f.map_add A.zero A.zero
  rw [A.zero_add] at t
  exact t

theorem ab_cancel (B : AbGroup) (u q p : B.carrier) (h1 : B.add u q = B.zero)
    (h2 : B.add q p = B.zero) : p = u := by
  have t : B.add (B.add u q) p = B.add u (B.add q p) := B.add_assoc u q p
  rw [h1, h2, B.zero_add, B.add_zero] at t
  exact t

theorem pull_push {CHZ CHE CHX CHXt : AbGroup} (D : BlowupZeroCycleData CHZ CHE CHX CHXt)
    (y : CHXt.carrier) : D.piPull.toFun (D.piPush.toFun y) = y := by
  obtain ⟨e, x, rfl⟩ := D.beta_surj y
  have K : CHXt.add (D.jPush.toFun e)
      (D.piPull.toFun (CHX.neg (D.iPush.toFun (D.gPush.toFun e)))) = CHXt.zero :=
    (D.beta_ker e _).mpr ⟨D.gPush.toFun e, (D.phi_gPush e).symm, rfl⟩
  have Q : CHXt.add (D.piPull.toFun (CHX.neg (D.iPush.toFun (D.gPush.toFun e))))
      (D.piPull.toFun (D.iPush.toFun (D.gPush.toFun e))) = CHXt.zero := by
    rw [← D.piPull.map_add, CHX.add_comm, CHX.add_neg]
    exact hom_zero D.piPull
  have E := ab_cancel CHXt _ _ _ K Q
  rw [D.piPush.map_add, D.piPush_jPush, D.piPush_piPull, D.piPull.map_add, E]

theorem cone_to_deg {P : Type} (v : P) :
    ∀ c : ZeroCycle P, ConeRatEquiv v c [(cycleDeg c, v)] := by
  intro c
  induction c with
  | nil => exact ConeRatEquiv.symm (ConeRatEquiv.zero_term [])
  | cons hd rest ih =>
    obtain ⟨m, p⟩ := hd
    exact ConeRatEquiv.trans (ConeRatEquiv.ruling m p rest)
      (ConeRatEquiv.trans (ConeRatEquiv.cons_congr (m, v) ih)
        (ConeRatEquiv.merge m (cycleDeg rest) []))

theorem cone_deg {P : Type} (v : P) (c1 c2 : ZeroCycle P) (h : ConeRatEquiv v c1 c2) :
    cycleDeg c1 = cycleDeg c2 := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | ruling _ _ _ => rfl
  | merge m1 m2 rest => exact (add_assoc m1 m2 (cycleDeg rest)).symm
  | cons_congr term _ ih =>
    obtain ⟨m, _⟩ := term
    show m + cycleDeg _ = m + cycleDeg _
    rw [ih]
  | zero_term rest => exact zero_add (cycleDeg rest)

theorem genus_pos (d : Nat) (hd : 3 ≤ d) : 1 ≤ planeCurveGenus d := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 3 := ⟨d - 3, by omega⟩
  show 1 ≤ (k + 3 - 1) * (k + 3 - 2) / 2
  have h1 : 2 ≤ k + 3 - 1 := by omega
  have h2 : 1 ≤ k + 3 - 2 := by omega
  have h : 2 ≤ (k + 3 - 1) * (k + 3 - 2) := by
    calc 2 = 2 * 1 := by norm_num
      _ ≤ (k + 3 - 1) * (k + 3 - 2) := Nat.mul_le_mul h1 h2
  exact Nat.div_pos h (by decide)

theorem genus_zero_iff (d : Nat) (hd : 1 ≤ d) : planeCurveGenus d = 0 ↔ d = 1 ∨ d = 2 := by
  constructor
  · intro h
    by_contra hne
    have h3 : 3 ≤ d := by omega
    have h1 := genus_pos d h3
    omega
  · rintro (rfl | rfl)
    · rfl
    · rfl

theorem tors (g : Nat) (hg : 1 ≤ g) :
    ∃ t : Int × (Fin (2 * g) → Bool),
      t ≠ pic2TorsionZero g ∧ t.1 = 0 ∧ pic2TorsionAdd g t t = pic2TorsionZero g := by
  refine ⟨(0, fun _ => true), ?_, rfl, rfl⟩
  intro h
  have h2 : true = false := congrFun (congrArg Prod.snd h) ⟨0, by omega⟩
  exact absurd h2 (by decide)

theorem no_inj (g : Nat) (hg : 1 ≤ g) :
    ¬ ∃ f : (Int × (Fin (2 * g) → Bool)) → Int,
      (∀ x y, f (pic2TorsionAdd g x y) = f x + f y) ∧ (∀ x y, f x = f y → x = y) := by
  rintro ⟨f, hadd, hinj⟩
  obtain ⟨t, hne, -, htt⟩ := tors g hg
  have h0 : f (pic2TorsionZero g) = 0 := by
    have e := hadd (pic2TorsionZero g) (pic2TorsionZero g)
    have z : pic2TorsionAdd g (pic2TorsionZero g) (pic2TorsionZero g) = pic2TorsionZero g := rfl
    rw [z] at e
    omega
  have h1 : f t = 0 := by
    have e := hadd t t
    rw [htt, h0] at e
    omega
  exact hne (hinj t (pic2TorsionZero g) (by rw [h1, h0]))

theorem genus0 (g : Nat) (hg : g = 0) :
    (∀ x y : Int × (Fin (2 * g) → Bool), x.1 = y.1 → x = y) ∧
    (∀ m : Int, ∃ x : Int × (Fin (2 * g) → Bool), x.1 = m) := by
  subst hg
  exact ⟨fun x y h => Prod.ext h (funext fun i => i.elim0), fun m => ⟨(m, fun _ => false), rfl⟩⟩

theorem main' : 
    (∀ (CHZ CHE CHX CHXt : AbGroup) (D : BlowupZeroCycleData CHZ CHE CHX CHXt),
      (∀ x, D.piPush.toFun (D.piPull.toFun x) = x) ∧
      (∀ y, D.piPull.toFun (D.piPush.toFun y) = y) ∧
      (∀ x1 x2, D.piPull.toFun x1 = D.piPull.toFun x2 → x1 = x2) ∧
      (∀ y, ∃ x, D.piPull.toFun x = y)) ∧
    ((∀ r i : Nat, 2 ≤ r → 1 ≤ i → i ≤ r - 1 → (0 : Int) - (i : Int) < 0) ∧
     (∀ r k : Nat, 2 ≤ r → 1 ≤ k → 0 ≤ (k : Int) - 1)) ∧
    (∀ (P : Type) (v : P),
      (∀ c : ZeroCycle P, ConeRatEquiv v c [(cycleDeg c, v)]) ∧
      (∀ c1 c2 : ZeroCycle P, ConeRatEquiv v c1 c2 ↔ cycleDeg c1 = cycleDeg c2)) ∧
    ((∀ d : Nat, 1 ≤ d → (planeCurveGenus d = 0 ↔ d = 1 ∨ d = 2)) ∧
     (∀ d : Nat, 3 ≤ d → 1 ≤ planeCurveGenus d)) ∧
    ((∀ d : Nat, 3 ≤ d →
        (¬ ∃ f : (Int × (Fin (2 * planeCurveGenus d) → Bool)) → Int,
          (∀ x y, f (pic2TorsionAdd (planeCurveGenus d) x y) = f x + f y) ∧
          (∀ x y, f x = f y → x = y)) ∧
        (∃ t : Int × (Fin (2 * planeCurveGenus d) → Bool),
          t ≠ pic2TorsionZero (planeCurveGenus d) ∧ t.1 = 0 ∧
          pic2TorsionAdd (planeCurveGenus d) t t = pic2TorsionZero (planeCurveGenus d))) ∧
     (∀ d : Nat, d = 1 ∨ d = 2 →
        (∀ x y : Int × (Fin (2 * planeCurveGenus d) → Bool), x.1 = y.1 → x = y) ∧
        (∀ m : Int, ∃ x : Int × (Fin (2 * planeCurveGenus d) → Bool), x.1 = m)))
    := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro CHZ CHE CHX CHXt D
    exact ⟨D.piPush_piPull, pull_push D,
      fun x1 x2 h => (D.piPush_piPull x1).symm.trans
        ((congrArg D.piPush.toFun h).trans (D.piPush_piPull x2)),
      fun y => ⟨D.piPush.toFun y, pull_push D y⟩⟩
  · exact ⟨fun _ i _ hi _ => by omega, fun _ k _ hk => by omega⟩
  · intro P v
    refine ⟨cone_to_deg v, fun c1 c2 => ⟨cone_deg v c1 c2, fun h => ?_⟩⟩
    have t1 := cone_to_deg v c1
    rw [h] at t1
    exact ConeRatEquiv.trans t1 (ConeRatEquiv.symm (cone_to_deg v c2))
  · exact ⟨fun d hd => genus_zero_iff d hd, fun d hd => genus_pos d hd⟩
  · exact ⟨fun d hd => ⟨no_inj _ (genus_pos d hd), tors _ (genus_pos d hd)⟩,
      fun d hd => genus0 _ (by rcases hd with rfl | rfl <;> rfl)⟩

end OMA.MO263525

theorem OMA.solution : type_of% @OMA.S_mo_263525.main := by
  exact OMA.MO263525.main'
