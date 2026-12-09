import OMAStatements.S_mo_469031
import Mathlib

namespace OMA.MO469031

open OMA.S_mo_469031

theorem leftHom_ext {M : Mon} {X Y : LeftAct M} (f g : LeftHom X Y)
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f
  cases g
  congr 1
  funext x
  exact h x

theorem rightHom_ext {M : Mon} {X Y : RightAct M} (f g : RightHom X Y)
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f
  cases g
  congr 1
  funext x
  exact h x

end OMA.MO469031

open OMA.S_mo_469031 OMA.MO469031 in
theorem OMA.solution : type_of% @OMA.S_mo_469031.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro M X Y
    have h1 : ∀ (φ : RightHom Y (isbellO M X)) (x : X.Carrier) (y : Y.Carrier) (a : M.Carrier),
        (φ.toFun (Y.act y a)).toFun x = M.mul ((φ.toFun y).toFun x) a := by
      intro φ x y a
      rw [φ.map_act y a]
      rfl
    have h2 : ∀ (ψ : LeftHom X (isbellSpec M Y)) (y : Y.Carrier) (a : M.Carrier) (x : X.Carrier),
        (ψ.toFun (X.act a x)).toFun y = M.mul a ((ψ.toFun x).toFun y) := by
      intro ψ y a x
      rw [ψ.map_act a x]
      rfl
    exact ⟨{
      toFun := fun φ =>
        { toFun := fun x =>
            { toFun := fun y => (φ.toFun y).toFun x
              map_act := fun y a => h1 φ x y a }
          map_act := fun a x => by
            show RightHom.mk _ _ = RightHom.mk _ _
            congr 1
            funext y
            exact (φ.toFun y).map_act a x }
      invFun := fun ψ =>
        { toFun := fun y =>
            { toFun := fun x => (ψ.toFun x).toFun y
              map_act := fun a x => h2 ψ y a x }
          map_act := fun y a => by
            show LeftHom.mk _ _ = LeftHom.mk _ _
            congr 1
            funext x
            exact (ψ.toFun x).map_act y a }
      left_inv := fun φ => rfl
      right_inv := fun ψ => rfl }⟩
  · intro M e he
    obtain ⟨f0, hf0⟩ : ∃ f0 : LeftHom (idemLeftAct M e) (leftReg M), ∀ m, f0.toFun m = m.1 :=
      ⟨⟨fun m => m.1, fun _ _ => rfl⟩, fun _ => rfl⟩
    have hf : ∀ (f : LeftHom (idemLeftAct M e) (leftReg M)) (m : (idemLeftAct M e).Carrier),
        f.toFun m = M.mul m.1 (f.toFun ⟨e, he⟩) := by
      intro f m
      have h1 : (idemLeftAct M e).act m.1 ⟨e, he⟩ = m := Subtype.ext m.2
      have h2 := f.map_act m.1 ⟨e, he⟩
      rw [h1] at h2
      exact h2
    have hΦ : ∀ (Φ : RightHom (isbellO M (idemLeftAct M e)) (rightReg M))
        (f : LeftHom (idemLeftAct M e) (leftReg M)),
        Φ.toFun f = M.mul (Φ.toFun f0) (f.toFun ⟨e, he⟩) := by
      intro Φ f
      have h1 : (isbellO M (idemLeftAct M e)).act f0 (f.toFun ⟨e, he⟩) = f := by
        apply leftHom_ext
        intro m
        show M.mul (f0.toFun m) (f.toFun ⟨e, he⟩) = f.toFun m
        rw [hf0, ← hf f m]
      have h2 := Φ.map_act f0 (f.toFun ⟨e, he⟩)
      rw [h1] at h2
      exact h2
    have hΦ0 : ∀ (Φ : RightHom (isbellO M (idemLeftAct M e)) (rightReg M)),
        M.mul (Φ.toFun f0) e = Φ.toFun f0 := by
      intro Φ
      have h1 := hΦ Φ f0
      have h3 : f0.toFun ⟨e, he⟩ = e := hf0 ⟨e, he⟩
      exact (h1.trans (congrArg (M.mul (Φ.toFun f0)) h3)).symm
    unfold IsIsbellSelfDual
    refine ⟨{ toFun := fun Φ => ⟨Φ.toFun f0, hΦ0 Φ⟩, map_act := fun a Φ => Subtype.ext rfl }, ?_, ?_⟩
    · intro x
      exact Subtype.ext (hf0 x)
    · intro Φ
      apply rightHom_ext
      intro f
      exact (hf f ⟨Φ.toFun f0, hΦ0 Φ⟩).trans (hΦ Φ f).symm
  · intro G X hfix f
    obtain ⟨x, g, hg, hx⟩ := hfix
    apply hg
    have h1 : f.toFun x = G.mul g (f.toFun x) := by
      have h2 := f.map_act g x
      rw [hx] at h2
      exact h2
    have key : ∀ c : G.Carrier, c = G.mul g c → g = G.one := by
      intro c hc
      calc g = G.mul g G.one := (G.mul_one g).symm
        _ = G.mul g (G.mul c (G.inv c)) := by rw [G.mul_inv]
        _ = G.mul (G.mul g c) (G.inv c) := (G.mul_assoc _ _ _).symm
        _ = G.mul c (G.inv c) := by rw [← hc]
        _ = G.one := G.mul_inv c
    exact key (f.toFun x) h1
  · have hempty : ∀ T : Type,
        (isbellO z2Grp.toMon (trivLeftAct z2Grp.toMon T)).Carrier → T → False := by
      intro T f x
      have h := f.map_act true x
      have h' : ∀ c : Bool, c = xor true c → False := by
        intro c hc
        cases c <;> exact absurd hc (by decide)
      exact h' (f.toFun x) h
    unfold IsIsbellSelfDual
    refine ⟨{ toFun := fun _ => (), map_act := fun _ _ => rfl }, fun x => rfl, fun Φ => ?_⟩
    apply rightHom_ext
    intro f
    exact (hempty Unit f ()).elim
  · have hempty : ∀ T : Type,
        (isbellO z2Grp.toMon (trivLeftAct z2Grp.toMon T)).Carrier → T → False := by
      intro T f x
      have h := f.map_act true x
      have h' : ∀ c : Bool, c = xor true c → False := by
        intro c hc
        cases c <;> exact absurd hc (by decide)
      exact h' (f.toFun x) h
    intro hsd
    obtain ⟨inv, h1, h2⟩ := hsd
    have heq : (isbellUnit z2Grp.toMon (trivLeftAct z2Grp.toMon Bool)).toFun true =
        (isbellUnit z2Grp.toMon (trivLeftAct z2Grp.toMon Bool)).toFun false := by
      apply rightHom_ext
      intro f
      exact (hempty Bool f true).elim
    have h3 := h1 true
    rw [heq, h1 false] at h3
    have h4 : (false : Bool) = true := h3
    exact Bool.false_ne_true h4
