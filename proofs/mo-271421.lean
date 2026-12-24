import OMAStatements.S_mo_271421
import Mathlib

namespace OMA.MO271421

open OMA.S_mo_271421

open OMA.S_mo_271421

theorem conj_symm {G : Grp0} {X : Type} (act : GrpAct G X) {x y : X}
    (h : AreConjugate act x y) : AreConjugate act y x := by
  obtain ⟨g, hg⟩ := h
  refine ⟨G.inv g, ?_⟩
  rw [← hg, ← act.mul_smul, G.inv_mul_cancel, act.one_smul]

theorem conj_trans {G : Grp0} {X : Type} (act : GrpAct G X) {x y z : X}
    (h1 : AreConjugate act x y) (h2 : AreConjugate act y z) : AreConjugate act x z := by
  obtain ⟨g1, hg1⟩ := h1
  obtain ⟨g2, hg2⟩ := h2
  exact ⟨G.mul g2 g1, by rw [act.mul_smul, hg1, hg2]⟩

theorem qs_every (S : ReductiveParabolicSystem) (h : IsQuasiSplit S) :
    Form1EveryMinSolvable S := by
  obtain ⟨b, hb, hfix⟩ := h
  intro p hp
  have hbmin : ∀ q, IsFixed S.galAct q → S.le q b → q = b :=
    fun q _ hq => S.borel_minimal b q hb hq
  obtain ⟨g, hg⟩ := S.minFParabolic_conj b p hfix hbmin hp.1 hp.2
  rw [← hg]
  exact S.isBorel_of_conj g b hb

theorem every_some (S : ReductiveParabolicSystem) (h : Form1EveryMinSolvable S) :
    Form1SomeMinSolvable S := by
  obtain ⟨p, hp1, hp2⟩ := S.minFParabolic_exists
  exact ⟨p, ⟨hp1, hp2⟩, h p ⟨hp1, hp2⟩⟩

theorem some_qs (S : ReductiveParabolicSystem) (h : Form1SomeMinSolvable S) :
    IsQuasiSplit S := by
  obtain ⟨p, hp, hb⟩ := h
  exact ⟨p, hb, hp.1⟩

theorem qs_form3 (S : ReductiveParabolicSystem) (h : IsQuasiSplit S) :
    Form3GaloisConjClass S := by
  obtain ⟨b, hb, hfix⟩ := h
  intro p hp
  obtain ⟨b', hb', hle⟩ := S.borel_le_of_parabolic p
  obtain ⟨g, hg⟩ := S.borel_conj b' b hb' hb
  have hpq : AreConjugate S.conj p (S.conj.smul g p) := ⟨g, rfl⟩
  have hbq : S.le b (S.conj.smul g p) := by
    have h3 := S.conj_le g b' p hle
    rwa [hg] at h3
  refine ⟨S.conj.smul g p, ?_, hpq⟩
  intro γ
  have h1 : S.le b (S.galAct.smul γ (S.conj.smul g p)) := by
    have h3 := S.gal_le γ b (S.conj.smul g p) hbq
    rwa [hfix γ] at h3
  have h2 : AreConjugate S.conj (S.galAct.smul γ (S.conj.smul g p)) (S.conj.smul g p) :=
    conj_trans S.conj (conj_trans S.conj
      (S.gal_conj_preserve γ _ _ (conj_symm S.conj hpq)) (hp γ)) hpq
  exact S.std_conj_unique b _ _ hb h1 hbq h2

theorem form3_qs (S : ReductiveParabolicSystem) (h : Form3GaloisConjClass S) :
    IsQuasiSplit S := by
  obtain ⟨b0, hb0⟩ := S.borel_exists
  obtain ⟨q, hq, g, hg⟩ :=
    h b0 (fun γ => S.borel_conj _ _ (S.isBorel_of_gal γ b0 hb0) hb0)
  refine ⟨q, ?_, hq⟩
  rw [← hg]
  exact S.isBorel_of_conj g b0 hb0

theorem part1 (S : ReductiveParabolicSystem) (T : TitsIndexData S) :
    (IsQuasiSplit S ↔ Form1EveryMinSolvable S) ∧
    (IsQuasiSplit S ↔ Form1SomeMinSolvable S) ∧
    (IsQuasiSplit S ↔ Form2NoTrivialSimpleRoot T) ∧
    (IsQuasiSplit S ↔ Form3GaloisConjClass S) := by
  refine ⟨⟨qs_every S, fun h => some_qs S (every_some S h)⟩,
    ⟨fun h => every_some S (qs_every S h), some_qs S⟩, ⟨?_, ?_⟩, ⟨qs_form3 S, form3_qs S⟩⟩
  · intro h
    obtain ⟨p, hp1, hp2⟩ := S.minFParabolic_exists
    exact (T.minParabolic_isBorel_iff p ⟨hp1, hp2⟩).mp (qs_every S h p ⟨hp1, hp2⟩)
  · intro h
    obtain ⟨p, hp1, hp2⟩ := S.minFParabolic_exists
    exact ⟨p, (T.minParabolic_isBorel_iff p ⟨hp1, hp2⟩).mpr h, hp1⟩

theorem lang_fixed (H : FrobGrp) (hL : LangSurjective H) (B : FrobBorelVariety H) :
    ∃ b : B.Pt, B.frobPt b = b := by
  obtain ⟨b0, -⟩ := B.nonempty
  obtain ⟨g0, hg0⟩ := B.transitive b0 (B.frobPt b0)
  obtain ⟨h, hh⟩ := hL (H.grp.inv g0)
  have hh' : H.grp.mul (H.grp.inv h) (H.frob h) = H.grp.inv g0 := hh
  have e1 : H.frob h = H.grp.mul h (H.grp.inv g0) := by
    rw [← hh', ← H.grp.mul_assoc, H.grp.mul_inv_cancel, H.grp.one_mul]
  have key : H.grp.mul (H.frob h) g0 = h := by
    rw [e1, H.grp.mul_assoc, H.grp.inv_mul_cancel, H.grp.mul_one]
  refine ⟨B.act.smul h b0, ?_⟩
  rw [B.frob_compat, ← hg0, ← B.act.mul_smul, key]

def towerVal (T : SmoothLiftingTower) (x₀ : T.pts 0) : ∀ n, T.pts n
  | 0 => x₀
  | n + 1 => T.liftStep n (towerVal T x₀ n)

theorem tower_limit (T : SmoothLiftingTower) (x₀ : T.pts 0) :
    ∃ L : TowerLimitPoint T, L.val 0 = x₀ :=
  ⟨⟨towerVal T x₀, fun n => T.proj_liftStep n _⟩, rfl⟩

theorem good_qs (Place : Type) (M : GlobalReductiveModel Place) (v : Place)
    (hv : v ∉ M.badPlaces) : IsQuasiSplit (M.localSys v) := by
  obtain ⟨D, hD⟩ := M.goodData v hv
  obtain ⟨b, hb⟩ := lang_fixed D.frobG D.langSurj D.frobBorel
  obtain ⟨L, -⟩ := tower_limit D.borelTower (D.specialFiberToTower b hb)
  obtain ⟨q, hq1, hq2⟩ := D.integralToRationalBorel L
  rw [← hD]
  exact ⟨q, hq1, hq2⟩

theorem deriv_aux_eq (cs : List Int) : ∀ (k : Nat) (x : Int),
    evalPoly (derivPolyAux k cs) x =
      evalPoly (derivPolyAux 1 cs) x + ((k : Int) - 1) * evalPoly cs x := by
  induction cs with
  | nil =>
    intro k x
    simp [derivPolyAux, evalPoly]
  | cons c cs ih =>
    intro k x
    simp only [derivPolyAux, evalPoly]
    rw [ih (k + 1) x, ih (1 + 1) x]
    simp only [Int.ofNat_eq_natCast]
    push_cast
    ring

theorem deriv_cons (c : Int) (cs : List Int) (x : Int) :
    evalPoly (derivPoly (c :: cs)) x = evalPoly cs x + x * evalPoly (derivPoly cs) x := by
  show evalPoly (derivPolyAux 1 cs) x = _
  cases cs with
  | nil => simp [derivPolyAux, derivPoly, evalPoly]
  | cons d ds =>
    simp only [derivPolyAux, derivPoly, evalPoly]
    rw [deriv_aux_eq ds (1 + 1) x]
    simp only [Int.ofNat_eq_natCast]
    push_cast
    ring

theorem taylor (f : List Int) (x h : Int) :
    ∃ r : Int, evalPoly f (x + h) =
      evalPoly f x + h * evalPoly (derivPoly f) x + h * h * r := by
  induction f with
  | nil => exact ⟨0, by simp [evalPoly, derivPoly]⟩
  | cons c cs ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨evalPoly (derivPoly cs) x + x * r + h * r, ?_⟩
    rw [deriv_cons]
    simp only [evalPoly]
    rw [hr]
    ring

theorem poly_congr (g : List Int) (a b : Int) :
    (a - b) ∣ (evalPoly g a - evalPoly g b) := by
  induction g with
  | nil => simp [evalPoly]
  | cons c cs ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨evalPoly cs b + a * t, ?_⟩
    simp only [evalPoly]
    have e : evalPoly cs a = evalPoly cs b + (a - b) * t := by linarith
    rw [e]
    ring

def hens (f : List Int) (u a₀ : Int) : Nat → Int
  | 0 => a₀
  | n + 1 => hens f u a₀ n - u * evalPoly f (hens f u a₀ n)

theorem hens_inv (f : List Int) (m : Nat) (a₀ u : Int)
    (h0 : (m : Int) ∣ evalPoly f a₀)
    (h1 : (m : Int) ∣ (u * evalPoly (derivPoly f) a₀ - 1)) :
    ∀ n, ((m : Int) ^ (n + 1) ∣ evalPoly f (hens f u a₀ n)) ∧
      ((m : Int) ∣ (hens f u a₀ n - a₀)) := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · show (m : Int) ^ (0 + 1) ∣ evalPoly f a₀
      rw [zero_add, pow_one]
      exact h0
    · show (m : Int) ∣ a₀ - a₀
      rw [sub_self]
      exact dvd_zero _
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hF : (m : Int) ∣ evalPoly f (hens f u a₀ n) :=
      dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero n)) ih1
    obtain ⟨r, hr⟩ := taylor f (hens f u a₀ n) (-(u * evalPoly f (hens f u a₀ n)))
    have hD : (m : Int) ∣ (u * evalPoly (derivPoly f) (hens f u a₀ n) - 1) := by
      have hc := dvd_trans ih2 (poly_congr (derivPoly f) (hens f u a₀ n) a₀)
      have e : u * evalPoly (derivPoly f) (hens f u a₀ n) - 1 =
          u * (evalPoly (derivPoly f) (hens f u a₀ n) - evalPoly (derivPoly f) a₀) +
            (u * evalPoly (derivPoly f) a₀ - 1) := by ring
      rw [e]
      exact dvd_add (dvd_mul_of_dvd_right hc u) h1
    have hstep : hens f u a₀ (n + 1) =
        hens f u a₀ n + -(u * evalPoly f (hens f u a₀ n)) := by
      show hens f u a₀ n - u * evalPoly f (hens f u a₀ n) = _
      ring
    refine ⟨?_, ?_⟩
    · have e : evalPoly f (hens f u a₀ (n + 1)) =
          evalPoly f (hens f u a₀ n) *
            (-(u * evalPoly (derivPoly f) (hens f u a₀ n) - 1)) +
          evalPoly f (hens f u a₀ n) * evalPoly f (hens f u a₀ n) * (u * u * r) := by
        rw [hstep, hr]
        ring
      rw [e]
      apply dvd_add
      · rw [pow_succ]
        exact mul_dvd_mul ih1 ((dvd_neg).mpr hD)
      · apply Dvd.dvd.mul_right
        have h2 : (m : Int) ^ (n + 1 + 1) ∣ (m : Int) ^ (n + 1) * (m : Int) ^ (n + 1) := by
          rw [← pow_add]
          exact pow_dvd_pow _ (by omega)
        exact dvd_trans h2 (mul_dvd_mul ih1 ih1)
    · have e : hens f u a₀ (n + 1) - a₀ =
          (hens f u a₀ n - a₀) - u * evalPoly f (hens f u a₀ n) := by
        rw [hstep]
        ring
      rw [e]
      exact dvd_sub ih2 (dvd_mul_of_dvd_right hF u)

abbrev U1 : Grp0 where
  Carrier := Unit
  one := ()
  mul := fun _ _ => ()
  inv := fun _ => ()
  mul_assoc := fun _ _ _ => rfl
  one_mul := fun _ => rfl
  mul_one := fun _ => rfl
  inv_mul_cancel := fun _ => rfl
  mul_inv_cancel := fun _ => rfl

abbrev triv1 : GrpAct U1 Unit where
  smul := fun _ x => x
  one_smul := fun _ => rfl
  mul_smul := fun _ _ _ => rfl

abbrev S1 : ReductiveParabolicSystem where
  geomG := U1
  gal := U1
  P := Unit
  le := fun _ _ => True
  isBorel := fun _ => True
  top := ()
  conj := triv1
  galAct := triv1
  le_refl := fun _ => trivial
  le_antisymm := fun _ _ _ _ => rfl
  le_trans := fun _ _ _ _ _ => trivial
  le_top := fun _ => trivial
  top_fixed := fun _ => rfl
  borel_exists := ⟨(), trivial⟩
  borel_minimal := fun _ _ _ _ => rfl
  borel_le_of_parabolic := fun _ => ⟨(), trivial, trivial⟩
  borel_conj := fun _ _ _ _ => ⟨(), rfl⟩
  isBorel_of_conj := fun _ _ _ => trivial
  isBorel_of_gal := fun _ _ _ => trivial
  gal_le := fun _ _ _ _ => trivial
  conj_le := fun _ _ _ _ => trivial
  gal_conj_preserve := fun _ _ _ _ => ⟨(), rfl⟩
  std_conj_unique := fun _ _ _ _ _ _ _ => rfl
  minFParabolic_exists := ⟨(), fun _ => rfl, fun _ _ _ => rfl⟩
  minFParabolic_conj := fun _ _ _ _ _ _ => ⟨(), rfl⟩

abbrev T1 : TitsIndexData S1 where
  Delta := Empty
  resTrivial := fun _ => False
  minParabolic_isBorel_iff := fun _ _ => ⟨fun _ _ h => h, fun _ => trivial⟩

theorem qs1 : IsQuasiSplit S1 := ⟨(), trivial, fun _ => rfl⟩

abbrev Z2 : Grp0 where
  Carrier := Bool
  one := false
  mul := xor
  inv := fun a => a
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  inv_mul_cancel := by decide
  mul_inv_cancel := by decide

abbrev sw (x : Fin 3) : Fin 3 := if x = 0 then 1 else if x = 1 then 0 else 2

abbrev swAct : GrpAct Z2 (Fin 3) where
  smul := fun (g : Bool) x => if g = true then sw x else x
  one_smul := by decide
  mul_smul := by decide

abbrev S2 : ReductiveParabolicSystem where
  geomG := Z2
  gal := Z2
  P := Fin 3
  le := fun x y => x = y ∨ y = 2
  isBorel := fun x => x ≠ 2
  top := 2
  conj := swAct
  galAct := swAct
  le_refl := by decide
  le_antisymm := by decide
  le_trans := by decide
  le_top := by decide
  top_fixed := by unfold IsFixed; decide
  borel_exists := by decide
  borel_minimal := by decide
  borel_le_of_parabolic := by decide
  borel_conj := by unfold AreConjugate; decide
  isBorel_of_conj := by decide
  isBorel_of_gal := by decide
  gal_le := by decide
  conj_le := by decide
  gal_conj_preserve := by unfold AreConjugate; decide
  std_conj_unique := by unfold AreConjugate; decide
  minFParabolic_exists := by unfold IsFixed; decide
  minFParabolic_conj := by unfold IsFixed AreConjugate; decide

abbrev T2 : TitsIndexData S2 where
  Delta := Unit
  resTrivial := fun _ => True
  minParabolic_isBorel_iff := by unfold IsMinFParabolic IsFixed; decide

theorem notqs2 : ¬ IsQuasiSplit S2 := by
  unfold IsQuasiSplit IsFixed
  decide

def sysOf : Bool → ReductiveParabolicSystem
  | true => S2
  | false => S1

def titsOf : (b : Bool) → TitsIndexData (sysOf b)
  | true => T2
  | false => T1

def GD1 : GoodReductionLocalData where
  sys := S1
  tits := T1
  frobG := { grp := U1, frob := fun x => x, frob_one := rfl, frob_mul := fun _ _ => rfl }
  langSurj := fun _ => ⟨(), rfl⟩
  frobBorel :=
    { Pt := Unit
      act := triv1
      frobPt := fun x => x
      nonempty := ⟨(), trivial⟩
      transitive := fun _ _ => ⟨(), rfl⟩
      frob_compat := fun _ _ => rfl }
  borelTower :=
    { pts := fun _ => Unit
      proj := fun _ _ => ()
      liftStep := fun _ _ => ()
      proj_liftStep := fun _ _ => rfl }
  specialFiberToTower := fun _ _ => ()
  integralToRationalBorel := fun _ => ⟨(), trivial, fun _ => rfl⟩

def GM : GlobalReductiveModel Nat where
  badPlaces := [0, 1]
  localSys := fun v => sysOf (decide (v < 2))
  localTits := fun v => titsOf (decide (v < 2))
  goodData := fun v hv => ⟨GD1, by
    have h2 : ¬ v < 2 := by
      simp at hv
      omega
    exact (congrArg sysOf (decide_eq_false h2)).symm⟩

theorem main' : 
    (∀ (S : ReductiveParabolicSystem) (T : TitsIndexData S),
      (IsQuasiSplit S ↔ Form1EveryMinSolvable S) ∧
      (IsQuasiSplit S ↔ Form1SomeMinSolvable S) ∧
      (IsQuasiSplit S ↔ Form2NoTrivialSimpleRoot T) ∧
      (IsQuasiSplit S ↔ Form3GaloisConjClass S)) ∧
    ((∀ (H : FrobGrp),
        (LangSurjective H ↔ FrobH1Trivial H) ∧
        (LangSurjective H → ∀ (B : FrobBorelVariety H), ∃ b : B.Pt, B.frobPt b = b)) ∧
     (∀ (T : SmoothLiftingTower) (x₀ : T.pts 0),
        ∃ L : TowerLimitPoint T, L.val 0 = x₀) ∧
     (∀ (Place : Type 0) (M : GlobalReductiveModel Place) (v : Place),
        v ∉ M.badPlaces →
        IsQuasiSplit (M.localSys v) ∧
        Form1EveryMinSolvable (M.localSys v) ∧
        Form2NoTrivialSimpleRoot (M.localTits v) ∧
        Form3GaloisConjClass (M.localSys v))) ∧
    ((∀ (f : List Int) (m : Nat) (a₀ u : Int),
        (Int.ofNat m ∣ evalPoly f a₀) →
        (Int.ofNat m ∣ (u * evalPoly (derivPoly f) a₀ - 1)) →
        ∃ a : Nat → Int,
          a 0 = a₀ ∧
          (∀ n : Nat, Int.ofNat (m ^ (n + 1)) ∣ evalPoly f (a n)) ∧
          (∀ n : Nat, Int.ofNat (m ^ (n + 1)) ∣ (a (n + 1) - a n))) ∧
     (∃ (S₁ : ReductiveParabolicSystem) (_ : TitsIndexData S₁)
        (S₂ : ReductiveParabolicSystem) (_ : TitsIndexData S₂),
        IsQuasiSplit S₁ ∧ ¬ IsQuasiSplit S₂) ∧
     (∃ (M : GlobalReductiveModel Nat),
        M.badPlaces = [0, 1] ∧
        ¬ IsQuasiSplit (M.localSys 0) ∧
        ¬ IsQuasiSplit (M.localSys 1) ∧
        (∀ v : Nat, v ≠ 0 → v ≠ 1 → IsQuasiSplit (M.localSys v))))
    := by
  refine ⟨fun S T => part1 S T, ⟨?_, fun T x₀ => tower_limit T x₀, ?_⟩,
    ⟨?_, ⟨S1, T1, S2, T2, qs1, notqs2⟩, ⟨GM, rfl, ?_, ?_, ?_⟩⟩⟩
  · intro H
    exact ⟨Iff.rfl, fun hL B => lang_fixed H hL B⟩
  · intro Place M v hv
    have hq := good_qs Place M v hv
    have hp := part1 (M.localSys v) (M.localTits v)
    exact ⟨hq, hp.1.mp hq, hp.2.2.1.mp hq, hp.2.2.2.mp hq⟩
  · intro f m a₀ u h0 h1
    refine ⟨hens f u a₀, rfl, ?_, ?_⟩
    · intro n
      have h := (hens_inv f m a₀ u h0 h1 n).1
      rw [Int.ofNat_eq_natCast, Nat.cast_pow]
      exact h
    · intro n
      have h := (hens_inv f m a₀ u h0 h1 n).1
      have e : hens f u a₀ (n + 1) - hens f u a₀ n =
          -(u * evalPoly f (hens f u a₀ n)) := by
        show hens f u a₀ n - u * evalPoly f (hens f u a₀ n) - hens f u a₀ n = _
        ring
      rw [e, Int.ofNat_eq_natCast, Nat.cast_pow]
      exact (dvd_neg).mpr (dvd_mul_of_dvd_right h u)
  · exact notqs2
  · exact notqs2
  · intro v h0 h1
    have hb : decide (v < 2) = false := decide_eq_false (by omega)
    have e : GM.localSys v = S1 := congrArg sysOf hb
    rw [e]
    exact qs1

end OMA.MO271421

theorem OMA.solution : type_of% @OMA.S_mo_271421.main := by
  exact OMA.MO271421.main'
