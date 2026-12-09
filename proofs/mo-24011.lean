import OMAStatements.S_mo_24011
import Mathlib

namespace OMA.MO24011

open OMA.S_mo_24011

theorem comp_heq (C : SmallCat) {X X' Y Y' Z Z' : C.Obj} (hX : X = X') (hY : Y = Y') (hZ : Z = Z')
    {a : C.Hom Y Z} {a' : C.Hom Y' Z'} {b : C.Hom X Y} {b' : C.Hom X' Y'}
    (ha : HEq a a') (hb : HEq b b') : HEq (C.comp a b) (C.comp a' b') := by
  subst hX
  subst hY
  subst hZ
  cases ha
  cases hb
  exact HEq.rfl

theorem map_comp_heq {F C : SmallCat} (p : CatFunctor F C) {x y z : F.Obj}
    (a : F.Hom y z) (b : F.Hom x y) {X' Y' Z' : C.Obj}
    (hX : p.obj x = X') (hY : p.obj y = Y') (hZ : p.obj z = Z')
    {a' : C.Hom Y' Z'} {b' : C.Hom X' Y'} (ha : HEq (p.map a) a') (hb : HEq (p.map b) b') :
    HEq (p.map (F.comp a b)) (C.comp a' b') :=
  (heq_of_eq (p.map_comp a b)).trans (comp_heq C hX hY hZ ha hb)

theorem rec_heq (C : SmallCat) {X Y Y' : C.Obj} (e : Y = Y') (g : C.Hom X Y) :
    HEq (e ▸ g : C.Hom X Y') g := by
  subst e
  exact HEq.rfl

theorem mul_right_cancel' (G : Grp) {x x' : G.Carrier} (y : G.Carrier)
    (h : G.mul x y = G.mul x' y) : x = x' :=
  calc x = G.mul x G.one := (G.mul_one x).symm
    _ = G.mul x (G.mul y (G.inv y)) := congrArg (G.mul x) (G.mul_inv y).symm
    _ = G.mul (G.mul x y) (G.inv y) := (G.mul_assoc x y (G.inv y)).symm
    _ = G.mul (G.mul x' y) (G.inv y) := congrArg (fun t => G.mul t (G.inv y)) h
    _ = G.mul x' (G.mul y (G.inv y)) := G.mul_assoc x' y (G.inv y)
    _ = G.mul x' G.one := congrArg (G.mul x') (G.mul_inv y)
    _ = x' := G.mul_one x'

theorem exists_N {A : AbGrp} {G Q : Grp} (E : AbelianGrpExt A G Q) (g : G.Carrier) (q : Q.Carrier)
    (hg : E.proj.toFun g = q) : ∃ a, g = G.mul (E.incl a) (E.sec q) := by
  have h1 : G.mul (G.mul g (G.inv (E.sec q))) (E.sec q) = g :=
    calc G.mul (G.mul g (G.inv (E.sec q))) (E.sec q)
        = G.mul g (G.mul (G.inv (E.sec q)) (E.sec q)) := G.mul_assoc _ _ _
      _ = G.mul g G.one := congrArg (G.mul g) (G.inv_mul _)
      _ = g := G.mul_one g
  have h2 : Q.mul (E.proj.toFun (G.mul g (G.inv (E.sec q)))) q = Q.mul Q.one q :=
    calc Q.mul (E.proj.toFun (G.mul g (G.inv (E.sec q)))) q
        = Q.mul (E.proj.toFun (G.mul g (G.inv (E.sec q)))) (E.proj.toFun (E.sec q)) :=
          congrArg (Q.mul (E.proj.toFun (G.mul g (G.inv (E.sec q))))) (E.proj_sec q).symm
      _ = E.proj.toFun (G.mul (G.mul g (G.inv (E.sec q))) (E.sec q)) := (E.proj.map_mul _ _).symm
      _ = E.proj.toFun g := congrArg E.proj.toFun h1
      _ = q := hg
      _ = Q.mul Q.one q := (Q.one_mul q).symm
  have h3 : E.proj.toFun (G.mul g (G.inv (E.sec q))) = Q.one := mul_right_cancel' Q q h2
  obtain ⟨a, ha⟩ := E.ker_exact _ h3
  exact ⟨a, h1.symm.trans (congrArg (fun t => G.mul t (E.sec q)) ha.symm)⟩

theorem c_exists {A : AbGrp} {G Q : Grp} (E : AbelianGrpExt A G Q) (q₁ q₂ : Q.Carrier) :
    ∃ a, G.mul (E.sec q₁) (E.sec q₂) = G.mul (E.incl a) (E.sec (Q.mul q₁ q₂)) :=
  exists_N E _ _ ((E.proj.map_mul _ _).trans (congrArg₂ Q.mul (E.proj_sec q₁) (E.proj_sec q₂)))

noncomputable def cc {A : AbGrp} {G Q : Grp} (E : AbelianGrpExt A G Q) (q₁ q₂ : Q.Carrier) :
    A.Carrier :=
  Classical.choose (c_exists E q₁ q₂)

theorem cc_spec {A : AbGrp} {G Q : Grp} (E : AbelianGrpExt A G Q) (q₁ q₂ : Q.Carrier) :
    G.mul (E.sec q₁) (E.sec q₂) = G.mul (E.incl (cc E q₁ q₂)) (E.sec (Q.mul q₁ q₂)) :=
  Classical.choose_spec (c_exists E q₁ q₂)

theorem N_inj {A : AbGrp} {G Q : Grp} (E : AbelianGrpExt A G Q) {a b : A.Carrier} (q : Q.Carrier)
    (h : G.mul (E.incl a) (E.sec q) = G.mul (E.incl b) (E.sec q)) : a = b :=
  E.incl_inj a b (mul_right_cancel' G (E.sec q) h)

theorem sec_N {A : AbGrp} {G Q : Grp} (E : AbelianGrpExt A G Q) (q₁ q₂ : Q.Carrier)
    (b : A.Carrier) :
    G.mul (E.sec q₁) (G.mul (E.incl b) (E.sec q₂)) =
      G.mul (E.incl (A.add (E.act q₁ b) (cc E q₁ q₂))) (E.sec (Q.mul q₁ q₂)) :=
  calc G.mul (E.sec q₁) (G.mul (E.incl b) (E.sec q₂))
      = G.mul (G.mul (E.sec q₁) (E.incl b)) (E.sec q₂) := (G.mul_assoc _ _ _).symm
    _ = G.mul (G.mul (E.incl (E.act q₁ b)) (E.sec q₁)) (E.sec q₂) :=
        congrArg (fun t => G.mul t (E.sec q₂)) (E.act_conj q₁ b)
    _ = G.mul (E.incl (E.act q₁ b)) (G.mul (E.sec q₁) (E.sec q₂)) := G.mul_assoc _ _ _
    _ = G.mul (E.incl (E.act q₁ b)) (G.mul (E.incl (cc E q₁ q₂)) (E.sec (Q.mul q₁ q₂))) :=
        congrArg (G.mul (E.incl (E.act q₁ b))) (cc_spec E q₁ q₂)
    _ = G.mul (G.mul (E.incl (E.act q₁ b)) (E.incl (cc E q₁ q₂))) (E.sec (Q.mul q₁ q₂)) :=
        (G.mul_assoc _ _ _).symm
    _ = G.mul (E.incl (A.add (E.act q₁ b) (cc E q₁ q₂))) (E.sec (Q.mul q₁ q₂)) :=
        congrArg (fun t => G.mul t (E.sec (Q.mul q₁ q₂))) (E.incl_add _ _).symm

theorem N_sec {A : AbGrp} {G Q : Grp} (E : AbelianGrpExt A G Q) (q₁ q₂ : Q.Carrier)
    (a : A.Carrier) :
    G.mul (G.mul (E.incl a) (E.sec q₁)) (E.sec q₂) =
      G.mul (E.incl (A.add a (cc E q₁ q₂))) (E.sec (Q.mul q₁ q₂)) :=
  calc G.mul (G.mul (E.incl a) (E.sec q₁)) (E.sec q₂)
      = G.mul (E.incl a) (G.mul (E.sec q₁) (E.sec q₂)) := G.mul_assoc _ _ _
    _ = G.mul (E.incl a) (G.mul (E.incl (cc E q₁ q₂)) (E.sec (Q.mul q₁ q₂))) :=
        congrArg (G.mul (E.incl a)) (cc_spec E q₁ q₂)
    _ = G.mul (G.mul (E.incl a) (E.incl (cc E q₁ q₂))) (E.sec (Q.mul q₁ q₂)) :=
        (G.mul_assoc _ _ _).symm
    _ = G.mul (E.incl (A.add a (cc E q₁ q₂))) (E.sec (Q.mul q₁ q₂)) :=
        congrArg (fun t => G.mul t (E.sec (Q.mul q₁ q₂))) (E.incl_add _ _).symm

theorem N_mul {A : AbGrp} {G Q : Grp} (E : AbelianGrpExt A G Q) (q₁ q₂ : Q.Carrier)
    (a b : A.Carrier) :
    G.mul (G.mul (E.incl a) (E.sec q₁)) (G.mul (E.incl b) (E.sec q₂)) =
      G.mul (E.incl (A.add a (A.add (E.act q₁ b) (cc E q₁ q₂)))) (E.sec (Q.mul q₁ q₂)) :=
  calc G.mul (G.mul (E.incl a) (E.sec q₁)) (G.mul (E.incl b) (E.sec q₂))
      = G.mul (E.incl a) (G.mul (E.sec q₁) (G.mul (E.incl b) (E.sec q₂))) := G.mul_assoc _ _ _
    _ = G.mul (E.incl a)
          (G.mul (E.incl (A.add (E.act q₁ b) (cc E q₁ q₂))) (E.sec (Q.mul q₁ q₂))) :=
        congrArg (G.mul (E.incl a)) (sec_N E q₁ q₂ b)
    _ = G.mul (G.mul (E.incl a) (E.incl (A.add (E.act q₁ b) (cc E q₁ q₂))))
          (E.sec (Q.mul q₁ q₂)) := (G.mul_assoc _ _ _).symm
    _ = G.mul (E.incl (A.add a (A.add (E.act q₁ b) (cc E q₁ q₂)))) (E.sec (Q.mul q₁ q₂)) :=
        congrArg (fun t => G.mul t (E.sec (Q.mul q₁ q₂))) (E.incl_add _ _).symm

theorem cocycle {A : AbGrp} {G Q : Grp} (E : AbelianGrpExt A G Q) : IsTwoCocycle E (cc E) := by
  intro q₁ q₂ q₃
  have hL : G.mul (E.sec q₁) (G.mul (E.sec q₂) (E.sec q₃)) =
      G.mul (E.incl (A.add (E.act q₁ (cc E q₂ q₃)) (cc E q₁ (Q.mul q₂ q₃))))
        (E.sec (Q.mul q₁ (Q.mul q₂ q₃))) :=
    (congrArg (G.mul (E.sec q₁)) (cc_spec E q₂ q₃)).trans
      (sec_N E q₁ (Q.mul q₂ q₃) (cc E q₂ q₃))
  have hR : G.mul (G.mul (E.sec q₁) (E.sec q₂)) (E.sec q₃) =
      G.mul (E.incl (A.add (cc E q₁ q₂) (cc E (Q.mul q₁ q₂) q₃)))
        (E.sec (Q.mul (Q.mul q₁ q₂) q₃)) :=
    (congrArg (fun t => G.mul t (E.sec q₃)) (cc_spec E q₁ q₂)).trans
      (N_sec E (Q.mul q₁ q₂) q₃ (cc E q₁ q₂))
  have hall := hR.symm.trans ((G.mul_assoc (E.sec q₁) (E.sec q₂) (E.sec q₃)).trans hL)
  rw [Q.mul_assoc q₁ q₂ q₃] at hall
  exact (N_inj E _ hall).symm

theorem split_iff {A : AbGrp} {G Q : Grp} (E : AbelianGrpExt A G Q) :
    HasSplitting E ↔ IsTwoCoboundary E (cc E) := by
  constructor
  · rintro ⟨s, hs⟩
    choose b hb using fun q => exists_N E (s.toFun q) q (hs q)
    unfold IsTwoCoboundary
    refine ⟨b, fun q₁ q₂ => ?_⟩
    have hm : G.mul (E.incl (b (Q.mul q₁ q₂))) (E.sec (Q.mul q₁ q₂)) =
        G.mul (E.incl (A.add (b q₁) (A.add (E.act q₁ (b q₂)) (cc E q₁ q₂))))
          (E.sec (Q.mul q₁ q₂)) :=
      ((hb (Q.mul q₁ q₂)).symm.trans (s.map_mul q₁ q₂)).trans
        ((congrArg₂ G.mul (hb q₁) (hb q₂)).trans (N_mul E q₁ q₂ (b q₁) (b q₂)))
    have hbb := N_inj E _ hm
    exact ((A.add_comm _ _).trans (A.add_assoc _ _ _)).trans hbb.symm
  · rintro ⟨b, hb⟩
    unfold HasSplitting
    refine ⟨⟨fun q => G.mul (E.incl (b q)) (E.sec q), ?_⟩, ?_⟩
    · intro q₁ q₂
      have hbb : b (Q.mul q₁ q₂) = A.add (b q₁) (A.add (E.act q₁ (b q₂)) (cc E q₁ q₂)) :=
        (hb q₁ q₂).symm.trans ((A.add_comm _ _).trans (A.add_assoc _ _ _))
      exact (congrArg (fun t => G.mul (E.incl t) (E.sec (Q.mul q₁ q₂))) hbb).trans
        (N_mul E q₁ q₂ (b q₁) (b q₂)).symm
    · intro q
      exact (E.proj.map_mul _ _).trans
        ((congrArg₂ Q.mul (E.proj_incl (b q)) (E.proj_sec q)).trans (Q.one_mul q))

def m4 (a b : Fin 4) : Fin 4 := ⟨(a.val + b.val) % 4, Nat.mod_lt _ (by decide)⟩

def inclFn : Bool → Fin 4
  | true => ⟨2, by decide⟩
  | false => ⟨0, by decide⟩

def secFn : Bool → Fin 4
  | true => ⟨1, by decide⟩
  | false => ⟨0, by decide⟩

def projFn (n : Fin 4) : Bool := decide (n.val % 2 = 1)

theorem l_incl_add : ∀ a b : Bool, inclFn (xor a b) = m4 (inclFn a) (inclFn b) := by decide

theorem l_incl_inj : ∀ a b : Bool, inclFn a = inclFn b → a = b := by decide

theorem l_proj_mul : ∀ a b : Fin 4, projFn (m4 a b) = xor (projFn a) (projFn b) := by decide

theorem l_proj_incl : ∀ a : Bool, projFn (inclFn a) = false := by decide

theorem l_ker : ∀ g : Fin 4, projFn g = false → ∃ a : Bool, inclFn a = g := by decide

theorem l_proj_sec : ∀ q : Bool, projFn (secFn q) = q := by decide

theorem l_conj : ∀ q a : Bool, m4 (secFn q) (inclFn a) = m4 (inclFn a) (secFn q) := by decide

theorem l_nosplit : ∀ x y : Fin 4, x = m4 x x → x = m4 y y → projFn y = true → False := by
  decide

def ext4 : AbelianGrpExt z2Ab z4Grp z2Grp where
  incl := inclFn
  incl_zero := rfl
  incl_add := l_incl_add
  incl_inj := l_incl_inj
  proj := { toFun := projFn, map_mul := l_proj_mul }
  proj_incl := l_proj_incl
  ker_exact := l_ker
  sec := secFn
  proj_sec := l_proj_sec
  act := fun _ a => a
  act_conj := l_conj
  act_add := fun _ _ _ => rfl
  act_mul := fun _ _ _ => rfl

theorem nosplit : ¬ HasSplitting ext4 := by
  rintro ⟨s, hs⟩
  exact l_nosplit (s.toFun false) (s.toFun true) (s.map_mul false false) (s.map_mul true true)
    (hs true)

end OMA.MO24011

open OMA.S_mo_24011 OMA.MO24011 in
theorem OMA.solution : type_of% @OMA.S_mo_24011.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro F C p K W X Y z h g f
    intro z1 h1 z2 f2 z3 gh zgh fgh z3' gf gf1 z3'' hgf ztot
    have hh1 : HEq h1 g := rec_heq C _ g
    have hf2 : HEq f2 f := rec_heq C _ f
    have hfgh : HEq fgh f := rec_heq C _ f
    have hgf1 : HEq gf1 gf := rec_heq C _ gf
    have pz1 : p.obj z1 = Y := K.pull_proj z h
    have pz2 : p.obj z2 = X := K.pull_proj z1 h1
    have pz3 : p.obj z3 = W := K.pull_proj z2 f2
    have pzgh : p.obj zgh = X := K.pull_proj z gh
    have pz3' : p.obj z3' = W := K.pull_proj zgh fgh
    have pz3'' : p.obj z3'' = W := K.pull_proj z1 gf1
    have pztot : p.obj ztot = W := K.pull_proj z hgf
    have l1 : HEq (p.map (K.lift z1 h1)) g := (K.lift_proj z1 h1).trans hh1
    have l2 : HEq (p.map (K.lift z2 f2)) f := (K.lift_proj z2 f2).trans hf2
    have lfgh : HEq (p.map (K.lift zgh fgh)) f := (K.lift_proj zgh fgh).trans hfgh
    have lgf1 : HEq (p.map (K.lift z1 gf1)) gf := (K.lift_proj z1 gf1).trans hgf1
    have hp1 : HEq (p.map (F.comp (K.lift z h) (K.lift z1 h1))) gh :=
      map_comp_heq p (K.lift z h) (K.lift z1 h1) pz2 pz1 rfl (K.lift_proj z h) l1
    have hp2 : HEq (p.map (F.comp (K.lift z gh) (K.lift zgh fgh))) hgf :=
      (map_comp_heq p (K.lift z gh) (K.lift zgh fgh) pz3' pzgh rfl (K.lift_proj z gh) lfgh).trans
        (heq_of_eq (C.assoc h g f))
    have hp3 : HEq (p.map (F.comp (K.lift z1 h1) (K.lift z2 f2))) gf1 :=
      (map_comp_heq p (K.lift z1 h1) (K.lift z2 f2) pz3 pz2 pz1 l1 l2).trans hgf1.symm
    have hp4 : HEq (p.map (F.comp (K.lift z h) (K.lift z1 gf1))) hgf :=
      map_comp_heq p (K.lift z h) (K.lift z1 gf1) pz3'' pz1 rfl (K.lift_proj z h) lgf1
    obtain ⟨α_hg, c1, q1⟩ : ∃ α : F.Hom z2 zgh,
        F.comp (K.lift z gh) α = F.comp (K.lift z h) (K.lift z1 h1) ∧ HEq (p.map α) (C.id X) :=
      ⟨K.fact gh pz2 _ hp1, K.fact_comm gh pz2 _ hp1, K.fact_proj gh pz2 _ hp1⟩
    obtain ⟨α_hg_f, c2, q2⟩ : ∃ α : F.Hom z3' ztot,
        F.comp (K.lift z hgf) α = F.comp (K.lift z gh) (K.lift zgh fgh) ∧
          HEq (p.map α) (C.id W) :=
      ⟨K.fact hgf pz3' _ hp2, K.fact_comm hgf pz3' _ hp2, K.fact_proj hgf pz3' _ hp2⟩
    obtain ⟨α_gf, c3, q3⟩ : ∃ α : F.Hom z3 z3'',
        F.comp (K.lift z1 gf1) α = F.comp (K.lift z1 h1) (K.lift z2 f2) ∧
          HEq (p.map α) (C.id W) :=
      ⟨K.fact gf1 pz3 _ hp3, K.fact_comm gf1 pz3 _ hp3, K.fact_proj gf1 pz3 _ hp3⟩
    obtain ⟨α_h_gf, c4, q4⟩ : ∃ α : F.Hom z3'' ztot,
        F.comp (K.lift z hgf) α = F.comp (K.lift z h) (K.lift z1 gf1) ∧
          HEq (p.map α) (C.id W) :=
      ⟨K.fact hgf pz3'' _ hp4, K.fact_comm hgf pz3'' _ hp4, K.fact_proj hgf pz3'' _ hp4⟩
    have hp5 : HEq (p.map (F.comp α_hg (K.lift z2 f2))) fgh :=
      ((map_comp_heq p α_hg (K.lift z2 f2) pz3 pz2 pzgh q1 l2).trans
        (heq_of_eq (C.id_comp f))).trans hfgh.symm
    obtain ⟨pf, c5, q5⟩ : ∃ α : F.Hom z3 z3',
        F.comp (K.lift zgh fgh) α = F.comp α_hg (K.lift z2 f2) ∧ HEq (p.map α) (C.id W) :=
      ⟨K.fact fgh pz3 _ hp5, K.fact_comm fgh pz3 _ hp5, K.fact_proj fgh pz3 _ hp5⟩
    have hk : HEq (p.map (F.comp (F.comp (K.lift z h) (K.lift z1 h1)) (K.lift z2 f2))) hgf :=
      (map_comp_heq p (F.comp (K.lift z h) (K.lift z1 h1)) (K.lift z2 f2) pz3 pz2 rfl hp1 l2).trans
        (heq_of_eq (C.assoc h g f))
    have hu1 : HEq (p.map (F.comp α_hg_f pf)) (C.id W) :=
      (map_comp_heq p α_hg_f pf pz3 pz3' pztot q2 q5).trans (heq_of_eq (C.id_comp (C.id W)))
    have hu2 : HEq (p.map (F.comp α_h_gf α_gf)) (C.id W) :=
      (map_comp_heq p α_h_gf α_gf pz3 pz3'' pztot q4 q3).trans (heq_of_eq (C.id_comp (C.id W)))
    have e1 : F.comp (K.lift z hgf) (F.comp α_hg_f pf) =
        F.comp (F.comp (K.lift z h) (K.lift z1 h1)) (K.lift z2 f2) :=
      calc F.comp (K.lift z hgf) (F.comp α_hg_f pf)
          = F.comp (F.comp (K.lift z hgf) α_hg_f) pf := (F.assoc _ _ _).symm
        _ = F.comp (F.comp (K.lift z gh) (K.lift zgh fgh)) pf :=
            congrArg (fun t : F.Hom z3' z => F.comp t pf) c2
        _ = F.comp (K.lift z gh) (F.comp (K.lift zgh fgh) pf) := F.assoc _ _ _
        _ = F.comp (K.lift z gh) (F.comp α_hg (K.lift z2 f2)) :=
            congrArg (fun t : F.Hom z3 zgh => F.comp (K.lift z gh) t) c5
        _ = F.comp (F.comp (K.lift z gh) α_hg) (K.lift z2 f2) := (F.assoc _ _ _).symm
        _ = F.comp (F.comp (K.lift z h) (K.lift z1 h1)) (K.lift z2 f2) :=
            congrArg (fun t : F.Hom z2 z => F.comp t (K.lift z2 f2)) c1
    have e2 : F.comp (K.lift z hgf) (F.comp α_h_gf α_gf) =
        F.comp (F.comp (K.lift z h) (K.lift z1 h1)) (K.lift z2 f2) :=
      calc F.comp (K.lift z hgf) (F.comp α_h_gf α_gf)
          = F.comp (F.comp (K.lift z hgf) α_h_gf) α_gf := (F.assoc _ _ _).symm
        _ = F.comp (F.comp (K.lift z h) (K.lift z1 gf1)) α_gf :=
            congrArg (fun t : F.Hom z3'' z => F.comp t α_gf) c4
        _ = F.comp (K.lift z h) (F.comp (K.lift z1 gf1) α_gf) := F.assoc _ _ _
        _ = F.comp (K.lift z h) (F.comp (K.lift z1 h1) (K.lift z2 f2)) :=
            congrArg (fun t : F.Hom z3 z1 => F.comp (K.lift z h) t) c3
        _ = F.comp (F.comp (K.lift z h) (K.lift z1 h1)) (K.lift z2 f2) := (F.assoc _ _ _).symm
    have hcoc : F.comp α_hg_f pf = F.comp α_h_gf α_gf :=
      (K.fact_uniq hgf pz3 _ hk _ hu1 e1).trans (K.fact_uniq hgf pz3 _ hk _ hu2 e2).symm
    exact ⟨α_hg, α_hg_f, α_gf, α_h_gf, pf, q1, q2, q3, q4, q5, c1, c2, c3, c4, c5, hcoc⟩
  · intro A G Q E
    exact ⟨cc E, cc_spec E, cocycle E, split_iff E⟩
  · exact ⟨ext4, nosplit⟩
