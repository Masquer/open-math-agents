import OMAStatements.S_mo_403015
import Mathlib

namespace OMA.MO403015

open OMA.S_mo_403015

def obj (C : CocartesianCat) (X : C.Obj) : Nat → C.Obj
  | 0 => C.zero
  | n + 1 => C.sum (obj C X n) X

def inj (C : CocartesianCat) (X : C.Obj) : (m : Nat) → Fin m → C.Hom X (obj C X m)
  | 0, i => i.elim0
  | m + 1, i =>
    if h : i.val < m then C.comp (inj C X m ⟨i.val, h⟩) (C.inl (obj C X m) X)
    else C.inr (obj C X m) X

def cot (C : CocartesianCat) (X Z : C.Obj) :
    (m : Nat) → (Fin m → C.Hom X Z) → C.Hom (obj C X m) Z
  | 0, _ => C.fromZero Z
  | m + 1, φ =>
    C.copair (cot C X Z m (fun i => φ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (φ ⟨m, Nat.lt_succ_self m⟩)

theorem inj_lt (C : CocartesianCat) (X : C.Obj) (m : Nat) (i : Fin (m + 1)) (h : i.val < m) :
    inj C X (m + 1) i = C.comp (inj C X m ⟨i.val, h⟩) (C.inl (obj C X m) X) := by
  have e : inj C X (m + 1) i =
      (if h : i.val < m then C.comp (inj C X m ⟨i.val, h⟩) (C.inl (obj C X m) X)
        else C.inr (obj C X m) X) := rfl
  rw [e, dif_pos h]

theorem inj_ge (C : CocartesianCat) (X : C.Obj) (m : Nat) (i : Fin (m + 1)) (h : ¬ i.val < m) :
    inj C X (m + 1) i = C.inr (obj C X m) X := by
  have e : inj C X (m + 1) i =
      (if h : i.val < m then C.comp (inj C X m ⟨i.val, h⟩) (C.inl (obj C X m) X)
        else C.inr (obj C X m) X) := rfl
  rw [e, dif_neg h]

theorem cot_inj (C : CocartesianCat) (X Z : C.Obj) :
    ∀ (m : Nat) (φ : Fin m → C.Hom X Z) (i : Fin m),
      C.comp (inj C X m i) (cot C X Z m φ) = φ i := by
  intro m
  induction m with
  | zero =>
    intro φ i
    exact i.elim0
  | succ m ih =>
    intro φ i
    by_cases h : i.val < m
    · have e1 : C.comp (inj C X (m + 1) i) (cot C X Z (m + 1) φ) =
          C.comp (C.comp (inj C X m ⟨i.val, h⟩) (C.inl (obj C X m) X))
            (C.copair (cot C X Z m (fun i => φ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
              (φ ⟨m, Nat.lt_succ_self m⟩)) :=
        congrArg (fun t : C.Hom X (C.sum (obj C X m) X) =>
          C.comp t (C.copair (cot C X Z m (fun i => φ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
            (φ ⟨m, Nat.lt_succ_self m⟩))) (inj_lt C X m i h)
      exact e1.trans ((C.assoc _ _ _).trans
        ((congrArg (C.comp (inj C X m ⟨i.val, h⟩)) (C.copair_inl _ _)).trans
          (ih (fun i => φ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ⟨i.val, h⟩)))
    · have e1 : C.comp (inj C X (m + 1) i) (cot C X Z (m + 1) φ) =
          C.comp (C.inr (obj C X m) X)
            (C.copair (cot C X Z m (fun i => φ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
              (φ ⟨m, Nat.lt_succ_self m⟩)) :=
        congrArg (fun t : C.Hom X (C.sum (obj C X m) X) =>
          C.comp t (C.copair (cot C X Z m (fun i => φ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
            (φ ⟨m, Nat.lt_succ_self m⟩))) (inj_ge C X m i h)
      have hi : i = ⟨m, Nat.lt_succ_self m⟩ :=
        Fin.ext (show i.val = m by have := i.isLt; omega)
      exact e1.trans ((C.copair_inr _ _).trans (congrArg φ hi.symm))

theorem cot_uniq (C : CocartesianCat) (X Z : C.Obj) :
    ∀ (m : Nat) (φ : Fin m → C.Hom X Z) (k : C.Hom (obj C X m) Z),
      (∀ i, C.comp (inj C X m i) k = φ i) → k = cot C X Z m φ := by
  intro m
  induction m with
  | zero =>
    intro φ k _
    exact C.fromZero_uniq k
  | succ m ih =>
    intro φ k hk
    have hl : C.comp (C.inl (obj C X m) X) k =
        cot C X Z m (fun i => φ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
      apply ih
      intro i
      have h1 := hk ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      have h2 : inj C X (m + 1) ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ =
          C.comp (inj C X m i) (C.inl (obj C X m) X) :=
        inj_lt C X m ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ i.isLt
      exact (C.assoc _ _ _).symm.trans
        ((congrArg (fun t : C.Hom X (C.sum (obj C X m) X) => C.comp t k) h2.symm).trans h1)
    have hr : C.comp (C.inr (obj C X m) X) k = φ ⟨m, Nat.lt_succ_self m⟩ := by
      have h1 := hk ⟨m, Nat.lt_succ_self m⟩
      have h2 : inj C X (m + 1) ⟨m, Nat.lt_succ_self m⟩ = C.inr (obj C X m) X :=
        inj_ge C X m ⟨m, Nat.lt_succ_self m⟩ (Nat.lt_irrefl m)
      exact (congrArg (fun t : C.Hom X (C.sum (obj C X m) X) => C.comp t k) h2.symm).trans h1
    exact C.copair_uniq _ _ k hl hr

theorem one_iso (C : CocartesianCat) (X : C.Obj) :
    ∃ (t0 : C.Hom (obj C X 1) X) (inv : C.Hom X (obj C X 1)),
      C.comp t0 inv = C.id (obj C X 1) ∧ C.comp inv t0 = C.id X := by
  have key : ∀ k : C.Hom (C.sum C.zero X) (C.sum C.zero X),
      C.comp (C.inr C.zero X) k = C.inr C.zero X →
        k = C.copair (C.inl C.zero X) (C.inr C.zero X) :=
    fun k hk => C.copair_uniq _ _ k ((C.fromZero_uniq _).trans (C.fromZero_uniq _).symm) hk
  have h1 : C.comp (C.inr C.zero X)
      (C.comp (C.copair (C.fromZero X) (C.id X)) (C.inr C.zero X)) = C.inr C.zero X :=
    (C.assoc _ _ _).symm.trans
      ((congrArg (fun t : C.Hom X X => C.comp t (C.inr C.zero X))
          (C.copair_inr (C.fromZero X) (C.id X))).trans (C.id_comp _))
  exact ⟨C.copair (C.fromZero X) (C.id X), C.inr C.zero X,
    (key _ h1).trans (key _ (C.comp_id _)).symm, C.copair_inr _ _⟩

theorem map_id' (C : CocartesianCat) (X : C.Obj) (n : Nat) :
    cot C X (obj C X n) n (fun i => inj C X n i) = C.id (obj C X n) :=
  (cot_uniq C X (obj C X n) n (fun i => inj C X n i) (C.id _) (fun i => C.comp_id _)).symm

theorem map_comp' (C : CocartesianCat) (X : C.Obj) {k m n : Nat} (f : Fin k → Fin m)
    (g : Fin m → Fin n) :
    cot C X (obj C X n) k (fun i => inj C X n (g (f i))) =
      C.comp (cot C X (obj C X m) k (fun i => inj C X m (f i)))
        (cot C X (obj C X n) m (fun i => inj C X n (g i))) := by
  symm
  apply cot_uniq
  intro i
  exact (C.assoc _ _ _).symm.trans
    ((congrArg (fun t : C.Hom X (obj C X m) =>
          C.comp t (cot C X (obj C X n) m (fun i => inj C X n (g i))))
        (cot_inj C X (obj C X m) k (fun i => inj C X m (f i)) i)).trans
      (cot_inj C X (obj C X n) m (fun i => inj C X n (g i)) (f i)))

def ff (C : CocartesianCat) (X : C.Obj) : FinSetFunctor C X where
  obj := obj C X
  obj_zero := rfl
  obj_succ := fun _ => rfl
  obj_one_iso := one_iso C X
  map := fun {m n} f => cot C X (obj C X n) m (fun i => inj C X n (f i))
  map_id := fun n => map_id' C X n
  map_comp := fun f g => map_comp' C X f g

def ev (S : CommSemiringData) {m : Nat} (v : Fin m → S.carrier) : CSExpr m → S.carrier
  | .var i => v i
  | .zero => S.zero
  | .one => S.one
  | .add a b => S.add (ev S v a) (ev S v b)
  | .mul a b => S.mul (ev S v a) (ev S v b)

theorem ev_resp (S : CommSemiringData) {m : Nat} (v : Fin m → S.carrier) {a b : CSExpr m}
    (h : CSEq a b) : ev S v a = ev S v b := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | add_congr _ _ ih1 ih2 => exact congrArg₂ S.add ih1 ih2
  | mul_congr _ _ ih1 ih2 => exact congrArg₂ S.mul ih1 ih2
  | add_assoc a b c => exact S.add_assoc (ev S v a) (ev S v b) (ev S v c)
  | add_comm a b => exact S.add_comm (ev S v a) (ev S v b)
  | zero_add a => exact S.zero_add (ev S v a)
  | mul_assoc a b c => exact S.mul_assoc (ev S v a) (ev S v b) (ev S v c)
  | mul_comm a b => exact S.mul_comm (ev S v a) (ev S v b)
  | one_mul a => exact S.one_mul (ev S v a)
  | zero_mul a => exact S.zero_mul (ev S v a)
  | left_distrib a b c => exact S.left_distrib (ev S v a) (ev S v b) (ev S v c)

def evQ (S : CommSemiringData) {m : Nat} (v : Fin m → S.carrier) : FreeCS m → S.carrier :=
  Quot.lift (ev S v) (fun _ _ h => ev_resp S v h)

theorem evQ_add (S : CommSemiringData) {m : Nat} (v : Fin m → S.carrier) (a b : FreeCS m) :
    evQ S v (freeCSAdd a b) = S.add (evQ S v a) (evQ S v b) := by
  induction a using Quot.ind
  induction b using Quot.ind
  rfl

theorem evQ_mul (S : CommSemiringData) {m : Nat} (v : Fin m → S.carrier) (a b : FreeCS m) :
    evQ S v (freeCSMul a b) = S.mul (evQ S v a) (evQ S v b) := by
  induction a using Quot.ind
  induction b using Quot.ind
  rfl

def homOf (S : CommSemiringData) (m : Nat) (v : Fin m → S.carrier) : FreeCSHom m S where
  toFun := evQ S v
  map_zero := rfl
  map_one := rfl
  map_add := evQ_add S v
  map_mul := evQ_mul S v

theorem hom_ext {m : Nat} {S : CommSemiringData} (F G : FreeCSHom m S)
    (h : ∀ x, F.toFun x = G.toFun x) : F = G := by
  cases F
  cases G
  congr 1
  funext x
  exact h x

theorem hom_eq (S : CommSemiringData) {m : Nat} (F : FreeCSHom m S) (e : CSExpr m) :
    F.toFun (Quot.mk (@CSEq m) e) =
      ev S (fun i => F.toFun (Quot.mk (@CSEq m) (CSExpr.var i))) e := by
  induction e with
  | var i => rfl
  | zero => exact F.map_zero
  | one => exact F.map_one
  | add a b iha ihb =>
    exact (F.map_add (Quot.mk (@CSEq m) a) (Quot.mk (@CSEq m) b)).trans (congrArg₂ S.add iha ihb)
  | mul a b iha ihb =>
    exact (F.map_mul (Quot.mk (@CSEq m) a) (Quot.mk (@CSEq m) b)).trans (congrArg₂ S.mul iha ihb)

def theEquiv (m : Nat) (S : CommSemiringData) : FreeCSHom m S ≃ (Fin m → S.carrier) where
  toFun F := fun i => F.toFun (Quot.mk (@CSEq m) (CSExpr.var i))
  invFun v := homOf S m v
  left_inv F := by
    apply hom_ext
    intro x
    induction x using Quot.ind with
    | mk e => exact (hom_eq S F e).symm
  right_inv v := rfl

theorem ev_subst (S : CommSemiringData) {k m : Nat} (f : Fin m → FreeCS k)
    (v : Fin k → S.carrier) (e : CSExpr m) :
    ev S (fun i => evQ S v (f i)) e = evQ S v (csExprSubst f e) := by
  induction e with
  | var i => rfl
  | zero => rfl
  | one => rfl
  | add a b iha ihb => exact (congrArg₂ S.add iha ihb).trans (evQ_add S v _ _).symm
  | mul a b iha ihb => exact (congrArg₂ S.mul iha ihb).trans (evQ_mul S v _ _).symm

theorem comp_law (S : CommSemiringData) {k m : Nat} (f : Fin m → FreeCS k)
    (v : Fin k → S.carrier) (x : FreeCS m) :
    evQ S (fun i => evQ S v (f i)) x = evQ S v (freeCSSubst f x) := by
  induction x using Quot.ind with
  | mk e => exact ev_subst S f v e

def model (S : CommSemiringData) : LawvereCSModel S where
  mapHom := fun f v j => evQ S v (f j)
  mapHom_proj := fun _ _ _ => rfl
  mapHom_tuple := fun _ _ _ => rfl
  mapHom_zero := fun _ _ => rfl
  mapHom_one := fun _ _ => rfl
  mapHom_add := fun _ a b v => evQ_add S v a b
  mapHom_mul := fun _ a b v => evQ_mul S v a b
  mapHom_comp := fun f g v => funext fun j => comp_law S f v (g j)

theorem model_eq (S : CommSemiringData) (M : LawvereCSModel S) {m : Nat}
    (v : Fin m → S.carrier) (e : CSExpr m) :
    M.mapHom (fun _ : Fin 1 => Quot.mk (@CSEq m) e) v 0 = ev S v e := by
  induction e with
  | var i => exact M.mapHom_proj m i v
  | zero => exact M.mapHom_zero m v
  | one => exact M.mapHom_one m v
  | add a b iha ihb =>
    exact (M.mapHom_add m (Quot.mk (@CSEq m) a) (Quot.mk (@CSEq m) b) v).trans
      (congrArg₂ S.add iha ihb)
  | mul a b iha ihb =>
    exact (M.mapHom_mul m (Quot.mk (@CSEq m) a) (Quot.mk (@CSEq m) b) v).trans
      (congrArg₂ S.mul iha ihb)

theorem model_eq1 (S : CommSemiringData) (M : LawvereCSModel S) {m : Nat}
    (v : Fin m → S.carrier) (x : FreeCS m) :
    M.mapHom (fun _ : Fin 1 => x) v 0 = evQ S v x := by
  induction x using Quot.ind with
  | mk e => exact model_eq S M v e

theorem model_eq' (S : CommSemiringData) (M : LawvereCSModel S) {m n : Nat}
    (f : Fin n → FreeCS m) (v : Fin m → S.carrier) (j : Fin n) :
    M.mapHom f v j = evQ S v (f j) :=
  (M.mapHom_tuple f v j).trans (model_eq1 S M v (f j))

theorem model_ext (S : CommSemiringData) (M N : LawvereCSModel S)
    (h : ∀ (m n : Nat) (f : Fin n → FreeCS m) (v : Fin m → S.carrier) (j : Fin n),
      M.mapHom f v j = N.mapHom f v j) : M = N := by
  obtain ⟨mh, _, _, _, _, _, _, _⟩ := M
  obtain ⟨nh, _, _, _, _, _, _, _⟩ := N
  have e : @mh = @nh := by
    funext m n f v j
    exact h m n f v j
  subst e
  rfl

end OMA.MO403015

open OMA.S_mo_403015 OMA.MO403015 in
theorem OMA.solution : type_of% @OMA.S_mo_403015.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro C X
    exact ⟨ff C X⟩
  · intro m S
    exact ⟨theEquiv m S⟩
  · intro S
    exact ExistsUnique.intro (model S) trivial
      (fun M _ => model_ext S M (model S) (fun m n f v j => model_eq' S M f v j))
