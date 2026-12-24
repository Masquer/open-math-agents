import OMAStatements.S_mo_275245
import Mathlib

namespace OMA.MO275245

open OMA.S_mo_275245

open OMA.S_mo_275245

theorem gen_map_zero {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A → B)
    (h : ∀ a b, f (a + b) = f a + f b) : f 0 = 0 := by
  have h0 : f 0 + f 0 = f 0 + 0 := by rw [add_zero, ← h, add_zero]
  exact add_left_cancel h0

theorem gen_map_neg {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A → B)
    (h : ∀ a b, f (a + b) = f a + f b) (a : A) : f (-a) = -f a := by
  have h1 : f a + f (-a) = 0 := by rw [← h, add_neg_cancel, gen_map_zero f h]
  exact eq_neg_of_add_eq_zero_right h1

theorem ns_eq {G : Type} [AddCommGroup G] (n : ℕ) (g : G) : nsmulGroup n g = n • g := by
  induction n with
  | zero => exact (zero_nsmul g).symm
  | succ n ih =>
    show nsmulGroup n g + g = (n + 1) • g
    rw [ih, succ_nsmul]

theorem zs_eq {G : Type} [AddCommGroup G] (c : ℤ) (g : G) : zsmulGroup c g = c • g := by
  cases c with
  | ofNat n =>
    show nsmulGroup n g = Int.ofNat n • g
    rw [ns_eq]
    exact (natCast_zsmul g n).symm
  | negSucc n =>
    show -(nsmulGroup (n + 1) g) = Int.negSucc n • g
    rw [ns_eq, negSucc_zsmul]

theorem ev_cons {Ob G : Type} [AddCommGroup G] (φ : Ob → G) (c : ℤ) (x : Ob)
    (l : List (ℤ × Ob)) : evalFree φ ((c, x) :: l) = c • φ x + evalFree φ l := by
  show zsmulGroup c (φ x) + evalFree φ l = c • φ x + evalFree φ l
  rw [zs_eq]

theorem ev_cons_int {Ob : Type} (φ : Ob → ℤ) (c : ℤ) (x : Ob) (l : List (ℤ × Ob)) :
    evalFree φ ((c, x) :: l) = c * φ x + evalFree φ l :=
  (ev_cons φ c x l).trans rfl

theorem ev_single {Ob G : Type} [AddCommGroup G] (φ : Ob → G) (c : ℤ) (x : Ob) :
    evalFree φ [(c, x)] = c • φ x := by
  rw [ev_cons]
  exact add_zero _

theorem ev_append {Ob G : Type} [AddCommGroup G] (φ : Ob → G) (l1 l2 : List (ℤ × Ob)) :
    evalFree φ (l1 ++ l2) = evalFree φ l1 + evalFree φ l2 := by
  induction l1 with
  | nil => exact (zero_add _).symm
  | cons a l ih =>
    obtain ⟨c, x⟩ := a
    show evalFree φ ((c, x) :: (l ++ l2)) = evalFree φ ((c, x) :: l) + evalFree φ l2
    rw [ev_cons, ev_cons, ih, add_assoc]

theorem ev_neg {Ob G : Type} [AddCommGroup G] (φ : Ob → G) (l : List (ℤ × Ob)) :
    evalFree φ (negFree l) = -evalFree φ l := by
  induction l with
  | nil => exact neg_zero.symm
  | cons a l ih =>
    obtain ⟨c, x⟩ := a
    show evalFree φ ((-c, x) :: negFree l) = -evalFree φ ((c, x) :: l)
    rw [ev_cons, ev_cons, ih, neg_zsmul, neg_add]

theorem ev_congr_add {P G : Type} [AddCommGroup G] (φ3 φ1 φ2 : P → G)
    (h : ∀ F, φ3 F = φ1 F + φ2 F) (l : List (ℤ × P)) :
    evalFree φ3 l = evalFree φ1 l + evalFree φ2 l := by
  induction l with
  | nil => exact (add_zero (0 : G)).symm
  | cons a l ih =>
    obtain ⟨c, F⟩ := a
    rw [ev_cons, ev_cons, ev_cons, ih, h, zsmul_add]
    exact add_add_add_comm _ _ _ _

theorem ev_apply {P T G : Type} [AddCommGroup G] (ψ : P → T → G) (l : List (ℤ × P)) (t : T) :
    evalFree ψ l t = evalFree (fun F => ψ F t) l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨c, F⟩ := a
    have e1 : evalFree ψ ((c, F) :: l) t = c • ψ F t + evalFree ψ l t :=
      congrFun (ev_cons ψ c F l) t
    have e2 : evalFree (fun F => ψ F t) ((c, F) :: l) =
        c • ψ F t + evalFree (fun F => ψ F t) l := ev_cons (fun F => ψ F t) c F l
    rw [e1, e2, ih]

theorem ev_map {Ob G κ : Type} [AddCommGroup G] (φ : Ob → G) (w : κ → ℤ) (b : κ → Ob)
    (L : List κ) :
    evalFree φ (L.map (fun k => (w k, b k))) = (L.map (fun k => w k • φ (b k))).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [List.map_cons, List.map_cons, List.sum_cons, ev_cons, ih]

theorem k0_add_assoc {Ob : Type} {Cone : Ob → Ob → Ob → Prop} (x y z : K0 Ob Cone) :
    k0Add (k0Add x y) z = k0Add x (k0Add y z) := by
  obtain ⟨a, rfl⟩ := Quot.exists_rep x
  obtain ⟨b, rfl⟩ := Quot.exists_rep y
  obtain ⟨c, rfl⟩ := Quot.exists_rep z
  show Quot.mk (K0Rel Ob Cone) ((a ++ b) ++ c) = Quot.mk (K0Rel Ob Cone) (a ++ (b ++ c))
  rw [List.append_assoc]

theorem k0_add_comm {Ob : Type} {Cone : Ob → Ob → Ob → Prop} (x y : K0 Ob Cone) :
    k0Add x y = k0Add y x := by
  obtain ⟨a, rfl⟩ := Quot.exists_rep x
  obtain ⟨b, rfl⟩ := Quot.exists_rep y
  show Quot.mk (K0Rel Ob Cone) (a ++ b) = Quot.mk (K0Rel Ob Cone) (b ++ a)
  apply Quot.sound
  intro G _ φ _
  rw [ev_append, ev_append, add_comm]

theorem k0_zero_add {Ob : Type} {Cone : Ob → Ob → Ob → Prop} (x : K0 Ob Cone) :
    k0Add k0Zero x = x := by
  obtain ⟨a, rfl⟩ := Quot.exists_rep x
  rfl

theorem k0_add_zero {Ob : Type} {Cone : Ob → Ob → Ob → Prop} (x : K0 Ob Cone) :
    k0Add x k0Zero = x := by
  rw [k0_add_comm]
  exact k0_zero_add x

theorem k0_neg_add {Ob : Type} {Cone : Ob → Ob → Ob → Prop} (x : K0 Ob Cone) :
    k0Add (k0Neg x) x = k0Zero := by
  obtain ⟨a, rfl⟩ := Quot.exists_rep x
  show Quot.mk (K0Rel Ob Cone) (negFree a ++ a) = Quot.mk (K0Rel Ob Cone) []
  apply Quot.sound
  intro G _ φ _
  rw [ev_append, ev_neg]
  exact neg_add_cancel _

def zsmK {Ob : Type} {Cone : Ob → Ob → Ob → Prop} : ℤ → K0 Ob Cone → K0 Ob Cone
  | Int.ofNat n, x => k0Nsmul n x
  | Int.negSucc n, x => k0Neg (k0Nsmul (n + 1) x)

instance k0ACG (Ob : Type) (Cone : Ob → Ob → Ob → Prop) : AddCommGroup (K0 Ob Cone) where
  add := k0Add
  add_assoc := k0_add_assoc
  zero := k0Zero
  zero_add := k0_zero_add
  add_zero := k0_add_zero
  nsmul := fun n x => k0Nsmul n x
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  neg := k0Neg
  zsmul := zsmK
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl
  neg_add_cancel := k0_neg_add
  add_comm := k0_add_comm

theorem cone_rel {Ob : Type} (Cone : Ob → Ob → Ob → Prop) (A B C : Ob) (h : Cone A B C) :
    k0Class (Cone := Cone) C = k0Add (k0Class A) (k0Class B) := by
  show Quot.mk (K0Rel Ob Cone) [((1 : ℤ), C)] =
    Quot.mk (K0Rel Ob Cone) ([((1 : ℤ), A)] ++ [((1 : ℤ), B)])
  apply Quot.sound
  intro G _ φ hφ
  rw [ev_append, ev_single, ev_single, ev_single, one_zsmul, one_zsmul, one_zsmul]
  exact hφ A B C h

theorem shift_rel {Ob : Type} (Cone : Ob → Ob → Ob → Prop) (shift : Ob → Ob) (Z : Ob)
    (hZ : Cone Z Z Z) (hs : ∀ A, Cone A (shift A) Z) (A : Ob) :
    k0Class (Cone := Cone) (shift A) = k0Neg (k0Class A) := by
  show Quot.mk (K0Rel Ob Cone) [((1 : ℤ), shift A)] =
    Quot.mk (K0Rel Ob Cone) (negFree [((1 : ℤ), A)])
  apply Quot.sound
  intro G _ φ hφ
  have h0 : φ Z = 0 := by
    have h' : φ Z + φ Z = φ Z + 0 := by
      rw [add_zero]
      exact (hφ Z Z Z hZ).symm
    exact add_left_cancel h'
  have h1 := hφ A (shift A) Z (hs A)
  rw [h0] at h1
  rw [ev_neg, ev_single, ev_single, one_zsmul, one_zsmul]
  exact eq_neg_of_add_eq_zero_right h1.symm

theorem lift_class {Ob G : Type} [AddCommGroup G] {Cone : Ob → Ob → Ob → Prop} (φ : Ob → G)
    (hφ : ∀ A B C, Cone A B C → φ C = φ A + φ B) (x : Ob) :
    k0Lift φ hφ (k0Class x) = φ x := by
  show evalFree φ [((1 : ℤ), x)] = φ x
  rw [ev_single, one_zsmul]

theorem lift_add {Ob G : Type} [AddCommGroup G] {Cone : Ob → Ob → Ob → Prop} (φ : Ob → G)
    (hφ : ∀ A B C, Cone A B C → φ C = φ A + φ B) (x y : K0 Ob Cone) :
    k0Lift φ hφ (k0Add x y) = k0Lift φ hφ x + k0Lift φ hφ y := by
  obtain ⟨a, rfl⟩ := Quot.exists_rep x
  obtain ⟨b, rfl⟩ := Quot.exists_rep y
  exact ev_append φ a b

theorem lift_congr_add {Ob G : Type} [AddCommGroup G] {Cone : Ob → Ob → Ob → Prop}
    (φ1 φ2 φ3 : Ob → G) (h1 : ∀ A B C, Cone A B C → φ1 C = φ1 A + φ1 B)
    (h2 : ∀ A B C, Cone A B C → φ2 C = φ2 A + φ2 B)
    (h3 : ∀ A B C, Cone A B C → φ3 C = φ3 A + φ3 B)
    (h : ∀ X, φ3 X = φ1 X + φ2 X) (u : K0 Ob Cone) :
    k0Lift φ3 h3 u = k0Lift φ1 h1 u + k0Lift φ2 h2 u := by
  obtain ⟨l, rfl⟩ := Quot.exists_rep u
  exact ev_congr_add φ3 φ1 φ2 h l

theorem psi_nat {Ob G : Type} [AddCommGroup G] {Cone : Ob → Ob → Ob → Prop}
    (ψ : K0 Ob Cone → G) (hadd : ∀ x y, ψ (k0Add x y) = ψ x + ψ y) (h0 : ψ k0Zero = 0)
    (x : Ob) (n : ℕ) :
    ψ (Quot.mk (K0Rel Ob Cone) [(Int.ofNat n, x)]) = n • ψ (k0Class x) := by
  induction n with
  | zero =>
    have e : Quot.mk (K0Rel Ob Cone) [(Int.ofNat 0, x)] = k0Zero := by
      apply Quot.sound
      intro G' _ φ _
      rw [ev_single]
      exact zero_zsmul _
    rw [e, h0, zero_nsmul]
  | succ n ih =>
    have e : Quot.mk (K0Rel Ob Cone) [(Int.ofNat (n + 1), x)] =
        k0Add (Quot.mk (K0Rel Ob Cone) [(Int.ofNat n, x)]) (k0Class x) := by
      show Quot.mk (K0Rel Ob Cone) [(Int.ofNat (n + 1), x)] =
        Quot.mk (K0Rel Ob Cone) ([(Int.ofNat n, x)] ++ [((1 : ℤ), x)])
      apply Quot.sound
      intro G' _ φ _
      rw [ev_append, ev_single, ev_single, ev_single, one_zsmul]
      show ((n + 1 : ℕ) : ℤ) • φ x = (n : ℤ) • φ x + φ x
      rw [natCast_zsmul, natCast_zsmul, succ_nsmul]
    rw [e, hadd (Quot.mk (K0Rel Ob Cone) [(Int.ofNat n, x)]) (k0Class x), ih, succ_nsmul]

theorem psi_int {Ob G : Type} [AddCommGroup G] {Cone : Ob → Ob → Ob → Prop}
    (ψ : K0 Ob Cone → G) (hadd : ∀ x y, ψ (k0Add x y) = ψ x + ψ y)
    (hneg : ∀ x, ψ (k0Neg x) = -ψ x) (h0 : ψ k0Zero = 0) (x : Ob) (c : ℤ) :
    ψ (Quot.mk (K0Rel Ob Cone) [(c, x)]) = c • ψ (k0Class x) := by
  cases c with
  | ofNat n =>
    rw [psi_nat ψ hadd h0 x n]
    exact (natCast_zsmul _ n).symm
  | negSucc n =>
    have e : Quot.mk (K0Rel Ob Cone) [(Int.negSucc n, x)] =
        k0Neg (Quot.mk (K0Rel Ob Cone) [(Int.ofNat (n + 1), x)]) := rfl
    rw [e, hneg (Quot.mk (K0Rel Ob Cone) [(Int.ofNat (n + 1), x)]),
      psi_nat ψ hadd h0 x (n + 1), negSucc_zsmul]

theorem psi_eval {Ob G : Type} [AddCommGroup G] {Cone : Ob → Ob → Ob → Prop}
    (ψ : K0 Ob Cone → G) (hadd : ∀ x y, ψ (k0Add x y) = ψ x + ψ y)
    (hneg : ∀ x, ψ (k0Neg x) = -ψ x) (h0 : ψ k0Zero = 0) (l : List (ℤ × Ob)) :
    ψ (Quot.mk (K0Rel Ob Cone) l) = evalFree (fun x => ψ (k0Class x)) l := by
  induction l with
  | nil => exact h0
  | cons a l ih =>
    obtain ⟨c, x⟩ := a
    have e : Quot.mk (K0Rel Ob Cone) ((c, x) :: l) =
        k0Add (Quot.mk (K0Rel Ob Cone) [(c, x)]) (Quot.mk (K0Rel Ob Cone) l) := rfl
    have e2 : evalFree (fun x => ψ (k0Class x)) ((c, x) :: l) =
        c • ψ (k0Class x) + evalFree (fun x => ψ (k0Class x)) l :=
      ev_cons (fun x => ψ (k0Class x)) c x l
    rw [e, hadd (Quot.mk (K0Rel Ob Cone) [(c, x)]) (Quot.mk (K0Rel Ob Cone) l), ih,
      psi_int ψ hadd hneg h0 x c, e2]

theorem k0_ext {Ob G : Type} [AddCommGroup G] {Cone : Ob → Ob → Ob → Prop}
    (ψ1 ψ2 : K0 Ob Cone → G) (h1 : ∀ x y, ψ1 (k0Add x y) = ψ1 x + ψ1 y)
    (h2 : ∀ x y, ψ2 (k0Add x y) = ψ2 x + ψ2 y)
    (hc : ∀ X, ψ1 (k0Class X) = ψ2 (k0Class X)) (u : K0 Ob Cone) : ψ1 u = ψ2 u := by
  obtain ⟨l, rfl⟩ := Quot.exists_rep u
  rw [psi_eval ψ1 h1 (gen_map_neg ψ1 h1) (gen_map_zero ψ1 h1) l,
    psi_eval ψ2 h2 (gen_map_neg ψ2 h2) (gen_map_zero ψ2 h2) l, funext hc]

def lift1 {Ob1 Ob2 : Type} (Cone1 : Ob1 → Ob1 → Ob1 → Prop) (Cone2 : Ob2 → Ob2 → Ob2 → Prop)
    (m : Ob1 → Ob2) (hm : ∀ A B C, Cone1 A B C → Cone2 (m A) (m B) (m C)) :
    K0 Ob1 Cone1 → K0 Ob2 Cone2 :=
  k0Lift (fun X => k0Class (Cone := Cone2) (m X))
    (fun A B C h => cone_rel Cone2 _ _ _ (hm A B C h))

theorem lift1_add {Ob1 Ob2 : Type} (Cone1 : Ob1 → Ob1 → Ob1 → Prop)
    (Cone2 : Ob2 → Ob2 → Ob2 → Prop) (m : Ob1 → Ob2)
    (hm : ∀ A B C, Cone1 A B C → Cone2 (m A) (m B) (m C)) (u v : K0 Ob1 Cone1) :
    lift1 Cone1 Cone2 m hm (k0Add u v) =
      k0Add (lift1 Cone1 Cone2 m hm u) (lift1 Cone1 Cone2 m hm v) :=
  lift_add _ _ u v

def lift2 {P Ob1 Ob2 : Type} (ConeP : P → P → P → Prop) (Cone1 : Ob1 → Ob1 → Ob1 → Prop)
    (Cone2 : Ob2 → Ob2 → Ob2 → Prop) (m : P → Ob1 → Ob2)
    (hm : ∀ F A B C, Cone1 A B C → Cone2 (m F A) (m F B) (m F C))
    (hp : ∀ F G H, ConeP F G H → ∀ X, Cone2 (m F X) (m G X) (m H X)) :
    K0 P ConeP → K0 Ob1 Cone1 → K0 Ob2 Cone2 :=
  k0Lift (fun F => lift1 Cone1 Cone2 (m F) (hm F))
    (fun F G H h => funext (fun u =>
      lift_congr_add (fun X => k0Class (Cone := Cone2) (m F X))
        (fun X => k0Class (Cone := Cone2) (m G X)) (fun X => k0Class (Cone := Cone2) (m H X))
        (fun A B C h' => cone_rel Cone2 _ _ _ (hm F A B C h'))
        (fun A B C h' => cone_rel Cone2 _ _ _ (hm G A B C h'))
        (fun A B C h' => cone_rel Cone2 _ _ _ (hm H A B C h'))
        (fun X => cone_rel Cone2 _ _ _ (hp F G H h X)) u))

theorem lift2_cc {P Ob1 Ob2 : Type} (ConeP : P → P → P → Prop)
    (Cone1 : Ob1 → Ob1 → Ob1 → Prop) (Cone2 : Ob2 → Ob2 → Ob2 → Prop) (m : P → Ob1 → Ob2)
    (hm : ∀ F A B C, Cone1 A B C → Cone2 (m F A) (m F B) (m F C))
    (hp : ∀ F G H, ConeP F G H → ∀ X, Cone2 (m F X) (m G X) (m H X)) (F : P) (X : Ob1) :
    lift2 ConeP Cone1 Cone2 m hm hp (k0Class F) (k0Class X) = k0Class (m F X) := by
  have e : lift2 ConeP Cone1 Cone2 m hm hp (k0Class F) = lift1 Cone1 Cone2 (m F) (hm F) :=
    lift_class _ _ F
  rw [e]
  exact lift_class _ _ X

theorem lift2_add_left {P Ob1 Ob2 : Type} (ConeP : P → P → P → Prop)
    (Cone1 : Ob1 → Ob1 → Ob1 → Prop) (Cone2 : Ob2 → Ob2 → Ob2 → Prop) (m : P → Ob1 → Ob2)
    (hm : ∀ F A B C, Cone1 A B C → Cone2 (m F A) (m F B) (m F C))
    (hp : ∀ F G H, ConeP F G H → ∀ X, Cone2 (m F X) (m G X) (m H X))
    (α β : K0 P ConeP) (u : K0 Ob1 Cone1) :
    lift2 ConeP Cone1 Cone2 m hm hp (k0Add α β) u =
      k0Add (lift2 ConeP Cone1 Cone2 m hm hp α u) (lift2 ConeP Cone1 Cone2 m hm hp β u) := by
  have e : lift2 ConeP Cone1 Cone2 m hm hp (k0Add α β) =
      lift2 ConeP Cone1 Cone2 m hm hp α + lift2 ConeP Cone1 Cone2 m hm hp β :=
    lift_add _ _ α β
  exact congrFun e u

theorem lift2_add_right {P Ob1 Ob2 : Type} (ConeP : P → P → P → Prop)
    (Cone1 : Ob1 → Ob1 → Ob1 → Prop) (Cone2 : Ob2 → Ob2 → Ob2 → Prop) (m : P → Ob1 → Ob2)
    (hm : ∀ F A B C, Cone1 A B C → Cone2 (m F A) (m F B) (m F C))
    (hp : ∀ F G H, ConeP F G H → ∀ X, Cone2 (m F X) (m G X) (m H X))
    (α : K0 P ConeP) (u v : K0 Ob1 Cone1) :
    lift2 ConeP Cone1 Cone2 m hm hp α (k0Add u v) =
      k0Add (lift2 ConeP Cone1 Cone2 m hm hp α u) (lift2 ConeP Cone1 Cone2 m hm hp α v) := by
  obtain ⟨l, rfl⟩ := Quot.exists_rep α
  have e : ∀ t : K0 Ob1 Cone1,
      lift2 ConeP Cone1 Cone2 m hm hp (Quot.mk (K0Rel P ConeP) l) t =
        evalFree (fun F => lift1 Cone1 Cone2 (m F) (hm F) t) l :=
    fun t => ev_apply (fun F => lift1 Cone1 Cone2 (m F) (hm F)) l t
  rw [e, e, e]
  exact ev_congr_add (fun F => lift1 Cone1 Cone2 (m F) (hm F) (k0Add u v))
    (fun F => lift1 Cone1 Cone2 (m F) (hm F) u) (fun F => lift1 Cone1 Cone2 (m F) (hm F) v)
    (fun F => lift1_add Cone1 Cone2 (m F) (hm F) u v) l

theorem act_assoc {Ob P : Type} {Cone : Ob → Ob → Ob → Prop} {ConeP : P → P → P → Prop}
    (apply : P → Ob → Ob) (comp : P → P → P)
    (act : K0 P ConeP → K0 Ob Cone → K0 Ob Cone)
    (cmp : K0 P ConeP → K0 P ConeP → K0 P ConeP)
    (a1 : ∀ α β x, act (k0Add α β) x = k0Add (act α x) (act β x))
    (a2 : ∀ α x y, act α (k0Add x y) = k0Add (act α x) (act α y))
    (c1 : ∀ α β γ, cmp (k0Add α β) γ = k0Add (cmp α γ) (cmp β γ))
    (c2 : ∀ α β γ, cmp α (k0Add β γ) = k0Add (cmp α β) (cmp α γ))
    (ac : ∀ F X, act (k0Class F) (k0Class X) = k0Class (apply F X))
    (cc : ∀ F G, cmp (k0Class F) (k0Class G) = k0Class (comp F G))
    (hcomp : ∀ F G X, apply (comp F G) X = apply F (apply G X))
    (α β : K0 P ConeP) (x : K0 Ob Cone) : act (cmp α β) x = act α (act β x) := by
  have sC : ∀ (F G : P) (x : K0 Ob Cone),
      act (k0Class (comp F G)) x = act (k0Class F) (act (k0Class G) x) := by
    intro F G
    refine k0_ext (fun x => act (k0Class (comp F G)) x)
      (fun x => act (k0Class F) (act (k0Class G) x)) (fun x y => a2 _ x y) (fun x y => ?_)
      (fun X => ?_)
    · show act (k0Class F) (act (k0Class G) (k0Add x y)) =
        k0Add (act (k0Class F) (act (k0Class G) x)) (act (k0Class F) (act (k0Class G) y))
      rw [a2, a2]
    · show act (k0Class (comp F G)) (k0Class X) =
        act (k0Class F) (act (k0Class G) (k0Class X))
      rw [ac, ac, ac, hcomp]
  have sB : ∀ (F : P) (x : K0 Ob Cone) (β : K0 P ConeP),
      act (cmp (k0Class F) β) x = act (k0Class F) (act β x) := by
    intro F x
    refine k0_ext (fun β => act (cmp (k0Class F) β) x) (fun β => act (k0Class F) (act β x))
      (fun β1 β2 => ?_) (fun β1 β2 => ?_) (fun G => ?_)
    · show act (cmp (k0Class F) (k0Add β1 β2)) x =
        k0Add (act (cmp (k0Class F) β1) x) (act (cmp (k0Class F) β2) x)
      rw [c2, a1]
    · show act (k0Class F) (act (k0Add β1 β2) x) =
        k0Add (act (k0Class F) (act β1 x)) (act (k0Class F) (act β2 x))
      rw [a1, a2]
    · show act (cmp (k0Class F) (k0Class G)) x = act (k0Class F) (act (k0Class G) x)
      rw [cc]
      exact sC F G x
  revert α
  refine k0_ext (fun α => act (cmp α β) x) (fun α => act α (act β x))
    (fun α1 α2 => ?_) (fun α1 α2 => ?_) (fun F => ?_)
  · show act (cmp (k0Add α1 α2) β) x = k0Add (act (cmp α1 β) x) (act (cmp α2 β) x)
    rw [c1, a1]
  · show act (k0Add α1 α2) (act β x) = k0Add (act α1 (act β x)) (act α2 (act β x))
    rw [a1]
  · exact sB F x β

theorem tors_lemma {Ob P : Type} {Cone : Ob → Ob → Ob → Prop} {ConeP : P → P → P → Prop}
    (act : K0 P ConeP → K0 Ob Cone → K0 Ob Cone)
    (a1 : ∀ α β x, act (k0Add α β) x = k0Add (act α x) (act β x))
    (az : ∀ x, act k0Zero x = k0Zero) (e : K0 P ConeP) (he : ∀ x, act e x = x)
    (x : K0 Ob Cone) (hx : ∀ n : ℕ, n ≥ 1 → k0Nsmul n x ≠ k0Zero) (n : ℕ) (hn : n ≥ 1) :
    k0Nsmul n e ≠ k0Zero := by
  intro h0
  have key : ∀ n : ℕ, act (k0Nsmul n e) x = k0Nsmul n x := by
    intro n
    induction n with
    | zero => exact az x
    | succ n ih =>
      show act (k0Add (k0Nsmul n e) e) x = k0Add (k0Nsmul n x) x
      rw [a1, ih, he]
  apply hx n hn
  rw [← key n, h0]
  exact az x

theorem sumFinNat_eq : ∀ (n : ℕ) (f : Fin n → ℕ), sumFinNat n f = ∑ i, f i := by
  intro n
  induction n with
  | zero =>
    intro f
    exact (Fin.sum_univ_zero f).symm
  | succ n ih =>
    intro f
    exact (show sumFinNat (n + 1) f =
      sumFinNat n (fun i => f (Fin.castSucc i)) + f (Fin.last n) from rfl).trans
      (by rw [ih, Fin.sum_univ_castSucc])

theorem sumFinInt_eq : ∀ (n : ℕ) (f : Fin n → ℤ), sumFinInt n f = ∑ i, f i := by
  intro n
  induction n with
  | zero =>
    intro f
    exact (Fin.sum_univ_zero f).symm
  | succ n ih =>
    intro f
    exact (show sumFinInt (n + 1) f =
      sumFinInt n (fun i => f (Fin.castSucc i)) + f (Fin.last n) from rfl).trans
      (by rw [ih, Fin.sum_univ_castSucc])

theorem matApply_eq (r : ℕ) (M : Fin r → Fin r → ℕ) (v : Fin r → ℕ) (i : Fin r) :
    matApply r M v i = ∑ j, M i j * v j := sumFinNat_eq r _

theorem matComp_eq (r : ℕ) (M N : Fin r → Fin r → ℕ) (i j : Fin r) :
    matComp r M N i j = ∑ l, M i l * N l j := sumFinNat_eq r _

theorem mat_exact (r : ℕ) :
    IsExactEndoSystem (VecCone r) (MatCone r) (matApply r) (matId r) (matComp r) := by
  unfold IsExactEndoSystem
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro F A B C h i
    rw [matApply_eq, matApply_eq, matApply_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [h j, mul_add]
  · intro F G H h X i
    rw [matApply_eq, matApply_eq, matApply_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [h i j, add_mul]
  · intro X
    funext i
    rw [matApply_eq]
    refine (Finset.sum_congr rfl (fun j _ => ?_)).trans
      ((Finset.sum_ite_eq Finset.univ i X).trans (if_pos (Finset.mem_univ i)))
    show (if i = j then 1 else 0) * X j = if i = j then X j else 0
    by_cases hij : i = j <;> simp [hij]
  · intro F G X
    funext i
    rw [matApply_eq, matApply_eq]
    have e1 : ∀ j, matComp r F G i j * X j = ∑ l, F i l * G l j * X j := by
      intro j
      rw [matComp_eq, Finset.sum_mul]
    have e2 : ∀ l, F i l * matApply r G X l = ∑ j, F i l * G l j * X j := by
      intro l
      rw [matApply_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [mul_assoc]
    rw [Finset.sum_congr rfl (fun j _ => e1 j), Finset.sum_congr rfl (fun l _ => e2 l)]
    exact Finset.sum_comm
  · intro F1 F2 F3 G h i j
    rw [matComp_eq, matComp_eq, matComp_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [h i l, add_mul]
  · intro F G1 G2 G3 h i j
    rw [matComp_eq, matComp_eq, matComp_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [h l j, mul_add]

theorem vec_cone_iff (r : ℕ) (A B C : Fin r → ℕ) : VecCone r A B C ↔ C = A + B :=
  ⟨fun h => funext h, fun h i => congrFun h i⟩

theorem mat_cone_iff (r : ℕ) (A B C : Fin r → Fin r → ℕ) : MatCone r A B C ↔ C = A + B :=
  ⟨fun h => funext fun i => funext fun j => h i j, fun h i j => congrFun (congrFun h i) j⟩

theorem vec_rep (r : ℕ) (m : Fin r → ℕ) :
    m = ∑ k : Fin r, m k • (fun i : Fin r => if k = i then (1 : ℕ) else 0) := by
  funext i
  rw [Finset.sum_apply]
  refine ((Finset.sum_ite_eq' Finset.univ i m).trans (if_pos (Finset.mem_univ i))).symm.trans
    (Finset.sum_congr rfl (fun k _ => ?_))
  show (if k = i then m k else 0) = m k • (if k = i then (1 : ℕ) else 0)
  by_cases h : k = i <;> simp [h]

theorem mat_rep (r : ℕ) (m : Fin r → Fin r → ℕ) :
    m = ∑ p : Fin r × Fin r,
      m p.1 p.2 • (fun (i j : Fin r) => if p = (i, j) then (1 : ℕ) else 0) := by
  funext i j
  rw [Finset.sum_apply, Finset.sum_apply]
  refine ((Finset.sum_ite_eq' Finset.univ (i, j) (fun p : Fin r × Fin r => m p.1 p.2)).trans
    (if_pos (Finset.mem_univ (i, j)))).symm.trans (Finset.sum_congr rfl (fun p _ => ?_))
  show (if p = (i, j) then m p.1 p.2 else 0) =
    m p.1 p.2 • (if p = (i, j) then (1 : ℕ) else 0)
  by_cases h : p = (i, j) <;> simp [h]

theorem free_iso {M κ : Type} [AddCommMonoid M] [Fintype κ] [DecidableEq κ]
    (Cone : M → M → M → Prop) (hC : ∀ A B C, Cone A B C ↔ C = A + B)
    (b : κ → M) (co : M → κ → ℕ)
    (hadd : ∀ A B k, co (A + B) k = co A k + co B k)
    (hrep : ∀ m, m = ∑ k, co m k • b k)
    (hcob : ∀ k k', co (b k) k' = if k = k' then 1 else 0) :
    ∃ (tv : K0 M Cone → (κ → ℤ)) (fv : (κ → ℤ) → K0 M Cone),
      (∀ x, fv (tv x) = x) ∧ (∀ w, tv (fv w) = w) ∧
      (∀ m k, tv (k0Class m) k = ((co m k : ℕ) : ℤ)) := by
  have hψ : ∀ A B C, Cone A B C →
      (fun k => ((co C k : ℕ) : ℤ)) =
        (fun k => ((co A k : ℕ) : ℤ)) + (fun k => ((co B k : ℕ) : ℤ)) := by
    intro A B C h
    funext k
    show ((co C k : ℕ) : ℤ) = ((co A k : ℕ) : ℤ) + ((co B k : ℕ) : ℤ)
    rw [(hC A B C).mp h, hadd, Nat.cast_add]
  refine ⟨k0Lift (fun m k => ((co m k : ℕ) : ℤ)) hψ,
    fun w => Quot.mk (K0Rel M Cone) ((Finset.univ : Finset κ).toList.map (fun k => (w k, b k))),
    ?_, ?_, ?_⟩
  · intro x
    obtain ⟨l, rfl⟩ := Quot.exists_rep x
    show Quot.mk (K0Rel M Cone) ((Finset.univ : Finset κ).toList.map
      (fun k => (k0Lift (fun m k => ((co m k : ℕ) : ℤ)) hψ (Quot.mk (K0Rel M Cone) l) k, b k))) =
      Quot.mk (K0Rel M Cone) l
    apply Quot.sound
    intro G _ φ hφ
    have hadd' : ∀ A B, φ (A + B) = φ A + φ B :=
      fun A B => hφ A B (A + B) ((hC A B (A + B)).mpr rfl)
    have h0 : φ 0 = 0 := by
      have h := hadd' 0 0
      rw [add_zero] at h
      have h' : φ 0 + φ 0 = φ 0 + 0 := by
        rw [add_zero]
        exact h.symm
      exact add_left_cancel h'
    have hrepφ : ∀ m, φ m = ∑ k, co m k • φ (b k) := by
      intro m
      have h1 : φ m = φ (∑ k, co m k • b k) := congrArg φ (hrep m)
      have h2 : φ (∑ k, co m k • b k) = ∑ k, φ (co m k • b k) :=
        map_sum ({ toFun := φ, map_zero' := h0, map_add' := hadd' } : M →+ G) _ _
      have h3 : ∀ k, φ (co m k • b k) = co m k • φ (b k) :=
        fun k => map_nsmul ({ toFun := φ, map_zero' := h0, map_add' := hadd' } : M →+ G)
          (co m k) (b k)
      exact h1.trans (h2.trans (Finset.sum_congr rfl (fun k _ => h3 k)))
    have key : ∀ l' : List (ℤ × M), evalFree φ l' =
        ∑ k, evalFree (fun m => ((co m k : ℕ) : ℤ)) l' • φ (b k) := by
      intro l'
      induction l' with
      | nil =>
        show (0 : G) = ∑ k : κ, (0 : ℤ) • φ (b k)
        simp
      | cons a l' ih =>
        obtain ⟨c, m⟩ := a
        have e : ∀ k, evalFree (fun m => ((co m k : ℕ) : ℤ)) ((c, m) :: l') • φ (b k) =
            c • (co m k • φ (b k)) + evalFree (fun m => ((co m k : ℕ) : ℤ)) l' • φ (b k) := by
          intro k
          rw [ev_cons_int, add_smul, mul_smul, natCast_zsmul]
        rw [ev_cons, ih, hrepφ m, Finset.smul_sum, ← Finset.sum_add_distrib]
        exact (Finset.sum_congr rfl (fun k _ => e k)).symm
    rw [ev_map, Finset.sum_map_toList, key l]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have e3 : k0Lift (fun m k => ((co m k : ℕ) : ℤ)) hψ (Quot.mk (K0Rel M Cone) l) k =
        evalFree (fun m => ((co m k : ℕ) : ℤ)) l :=
      ev_apply (fun m k => ((co m k : ℕ) : ℤ)) l k
    rw [e3]
  · intro w
    show evalFree (fun m k => ((co m k : ℕ) : ℤ))
      ((Finset.univ : Finset κ).toList.map (fun k => (w k, b k))) = w
    rw [ev_map, Finset.sum_map_toList]
    funext k'
    rw [Finset.sum_apply]
    refine (Finset.sum_congr rfl (fun k _ => ?_)).trans
      ((Finset.sum_ite_eq' Finset.univ k' w).trans (if_pos (Finset.mem_univ k')))
    show w k • ((co (b k) k' : ℕ) : ℤ) = if k = k' then w k else 0
    rw [hcob]
    by_cases h : k = k' <;> simp [h]
  · intro m k
    exact congrFun (lift_class (fun m k => ((co m k : ℕ) : ℤ)) hψ m) k

theorem unit_exact :
    IsExactEndoSystem (fun (_ _ _ : Unit) => True) (fun (_ _ _ : Unit) => False)
      (fun (_ : Unit) (x : Unit) => x) () (fun _ _ => ()) := by
  unfold IsExactEndoSystem
  exact ⟨fun _ _ _ _ _ => trivial, fun _ _ _ h => False.elim h, fun _ => rfl, fun _ _ _ => rfl,
    fun _ _ _ _ h => False.elim h, fun _ _ _ _ h => False.elim h⟩

theorem unit_trivial (x : K0 Unit (fun _ _ _ => True)) : x = k0Zero := by
  obtain ⟨l, rfl⟩ := Quot.exists_rep x
  apply Quot.sound
  intro G _ φ hφ
  have h0 : ∀ u, φ u = 0 := by
    intro u
    have h := hφ u u u trivial
    have h' : φ u + φ u = φ u + 0 := by
      rw [add_zero]
      exact h.symm
    exact add_left_cancel h'
  have hl : ∀ l' : List (ℤ × Unit), evalFree φ l' = 0 := by
    intro l'
    induction l' with
    | nil => rfl
    | cons a l' ih =>
      obtain ⟨c, x⟩ := a
      rw [ev_cons, ih, h0, zsmul_zero, add_zero]
  exact hl l

theorem unit_nontrivial : k0Class (Cone := fun (_ _ _ : Unit) => False) () ≠ k0Zero := by
  intro h
  have key := congrArg (k0Lift (Cone := fun (_ _ _ : Unit) => False) (fun _ : Unit => (1 : ℤ))
    (fun _ _ _ hh => False.elim hh)) h
  rw [lift_class] at key
  exact one_ne_zero key

theorem main' : 
    ((∀ (A B : Type) [AddCommGroup A] [AddCommGroup B]
        (dA : A → A) (dB : B → B) (f : A → B),
        (∀ x y, dA (x + y) = dA x + dA y) →
        (∀ x y, dB (x + y) = dB x + dB y) →
        (∀ x y, f (x + y) = f x + f y) →
        ((∀ p : A × B, coneDiff dA dB f (coneDiff dA dB f p) = (0, 0)) ↔
          ((∀ a, dA (dA a) = 0) ∧ (∀ b, dB (dB b) = 0) ∧ (∀ a, f (dA a) + dB (f a) = 0)))) ∧
     (∀ (A : Type) [AddCommGroup A] (dA : A → A),
        (∀ x y, dA (x + y) = dA x + dA y) →
        ∀ p : A × A,
          let δ := coneDiff (fun a => -dA a) dA (fun a => a)
          (δ (coneIdHomotopy p)).1 + (coneIdHomotopy (δ p)).1 = p.1 ∧
          (δ (coneIdHomotopy p)).2 + (coneIdHomotopy (δ p)).2 = p.2)) ∧
    (∀ (Ob : Type) (Cone : Ob → Ob → Ob → Prop),
      (∀ x y z : K0 Ob Cone, k0Add (k0Add x y) z = k0Add x (k0Add y z)) ∧
      (∀ x y : K0 Ob Cone, k0Add x y = k0Add y x) ∧
      (∀ x : K0 Ob Cone, k0Add k0Zero x = x ∧ k0Add (k0Neg x) x = k0Zero) ∧
      (∀ A B C : Ob, Cone A B C → k0Class (Cone := Cone) C = k0Add (k0Class A) (k0Class B)) ∧
      (∀ (shift : Ob → Ob) (Z : Ob),
        Cone Z Z Z → (∀ A, Cone A (shift A) Z) →
        ∀ A, k0Class (Cone := Cone) (shift A) = k0Neg (k0Class A)) ∧
      (∀ (G : Type) [AddCommGroup G] (φ : Ob → G)
        (hφ : ∀ A B C, Cone A B C → φ C = φ A + φ B),
        (∀ x : Ob, k0Lift φ hφ (k0Class x) = φ x) ∧
        (∀ x y : K0 Ob Cone, k0Lift φ hφ (k0Add x y) = k0Lift φ hφ x + k0Lift φ hφ y) ∧
        (∀ (ψ : K0 Ob Cone → G),
          (∀ x : Ob, ψ (k0Class x) = φ x) →
          (∀ x y, ψ (k0Add x y) = ψ x + ψ y) →
          (∀ x, ψ (k0Neg x) = -ψ x) →
          ψ k0Zero = 0 →
          ∀ u, ψ u = k0Lift φ hφ u))) ∧
    (∀ (Ob FunOb : Type) (Cone : Ob → Ob → Ob → Prop) (FunCone : FunOb → FunOb → FunOb → Prop)
      (apply : FunOb → Ob → Ob) (idFun : FunOb) (comp : FunOb → FunOb → FunOb),
      IsExactEndoSystem Cone FunCone apply idFun comp →
      ∃ (act : K0 FunOb FunCone → K0 Ob Cone → K0 Ob Cone)
        (k0Comp : K0 FunOb FunCone → K0 FunOb FunCone → K0 FunOb FunCone),
        (∀ F X, act (k0Class F) (k0Class X) = k0Class (apply F X)) ∧
        (∀ F G, k0Comp (k0Class F) (k0Class G) = k0Class (comp F G)) ∧
        (∀ α x y, act α (k0Add x y) = k0Add (act α x) (act α y)) ∧
        (∀ α β x, act (k0Add α β) x = k0Add (act α x) (act β x)) ∧
        (∀ x, act (k0Class idFun) x = x) ∧
        (∀ α β x, act (k0Comp α β) x = act α (act β x)) ∧
        (∀ (shiftFun : FunOb) (Z : Ob),
          Cone Z Z Z → (∀ X, Cone X (apply shiftFun X) Z) →
          ∀ x, act (k0Class shiftFun) x = k0Neg x) ∧
        (∀ x : K0 Ob Cone,
          (∀ n : Nat, n ≥ 1 → k0Nsmul n x ≠ k0Zero) →
          ∀ n : Nat, n ≥ 1 → k0Nsmul n (k0Class idFun : K0 FunOb FunCone) ≠ k0Zero)) ∧
    (∀ r : Nat,
      IsExactEndoSystem (VecCone r) (MatCone r) (matApply r) (matId r) (matComp r) ∧
      ∃ (toVec : K0 (Fin r → Nat) (VecCone r) → (Fin r → Int))
        (fromVec : (Fin r → Int) → K0 (Fin r → Nat) (VecCone r))
        (toMat : K0 (Fin r → Fin r → Nat) (MatCone r) → (Fin r → Fin r → Int))
        (fromMat : (Fin r → Fin r → Int) → K0 (Fin r → Fin r → Nat) (MatCone r)),
        (∀ x, fromVec (toVec x) = x) ∧
        (∀ v, toVec (fromVec v) = v) ∧
        (∀ α, fromMat (toMat α) = α) ∧
        (∀ M, toMat (fromMat M) = M) ∧
        (∀ (M : Fin r → Fin r → Nat) (v : Fin r → Nat),
          toVec (k0Class (Cone := VecCone r) (matApply r M v)) =
            matVecInt r (toMat (k0Class (Cone := MatCone r) M))
              (toVec (k0Class (Cone := VecCone r) v))) ∧
        (∀ (M N : Fin r → Fin r → Nat),
          toMat (k0Class (Cone := MatCone r) (matComp r M N)) =
            matMulInt r (toMat (k0Class (Cone := MatCone r) M))
              (toMat (k0Class (Cone := MatCone r) N)))) ∧
    (∃ (Ob FunOb : Type) (Cone : Ob → Ob → Ob → Prop) (FunCone : FunOb → FunOb → FunOb → Prop)
      (apply : FunOb → Ob → Ob) (idFun : FunOb) (comp : FunOb → FunOb → FunOb),
      IsExactEndoSystem Cone FunCone apply idFun comp ∧
      (∀ x : K0 Ob Cone, x = k0Zero) ∧
      (k0Class (Cone := FunCone) idFun ≠ k0Zero))
    := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro A B _ _ dA dB f hA hB hf
    have dA0 : dA 0 = 0 := gen_map_zero dA hA
    have dB0 : dB 0 = 0 := gen_map_zero dB hB
    have f0 : f 0 = 0 := gen_map_zero f hf
    constructor
    · intro h
      refine ⟨fun a => ?_, fun b => ?_, fun a => ?_⟩
      · exact congrArg Prod.fst (h (a, 0))
      · have h1 : f (dA 0) + dB (f 0 + dB b) = 0 := congrArg Prod.snd (h (0, b))
        rw [dA0, f0, zero_add, zero_add] at h1
        exact h1
      · have h1 : f (dA a) + dB (f a + dB 0) = 0 := congrArg Prod.snd (h (a, 0))
        rw [dB0, add_zero] at h1
        exact h1
    · rintro ⟨h1, h2, h3⟩ p
      show (dA (dA p.1), f (dA p.1) + dB (f p.1 + dB p.2)) = ((0 : A), (0 : B))
      rw [h1, hB, h2, add_zero, h3]
  · intro A _ dA hA p δ
    constructor
    · show -dA p.2 + (p.1 + dA p.2) = p.1
      abel
    · show p.2 + dA 0 + 0 = p.2
      rw [gen_map_zero dA hA, add_zero, add_zero]
  · intro Ob Cone
    refine ⟨k0_add_assoc, k0_add_comm, fun x => ⟨k0_zero_add x, k0_neg_add x⟩, cone_rel Cone,
      shift_rel Cone, ?_⟩
    intro G _ φ hφ
    refine ⟨lift_class φ hφ, lift_add φ hφ, ?_⟩
    intro ψ hc hadd hneg h0 u
    obtain ⟨l, rfl⟩ := Quot.exists_rep u
    exact (psi_eval ψ hadd hneg h0 l).trans (congrArg (fun f => evalFree f l) (funext hc))
  · intro Ob FunOb Cone FunCone apply idFun comp hE
    obtain ⟨hA, hF, hid, hcomp, hL, hR⟩ := hE
    have hL' : ∀ F1 F2 F3, FunCone F1 F2 F3 →
        ∀ G, FunCone (comp F1 G) (comp F2 G) (comp F3 G) :=
      fun F1 F2 F3 h G => hL F1 F2 F3 G h
    have a1 := lift2_add_left FunCone Cone Cone apply hA hF
    have a2 := lift2_add_right FunCone Cone Cone apply hA hF
    have ac := lift2_cc FunCone Cone Cone apply hA hF
    have c1 := lift2_add_left FunCone FunCone FunCone comp hR hL'
    have c2 := lift2_add_right FunCone FunCone FunCone comp hR hL'
    have cc := lift2_cc FunCone FunCone FunCone comp hR hL'
    have hidact : ∀ x, lift2 FunCone Cone Cone apply hA hF (k0Class idFun) x = x := by
      refine k0_ext (fun x => lift2 FunCone Cone Cone apply hA hF (k0Class idFun) x)
        (fun x => x) (fun x y => a2 _ x y) (fun _ _ => rfl) (fun X => ?_)
      show lift2 FunCone Cone Cone apply hA hF (k0Class idFun) (k0Class X) = k0Class X
      rw [ac, hid]
    refine ⟨lift2 FunCone Cone Cone apply hA hF, lift2 FunCone FunCone FunCone comp hR hL',
      ac, cc, a2, a1, hidact,
      fun α β x => act_assoc apply comp (lift2 FunCone Cone Cone apply hA hF)
        (lift2 FunCone FunCone FunCone comp hR hL') a1 a2 c1 c2 ac cc hcomp α β x, ?_,
      fun x hx n hn => tors_lemma (lift2 FunCone Cone Cone apply hA hF) a1 (fun _ => rfl)
        (k0Class idFun) hidact x hx n hn⟩
    intro shiftFun Z hZ hs
    refine k0_ext (fun x => lift2 FunCone Cone Cone apply hA hF (k0Class shiftFun) x) k0Neg
      (fun x y => a2 _ x y) (fun x y => neg_add x y) (fun X => ?_)
    show lift2 FunCone Cone Cone apply hA hF (k0Class shiftFun) (k0Class X) =
      k0Neg (k0Class X)
    rw [ac]
    exact shift_rel Cone (apply shiftFun) Z hZ hs X
  · intro r
    refine ⟨mat_exact r, ?_⟩
    obtain ⟨tv, fv, h1, h2, h3⟩ := free_iso (M := Fin r → ℕ) (κ := Fin r) (VecCone r)
      (vec_cone_iff r) (fun k i => if k = i then 1 else 0) (fun m k => m k)
      (fun _ _ _ => rfl) (vec_rep r) (fun _ _ => rfl)
    obtain ⟨tm, fm, g1, g2, g3⟩ := free_iso (M := Fin r → Fin r → ℕ) (κ := Fin r × Fin r)
      (MatCone r) (mat_cone_iff r) (fun p i j => if p = (i, j) then 1 else 0)
      (fun m p => m p.1 p.2) (fun _ _ _ => rfl) (mat_rep r) (fun _ _ => rfl)
    have h3' : ∀ (m : Fin r → ℕ) (k : Fin r), tv (k0Class m) k = ((m k : ℕ) : ℤ) := h3
    have g3' : ∀ (m : Fin r → Fin r → ℕ) (i j : Fin r),
        tm (k0Class m) (i, j) = ((m i j : ℕ) : ℤ) := fun m i j => g3 m (i, j)
    refine ⟨tv, fv, fun α i j => tm α (i, j), fun N => fm (fun p => N p.1 p.2), h1, h2,
      fun α => g1 α, ?_, ?_, ?_⟩
    · intro N
      funext i j
      exact congrFun (g2 (fun p => N p.1 p.2)) (i, j)
    · intro M v
      funext i
      rw [h3']
      show ((matApply r M v i : ℕ) : ℤ) =
        sumFinInt r (fun j => tm (k0Class M) (i, j) * tv (k0Class v) j)
      rw [matApply_eq, sumFinInt_eq, Nat.cast_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [g3', h3', Nat.cast_mul]
    · intro M N
      funext i j
      show tm (k0Class (matComp r M N)) (i, j) =
        sumFinInt r (fun l => tm (k0Class M) (i, l) * tm (k0Class N) (l, j))
      rw [g3', sumFinInt_eq, matComp_eq, Nat.cast_sum]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [g3', g3', Nat.cast_mul]
  · exact ⟨Unit, Unit, fun _ _ _ => True, fun _ _ _ => False, fun _ x => x, (), fun _ _ => (),
      unit_exact, unit_trivial, unit_nontrivial⟩

end OMA.MO275245

theorem OMA.solution : type_of% @OMA.S_mo_275245.main := by
  exact OMA.MO275245.main'
