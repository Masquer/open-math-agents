import OMAStatements.S_mo_282027
import Mathlib

namespace OMA.MO282027

open OMA.S_mo_282027

open OMA.S_mo_282027

abbrev cr (K : CharZeroDomain) : CommRing K.carrier :=
  @CommRing.ofMinimalAxioms K.carrier ⟨K.add⟩ ⟨K.mul⟩ ⟨K.neg⟩ ⟨K.zero⟩ ⟨K.one⟩
    K.add_assoc K.zero_add K.add_left_neg K.mul_assoc K.mul_comm K.one_mul K.left_distrib

theorem g_zero_mul (R : Type) [CommRing R] (a : R) : 0 * a = 0 := by ring

theorem g_mul_zero (R : Type) [CommRing R] (a : R) : a * 0 = 0 := by ring

theorem g_add_neg (R : Type) [CommRing R] (a : R) : a + -a = 0 := by ring

theorem g_eq_of_add_neg (R : Type) [CommRing R] (a b : R) (h : a + -b = 0) : a = b := by
  linear_combination h

theorem g_sq1 (R : Type) [CommRing R] (a r : R) :
    (0 + 1 * a) * (0 + 1 * a) + -(r * r) = a * a + -(r * r) := by ring

theorem g_sq2 (R : Type) [CommRing R] (a r : R) :
    (0 + -1 * a) * (0 + -1 * a) + -(r * r) = a * a + -(r * r) := by ring

theorem g_fact (R : Type) [CommRing R] (a b r : R)
    (h : a * a + -(r * r) = b * b + -(r * r)) : (a + -b) * (a + b) = 0 := by
  linear_combination h

theorem g_neg (R : Type) [CommRing R] (a b : R) (h : a + b = 0) : 0 + -1 * a = b := by
  linear_combination (-1 : R) * h

theorem g_sum (R : Type) [CommRing R] (S : {m : Nat} → (Fin m → R) → R)
    (h0 : ∀ f : Fin 0 → R, S f = 0)
    (hs : ∀ (m : Nat) (f : Fin (m + 1) → R), S f = S (fun i => f i.castSucc) + f (Fin.last m)) :
    ∀ (n : Nat) (f : Fin n → R), S f = ∑ i, f i := by
  intro n
  induction n with
  | zero =>
    intro f
    rw [h0, Finset.univ_eq_empty, Finset.sum_empty]
  | succ m ih =>
    intro f
    rw [hs, ih, Fin.sum_univ_castSucc]

theorem g_sum_reindex (R : Type) [CommRing R] (S : {m : Nat} → (Fin m → R) → R)
    (h0 : ∀ f : Fin 0 → R, S f = 0)
    (hs : ∀ (m : Nat) (f : Fin (m + 1) → R), S f = S (fun i => f i.castSucc) + f (Fin.last m))
    (n : Nat) (e : Fin n ≃ Fin n) (f : Fin n → R) : S (fun i => f (e i)) = S f := by
  rw [g_sum R S h0 hs n (fun i => f (e i)), g_sum R S h0 hs n f]
  exact Equiv.sum_comp e f

theorem g_prod (R : Type) [CommRing R] (S : {m : Nat} → (Fin m → R) → R)
    (h0 : ∀ f : Fin 0 → R, S f = 1)
    (hs : ∀ (m : Nat) (f : Fin (m + 1) → R), S f = S (fun i => f i.castSucc) * f (Fin.last m)) :
    ∀ (n : Nat) (f : Fin n → R), S f = ∏ i, f i := by
  intro n
  induction n with
  | zero =>
    intro f
    rw [h0, Finset.univ_eq_empty, Finset.prod_empty]
  | succ m ih =>
    intro f
    rw [hs, ih, Fin.prod_univ_castSucc]

theorem g_prod_reindex (R : Type) [CommRing R] (S : {m : Nat} → (Fin m → R) → R)
    (h0 : ∀ f : Fin 0 → R, S f = 1)
    (hs : ∀ (m : Nat) (f : Fin (m + 1) → R), S f = S (fun i => f i.castSucc) * f (Fin.last m))
    (n : Nat) (e : Fin n ≃ Fin n) (f : Fin n → R) : S (fun i => f (e i)) = S f := by
  rw [g_prod R S h0 hs n (fun i => f (e i)), g_prod R S h0 hs n f]
  exact Equiv.prod_comp e f

theorem K_zero_mul (K : CharZeroDomain) (a : K.carrier) : K.mul K.zero a = K.zero :=
  @g_zero_mul K.carrier (cr K) a

theorem K_mul_zero (K : CharZeroDomain) (a : K.carrier) : K.mul a K.zero = K.zero :=
  @g_mul_zero K.carrier (cr K) a

theorem K_add_neg (K : CharZeroDomain) (a : K.carrier) : K.add a (K.neg a) = K.zero :=
  @g_add_neg K.carrier (cr K) a

theorem K_eq_of_add_neg (K : CharZeroDomain) (a b : K.carrier)
    (h : K.add a (K.neg b) = K.zero) : a = b :=
  @g_eq_of_add_neg K.carrier (cr K) a b h

def finProd (K : CharZeroDomain) : {n : Nat} → (Fin n → K.carrier) → K.carrier
  | 0, _ => K.one
  | _ + 1, f => K.mul (finProd K (fun i => f i.castSucc)) (f (Fin.last _))

def finPolyProd (K : CharZeroDomain) {d : Nat} :
    {n : Nat} → (Fin n → PolyExpr K d) → PolyExpr K d
  | 0, _ => .const K.one
  | _ + 1, f => .mul (finPolyProd K (fun i => f i.castSucc)) (f (Fin.last _))

theorem sum_reindex (K : CharZeroDomain) {n : Nat} (e : Fin n ≃ Fin n) (f : Fin n → K.carrier) :
    finSum K (fun i => f (e i)) = finSum K f :=
  @g_sum_reindex K.carrier (cr K) (@finSum K) (fun _ => rfl) (fun _ _ => rfl) n e f

theorem prod_reindex (K : CharZeroDomain) {n : Nat} (e : Fin n ≃ Fin n) (f : Fin n → K.carrier) :
    finProd K (fun i => f (e i)) = finProd K f :=
  @g_prod_reindex K.carrier (cr K) (@finProd K) (fun _ => rfl) (fun _ _ => rfl) n e f

theorem eval_finPolySum (K : CharZeroDomain) {d : Nat} (x : Fin d → K.carrier) :
    ∀ (n : Nat) (f : Fin n → PolyExpr K d),
      evalPoly K (finPolySum K f) x = finSum K (fun i => evalPoly K (f i) x)
  | 0, _ => rfl
  | n + 1, f => by
    show K.add (evalPoly K (finPolySum K (fun i => f i.castSucc)) x)
        (evalPoly K (f (Fin.last n)) x) =
      K.add (finSum K (fun i => evalPoly K (f i.castSucc) x)) (evalPoly K (f (Fin.last n)) x)
    rw [eval_finPolySum K x n (fun i => f i.castSucc)]

theorem eval_finPolyProd (K : CharZeroDomain) {d : Nat} (x : Fin d → K.carrier) :
    ∀ (n : Nat) (f : Fin n → PolyExpr K d),
      evalPoly K (finPolyProd K f) x = finProd K (fun i => evalPoly K (f i) x)
  | 0, _ => rfl
  | n + 1, f => by
    show K.mul (evalPoly K (finPolyProd K (fun i => f i.castSucc)) x)
        (evalPoly K (f (Fin.last n)) x) =
      K.mul (finProd K (fun i => evalPoly K (f i.castSucc) x)) (evalPoly K (f (Fin.last n)) x)
    rw [eval_finPolyProd K x n (fun i => f i.castSucc)]

theorem eval_pullback (K : CharZeroDomain) {d : Nat} (M : Fin d → Fin d → K.carrier)
    (x : Fin d → K.carrier) :
    ∀ p : PolyExpr K d, evalPoly K (polyPullback K M p) x = evalPoly K p (linAct K M x)
  | .const _ => rfl
  | .coord i =>
    eval_finPolySum K x d (fun j => PolyExpr.mul (PolyExpr.const (M i j)) (PolyExpr.coord j))
  | .add p q => by
    show K.add (evalPoly K (polyPullback K M p) x) (evalPoly K (polyPullback K M q) x) =
      K.add (evalPoly K p (linAct K M x)) (evalPoly K q (linAct K M x))
    rw [eval_pullback K M x p, eval_pullback K M x q]
  | .neg p => by
    show K.neg (evalPoly K (polyPullback K M p) x) = K.neg (evalPoly K p (linAct K M x))
    rw [eval_pullback K M x p]
  | .mul p q => by
    show K.mul (evalPoly K (polyPullback K M p) x) (evalPoly K (polyPullback K M q) x) =
      K.mul (evalPoly K p (linAct K M x)) (evalPoly K q (linAct K M x))
    rw [eval_pullback K M x p, eval_pullback K M x q]

def mulRightEquiv {K : CharZeroDomain} {d : Nat} (A : FinWeylAction K d) (w : Fin A.order) :
    Fin A.order ≃ Fin A.order where
  toFun := fun v => A.mul v w
  invFun := fun v => A.mul v (A.inv w)
  left_inv := fun v => by
    show A.mul (A.mul v w) (A.inv w) = v
    rw [A.mul_assoc, A.mul_inv, A.mul_one]
  right_inv := fun v => by
    show A.mul (A.mul v (A.inv w)) w = v
    rw [A.mul_assoc, A.inv_mul, A.mul_one]

theorem act_comp {K : CharZeroDomain} {d : Nat} (A : FinWeylAction K d) (v w : Fin A.order)
    (x : Fin d → K.carrier) : weylAct A v (weylAct A w x) = weylAct A (A.mul v w) x :=
  (A.act_mul v w x).symm

theorem pull_shift (K : CharZeroDomain) (d : Nat) (A : FinWeylAction K d) (p : PolyExpr K d)
    (w : Fin A.order) (x : Fin d → K.carrier) (v : Fin A.order) :
    evalPoly K (polyPullback K (A.mat v) p) (weylAct A w x) =
      evalPoly K (polyPullback K (A.mat (A.mul v w)) p) x := by
  have e1 := eval_pullback K (A.mat v) (weylAct A w x) p
  have e2 := eval_pullback K (A.mat (A.mul v w)) x p
  exact e1.trans ((congrArg (evalPoly K p) (act_comp A v w x)).trans e2.symm)

theorem part1 (K : CharZeroDomain) (d : Nat) (A : FinWeylAction K d) (p : PolyExpr K d) :
    IsWeylInvariant A (reynoldsPoly A p) := by
  intro w x
  have e1 := eval_finPolySum K (weylAct A w x) A.order (fun v => polyPullback K (A.mat v) p)
  have e2 := eval_finPolySum K x A.order (fun v => polyPullback K (A.mat v) p)
  have e3 : finSum K (fun v : Fin A.order =>
        evalPoly K (polyPullback K (A.mat v) p) (weylAct A w x)) =
      finSum K (fun v : Fin A.order => evalPoly K (polyPullback K (A.mat (A.mul v w)) p) x) :=
    congrArg (fun g : Fin A.order → K.carrier => finSum K g) (funext (pull_shift K d A p w x))
  have e4 := sum_reindex K (mulRightEquiv A w)
    (fun u : Fin A.order => evalPoly K (polyPullback K (A.mat u) p) x)
  exact e1.trans (e3.trans (e4.trans e2.symm))

theorem prodInv (K : CharZeroDomain) (d : Nat) (A : FinWeylAction K d) (F : PolyExpr K d) :
    IsWeylInvariant A (finPolyProd K (fun v : Fin A.order => polyPullback K (A.mat v) F)) := by
  intro w x
  have e1 := eval_finPolyProd K (weylAct A w x) A.order (fun v => polyPullback K (A.mat v) F)
  have e2 := eval_finPolyProd K x A.order (fun v => polyPullback K (A.mat v) F)
  have e3 : finProd K (fun v : Fin A.order =>
        evalPoly K (polyPullback K (A.mat v) F) (weylAct A w x)) =
      finProd K (fun v : Fin A.order => evalPoly K (polyPullback K (A.mat (A.mul v w)) F) x) :=
    congrArg (fun g : Fin A.order → K.carrier => finProd K g) (funext (pull_shift K d A F w x))
  have e4 := prod_reindex K (mulRightEquiv A w)
    (fun u : Fin A.order => evalPoly K (polyPullback K (A.mat u) F) x)
  exact e1.trans (e3.trans (e4.trans e2.symm))

theorem finProd_ne_zero (K : CharZeroDomain) :
    ∀ (n : Nat) (f : Fin n → K.carrier), (∀ i, f i ≠ K.zero) → finProd K f ≠ K.zero
  | 0, _, _ => K.one_ne_zero
  | n + 1, f, h => by
    intro h0
    have h0' : K.mul (finProd K (fun i => f i.castSucc)) (f (Fin.last n)) = K.zero := h0
    rcases K.mul_eq_zero _ _ h0' with h1 | h1
    · exact finProd_ne_zero K n (fun i => f i.castSucc) (fun i => h i.castSucc) h1
    · exact h (Fin.last n) h1

theorem finProd_eq_zero (K : CharZeroDomain) :
    ∀ (n : Nat) (f : Fin n → K.carrier) (i : Fin n), f i = K.zero → finProd K f = K.zero
  | 0, _, i, _ => i.elim0
  | n + 1, f, i, h => by
    show K.mul (finProd K (fun j => f j.castSucc)) (f (Fin.last n)) = K.zero
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, hj⟩ | hj
    · rw [hj] at h
      rw [finProd_eq_zero K n (fun j => f j.castSucc) j h]
      exact K_zero_mul K _
    · rw [hj] at h
      rw [h]
      exact K_mul_zero K _

theorem lin_sep (K : CharZeroDomain) {d : Nat} (a b : Fin d → K.carrier) (hab : a ≠ b) :
    ∃ L : PolyExpr K d, evalPoly K L a = K.zero ∧ evalPoly K L b ≠ K.zero := by
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := by
    by_contra hcon
    exact hab (funext fun i => Classical.byContradiction fun h => hcon ⟨i, h⟩)
  refine ⟨PolyExpr.add (PolyExpr.coord i) (PolyExpr.neg (PolyExpr.const (a i))),
    K_add_neg K (a i), fun h => ?_⟩
  exact hi (K_eq_of_add_neg K (b i) (a i) h).symm

theorem van_list (K : CharZeroDomain) {d : Nat} (z : Fin d → K.carrier) :
    ∀ (zs : List (Fin d → K.carrier)), (∀ a ∈ zs, a ≠ z) →
      ∃ B : PolyExpr K d, (∀ a ∈ zs, evalPoly K B a = K.zero) ∧ evalPoly K B z ≠ K.zero
  | [], _ => ⟨PolyExpr.const K.one, (fun _ ha => nomatch ha), K.one_ne_zero⟩
  | a :: zs, h => by
    obtain ⟨B, hB1, hB2⟩ := van_list K z zs (fun a' ha' => h a' (List.mem_cons_of_mem a ha'))
    obtain ⟨Lp, hL1, hL2⟩ := lin_sep K a z (h a (by simp))
    refine ⟨PolyExpr.mul B Lp, fun a' ha' => ?_, fun h0 => ?_⟩
    · show K.mul (evalPoly K B a') (evalPoly K Lp a') = K.zero
      rcases List.mem_cons.mp ha' with he | hmem
      · rw [he, hL1]
        exact K_mul_zero K _
      · rw [hB1 a' hmem]
        exact K_zero_mul K _
    · have h0' : K.mul (evalPoly K B z) (evalPoly K Lp z) = K.zero := h0
      rcases K.mul_eq_zero _ _ h0' with h1 | h1
      · exact hB2 h1
      · exact hL2 h1

theorem sep_list (K : CharZeroDomain) {d : Nat} (x : Fin d → K.carrier) :
    ∀ (zs : List (Fin d → K.carrier)), (∀ a ∈ zs, a ≠ x) →
      ∃ F : PolyExpr K d, evalPoly K F x = K.zero ∧ ∀ a ∈ zs, evalPoly K F a ≠ K.zero
  | [], _ => ⟨PolyExpr.const K.zero, rfl, fun _ ha => nomatch ha⟩
  | z :: zs, h => by
    obtain ⟨F, hF1, hF2⟩ := sep_list K x zs (fun a ha => h a (List.mem_cons_of_mem z ha))
    by_cases hz : evalPoly K F z = K.zero
    · have hne : ∀ a ∈ zs, a ≠ z := fun a ha e => hF2 a ha (by rw [e]; exact hz)
      obtain ⟨B, hB1, hB2⟩ := van_list K z zs hne
      obtain ⟨Lp, hL1, hL2⟩ := lin_sep K x z (fun e => h z (by simp) e.symm)
      refine ⟨PolyExpr.add F (PolyExpr.mul Lp B), ?_, fun a ha => ?_⟩
      · show K.add (evalPoly K F x) (K.mul (evalPoly K Lp x) (evalPoly K B x)) = K.zero
        rw [hF1, hL1, K_zero_mul, K.add_zero]
      · show K.add (evalPoly K F a) (K.mul (evalPoly K Lp a) (evalPoly K B a)) ≠ K.zero
        rcases List.mem_cons.mp ha with he | hmem
        · rw [he, hz, K.zero_add]
          intro h0
          rcases K.mul_eq_zero _ _ h0 with h1 | h1
          · exact hL2 h1
          · exact hB2 h1
        · rw [hB1 a hmem, K_mul_zero, K.add_zero]
          exact hF2 a hmem
    · refine ⟨F, hF1, fun a ha => ?_⟩
      rcases List.mem_cons.mp ha with he | hmem
      · rw [he]
        exact hz
      · exact hF2 a hmem

theorem orbit_sep (K : CharZeroDomain) (d : Nat) (A : FinWeylAction K d)
    (x y : Fin d → K.carrier)
    (h : ∀ p : PolyExpr K d, IsWeylInvariant A p → evalPoly K p x = evalPoly K p y) :
    WeylOrbitRel A x y := by
  by_contra hno
  have hne : ∀ v : Fin A.order, weylAct A v y ≠ x := by
    intro v hv
    apply hno
    refine ⟨A.inv v, ?_⟩
    rw [← hv, act_comp, A.inv_mul]
    exact A.act_one y
  obtain ⟨F, hF1, hF2⟩ := sep_list K x (List.ofFn (fun v : Fin A.order => weylAct A v y))
    (fun a ha => by
      obtain ⟨v, hv⟩ := List.mem_ofFn.mp ha
      rw [← hv]
      exact hne v)
  have hF2' : ∀ v : Fin A.order, evalPoly K F (weylAct A v y) ≠ K.zero :=
    fun v => hF2 _ (List.mem_ofFn.mpr ⟨v, rfl⟩)
  have e := h _ (prodInv K d A F)
  have ex : evalPoly K (finPolyProd K (fun v : Fin A.order => polyPullback K (A.mat v) F)) x =
      K.zero := by
    refine (eval_finPolyProd K x A.order (fun v => polyPullback K (A.mat v) F)).trans ?_
    refine finProd_eq_zero K A.order _ A.one ?_
    show evalPoly K (polyPullback K (A.mat A.one) F) x = K.zero
    rw [eval_pullback, A.act_one]
    exact hF1
  have ey : evalPoly K (finPolyProd K (fun v : Fin A.order => polyPullback K (A.mat v) F)) y ≠
      K.zero := by
    intro h0
    have h1 := (eval_finPolyProd K y A.order (fun v => polyPullback K (A.mat v) F)).symm.trans h0
    refine finProd_ne_zero K A.order _ (fun v => ?_) h1
    show evalPoly K (polyPullback K (A.mat v) F) y ≠ K.zero
    rw [eval_pullback]
    exact hF2' v
  exact ey (e.symm.trans ex)

theorem part2 (K : CharZeroDomain) (d : Nat) (A : FinWeylAction K d) (x y : Fin d → K.carrier) :
    (∀ p : PolyExpr K d, IsWeylInvariant A p → evalPoly K p x = evalPoly K p y) ↔
      WeylOrbitRel A x y := by
  constructor
  · exact orbit_sep K d A x y
  · intro h p hp
    obtain ⟨w, hw⟩ := h
    rw [← hw]
    exact (hp w x).symm

theorem part3 (K : CharZeroDomain) (d : Nat) (A : FinWeylAction K d)
    (S : SphericalSystem K d A) :
    (∃ e : WeylQuot A → S.SphDual,
      IsBijective e ∧ ∀ x : Fin d → K.carrier, e (Quot.mk (WeylOrbitRel A) x) = S.sphRep x) ∧
    (∀ x y : Fin d → K.carrier, S.sphRep x = S.sphRep y ↔ WeylOrbitRel A x y) := by
  have key : ∀ x y : Fin d → K.carrier, S.sphRep x = S.sphRep y ↔ WeylOrbitRel A x y := by
    intro x y
    constructor
    · intro h
      apply orbit_sep K d A x y
      intro p hp
      obtain ⟨δ, hδ⟩ := S.hcImg_surj p hp
      have e1 := S.hcChar_sphRep x δ
      have e2 := S.hcChar_sphRep y δ
      rw [h] at e1
      exact (hδ x).symm.trans (e1.symm.trans (e2.trans (hδ y)))
    · intro h
      obtain ⟨w, hw⟩ := h
      apply S.hcChar_inj
      funext δ
      rw [S.hcChar_sphRep, S.hcChar_sphRep, ← hw]
      exact (S.hcImg_inv δ w x).symm
  have hresp : ∀ a b : Fin d → K.carrier, WeylOrbitRel A a b → S.sphRep a = S.sphRep b :=
    fun a b hab => (key a b).mpr hab
  have hinj : ∀ a b : WeylQuot A,
      Quot.lift S.sphRep hresp a = Quot.lift S.sphRep hresp b → a = b := by
    intro a b
    obtain ⟨x, hx⟩ := Quot.exists_rep a
    obtain ⟨y, hy⟩ := Quot.exists_rep b
    rw [← hx, ← hy]
    intro h
    exact Quot.sound ((key x y).mp h)
  have hsurj : ∀ π : S.SphDual, ∃ a : WeylQuot A, Quot.lift S.sphRep hresp a = π := by
    intro π
    obtain ⟨x, hx⟩ := S.subrep_surj π
    refine ⟨Quot.mk _ x, ?_⟩
    show S.sphRep x = π
    apply S.hcChar_inj
    funext δ
    rw [S.hcChar_sphRep, hx]
  exact ⟨⟨Quot.lift S.sphRep hresp, And.intro hinj hsurj, fun _ => rfl⟩, key⟩

theorem part4_inv (K : CharZeroDomain) (ρ : K.carrier) :
    IsWeylInvariant (sl2WeylAction K) (sl2CasimirPoly K ρ) := by
  have key : ∀ (w : Fin 2) (x : Fin 1 → K.carrier),
      evalPoly K (sl2CasimirPoly K ρ) (weylAct (sl2WeylAction K) w x) =
        evalPoly K (sl2CasimirPoly K ρ) x := by
    intro w x
    match w with
    | ⟨0, _⟩ =>
      show K.add (K.mul (K.add K.zero (K.mul K.one (x ⟨0, Nat.zero_lt_succ 0⟩)))
          (K.add K.zero (K.mul K.one (x ⟨0, Nat.zero_lt_succ 0⟩)))) (K.neg (K.mul ρ ρ)) =
        K.add (K.mul (x ⟨0, Nat.zero_lt_succ 0⟩) (x ⟨0, Nat.zero_lt_succ 0⟩))
          (K.neg (K.mul ρ ρ))
      exact @g_sq1 K.carrier (cr K) (x ⟨0, Nat.zero_lt_succ 0⟩) ρ
    | ⟨1, _⟩ =>
      show K.add (K.mul (K.add K.zero (K.mul (K.neg K.one) (x ⟨0, Nat.zero_lt_succ 0⟩)))
          (K.add K.zero (K.mul (K.neg K.one) (x ⟨0, Nat.zero_lt_succ 0⟩))))
          (K.neg (K.mul ρ ρ)) =
        K.add (K.mul (x ⟨0, Nat.zero_lt_succ 0⟩) (x ⟨0, Nat.zero_lt_succ 0⟩))
          (K.neg (K.mul ρ ρ))
      exact @g_sq2 K.carrier (cr K) (x ⟨0, Nat.zero_lt_succ 0⟩) ρ
  exact fun w x => key w x

theorem part4_iff (K : CharZeroDomain) (ρ : K.carrier) (x y : Fin 1 → K.carrier) :
    evalPoly K (sl2CasimirPoly K ρ) x = evalPoly K (sl2CasimirPoly K ρ) y ↔
      WeylOrbitRel (sl2WeylAction K) x y := by
  constructor
  · intro h
    have h' : K.add (K.mul (x ⟨0, Nat.zero_lt_succ 0⟩) (x ⟨0, Nat.zero_lt_succ 0⟩))
          (K.neg (K.mul ρ ρ)) =
        K.add (K.mul (y ⟨0, Nat.zero_lt_succ 0⟩) (y ⟨0, Nat.zero_lt_succ 0⟩))
          (K.neg (K.mul ρ ρ)) := h
    have hf : K.mul (K.add (x ⟨0, Nat.zero_lt_succ 0⟩) (K.neg (y ⟨0, Nat.zero_lt_succ 0⟩)))
        (K.add (x ⟨0, Nat.zero_lt_succ 0⟩) (y ⟨0, Nat.zero_lt_succ 0⟩)) = K.zero :=
      @g_fact K.carrier (cr K) (x ⟨0, Nat.zero_lt_succ 0⟩) (y ⟨0, Nat.zero_lt_succ 0⟩) ρ h'
    show ∃ w : Fin 2, weylAct (sl2WeylAction K) w x = y
    rcases K.mul_eq_zero _ _ hf with h1 | h1
    · have e : x ⟨0, Nat.zero_lt_succ 0⟩ = y ⟨0, Nat.zero_lt_succ 0⟩ :=
        K_eq_of_add_neg K _ _ h1
      refine ⟨⟨0, Nat.zero_lt_succ 1⟩, ?_⟩
      funext i
      match i with
      | ⟨0, _⟩ =>
        show K.add K.zero (K.mul K.one (x ⟨0, Nat.zero_lt_succ 0⟩)) =
          y ⟨0, Nat.zero_lt_succ 0⟩
        rw [K.zero_add, K.one_mul]
        exact e
    · refine ⟨⟨1, Nat.lt_succ_self 1⟩, ?_⟩
      funext i
      match i with
      | ⟨0, _⟩ =>
        show K.add K.zero (K.mul (K.neg K.one) (x ⟨0, Nat.zero_lt_succ 0⟩)) =
          y ⟨0, Nat.zero_lt_succ 0⟩
        exact @g_neg K.carrier (cr K) (x ⟨0, Nat.zero_lt_succ 0⟩) (y ⟨0, Nat.zero_lt_succ 0⟩) h1
  · intro h
    obtain ⟨w, hw⟩ := h
    rw [← hw]
    exact (part4_inv K ρ w x).symm

theorem main' : 
    (∀ (K : CharZeroDomain) (d : Nat) (A : FinWeylAction K d) (p : PolyExpr K d),
      IsWeylInvariant A (reynoldsPoly A p)) ∧
    (∀ (K : CharZeroDomain) (d : Nat) (A : FinWeylAction K d) (x y : Fin d → K.carrier),
      (∀ p : PolyExpr K d, IsWeylInvariant A p → evalPoly K p x = evalPoly K p y) ↔
        WeylOrbitRel A x y) ∧
    (∀ (K : CharZeroDomain) (d : Nat) (A : FinWeylAction K d) (S : SphericalSystem K d A),
      (∃ e : WeylQuot A → S.SphDual,
        IsBijective e ∧ ∀ x : Fin d → K.carrier, e (Quot.mk (WeylOrbitRel A) x) = S.sphRep x) ∧
      (∀ x y : Fin d → K.carrier, S.sphRep x = S.sphRep y ↔ WeylOrbitRel A x y)) ∧
    (∀ (K : CharZeroDomain) (ρ : K.carrier),
      IsWeylInvariant (sl2WeylAction K) (sl2CasimirPoly K ρ) ∧
      (∀ x y : Fin 1 → K.carrier,
        evalPoly K (sl2CasimirPoly K ρ) x = evalPoly K (sl2CasimirPoly K ρ) y ↔
          WeylOrbitRel (sl2WeylAction K) x y))
    := by
  exact ⟨part1, part2, part3, fun K ρ => ⟨part4_inv K ρ, part4_iff K ρ⟩⟩

end OMA.MO282027

theorem OMA.solution : type_of% @OMA.S_mo_282027.main := by
  exact OMA.MO282027.main'
