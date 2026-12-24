import OMAStatements.S_mo_481078
import Mathlib

namespace OMA.MO481078

open OMA.S_mo_481078

open OMA.S_mo_481078

instance instCG (G : MultGrp) : CommGroup G.carrier where
  mul := G.mul
  mul_assoc := G.mul_assoc
  one := G.one
  one_mul := G.one_mul
  mul_one := fun a => (G.mul_comm a G.one).trans (G.one_mul a)
  npow := fun n x => G.mpow x n
  npow_zero := fun _ => rfl
  npow_succ := fun _ _ => rfl
  inv := G.inv
  inv_mul_cancel := fun a => (G.mul_comm (G.inv a) a).trans (G.mul_inv a)
  mul_comm := G.mul_comm

def zsm (A : AbGrp) : ℤ → A.carrier → A.carrier
  | Int.ofNat n, a => A.nsmul n a
  | Int.negSucc n, a => A.neg (A.nsmul (n + 1) a)

instance instACG (A : AbGrp) : AddCommGroup A.carrier where
  zsmul := zsm A
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl
  add := A.add
  add_assoc := A.add_assoc
  zero := A.zero
  zero_add := A.zero_add
  add_zero := fun a => (A.add_comm a A.zero).trans (A.zero_add a)
  nsmul := fun n a => A.nsmul n a
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  neg := A.neg
  neg_add_cancel := fun a => (A.add_comm (A.neg a) a).trans (A.add_neg a)
  add_comm := A.add_comm

theorem q_nsmul_right {G M L : Type} [CommGroup G] [AddCommGroup M] [AddCommGroup L]
    (q : M → L → G) (hr : ∀ m l1 l2, q m (l1 + l2) = q m l1 * q m l2) (h0r : ∀ m, q m 0 = 1)
    (m : M) (N : ℕ) (l : L) : q m (N • l) = q m l ^ N := by
  induction N with
  | zero =>
    rw [zero_nsmul, pow_zero]
    exact h0r m
  | succ k ih => rw [succ_nsmul, hr, ih, pow_succ]

theorem q_nsmul_left {G M L : Type} [CommGroup G] [AddCommGroup M] [AddCommGroup L]
    (q : M → L → G) (hl : ∀ m1 m2 l, q (m1 + m2) l = q m1 l * q m2 l) (h0l : ∀ l, q 0 l = 1)
    (m : M) (N : ℕ) (l : L) : q (N • m) l = q m l ^ N := by
  induction N with
  | zero =>
    rw [zero_nsmul, pow_zero]
    exact h0l l
  | succ k ih => rw [succ_nsmul, hl, ih, pow_succ]

theorem hom_nsmul {G A : Type} [CommGroup G] [AddCommGroup A] (S : A → G) (h0 : S 0 = 1)
    (h : ∀ x y, S (x + y) = S x * S y) (N : ℕ) (x : A) : S (N • x) = S x ^ N := by
  induction N with
  | zero =>
    rw [zero_nsmul, pow_zero]
    exact h0
  | succ k ih => rw [succ_nsmul, h, ih, pow_succ]

theorem pow_pow_succ {G : Type} [CommGroup G] (x : G) (ell k : ℕ) :
    x ^ ell ^ (k + 1) = (x ^ ell) ^ ell ^ k := by
  rw [pow_succ', pow_mul]

theorem core {G M L : Type} [CommGroup G] [AddCommGroup M] [AddCommGroup L] (q : M → L → G)
    (hl : ∀ m1 m2 l, q (m1 + m2) l = q m1 l * q m2 l)
    (hr : ∀ m l1 l2, q m (l1 + l2) = q m l1 * q m l2)
    (h0l : ∀ l, q 0 l = 1) (h0r : ∀ m, q m 0 = 1)
    (S : L → G) (hS0 : S 0 = 1) (hS : ∀ x y, S (x + y) = S x * S y)
    (T : M → G) (hT0 : T 0 = 1) (hT : ∀ x y, T (x + y) = T x * T y)
    (N : ℕ) (c : M) (lam : L)
    (hSN : ∀ l, S l ^ N = q c l) (hTN : ∀ m, T m ^ N = q m lam) (m0 : M) (l0 : L) :
    S (lam + N • l0) * q m0 (lam + N • l0) * (T (c + N • m0) * q (c + N • m0) l0)⁻¹ =
      S lam * (T c)⁻¹ := by
  have e1 : S (lam + N • l0) = S lam * q c l0 := by rw [hS, hom_nsmul S hS0 hS, hSN]
  have e2 : q m0 (lam + N • l0) = q m0 lam * q m0 l0 ^ N := by
    rw [hr, q_nsmul_right q hr h0r]
  have e3 : T (c + N • m0) = T c * q m0 lam := by rw [hT, hom_nsmul T hT0 hT, hTN]
  have e4 : q (c + N • m0) l0 = q c l0 * q m0 l0 ^ N := by
    rw [hl, q_nsmul_left q hl h0l]
  rw [e1, e2, e3, e4, ← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff_mul_eq_mul]
  ac_rfl

theorem shiftR {G M L : Type} [CommGroup G] [AddCommGroup M] [AddCommGroup L]
    (q : M → L → G) (hr : ∀ m l1 l2, q m (l1 + l2) = q m l1 * q m l2) (h0r : ∀ m, q m 0 = 1)
    (inj : ∀ l1 l2, (∀ m, q m l1 = q m l2) → l1 = l2)
    (X : M → G) (lam lam' l0 : L) (N : ℕ)
    (h : ∀ m, X m = q m lam * q m l0 ^ N) (h' : ∀ m, X m = q m lam') :
    lam' = lam + N • l0 := by
  apply inj
  intro m
  rw [← h' m, h m, hr, q_nsmul_right q hr h0r]

theorem shiftL {G M L : Type} [CommGroup G] [AddCommGroup M] [AddCommGroup L]
    (q : M → L → G) (hl : ∀ m1 m2 l, q (m1 + m2) l = q m1 l * q m2 l) (h0l : ∀ l, q 0 l = 1)
    (inj : ∀ m1 m2, (∀ l, q m1 l = q m2 l) → m1 = m2)
    (X : L → G) (c c' m0 : M) (N : ℕ)
    (h : ∀ l, X l = q c l * q m0 l ^ N) (h' : ∀ l, X l = q c' l) :
    c' = c + N • m0 := by
  apply inj
  intro l
  rw [← h' l, h l, hl, q_nsmul_left q hl h0l]

theorem tors_lam (D : UniformizationDatum) (n : ℕ) (r1 r2 : TorsionRep D n) (l0 : D.L.carrier)
    (h : ∀ m, r2.t.toFun m = r1.t.toFun m * D.q m l0) : r2.lam = r1.lam + n • l0 := by
  refine shiftR D.q D.q_add_right D.q_zero_right D.iota_inj (fun m => r2.t.toFun m ^ n)
    r1.lam r2.lam l0 n ?_ r2.pow_eq
  intro m
  have e : r1.t.toFun m ^ n = D.q m r1.lam := r1.pow_eq m
  show r2.t.toFun m ^ n = D.q m r1.lam * D.q m l0 ^ n
  rw [h m, mul_pow, e]

theorem dual_ch (D : UniformizationDatum) (n : ℕ) (u1 u2 : DualTorsionRep D n)
    (m0 : D.M.carrier) (h : ∀ l, u2.s.toFun l = u1.s.toFun l * D.q m0 l) :
    u2.ch = u1.ch + n • m0 := by
  refine shiftL D.q D.q_add_left D.q_zero_left D.iotaDual_inj (fun l => u2.s.toFun l ^ n)
    u1.ch u2.ch m0 n ?_ u2.pow_eq
  intro l
  have e : u1.s.toFun l ^ n = D.q u1.ch l := u1.pow_eq l
  show u2.s.toFun l ^ n = D.q u1.ch l * D.q m0 l ^ n
  rw [h l, mul_pow, e]

theorem weil_pow (D : UniformizationDatum) (n : ℕ) (u : DualTorsionRep D n)
    (r : TorsionRep D n) : weilRep D n u r ^ n = 1 := by
  have e1 : u.s.toFun r.lam ^ n = D.q u.ch r.lam := u.pow_eq r.lam
  have e2 : r.t.toFun u.ch ^ n = D.q u.ch r.lam := r.pow_eq u.ch
  show (u.s.toFun r.lam * (r.t.toFun u.ch)⁻¹) ^ n = 1
  rw [mul_pow, inv_pow, e1, e2, mul_inv_cancel]

theorem weil_wd (D : UniformizationDatum) (n : ℕ) (u1 u2 : DualTorsionRep D n)
    (r1 r2 : TorsionRep D n) (hu : DualTorsionEq D n u1 u2) (hr : TorsionEq D n r1 r2) :
    weilRep D n u1 r1 = weilRep D n u2 r2 := by
  obtain ⟨m0, hm0⟩ := hu
  obtain ⟨l0, hl0⟩ := hr
  have ec := dual_ch D n u1 u2 m0 hm0
  have el := tors_lam D n r1 r2 l0 hl0
  have key := core D.q D.q_add_left D.q_add_right D.q_zero_left D.q_zero_right
    u1.s.toFun u1.s.map_zero u1.s.map_add r1.t.toFun r1.t.map_zero r1.t.map_add n u1.ch r1.lam
    u1.pow_eq r1.pow_eq m0 l0
  have hm0' : ∀ l, u2.s.toFun l = u1.s.toFun l * D.q m0 l := hm0
  have hl0' : ∀ m, r2.t.toFun m = r1.t.toFun m * D.q m l0 := hl0
  show u1.s.toFun r1.lam * (r1.t.toFun u1.ch)⁻¹ = u2.s.toFun r2.lam * (r2.t.toFun u2.ch)⁻¹
  rw [hm0', hl0', ec, el]
  exact key.symm

theorem weil_mul_left (D : UniformizationDatum) (n : ℕ) (u1 u2 u3 : DualTorsionRep D n)
    (r : TorsionRep D n) (h : DualTorsionProd D n u1 u2 u3) :
    weilRep D n u3 r = weilRep D n u1 r * weilRep D n u2 r := by
  obtain ⟨h1, h2⟩ := h
  have e : r.t.toFun (u1.ch + u2.ch) = r.t.toFun u1.ch * r.t.toFun u2.ch := r.t.map_add _ _
  have h2' : u3.ch = u1.ch + u2.ch := h2
  have h1' : u3.s.toFun r.lam = u1.s.toFun r.lam * u2.s.toFun r.lam := h1 r.lam
  show u3.s.toFun r.lam * (r.t.toFun u3.ch)⁻¹ =
    u1.s.toFun r.lam * (r.t.toFun u1.ch)⁻¹ * (u2.s.toFun r.lam * (r.t.toFun u2.ch)⁻¹)
  rw [h1', h2', e, mul_inv, mul_mul_mul_comm]

theorem weil_mul_right (D : UniformizationDatum) (n : ℕ) (u : DualTorsionRep D n)
    (r1 r2 r3 : TorsionRep D n) (h : TorsionProd D n r1 r2 r3) :
    weilRep D n u r3 = weilRep D n u r1 * weilRep D n u r2 := by
  obtain ⟨h1, h2⟩ := h
  have e : u.s.toFun (r1.lam + r2.lam) = u.s.toFun r1.lam * u.s.toFun r2.lam :=
    u.s.map_add _ _
  have h2' : r3.lam = r1.lam + r2.lam := h2
  have h1' : r3.t.toFun u.ch = r1.t.toFun u.ch * r2.t.toFun u.ch := h1 u.ch
  show u.s.toFun r3.lam * (r3.t.toFun u.ch)⁻¹ =
    u.s.toFun r1.lam * (r1.t.toFun u.ch)⁻¹ * (u.s.toFun r2.lam * (r2.t.toFun u.ch)⁻¹)
  rw [h1', h2', e, mul_inv, mul_mul_mul_comm]

theorem weil_toric (D : UniformizationDatum) (n : ℕ) (s : TDualTors D n)
    (r : TorsionRep D n) :
    weilRep D n (inclTDual D n s) r = evalPairing D n s r.lam := by
  have e : r.t.toFun (0 : D.M.carrier) = 1 := r.t.map_zero
  show s.s.toFun r.lam * (r.t.toFun (0 : D.M.carrier))⁻¹ = s.s.toFun r.lam
  rw [e, inv_one, mul_one]

theorem eval_mod (D : UniformizationDatum) (n : ℕ) (s : TDualTors D n)
    (l1 l2 : D.L.carrier) (h : ModNEq D.L n l1 l2) :
    evalPairing D n s l1 = evalPairing D n s l2 := by
  obtain ⟨c, hc⟩ := h
  have hc' : l2 = l1 + n • c := hc
  have e : s.s.toFun c ^ n = 1 := s.is_tors c
  have e2 : s.s.toFun (l1 + n • c) = s.s.toFun l1 * s.s.toFun (n • c) := s.s.map_add _ _
  show s.s.toFun l1 = s.s.toFun l2
  rw [hc', e2, hom_nsmul s.s.toFun s.s.map_zero s.s.map_add, e, mul_one]

theorem weil_toric_toric (D : UniformizationDatum) (n : ℕ) (s : TDualTors D n)
    (t : TTors D n) : weilRep D n (inclTDual D n s) (inclT D n t) = D.G.one := by
  have e1 : s.s.toFun (0 : D.L.carrier) = 1 := s.s.map_zero
  have e2 : t.t.toFun (0 : D.M.carrier) = 1 := t.t.map_zero
  show s.s.toFun (0 : D.L.carrier) * (t.t.toFun (0 : D.M.carrier))⁻¹ = 1
  rw [e1, e2, inv_one, mul_one]

theorem weil_inclT (D : UniformizationDatum) (n : ℕ) (u : DualTorsionRep D n)
    (t : TTors D n) : weilRep D n u (inclT D n t) = D.G.inv (t.t.toFun u.ch) := by
  have e1 : u.s.toFun (0 : D.L.carrier) = 1 := u.s.map_zero
  show u.s.toFun (0 : D.L.carrier) * (t.t.toFun u.ch)⁻¹ = (t.t.toFun u.ch)⁻¹
  rw [e1, one_mul]

theorem mod_iff (D : UniformizationDatum) (n : ℕ) (r : TorsionRep D n) :
    ModNEq D.L n D.L.zero r.lam ↔ ∃ t : TTors D n, TorsionEq D n (inclT D n t) r := by
  constructor
  · rintro ⟨c, hc⟩
    have hc' : r.lam = 0 + n • c := hc
    rw [zero_add] at hc'
    have hq : ∀ m, D.q m c ^ n = D.q m r.lam := by
      intro m
      rw [hc', q_nsmul_right D.q D.q_add_right D.q_zero_right]
    refine ⟨⟨⟨fun m => r.t.toFun m * (D.q m c)⁻¹, ?_, ?_⟩, ?_⟩, c, ?_⟩
    · have e1 : r.t.toFun (0 : D.M.carrier) = 1 := r.t.map_zero
      have e2 : D.q (0 : D.M.carrier) c = 1 := D.q_zero_left c
      show r.t.toFun (0 : D.M.carrier) * (D.q (0 : D.M.carrier) c)⁻¹ = 1
      rw [e1, e2, inv_one, mul_one]
    · intro x y
      have e1 : r.t.toFun (x + y) = r.t.toFun x * r.t.toFun y := r.t.map_add x y
      have e2 : D.q (x + y) c = D.q x c * D.q y c := D.q_add_left x y c
      show r.t.toFun (x + y) * (D.q (x + y) c)⁻¹ =
        r.t.toFun x * (D.q x c)⁻¹ * (r.t.toFun y * (D.q y c)⁻¹)
      rw [e1, e2, mul_inv, mul_mul_mul_comm]
    · intro m
      have e1 : r.t.toFun m ^ n = D.q m r.lam := r.pow_eq m
      show (r.t.toFun m * (D.q m c)⁻¹) ^ n = 1
      rw [mul_pow, inv_pow, hq m, e1, mul_inv_cancel]
    · intro m
      show r.t.toFun m = r.t.toFun m * (D.q m c)⁻¹ * D.q m c
      rw [inv_mul_cancel_right]
  · rintro ⟨t, l0, hl0⟩
    refine ⟨l0, ?_⟩
    show r.lam = 0 + n • l0
    rw [zero_add]
    apply D.iota_inj
    intro m
    have e1 : r.t.toFun m ^ n = D.q m r.lam := r.pow_eq m
    have e2 : t.t.toFun m ^ n = 1 := t.is_tors m
    have e3 : r.t.toFun m = t.t.toFun m * D.q m l0 := hl0 m
    rw [← e1, e3, mul_pow, e2, one_mul, q_nsmul_right D.q D.q_add_right D.q_zero_right]

theorem sep_left (D : UniformizationDatum) (n : ℕ) (hroots : HasNRoots D n)
    (hsep : TorsionSeparates D n) (u : DualTorsionRep D n)
    (h : ∀ r : TorsionRep D n, weilRep D n u r = D.G.one) :
    ∃ m0 : D.M.carrier, ∀ l, u.s.toFun l = D.q m0 l := by
  have h1 : ∀ t : TTors D n, t.t.toFun u.ch = D.G.one := by
    intro t
    have e := h (inclT D n t)
    rw [weil_inclT] at e
    have e2 : (t.t.toFun u.ch)⁻¹ = 1 := e
    exact inv_eq_one.mp e2
  obtain ⟨c, hc⟩ := hsep.1 u.ch h1
  have hc' : u.ch = 0 + n • c := hc
  rw [zero_add] at hc'
  refine ⟨c, fun l => ?_⟩
  obtain ⟨r, hr⟩ := hroots.1 l
  have e' : u.s.toFun r.lam * (r.t.toFun u.ch)⁻¹ = 1 := h r
  rw [mul_inv_eq_one] at e'
  rw [← hr, e', hc', hom_nsmul r.t.toFun r.t.map_zero r.t.map_add]
  exact r.pow_eq c

theorem sep_right (D : UniformizationDatum) (n : ℕ) (hroots : HasNRoots D n)
    (hsep : TorsionSeparates D n) (r : TorsionRep D n)
    (h : ∀ u : DualTorsionRep D n, weilRep D n u r = D.G.one) :
    ∃ l0 : D.L.carrier, ∀ m, r.t.toFun m = D.q m l0 := by
  have h1 : ∀ s : TDualTors D n, s.s.toFun r.lam = D.G.one := by
    intro s
    have e := h (inclTDual D n s)
    rw [weil_toric] at e
    exact e
  obtain ⟨c, hc⟩ := hsep.2 r.lam h1
  have hc' : r.lam = 0 + n • c := hc
  rw [zero_add] at hc'
  refine ⟨c, fun m => ?_⟩
  obtain ⟨u, hu⟩ := hroots.2 m
  have e' : u.s.toFun r.lam * (r.t.toFun u.ch)⁻¹ = 1 := h u
  rw [mul_inv_eq_one] at e'
  rw [← hu, ← e', hc', hom_nsmul u.s.toFun u.s.map_zero u.s.map_add]
  exact u.pow_eq c

theorem tate_lam (D : UniformizationDatum) (ell : ℕ) (a : TateSeq D ell) (k : ℕ)
    (l0 : D.L.carrier)
    (h : ∀ m, (a.level (k + 1)).t.toFun m ^ ell = (a.level k).t.toFun m * D.q m l0) :
    (a.level (k + 1)).lam = (a.level k).lam + ell ^ k • l0 := by
  refine shiftR D.q D.q_add_right D.q_zero_right D.iota_inj
    (fun m => (a.level (k + 1)).t.toFun m ^ ell ^ (k + 1)) (a.level k).lam
    (a.level (k + 1)).lam l0 (ell ^ k) ?_ (a.level (k + 1)).pow_eq
  intro m
  have e : (a.level k).t.toFun m ^ ell ^ k = D.q m (a.level k).lam := (a.level k).pow_eq m
  show (a.level (k + 1)).t.toFun m ^ ell ^ (k + 1) =
    D.q m (a.level k).lam * D.q m l0 ^ ell ^ k
  rw [pow_pow_succ, h m, mul_pow, e]

theorem dtate_ch (D : UniformizationDatum) (ell : ℕ) (u : DualTateSeq D ell) (k : ℕ)
    (m0 : D.M.carrier)
    (h : ∀ l, (u.level (k + 1)).s.toFun l ^ ell = (u.level k).s.toFun l * D.q m0 l) :
    (u.level (k + 1)).ch = (u.level k).ch + ell ^ k • m0 := by
  refine shiftL D.q D.q_add_left D.q_zero_left D.iotaDual_inj
    (fun l => (u.level (k + 1)).s.toFun l ^ ell ^ (k + 1)) (u.level k).ch
    (u.level (k + 1)).ch m0 (ell ^ k) ?_ (u.level (k + 1)).pow_eq
  intro l
  have e : (u.level k).s.toFun l ^ ell ^ k = D.q (u.level k).ch l := (u.level k).pow_eq l
  show (u.level (k + 1)).s.toFun l ^ ell ^ (k + 1) =
    D.q (u.level k).ch l * D.q m0 l ^ ell ^ k
  rw [pow_pow_succ, h l, mul_pow, e]

theorem tate_weil (D : UniformizationDatum) (ell : ℕ) (u : DualTateSeq D ell)
    (a : TateSeq D ell) (k : ℕ) :
    weilRep D (ell ^ (k + 1)) (u.level (k + 1)) (a.level (k + 1)) ^ ell =
      weilRep D (ell ^ k) (u.level k) (a.level k) := by
  obtain ⟨m0, hm0⟩ := u.compat k
  obtain ⟨l0, hl0⟩ := a.compat k
  have ec := dtate_ch D ell u k m0 hm0
  have el := tate_lam D ell a k l0 hl0
  have key := core D.q D.q_add_left D.q_add_right D.q_zero_left D.q_zero_right
    (u.level k).s.toFun (u.level k).s.map_zero (u.level k).s.map_add
    (a.level k).t.toFun (a.level k).t.map_zero (a.level k).t.map_add (ell ^ k)
    (u.level k).ch (a.level k).lam (u.level k).pow_eq (a.level k).pow_eq m0 l0
  have hm0' : ∀ l, (u.level (k + 1)).s.toFun l ^ ell = (u.level k).s.toFun l * D.q m0 l :=
    hm0
  have hl0' : ∀ m, (a.level (k + 1)).t.toFun m ^ ell = (a.level k).t.toFun m * D.q m l0 :=
    hl0
  show ((u.level (k + 1)).s.toFun (a.level (k + 1)).lam *
      ((a.level (k + 1)).t.toFun (u.level (k + 1)).ch)⁻¹) ^ ell =
    (u.level k).s.toFun (a.level k).lam * ((a.level k).t.toFun (u.level k).ch)⁻¹
  rw [mul_pow, inv_pow, hm0', hl0', ec, el]
  exact key

theorem tate_mod (D : UniformizationDatum) (ell : ℕ) (a : TateSeq D ell) (k : ℕ) :
    ModNEq D.L (ell ^ k) (a.level k).lam (a.level (k + 1)).lam := by
  obtain ⟨l0, hl0⟩ := a.compat k
  exact ⟨l0, tate_lam D ell a k l0 hl0⟩

theorem main' : 
    (∀ (D : UniformizationDatum) (n : Nat),
      ((∀ r1 r2 : TorsionRep D n, TorsionEq D n r1 r2 → ModNEq D.L n r1.lam r2.lam) ∧
       (∀ r : TorsionRep D n,
         ModNEq D.L n D.L.zero r.lam ↔ ∃ t : TTors D n, TorsionEq D n (inclT D n t) r)) ∧
      ((∀ u : DualTorsionRep D n, ∀ r : TorsionRep D n,
          D.G.mpow (weilRep D n u r) n = D.G.one) ∧
       (∀ u1 u2 : DualTorsionRep D n, ∀ r1 r2 : TorsionRep D n,
          DualTorsionEq D n u1 u2 → TorsionEq D n r1 r2 →
            weilRep D n u1 r1 = weilRep D n u2 r2) ∧
       (∀ u1 u2 u3 : DualTorsionRep D n, ∀ r : TorsionRep D n,
          DualTorsionProd D n u1 u2 u3 →
            weilRep D n u3 r = D.G.mul (weilRep D n u1 r) (weilRep D n u2 r)) ∧
       (∀ u : DualTorsionRep D n, ∀ r1 r2 r3 : TorsionRep D n,
          TorsionProd D n r1 r2 r3 →
            weilRep D n u r3 = D.G.mul (weilRep D n u r1) (weilRep D n u r2))) ∧
      ((∀ s : TDualTors D n, ∀ r : TorsionRep D n,
          weilRep D n (inclTDual D n s) r = evalPairing D n s r.lam) ∧
       (∀ s : TDualTors D n, ∀ l1 l2 : D.L.carrier,
          ModNEq D.L n l1 l2 → evalPairing D n s l1 = evalPairing D n s l2) ∧
       (∀ s : TDualTors D n, ∀ t : TTors D n,
          weilRep D n (inclTDual D n s) (inclT D n t) = D.G.one) ∧
       (∀ u : DualTorsionRep D n, ∀ t : TTors D n,
          weilRep D n u (inclT D n t) = D.G.inv (t.t.toFun u.ch))) ∧
      (HasNRoots D n → TorsionSeparates D n →
        (∀ u : DualTorsionRep D n,
          (∀ r : TorsionRep D n, weilRep D n u r = D.G.one) →
            ∃ m0 : D.M.carrier, ∀ l, u.s.toFun l = D.q m0 l) ∧
        (∀ r : TorsionRep D n,
          (∀ u : DualTorsionRep D n, weilRep D n u r = D.G.one) →
            ∃ l0 : D.L.carrier, ∀ m, r.t.toFun m = D.q m l0))) ∧
    (∀ (D : UniformizationDatum) (ell : Nat),
      (∀ u : DualTateSeq D ell, ∀ a : TateSeq D ell, ∀ k : Nat,
        D.G.mpow (weilRep D (ell ^ (k + 1)) (u.level (k + 1)) (a.level (k + 1))) ell =
          weilRep D (ell ^ k) (u.level k) (a.level k)) ∧
      (∀ s : ToricDualTateSeq D ell, ∀ a : TateSeq D ell, ∀ k : Nat,
        weilRep D (ell ^ k) ((inclToricDualTate D ell s).level k) (a.level k) =
          evalPairing D (ell ^ k) (s.level k) (a.level k).lam ∧
        ModNEq D.L (ell ^ k) (a.level k).lam (a.level (k + 1)).lam) ∧
      (∀ s : ToricDualTateSeq D ell, ∀ t : ToricTateSeq D ell, ∀ k : Nat,
        weilRep D (ell ^ k) ((inclToricDualTate D ell s).level k)
          ((inclToricTate D ell t).level k) = D.G.one)) ∧
    (∀ (D : UniformizationDatum) (hML : D.M = D.L) (n : Nat),
      (∀ m1 m2 : D.M.carrier, D.q m1 (hML ▸ m2) = D.q m2 (hML ▸ m1)) →
      ∀ (r : TorsionRep D n) (u : DualTorsionRep D n),
        (∀ m : D.M.carrier, u.s.toFun (hML ▸ m) = r.t.toFun m) →
        hML ▸ u.ch = r.lam →
        weilRep D n u r = D.G.one)
    := by
  refine ⟨?_, ?_, ?_⟩
  · intro D n
    refine ⟨⟨?_, mod_iff D n⟩,
      ⟨weil_pow D n, weil_wd D n, weil_mul_left D n, weil_mul_right D n⟩,
      ⟨weil_toric D n, eval_mod D n, weil_toric_toric D n, weil_inclT D n⟩, ?_⟩
    · rintro r1 r2 ⟨l0, hl0⟩
      exact ⟨l0, tors_lam D n r1 r2 l0 hl0⟩
    · intro hroots hsep
      exact ⟨sep_left D n hroots hsep, sep_right D n hroots hsep⟩
  · intro D ell
    refine ⟨tate_weil D ell, ?_, ?_⟩
    · intro s a k
      exact ⟨weil_toric D (ell ^ k) (s.level k) (a.level k), tate_mod D ell a k⟩
    · intro s t k
      exact weil_toric_toric D (ell ^ k) (s.level k) (t.level k)
  · intro D hML n _ r u h1 h2
    have e2 : u.s.toFun r.lam = r.t.toFun u.ch := (congrArg u.s.toFun h2).symm.trans (h1 u.ch)
    show D.G.mul (u.s.toFun r.lam) (D.G.inv (r.t.toFun u.ch)) = D.G.one
    rw [e2]
    exact D.G.mul_inv _

end OMA.MO481078

theorem OMA.solution : type_of% @OMA.S_mo_481078.main := by
  exact OMA.MO481078.main'
