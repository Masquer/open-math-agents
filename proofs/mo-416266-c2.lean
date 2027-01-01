import OMAStatements.S_mo_416266_c2
import Mathlib

namespace WeylMod3
open Matrix

abbrev V := Fin 8 → ℤ
abbrev O (R : Type) [CommRing R] := Matrix.orthogonalGroup (Fin 8) R

/-- The vector `v / 2`, where `h` is the inverse of two. -/
def rt {R : Type} [CommRing R] (h : R) (v : V) : Fin 8 → R := fun i => h * (v i : R)

/-- Reflection in `v / 2`, where `c * (v · v) = 8`. -/
def M {R : Type} [CommRing R] (h : R) (p : V × ℤ) : Matrix (Fin 8) (Fin 8) R :=
  1 - (p.2 : R) • vecMulVec (rt h p.1) (rt h p.1)

def grp {R : Type} [CommRing R] (h : R) (P : Set (V × ℤ)) : Subgroup (O R) :=
  Subgroup.closure {g | ∃ p ∈ P, (g : Matrix (Fin 8) (Fin 8) R) = M h p}

def Good (P : Set (V × ℤ)) : Prop := ∀ p ∈ P, p.2 * ∑ i, p.1 i ^ 2 = 8

section generic
variable {R : Type} [CommRing R] {h : R}

lemma M_symm (p : V × ℤ) : (M h p)ᵀ = M h p := by
  simp [M, transpose_sub, transpose_smul, transpose_vecMulVec]

lemma rt_dot (hh : 2 * h = 1) (u v : V) (k : ℤ) (hk : ∑ i, u i * v i = 4 * k) :
    rt h u ⬝ᵥ rt h v = (k : R) := by
  have h1 : rt h u ⬝ᵥ rt h v = h ^ 2 * ((∑ i, u i * v i : ℤ) : R) := by
    simp only [rt, dotProduct]
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h1, hk]
  push_cast
  linear_combination ((2 * h + 1) * k : R) * hh

lemma M_mulVec (hh : 2 * h = 1) (p : V × ℤ) (v : V) (k : ℤ) (hk : ∑ i, p.1 i * v i = 4 * k) :
    M h p *ᵥ rt h v = rt h (v - (p.2 * k) • p.1) := by
  rw [M, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, rt_dot hh _ _ k hk]
  funext i
  simp [rt]
  ring

lemma M_sq (hh : 2 * h = 1) (p : V × ℤ) (hp : p.2 * ∑ i, p.1 i ^ 2 = 8) : M h p * M h p = 1 := by
  have h1 : (p.2 : R) * (rt h p.1 ⬝ᵥ rt h p.1) = 2 := by
    have : rt h p.1 ⬝ᵥ rt h p.1 = h ^ 2 * ((∑ i, p.1 i ^ 2 : ℤ) : R) := by
      simp only [rt, dotProduct]
      push_cast
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]
    have h2 : (p.2 : R) * ((∑ i, p.1 i ^ 2 : ℤ) : R) = 8 := by exact_mod_cast congrArg (Int.cast : ℤ → R) hp
    linear_combination h ^ 2 * h2 + (2 * (2 * h + 1)) * hh
  rw [M, sub_mul, one_mul, mul_sub, mul_one, smul_mul_smul_comm, vecMulVec_mul_vecMulVec]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, Pi.smul_apply]
  linear_combination ((p.2 : R) * rt h p.1 i * rt h p.1 j) * h1

lemma M_mem (hh : 2 * h = 1) (p : V × ℤ) (hp : p.2 * ∑ i, p.1 i ^ 2 = 8) :
    M h p ∈ Matrix.orthogonalGroup (Fin 8) R := by
  rw [mem_orthogonalGroup_iff, M_symm]
  exact M_sq hh p hp

/-- The reflection as an orthogonal matrix. -/
def r (hh : 2 * h = 1) (p : V × ℤ) (hp : p.2 * ∑ i, p.1 i ^ 2 = 8) : O R := ⟨M h p, M_mem hh p hp⟩

lemma r_mem (hh : 2 * h = 1) {P : Set (V × ℤ)} (p : V × ℤ) (hp : p.2 * ∑ i, p.1 i ^ 2 = 8) (hP : p ∈ P) :
    r hh p hp ∈ grp h P := Subgroup.subset_closure ⟨p, hP, rfl⟩

lemma inv_gen (g : O R) (p : V × ℤ) (hg : (g : Matrix (Fin 8) (Fin 8) R) = M h p) :
    ((g⁻¹ : O R) : Matrix (Fin 8) (Fin 8) R) = M h p := by
  have : ((g⁻¹ : O R) : Matrix (Fin 8) (Fin 8) R) = (g : Matrix (Fin 8) (Fin 8) R)ᵀ := rfl
  rw [this, hg, M_symm]

/-- If the reflections preserve the finite set `L` of integer vectors, so does the group. -/
lemma stable (hh : 2 * h = 1) {P : Set (V × ℤ)} {L : Set V}
    (hL : ∀ p ∈ P, ∀ v ∈ L, ∃ k, ∑ i, p.1 i * v i = 4 * k ∧ v - (p.2 * k) • p.1 ∈ L)
    (g : O R) (hg : g ∈ grp h P) :
    (∀ v ∈ L, ∃ w ∈ L, (g : Matrix (Fin 8) (Fin 8) R) *ᵥ rt h v = rt h w) ∧
    (∀ v ∈ L, ∃ w ∈ L, ((g⁻¹ : O R) : Matrix (Fin 8) (Fin 8) R) *ᵥ rt h v = rt h w) := by
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨p, hp, e⟩ := hg
    rw [inv_gen g p e, e]
    have : ∀ v ∈ L, ∃ w ∈ L, M h p *ᵥ rt h v = rt h w := by
      intro v hv
      obtain ⟨k, hk, hw⟩ := hL p hp v hv
      exact ⟨_, hw, M_mulVec hh p v k hk⟩
    exact ⟨this, this⟩
  | one => simp only [inv_one]; constructor <;> exact fun v hv => ⟨v, hv, by simp⟩
  | mul x y _ _ hx hy =>
    constructor
    · intro v hv
      obtain ⟨w, hw, e⟩ := hy.1 v hv
      obtain ⟨z, hz, e'⟩ := hx.1 w hw
      exact ⟨z, hz, by rw [← e', ← e, mulVec_mulVec]; rfl⟩
    · intro v hv
      obtain ⟨w, hw, e⟩ := hx.2 v hv
      obtain ⟨z, hz, e'⟩ := hy.2 w hw
      exact ⟨z, hz, by rw [← e', ← e, mulVec_mulVec, _root_.mul_inv_rev]; rfl⟩
  | inv x _ hx => exact ⟨hx.2, by simpa using hx.1⟩

end generic

section maps
variable {R S : Type} [CommRing R] [CommRing S]

def Phi (f : R →+* S) : O R →* O S where
  toFun g := ⟨(g : Matrix (Fin 8) (Fin 8) R).map f, by
    have h := (mem_orthogonalGroup_iff (Fin 8) R).mp g.2
    rw [mem_orthogonalGroup_iff]
    rw [← transpose_map, ← Matrix.map_mul, h]
    simp⟩
  map_one' := by ext1; simp
  map_mul' a b := by ext1; simp [Matrix.map_mul]

lemma M_map (f : R →+* S) {h : R} {h' : S} (hf : f h = h') (p : V × ℤ) :
    (M h p).map f = M h' p := by
  ext i j
  simp [M, rt, vecMulVec_apply, Matrix.one_apply, apply_ite f, hf]

lemma map_grp (f : R →+* S) {h : R} {h' : S} (hh : 2 * h = 1) (hf : f h = h') {P : Set (V × ℤ)}
    (hP : Good P) : (grp h P).map (Phi f) = grp h' P := by
  rw [grp, grp, MonoidHom.map_closure]
  congr 1
  ext g
  constructor
  · rintro ⟨x, ⟨p, hp, e⟩, rfl⟩
    exact ⟨p, hp, by rw [← M_map f hf, ← e]; rfl⟩
  · rintro ⟨p, hp, e⟩
    refine ⟨r hh p (hP p hp), ⟨p, hp, rfl⟩, ?_⟩
    ext1
    rw [e, ← M_map f hf]; rfl

lemma equiv_of_inj (f : R →+* S) {h : R} {h' : S} (hh : 2 * h = 1) (hf : f h = h') {P : Set (V × ℤ)}
    (hP : Good P) (hi : ∀ g ∈ grp h P, Phi f g = 1 → g = 1) : Nonempty (grp h P ≃* grp h' P) := by
  have hinj : Function.Injective ((Phi f).comp (grp h P).subtype) := by
    rw [injective_iff_map_eq_one]
    intro a ha
    exact Subtype.ext (hi a a.2 ha)
  have e : ((Phi f).comp (grp h P).subtype).range = grp h' P := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype, map_grp f hh hf hP]
  exact ⟨(MonoidHom.ofInjective hinj).trans (MulEquiv.subgroupCongr e)⟩

end maps

/-! ### The root data, doubled to have integer coordinates -/

def PD : Set (V × ℤ) :=
  {p | p.2 = 1 ∧ ∃ i j : Fin 8, i ≠ j ∧ ∃ s t : ℤˣ, p.1 = Pi.single i (2 * (s : ℤ)) + Pi.single j (2 * (t : ℤ))}
def PB : Set (V × ℤ) := PD ∪ {p | p.2 = 2 ∧ ∃ i : Fin 8, ∃ s : ℤˣ, p.1 = Pi.single i (2 * (s : ℤ))}
def PE : Set (V × ℤ) := PD ∪ {p | p.2 = 1 ∧ ∃ s : Fin 8 → ℤˣ, ∏ i, s i = 1 ∧ p.1 = fun i => (s i : ℤ)}

def LB : Set V := {v | (∃ x : V, ∀ i, v i = 2 * x i) ∧ ∑ i, v i ^ 2 = 4}
def LE : Set V := {v | (∃ x : V, ∃ p X : ℤ, (∀ i, v i = 2 * x i + p) ∧ ∑ i, x i = 2 * X) ∧ ∑ i, v i ^ 2 = 8}

lemma sq_unit (s : ℤˣ) : (s : ℤ) ^ 2 = 1 := by rcases Int.units_eq_one_or s with rfl | rfl <;> simp

lemma sum_sq_D {i j : Fin 8} (hij : i ≠ j) (s t : ℤˣ) :
    ∑ l, (Pi.single i (2 * (s : ℤ)) + Pi.single j (2 * (t : ℤ)) : V) l ^ 2 = 8 := by
  have h : ∀ l, (Pi.single i (2 * (s : ℤ)) + Pi.single j (2 * (t : ℤ)) : V) l ^ 2
      = (Pi.single i 4 : V) l + (Pi.single j 4 : V) l := by
    intro l
    have h1 := sq_unit s; have h2 := sq_unit t
    by_cases hi : l = i
    · subst hi; simp [Pi.single_apply, hij]; linarith
    · by_cases hj : l = j
      · subst hj; simp [Pi.single_apply, hi]; linarith
      · simp [Pi.single_apply, hi, hj]
  simp_rw [h, Finset.sum_add_distrib]
  simp

lemma sum_sq_B (i : Fin 8) (s : ℤˣ) : ∑ l, (Pi.single i (2 * (s : ℤ)) : V) l ^ 2 = 4 := by
  have h : ∀ l, (Pi.single i (2 * (s : ℤ)) : V) l ^ 2 = (Pi.single i 4 : V) l := by
    intro l
    have h1 := sq_unit s
    by_cases hi : l = i
    · subst hi; simp; linarith
    · simp [Pi.single_apply, hi]
  simp_rw [h]; simp

lemma D_mem_LE {i j : Fin 8} (hij : i ≠ j) (s t : ℤˣ) :
    (Pi.single i (2 * (s : ℤ)) + Pi.single j (2 * (t : ℤ)) : V) ∈ LE := by
  refine ⟨⟨Pi.single i (s : ℤ) + Pi.single j (t : ℤ), 0, ?_⟩, sum_sq_D hij s t⟩
  have h1 : ∑ l, (Pi.single i (s : ℤ) + Pi.single j (t : ℤ) : V) l = s + t := by
    simp [Finset.sum_add_distrib]
  rw [h1]
  refine ⟨((s : ℤ) + t) / 2, fun l => ?_, ?_⟩
  · simp [Pi.single_apply]; split_ifs <;> ring
  · rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl <;> simp

lemma sgn_sum : ∀ s : Fin 8 → ℤˣ, ∏ i, s i = 1 → (∑ i, (s i : ℤ)) % 4 = 0 := by decide +kernel

lemma E_mem_LE (s : Fin 8 → ℤˣ) (hs : ∏ i, s i = 1) : (fun i => (s i : ℤ) : V) ∈ LE := by
  have h4 := sgn_sum s hs
  refine ⟨⟨fun i => ((s i : ℤ) - 1) / 2, 1, (∑ i, ((s i : ℤ) - 1) / 2) / 2, ?_, ?_⟩, by simp [sq_unit]⟩
  · intro i; rcases Int.units_eq_one_or (s i) with h | h <;> simp [h]
  · have h2 : ∀ i, (s i : ℤ) = 2 * (((s i : ℤ) - 1) / 2) + 1 := by
      intro i; rcases Int.units_eq_one_or (s i) with h | h <;> simp [h]
    rw [Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_add_distrib, ← Finset.mul_sum] at h4
    simp at h4
    change ∑ i, ((s i : ℤ) - 1) / 2 = _
    omega

lemma goodD : Good PD := by
  rintro ⟨_, _⟩ ⟨rfl, i, j, hij, s, t, rfl⟩
  simpa using sum_sq_D hij s t
lemma goodB : Good PB := by
  rintro ⟨_, _⟩ (hp | ⟨h2, i, s, h1⟩)
  · exact goodD _ hp
  · dsimp only at h1 h2 ⊢
    rw [h1, h2, sum_sq_B]; norm_num
lemma PE_LE : ∀ p ∈ PE, p.1 ∈ LE ∧ p.2 = 1 := by
  rintro ⟨_, _⟩ (⟨rfl, i, j, hij, s, t, rfl⟩ | ⟨rfl, s, hs, rfl⟩)
  · exact ⟨D_mem_LE hij s t, rfl⟩
  · exact ⟨E_mem_LE s hs, rfl⟩
lemma goodE : Good PE := fun p hp => by
  obtain ⟨h1, h2⟩ := PE_LE p hp
  rw [h2, h1.2]; norm_num

lemma norm_refl (u v : V) (c k : ℤ) (hu : c * ∑ i, u i ^ 2 = 8) (hk : ∑ i, u i * v i = 4 * k) :
    ∑ i, (v - (c * k) • u) i ^ 2 = ∑ i, v i ^ 2 := by
  have : ∑ i, (v - (c * k) • u) i ^ 2
      = ∑ i, v i ^ 2 - 2 * (c * k) * ∑ i, u i * v i + (c * k) ^ 2 * ∑ i, u i ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp; ring
  rw [this, hk]
  linear_combination (c * k ^ 2) * hu

lemma stabE : ∀ p ∈ PE, ∀ v ∈ LE, ∃ k, ∑ i, p.1 i * v i = 4 * k ∧ v - (p.2 * k) • p.1 ∈ LE := by
  intro p hp v hv
  have hg := goodE p hp
  obtain ⟨⟨⟨x, a, X, hx, hX⟩, _⟩, hc⟩ := PE_LE p hp
  obtain ⟨⟨y, b, Y, hy, hY⟩, hn⟩ := hv
  have hk : ∑ i, p.1 i * v i = 4 * (∑ i, x i * y i + b * X + a * Y + 2 * a * b) := by
    have : ∑ i, p.1 i * v i = 4 * ∑ i, x i * y i + 2 * b * ∑ i, x i + 2 * a * ∑ i, y i + 8 * (a * b) := by
      simp only [hx, hy, Fin.sum_univ_eight]; ring
    rw [this, hX, hY]; ring
  refine ⟨_, hk, ⟨⟨fun i => y i - (p.2 * (∑ i, x i * y i + b * X + a * Y + 2 * a * b)) * x i,
    b - (p.2 * (∑ i, x i * y i + b * X + a * Y + 2 * a * b)) * a,
    Y - (p.2 * (∑ i, x i * y i + b * X + a * Y + 2 * a * b)) * X, ?_, ?_⟩, ?_⟩⟩
  · intro i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hx, hy]; ring
  · rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hX, hY]; ring
  · rw [norm_refl _ _ _ _ hg hk, hn]

lemma PB_even : ∀ p ∈ PB, ∃ x : V, ∀ i, p.1 i = 2 * x i := by
  rintro ⟨_, _⟩ (⟨rfl, i, j, hij, s, t, rfl⟩ | ⟨rfl, i, s, rfl⟩)
  · exact ⟨Pi.single i (s : ℤ) + Pi.single j (t : ℤ), fun l => by
      simp [Pi.single_apply]; split_ifs <;> ring⟩
  · exact ⟨Pi.single i (s : ℤ), fun l => by simp [Pi.single_apply]⟩

lemma stabB : ∀ p ∈ PB, ∀ v ∈ LB, ∃ k, ∑ i, p.1 i * v i = 4 * k ∧ v - (p.2 * k) • p.1 ∈ LB := by
  intro p hp v hv
  have hg := goodB p hp
  obtain ⟨x, hx⟩ := PB_even p hp
  obtain ⟨⟨y, hy⟩, hn⟩ := hv
  have hk : ∑ i, p.1 i * v i = 4 * ∑ i, x i * y i := by
    simp only [hx, hy, Fin.sum_univ_eight]; ring
  refine ⟨_, hk, ⟨fun i => y i - (p.2 * ∑ i, x i * y i) * x i, ?_⟩, ?_⟩
  · intro i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hx, hy]; ring
  · rw [norm_refl _ _ _ _ hg hk, hn]

/-- Short vectors with all coordinates of the same parity are determined by their residues mod 3. -/
lemma mod3_inj (v w x y : V) (a b : ℤ) (hv : ∀ i, v i = 2 * x i + a) (hw : ∀ i, w i = 2 * y i + b)
    (nv : ∑ i, v i ^ 2 ≤ 8) (nw : ∑ i, w i ^ 2 ≤ 8) (h : ∀ i, (3 : ℤ) ∣ v i - w i) : v = w := by
  have bd : ∀ z : V, ∑ i, z i ^ 2 ≤ 8 → ∀ i, -2 ≤ z i ∧ z i ≤ 2 := by
    intro z hz i
    have := (Finset.single_le_sum (f := fun i => z i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)).trans hz
    constructor <;> nlinarith
  by_cases hp : (a - b) % 2 = 0
  · funext i
    have := bd v nv i; have := bd w nw i; have := h i; have := hv i; have := hw i
    omega
  · exfalso
    have key : ∀ i, 5 ≤ v i ^ 2 + w i ^ 2 := by
      intro i
      have h1 := bd v nv i; have h2 := bd w nw i; have h3 := h i; have h4 := hv i; have h5 := hw i
      have h6 : (v i - w i) % 2 ≠ 0 := by omega
      generalize v i = m at *
      generalize w i = n at *
      obtain ⟨h1, h1'⟩ := h1
      obtain ⟨h2, h2'⟩ := h2
      clear h4 h5
      interval_cases m <;> interval_cases n <;> simp_all
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => key i
    rw [Finset.sum_add_distrib] at this
    simp at this
    linarith

lemma rt_mod3 (v w : V) (e : rt (2 : ZMod 3) v = rt (2 : ZMod 3) w) (i : Fin 8) : (3 : ℤ) ∣ v i - w i := by
  have h1 := congrFun e i
  simp only [rt] at h1
  have h2 : ((v i - w i : ℤ) : ZMod 3) = 0 := by
    have h3 : (2 : ZMod 3) * 2 = 1 := by decide
    push_cast
    linear_combination 2 * h1 - ((v i : ZMod 3) - w i) * h3
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h2

lemma LE_inj {v w : V} (hv : v ∈ LE) (hw : w ∈ LE) (e : rt (2 : ZMod 3) v = rt (2 : ZMod 3) w) : v = w := by
  obtain ⟨⟨x, a, _, hx, _⟩, h1⟩ := hv
  obtain ⟨⟨y, b, _, hy, _⟩, h2⟩ := hw
  exact mod3_inj v w x y a b hx hy h1.le h2.le (rt_mod3 v w e)

lemma LB_inj {v w : V} (hv : v ∈ LB) (hw : w ∈ LB) (e : rt (2 : ZMod 3) v = rt (2 : ZMod 3) w) : v = w := by
  obtain ⟨⟨x, hx⟩, h1⟩ := hv
  obtain ⟨⟨y, hy⟩, h2⟩ := hw
  exact mod3_inj v w x y 0 0 (by simpa using hx) (by simpa using hy) (by omega) (by omega) (rt_mod3 v w e)

/-! ### Rational numbers with denominator prime to 3 -/

def Lam : Subring ℚ where
  carrier := {q | (q.den : ZMod 3) ≠ 0}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    intro h
    have h1 := (ZMod.natCast_eq_zero_iff _ 3).mp h
    have h2 : ((a.den * b.den : ℕ) : ZMod 3) = 0 :=
      (ZMod.natCast_eq_zero_iff _ 3).mpr (h1.trans (Rat.add_den_dvd a b))
    push_cast at h2
    rcases mul_eq_zero.mp h2 with h | h
    exacts [ha h, hb h]
  mul_mem' {a b} ha hb := by
    intro h
    have h1 := (ZMod.natCast_eq_zero_iff _ 3).mp h
    have h2 : ((a.den * b.den : ℕ) : ZMod 3) = 0 :=
      (ZMod.natCast_eq_zero_iff _ 3).mpr (h1.trans (Rat.mul_den_dvd a b))
    push_cast at h2
    rcases mul_eq_zero.mp h2 with h | h
    exacts [ha h, hb h]
  neg_mem' {a} ha := by simpa using ha

def red : Lam →+* ZMod 3 where
  toFun q := ((q : ℚ) : ZMod 3)
  map_zero' := by simp
  map_one' := by simp
  map_add' a b := Rat.cast_add_of_ne_zero a.2 b.2
  map_mul' a b := Rat.cast_mul_of_ne_zero a.2 b.2

def half : Lam := ⟨1 / 2, by
  have : ((1 / 2 : ℚ)).den = 2 := by norm_num
  change (((1 / 2 : ℚ)).den : ZMod 3) ≠ 0
  rw [this]; decide⟩

lemma hhalf : 2 * half = 1 := by
  apply Subtype.ext
  change (2 : ℚ) * (1 / 2) = 1
  norm_num

lemma red_half : red half = 2 := by
  have h := congrArg red hhalf
  rw [map_mul, map_one, map_ofNat] at h
  have h3 : (2 : ZMod 3) * 2 = 1 := by decide
  linear_combination 2 * h - red half * h3

lemma sub_half : Lam.subtype half = 1 / 2 := rfl

lemma inj_Q (g : O Lam) (hg : Phi Lam.subtype g = 1) : g = 1 := by
  ext i j
  have := congrArg (fun m : O ℚ => (m : Matrix (Fin 8) (Fin 8) ℚ) i j) hg
  have h2 : ((g : Matrix (Fin 8) (Fin 8) Lam) i j : ℚ) = (1 : Matrix (Fin 8) (Fin 8) ℚ) i j := this
  rw [h2]
  simp [Matrix.one_apply, apply_ite]

lemma rt_red (v : V) : (fun i => red (rt half v i)) = rt (2 : ZMod 3) v := by
  funext i; simp [rt, red_half]

lemma fix_of_red {P : Set (V × ℤ)} {L : Set V}
    (hL : ∀ p ∈ P, ∀ v ∈ L, ∃ k, ∑ i, p.1 i * v i = 4 * k ∧ v - (p.2 * k) • p.1 ∈ L)
    (hinj : ∀ v ∈ L, ∀ w ∈ L, rt (2 : ZMod 3) v = rt (2 : ZMod 3) w → v = w)
    (g : O Lam) (hg : g ∈ grp half P) (h1 : Phi red g = 1) :
    ∀ v ∈ L, (g : Matrix (Fin 8) (Fin 8) Lam) *ᵥ rt half v = rt half v := by
  intro v hv
  obtain ⟨w, hw, e⟩ := (stable hhalf hL g hg).1 v hv
  have h2 : ((g : Matrix (Fin 8) (Fin 8) Lam).map red) = 1 := congrArg Subtype.val h1
  have h3 := RingHom.map_mulVec red (g : Matrix (Fin 8) (Fin 8) Lam) (rt half v)
  have h4 : rt (2 : ZMod 3) w = rt (2 : ZMod 3) v := by
    rw [← rt_red w, ← e]
    funext i
    rw [h3 i, h2, one_mulVec]
    exact congrFun (rt_red v) i
  rw [e, hinj w hw v hv h4]

lemma eq_one_of_fix (g : O Lam) (h : ∀ i : Fin 8, (g : Matrix (Fin 8) (Fin 8) Lam) *ᵥ Pi.single i 1 = Pi.single i 1) :
    g = 1 := by
  apply Subtype.ext
  ext1 i j
  have := congrFun (h j) i
  rw [mulVec_single_one] at this
  simpa [Matrix.one_apply, Pi.single_apply] using this

lemma redB (g : O Lam) (hg : g ∈ grp half PB) (h1 : Phi red g = 1) : g = 1 := by
  refine eq_one_of_fix g fun i => ?_
  have h := fix_of_red stabB (fun v hv w hw e => LB_inj hv hw e) g hg h1 (Pi.single i (2 * ((1 : ℤˣ) : ℤ)))
    ⟨⟨Pi.single i 1, fun l => by simp [Pi.single_apply]⟩, sum_sq_B i 1⟩
  have e : rt half (Pi.single i (2 * ((1 : ℤˣ) : ℤ))) = Pi.single i 1 := by
    funext l
    by_cases hl : l = i
    · subst hl; simp [rt]; rw [mul_comm]; exact hhalf
    · simp [rt, Pi.single_apply, hl]
  rwa [e] at h

lemma redE (g : O Lam) (hg : g ∈ grp half PE) (h1 : Phi red g = 1) : g = 1 := by
  refine eq_one_of_fix g fun i => ?_
  have hf := fix_of_red stabE (fun v hv w hw e => LE_inj hv hw e) g hg h1
  obtain ⟨j, hj⟩ := exists_ne i
  have a1 := hf _ (D_mem_LE hj.symm 1 1)
  have a2 := hf _ (D_mem_LE hj.symm 1 (-1))
  have e : (Pi.single i 1 : Fin 8 → Lam) = half • (rt half (Pi.single i (2 * ((1 : ℤˣ) : ℤ)) + Pi.single j (2 * ((1 : ℤˣ) : ℤ)))
      + rt half (Pi.single i (2 * ((1 : ℤˣ) : ℤ)) + Pi.single j (2 * ((-1 : ℤˣ) : ℤ)))) := by
    funext l
    by_cases hl : l = i
    · subst hl
      simp [rt, Pi.single_apply, hj.symm]
      linear_combination (-(2 * half) - 1) * hhalf
    · by_cases hl' : l = j
      · subst hl'; simp [rt, Pi.single_apply, hl]
      · simp [rt, Pi.single_apply, hl, hl']
  rw [e, mulVec_smul, mulVec_add, a1, a2]

/-! ### The intersection modulo 3 -/

def p0 : V × ℤ := (Pi.single 0 (2 * ((1 : ℤˣ) : ℤ)), 2)
lemma p0_mem : p0 ∈ PB := Or.inr ⟨rfl, 0, 1, rfl⟩
lemma h3 : (2 : ZMod 3) * 2 = 1 := by decide
def r0 : O (ZMod 3) := r h3 p0 (goodB _ p0_mem)

lemma r0_sq : r0 * r0 = 1 := Subtype.ext (M_sq h3 p0 (goodB _ p0_mem))

lemma r0_not_mem : r0 ∉ grp (2 : ZMod 3) PE := by
  intro hr
  obtain ⟨w, hw, e⟩ := (stable h3 stabE r0 hr).1 _ (E_mem_LE (fun _ => 1) (by simp))
  have e1 : (r0 : Matrix (Fin 8) (Fin 8) (ZMod 3)) *ᵥ rt (2 : ZMod 3) (fun _ => ((1 : ℤˣ) : ℤ))
      = rt (2 : ZMod 3) (fun i => if i = 0 then -1 else 1) := by
    decide +kernel
  rw [e1] at e
  obtain ⟨⟨x, a, X, hx, hX⟩, h1⟩ := hw
  have := mod3_inj _ w (fun i => if i = 0 then -1 else 0) x 1 a (by decide) hx (by decide) h1.le
    (rt_mod3 _ w e)
  subst this
  simp only [Fin.sum_univ_eight] at hX
  have a0 := hx 0; have a1 := hx 1; have a2 := hx 2; have a3 := hx 3
  have a4 := hx 4; have a5 := hx 5; have a6 := hx 6; have a7 := hx 7
  simp at a0 a1 a2 a3 a4 a5 a6 a7
  omega

/-- Sign change of the first coordinate. -/
def flip0 (v : V) : V := fun l => if l = 0 then -v l else v l

lemma flip0_mem (p : V × ℤ) (hp : p ∈ PD) : (flip0 p.1, p.2) ∈ PD := by
  obtain ⟨h1, i, j, hij, s, t, h2⟩ := hp
  refine ⟨h1, i, j, hij, if i = 0 then -s else s, if j = 0 then -t else t, ?_⟩
  funext l
  simp only [h2, flip0, Pi.add_apply, Pi.single_apply]
  by_cases hi : l = i
  · subst hi
    simp only [hij, if_true, if_false]
    split_ifs <;> simp
  · by_cases hj : l = j
    · subst hj
      simp only [hi, if_true, if_false]
      split_ifs <;> simp
    · simp [hi, hj]

lemma M_p0 : M (2 : ZMod 3) p0 = diagonal (fun l : Fin 8 => if l = 0 then -1 else 1) := by
  decide +kernel

lemma conj_M (p : V × ℤ) :
    M (2 : ZMod 3) p0 * M (2 : ZMod 3) p * M (2 : ZMod 3) p0 = M (2 : ZMod 3) (flip0 p.1, p.2) := by
  rw [M_p0]
  ext i j
  rw [mul_diagonal, diagonal_mul]
  simp only [M, rt, flip0, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> by_cases hij : i = j <;> simp_all <;> ring

lemma r0_conj (d : O (ZMod 3)) (hd : d ∈ grp (2 : ZMod 3) PD) : r0 * d * r0 ∈ grp (2 : ZMod 3) PD := by
  induction hd using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨p, hp, e⟩ := hg
    refine Subgroup.subset_closure ⟨_, flip0_mem p hp, ?_⟩
    rw [← conj_M, ← e]; rfl
  | one => rw [mul_one, r0_sq]; exact one_mem _
  | mul x y _ _ hx hy =>
    have : r0 * (x * y) * r0 = (r0 * x * r0) * (r0 * y * r0) := by
      calc _ = r0 * x * 1 * y * r0 := by group
        _ = _ := by rw [← r0_sq]; group
    rw [this]; exact mul_mem hx hy
  | inv x _ hx =>
    have h0 : r0⁻¹ = r0 := inv_eq_of_mul_eq_one_left r0_sq
    have : r0 * x⁻¹ * r0 = (r0 * x * r0)⁻¹ := by simp only [_root_.mul_inv_rev, h0, mul_assoc]
    rw [this]; exact inv_mem hx

lemma two_refl : ∀ (i : Fin 8) (s : ℤˣ), i ≠ 0 →
    M (2 : ZMod 3) p0 * M (2 : ZMod 3) (Pi.single i (2 * (s : ℤ)), 2) =
    M (2 : ZMod 3) (Pi.single 0 (2 * ((1 : ℤˣ) : ℤ)) + Pi.single i (2 * ((1 : ℤˣ) : ℤ)), 1) *
    M (2 : ZMod 3) (Pi.single 0 (2 * ((1 : ℤˣ) : ℤ)) + Pi.single i (2 * ((-1 : ℤˣ) : ℤ)), 1) := by
  decide +kernel

lemma zero_refl : ∀ (s : ℤˣ),
    M (2 : ZMod 3) p0 * M (2 : ZMod 3) (Pi.single 0 (2 * (s : ℤ)), 2) = 1 := by
  decide +kernel

/-- The group of type `D` has index at most two in the group of type `B`. -/
lemma B_cases (g : O (ZMod 3)) (hg : g ∈ grp (2 : ZMod 3) PB) :
    g ∈ grp (2 : ZMod 3) PD ∨ r0 * g ∈ grp (2 : ZMod 3) PD := by
  have h0 : r0⁻¹ = r0 := inv_eq_of_mul_eq_one_left r0_sq
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨⟨v, c⟩, hp | ⟨hc, i, s, hv⟩, e⟩ := hg
    · exact Or.inl (Subgroup.subset_closure ⟨_, hp, e⟩)
    · right
      dsimp only at hc hv
      subst hc hv
      by_cases hi : i = 0
      · subst hi
        have : r0 * g = 1 := Subtype.ext (by
          change M (2 : ZMod 3) p0 * (g : Matrix (Fin 8) (Fin 8) (ZMod 3)) = 1
          rw [e, zero_refl])
        rw [this]; exact one_mem _
      · have m : ∀ t : ℤˣ, ((Pi.single 0 (2 * ((1 : ℤˣ) : ℤ)) + Pi.single i (2 * (t : ℤ)), 1) : V × ℤ) ∈ PD :=
          fun t => ⟨rfl, 0, i, Ne.symm hi, 1, t, rfl⟩
        have : r0 * g = r h3 _ (goodD _ (m 1)) * r h3 _ (goodD _ (m (-1))) := Subtype.ext (by
          change M (2 : ZMod 3) p0 * (g : Matrix (Fin 8) (Fin 8) (ZMod 3)) = _
          rw [e, two_refl i s hi]; rfl)
        rw [this]; exact mul_mem (r_mem h3 _ _ (m 1)) (r_mem h3 _ _ (m (-1)))
  | one => exact Or.inl (one_mem _)
  | mul x y _ _ hx hy =>
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact Or.inl (mul_mem hx hy)
    · right
      have : r0 * (x * y) = (r0 * x * r0) * (r0 * y) := by
        calc _ = r0 * x * 1 * y := by group
          _ = _ := by rw [← r0_sq]; group
      rw [this]; exact mul_mem (r0_conj x hx) hy
    · right; rw [← mul_assoc]; exact mul_mem hx hy
    · left
      have : x * y = (r0 * (r0 * x) * r0) * (r0 * y) := by
        calc _ = 1 * x * 1 * y := by group
          _ = _ := by rw [← r0_sq]; group
      rw [this]; exact mul_mem (r0_conj _ hx) hy
  | inv x _ hx =>
    rcases hx with hx | hx
    · exact Or.inl (inv_mem hx)
    · right
      have : r0 * x⁻¹ = r0 * (r0 * x)⁻¹ * r0 := by
        rw [_root_.mul_inv_rev, h0, mul_assoc, mul_assoc, r0_sq, mul_one]
      rw [this]; exact r0_conj _ (inv_mem hx)

lemma inter : grp (2 : ZMod 3) PE ⊓ grp (2 : ZMod 3) PB = grp (2 : ZMod 3) PD := by
  have hE : grp (2 : ZMod 3) PD ≤ grp (2 : ZMod 3) PE :=
    Subgroup.closure_mono fun g ⟨p, hp, e⟩ => ⟨p, Or.inl hp, e⟩
  have hB : grp (2 : ZMod 3) PD ≤ grp (2 : ZMod 3) PB :=
    Subgroup.closure_mono fun g ⟨p, hp, e⟩ => ⟨p, Or.inl hp, e⟩
  refine le_antisymm (fun g ⟨h1, h2⟩ => ?_) (le_inf hE hB)
  rcases B_cases g h2 with h | h
  · exact h
  · refine absurd ?_ r0_not_mem
    have := mul_mem (hE h) (inv_mem h1)
    rwa [mul_inv_cancel_right] at this

/-! ### Comparison with the groups of the statement -/

open OMA.S_mo_416266_c2

lemma refl_eq (p : V × ℤ) (hp : p.2 * ∑ i, p.1 i ^ 2 = 8) :
    OMA.S_mo_416266_c2.reflection (rt (1 / 2 : ℚ) p.1) = M (1 / 2 : ℚ) p := by
  have h1 : rt (1 / 2 : ℚ) p.1 ⬝ᵥ rt (1 / 2 : ℚ) p.1 = (1 / 4) * ((∑ i, p.1 i ^ 2 : ℤ) : ℚ) := by
    simp only [rt, dotProduct]
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h2 : (p.2 : ℚ) * ((∑ i, p.1 i ^ 2 : ℤ) : ℚ) = 8 := by exact_mod_cast hp
  have h3 : ((∑ i, p.1 i ^ 2 : ℤ) : ℚ) ≠ 0 := by
    intro h; rw [h] at h2; norm_num at h2
  have h4 : 2 / (rt (1 / 2 : ℚ) p.1 ⬝ᵥ rt (1 / 2 : ℚ) p.1) = (p.2 : ℚ) := by
    rw [h1, div_eq_iff (by positivity)]
    linear_combination (-1 / 4) * h2
  rw [OMA.S_mo_416266_c2.reflection, h4, M]

lemma grp_eq {P : Set (V × ℤ)} {S : Set (Fin 8 → ℚ)} (hP : Good P)
    (h1 : ∀ p ∈ P, rt (1 / 2 : ℚ) p.1 ∈ S) (h2 : ∀ a ∈ S, ∃ p ∈ P, rt (1 / 2 : ℚ) p.1 = a) :
    grp (1 / 2 : ℚ) P = weylGroup S := by
  rw [grp, weylGroup]
  congr 1
  ext g
  constructor
  · rintro ⟨p, hp, e⟩
    exact ⟨_, h1 p hp, by rw [e, refl_eq p (hP p hp)]⟩
  · rintro ⟨a, ha, e⟩
    obtain ⟨p, hp, rfl⟩ := h2 a ha
    exact ⟨p, hp, by rw [e, refl_eq p (hP p hp)]⟩

lemma rt_single (i : Fin 8) (s : ℤˣ) :
    rt (1 / 2 : ℚ) (Pi.single i (2 * (s : ℤ))) = Pi.single i ((s : ℤ) : ℚ) := by
  funext l
  by_cases hl : l = i
  · subst hl; simp [rt]
  · simp [rt, hl]

lemma rt_add (v w : V) : rt (1 / 2 : ℚ) (v + w) = rt (1 / 2 : ℚ) v + rt (1 / 2 : ℚ) w := by
  funext l; simp [rt]; ring

lemma D1 : ∀ p ∈ PD, rt (1 / 2 : ℚ) p.1 ∈ rootsD8 := by
  rintro ⟨_, _⟩ ⟨rfl, i, j, hij, s, t, rfl⟩
  exact ⟨i, j, hij, s, t, by rw [rt_add, rt_single, rt_single]⟩
lemma D2 : ∀ a ∈ rootsD8, ∃ p ∈ PD, rt (1 / 2 : ℚ) p.1 = a := by
  rintro _ ⟨i, j, hij, s, t, rfl⟩
  exact ⟨(_, 1), ⟨rfl, i, j, hij, s, t, rfl⟩, by rw [rt_add, rt_single, rt_single]⟩

lemma eqD : grp (1 / 2 : ℚ) PD = weylGroup rootsD8 := grp_eq goodD D1 D2
lemma eqB : grp (1 / 2 : ℚ) PB = weylGroup rootsB8 := by
  refine grp_eq goodB ?_ ?_
  · rintro ⟨_, _⟩ (hp | ⟨rfl, i, s, rfl⟩)
    · exact Or.inl (D1 _ hp)
    · exact Or.inr ⟨i, s, rt_single i s⟩
  · rintro _ (ha | ⟨i, s, rfl⟩)
    · obtain ⟨p, hp, e⟩ := D2 _ ha
      exact ⟨p, Or.inl hp, e⟩
    · exact ⟨(_, 2), Or.inr ⟨rfl, i, s, rfl⟩, rt_single i s⟩
lemma eqE : grp (1 / 2 : ℚ) PE = weylGroup rootsE8 := by
  have e : ∀ s : Fin 8 → ℤˣ, rt (1 / 2 : ℚ) (fun i => (s i : ℤ)) = fun i => ((s i : ℤ) : ℚ) / 2 := by
    intro s; funext i; simp only [rt]; ring
  refine grp_eq goodE ?_ ?_
  · rintro ⟨_, _⟩ (hp | ⟨rfl, s, hs, rfl⟩)
    · exact Or.inl (D1 _ hp)
    · exact Or.inr ⟨s, hs, e s⟩
  · rintro _ (ha | ⟨s, hs, rfl⟩)
    · obtain ⟨p, hp, e⟩ := D2 _ ha
      exact ⟨p, Or.inl hp, e⟩
    · exact ⟨(_, 1), Or.inr ⟨rfl, s, hs, rfl⟩, e s⟩

lemma equivs {P : Set (V × ℤ)} (hP : Good P) (hi : ∀ g ∈ grp half P, Phi red g = 1 → g = 1) :
    Nonempty (grp (2 : ZMod 3) P ≃* grp (1 / 2 : ℚ) P) := by
  obtain ⟨a⟩ := equiv_of_inj red hhalf red_half hP hi
  obtain ⟨b⟩ := equiv_of_inj Lam.subtype hhalf sub_half hP (fun g _ => inj_Q g)
  exact ⟨a.symm.trans b⟩

end WeylMod3

open WeylMod3 in
theorem OMA.solution : type_of% @OMA.S_mo_416266_c2.main := by
  refine ⟨grp (2 : ZMod 3) PE, grp (2 : ZMod 3) PB, ?_, ?_, ?_⟩
  · rw [← eqE]; exact equivs goodE redE
  · rw [← eqB]; exact equivs goodB redB
  · rw [inter, ← eqD]
    have hle : grp half PD ≤ grp half PB :=
      Subgroup.closure_mono fun g ⟨p, hp, e⟩ => ⟨p, Or.inl hp, e⟩
    exact equivs goodD fun g hg => redB g (hle hg)
