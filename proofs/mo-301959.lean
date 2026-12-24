import OMAStatements.S_mo_301959
import Mathlib

namespace OMA.MO301959

open OMA.S_mo_301959

open OMA.S_mo_301959

theorem prime_of (p : ℕ) (hp : IsPrimeNat p) : p.Prime := Nat.prime_def.mpr hp

theorem eu_aux (cs : UniPoly) : ∀ (k : ℕ) (x : ℤ),
    evalUni (derivUniAux k cs) x = (k : ℤ) * evalUni cs x + x * evalUni (derivUni cs) x := by
  induction cs with
  | nil =>
    intro k x
    show (0 : ℤ) = (k : ℤ) * 0 + x * 0
    ring
  | cons c t ih =>
    intro k x
    show ((k : ℤ) * c) + x * evalUni (derivUniAux (k + 1) t) x
      = (k : ℤ) * (c + x * evalUni t x) + x * evalUni (derivUniAux 1 t) x
    rw [ih (k + 1) x, ih 1 x]
    push_cast
    ring

theorem taylor (P : ℤ) (f : UniPoly) (x0 x1 : ℤ) :
    P * P ∣ evalUni f (x0 + P * x1) - (evalUni f x0 + P * (evalUni (derivUni f) x0 * x1)) := by
  induction f with
  | nil =>
    show P * P ∣ (0 : ℤ) - (0 + P * (0 * x1))
    simp
  | cons c t ih =>
    obtain ⟨k, hk⟩ := ih
    have hd : evalUni (derivUni (c :: t)) x0 = evalUni t x0 + x0 * evalUni (derivUni t) x0 := by
      show evalUni (derivUniAux 1 t) x0 = _
      rw [eu_aux]
      push_cast
      ring
    have e1 : evalUni (c :: t) (x0 + P * x1) = c + (x0 + P * x1) * evalUni t (x0 + P * x1) := rfl
    have e2 : evalUni (c :: t) x0 = c + x0 * evalUni t x0 := rfl
    have e3 : evalUni t (x0 + P * x1)
        = evalUni t x0 + P * (evalUni (derivUni t) x0 * x1) + P * P * k := by linarith
    rw [e1, e2, hd, e3]
    exact ⟨(x0 + P * x1) * k + x1 * (evalUni (derivUni t) x0 * x1), by ring⟩

theorem eu_map (k : ℤ) (g : UniPoly) (x : ℤ) :
    evalUni (g.map (fun c => k * c)) x = k * evalUni g x := by
  induction g with
  | nil =>
    show (0 : ℤ) = k * 0
    ring
  | cons c t ih =>
    show k * c + x * evalUni (t.map (fun c => k * c)) x = k * (c + x * evalUni t x)
    rw [ih]
    ring

theorem eb_aux (gs : BiPoly) (x y : ℤ) : ∀ (k : ℕ),
    evalBi (derivBiYAux k gs) x y = (k : ℤ) * evalBi gs x y + y * evalBi (derivBiY gs) x y := by
  induction gs with
  | nil =>
    intro k
    show (0 : ℤ) = (k : ℤ) * 0 + y * 0
    ring
  | cons g t ih =>
    intro k
    show evalUni (g.map (fun c => (k : ℤ) * c)) x + y * evalBi (derivBiYAux (k + 1) t) x y
      = (k : ℤ) * (evalUni g x + y * evalBi t x y) + y * evalBi (derivBiYAux 1 t) x y
    rw [eu_map, ih (k + 1), ih 1]
    push_cast
    ring

theorem taylor2 (P : ℤ) (F : BiPoly) (x0 x1 y0 y1 : ℤ) :
    P * P ∣ evalBi F (x0 + P * x1) (y0 + P * y1) -
      (evalBi F x0 y0 + P * (evalBi (derivBiX F) x0 y0 * x1 + evalBi (derivBiY F) x0 y0 * y1)) := by
  induction F with
  | nil =>
    show P * P ∣ (0 : ℤ) - (0 + P * (0 * x1 + 0 * y1))
    simp
  | cons g t ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨m, hm⟩ := taylor P g x0 x1
    have hY : evalBi (derivBiY (g :: t)) x0 y0 = evalBi t x0 y0 + y0 * evalBi (derivBiY t) x0 y0 := by
      show evalBi (derivBiYAux 1 t) x0 y0 = _
      rw [eb_aux]
      push_cast
      ring
    have hX : evalBi (derivBiX (g :: t)) x0 y0
        = evalUni (derivUni g) x0 + y0 * evalBi (derivBiX t) x0 y0 := rfl
    have e1 : evalBi (g :: t) (x0 + P * x1) (y0 + P * y1)
        = evalUni g (x0 + P * x1) + (y0 + P * y1) * evalBi t (x0 + P * x1) (y0 + P * y1) := rfl
    have e2 : evalBi (g :: t) x0 y0 = evalUni g x0 + y0 * evalBi t x0 y0 := rfl
    have e3 : evalBi t (x0 + P * x1) (y0 + P * y1) = evalBi t x0 y0
        + P * (evalBi (derivBiX t) x0 y0 * x1 + evalBi (derivBiY t) x0 y0 * y1) + P * P * k := by
      linarith
    have e4 : evalUni g (x0 + P * x1)
        = evalUni g x0 + P * (evalUni (derivUni g) x0 * x1) + P * P * m := by linarith
    rw [e1, e2, hY, hX, e3, e4]
    exact ⟨m + (y0 + P * y1) * k
      + y1 * (evalBi (derivBiX t) x0 y0 * x1 + evalBi (derivBiY t) x0 y0 * y1), by ring⟩

theorem key (P v w t : ℤ) (hP : P ≠ 0) (ht : P * P ∣ t - (v + P * w)) :
    P * P ∣ t ↔ (P ∣ v ∧ P ∣ v / P + w) := by
  have h1 : P * P ∣ t ↔ P * P ∣ v + P * w := by
    constructor
    · intro h
      have h2 := dvd_sub h ht
      simpa using h2
    · intro h
      have h2 := dvd_add ht h
      simpa using h2
  rw [h1]
  constructor
  · intro h
    have hv : P ∣ v := by
      have h2 : P ∣ v + P * w := Dvd.dvd.trans (dvd_mul_right P P) h
      have h3 := dvd_sub h2 (dvd_mul_right P w)
      simpa using h3
    refine ⟨hv, ?_⟩
    have e : v + P * w = P * (v / P + w) := by rw [mul_add, Int.mul_ediv_cancel' hv]
    rw [e] at h
    exact (mul_dvd_mul_iff_left hP).mp h
  · rintro ⟨hv, h⟩
    have e : v + P * w = P * (v / P + w) := by rw [mul_add, Int.mul_ediv_cancel' hv]
    rw [e]
    exact mul_dvd_mul_left P h

theorem len_filter (m : ℕ) (Q : ℕ → Prop) [DecidablePred Q] :
    ((List.range m).filter (fun x => decide (Q x))).length
      = ∑ x ∈ Finset.range m, if Q x then 1 else 0 := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih, Finset.sum_range_succ]
    by_cases h : Q n <;> simp [h]

theorem len_flatMap (m : ℕ) (g : ℕ → List ℕ) :
    ((List.range m).flatMap g).length = ∑ i ∈ Finset.range m, (g i).length := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih, Finset.sum_range_succ]
    simp

theorem upc (f : UniPoly) (m : ℕ) :
    uniPointCount f m
      = ∑ x ∈ Finset.range m, if evalUni f (x : ℤ) % (m : ℤ) = 0 then 1 else 0 := by
  show ((List.range m).filter
    (fun x => decide (evalUni f (Int.ofNat x) % Int.ofNat m = 0))).length = _
  exact len_filter m (fun x : ℕ => evalUni f (x : ℤ) % (m : ℤ) = 0)

theorem gbc (f : UniPoly) (p : ℕ) :
    greenberg2UniCount f p = ∑ x0 ∈ Finset.range p, ∑ x1 ∈ Finset.range p,
      if (evalUni f (x0 : ℤ) % (p : ℤ) = 0 ∧
        (evalUni f (x0 : ℤ) / (p : ℤ) + evalUni (derivUni f) (x0 : ℤ) * (x1 : ℤ)) % (p : ℤ) = 0)
      then 1 else 0 := by
  unfold greenberg2UniCount
  rw [len_flatMap]
  refine Finset.sum_congr rfl (fun x0 _ => ?_)
  exact len_filter p (fun x1 : ℕ => evalUni f (x0 : ℤ) % (p : ℤ) = 0 ∧
    (evalUni f (x0 : ℤ) / (p : ℤ) + evalUni (derivUni f) (x0 : ℤ) * (x1 : ℤ)) % (p : ℤ) = 0)

theorem bpc (F : BiPoly) (m : ℕ) :
    biPointCount F m = ∑ x ∈ Finset.range m, ∑ y ∈ Finset.range m,
      if evalBi F (x : ℤ) (y : ℤ) % (m : ℤ) = 0 then 1 else 0 := by
  unfold biPointCount
  rw [len_flatMap]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  exact len_filter m (fun y : ℕ => evalBi F (x : ℤ) (y : ℤ) % (m : ℤ) = 0)

theorem fiber_set (p : ℕ) (x0 : ℕ) (hx0 : x0 < p) :
    (Finset.range (p * p)).filter (fun x => x % p = x0)
      = (Finset.range p).image (fun x1 => x0 + p * x1) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨hx, hm⟩
    refine ⟨x / p, Nat.div_lt_of_lt_mul hx, ?_⟩
    rw [← hm]
    exact Nat.mod_add_div x p
  · rintro ⟨x1, hx1, rfl⟩
    refine ⟨?_, ?_⟩
    · have h := Nat.mul_le_mul_left p (Nat.succ_le_of_lt hx1)
      rw [Nat.mul_succ] at h
      linarith
    · rw [Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt hx0

theorem fiber_sum (p : ℕ) (hp : 0 < p) (g : ℕ → ℕ) :
    ∑ x ∈ Finset.range (p * p), g x
      = ∑ x0 ∈ Finset.range p, ∑ x1 ∈ Finset.range p, g (x0 + p * x1) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun x => x % p) (t := Finset.range p)
    (fun x _ => Finset.mem_range.mpr (Nat.mod_lt x hp))]
  refine Finset.sum_congr rfl (fun x0 hx0 => ?_)
  rw [fiber_set p x0 (Finset.mem_range.mp hx0), Finset.sum_image]
  intro a _ b _ h
  exact Nat.eq_of_mul_eq_mul_left hp (Nat.add_left_cancel h)

theorem uni_iff (f : UniPoly) (p : ℕ) (hp : 0 < p) (x0 x1 : ℕ) :
    evalUni f ((x0 + p * x1 : ℕ) : ℤ) % ((p * p : ℕ) : ℤ) = 0 ↔
      (evalUni f (x0 : ℤ) % (p : ℤ) = 0 ∧
        (evalUni f (x0 : ℤ) / (p : ℤ) + evalUni (derivUni f) (x0 : ℤ) * (x1 : ℤ)) % (p : ℤ) = 0) := by
  have hP : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne'
  have ht := taylor (p : ℤ) f (x0 : ℤ) (x1 : ℤ)
  have hk := key (p : ℤ) (evalUni f (x0 : ℤ)) (evalUni (derivUni f) (x0 : ℤ) * (x1 : ℤ))
    (evalUni f ((x0 : ℤ) + (p : ℤ) * (x1 : ℤ))) hP ht
  rw [← Int.dvd_iff_emod_eq_zero, ← Int.dvd_iff_emod_eq_zero, ← Int.dvd_iff_emod_eq_zero]
  push_cast
  exact hk

theorem bi_iff (F : BiPoly) (p : ℕ) (hp : 0 < p) (x0 x1 y0 y1 : ℕ) :
    evalBi F ((x0 + p * x1 : ℕ) : ℤ) ((y0 + p * y1 : ℕ) : ℤ) % ((p * p : ℕ) : ℤ) = 0 ↔
      (evalBi F (x0 : ℤ) (y0 : ℤ) % (p : ℤ) = 0 ∧
        (evalBi F (x0 : ℤ) (y0 : ℤ) / (p : ℤ) + (evalBi (derivBiX F) (x0 : ℤ) (y0 : ℤ) * (x1 : ℤ)
          + evalBi (derivBiY F) (x0 : ℤ) (y0 : ℤ) * (y1 : ℤ))) % (p : ℤ) = 0) := by
  have hP : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne'
  have ht := taylor2 (p : ℤ) F (x0 : ℤ) (x1 : ℤ) (y0 : ℤ) (y1 : ℤ)
  have hk := key (p : ℤ) (evalBi F (x0 : ℤ) (y0 : ℤ))
    (evalBi (derivBiX F) (x0 : ℤ) (y0 : ℤ) * (x1 : ℤ) + evalBi (derivBiY F) (x0 : ℤ) (y0 : ℤ) * (y1 : ℤ))
    (evalBi F ((x0 : ℤ) + (p : ℤ) * (x1 : ℤ)) ((y0 : ℤ) + (p : ℤ) * (y1 : ℤ))) hP ht
  rw [← Int.dvd_iff_emod_eq_zero, ← Int.dvd_iff_emod_eq_zero, ← Int.dvd_iff_emod_eq_zero]
  push_cast
  exact hk

theorem lin_one (p : ℕ) (hp : p.Prime) (q d : ℤ) (hd : d % (p : ℤ) ≠ 0) :
    (∑ x1 ∈ Finset.range p, if (q + d * (x1 : ℤ)) % (p : ℤ) = 0 then 1 else 0) = 1 := by
  have hf : Fact p.Prime := ⟨hp⟩
  have hd' : ((d : ℤ) : ZMod p) ≠ 0 := by
    intro h
    exact hd (Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp h))
  rw [← Finset.card_filter]
  have hs : (Finset.range p).filter (fun x1 : ℕ => (q + d * (x1 : ℤ)) % (p : ℤ) = 0)
      = {(-(q : ZMod p) * ((d : ZMod p))⁻¹).val} := by
    ext x1
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    have hc : ((q + d * (x1 : ℤ) : ℤ) : ZMod p) = (q : ZMod p) + (d : ZMod p) * (x1 : ZMod p) := by
      rw [Int.cast_add, Int.cast_mul, Int.cast_natCast]
    have hz : (q + d * (x1 : ℤ)) % (p : ℤ) = 0 ↔ (q : ZMod p) + (d : ZMod p) * (x1 : ZMod p) = 0 := by
      rw [← Int.dvd_iff_emod_eq_zero, ← ZMod.intCast_zmod_eq_zero_iff_dvd, hc]
    constructor
    · rintro ⟨hx, h⟩
      rw [hz] at h
      have h3 : (d : ZMod p) * (x1 : ZMod p) = -(q : ZMod p) := by linear_combination h
      have h2 : (x1 : ZMod p) = -(q : ZMod p) * ((d : ZMod p))⁻¹ := by
        calc (x1 : ZMod p) = ((d : ZMod p))⁻¹ * ((d : ZMod p) * (x1 : ZMod p)) := by
              rw [← mul_assoc, inv_mul_cancel₀ hd', one_mul]
          _ = -(q : ZMod p) * ((d : ZMod p))⁻¹ := by rw [h3]; ring
      rw [← h2, ZMod.val_cast_of_lt hx]
    · intro hx
      have hlt : x1 < p := by
        rw [hx]
        exact ZMod.val_lt _
      have h2 : (x1 : ZMod p) = -(q : ZMod p) * ((d : ZMod p))⁻¹ := by
        rw [hx, ZMod.natCast_zmod_val]
      refine ⟨hlt, hz.mpr ?_⟩
      rw [h2]
      have h4 := mul_inv_cancel₀ hd'
      linear_combination (-(q : ZMod p)) * h4
  rw [hs, Finset.card_singleton]

theorem lin_two (p : ℕ) (hp : p.Prime) (q a b : ℤ)
    (h : a % (p : ℤ) ≠ 0 ∨ b % (p : ℤ) ≠ 0) :
    (∑ x1 ∈ Finset.range p, ∑ y1 ∈ Finset.range p,
      if (q + (a * (x1 : ℤ) + b * (y1 : ℤ))) % (p : ℤ) = 0 then 1 else 0) = p := by
  rcases h with ha | hb
  · rw [Finset.sum_comm]
    have h1 : ∀ y1 ∈ Finset.range p, (∑ x1 ∈ Finset.range p,
        if (q + (a * (x1 : ℤ) + b * (y1 : ℤ))) % (p : ℤ) = 0 then 1 else 0) = 1 := by
      intro y1 _
      refine Eq.trans (Finset.sum_congr rfl (fun x1 _ => ?_)) (lin_one p hp (q + b * (y1 : ℤ)) a ha)
      have e : q + (a * (x1 : ℤ) + b * (y1 : ℤ)) = (q + b * (y1 : ℤ)) + a * (x1 : ℤ) := by ring
      rw [e]
    rw [Finset.sum_congr rfl h1]
    simp
  · have h1 : ∀ x1 ∈ Finset.range p, (∑ y1 ∈ Finset.range p,
        if (q + (a * (x1 : ℤ) + b * (y1 : ℤ))) % (p : ℤ) = 0 then 1 else 0) = 1 := by
      intro x1 _
      refine Eq.trans (Finset.sum_congr rfl (fun y1 _ => ?_)) (lin_one p hp (q + a * (x1 : ℤ)) b hb)
      have e : q + (a * (x1 : ℤ) + b * (y1 : ℤ)) = (q + a * (x1 : ℤ)) + b * (y1 : ℤ) := by ring
      rw [e]
    rw [Finset.sum_congr rfl h1]
    simp

theorem eval_x2 (x : ℤ) : evalUni polyX2 x = x * x := by
  show (0 : ℤ) + x * (0 + x * (1 + x * 0)) = x * x
  ring

theorem eval_x2p (p : ℕ) (x : ℤ) : evalUni (polyX2SubP p) x = x * x - (p : ℤ) := by
  show (-(p : ℤ)) + x * (0 + x * (1 + x * 0)) = x * x - (p : ℤ)
  ring

theorem part1a (p : ℕ) : sameSpecialFiber p polyX2 (polyX2SubP p) := by
  have h : (-(p : ℤ)) % (p : ℤ) = 0 := Int.emod_eq_zero_of_dvd (Dvd.intro (-1) (by ring))
  show [(0 : ℤ) % (p : ℤ), (0 : ℤ) % (p : ℤ), (1 : ℤ) % (p : ℤ)]
    = [(-(p : ℤ)) % (p : ℤ), (0 : ℤ) % (p : ℤ), (1 : ℤ) % (p : ℤ)]
  rw [h, Int.zero_emod]

theorem sq_dvd_iff (p : ℕ) (hp : p.Prime) (n x : ℕ) :
    p ^ n ∣ x * x ↔ p ^ ((n + 1) / 2) ∣ x := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · have hx0 : x ≠ 0 := hx.ne'
    have hxx : x * x ≠ 0 := mul_ne_zero hx0 hx0
    rw [hp.pow_dvd_iff_le_factorization hxx, hp.pow_dvd_iff_le_factorization hx0,
      Nat.factorization_mul hx0 hx0, Finsupp.add_apply]
    omega

theorem card_mult (d k : ℕ) (hd : 0 < d) :
    ((Finset.range (d * k)).filter (fun x => d ∣ x)).card = k := by
  have h : (Finset.range (d * k)).filter (fun x => d ∣ x)
      = (Finset.range k).image (fun y => d * y) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hx, y, rfl⟩
      exact ⟨y, lt_of_mul_lt_mul_left hx (Nat.zero_le d), rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(Nat.mul_lt_mul_left hd).mpr hy, dvd_mul_right d y⟩
  rw [h, Finset.card_image_of_injective _ (fun a b hab => Nat.eq_of_mul_eq_mul_left hd hab),
    Finset.card_range]

theorem part1b (p n : ℕ) (hp : p.Prime) : uniPointCount polyX2 (p ^ n) = p ^ (n / 2) := by
  rw [upc, ← Finset.card_filter]
  have hs : (Finset.range (p ^ n)).filter
        (fun x : ℕ => evalUni polyX2 (x : ℤ) % ((p ^ n : ℕ) : ℤ) = 0)
      = (Finset.range (p ^ ((n + 1) / 2) * p ^ (n / 2))).filter
        (fun x => p ^ ((n + 1) / 2) ∣ x) := by
    have e : p ^ ((n + 1) / 2) * p ^ (n / 2) = p ^ n := by
      rw [← pow_add]
      congr 1
      omega
    rw [e]
    refine Finset.filter_congr (fun x _ => ?_)
    rw [eval_x2, ← Int.dvd_iff_emod_eq_zero, ← sq_dvd_iff p hp n x]
    exact_mod_cast Iff.rfl
  rw [hs, card_mult _ _ (pow_pos hp.pos _)]

theorem part1c (p n : ℕ) (hp : p.Prime) (hn : 2 ≤ n) :
    uniPointCount (polyX2SubP p) (p ^ n) = 0 := by
  rw [upc]
  refine Finset.sum_eq_zero (fun x _ => ?_)
  rw [if_neg]
  intro hx
  rw [eval_x2p] at hx
  have h0 : ((p ^ n : ℕ) : ℤ) ∣ (x : ℤ) * (x : ℤ) - (p : ℤ) := Int.dvd_of_emod_eq_zero hx
  have h1 : ((p : ℤ) ^ 2) ∣ (x : ℤ) * (x : ℤ) - (p : ℤ) := by
    refine Dvd.dvd.trans ?_ h0
    push_cast
    exact pow_dvd_pow (p : ℤ) hn
  have h2 : (p : ℤ) ∣ (x : ℤ) * (x : ℤ) := by
    have h3 : (p : ℤ) ∣ (x : ℤ) * (x : ℤ) - (p : ℤ) :=
      Dvd.dvd.trans (Dvd.intro (p : ℤ) (by ring)) h1
    have h4 := dvd_add h3 (dvd_refl (p : ℤ))
    simpa using h4
  have h3 : p ∣ x * x := by exact_mod_cast h2
  have h4 : p ∣ x := (hp.dvd_mul.mp h3).elim id id
  obtain ⟨y, rfl⟩ := h4
  have h5 : ((p : ℤ) ^ 2) ∣ (p : ℤ) := by
    have h6 : ((p : ℤ) ^ 2) ∣ ((p * y : ℕ) : ℤ) * ((p * y : ℕ) : ℤ) :=
      ⟨(y : ℤ) * (y : ℤ), by push_cast; ring⟩
    have h7 := dvd_sub h6 h1
    simpa using h7
  have h8 : p ^ 2 ∣ p := by exact_mod_cast h5
  have h9 := Nat.le_of_dvd hp.pos h8
  have h10 := Nat.mul_le_mul_right p hp.two_le
  nlinarith [h9, h10, hp.two_le]

theorem part3a (p : ℕ) (f : UniPoly) (x0 x1 : ℤ) :
    evalUni f (x0 + (p : ℤ) * x1) % ((p * p : ℕ) : ℤ) =
      (evalUni f x0 + (p : ℤ) * (evalUni (derivUni f) x0 * x1)) % ((p * p : ℕ) : ℤ) := by
  have h := taylor (p : ℤ) f x0 x1
  have e : ((p * p : ℕ) : ℤ) = (p : ℤ) * (p : ℤ) := Nat.cast_mul p p
  rw [e]
  exact (Int.modEq_iff_dvd.mpr h).symm

theorem part3b (p : ℕ) (hp : 0 < p) (f : UniPoly) :
    uniPointCount f (p ^ 2) = greenberg2UniCount f p := by
  rw [upc, gbc, pow_two, fiber_sum p hp]
  refine Finset.sum_congr rfl (fun x0 _ => Finset.sum_congr rfl (fun x1 _ => ?_))
  exact if_congr (uni_iff f p hp x0 x1) rfl rfl

theorem part4a (p : ℕ) (hp : p.Prime) (f : UniPoly) (hs : isSmoothUniModP f p) :
    uniPointCount f (p ^ 2) = uniPointCount f p := by
  rw [upc, upc, pow_two, fiber_sum p hp.pos]
  refine Finset.sum_congr rfl (fun x0 hx0 => ?_)
  have hx0' := Finset.mem_range.mp hx0
  by_cases hv : evalUni f (x0 : ℤ) % (p : ℤ) = 0
  · rw [if_pos hv]
    have hd := hs x0 hx0' hv
    refine Eq.trans (Finset.sum_congr rfl (fun x1 _ => ?_))
      (lin_one p hp (evalUni f (x0 : ℤ) / (p : ℤ)) (evalUni (derivUni f) (x0 : ℤ)) hd)
    exact if_congr ((uni_iff f p hp.pos x0 x1).trans (and_iff_right hv)) rfl rfl
  · rw [if_neg hv]
    refine Finset.sum_eq_zero (fun x1 _ => ?_)
    rw [if_neg]
    intro h
    exact hv ((uni_iff f p hp.pos x0 x1).mp h).1

theorem part4b (p : ℕ) (hp : p.Prime) (F : BiPoly) (hs : isSmoothBiModP F p) :
    biPointCount F (p ^ 2) = p * biPointCount F p := by
  rw [bpc, bpc, pow_two]
  simp only [fiber_sum p hp.pos]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x0 hx0 => ?_)
  have hx0' := Finset.mem_range.mp hx0
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y0 hy0 => ?_)
  have hy0' := Finset.mem_range.mp hy0
  by_cases hv : evalBi F (x0 : ℤ) (y0 : ℤ) % (p : ℤ) = 0
  · rw [if_pos hv, mul_one]
    refine Eq.trans
      (Finset.sum_congr rfl (fun x1 _ => Finset.sum_congr rfl (fun y1 _ => ?_)))
      (lin_two p hp (evalBi F (x0 : ℤ) (y0 : ℤ) / (p : ℤ)) (evalBi (derivBiX F) (x0 : ℤ) (y0 : ℤ))
        (evalBi (derivBiY F) (x0 : ℤ) (y0 : ℤ)) (hs x0 y0 hx0' hy0' hv))
    exact if_congr ((bi_iff F p hp.pos x0 x1 y0 y1).trans (and_iff_right hv)) rfl rfl
  · rw [if_neg hv, mul_zero]
    refine Finset.sum_eq_zero (fun x1 _ => Finset.sum_eq_zero (fun y1 _ => ?_))
    rw [if_neg]
    intro h
    exact hv ((bi_iff F p hp.pos x0 x1 y0 y1).mp h).1

theorem main' : 
    (∀ p n : Nat, IsPrimeNat p → 2 ≤ n →
      sameSpecialFiber p polyX2 (polyX2SubP p) ∧
      uniPointCount polyX2 (p ^ n) = p ^ (n / 2) ∧
      uniPointCount (polyX2SubP p) (p ^ n) = 0) ∧
    (∀ p n : Nat, IsPrimeNat p → 2 ≤ n →
      ∀ L : UniPoly → Int,
        (∀ f g : UniPoly, sameSpecialFiber p f g → L f = L g) →
        ¬ (∀ f : UniPoly, L f = Int.ofNat (uniPointCount f (p ^ n)))) ∧
    (∀ (p : Nat) (f : UniPoly), 1 ≤ p →
      (∀ x0 x1 : Int,
        evalUni f (x0 + Int.ofNat p * x1) % Int.ofNat (p * p) =
          (evalUni f x0 + Int.ofNat p * (evalUni (derivUni f) x0 * x1)) % Int.ofNat (p * p)) ∧
      uniPointCount f (p ^ 2) = greenberg2UniCount f p) ∧
    (∀ (p : Nat), IsPrimeNat p →
      (∀ f : UniPoly, isSmoothUniModP f p →
        uniPointCount f (p ^ 2) = uniPointCount f p) ∧
      (∀ F : BiPoly, isSmoothBiModP F p →
        biPointCount F (p ^ 2) = p * biPointCount F p))
    := by
  refine ⟨fun p n hp hn => ?_, fun p n hp hn L hL hall => ?_, fun p f hp => ?_, fun p hp => ?_⟩
  · have hp' := prime_of p hp
    exact ⟨part1a p, part1b p n hp', part1c p n hp' hn⟩
  · have hp' := prime_of p hp
    have e := hL _ _ (part1a p)
    rw [hall, hall, part1b p n hp', part1c p n hp' hn] at e
    have e2 : p ^ (n / 2) = 0 := Int.ofNat.inj e
    exact (pow_pos hp'.pos _).ne' e2
  · exact ⟨fun x0 x1 => part3a p f x0 x1, part3b p hp f⟩
  · have hp' := prime_of p hp
    exact ⟨fun f hs => part4a p hp' f hs, fun F hs => part4b p hp' F hs⟩

end OMA.MO301959

theorem OMA.solution : type_of% @OMA.S_mo_301959.main := by
  exact OMA.MO301959.main'
