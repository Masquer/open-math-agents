import OMAReductions.R_Erdos151_erdos_151_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.Linarith
import Mathlib.Data.List.Chain
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-
# Cubic Pfaffian braces

We prove the stronger two-way classification needed by the parent:
the graph is Heawood or contains two vertex-disjoint squares.
The four-subdivision alternative is unnecessary.

This formalizes the cubic case of the structure theorem of Robertson,
Seymour and Thomas (https://arxiv.org/abs/math/9911268), with the
square argument of Gorsky, Johanni and Wiederrecht
(https://arxiv.org/abs/2408.08128, §3).

We adapt our local proof of McCuaig's cubic det-extremal brace theorem
(Even dicycles, J. Graph Theory 35 (2000), 46–68), retaining the Fano
model in Outcome. Removal proves the signed structural alternatives.
Realize transports the signing and expansion across an enumeration,
recovers the explicit Heawood labeling, and realizes the two rectangles
as disjoint cycle copies. Cubicity excludes a shared column.
-/
-- Source: https://lefttosolve.com/p/Erdos151.erdos_151.variants.cliqueFree_four.R1.H1.R2.H2.R1.H1.R1.H2.R1.H1/agent.txt (via LTS Wiki)

namespace CubicBrace
open Finset Equiv
open scoped Classical

variable {k : ℕ} (adj : Fin k → Fin k → Prop)

/-- Hall's theorem with some rows prescribed. In any test set that contains
a free row, expansion of its free part already pays for the prescribed rows. -/
lemma extend (D : Finset (Fin k)) (p : Fin k → Fin k)
    (hp : Set.InjOn p D) (hedge : ∀ i ∈ D, adj i (p i))
    (expand : ∀ S : Finset (Fin k), 1 ≤ S.card → S.card + D.card ≤ k →
      S.card + D.card ≤ (univ.filter fun j => ∃ i ∈ S, adj i j).card) :
    ∃ σ : Perm (Fin k), (∀ i, adj i (σ i)) ∧ ∀ i ∈ D, σ i = p i := by
  let r := fun i j => adj i j ∧ (i ∈ D → j = p i)
  have hall : ∀ A : Finset (Fin k),
      A.card ≤ (univ.filter fun j => ∃ i ∈ A, r i j).card := by
    intro A
    by_cases h : A ⊆ D
    · exact card_le_card_of_injOn p (fun i hi =>
        mem_filter.mpr ⟨mem_univ _, i, hi, hedge i (h hi), fun _ => rfl⟩)
        (hp.mono h)
    obtain ⟨x, hx, hn⟩ := not_subset.mp h
    have hpos : 1 ≤ (A \ D).card := card_pos.mpr ⟨x, mem_sdiff.mpr ⟨hx, hn⟩⟩
    have len : (A \ D).card + D.card = (A ∪ D).card := by
      rw [← card_sdiff_add_card_eq_card (subset_union_right (s₁ := A) (s₂ := D))]
      have hsd : (A ∪ D) \ D = A \ D := by ext; simp; tauto
      rw [hsd]
    have upper : (A \ D).card + D.card ≤ k := by
      rw [len]
      simpa using card_le_univ (A ∪ D)
    calc
      A.card ≤ (A \ D).card + D.card := len.symm ▸ card_le_card subset_union_left
      _ ≤ _ := expand _ hpos upper
      _ ≤ _ := by
        apply card_le_card
        intro j hj
        obtain ⟨hj, i, hi, hij⟩ := mem_filter.mp hj
        obtain ⟨ha, hd⟩ := mem_sdiff.mp hi
        exact mem_filter.mpr ⟨hj, i, ha, hij, fun h' => (hd h').elim⟩
  obtain ⟨f, hf, hr⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective r).mp (by
    convert hall using 1
    exact iff_of_eq (by congr!))
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, rfl⟩),
    fun i => (hr i).1, fun i => (hr i).2⟩

def Expands : Prop :=
  ∀ S : Finset (Fin k), 1 ≤ S.card → S.card + 2 ≤ k →
    S.card + 2 ≤ (univ.filter fun j => ∃ i ∈ S, adj i j).card

lemma extendTwo (he : Expands adj) {a b u v : Fin k}
    (hab : a ≠ b) (huv : u ≠ v) (hau : adj a u) (hbv : adj b v) :
    ∃ σ : Perm (Fin k), (∀ i, adj i (σ i)) ∧ σ a = u ∧ σ b = v := by
  let p := fun i : Fin k => if i = a then u else v
  have hp : Set.InjOn p (↑({a,b} : Finset (Fin k))) := by
    intro i hi j hj
    simp only [mem_coe, mem_insert, mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp [p, *, Ne.symm]
  have hm : ∀ i ∈ ({a,b} : Finset (Fin k)), adj i (p i) := by
    simp [p, hab.symm, hau, hbv]
  obtain ⟨σ, hσ, hs⟩ := extend adj {a,b} p hp hm (by rw [card_pair hab]; exact he)
  exact ⟨σ, hσ, by simpa [p] using hs a (by simp),
    by simpa [p, hab.symm] using hs b (by simp)⟩

end CubicBrace

namespace CubicBrace
open Finset Equiv

variable {n : ℕ} {r : Fin n → Fin n → Prop}

private lemma triple_sign {w : Fin n → Fin n → ℤˣ} {s : ℤˣ}
    (h : ∀ π : Perm (Fin n), (∀ i, r i (π i)) → Perm.sign π * ∏ i, w i (π i) = s)
    (a b c : Perm (Fin n)) (ha : ∀ i, r i (a i)) (hb : ∀ i, r i (b i)) (hc : ∀ i, r i (c i)) :
    (Perm.sign a * Perm.sign b * Perm.sign c) *
      ∏ i, (w i (a i) * w i (b i) * w i (c i)) = s * s * s := by
  rw [prod_mul_distrib, prod_mul_distrib]
  exact Eq.trans (by ac_rfl) (congrArg₂ (· * ·) (congrArg₂ (· * ·) (h a ha) (h b hb)) (h c hc))

lemma triple_obstruction {w : Fin n → Fin n → ℤˣ} {s : ℤˣ}
    (h : ∀ π : Perm (Fin n), (∀ i, r i (π i)) → Perm.sign π * ∏ i, w i (π i) = s)
    (a b c d e f : Perm (Fin n))
    (ha : ∀ i, r i (a i)) (hb : ∀ i, r i (b i)) (hc : ∀ i, r i (c i))
    (hd : ∀ i, r i (d i)) (he : ∀ i, r i (e i)) (hf : ∀ i, r i (f i))
    (rows : ∀ i, List.Perm [a i, b i, c i] [d i, e i, f i])
    (ne : Perm.sign a * Perm.sign b * Perm.sign c ≠ Perm.sign d * Perm.sign e * Perm.sign f) :
    False := by
  have heq : (∏ i, w i (a i) * w i (b i) * w i (c i)) =
      ∏ i, w i (d i) * w i (e i) * w i (f i) := by
    apply prod_congr rfl
    intro i _
    simpa [mul_assoc] using ((rows i).map (w i)).prod_eq
  have eq := (triple_sign h a b c ha hb hc).trans (triple_sign h d e f hd he hf).symm
  rw [heq] at eq
  exact ne (mul_right_cancel eq)

/-- Cyclic incidence presentation of the Fano plane, plus a nonincident pair. -/
def heawoodPlus (i j : Fin 7) : Prop :=
  j = i ∨ j = i + 1 ∨ j = i + 3 ∨ (i = 0 ∧ j = 2)

instance (i j : Fin 7) : Decidable (heawoodPlus i j) := by unfold heawoodPlus; infer_instance

lemma plus_obstruction {w : Fin 7 → Fin 7 → ℤˣ} {s : ℤˣ}
    (h : ∀ π : Perm (Fin 7), (∀ i, heawoodPlus i (π i)) → Perm.sign π * ∏ i, w i (π i) = s) :
    False := by
  let a : Perm (Fin 7) := swap 2 3 * swap 3 4 * swap 4 5 * swap 5 6
  let b : Perm (Fin 7) := swap 0 2 * swap 1 4 * swap 2 5 * swap 4 5
  let c : Perm (Fin 7) := swap 0 3 * swap 3 6
  let d : Perm (Fin 7) := 1
  let e : Perm (Fin 7) := swap 0 2 * swap 1 4 * swap 2 3 * swap 3 6 * swap 4 5
  let f : Perm (Fin 7) := swap 0 3 * swap 2 5 * swap 3 4 * swap 5 6
  refine triple_obstruction h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

/-- Row and column relabeling changes the common sign by a constant. -/
lemma relabel_signing {r' : Fin n → Fin n → Prop} {w : Fin n → Fin n → ℤˣ} {s : ℤˣ}
    (h : ∀ π : Perm (Fin n), (∀ i, r i (π i)) → Perm.sign π * ∏ i, w i (π i) = s)
    (R C : Perm (Fin n)) (embed : ∀ i j, r' i j → r (R i) (C j)) :
    ∃ t : ℤˣ, ∀ π : Perm (Fin n), (∀ i, r' i (π i)) →
      Perm.sign π * ∏ i, w (R i) (C (π i)) = t := by
  refine ⟨(Perm.sign C * Perm.sign R⁻¹)⁻¹ * s, ?_⟩
  intro π hp
  let τ := C * π * R⁻¹
  have ht (i : Fin n) : τ (R i) = C (π i) := by simp [τ]
  have ok : ∀ i, r i (τ i) := by
    intro i
    obtain ⟨j, rfl⟩ := R.surjective i
    rw [ht]
    exact embed _ _ (hp j)
  rw [← h τ ok, ← Equiv.prod_comp R (fun i => w i (τ i))]
  simp only [ht]
  rw [eq_inv_mul_iff_mul_eq, show Perm.sign τ = _ from Perm.sign_mul _ _, map_mul]
  ac_rfl

def fano (i j : Fin 7) : Prop := j = i ∨ j = i + 1 ∨ j = i + 3

instance (i j : Fin 7) : Decidable (fano i j) := by unfold fano; infer_instance

private lemma normalize_nonedge (z : Fin 7) (hz : ¬fano 0 z) :
    ∃ R C : Perm (Fin 7), R 0 = 0 ∧ C 2 = z ∧ ∀ i j, fano i j → fano (R i) (C j) := by
  have options : ∀ z : Fin 7, ¬fano 0 z → z = 2 ∨ z = 4 ∨ z = 5 ∨ z = 6 := by decide
  rcases options z hz with rfl | rfl | rfl | rfl
  · exact ⟨1, 1, by decide⟩
  · exact ⟨swap 2 3 * swap 4 6, swap 2 4 * swap 5 6, by decide⟩
  · exact ⟨swap 1 5 * swap 4 6, swap 2 5 * swap 4 6, by decide⟩
  · exact ⟨swap 1 5 * swap 2 3, swap 2 6 * swap 4 5, by decide⟩

/-- The Heawood incidence relation cannot be enlarged at all while retaining a
signing. This treats the finite obstruction in Robertson et al., Lemma 6.7. -/
lemma fano_maximal {g : Fin 7 → Fin 7 → Prop} (sub : ∀ i j, fano i j → g i j)
    {w : Fin 7 → Fin 7 → ℤˣ} {s : ℤˣ}
    (h : ∀ π : Perm (Fin 7), (∀ i, g i (π i)) → Perm.sign π * ∏ i, w i (π i) = s) :
    ∀ a b, g a b → fano a b := by
  intro a b hab
  by_contra hbad
  have translate (i j : Fin 7) (hij : fano i j) : fano (a + i) (a + j) := by
    unfold fano at *
    rcases hij with rfl | rfl | rfl <;> simp [add_assoc]
  have hz : ¬fano 0 (b - a) := by
    intro h'
    exact hbad (by simpa [add_sub_cancel] using translate _ _ h')
  obtain ⟨R, C, hr, hc, iso⟩ := normalize_nonedge _ hz
  have emb : ∀ i j, heawoodPlus i j → g ((Equiv.addLeft a * R) i) ((Equiv.addLeft a * C) j) := by
    intro i j hij
    change g (a + R i) (a + C j)
    rcases hij with h' | h' | h' | ⟨rfl, rfl⟩
    · exact sub _ _ (translate _ _ (iso _ _ (.inl h')))
    · exact sub _ _ (translate _ _ (iso _ _ (.inr (.inl h'))))
    · exact sub _ _ (translate _ _ (iso _ _ (.inr (.inr h'))))
    · simpa [hr, hc] using hab
  obtain ⟨_, h'⟩ := relabel_signing h _ _ emb
  exact plus_obstruction (w := fun i j => w ((Equiv.addLeft a * R) i) ((Equiv.addLeft a * C) j)) h'

end CubicBrace

namespace CubicBrace
open Finset Equiv
open scoped Classical

variable {k n : ℕ} (adj : Fin k → Fin k → Prop)

/-- Paths representing a graph in the host. This includes the conformal
subdivisions of Robertson, Seymour and Thomas §1. We require disjoint
interiors only for independent edges since only those can be simultaneously
selected. This also lets us route through a split branch vertex. The auxiliary bijection pairs branch rows with branch
columns in index order. On every subdivided edge it pairs successive internal
vertices, starting at the first internal column. Elsewhere it is the outside
perfect matching. Its branch pairs need not be edges. -/
structure Model (r : Fin n → Fin n → Prop) where
  e : Fin n → Fin k
  inj : Function.Injective e
  ρ : Perm (Fin k)
  path : Fin n → Fin n → List (Fin k)
  off : ∀ x, x ∉ Set.range e → adj x (ρ x)
  chain : ∀ i j, r i j →
    (e i :: (path i j ++ [e j])).IsChain (fun x y => adj x (ρ y))
  simple : ∀ i j, r i j → (path i j).Nodup
  inner : ∀ i j, r i j → ∀ x ∈ path i j, x ∉ Set.range e
  separate : ∀ i j a b, r i j → r a b → ∀ x ∈ path i j, x ∈ path a b → i = a ∨ j = b


/-- A signing is Pfaffian here if the determinant terms on the
support have a common sign after weighting each entry. -/
def Pfaffian : Prop :=
  ∃ (w : Fin k → Fin k → ℤˣ) (s : ℤˣ), ∀ π : Perm (Fin k), (∀ i, adj i (π i)) →
    Perm.sign π * ∏ i, w i (π i) = s

def score (w : Fin k → Fin k → ℤˣ) (σ : Perm (Fin k)) :=
  Perm.sign σ * ∏ i, w i (σ i)

/-- Normalize each row by its weight on the background permutation.
Weights on missing entries may be arbitrary units. -/
def leg (w : Fin k → Fin k → ℤˣ) (ρ : Perm (Fin k)) (x y : Fin k) :=
  w x (ρ y) / w x (ρ x)

def pathWeight (w : Fin k → Fin k → ℤˣ) (ρ : Perm (Fin k)) (x y : Fin k) :
    List (Fin k) → ℤˣ
  | [] => leg w ρ x y
  | z :: L => (-1) * leg w ρ x z * pathWeight w ρ z y L

lemma pathWeight_append (w : Fin k → Fin k → ℤˣ) (ρ : Perm (Fin k))
    (x y z : Fin k) (L K : List (Fin k)) :
    pathWeight w ρ x y (L ++ z :: K) =
      (-1) * pathWeight w ρ x z L * pathWeight w ρ z y K := by
  induction L generalizing x with
  | nil => rfl
  | cons u L ih =>
    rw [List.cons_append,pathWeight,ih,pathWeight]
    ac_rfl

lemma score_swap (w : Fin k → Fin k → ℤˣ) (ρ σ : Perm (Fin k)) {x y z : Fin k}
    (ne : x ≠ z) (hx : σ x = ρ y) (hz : σ z = ρ z) :
    score w (σ * swap x z) =
      score w σ * ((-1) * leg w ρ x z * leg w ρ z y / leg w ρ x y) := by
  let f := fun i => w i ((σ * swap x z) i)
  let g := fun i => w i (σ i)
  have prod : (∏ i, f i) / ∏ i, g i = (w x (ρ z) / w x (ρ y)) * leg w ρ z y := by
    rw [← prod_div_distrib,← prod_subset (subset_univ ({x,z} : Finset (Fin k))) ?_,prod_pair ne]
    · simp [f,g,hx,hz,leg]
    · intro i _ h
      have d := not_or.mp (mem_insert.not.mp h)
      simp [f,g,swap_apply_of_ne_of_ne d.1 (mem_singleton.not.mp d.2)]
  have q : w x (ρ z) / w x (ρ y) = leg w ρ x z / leg w ρ x y := by
    simp [leg,div_div_div_cancel_right]
  rw [q,div_eq_iff_eq_mul] at prod
  change Perm.sign (σ * swap x z) * (∏ i, f i) = (Perm.sign σ * ∏ i, g i) * _
  rw [prod,map_mul,Perm.sign_swap ne]
  simp only [div_eq_mul_inv]
  ac_rfl

/-- Replace a virtual edge by a path, switching from the internal pairs to
the other edges of the path. Each internal pair costs one transposition
and a change of edge weight on the newly assigned row. -/
lemma route (w : Fin k → Fin k → ℤˣ) (ρ σ : Perm (Fin k)) (x y : Fin k) (L : List (Fin k))
    (h : (x :: (L ++ [y])).IsChain (fun u v => adj u (ρ v)))
    (hd : (x :: L).Nodup) (hx : σ x = ρ y) (hl : ∀ u ∈ L, σ u = ρ u) :
    ∃ τ : Perm (Fin k), score w τ = score w σ * (pathWeight w ρ x y L / leg w ρ x y) ∧
      (∀ u ∈ x :: L, adj u (τ u)) ∧ ∀ u ∉ x :: L, τ u = σ u := by
  induction L generalizing σ x with
  | nil =>
    refine ⟨σ, by simp [pathWeight], ?_, fun _ _ => rfl⟩
    simp only [List.mem_singleton, forall_eq, hx]
    exact (List.isChain_cons_cons.mp h).1
  | cons z L ih =>
    obtain ⟨hxz, htail⟩ := List.isChain_cons_cons.mp h
    obtain ⟨hn, hd⟩ := List.nodup_cons.mp hd
    obtain ⟨hne, hnl⟩ := not_or.mp (List.mem_cons.not.mp hn)
    have hz := hl z (by simp)
    have rest : ∀ u ∈ L, (σ * swap x z) u = ρ u := by
      intro u hu
      have ux : u ≠ x := by rintro rfl; contradiction
      have uz : u ≠ z := by rintro rfl; exact (List.nodup_cons.mp hd).1 hu
      rw [Perm.mul_apply, swap_apply_of_ne_of_ne ux uz, hl _ (by simp [hu])]
    obtain ⟨τ, ht, ok, fixed⟩ := ih (σ * swap x z) z htail hd (by simp [hx]) rest
    refine ⟨τ, ?_, ?_, ?_⟩
    · rw [ht,score_swap w ρ σ hne hx hz,pathWeight,mul_assoc,
        div_mul_eq_mul_div,mul_assoc ((-1) * leg _ _ _ _),mul_div_cancel]
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · rw [fixed _ hn, Perm.mul_apply, swap_apply_left, hz]
        exact hxz
      exact ok _ hu
    · intro u hu
      obtain ⟨ux, hu⟩ := not_or.mp (List.mem_cons.not.mp hu)
      rw [fixed _ hu, Perm.mul_apply, swap_apply_of_ne_of_ne ux
        (fun e => hu (List.mem_cons.mpr (.inl e)))]

variable {adj} {r : Fin n → Fin n → Prop}

/-- Process any remaining set of virtual edges of a branch matching. -/
lemma Model.routeMany (M : Model adj r) (w : Fin k → Fin k → ℤˣ) (π : Perm (Fin n)) (hp : ∀ i, r i (π i))
    (S : Finset (Fin n)) (σ : Perm (Fin k))
    (branch : ∀ i ∈ S, σ (M.e i) = M.ρ (M.e (π i)))
    (internal : ∀ i ∈ S, ∀ x ∈ M.path i (π i), σ x = M.ρ x)
    (done : ∀ x, x ∉ S.image M.e → adj x (σ x)) :
    ∃ τ : Perm (Fin k), (∀ x, adj x (τ x)) ∧
      score w τ = score w σ * ∏ i ∈ S,
        pathWeight w M.ρ (M.e i) (M.e (π i)) (M.path i (π i)) / leg w M.ρ (M.e i) (M.e (π i)) := by
  induction S using Finset.induction_on generalizing σ with
  | empty => exact ⟨σ, fun x => done x (by simp), by simp⟩
  | @insert a S ha ih =>
    have outside (i : Fin n) (hi : i ∈ S) :
        M.e i ∉ M.e a :: M.path a (π a) := by
      intro h
      rcases List.mem_cons.mp h with h | h
      · exact ha (M.inj h ▸ hi)
      exact M.inner _ _ (hp a) _ h ⟨i, rfl⟩
    have hd : (M.e a :: M.path a (π a)).Nodup :=
      List.nodup_cons.mpr ⟨fun h => M.inner _ _ (hp a) _ h ⟨a, rfl⟩, M.simple _ _ (hp a)⟩
    obtain ⟨σ', hs, ok, fixed⟩ := route adj w M.ρ σ _ _ _ (M.chain _ _ (hp a)) hd
      (branch _ (mem_insert_self ..)) (internal _ (mem_insert_self ..))
    have b : ∀ i ∈ S, σ' (M.e i) = M.ρ (M.e (π i)) := by
      intro i hi
      rw [fixed _ (outside i hi), branch i (mem_insert_of_mem hi)]
    have t : ∀ i ∈ S, ∀ x ∈ M.path i (π i), σ' x = M.ρ x := by
      intro i hi x hx
      rw [fixed, internal i (mem_insert_of_mem hi) x hx]
      intro h
      rcases List.mem_cons.mp h with h | h
      · exact M.inner _ _ (hp i) _ hx ⟨a, h.symm⟩
      have eq : i = a := (M.separate _ _ _ _ (hp i) (hp a) x hx h).elim id (fun h => π.injective h)
      exact ha (eq ▸ hi)
    have d : ∀ x, x ∉ S.image M.e → adj x (σ' x) := by
      intro x hx
      by_cases h : x ∈ M.e a :: M.path a (π a)
      · exact ok x h
      rw [fixed _ h]
      apply done
      rw [image_insert, mem_insert]
      exact fun h' => h'.elim (fun e => h (List.mem_cons.mpr (.inl e))) hx
    obtain ⟨τ, hτ, he⟩ := ih σ' b t d
    exact ⟨τ, hτ, by rw [he, hs, prod_insert ha, mul_assoc]⟩

lemma Model.liftMatching (M : Model adj r) (w : Fin k → Fin k → ℤˣ) (π : Perm (Fin n)) (hp : ∀ i, r i (π i)) :
    ∃ τ : Perm (Fin k), (∀ x, adj x (τ x)) ∧
      score w τ = score w M.ρ * Perm.sign π * ∏ i,
        pathWeight w M.ρ (M.e i) (M.e (π i)) (M.path i (π i)) := by
  let f := Equiv.ofInjective M.e M.inj
  let σ := M.ρ * π.extendDomain f
  have fixed (x : Fin k) (hx : x ∉ Set.range M.e) : σ x = M.ρ x := by
    simp only [σ, Perm.mul_apply, Perm.extendDomain_apply_not_subtype π f hx]
  have b (i : Fin n) (_ : i ∈ univ) : σ (M.e i) = M.ρ (M.e (π i)) :=
    congrArg M.ρ (Perm.extendDomain_apply_image π f i)
  obtain ⟨τ, hτ, he⟩ := M.routeMany w π hp univ σ b
    (fun i _ x hx => fixed x (M.inner _ _ (hp i) x hx)) (by
      intro x hx
      have h : x ∉ Set.range M.e := fun ⟨i, hi⟩ => hx (mem_image.mpr ⟨i, mem_univ i, hi⟩)
      rw [fixed _ h]
      exact M.off x h)
  have prod : (∏ i, w i (σ i)) / (∏ i, w i (M.ρ i)) =
      ∏ i, leg w M.ρ (M.e i) (M.e (π i)) := by
    rw [← prod_div_distrib,← prod_subset (subset_univ (univ.image M.e)) ?_,
      prod_image M.inj.injOn]
    · exact prod_congr rfl fun i hi => by rw [b i hi]; rfl
    · intro x _ hx
      have h : x ∉ Set.range M.e := fun ⟨i, hi⟩ => hx (mem_image.mpr ⟨i, mem_univ i, hi⟩)
      simp [fixed _ h]
  have initial : score w σ = score w M.ρ * Perm.sign π *
      ∏ i, leg w M.ρ (M.e i) (M.e (π i)) := by
    rw [div_eq_iff_eq_mul] at prod
    rw [score,score,prod,show Perm.sign σ = _ from Perm.sign_mul _ _,Perm.sign_extendDomain]
    ac_rfl
  exact ⟨τ,hτ,by rw [he,initial,prod_div_distrib,mul_assoc,mul_div_cancel]⟩

/-- Every edge occurs once in the three even permutations and once in the
three odd ones. No assignment of edge signs can erase the discrepancy. -/
lemma obstruction33 (w : Fin 3 → Fin 3 → ℤˣ) (s : ℤˣ)
    (h : ∀ π : Perm (Fin 3), Perm.sign π * ∏ i, w i (π i) = s) : False := by
  let a : Perm (Fin 3) := swap 0 1
  let b : Perm (Fin 3) := swap 1 2
  let c : Perm (Fin 3) := swap 0 2
  refine triple_obstruction (r := fun _ _ => True) (fun π _ => h π) 1 (a*b) (b*a) a b c
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

/-- Multiplying the row-normalized weights along a model path and
paying one transposition per internal pair induces a Pfaffian signing. -/
lemma Model.transfer (M : Model adj r) {w : Fin k → Fin k → ℤˣ} {s : ℤˣ}
    (hs : ∀ π : Perm (Fin k), (∀ i, adj i (π i)) → score w π = s)
    (π : Perm (Fin n)) (hp : ∀ i, r i (π i)) :
    Perm.sign π * ∏ i, pathWeight w M.ρ (M.e i) (M.e (π i)) (M.path i (π i)) =
      (score w M.ρ)⁻¹ * s := by
  obtain ⟨τ,hτ,e⟩ := M.liftMatching w π hp
  rw [eq_inv_mul_iff_mul_eq,← mul_assoc,← e,hs _ hτ]

lemma Model.signing (M : Model adj r) (hs : Pfaffian adj) : Pfaffian r := by
  obtain ⟨w,s,h⟩ := hs
  exact ⟨fun i j => pathWeight w M.ρ (M.e i) (M.e j) (M.path i j),
    _,M.transfer (w := w) (s := s) h⟩


/-- The forbidden subdivision direction of Little's theorem for a
Pfaffian host. No assumption on the size or degrees of the host is needed. -/
lemma noK33 (hs : Pfaffian adj)
    (M : Model adj (fun _ _ : Fin 3 => True)) : False := by
  obtain ⟨w, s, h⟩ := M.signing hs
  exact obstruction33 w s fun π => h π (fun _ => trivial)

/-- No routes for even one additional edge can coexist with routes
for all Heawood incidences under the independent-edge disjointness rule. -/
lemma noHeawoodExtension {g : Fin 7 → Fin 7 → Prop} (hs : Pfaffian adj)
    (M : Model adj g) (sub : ∀ i j, fano i j → g i j) :
    ∀ i j, g i j → fano i j := by
  obtain ⟨w, s, h⟩ := M.signing hs
  exact fano_maximal sub h

end CubicBrace

namespace CubicBrace
open Finset Equiv
open scoped Classical

variable {k : ℕ} {adj : Fin k → Fin k → Prop}

/-- Even for large row sets, the neighborhood cannot be covered by just one
extra column unless the proposed cover already exhausts the columns. -/
lemma escapeCover (he : Expands adj)
    (hc : ∀ j, (univ.filter fun i => adj i j).card = 3)
    (ρ : Perm (Fin k)) (A C : Finset (Fin k)) (ha : A.Nonempty)
    (small : C.card ≤ A.card + 1) (miss : ∃ z, z ∉ C) :
    ∃ i ∈ A, ∃ j ∉ C, adj i (ρ j) := by
  by_contra! bad
  by_cases h : A.card + 2 ≤ k
  · have incl : (univ.filter fun j => ∃ i ∈ A, adj i j) ⊆ C.image ρ := by
      intro j hj
      obtain ⟨_, i, hi, hij⟩ := mem_filter.mp hj
      refine mem_image.mpr ⟨ρ.symm j, ?_, ρ.apply_symm_apply j⟩
      by_contra hn
      exact bad i hi _ hn (by simpa using hij)
    have upper := (card_le_card incl).trans card_image_le
    have lower := he A (card_pos.mpr ha) h
    omega
  obtain ⟨z, hz⟩ := miss
  have incl : (univ.filter fun i => adj i (ρ z)) ⊆ Aᶜ := by
    intro i hi
    exact mem_compl.mpr fun ia => bad i ia z hz (mem_filter.mp hi).2
  have sz := card_le_card incl
  rw [hc, card_compl, Fintype.card_fin] at sz
  omega

/-- Alternating-path augmentation (Robertson, Seymour and Thomas 4.1).
B indexes the subgraph, with columns indexed through ρ. Outside B the pairs
(x, ρ x) are the given matching. The path starts in X and reaches a column
of B outside T without touching B internally. T can be any small cover, so
we need not specify the subgraph edges. -/
lemma augment (he : Expands adj)
    (hc : ∀ j, (univ.filter fun i => adj i j).card = 3)
    (ρ : Perm (Fin k)) (B X T : Finset (Fin k))
    (off : ∀ x ∉ B, adj x (ρ x)) (sub : X ⊆ B) (hx : X.Nonempty)
    (small : T.card ≤ X.card + 1) (miss : ∃ z ∈ B, z ∉ T) :
    ∃ a ∈ X, ∃ y ∈ B, y ∉ T ∧ ∃ L : List (Fin k), L.Nodup ∧
      (∀ x ∈ L, x ∉ B ∧ adj x (ρ x)) ∧
      (a :: (L ++ [y])).IsChain (fun u v => adj u (ρ v)) := by
  let R := fun u v => adj u (ρ v)
  let Reach := fun (S : Finset (Fin k)) (x : Fin k) =>
    ∃ a ∈ X, ∃ L : List (Fin k), (L ++ [x]).Nodup ∧
      (∀ u ∈ L, u ∈ S) ∧ (a :: (L ++ [x])).IsChain R
  let good := fun S => Disjoint S B ∧ ∀ x ∈ S, Reach S x
  have base : (univ.filter good).Nonempty := ⟨∅, by simp [good]⟩
  obtain ⟨S, hs, maxS⟩ := exists_max_image _ Finset.card base
  obtain ⟨dis, paths⟩ := (mem_filter.mp hs).2
  have dx : Disjoint S X := dis.mono_right sub
  have size : (S ∪ T).card ≤ (S ∪ X).card + 1 := by
    rw [card_union_of_disjoint dx]
    have := card_union_le S T
    omega
  obtain ⟨z, zb, zt⟩ := miss
  have nz : z ∉ S ∪ T := by
    rw [mem_union, not_or]
    exact ⟨fun zs => disjoint_left.mp dis zs zb, zt⟩
  obtain ⟨i, hi, y, hy, edge⟩ := escapeCover he hc ρ (S ∪ X) (S ∪ T)
    (hx.mono subset_union_right) size ⟨z, nz⟩
  obtain ⟨ys, yt⟩ := not_or.mp (mem_union.not.mp hy)
  have reach : Reach S y := by
    rcases mem_union.mp hi with hi | hi
    · obtain ⟨a, ha, L, hd, hl, chain⟩ := paths i hi
      have inside : ∀ u ∈ L ++ [i], u ∈ S := by
        intro u hu
        rcases List.mem_append.mp hu with h | h
        · exact hl u h
        · simpa [List.mem_singleton.mp h] using hi
      refine ⟨a, ha, L ++ [i], ?_, inside, ?_⟩
      · rw [List.nodup_append_comm, List.singleton_append, List.nodup_cons]
        exact ⟨fun h => ys (inside y h), hd⟩
      · have c : ((a :: L) ++ [i]).IsChain R := chain
        have e : ([i] ++ [y]).IsChain R := List.isChain_pair.mpr edge
        exact c.append_overlap e (by simp)
    · exact ⟨i, hi, [], by simp, by simp, List.isChain_pair.mpr edge⟩
  have yb : y ∈ B := by
    by_contra hn
    have bigger : good (insert y S) := by
      refine ⟨disjoint_insert_left.mpr ⟨hn, dis⟩, ?_⟩
      intro x h
      have old : Reach S x := (mem_insert.mp h).elim (fun eq => eq.symm ▸ reach) (paths x)
      obtain ⟨a, ha, L, hd, hl, chain⟩ := old
      exact ⟨a, ha, L, hd, fun u hu => mem_insert_of_mem (hl u hu), chain⟩
    have hle := maxS _ (mem_filter.mpr ⟨mem_univ _, bigger⟩)
    rw [card_insert_of_notMem ys] at hle
    omega
  obtain ⟨a, ha, L, hd, hl, chain⟩ := reach
  refine ⟨a, ha, y, yb, yt, L, (List.nodup_append.mp hd).1, ?_, chain⟩
  intro x xi
  have h := disjoint_left.mp dis (hl x xi)
  exact ⟨h, off x h⟩

end CubicBrace

namespace CubicBrace
open Finset Equiv
open scoped Classical

variable {k : ℕ} {adj : Fin k → Fin k → Prop}

/-- A Heawood copy with no subdivided edge saturates each of its rows.
Expansion and column degree then force it to be the entire host. -/
lemma bareHeawood (hr : ∀ i, (univ.filter (adj i)).card = 3)
    (hc : ∀ j, (univ.filter fun i => adj i j).card = 3)
    (he : Expands adj) (M : Model adj fano)
    (bare : ∀ i j, fano i j → M.path i j = []) : k = 7 := by
  let A := univ.image M.e
  have full (i : Fin 7) :
      univ.filter (adj (M.e i)) = (univ.filter (fano i)).image (M.ρ ∘ M.e) := by
    symm
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
      have hij := (mem_filter.mp hj).2
      have c := M.chain i j hij
      rw [bare i j hij] at c
      exact mem_filter.mpr ⟨mem_univ _, (List.isChain_pair (R := fun x y => adj x (M.ρ y))).mp c⟩
    · have deg : ∀ i, (univ.filter (fano i)).card = 3 := by decide
      rw [hr, card_image_of_injective _ (M.ρ.injective.comp M.inj), deg]
  have all : A = univ := by
    by_contra h
    have missing : ∃ z, z ∉ A := by
      by_contra! h'
      exact h (eq_univ_of_forall h')
    have pos : A.Nonempty := ⟨M.e 0, mem_image.mpr ⟨0, mem_univ _, rfl⟩⟩
    obtain ⟨i, hi, j, hj, hij⟩ := escapeCover he hc M.ρ A A pos (by omega) missing
    obtain ⟨x, _, rfl⟩ := mem_image.mp hi
    have hmem : M.ρ j ∈ univ.filter (adj (M.e x)) := mem_filter.mpr ⟨mem_univ _, hij⟩
    rw [full x] at hmem
    obtain ⟨y, _, hy⟩ := mem_image.mp hmem
    exact hj (mem_image.mpr ⟨y, mem_univ _, M.ρ.injective hy⟩)
  have sz := congrArg Finset.card all
  simp only [A, card_image_of_injective _ M.inj, card_univ, Fintype.card_fin] at sz
  exact sz.symm

/-- Retain any chosen set of old routes, and add one route provided
it does not intersect an independent retained route. -/
lemma Model.detour {n : ℕ} {F : Fin n → Fin n → Prop} (M : Model adj F) (r : Fin n → Fin n → Prop)
    (sub : ∀ i j, r i j → F i j)
    {a b : Fin n} (missing : ¬ r a b) (L : List (Fin k))
    (simple : L.Nodup) (inner : ∀ x ∈ L, x ∉ Set.range M.e)
    (path : (M.e a :: (L ++ [M.e b])).IsChain (fun u v => adj u (M.ρ v)))
    (h : ∀ i j, r i j → a ≠ i → b ≠ j → ∀ x ∈ L, x ∉ M.path i j) :
    ∃ N : Model adj (fun i j => r i j ∨ (i = a ∧ j = b)), N.ρ = M.ρ ∧ N.e = M.e ∧
      N.path a b = L ∧ ∀ i j, r i j → N.path i j = M.path i j := by
  let g := fun i j => r i j ∨ (i = a ∧ j = b)
  let P := fun i j => if r i j then M.path i j else L
  have split (i j) (hij : g i j) :
      (r i j ∧ P i j = M.path i j) ∨ (i = a ∧ j = b ∧ P i j = L) := by
    rcases hij with hij | ⟨rfl, rfl⟩
    · exact .inl ⟨hij, if_pos hij⟩
    · exact .inr ⟨rfl, rfl, if_neg missing⟩
  have sep (i j u v) (hij : g i j) (huv : g u v)
      (x) (hx : x ∈ P i j) (hy : x ∈ P u v) : i = u ∨ j = v := by
    rcases split i j hij with ⟨f, p⟩ | ⟨rfl, rfl, p⟩ <;>
      rcases split u v huv with ⟨f', q⟩ | ⟨rfl, rfl, q⟩ <;> rw [p] at hx <;> rw [q] at hy
    · exact M.separate _ _ _ _ (sub _ _ f) (sub _ _ f') _ hx hy
    · by_contra! ne
      exact h _ _ f ne.1.symm ne.2.symm x hy hx
    · by_contra! ne
      exact h _ _ f' ne.1 ne.2 x hx hy
    · exact .inl rfl
  let bigger : Model adj g := {
    e := M.e
    inj := M.inj
    ρ := M.ρ
    path := P
    off := M.off
    chain := by
      intro i j hij
      rcases split i j hij with ⟨f, p⟩ | ⟨rfl, rfl, p⟩ <;> rw [p]
      · exact M.chain _ _ (sub _ _ f)
      · exact path
    simple := by
      intro i j hij
      rcases split i j hij with ⟨f, p⟩ | ⟨rfl, rfl, p⟩ <;> rw [p]
      · exact M.simple _ _ (sub _ _ f)
      · exact simple
    inner := by
      intro i j hij
      rcases split i j hij with ⟨f, p⟩ | ⟨rfl, rfl, p⟩ <;> rw [p]
      · exact M.inner _ _ (sub _ _ f)
      · exact inner
    separate := sep }
  exact ⟨bigger, rfl, rfl, if_neg missing, fun _ _ h => if_pos h⟩

/-- A path that could represent a missing incidence must intersect the
interior of some independent incidence. Prefixes and suffixes shared with
incident paths do not count. -/
lemma forcedOverlap (hs : Pfaffian adj) (M : Model adj fano)
    {a b : Fin 7} (missing : ¬ fano a b) (L : List (Fin k))
    (simple : L.Nodup) (inner : ∀ x ∈ L, x ∉ Set.range M.e)
    (path : (M.e a :: (L ++ [M.e b])).IsChain (fun u v => adj u (M.ρ v))) :
    ∃ i j, fano i j ∧ a ≠ i ∧ b ≠ j ∧ ∃ x ∈ L, x ∈ M.path i j := by
  by_contra! h
  obtain ⟨bigger,_⟩ := M.detour fano (fun _ _ f => f) missing L simple inner path h
  exact missing (noHeawoodExtension hs bigger (fun _ _ f => .inl f) a b (.inr ⟨rfl, rfl⟩))

end CubicBrace

namespace CubicBrace
open Finset Equiv
open scoped Classical

variable {k : ℕ} {adj : Fin k → Fin k → Prop}

/-- Add 0–2 but omit the middle incidence on the path 0–1–1–2.
Even this smaller graph has no signing. -/
def corner (i j : Fin 7) : Prop := heawoodPlus i j ∧ ¬ (i = 1 ∧ j = 1)

instance (i j : Fin 7) : Decidable (corner i j) := by unfold corner; infer_instance

lemma corner_obstruction {w : Fin 7 → Fin 7 → ℤˣ} {s : ℤˣ}
    (h : ∀ π : Perm (Fin 7), (∀ i, corner i (π i)) → Perm.sign π * ∏ i, w i (π i) = s) :
    False := by
  let a : Perm (Fin 7) := swap 1 2 * swap 2 3 * swap 3 4 * swap 4 5
  let b : Perm (Fin 7) := swap 0 1 * swap 1 2 * swap 2 3 * swap 3 6
  let c : Perm (Fin 7) := swap 0 2 * swap 1 4 * swap 2 5 * swap 4 5
  let d : Perm (Fin 7) := swap 1 2 * swap 2 5
  let e : Perm (Fin 7) := swap 0 1 * swap 1 2 * swap 2 3 * swap 3 4
  let f : Perm (Fin 7) := swap 0 2 * swap 1 4 * swap 2 3 * swap 3 6 * swap 4 5
  refine triple_obstruction h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

private lemma normalize_corner (a b : Fin 7) (h : fano 0 b ∧ fano a b ∧ fano a 2) :
    ∃ R C : Perm (Fin 7), R 0 = 0 ∧ C 2 = 2 ∧ R 1 = a ∧ C 1 = b ∧
      ∀ i j, fano i j → fano (R i) (C j) := by
  have opts : ∀ a b, fano 0 b ∧ fano a b ∧ fano a 2 →
      (a = 1 ∧ b = 1) ∨ (a = 2 ∧ b = 3) ∨ (a = 6 ∧ b = 0) := by decide
  rcases opts a b h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨1, 1, by decide⟩
  · exact ⟨swap 1 2 * swap 3 5, swap 1 3 * swap 4 5, by decide⟩
  · exact ⟨swap 1 6 * swap 4 5, swap 0 1 * swap 4 6, by decide⟩

private lemma flag_iso {c d : Fin 7} (hcd : ¬ fano c d) :
    ∃ R C : Perm (Fin 7), R 0 = c ∧ C 2 = d ∧ ∀ i j, fano (R i) (C j) ↔ fano i j := by
  have translate (i j : Fin 7) : fano (c+i) (c+j) ↔ fano i j := by
    simp [fano, add_assoc]
  have hz : ¬fano 0 (d-c) := fun h => hcd (by simpa using (translate _ _).mpr h)
  obtain ⟨R,C,hR,hC,sub⟩ := normalize_nonedge _ hz
  have eq (i : Fin 7) : (univ.filter (fano i)).image C = univ.filter (fano (R i)) := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      exact mem_filter.mpr ⟨mem_univ _, sub i j (mem_filter.mp hj).2⟩
    · have size : ∀ i, (univ.filter (fano i)).card = 3 := by decide
      rw [card_image_of_injective _ C.injective, size, size]
  refine ⟨Equiv.addLeft c * R, Equiv.addLeft c * C, by simp [hR], by simp [hC], ?_⟩
  intro i j
  change fano (c+R i) (c+C j) ↔ _
  rw [translate]
  refine ⟨fun h => ?_, sub i j⟩
  have hj : C j ∈ univ.filter (fano (R i)) := mem_filter.mpr ⟨mem_univ _, h⟩
  rw [← eq] at hj
  obtain ⟨u,hu,he⟩ := mem_image.mp hj
  exact C.injective he ▸ (mem_filter.mp hu).2

lemma noCorner {a b c d : Fin 7} (hab : fano a b) (hcb : fano c b)
    (had : fano a d) (hcd : ¬ fano c d)
    {g : Fin 7 → Fin 7 → Prop} (sub : ∀ i j, fano i j → ¬(i = a ∧ j = b) → g i j)
    (extra : g c d) (hs : Pfaffian adj) (M : Model adj g) : False := by
  obtain ⟨R,C,hr,hc,iso⟩ := flag_iso hcd
  obtain ⟨u,rfl⟩ := R.surjective a
  obtain ⟨v,rfl⟩ := C.surjective b
  obtain ⟨P,Q,hp,hq,hu,hv,sub'⟩ := normalize_corner u v
    ⟨(iso _ _).mp (by rw [hr]; exact hcb), (iso _ _).mp hab,
      (iso _ _).mp (by rw [hc]; exact had)⟩
  have emb : ∀ i j, corner i j → g ((R*P) i) ((C*Q) j) := by
    rintro i j ⟨h,n⟩
    simp only [Perm.mul_apply]
    rcases show fano i j ∨ (i = 0 ∧ j = 2) from
        (by unfold fano; unfold heawoodPlus at h; simpa only [or_assoc] using h) with f | ⟨rfl,rfl⟩
    · refine sub _ _ ((iso _ _).mpr (sub' i j f)) ?_
      rintro ⟨h₁,h₂⟩
      exact n ⟨P.injective ((R.injective h₁).trans hu.symm),
        Q.injective ((C.injective h₂).trans hv.symm)⟩
    · rw [hp,hq,hr,hc]
      exact extra
  obtain ⟨w,s,H⟩ := M.signing hs
  obtain ⟨_,bad⟩ := relabel_signing H _ _ emb
  exact corner_obstruction (w := fun i j => w ((R*P) i) ((C*Q) j)) bad

end CubicBrace

namespace CubicBrace
open Equiv Finset
open scoped Classical

variable {k : ℕ} {adj : Fin k → Fin k → Prop}

namespace Model

variable {n : ℕ} {F : Fin n → Fin n → Prop} (M : Model adj F)

/-- Unlike the weaker condition in Model, a subdivision has disjoint
interiors even for two incidences at the same point. -/
def Strict : Prop := ∀ i j a b, F i j → F a b →
  ∀ x ∈ M.path i j, x ∈ M.path a b → i = a ∧ j = b

/-- P says which incidences we may travel through. Vertices outside the
subdivision are always available, whereas branch vertices are forbidden. -/
def Allowed (P : Fin n → Fin n → Prop) (x : Fin k) : Prop :=
  x ∉ Set.range M.e ∧ ∀ i j, F i j → x ∈ M.path i j → P i j

def Via (P : Fin n → Fin n → Prop) (x y : Fin k) : Prop :=
  ∃ L : List (Fin k), (∀ z ∈ L, M.Allowed P z) ∧
    (x :: (L ++ [y])).IsChain (fun u v => adj u (M.ρ v))

variable {M} {P Q : Fin n → Fin n → Prop} {x y z : Fin k}

lemma allowed_on (strict : M.Strict) {a b : Fin n} (hab : F a b)
    (hx : x ∈ M.path a b) (ok : P a b) : M.Allowed P x := by
  refine ⟨M.inner _ _ hab x hx, ?_⟩
  intro i j hij hi
  obtain ⟨rfl,rfl⟩ := strict _ _ _ _ hab hij x hx hi
  exact ok

lemma Via.mono (h : M.Via P x y) (sub : ∀ i j, P i j → Q i j) : M.Via Q x y := by
  obtain ⟨L,hl,hc⟩ := h
  exact ⟨L, fun z hz => ⟨(hl z hz).1, fun i j f h' => sub i j ((hl z hz).2 i j f h')⟩, hc⟩

lemma Via.join (h : M.Via P x y) (hy : M.Allowed P y) (h' : M.Via P y z) :
    M.Via P x z := by
  obtain ⟨L,hl,c⟩ := h
  obtain ⟨K,hk,d⟩ := h'
  refine ⟨L ++ y :: K, ?_, ?_⟩
  · intro u hu
    rcases List.mem_append.mp hu with h | h
    · exact hl u h
    rcases List.mem_cons.mp h with rfl | h
    · exact hy
    exact hk u h
  · have c' : ((x :: L) ++ [y]).IsChain (fun u v => adj u (M.ρ v)) := c
    have d' : ([y] ++ (K ++ [z])).IsChain (fun u v => adj u (M.ρ v)) := d
    simpa using c'.append_overlap d' (by simp)

/-- Erase loops while preserving the order of the surviving internal
vertices. This matters when different portions of the walk may only
use different parts of the subdivision. -/
lemma eraseLoops {α : Type} {R : α → α → Prop} {u v : α} {L : List α}
    (p : (u :: (L ++ [v])).IsChain R) :
    ∃ S, S.Sublist L ∧ S.Nodup ∧ (u :: (S ++ [v])).IsChain R := by
  induction L generalizing u with
  | nil => exact ⟨[], .refl _, by simp, p⟩
  | cons z L ih =>
    obtain ⟨e,c⟩ := List.isChain_cons_cons.mp p
    obtain ⟨K,sub,hd,d⟩ := ih c
    by_cases h : z ∈ K
    · obtain ⟨A,B,rfl⟩ := List.mem_iff_append.mp h
      have tail : (z :: (B ++ [v])).IsChain R := by
        rw [List.append_assoc, List.cons_append, ← List.cons_append] at d
        exact d.right_of_append
      exact ⟨z :: B, ((List.sublist_append_right ..).trans sub).cons z,
        (List.nodup_append.mp hd).2.1, List.isChain_cons_cons.mpr ⟨e,tail⟩⟩
    · exact ⟨z :: K, sub.cons_cons z, hd.cons h, List.isChain_cons_cons.mpr ⟨e,d⟩⟩

lemma Via.simple (h : M.Via P x y) :
    ∃ L : List (Fin k), L.Nodup ∧ (∀ z ∈ L, M.Allowed P z) ∧
      (x :: (L ++ [y])).IsChain (fun u v => adj u (M.ρ v)) := by
  obtain ⟨L,hl,c⟩ := h
  obtain ⟨S,sub,nd,p⟩ := eraseLoops c
  exact ⟨S,nd,fun _ h => hl _ (sub.subset h),p⟩

lemma segments (strict : M.Strict) {a b : Fin n} (hab : F a b)
    (hx : x ∈ M.path a b) (ok : P a b) :
    M.Via P (M.e a) x ∧ M.Via P x (M.e b) := by
  have c := M.chain _ _ hab
  have good : ∀ u ∈ M.path a b, M.Allowed P u := fun _ hu => allowed_on strict hab hu ok
  obtain ⟨A,B,eq⟩ := List.mem_iff_append.mp hx
  rw [eq] at good c
  have d : (((M.e a :: A) ++ [x]) ++ (B ++ [M.e b])).IsChain
      (fun u v => adj u (M.ρ v)) := by simpa using c
  have e : ((M.e a :: A) ++ (x :: (B ++ [M.e b]))).IsChain
      (fun u v => adj u (M.ρ v)) := by simpa using c
  exact ⟨⟨A,fun _ hu => good _ (List.mem_append_left _ hu),d.left_of_append⟩,
    ⟨B,fun _ hu => good _ (by simp [hu]),e.right_of_append⟩⟩

/-- A route that only borrows interiors at its own ends forces incidence. -/
lemma Via.incident {M : Model adj fano} {a b : Fin 7} (h : M.Via (fun i j => i = a ∨ j = b) (M.e a) (M.e b))
    (hs : Pfaffian adj) : fano a b := by
  by_contra bad
  obtain ⟨L,hd,hl,c⟩ := h.simple
  obtain ⟨i,j,f,hi,hj,u,hu,h'⟩ := forcedOverlap hs M bad L hd (fun _ h => (hl _ h).1) c
  exact ((hl u hu).2 i j f h').elim (Ne.symm hi) (Ne.symm hj)

end Model
end CubicBrace

namespace CubicBrace.Model
open Finset Equiv
open scoped Classical
variable {k : ℕ} {adj : Fin k → Fin k → Prop} {M : Model adj fano}

/-- The old route a–b can itself be used, because the obstruction
survives its deletion. This avoids having to reroute a branch vertex. -/
lemma Via.corner {a b c d : Fin 7} (hab : fano a b) (hcb : fano c b) (had : fano a d)
    (h : M.Via (fun i j => i = c ∨ j = d ∨ (i = a ∧ j = b)) (M.e c) (M.e d))
    (hs : Pfaffian adj) : fano c d := by
  by_contra bad
  obtain ⟨L,hd,hl,path⟩ := h.simple
  let r := fun i j => fano i j ∧ ¬(i = a ∧ j = b)
  have sep : ∀ i j, r i j → c ≠ i → d ≠ j → ∀ x ∈ L, x ∉ M.path i j := by
    intro i j hij hi hj x hx hx'
    rcases (hl x hx).2 i j hij.1 hx' with h' | h' | h'
    · exact hi h'.symm
    · exact hj h'.symm
    · exact hij.2 h'
  obtain ⟨N,_⟩ := M.detour r (fun _ _ f => f.1) (fun h => bad h.1) L hd
    (fun _ h => (hl _ h).1) path sep
  exact noCorner hab hcb had bad (fun _ _ f e => .inl ⟨f,e⟩) (.inr ⟨rfl,rfl⟩) hs N

/-- An internal pair of a–b can escape to a different column, using
only that incidence and interiors in the destination column. -/
def Exit (M : Model adj fano) (a b : Fin 7) (x : Fin k) : Prop :=
  ∃ d, d ≠ b ∧ M.Via (fun i j => (i = a ∧ j = b) ∨ j = d) x (M.e d)

/-- If x has an exit, the only row which can enter it directly is a.
Otherwise c–b, a–d, and c–d are all forced, a rectangle. -/
lemma Exit.unique {a b c : Fin 7} {x : Fin k} (out : M.Exit a b x)
    (strict : M.Strict) (hs : Pfaffian adj) (hab : fano a b) (hx : x ∈ M.path a b)
    (entry : M.Via (fun i _ => i = c) (M.e c) x) : c = a := by
  obtain ⟨d,ne,exit⟩ := out
  have hcb : fano c b := by
    have ok : a = c ∨ b = b := .inr rfl
    exact ((entry.mono (Q := fun i j => i = c ∨ j = b) (fun _ _ h => .inl h)).join
      (allowed_on strict hab hx ok) (segments strict hab hx ok).2).incident hs
  have had : fano a d := by
    have ok : a = a ∨ b = d := .inl rfl
    have pref := (segments (P := fun i j => i = a ∨ j = d) strict hab hx ok).1
    exact (pref.join (allowed_on strict hab hx ok)
      (exit.mono (fun _ _ h => h.imp_left And.left))).incident hs
  have hcd : fano c d := by
    refine Via.corner (M := M) hab hcb had ?_ hs
    exact (entry.mono (Q := fun i j => i = c ∨ j = d ∨ (i = a ∧ j = b))
      (fun _ _ h => .inl h)).join (allowed_on strict hab hx (.inr (.inr ⟨rfl,rfl⟩)))
      (exit.mono (fun _ _ h => .inr h.symm))
  exact (by decide : ∀ a b c d, fano a b → fano c b → fano a d → fano c d → d ≠ b → c = a)
    a b c d hab hcb had hcd ne

end CubicBrace.Model

namespace CubicBrace
open Finset Equiv
open scoped Classical

variable {k : ℕ} {adj : Fin k → Fin k → Prop}

/-- Apply expansion on the opposite side by taking complementary sets. -/
lemma reverseExpansion (he : Expands adj)
    (hc : ∀ j, (univ.filter fun i => adj i j).card = 3) (ρ : Perm (Fin k)) :
    Expands (fun i j => adj j (ρ i)) := by
  intro S hS bound
  let N := univ.filter fun j => ∃ i ∈ S, adj j (ρ i)
  change S.card + 2 ≤ N.card
  by_contra! h
  have pos : Nᶜ.Nonempty := card_pos.mp (by rw [card_compl, Fintype.card_fin]; omega)
  have sz : Sᶜ.card ≤ Nᶜ.card + 1 := by
    rw [card_compl, card_compl, Fintype.card_fin]; omega
  obtain ⟨z,hz⟩ := card_pos.mp hS
  obtain ⟨i,hi,j,hj,e⟩ := escapeCover he hc ρ Nᶜ Sᶜ pos sz ⟨z,by simpa⟩
  exact mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _,j,by simpa using hj,e⟩)

namespace Model
variable {n : ℕ} {F : Fin n → Fin n → Prop} [DecidableRel F] (M : Model adj F)

def ground : Finset (Fin k) := univ.filter fun x =>
  x ∈ Set.range M.e ∨ ∃ i j, F i j ∧ x ∈ M.path i j

lemma branch_mem (a : Fin n) : M.e a ∈ M.ground :=
  mem_filter.mpr ⟨mem_univ _, .inl ⟨a,rfl⟩⟩

variable {M} {x y : Fin k}

lemma path_mem {a b : Fin n} (hab : F a b) (hx : x ∈ M.path a b) :
    x ∈ M.ground := mem_filter.mpr ⟨mem_univ _, .inr ⟨a,b,hab,hx⟩⟩

lemma outside (hx : x ∉ M.ground) : M.Allowed (fun _ _ => False) x :=
  ⟨fun h => hx (mem_filter.mpr ⟨mem_univ _, .inl h⟩),
    fun _ _ f h => hx (path_mem f h)⟩

lemma degDual (ρ : Perm (Fin k)) (hr : ∀ i, (univ.filter (adj i)).card = 3) :
    ∀ j, (univ.filter fun i => adj j (ρ i)).card = 3 := by
  intro j
  have eq : (univ.filter fun i => adj j (ρ i)).image ρ = univ.filter (adj j) := by
    ext u
    obtain ⟨v,rfl⟩ := ρ.surjective u
    simp [ρ.injective.eq_iff]
  rw [← card_image_of_injective _ ρ.injective, eq, hr]

/-- Incoming version of the augmentation lemma, keeping the same index
for both partners of each off-subdivision matching edge. -/
lemma incoming (hr : ∀ i, (univ.filter (adj i)).card = 3)
    (hc : ∀ j, (univ.filter fun i => adj i j).card = 3) (he : Expands adj)
    (X : Finset (Fin k)) (sub : X ⊆ M.ground) (pos : X.Nonempty)
    (a : Fin n) (miss : ∃ z ∈ M.ground, z ∉ insert (M.e a) X) :
    ∃ x ∈ X, ∃ y ∈ M.ground, y ∉ insert (M.e a) X ∧ M.Via (fun _ _ => False) y x := by
  obtain ⟨x,hx,y,hy,ne,L,_,hl,c⟩ := augment (reverseExpansion he hc M.ρ) (degDual M.ρ hr) 1
    M.ground X (insert (M.e a) X) (fun u hu => M.off u (outside hu).1)
    sub pos (card_insert_le ..) miss
  refine ⟨x,hx,y,hy,ne,L.reverse,fun u hu => outside (hl _ (List.mem_reverse.mp hu)).1,?_⟩
  have h : (x :: (L ++ [y])).reverse.IsChain (fun u v => adj u (M.ρ v)) :=
    List.isChain_reverse.mpr c
  simpa using h

/-- If there is any subdivision at all, escape the set of all internal
pairs in one column, avoiding that column's branch vertex as well. -/
lemma firstExit {M : Model adj fano} (strict : M.Strict)
    (hc : ∀ j, (univ.filter fun i => adj i j).card = 3) (he : Expands adj)
    {u b : Fin 7} (hub : fano u b) (h : M.path u b ≠ []) :
    ∃ a x, fano a b ∧ x ∈ M.path a b ∧ M.Exit a b x := by
  let X := univ.filter fun x => ∃ a, fano a b ∧ x ∈ M.path a b
  have sub : X ⊆ M.ground := by
    intro x hx
    obtain ⟨_,f,p⟩ := (mem_filter.mp hx).2
    exact path_mem f p
  obtain ⟨w,L,hw⟩ := List.exists_cons_of_ne_nil h
  have pos : X.Nonempty := ⟨w,mem_filter.mpr ⟨mem_univ _,u,hub,by simp [hw]⟩⟩
  have miss : ∃ z ∈ M.ground, z ∉ insert (M.e b) X := by
    refine ⟨M.e (b+1), M.branch_mem _, ?_⟩
    rw [mem_insert, not_or]
    refine ⟨fun h => (by decide : ∀ i : Fin 7, i+1 ≠ i) _ (M.inj h), ?_⟩
    intro hx
    obtain ⟨a,f,p⟩ := (mem_filter.mp hx).2
    exact M.inner a b f _ p ⟨_,rfl⟩
  obtain ⟨x,hx,y,hy,ne,K,_,hk,c⟩ := augment he hc M.ρ M.ground X (insert (M.e b) X)
    (fun z hz => M.off z (outside hz).1) sub pos (card_insert_le ..) miss
  obtain ⟨a,f,p⟩ := (mem_filter.mp hx).2
  refine ⟨a,x,f,p,?_⟩
  have via : M.Via (fun _ _ => False) x y := ⟨K,fun z hz => outside (hk z hz).1,c⟩
  obtain ⟨ny,nx⟩ := not_or.mp (mem_insert.not.mp ne)
  rcases (mem_filter.mp hy).2 with ⟨d,rfl⟩ | ⟨i,d,hid,py⟩
  · exact ⟨d,fun h => ny (congrArg M.e h),via.mono (fun _ _ h => h.elim)⟩
  · have hdb : d ≠ b := by
      rintro rfl
      exact nx (mem_filter.mpr ⟨mem_univ _,i,hid,py⟩)
    let P := fun s t => (s = a ∧ t = b) ∨ t = d
    have ok : P i d := .inr rfl
    exact ⟨d,hdb,(via.mono (Q := P) (fun _ _ h => h.elim)).join
      (allowed_on strict hid py ok) (segments (P := P) strict hid py ok).2⟩

end Model
end CubicBrace

namespace CubicBrace.Model
open Finset Equiv
open scoped Classical
variable {k : ℕ} {adj : Fin k → Fin k → Prop} {M : Model adj fano}

/-- Propagate the exit property backwards along an ear within one row.
If the incident columns differ, simply follow the old path to its end. -/
lemma Exit.backward {a b t : Fin 7} {x y : Fin k} (out : M.Exit a b x)
    (strict : M.Strict) (hab : fano a b) (hx : x ∈ M.path a b)
    (via : M.Via (fun _ _ => False) y x) : M.Exit a t y := by
  by_cases h : t = b
  · subst t
    obtain ⟨d,ne,h⟩ := out
    let P := fun i j => (i = a ∧ j = b) ∨ j = d
    exact ⟨d,ne,(via.mono (Q := P) (fun _ _ f => f.elim)).join
      (allowed_on strict hab hx (.inl ⟨rfl,rfl⟩)) h⟩
  · let P := fun i j => (i = a ∧ j = t) ∨ j = b
    have ok : P a b := .inr rfl
    exact ⟨b,Ne.symm h,(via.mono (Q := P) (fun _ _ f => f.elim)).join
      (allowed_on strict hab hx ok) (segments (P := P) strict hab hx ok).2⟩

/-- A backward-closed set of internal pairs on one row cannot be
entered only from that row. Expansion gives an incoming ear from
outside the set and outside the row's branch vertex. -/
lemma emptyInterior {n : ℕ} {F : Fin n → Fin n → Prop} [DecidableRel F]
    {M : Model adj F} (strict : M.Strict) (hr : ∀ i, (univ.filter (adj i)).card = 3)
    (hc : ∀ j, (univ.filter fun i => adj i j).card = 3) (he : Expands adj)
    {a b : Fin n} {w : Fin k} (hab : F a b) (hw : w ∈ M.path a b)
    (other : ∃ i, i ≠ a) (P : Fin n → Fin k → Prop)
    (unique : ∀ {t c x}, P t x → F a t → x ∈ M.path a t →
      M.Via (fun i _ => i = c) (M.e c) x → c = a)
    (back : ∀ {t u x y}, P t x → F a t → x ∈ M.path a t →
      F a u → y ∈ M.path a u → M.Via (fun _ _ => False) y x → P u y) :
    ¬ P b w := by
  obtain ⟨z,hz⟩ := other
  intro out
  let X := univ.filter fun x => ∃ t, F a t ∧ x ∈ M.path a t ∧ P t x
  have sub : X ⊆ M.ground := by
    intro x hx
    obtain ⟨_,f,p,_⟩ := (mem_filter.mp hx).2
    exact path_mem f p
  have pos : X.Nonempty := ⟨w,mem_filter.mpr ⟨mem_univ _,b,hab,hw,out⟩⟩
  have miss : ∃ z ∈ M.ground, z ∉ insert (M.e a) X := by
    refine ⟨M.e z, M.branch_mem _, ?_⟩
    rw [mem_insert, not_or]
    refine ⟨fun h => hz (M.inj h), ?_⟩
    intro hx
    obtain ⟨t,f,p,_⟩ := (mem_filter.mp hx).2
    exact M.inner a t f _ p ⟨_,rfl⟩
  obtain ⟨x,hx,y,hy,ne,via⟩ := incoming hr hc he X sub pos a miss
  obtain ⟨t,f,p,ex⟩ := (mem_filter.mp hx).2
  obtain ⟨ny,nx⟩ := not_or.mp (mem_insert.not.mp ne)
  rcases (mem_filter.mp hy).2 with ⟨c,rfl⟩ | ⟨c,u,hcu,py⟩
  · exact ny (congrArg M.e (unique (c := c) ex f p (via.mono (fun _ _ h => h.elim))))
  · have entry : M.Via (fun i _ => i = c) (M.e c) x := by
      have pref := (segments (P := fun i _ => i = c) strict hcu py rfl).1
      exact pref.join (allowed_on strict hcu py rfl) (via.mono (fun _ _ h => h.elim))
    have eq := unique ex f p entry
    subst c
    exact nx (mem_filter.mpr ⟨mem_univ _,u,hcu,py,back ex f p hcu py via⟩)

/-- Take all internal pairs on one row that can escape their own column.
An incoming ear from another row contradicts uniqueness. One from the same
row contradicts the definition of the set. -/
lemma noExit (strict : M.Strict) (hr : ∀ i, (univ.filter (adj i)).card = 3)
    (hc : ∀ j, (univ.filter fun i => adj i j).card = 3)
    (he : Expands adj) (hs : Pfaffian adj)
    {a b : Fin 7} {w : Fin k} (hab : fano a b) (hw : w ∈ M.path a b) :
    ¬ M.Exit a b w := by
  refine emptyInterior strict hr hc he hab hw ⟨a+1,(by decide : ∀ i : Fin 7, i+1 ≠ i) a⟩
    (M.Exit a) ?_ ?_
  · exact fun ex f p entry => ex.unique strict hs f p entry
  · exact fun ex f p _ _ via => ex.backward strict f p via

/-- Heawood case of Robertson, Seymour and Thomas 6.7 in the cubic host.
The paths are pairwise internally disjoint and their complement is matched.
We only use the sign obstruction, expansion and the two degrees. -/
theorem heawood_order (strict : M.Strict) (hr : ∀ i, (univ.filter (adj i)).card = 3)
    (hc : ∀ j, (univ.filter fun i => adj i j).card = 3)
    (he : Expands adj) (hs : Pfaffian adj) : k = 7 := by
  apply bareHeawood hr hc he M
  intro u b hub
  by_contra h
  obtain ⟨a,x,f,p,out⟩ := firstExit strict hc he hub h
  exact noExit strict hr hc he hs f p out

end CubicBrace.Model

namespace CubicBrace
open Finset Equiv

/-- Rotunda (Robertson, Seymour and Thomas §1). Indices 0 and 1 on each
side form the center. Each other pair of consecutive indices 2t, 2t+1
on each side forms a square and attaches to the center by parity. -/
def wing (i : Fin 8) := i.val / 2

def rotunda (i j : Fin 8) : Prop :=
  (wing i = wing j ∧ wing i ≠ 0) ∨
  (wing i = 0 ∧ wing j ≠ 0 ∧ i.val = j.val % 2) ∨
  (wing j = 0 ∧ wing i ≠ 0 ∧ j.val = i.val % 2)

instance (i j : Fin 8) : Decidable (rotunda i j) := by unfold rotunda; infer_instance

/-- Sign certificates for RST 5.4. The cross-square obstruction works
even with one of the spokes deleted. -/


def wrongSpoke (i j : Fin 8) : Prop :=
  rotunda i j ∨ (i = 1 ∧ j = 4)

instance (i j : Fin 8) : Decidable (wrongSpoke i j) := by unfold wrongSpoke; infer_instance

lemma wrongSpoke_obstruction {w : Fin 8 → Fin 8 → ℤˣ} {s : ℤˣ}
    (h : ∀ π : Perm (Fin 8), (∀ i, wrongSpoke i (π i)) → Perm.sign π * ∏ i, w i (π i) = s) :
    False := by
  let a : Perm (Fin 8) := swap 0 2 * swap 1 3
  let b : Perm (Fin 8) := swap 0 4 * swap 1 7 * swap 4 5 * swap 5 7 * swap 6 7
  let c : Perm (Fin 8) := swap 0 6 * swap 1 4 * swap 4 6 * swap 6 7
  let d : Perm (Fin 8) := swap 0 2 * swap 1 3 * swap 6 7
  let e : Perm (Fin 8) := swap 0 4 * swap 1 7
  let f : Perm (Fin 8) := swap 0 6 * swap 1 4 * swap 4 5
  refine triple_obstruction h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

def across (i j : Fin 8) : Prop :=
  (rotunda i j ∧ ¬ (i = 0 ∧ j = 2)) ∨ (i = 2 ∧ j = 4)

instance (i j : Fin 8) : Decidable (across i j) := by unfold across; infer_instance

lemma across_obstruction {w : Fin 8 → Fin 8 → ℤˣ} {s : ℤˣ}
    (h : ∀ π : Perm (Fin 8), (∀ i, across i (π i)) → Perm.sign π * ∏ i, w i (π i) = s) :
    False := by
  let a : Perm (Fin 8) := swap 0 4 * swap 1 3 * swap 2 4 * swap 3 4 * swap 4 5
  let b : Perm (Fin 8) := swap 0 4 * swap 1 7 * swap 4 5 * swap 5 7 * swap 6 7
  let c : Perm (Fin 8) := swap 0 6 * swap 1 3 * swap 2 4 * swap 3 4 * swap 4 6 * swap 6 7
  let d : Perm (Fin 8) := swap 0 4 * swap 1 3 * swap 2 4 * swap 3 4 * swap 4 5 * swap 6 7
  let e : Perm (Fin 8) := swap 0 4 * swap 1 7
  let f : Perm (Fin 8) := swap 0 6 * swap 1 3 * swap 2 4 * swap 3 4 * swap 4 5
  refine triple_obstruction h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

namespace Rotunda

private def reorder (t : Fin 3) (s : Bool) : Perm (Fin 8) :=
  (if t = 0 then 1 else if t = 1 then swap 2 4 * swap 3 5 else swap 2 6 * swap 3 7) *
    (if s then swap 4 6 * swap 5 7 else 1)

private def flipSide (u v : Bool) : Perm (Fin 8) :=
  (if u then swap 2 3 * swap 4 5 * swap 6 7 else 1) * (if v then swap 0 1 else 1)

/-- The three squares can be permuted freely. The parity labels of
the rim rows and rim columns can be flipped independently, with the
corresponding center labels flipped on the opposite sides. -/
lemma normalize {c d : Fin 8} (hc : wing c ≠ 0) (hd : wing d ≠ 0)
    (ne : wing c ≠ wing d) :
    ∃ R C : Perm (Fin 8), R 2 = c ∧ C 4 = d ∧ wing (R 0) = 0 ∧ wing (R 1) = 0 ∧ wing (C 0) = 0 ∧
      ∀ i j, rotunda i j → rotunda (R i) (C j) := by
  have sq : ∀ c d, wing c ≠ 0 → wing d ≠ 0 → wing c ≠ wing d →
      ∃ t : Fin 3, ∃ s : Bool, wing (reorder t s 2) = wing c ∧ wing (reorder t s 4) = wing d := by
    decide
  have flip : ∀ i c, wing i ≠ 0 → wing i = wing c →
      ∃ u : Bool, ∀ v : Bool, flipSide u v i = c := by decide
  have perm : ∀ t s, reorder t s 0 = 0 ∧ reorder t s 1 = 1 ∧
      ∀ i j, rotunda i j → rotunda (reorder t s i) (reorder t s j) := by decide
  have symm : ∀ u v, wing (flipSide u v 0) = 0 ∧ wing (flipSide u v 1) = 0 ∧
      ∀ i j, rotunda i j → rotunda (flipSide u v i) (flipSide v u j) := by decide
  obtain ⟨t,s,hc',hd'⟩ := sq c d hc hd ne
  obtain ⟨u,hu⟩ := flip _ c (hc'.symm ▸ hc) hc'
  obtain ⟨v,hv⟩ := flip _ d (hd'.symm ▸ hd) hd'
  obtain ⟨p,q,r⟩ := perm t s
  obtain ⟨f,g,h⟩ := symm u v
  refine ⟨flipSide u v * reorder t s, flipSide v u * reorder t s, hu v, hv u, ?_, ?_, ?_,
    fun i j hij => h _ _ (r i j hij)⟩
  · rwa [Perm.mul_apply,p]
  · rwa [Perm.mul_apply,q]
  · rw [Perm.mul_apply,p]
    exact (symm v u).1

variable {k : ℕ} {adj : Fin k → Fin k → Prop} {g : Fin 8 → Fin 8 → Prop}

lemma noWrong {a d : Fin 8} (ha : wing a = 0) (hd : wing d ≠ 0)
    (sub : ∀ i j, rotunda i j → g i j) (extra : g a d) (hs : Pfaffian adj)
    (M : Model adj g) : rotunda a d := by
  by_contra bad
  obtain ⟨c,hc,ne⟩ := (by decide : ∀ d, wing d ≠ 0 → ∃ c, wing c ≠ 0 ∧ wing c ≠ wing d) d hd
  obtain ⟨R,C,_,rfl,h₀,h₁,_,iso⟩ := normalize hc hd ne
  have eq : R 1 = a := by
    have h : R 0 ≠ a := fun e => bad (e ▸ iso 0 4 (by decide))
    exact (by decide : ∀ i j a, wing i = 0 → wing j = 0 → wing a = 0 → i ≠ j → i ≠ a → j = a)
      _ _ _ h₀ h₁ ha (R.injective.ne (by decide)) h
  have embed : ∀ i j, wrongSpoke i j → g (R i) (C j) := by
    rintro i j (e | ⟨rfl,rfl⟩)
    · exact sub _ _ (iso _ _ e)
    · rwa [eq]
  obtain ⟨w,s,H⟩ := M.signing hs
  obtain ⟨_,bad'⟩ := relabel_signing H _ _ embed
  exact wrongSpoke_obstruction (w := fun i j => w (R i) (C j)) bad'

/-- In these coordinates R 0 and C 2 are uniquely determined by c,d.
The missing spoke in the sign certificate is precisely their edge. -/
lemma noAcross {c d : Fin 8} (hc : wing c ≠ 0) (hd : wing d ≠ 0)
    (ne : wing c ≠ wing d)
    (sub : ∀ i j, rotunda i j → ¬(wing i = 0 ∧ rotunda i d ∧ wing j = wing c) → g i j)
    (extra : g c d) (hs : Pfaffian adj) (M : Model adj g) : False := by
  obtain ⟨R,C,rfl,rfl,h₀,_,_,iso⟩ := normalize hc hd ne
  have embed : ∀ i j, across i j → g (R i) (C j) := by
    rintro i j (⟨e,hn⟩ | ⟨rfl,rfl⟩)
    · refine sub _ _ (iso i j e) ?_
      rintro ⟨hi,hid,hj⟩
      have eq : R i = R 0 := by
        exact (by decide : ∀ i j d, wing i = 0 → wing j = 0 → wing d ≠ 0 →
          rotunda i d → rotunda j d → i = j) _ _ _ hi h₀ hd hid (iso _ _ (by decide : rotunda 0 4))
      have key : ∀ a b c t, wing a = 0 → wing c ≠ 0 → rotunda a b → rotunda c b →
          rotunda a t → wing t = wing c → t = b := by
        intro a b c t ha hc hab hcb hat ht
        unfold rotunda wing at *
        apply Fin.ext
        omega
      have q := key (R 0) (C 2) (R 2) (C j) h₀ hc (iso _ _ (by decide : rotunda 0 2))
        (iso _ _ (by decide : rotunda 2 2)) (eq ▸ iso _ _ e) hj
      exact hn ⟨R.injective eq,C.injective q⟩
    · exact extra
  obtain ⟨w,s,H⟩ := M.signing hs
  obtain ⟨_,bad⟩ := relabel_signing H _ _ embed
  exact across_obstruction (w := fun i j => w (R i) (C j)) bad

end Rotunda

namespace Model
open scoped Classical
variable {k : ℕ} {adj : Fin k → Fin k → Prop}
    {M : Model adj rotunda} {a b c d : Fin 8} {x y : Fin k}

/-- After suppressing the internal matched pairs a center can only
reach the prescribed corner of a square by a route of this form. -/
lemma Via.spoke (h : M.Via (fun i j => i = a ∨ j = d) (M.e a) (M.e d))
    (ha : wing a = 0) (hd : wing d ≠ 0) (hs : Pfaffian adj) : rotunda a d := by
  by_contra bad
  obtain ⟨L,nd,hl,p⟩ := h.simple
  obtain ⟨N,_⟩ := M.detour rotunda (fun _ _ e => e) bad L nd (fun _ h => (hl _ h).1) p (by
    intro i j f hi hj z hz he
    exact ((hl z hz).2 i j f he).elim (Ne.symm hi) (Ne.symm hj))
  exact bad (Rotunda.noWrong ha hd (fun _ _ f => .inl f) (.inr ⟨rfl,rfl⟩) hs N)

/-- A route across squares cannot borrow just paths at its two ends
and the one spoke we can afford to discard. -/
lemma Via.square (h : M.Via (fun i j => i = c ∨ j = d ∨
      (wing i = 0 ∧ rotunda i d ∧ wing j = wing c)) (M.e c) (M.e d))
    (hc : wing c ≠ 0) (hd : wing d ≠ 0) (hs : Pfaffian adj) : wing c = wing d := by
  by_contra ne
  obtain ⟨L,nd,hl,p⟩ := h.simple
  let r := fun i j => rotunda i j ∧ ¬ (wing i = 0 ∧ rotunda i d ∧ wing j = wing c)
  have bad : ¬r c d := fun h => (by
    rcases h.1 with e | e | e
    · exact ne e.1
    · exact hc e.1
    · exact hd e.1)
  obtain ⟨N,_⟩ := M.detour r (fun _ _ e => e.1) bad L nd (fun _ h => (hl _ h).1) p (by
    intro i j f hi hj z hz he
    rcases (hl z hz).2 i j f.1 he with eq | eq | e
    · exact hi eq.symm
    · exact hj eq.symm
    · exact f.2 e)
  exact Rotunda.noAcross hc hd ne (fun _ _ f n => .inl ⟨f,n⟩) (.inr ⟨rfl,rfl⟩) hs N

/-- A point of the spoke a–b reaches a rim column other than b. -/
def SpokeExit (M : Model adj rotunda) (a b : Fin 8) (x : Fin k) : Prop :=
  ∃ d, wing d ≠ 0 ∧ d ≠ b ∧ M.Via (fun i j => (i = a ∧ j = b) ∨ j = d) x (M.e d)

lemma SpokeExit.unique (out : M.SpokeExit a b x) (ha : wing a = 0)
    (strict : M.Strict) (hs : Pfaffian adj) (hab : rotunda a b) (hx : x ∈ M.path a b)
    (entry : M.Via (fun i _ => i = c) (M.e c) x) : c = a := by
  obtain ⟨d,hd,ne,exit⟩ := out
  have hb := (by decide : ∀ a b, wing a = 0 → rotunda a b → wing b ≠ 0) _ _ ha hab
  have toB : M.Via (fun i j => i = c ∨ j = b) (M.e c) (M.e b) := by
    let P := fun i j => i = c ∨ j = b
    have yes : P a b := .inr rfl
    exact (entry.mono (Q := P) (fun _ _ h => .inl h)).join
      (allowed_on strict hab hx yes) (segments (P := P) strict hab hx yes).2
  by_cases hc : wing c = 0
  · exact (by decide : ∀ c a b, wing c = 0 → wing a = 0 → rotunda c b → rotunda a b → c = a)
      _ _ _ hc ha (toB.spoke hc hb hs) hab
  have eq := (toB.mono (Q := fun i j => i = c ∨ j = b ∨
    (wing i = 0 ∧ rotunda i b ∧ wing j = wing c)) (fun _ _ h => h.imp_right Or.inl)).square hc hb hs
  have had : rotunda a d := by
    let P := fun i j => i = a ∨ j = d
    have ok : P a b := .inl rfl
    have pref := (segments (P := P) strict hab hx ok).1
    exact (pref.join (allowed_on strict hab hx ok)
      (exit.mono (fun _ _ h => h.imp_left And.left))).spoke ha hd hs
  have diff := (by decide : ∀ a b d, wing a = 0 → rotunda a b → rotunda a d →
    d ≠ b → wing b ≠ wing d) _ _ _ ha hab had ne
  exfalso
  apply diff
  rw [← eq]
  refine Via.square (M := M) ?_ hc hd hs
  let Q := fun i j => i = c ∨ j = d ∨ (wing i = 0 ∧ rotunda i d ∧ wing j = wing c)
  have ok : Q a b := .inr (.inr ⟨ha,had,eq.symm⟩)
  refine (entry.mono (Q := Q) (fun _ _ h => .inl h)).join (allowed_on strict hab hx ok)
    (exit.mono ?_)
  rintro i j (⟨rfl,rfl⟩ | e)
  · exact ok
  · exact .inr (.inl e)

lemma SpokeExit.backward {a b t : Fin 8} {x y : Fin k} (out : M.SpokeExit a b x) (ha : wing a = 0)
    (strict : M.Strict) (hab : rotunda a b) (hx : x ∈ M.path a b)
    (via : M.Via (fun _ _ => False) y x) : M.SpokeExit a t y := by
  by_cases h : t = b
  · subst t
    obtain ⟨d,hd,ne,h⟩ := out
    let P := fun i j => (i = a ∧ j = b) ∨ j = d
    exact ⟨d,hd,ne,(via.mono (Q := P) (fun _ _ f => f.elim)).join
      (allowed_on strict hab hx (.inl ⟨rfl,rfl⟩)) h⟩
  · let P := fun i j => (i = a ∧ j = t) ∨ j = b
    have ok : P a b := .inr rfl
    have hb := (by decide : ∀ a b, wing a = 0 → rotunda a b → wing b ≠ 0) _ _ ha hab
    exact ⟨b,hb,Ne.symm h,(via.mono (Q := P) (fun _ _ f => f.elim)).join
      (allowed_on strict hab hx ok) (segments (P := P) strict hab hx ok).2⟩

/-- Take all internal pairs on one row that can escape their own column.
An incoming ear from another row contradicts uniqueness. One from the same
row contradicts the definition of the set. -/
lemma noSpokeExit (strict : M.Strict) (hr : ∀ i, (univ.filter (adj i)).card = 3)
    (hc : ∀ j, (univ.filter fun i => adj i j).card = 3)
    (he : Expands adj) (hs : Pfaffian adj)
    {a b : Fin 8} {w : Fin k} (ha : wing a = 0) (hab : rotunda a b) (hw : w ∈ M.path a b) :
    ¬ M.SpokeExit a b w := by
  refine emptyInterior strict hr hc he hab hw ⟨a+1,(by decide : ∀ i : Fin 8, i+1 ≠ i) a⟩
    (M.SpokeExit a) ?_ ?_
  · exact fun ex f p entry => ex.unique ha strict hs f p entry
  · exact fun ex f p _ _ via => ex.backward ha strict f p via


/-- Exchange the two sides using ρ to label the new rows. This keeps
the same index for each matched pair, including the virtual branch pairs. -/
def dual (M : Model adj rotunda) : Model (fun i j => adj j (M.ρ i)) rotunda where
  e := M.e
  inj := M.inj
  ρ := 1
  path i j := (M.path j i).reverse
  off := M.off
  chain := by
    intro i j h
    have e := M.chain j i ((by decide : ∀ i j, rotunda i j → rotunda j i) _ _ h)
    have r : (M.e j :: (M.path j i ++ [M.e i])).reverse.IsChain
        (fun x y => adj y (M.ρ x)) := List.isChain_reverse.mpr e
    simpa using r
  simple := fun _ _ h => List.nodup_reverse.mpr
    (M.simple _ _ ((by decide : ∀ i j, rotunda i j → rotunda j i) _ _ h))
  inner := fun _ _ h z hz => M.inner _ _
    ((by decide : ∀ i j, rotunda i j → rotunda j i) _ _ h) z (List.mem_reverse.mp hz)
  separate := by
    intro i j a b f g z hz hz'
    have symm : ∀ i j, rotunda i j → rotunda j i := by decide
    exact (M.separate _ _ _ _ (symm _ _ f) (symm _ _ g) z
      (List.mem_reverse.mp hz) (List.mem_reverse.mp hz')).symm

lemma Strict.dual (h : M.Strict) : M.dual.Strict := by
  intro i j a b f g z hz hz'
  have symm : ∀ i j, rotunda i j → rotunda j i := by decide
  exact (h _ _ _ _ (symm _ _ f) (symm _ _ g) z
    (List.mem_reverse.mp hz) (List.mem_reverse.mp hz')).symm

lemma Via.reverseOutside (h : M.Via (fun _ _ => False) x y) :
    M.dual.Via (fun _ _ => False) y x := by
  obtain ⟨L,hl,p⟩ := h
  refine ⟨L.reverse, ?_, ?_⟩
  · intro z hz
    obtain ⟨off,inn⟩ := hl z (List.mem_reverse.mp hz)
    refine ⟨off, fun i j f hz => inn _ _
      ((by decide : ∀ i j, rotunda i j → rotunda j i) i j f) (List.mem_reverse.mp hz)⟩
  · have r : (x :: (L ++ [y])).reverse.IsChain (fun u v => adj v (M.ρ u)) :=
      List.isChain_reverse.mpr p
    simpa [dual] using r

lemma signDual (ρ : Perm (Fin k)) (hs : Pfaffian adj) :
    Pfaffian (fun i j => adj j (ρ i)) := by
  obtain ⟨w,s,h⟩ := hs
  refine ⟨fun i j => w j (ρ i),(Perm.sign ρ)⁻¹ * s,?_⟩
  intro π hp
  have e : ∀ i, adj i ((ρ * π⁻¹) i) := by
    intro i
    simpa using hp (π⁻¹ i)
  have eq : (∏ i, w (π i) (ρ i)) = ∏ i, w i ((ρ * π⁻¹) i) := by
    simpa using Equiv.prod_comp π (fun i => w i ((ρ * π⁻¹) i))
  rw [eq,eq_inv_mul_iff_mul_eq,← h _ e,map_mul,Perm.sign_inv,mul_assoc]


/-- A location in the model after removing the center. At a rim branch
use its label twice. Otherwise record the edge containing this pair. -/
def Site (M : Model adj rotunda) (a b : Fin 8) (x : Fin k) : Prop :=
  (a = b ∧ x = M.e a ∧ wing a ≠ 0) ∨ (rotunda a b ∧ x ∈ M.path a b)

lemma Site.dual (h : M.Site a b x) : M.dual.Site b a x := by
  rcases h with ⟨rfl,rfl,h⟩ | ⟨f,p⟩
  · exact .inl ⟨rfl,rfl,h⟩
  · exact .inr ⟨(by decide : ∀ i j, rotunda i j → rotunda j i) _ _ f,
      List.mem_reverse.mpr p⟩

lemma Site.link (h : M.Site a b x) : rotunda a b := by
  rcases h with ⟨rfl,_,h⟩ | ⟨f,_⟩
  · exact .inl ⟨rfl,h⟩
  · exact f

lemma Site.toCol (h : M.Site c d y) (strict : M.Strict)
    (p : M.Via (fun _ _ => False) x y) :
    M.Via (fun _ j => j = d) x (M.e d) := by
  rcases h with ⟨rfl,rfl,_⟩ | ⟨f,hy⟩
  · exact p.mono (fun _ _ e => e.elim)
  let P := fun (_ j : Fin 8) => j = d
  exact (p.mono (Q := P) (fun _ _ e => e.elim)).join
    (allowed_on strict f hy rfl) (segments (P := P) strict f hy rfl).2

lemma Site.rim (h : M.Site a b x) (strict : M.Strict)
    (hr : ∀ i, (univ.filter (adj i)).card = 3)
    (hc : ∀ j, (univ.filter fun i => adj i j).card = 3)
    (he : Expands adj) (hs : Pfaffian adj)
    (hd : wing d ≠ 0) (p : M.Via (fun _ j => j = d) x (M.e d)) :
    max (wing a) (wing b) = wing d := by
  by_cases ha : wing a = 0
  · rcases h with ⟨_,_,n⟩ | ⟨f,hx⟩
    · contradiction
    rw [ha,zero_max]
    by_cases e : d = b
    · rw [e]
    exact (noSpokeExit strict hr hc he hs ha f hx
      ⟨d,hd,e,p.mono (fun _ _ q => .inr q)⟩).elim
  have le : wing b ≤ wing a := by
    rcases h.link with f | f | f
    · exact le_of_eq f.1.symm
    · exact (ha f.1).elim
    · rw [f.1]; exact Nat.zero_le _
  rw [max_eq_left le]
  refine Via.square (M := M) ?_ ha hd hs
  let Q := fun i j => i = a ∨ j = d ∨ (wing i = 0 ∧ rotunda i d ∧ wing j = wing a)
  have p' := p.mono (Q := Q) (fun _ _ q => .inr (.inl q))
  rcases h with ⟨rfl,rfl,_⟩ | ⟨f,hx⟩
  · exact p'
  have ok : Q a b := .inl rfl
  exact (segments (P := Q) strict f hx ok).1.join (allowed_on strict f hx ok) p'

/-- Reduction of RST 5.5 to the case of two subdivided spokes. Every
jump between distinct squares, directed using the outside matching,
must start on a spoke from a central row and end on a spoke into
a central column. In particular neither end can be a branch vertex. -/
theorem jump_spokes (strict : M.Strict)
    (hr : ∀ i, (univ.filter (adj i)).card = 3)
    (hc : ∀ j, (univ.filter fun i => adj i j).card = 3)
    (he : Expands adj) (hs : Pfaffian adj)
    (u : M.Site a b x) (v : M.Site c d y)
    (apart : max (wing a) (wing b) ≠ max (wing c) (wing d))
    (p : M.Via (fun _ _ => False) x y) :
    wing a = 0 ∧ wing d = 0 ∧ wing b ≠ wing c ∧ x ∈ M.path a b ∧ y ∈ M.path c d := by
  have side : ∀ i j, rotunda i j → wing j ≠ 0 → max (wing i) (wing j) = wing j := by decide
  have hd : wing d = 0 := by
    by_contra nd
    exact apart ((u.rim strict hr hc he hs nd (v.toCol strict p)).trans (side _ _ v.link nd).symm)
  have ha : wing a = 0 := by
    by_contra na
    have eq := v.dual.rim strict.dual (fun i => hc (M.ρ i)) (degDual M.ρ hr)
      (reverseExpansion he hc M.ρ) (signDual M.ρ hs) na (u.dual.toCol strict.dual p.reverseOutside)
    apply apart
    rw [max_comm, side _ _ u.dual.link na, ← eq, max_comm]
  rw [ha,hd,zero_max,_root_.max_zero] at apart
  refine ⟨ha,hd,apart,?_,?_⟩
  · exact u.elim (fun h => (h.2.2 ha).elim) And.right
  · exact v.elim (fun h => (h.2.2 (h.1.symm ▸ hd)).elim) And.right

/-- Every internal pair of an outgoing spoke is accessible from its
own square without using any other spoke from the same center. -/
lemma access (strict : M.Strict)
    (hr : ∀ i, (univ.filter (adj i)).card = 3)
    (hc : ∀ j, (univ.filter fun i => adj i j).card = 3)
    (he : Expands adj) (hs : Pfaffian adj)
    (ha : wing a = 0) (hab : rotunda a b) (hx : x ∈ M.path a b) :
    ∃ c, wing c = wing b ∧ M.Via (fun i j => i = c ∨ (i = a ∧ j = b)) (M.e c) x := by
  have hb := (by decide : ∀ a b, wing a = 0 → rotunda a b → wing b ≠ 0) _ _ ha hab
  let reach := fun z => ∃ c, wing c = wing b ∧
    M.Via (fun i j => i = c ∨ (i = a ∧ j = b)) (M.e c) z
  let P := fun t z => t = b ∧ ¬ reach z
  suffices h : ¬ P b x by exact of_not_not (fun n => h ⟨rfl,n⟩)
  refine emptyInterior strict hr hc he hab hx ⟨a+1,(by decide : ∀ i : Fin 8, i+1 ≠ i) a⟩ P ?_ ?_
  · rintro t c z ⟨rfl,none⟩ f p entry
    let Q := fun i j => i = c ∨ j = t
    have ok : Q a t := .inr rfl
    have via := (entry.mono (Q := Q) (fun _ _ e => .inl e)).join
      (allowed_on strict f p ok) (segments (P := Q) strict f p ok).2
    by_cases h : wing c = 0
    · exact (by decide : ∀ c a b, wing c = 0 → wing a = 0 → rotunda c b → rotunda a b → c = a)
        _ _ _ h ha (via.spoke h hb hs) f
    have eq := (via.mono (Q := fun i j => i = c ∨ j = t ∨
      (wing i = 0 ∧ rotunda i t ∧ wing j = wing c)) (fun _ _ e => e.imp_right Or.inl)).square h hb hs
    exact (none ⟨c,eq,entry.mono (fun _ _ e => .inl e)⟩).elim
  · rintro t u z w ⟨rfl,none⟩ f p g q via
    by_cases eq : t = u
    · subst u
      refine ⟨rfl,?_⟩
      rintro ⟨c,ec,h⟩
      exact none ⟨c,ec,h.join (allowed_on strict g q (.inr ⟨rfl,rfl⟩))
        (via.mono (fun _ _ e => e.elim))⟩
    exfalso
    apply noSpokeExit strict hr hc he hs ha g q
    let Q := fun i j => (i = a ∧ j = u) ∨ j = t
    have ok : Q a t := .inr rfl
    exact ⟨t,hb,eq,(via.mono (Q := Q) (fun _ _ e => e.elim)).join
      (allowed_on strict f p ok) (segments (P := Q) strict f p ok).2⟩

lemma Via.reverseDual {P : Fin 8 → Fin 8 → Prop} (h : M.dual.Via P y x) :
    M.Via (fun i j => P j i) x y := by
  obtain ⟨L,hl,p⟩ := h
  refine ⟨L.reverse, ?_, ?_⟩
  · intro z hz
    obtain ⟨off,inn⟩ := hl z (List.mem_reverse.mp hz)
    refine ⟨off, fun i j f hz => inn _ _
      ((by decide : ∀ i j, rotunda i j → rotunda j i) i j f) (List.mem_reverse.mpr hz)⟩
  · have r : (y :: (L ++ [x])).reverse.IsChain (fun u v => adj u (M.ρ v)) :=
      List.isChain_reverse.mpr p
    simpa using r

lemma egress (strict : M.Strict)
    (hr : ∀ i, (univ.filter (adj i)).card = 3)
    (hc : ∀ j, (univ.filter fun i => adj i j).card = 3)
    (he : Expands adj) (hs : Pfaffian adj)
    (hd : wing d = 0) (hcd : rotunda c d) (hy : y ∈ M.path c d) :
    ∃ f, wing f = wing c ∧ M.Via (fun i j => j = f ∨ (j = d ∧ i = c)) y (M.e f) := by
  obtain ⟨f,hf,h⟩ := access strict.dual (fun i => hc (M.ρ i)) (degDual M.ρ hr)
    (reverseExpansion he hc M.ρ) (signDual M.ρ hs) hd
    ((by decide : ∀ i j, rotunda i j → rotunda j i) _ _ hcd) (List.mem_reverse.mpr hy)
  exact ⟨f,hf,h.reverseDual⟩

private lemma firstGround (M : Model adj rotunda) (L : List (Fin k)) (i : Fin 8) :
    ∃ A z B, L ++ [M.e i] = A ++ z :: B ∧ z ∈ M.ground ∧ ∀ u ∈ A, u ∉ M.ground := by
  induction L with
  | nil => exact ⟨[],_,[],rfl,M.branch_mem i,by simp⟩
  | cons z L ih =>
    by_cases h : z ∈ M.ground
    · exact ⟨[],z,L ++ [M.e i],rfl,h,by simp⟩
    obtain ⟨A,u,B,eq,g,p⟩ := ih
    exact ⟨z :: A,u,B,by simp [eq],g,List.forall_mem_cons.mpr ⟨h,p⟩⟩

private lemma lastGround (M : Model adj rotunda) (L : List (Fin k)) (i : Fin 8) :
    ∃ A z B, M.e i :: L = A ++ z :: B ∧ z ∈ M.ground ∧ ∀ u ∈ B, u ∉ M.ground := by
  obtain ⟨A,z,B,eq,g,p⟩ := M.firstGround L.reverse i
  exact ⟨B.reverse,z,A.reverse,by simpa using congrArg List.reverse eq,g,
    fun _ h => p _ (List.mem_reverse.mp h)⟩

def Start (a b r i j : Fin 8) := i = r ∨ (i = a ∧ j = b)
def Stop (c d s i j : Fin 8) := j = s ∨ (j = d ∧ i = c)

/-- The two access routes might intersect the jump or one another.
Erase all loops in the concatenation before locating its middle. -/
lemma orderedWalk {r s : Fin 8} (strict : M.Strict)
    (hab : rotunda a b) (hcd : rotunda c d) (hx : x ∈ M.path a b) (hy : y ∈ M.path c d)
    (enter : M.Via (Start a b r) (M.e r) x) (leave : M.Via (Stop c d s) y (M.e s))
    (p : M.Via (fun _ _ => False) x y) :
    ∃ K L : List (Fin k), (K ++ L).Nodup ∧
      (∀ z ∈ K, M.Allowed (Start a b r) z) ∧ (∀ z ∈ L, M.Allowed (Stop c d s) z) ∧
      (M.e r :: ((K ++ L) ++ [M.e s])).IsChain (fun u v => adj u (M.ρ v)) := by
  obtain ⟨A,ha,pa⟩ := enter
  obtain ⟨B,hb,pb⟩ := p
  obtain ⟨C,hc,pc⟩ := leave
  let R := fun u v => adj u (M.ρ v)
  have ca : ((M.e r :: A) ++ [x]).IsChain R := pa
  have cb : ([x] ++ (B ++ [y])).IsChain R := pb
  have cc : ([y] ++ (C ++ [M.e s])).IsChain R := pc
  have cab : ((M.e r :: (A ++ x :: B)) ++ [y]).IsChain R := by
    simpa using ca.append_overlap cb (by simp)
  have full : (M.e r :: (((A ++ x :: B) ++ y :: C) ++ [M.e s])).IsChain R := by
    simpa using cab.append_overlap cc (by simp)
  obtain ⟨S,sub,nd,h⟩ := eraseLoops full
  obtain ⟨K,L,rfl,sk,sl⟩ := List.sublist_append_iff.mp sub
  refine ⟨K,L,nd,?_,?_,h⟩
  · intro z hz
    rcases List.mem_append.mp (sk.subset hz) with m | m
    · exact ha z m
    rcases List.mem_cons.mp m with rfl | m
    · exact allowed_on strict hab hx (.inr ⟨rfl,rfl⟩)
    · obtain ⟨off,g⟩ := hb _ m
      exact ⟨off,fun i j f h => (g i j f h).elim⟩
  · intro z hz
    rcases List.mem_cons.mp (sl.subset hz) with rfl | m
    · exact allowed_on strict hcd hy (.inr ⟨rfl,rfl⟩)
    · exact hc z m

private lemma locate {P : Fin 8 → Fin 8 → Prop} {r : Fin 8}
    (hr : wing r ≠ 0) (hx : x ∈ M.ground) (loc : x = M.e r ∨ M.Allowed P x)
    (sz : ∀ i j, rotunda i j → P i j → max (wing i) (wing j) = wing r) :
    ∃ i j, M.Site i j x ∧ max (wing i) (wing j) = wing r ∧
      ((i = r ∧ j = r) ∨ (P i j ∧ x ∈ M.path i j)) := by
  rcases loc with rfl | ⟨off,good⟩
  · exact ⟨r,r,.inl ⟨rfl,rfl,hr⟩,max_self _,.inl ⟨rfl,rfl⟩⟩
  obtain ⟨i,j,f,p⟩ := (mem_filter.mp hx).2.resolve_left off
  exact ⟨i,j,.inr ⟨f,p⟩,sz i j f (good i j f p),.inr ⟨good i j f p,p⟩⟩

/-- The last model vertex on the left and the first on the right must
both be on the specified spokes. Neither can lie on an auxiliary edge
of the entering row or departing column. -/
lemma ends {r s : Fin 8} (strict : M.Strict)
    (hr : ∀ i, (univ.filter (adj i)).card = 3)
    (hc : ∀ j, (univ.filter fun i => adj i j).card = 3)
    (he : Expands adj) (hs : Pfaffian adj)
    (ha : wing a = 0) (hd : wing d = 0) (nr : wing r ≠ 0) (ns : wing s ≠ 0)
    (rb : wing r = wing b) (sc : wing s = wing c) (apart : wing r ≠ wing s)
    (gx : x ∈ M.ground) (gy : y ∈ M.ground)
    (lx : x = M.e r ∨ M.Allowed (Start a b r) x)
    (ly : y = M.e s ∨ M.Allowed (Stop c d s) y)
    (p : M.Via (fun _ _ => False) x y) :
    x ∈ M.path a b ∧ y ∈ M.path c d := by
  have left : ∀ i j, rotunda i j → Start a b r i j → max (wing i) (wing j) = wing r := by
    rintro i j e (rfl | ⟨rfl,rfl⟩)
    · exact (by decide : ∀ i j, rotunda i j → wing i ≠ 0 → max (wing i) (wing j) = wing i)
        _ _ e nr
    · rw [ha,zero_max,rb]
  have right : ∀ i j, rotunda i j → Stop c d s i j → max (wing i) (wing j) = wing s := by
    rintro i j e (rfl | ⟨rfl,rfl⟩)
    · exact (by decide : ∀ i j, rotunda i j → wing j ≠ 0 → max (wing i) (wing j) = wing j)
        _ _ e ns
    · rw [hd,_root_.max_zero,sc]
  obtain ⟨i,j,u,eu,hu⟩ := locate nr gx lx left
  obtain ⟨m,n,v,ev,hv⟩ := locate ns gy ly right
  obtain ⟨hi,hn,_⟩ := jump_spokes strict hr hc he hs u v (by rwa [eu,ev]) p
  refine ⟨?_,?_⟩
  · rcases hu with ⟨rfl,_⟩ | ⟨rfl | ⟨rfl,rfl⟩,h⟩
    · contradiction
    · contradiction
    · exact h
  · rcases hv with ⟨_,rfl⟩ | ⟨rfl | ⟨rfl,rfl⟩,h⟩
    · contradiction
    · contradiction
    · exact h

private lemma stripLeft {α : Type} {r z : α} {K A B : List α}
    (eq : r :: K = A ++ z :: B) (ne : z ≠ r) : ∃ T, K = T ++ z :: B := by
  cases A with
  | nil => exact (ne (List.cons.inj eq).1.symm).elim
  | cons u T => exact ⟨T,(List.cons.inj eq).2⟩

private lemma stripRight {α : Type} {s w : α} {L C D : List α}
    (eq : L ++ [s] = C ++ w :: D) (ne : w ≠ s) : ∃ T, L = C ++ w :: T := by
  have rev : s :: L.reverse = D.reverse ++ w :: C.reverse := by
    simpa using congrArg List.reverse eq
  obtain ⟨T,h⟩ := stripLeft rev ne
  exact ⟨T.reverse,by simpa using congrArg List.reverse h⟩

/-- The three consecutive segments of the resulting path are disjoint.
Their interiors use, respectively, paths at r or a–b, no model path,
and paths at s or c–d. -/
structure Crossing (M : Model adj rotunda) (a b c d r s : Fin 8) where
  z : Fin k
  w : Fin k
  A : List (Fin k)
  B : List (Fin k)
  C : List (Fin k)
  start : z ∈ M.path a b
  stop : w ∈ M.path c d
  left : ∀ u ∈ A, M.Allowed (Start a b r) u
  middle : ∀ u ∈ B, u ∉ M.ground
  right : ∀ u ∈ C, M.Allowed (Stop c d s) u
  simple : (A ++ z :: (B ++ w :: C)).Nodup
  walk : (M.e r :: ((A ++ z :: (B ++ w :: C)) ++ [M.e s])).IsChain (fun u v => adj u (M.ρ v))

/-- A jump forces a simple path from one rim row to another square's
rim column, through a spoke on each side and with no other model
vertices between those spokes. -/
theorem crossing (strict : M.Strict)
    (hr : ∀ i, (univ.filter (adj i)).card = 3)
    (hc : ∀ j, (univ.filter fun i => adj i j).card = 3)
    (he : Expands adj) (hs : Pfaffian adj)
    (u : M.Site a b x) (v : M.Site c d y)
    (apart : max (wing a) (wing b) ≠ max (wing c) (wing d))
    (p : M.Via (fun _ _ => False) x y) :
    ∃ r s, wing r = wing b ∧ wing s = wing c ∧ Nonempty (M.Crossing a b c d r s) := by
  obtain ⟨ha,hd,ne,hx,hy⟩ := jump_spokes strict hr hc he hs u v apart p
  obtain ⟨r,rb,enter⟩ := access strict hr hc he hs ha u.link hx
  obtain ⟨s,sc,leave⟩ := egress strict hr hc he hs hd v.link hy
  obtain ⟨K,L,nd,hk,hl,h⟩ := orderedWalk strict u.link v.link hx hy enter leave p
  obtain ⟨A,z,B,eq,gz,hb⟩ := M.lastGround K r
  obtain ⟨C,w,D,eq',gw,hc'⟩ := M.firstGround L s
  have nr : wing r ≠ 0 := by
    rw [rb]
    exact (by decide : ∀ a b, wing a = 0 → rotunda a b → wing b ≠ 0) _ _ ha u.link
  have ns : wing s ≠ 0 := by
    rw [sc]
    exact (by decide : ∀ c d, wing d = 0 → rotunda c d → wing c ≠ 0) _ _ hd v.link
  have lz : z = M.e r ∨ M.Allowed (Start a b r) z := by
    have m : z ∈ M.e r :: K := by rw [eq]; simp
    exact (List.mem_cons.mp m).imp_right (hk z)
  have lw : w = M.e s ∨ M.Allowed (Stop c d s) w := by
    have m : w ∈ L ++ [M.e s] := by rw [eq']; simp
    exact (List.mem_append.mp m).symm.imp List.mem_singleton.mp (hl w)
  have outsideBC : ∀ i ∈ B ++ C, i ∉ M.ground := by
    intro i hi
    exact (List.mem_append.mp hi).elim (hb i) (hc' i)
  have mid : M.Via (fun _ _ => False) z w := by
    let R := fun i j => adj i (M.ρ j)
    have walk : ((M.e r :: K) ++ (L ++ [M.e s])).IsChain R := by simpa using h
    rw [eq,eq'] at walk
    have cut : (A ++ ((z :: ((B ++ C) ++ [w])) ++ D)).IsChain R := by simpa using walk
    exact ⟨B ++ C,fun _ m => outside (outsideBC _ m),cut.right_of_append.left_of_append⟩
  obtain ⟨hz,hw⟩ := ends strict hr hc he hs ha hd nr ns rb sc (by rwa [rb,sc]) gz gw lz lw mid
  obtain ⟨U,rfl⟩ := stripLeft eq (fun e => M.inner a b u.link z hz ⟨r,e.symm⟩)
  obtain ⟨V,rfl⟩ := stripRight eq' (fun e => M.inner c d v.link w hw ⟨s,e.symm⟩)
  refine ⟨r,s,rb,sc,⟨⟨z,w,U,B ++ C,V,hz,hw,?_,outsideBC,?_,?_,?_⟩⟩⟩
  · exact fun i m => hk i (List.mem_append_left _ m)
  · exact fun i m => hl i (List.mem_append_right _ (List.mem_cons_of_mem _ m))
  · simpa using nd
  · simpa using h
end Model
end CubicBrace

namespace CubicBrace.Rotunda
open Finset Equiv

/-- Delete the two spokes. In a matching with a distinguished edge
we keep only the cost of the other seven edges. -/
def cut (a b c d i j : Fin 8) : Prop :=
  rotunda i j ∧ ¬ (i = a ∧ j = b) ∧ ¬ (i = c ∧ j = d)

instance (a b c d i j : Fin 8) : Decidable (cut a b c d i j) := by unfold cut; infer_instance

def rest (p : Perm (Fin 8)) (t : Option (Fin 8)) (i : Fin 8) : Option (Fin 8) :=
  if some i = t then none else some (p i)

def cost (w : Fin 8 → Fin 8 → ℤˣ) (p : Perm (Fin 8)) (t : Option (Fin 8)) : ℤˣ :=
  Perm.sign p * ∏ i, (rest p t i).elim 1 (w i)

/-- All four possible distinguished edges use the same middle segment.
The cost left over must therefore factor as a row term times a column term. -/
structure Factors (a b c d r s : Fin 8) (w : Fin 8 → Fin 8 → ℤˣ)
    (u v : Fin 8 → ℤˣ) (t : ℤˣ) : Prop where
  ordinary : ∀ p : Perm (Fin 8), (∀ i, cut a b c d i (p i)) → cost w p none = t
  special : ∀ x y, (x = r ∨ x = a) → (y = s ∨ y = d) → ∀ p : Perm (Fin 8),
    p x = y → (∀ i, i ≠ x → cut a b c d i (p i)) → cost w p (some x) = u x * v y

variable {a b c d r s : Fin 8} {w : Fin 8 → Fin 8 → ℤˣ} {u v : Fin 8 → ℤˣ} {t : ℤˣ}

private lemma three (w : Fin 8 → Fin 8 → ℤˣ) (r a : Fin 8) (p q h : Perm (Fin 8)) :
    cost w p r * cost w q a * cost w h none =
      Perm.sign p * Perm.sign q * Perm.sign h *
        ∏ i, ([rest p r i,rest q a i,rest h none i].map
          (fun j => j.elim (1 : ℤˣ) (w i))).prod := by
  simp only [cost,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    prod_mul_distrib]
  ac_rfl

lemma Factors.obstruction (H : Factors a b c d r s w u v t) (p q h P Q K : Perm (Fin 8))
    (hp : p r = s ∧ ∀ i, i ≠ r → cut a b c d i (p i))
    (hq : q a = d ∧ ∀ i, i ≠ a → cut a b c d i (q i))
    (hh : ∀ i, cut a b c d i (h i))
    (hP : P r = d ∧ ∀ i, i ≠ r → cut a b c d i (P i))
    (hQ : Q a = s ∧ ∀ i, i ≠ a → cut a b c d i (Q i))
    (hK : ∀ i, cut a b c d i (K i))
    (rows : ∀ i, List.Perm [rest p r i,rest q a i,rest h none i]
      [rest P r i,rest Q a i,rest K none i])
    (ne : Perm.sign p * Perm.sign q * Perm.sign h ≠ Perm.sign P * Perm.sign Q * Perm.sign K) :
    False := by
  have eq : cost w p r * cost w q a * cost w h none =
      cost w P r * cost w Q a * cost w K none := by
    rw [H.special r s (.inl rfl) (.inl rfl) p hp.1 hp.2,
        H.special a d (.inr rfl) (.inr rfl) q hq.1 hq.2,H.ordinary h hh,
        H.special r d (.inl rfl) (.inr rfl) P hP.1 hP.2,
        H.special a s (.inr rfl) (.inl rfl) Q hQ.1 hQ.2,H.ordinary K hK]
    ac_rfl
  rw [three,three] at eq
  apply ne
  refine mul_right_cancel (eq.trans (congrArg (_ * ·) (prod_congr rfl ?_)))
  intro i _
  exact ((rows i).symm.map _).prod_eq

private lemma case24 (H : Factors 0 2 4 0 2 4 w u v t) : False := by
  let p : Perm (Fin 8) := swap 0 6 * swap 1 3 * swap 2 4 * swap 3 4 * swap 4 5
  let q : Perm (Fin 8) := swap 1 3
  let h : Perm (Fin 8) := swap 0 4 * swap 1 3 * swap 2 4 * swap 3 4 * swap 4 5
  let P : Perm (Fin 8) := swap 0 4 * swap 1 3 * swap 2 4 * swap 3 4 * swap 4 5
  let Q : Perm (Fin 8) := swap 0 4 * swap 1 3 * swap 2 4 * swap 3 4 * swap 4 5
  let K : Perm (Fin 8) := swap 0 6 * swap 1 3
  refine H.obstruction p q h P Q K ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

private lemma case25 (H : Factors 0 2 4 0 2 5 w u v t) : False := by
  let p : Perm (Fin 8) := swap 0 6 * swap 1 3 * swap 2 5 * swap 3 5
  let q : Perm (Fin 8) := swap 1 3
  let h : Perm (Fin 8) := swap 0 4 * swap 1 3 * swap 2 4 * swap 3 4 * swap 4 5
  let P : Perm (Fin 8) := swap 0 4 * swap 1 3 * swap 2 4 * swap 3 4 * swap 4 5
  let Q : Perm (Fin 8) := swap 0 5 * swap 1 3 * swap 2 5 * swap 3 5
  let K : Perm (Fin 8) := swap 0 6 * swap 1 3
  refine H.obstruction p q h P Q K ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

private lemma case34 (H : Factors 0 2 4 0 3 4 w u v t) : False := by
  let p : Perm (Fin 8) := swap 0 6 * swap 1 3 * swap 3 4 * swap 4 5
  let q : Perm (Fin 8) := swap 1 3
  let h : Perm (Fin 8) := swap 0 4 * swap 1 3 * swap 2 4 * swap 3 4 * swap 4 5
  let P : Perm (Fin 8) := swap 0 4 * swap 1 3 * swap 3 4 * swap 4 5
  let Q : Perm (Fin 8) := swap 0 4 * swap 1 3 * swap 2 4 * swap 3 4 * swap 4 5
  let K : Perm (Fin 8) := swap 0 6 * swap 1 3
  refine H.obstruction p q h P Q K ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

private lemma case35 (H : Factors 0 2 4 0 3 5 w u v t) : False := by
  let p : Perm (Fin 8) := swap 0 6 * swap 1 3 * swap 3 5
  let q : Perm (Fin 8) := swap 1 3
  let h : Perm (Fin 8) := swap 0 4 * swap 1 3 * swap 2 4 * swap 3 4 * swap 4 5
  let P : Perm (Fin 8) := swap 0 4 * swap 1 3 * swap 3 4 * swap 4 5
  let Q : Perm (Fin 8) := swap 0 5 * swap 1 3 * swap 2 5 * swap 3 5
  let K : Perm (Fin 8) := swap 0 6 * swap 1 3
  refine H.obstruction p q h P Q K ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

private lemma cost_map (w : Fin 8 → Fin 8 → ℤˣ) (R C p : Perm (Fin 8)) (x : Option (Fin 8)) :
    cost (fun i j => w (R i) (C j)) p x = (Perm.sign C * Perm.sign R⁻¹)⁻¹ *
      cost w (C * p * R⁻¹) (x.map R) := by
  unfold cost
  rw [← Equiv.prod_comp R (fun i => (rest (C * p * R⁻¹) (x.map R) i).elim 1 (w i))]
  have e (i : Fin 8) : rest (C * p * R⁻¹) (x.map R) (R i) = (rest p x i).map C := by
    cases x <;> simp [rest,apply_ite]
  simp only [e,Option.elim_map,Function.comp_def]
  rw [eq_inv_mul_iff_mul_eq,map_mul,map_mul]
  ac_rfl

lemma Factors.relabel (R C : Perm (Fin 8))
    (iso : ∀ i j, rotunda i j → rotunda (R i) (C j))
    (H : Factors (R a) (C b) (R c) (C d) (R r) (C s) w u v t) :
    Factors a b c d r s (fun i j => w (R i) (C j))
      (fun i => (Perm.sign C * Perm.sign R⁻¹)⁻¹ * u (R i)) (fun j => v (C j))
      ((Perm.sign C * Perm.sign R⁻¹)⁻¹ * t) := by
  have ok {i j} (e : cut a b c d i j) : cut (R a) (C b) (R c) (C d) (R i) (C j) :=
    ⟨iso _ _ e.1,fun h => e.2.1 ⟨R.injective h.1,C.injective h.2⟩,
      fun h => e.2.2 ⟨R.injective h.1,C.injective h.2⟩⟩
  constructor
  · intro p hp
    rw [cost_map]
    refine congrArg (_ * ·) (H.ordinary _ ?_)
    intro j
    obtain ⟨i,rfl⟩ := R.surjective j
    simpa using ok (hp i)
  · intro x y hx hy p hxy hp
    rw [cost_map,mul_assoc _ (u (R x))]
    refine congrArg (_ * ·) (H.special (R x) (C y) (hx.imp (congrArg R) (congrArg R))
      (hy.imp (congrArg C) (congrArg C)) _ (by simp [hxy]) ?_)
    intro j
    obtain ⟨i,rfl⟩ := R.surjective j
    intro h
    simpa using ok (hp i (fun e => h (congrArg R e)))

/-- Choose the two deleted spokes first. In these coordinates the
only remaining choices are the two ends of the incoming and outgoing
segments on their respective squares. -/
lemma Factors.impossible (H : Factors a b c d r s w u v t)
    (ha : wing a = 0) (hd : wing d = 0) (hab : rotunda a b) (hcd : rotunda c d)
    (ne : wing b ≠ wing c) (rb : wing r = wing b) (sc : wing s = wing c) : False := by
  have hb := (by decide : ∀ i j, wing i = 0 → rotunda i j → wing j ≠ 0) a b ha hab
  have hc := (by decide : ∀ i j, wing j = 0 → rotunda i j → wing i ≠ 0) c d hd hcd
  obtain ⟨R',C',hc',hb',u₀,_,v₀,iso'⟩ := normalize hc hb ne.symm
  let T : Perm (Fin 8) := swap 2 4 * swap 3 5
  let R := R' * T
  let C := C' * T
  have iso : ∀ i j, rotunda i j → rotunda (R i) (C j) :=
    fun i j e => iso' _ _ ((by decide : ∀ i j, rotunda i j → rotunda (T i) (T j)) _ _ e)
  have h₀ : wing (R 0) = 0 := by rwa [show R 0 = R' 0 from congrArg R' (by decide : T 0 = 0)]
  have k₀ : wing (C 0) = 0 := by rwa [show C 0 = C' 0 from congrArg C' (by decide : T 0 = 0)]
  have e₂ : C 2 = b := (congrArg C' (by decide : T 2 = 4)).trans hb'
  have e₄ : R 4 = c := (congrArg R' (by decide : T 4 = 2)).trans hc'
  subst b c
  have e₀ : R 0 = a := (by decide : ∀ i j z, wing i = 0 → wing j = 0 →
    rotunda i z → rotunda j z → i = j) _ _ _ h₀ ha (iso _ _ (by decide : rotunda 0 2)) hab
  have f₀ : C 0 = d := (by decide : ∀ i j z, wing i = 0 → wing j = 0 →
    rotunda z i → rotunda z j → i = j) _ _ _ k₀ hd (iso _ _ (by decide : rotunda 4 0)) hcd
  subst a d
  have left : ∀ i, rotunda i 2 → R i ≠ R 0 → wing (R i) = wing (C 2) := by
    intro i f g
    exact (by decide : ∀ i j z, wing z = 0 → wing j ≠ 0 → rotunda z j → rotunda i j →
      i ≠ z → wing i = wing j) _ _ _ h₀ hb (iso _ _ (by decide : rotunda 0 2)) (iso _ _ f) g
  have right : ∀ j, rotunda 4 j → C j ≠ C 0 → wing (C j) = wing (R 4) := by
    intro j f g
    exact (by decide : ∀ i j z, wing z = 0 → wing i ≠ 0 → rotunda i z → rotunda i j →
      j ≠ z → wing j = wing i) _ _ _ k₀ hc (iso _ _ (by decide : rotunda 4 0)) (iso _ _ f) g
  have two : ∀ i j l, wing i = wing l → wing j = wing l → i ≠ j → i = l ∨ j = l := by decide
  have hr := two (R 2) (R 3) r ((left 2 (by decide) (R.injective.ne (by decide))).trans rb.symm)
    ((left 3 (by decide) (R.injective.ne (by decide))).trans rb.symm) (R.injective.ne (by decide))
  have hs := two (C 4) (C 5) s ((right 4 (by decide) (C.injective.ne (by decide))).trans sc.symm)
    ((right 5 (by decide) (C.injective.ne (by decide))).trans sc.symm) (C.injective.ne (by decide))
  rcases hr with hr | hr <;> rcases hs with hs | hs <;> subst r s
  · exact case24 (relabel R C iso H)
  · exact case25 (relabel R C iso H)
  · exact case34 (relabel R C iso H)
  · exact case35 (relabel R C iso H)
end CubicBrace.Rotunda

namespace CubicBrace.Model
open Finset Equiv Rotunda
open scoped Classical

variable {k : ℕ} {adj : Fin k → Fin k → Prop} {M : Model adj rotunda}
    {a b c d r s : Fin 8}

/-- The route must avoid every remaining edge independent of its ends.
It may replace an edge even when the original entry was present. -/
structure Route (M : Model adj rotunda) (a b c d x y : Fin 8) (L : List (Fin k)) : Prop where
  simple : L.Nodup
  walk : (M.e x :: (L ++ [M.e y])).IsChain (fun i j => adj i (M.ρ j))
  allowed : ∀ z ∈ L, M.Allowed (fun i j => cut a b c d i j → i = x ∨ j = y) z

/-- A common middle section of four routes lets us separate the
path weights into row and column factors. Transfer uses the same
background permutation for every detour, hence the same constant. -/
lemma factors_of_routes {W : Fin k → Fin k → ℤˣ} {z : ℤˣ}
    (hs : ∀ π : Perm (Fin k), (∀ i, adj i (π i)) → score W π = z)
    (U V : Fin 8 → ℤˣ)
    (paths : ∀ x y, (x = r ∨ x = a) → (y = s ∨ y = d) →
      ∃ L, M.Route a b c d x y L ∧ pathWeight W M.ρ (M.e x) (M.e y) L = U x * V y) :
    ∃ w u v t, Factors a b c d r s w u v t := by
  let t := (score W M.ρ)⁻¹ * z
  let w := fun i j => pathWeight W M.ρ (M.e i) (M.e j) (M.path i j)
  refine ⟨w,fun i => t * (U i)⁻¹,fun j => (V j)⁻¹,t,?_,?_⟩
  · intro p hp
    simpa [cost,rest,w,t] using M.transfer hs p (fun i => (hp i).1)
  intro x y hx hy p e hp
  obtain ⟨L,g,len⟩ := paths x y hx hy
  let F := fun i j => cut a b c d i j ∧ i ≠ x
  obtain ⟨N,eq,emb,change,keep⟩ := M.detour F (fun _ _ f => f.1.1)
    (a := x) (b := y) (fun f => f.2 rfl) L g.simple (fun z hz => (g.allowed z hz).1) g.walk
    (fun i j f hi hj z hz m =>
      ((g.allowed z hz).2 _ _ f.1.1 m f.1).elim (Ne.symm hi) (Ne.symm hj))
  have val := N.transfer hs p (by
    intro i
    by_cases hi : i = x
    · exact .inr ⟨hi,hi.symm ▸ e⟩
    · exact .inl ⟨hp i hi,hi⟩)
  rw [eq,emb] at val
  have prod : (∏ i, pathWeight W M.ρ (M.e i) (M.e (p i)) (N.path i (p i))) =
      (∏ i, (rest p x i).elim 1 (w i)) * (U x * V y) := by
    rw [← prod_ite_eq' univ x (fun _ => U x * V y) |>.trans
      (if_pos (mem_univ x)), ← prod_mul_distrib]
    refine prod_congr rfl ?_
    intro i _
    by_cases hi : i = x
    · subst i
      simp [rest,e,change,len]
    · rw [keep i (p i) ⟨hp i hi,hi⟩]
      simp [rest,hi,w]
  rw [prod,← mul_assoc] at val
  rw [mul_assoc,← mul_inv,eq_mul_inv_iff_mul_eq]
  exact val

namespace Crossing

variable (X : M.Crossing a b c d r s)

include X

lemma prefixPath (strict : M.Strict) (hab : rotunda a b) (x : Fin 8) (hx : x = r ∨ x = a) :
    ∃ L : List (Fin k), (L ++ [X.z]).Nodup ∧
      (M.e x :: (L ++ [X.z])).IsChain (fun i j => adj i (M.ρ j)) ∧
      (∀ u ∈ L ++ [X.z], M.Allowed (Start a b x) u) ∧
      (L = X.A ∨ ∀ u ∈ L ++ [X.z], u ∈ M.path a b) := by
  rcases hx with rfl | rfl
  · have nd : ((X.A ++ [X.z]) ++ (X.B ++ X.w :: X.C)).Nodup := by simpa using X.simple
    have h : ((M.e x :: (X.A ++ [X.z])) ++ (X.B ++ X.w :: (X.C ++ [M.e s]))).IsChain
        (fun i j => adj i (M.ρ j)) := by simpa using X.walk
    refine ⟨X.A,(List.nodup_append'.mp nd).1,h.left_of_append,?_,.inl rfl⟩
    intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · exact X.left _ hu
    · rw [List.mem_singleton.mp hu]
      exact allowed_on strict hab X.start (.inr ⟨rfl,rfl⟩)
  · obtain ⟨L,K,e⟩ := List.mem_iff_append.mp X.start
    have eq : M.path x b = (L ++ [X.z]) ++ K := by simp [e]
    have nd := M.simple _ _ hab
    have h := M.chain _ _ hab
    rw [eq] at nd h
    rw [List.append_assoc,← List.cons_append] at h
    have sub : ∀ u ∈ L ++ [X.z], u ∈ M.path x b := fun u hu => eq.symm ▸ List.mem_append_left K hu
    exact ⟨L,(List.nodup_append'.mp nd).1,h.left_of_append,
      fun _ hu => allowed_on strict hab (sub _ hu) (.inr ⟨rfl,rfl⟩),.inr sub⟩

lemma suffixPath (strict : M.Strict) (hcd : rotunda c d) (y : Fin 8) (hy : y = s ∨ y = d) :
    ∃ K : List (Fin k), (X.w :: K).Nodup ∧
      (X.w :: (K ++ [M.e y])).IsChain (fun i j => adj i (M.ρ j)) ∧
      (∀ u ∈ X.w :: K, M.Allowed (Stop c d y) u) ∧
      (K = X.C ∨ ∀ u ∈ X.w :: K, u ∈ M.path c d) := by
  rcases hy with rfl | rfl
  · have nd : (((X.A ++ [X.z]) ++ X.B) ++ X.w :: X.C).Nodup := by simpa using X.simple
    have h : ((M.e r :: (X.A ++ X.z :: X.B)) ++ (X.w :: (X.C ++ [M.e y]))).IsChain
        (fun i j => adj i (M.ρ j)) := by simpa using X.walk
    refine ⟨X.C,(List.nodup_append'.mp nd).2.1,h.right_of_append,?_,.inl rfl⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact allowed_on strict hcd X.stop (.inr ⟨rfl,rfl⟩)
    · exact X.right _ hu
  · obtain ⟨L,K,e⟩ := List.mem_iff_append.mp X.stop
    have nd := M.simple _ _ hcd
    have h := M.chain _ _ hcd
    rw [e] at nd h
    have h' : ((M.e c :: L) ++ (X.w :: (K ++ [M.e y]))).IsChain
        (fun i j => adj i (M.ρ j)) := by simpa using h
    have sub : ∀ u ∈ X.w :: K, u ∈ M.path c y := fun u hu => e.symm ▸ List.mem_append_right L hu
    exact ⟨K,(List.nodup_append'.mp nd).2.1,h'.right_of_append,
      fun _ hu => allowed_on strict hcd (sub _ hu) (.inr ⟨rfl,rfl⟩),.inr sub⟩

/-- Use either the access route or the original spoke at each end,
independently. The original spokes cannot meet the opposite segment,
and the middle lies entirely outside the model. -/
lemma factors (strict : M.Strict) (hs : Pfaffian adj) (hab : rotunda a b) (hcd : rotunda c d)
    (ha : wing a = 0) (hd : wing d = 0) (ne : wing b ≠ wing c)
    (rb : wing r = wing b) (sc : wing s = wing c) :
    ∃ w u v t, Factors a b c d r s w u v t := by
  have hb := (by decide : ∀ i j, wing i = 0 → rotunda i j → wing j ≠ 0) a b ha hab
  have hc := (by decide : ∀ i j, wing j = 0 → rotunda i j → wing i ≠ 0) c d hd hcd
  let L := fun x => if h : x = r ∨ x = a then (X.prefixPath strict hab x h).choose else []
  let K := fun y => if h : y = s ∨ y = d then (X.suffixPath strict hcd y h).choose else []
  obtain ⟨W,z,hs⟩ := hs
  refine factors_of_routes (M := M) (W := W) (z := z) hs
    (fun x => (-1) * pathWeight W M.ρ (M.e x) X.w ((L x ++ [X.z]) ++ X.B))
    (fun y => pathWeight W M.ρ X.w (M.e y) (K y)) ?_
  intro x y hx hy
  have el : L x = (X.prefixPath strict hab x hx).choose := dif_pos hx
  have ek : K y = (X.suffixPath strict hcd y hy).choose := dif_pos hy
  have left := (X.prefixPath strict hab x hx).choose_spec
  have right := (X.suffixPath strict hcd y hy).choose_spec
  rw [← el] at left
  rw [← ek] at right
  obtain ⟨nl,pl,al,sl⟩ := left
  obtain ⟨nk,pk,ak,sk⟩ := right
  have nd : (((X.A ++ [X.z]) ++ X.B) ++ X.w :: X.C).Nodup := by simpa using X.simple
  obtain ⟨nab,_,dac⟩ := List.nodup_append'.mp nd
  obtain ⟨_,nb,dab⟩ := List.nodup_append'.mp nab
  have dl : List.Disjoint (L x ++ [X.z]) X.B := by
    rcases sl with e | sub
    · rw [e]
      exact dab
    · exact fun _ hu m => X.middle _ m (path_mem hab (sub _ hu))
  have dk : List.Disjoint X.B (X.w :: K y) := by
    rcases sk with e | sub
    · rw [e]
      exact fun _ hu => dac (List.mem_append_right _ hu)
    · exact fun _ m hu => X.middle _ m (path_mem hcd (sub _ hu))
  have apart : List.Disjoint (L x ++ [X.z]) (X.w :: K y) := by
    intro z l k
    rcases sl with e | sub
    · rcases sk with f | sub
      · rw [e] at l
        rw [f] at k
        exact dac (List.mem_append_left _ l) k
      · rcases (al _ l).2 _ _ hcd (sub _ k) with eq | eq
        · rcases hx with h | h
          · exact ne (rb.symm.trans (congrArg wing (h.symm.trans eq.symm)))
          · exact hc ((congrArg wing (eq.trans h)).trans ha)
        · exact hc ((congrArg wing eq.1).trans ha)
    · rcases (ak _ k).2 _ _ hab (sub _ l) with eq | eq
      · rcases hy with h | h
        · exact ne ((congrArg wing (eq.trans h)).trans sc)
        · exact hb ((congrArg wing (eq.trans h)).trans hd)
      · exact hb ((congrArg wing eq.1).trans hd)
  let R := fun i j => adj i (M.ρ j)
  have mid : (X.z :: (X.B ++ [X.w])).IsChain R := by
    have h : ((M.e r :: X.A) ++ ((X.z :: (X.B ++ [X.w])) ++ (X.C ++ [M.e s]))).IsChain R := by
      simpa using X.walk
    exact h.right_of_append.left_of_append
  have f : ((M.e x :: L x) ++ [X.z]).IsChain R := pl
  have g : ([X.z] ++ (X.B ++ [X.w])).IsChain R := mid
  have i : ((M.e x :: ((L x ++ [X.z]) ++ X.B)) ++ [X.w]).IsChain R := by
    simpa using f.append_overlap g (by simp)
  have j : ([X.w] ++ (K y ++ [M.e y])).IsChain R := pk
  refine ⟨((L x ++ [X.z]) ++ X.B) ++ X.w :: K y,⟨(nl.append nb dl).append nk ?_,?_,?_⟩,
    pathWeight_append ..⟩
  · intro z m
    exact (List.mem_append.mp m).elim (fun h => apart h) (fun h => dk h)
  · simpa using i.append_overlap j (by simp)
  · intro z m
    rcases List.mem_append.mp m with m | m
    · rcases List.mem_append.mp m with m | m
      · obtain ⟨off,H⟩ := al _ m
        exact ⟨off,fun i j f h e => .inl ((H i j f h).resolve_right e.2.1)⟩
      · obtain ⟨off,H⟩ := outside (X.middle _ m)
        exact ⟨off,fun i j f h => (H i j f h).elim⟩
    · obtain ⟨off,H⟩ := ak _ m
      exact ⟨off,fun i j f h e => .inr ((H i j f h).resolve_right fun q => e.2.2 q.symm)⟩

end Crossing

/-- The no-jump conclusion of Robertson, Seymour and Thomas 5.5 for
a cubic Pfaffian brace. We only
forbid paths following the fixed matching off the subdivision here. -/
theorem noJump (strict : M.Strict)
    (hr : ∀ i, (univ.filter (adj i)).card = 3)
    (hc : ∀ j, (univ.filter fun i => adj i j).card = 3)
    (he : Expands adj) (hs : Pfaffian adj)
    {x y : Fin k} (u : M.Site a b x) (v : M.Site c d y)
    (p : M.Via (fun _ _ => False) x y) :
    max (wing a) (wing b) = max (wing c) (wing d) := by
  by_contra ne
  obtain ⟨ha,hd,n,_,_⟩ := jump_spokes strict hr hc he hs u v ne p
  obtain ⟨r,s,rb,sc,⟨X⟩⟩ := crossing strict hr hc he hs u v ne p
  obtain ⟨_,_,_,_,H⟩ := X.factors strict hs u.link v.link ha hd n rb sc
  exact H.impossible ha hd u.link v.link n rb sc

end CubicBrace.Model

namespace CubicBrace.Model
open Finset Equiv
open scoped Classical

variable {k : ℕ} {adj : Fin k → Fin k → Prop} {M : Model adj rotunda}
    {a b c d : Fin 8} {x y : Fin k}

def Center (M : Model adj rotunda) (x : Fin k) := ∃ i, wing i = 0 ∧ M.e i = x

lemma Site.ground_mem (h : M.Site a b x) : x ∈ M.ground := by
  rcases h with ⟨_,rfl,_⟩ | ⟨f,m⟩
  · exact M.branch_mem _
  · exact path_mem f m

lemma Site.offCenter (h : M.Site a b x) : ¬ M.Center x := by
  rintro ⟨i,hi,rfl⟩
  rcases h with ⟨_,e,n⟩ | ⟨f,m⟩
  · exact n (M.inj e ▸ hi)
  · exact M.inner _ _ f _ m ⟨_,rfl⟩

lemma Site.ofDual (h : M.dual.Site a b x) : M.Site b a x := by
  rcases h with ⟨rfl,rfl,h⟩ | ⟨f,p⟩
  · exact .inl ⟨rfl,rfl,h⟩
  · exact .inr ⟨(by decide : ∀ i j, rotunda i j → rotunda j i) _ _ f,
      List.mem_reverse.mp p⟩

lemma Site.unique (h : M.Site a b x) (g : M.Site c d x) (strict : M.Strict) :
    a = c ∧ b = d := by
  rcases h with ⟨rfl,rfl,_⟩ | ⟨f,m⟩ <;> rcases g with ⟨rfl,e,_⟩ | ⟨f',m'⟩
  · exact ⟨M.inj e,M.inj e⟩
  · exact (M.inner _ _ f' _ m' ⟨_,rfl⟩).elim
  · exact (M.inner _ _ f _ m ⟨_,e.symm⟩).elim
  · exact strict _ _ _ _ f f' _ m m'

/-- At a central row, the first column on each spoke lies in the
corresponding component, even for an unsubdivided spoke. -/
lemma firstSpoke (M : Model adj rotunda) (ha : wing a = 0) (hab : rotunda a b) :
    ∃ x, adj (M.e a) (M.ρ x) ∧ ∃ i, M.Site i b x := by
  have p := M.chain a b hab
  cases e : M.path a b with
  | nil =>
    rw [e] at p
    rw [List.nil_append,List.isChain_pair] at p
    exact ⟨M.e b,p,b,.inl ⟨rfl,rfl,
      (by decide : ∀ i j, wing i = 0 → rotunda i j → wing j ≠ 0) _ _ ha hab⟩⟩
  | cons u L =>
    rw [e] at p
    exact ⟨u,(List.isChain_cons_cons.mp p).1,a,.inr ⟨hab,by simp [e]⟩⟩

/-- Cubicity leaves no fourth edge from a center vertex into the
complement of the model. -/
lemma saturated (strict : M.Strict) (hr : ∀ i, (univ.filter (adj i)).card = 3)
    (ha : wing a = 0) (e : adj (M.e a) (M.ρ x)) :
    ∃ i j, rotunda a j ∧ M.Site i j x := by
  let S := univ.filter (rotunda a)
  let N := univ.filter (adj (M.e a))
  let f := fun j => if h : rotunda a j then (M.firstSpoke ha h).choose else x
  have h (j) (m : j ∈ S) : adj (M.e a) (M.ρ (f j)) ∧ ∃ i, M.Site i j (f j) := by
    have g := (mem_filter.mp m).2
    dsimp [f]
    rw [dif_pos g]
    exact (M.firstSpoke ha g).choose_spec
  have inj : Set.InjOn (fun j => M.ρ (f j)) S := by
    intro i hi j hj eq
    obtain ⟨_,p⟩ := (h i hi).2
    obtain ⟨_,q⟩ := (h j hj).2
    have ef : f i = f j := M.ρ.injective eq
    rw [ef] at p
    exact (p.unique q strict).2
  have sz : S.card = 3 := (by decide : ∀ i, wing i = 0 → (univ.filter (rotunda i)).card = 3) _ ha
  have eq : S.image (fun j => M.ρ (f j)) = N := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro z hz
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
      exact mem_filter.mpr ⟨mem_univ _,(h _ hj).1⟩
    · rw [card_image_of_injOn inj,sz]
      exact (hr _).le
  obtain ⟨j,hj,eq'⟩ := mem_image.mp (eq.symm ▸ (show M.ρ x ∈ N from mem_filter.mpr ⟨mem_univ _,e⟩))
  obtain ⟨i,site⟩ := (h j hj).2
  exact ⟨i,j,(mem_filter.mp hj).2,M.ρ.injective eq' ▸ site⟩

lemma noGround (h : M.Allowed (fun _ _ => False) x) : x ∉ M.ground := by
  intro m
  obtain ⟨i,j,f,p⟩ := (mem_filter.mp m).2.resolve_left h.1
  exact h.2 i j f p

lemma Via.fromCenter (h : M.Via (fun _ _ => False) x y)
    (strict : M.Strict) (hr : ∀ i, (univ.filter (adj i)).card = 3)
    (hx : M.Center x) : ∃ i j, M.Site i j y := by
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨L,hl,p⟩ := h
  cases L with
  | nil =>
    rw [List.nil_append,List.isChain_pair] at p
    obtain ⟨i,j,_,q⟩ := saturated strict hr ha p
    exact ⟨i,j,q⟩
  | cons u L =>
    have e := (List.isChain_cons_cons.mp p).1
    obtain ⟨_,_,_,q⟩ := saturated strict hr ha e
    exact (noGround (hl u (by simp)) q.ground_mem).elim

/-- Every noncentral index has an exit to a square, possibly of
length zero. A positive-length exit starts outside the entire model. -/
def ExitTo (M : Model adj rotunda) (x : Fin k) (t : ℕ) :=
  ∃ a b y, M.Site a b y ∧ t = max (wing a) (wing b) ∧
    (x = y ∨ (M.Allowed (fun _ _ => False) x ∧ M.Via (fun _ _ => False) x y))

lemma hasExitTo (strict : M.Strict) (hc : ∀ j, (univ.filter fun i => adj i j).card = 3)
    (he : Expands adj) (nx : ¬ M.Center x) : ∃ t, M.ExitTo x t := by
  by_cases gx : x ∈ M.ground
  · rcases (mem_filter.mp gx).2 with ⟨i,rfl⟩ | ⟨i,j,e,h⟩
    · exact ⟨_,i,i,_,.inl ⟨rfl,rfl,fun h => nx ⟨i,h,rfl⟩⟩,rfl,.inl rfl⟩
    · exact ⟨_,i,j,_,.inr ⟨e,h⟩,rfl,.inl rfl⟩
  have miss : ∃ z ∈ insert x M.ground, z ∉ ({x} : Finset (Fin k)) := by
    refine ⟨M.e 0,mem_insert_of_mem (M.branch_mem _),?_⟩
    exact fun e => gx (mem_singleton.mp e ▸ M.branch_mem 0)
  obtain ⟨z,hz,y,hy,h,L,_,hl,p⟩ := augment he hc M.ρ (insert x M.ground) {x} {x}
    (fun u hu => M.off u (outside ((not_or.mp (mem_insert.not.mp hu)).2)).1)
    (singleton_subset_iff.mpr (mem_insert_self ..)) (singleton_nonempty _) (by omega) miss
  have ze := mem_singleton.mp hz
  subst z
  have v : M.Via (fun _ _ => False) x y :=
    ⟨L,fun u m => outside (not_or.mp (mem_insert.not.mp (hl u m).1)).2,p⟩
  have gy := (mem_insert.mp hy).resolve_left (fun e => h (mem_singleton.mpr e))
  rcases (mem_filter.mp gy).2 with ⟨i,rfl⟩ | ⟨i,j,e,m⟩
  · have ni : wing i ≠ 0 := by
      intro hi
      obtain ⟨_,_,q⟩ := v.reverseOutside.fromCenter strict.dual (fun i => hc (M.ρ i)) ⟨i,hi,rfl⟩
      exact gx q.ofDual.ground_mem
    exact ⟨_,i,i,_,.inl ⟨rfl,rfl,ni⟩,rfl,.inr ⟨outside gx,v⟩⟩
  · exact ⟨_,i,j,_,.inr ⟨e,m⟩,rfl,.inr ⟨outside gx,v⟩⟩

variable {i j : ℕ}

lemma compatible (strict : M.Strict)
    (nj : ∀ {a b c d u v}, M.Site a b u → M.Site c d v → M.Via (fun _ _ => False) u v →
      max (wing a) (wing b) = max (wing c) (wing d))
    (left : M.dual.ExitTo x i) (right : M.ExitTo y j) (edge : x = y ∨ adj x (M.ρ y)) :
    i = j := by
  obtain ⟨a,b,u,h,rfl,f⟩ := left
  obtain ⟨c,d,v,g,rfl,q⟩ := right
  rw [max_comm (wing a)]
  have p := h.ofDual
  have mid : u = y ∨ M.Via (fun _ _ => False) u y := by
    rcases f with rfl | ⟨off,path⟩
    · exact edge.imp_right fun e => ⟨[],by simp,List.isChain_pair.mpr e⟩
    right
    rcases edge with rfl | e
    · exact path.reverseDual
    have ax : M.Allowed (fun _ _ => False) x := by
      refine ⟨off.1,?_⟩
      intro l m r z
      exact off.2 _ _ ((by decide : ∀ i j, rotunda i j → rotunda j i) _ _ r)
        (List.mem_reverse.mpr z)
    exact path.reverseDual.join ax ⟨[],by simp,List.isChain_pair.mpr e⟩
  rcases mid with rfl | via
  · rcases q with rfl | ⟨_,k⟩
    · obtain ⟨rfl,rfl⟩ := p.unique g strict
      rfl
    · exact nj p g k
  · rcases q with rfl | ⟨off,k⟩
    · exact nj p g via
    · exact nj p g (via.join off k)

/-- A partition of the paired row and column indices into three wings
and the center (label zero). No edge runs between distinct wings. -/
structure Split (M : Model adj rotunda) where
  color : Fin k → ℕ
  bound : ∀ x, color x < 4
  zero : ∀ x, color x = 0 ↔ M.Center x
  branch : ∀ i, color (M.e i) = wing i
  site : ∀ {a b x}, M.Site a b x → color x = max (wing a) (wing b)
  edge : ∀ {x y}, adj x (M.ρ y) → color x ≠ 0 → color y ≠ 0 → color x = color y

lemma splitOfNoJump (strict : M.Strict) (hr : ∀ i, (univ.filter (adj i)).card = 3)
    (hc : ∀ j, (univ.filter fun i => adj i j).card = 3) (he : Expands adj)
    (nj : ∀ {a b c d u v}, M.Site a b u → M.Site c d v → M.Via (fun _ _ => False) u v →
      max (wing a) (wing b) = max (wing c) (wing d)) :
    Nonempty M.Split := by
  have enter (x) (hx : ¬ M.Center x) : ∃ i, M.dual.ExitTo x i :=
    hasExitTo strict.dual (degDual M.ρ hr) (reverseExpansion he hc M.ρ) hx
  let f := fun x => if h : M.Center x then 0 else (hasExitTo strict hc he h).choose
  have reach (x) (h : ¬ M.Center x) : M.ExitTo x (f x) := by
    dsimp [f]
    rw [dif_neg h]
    exact (hasExitTo strict hc he h).choose_spec
  have zero (x) : f x = 0 ↔ M.Center x := by
    by_cases h : M.Center x
    · simp [f,h]
    obtain ⟨a,b,_,p,e,_⟩ := reach x h
    exact iff_of_false (e ▸ (by decide : ∀ a b, rotunda a b → max (wing a) (wing b) ≠ 0)
      a b p.link) h
  have site : ∀ {a b x}, M.Site a b x → f x = max (wing a) (wing b) := by
    intro a b x g
    have l : M.dual.ExitTo x (max (wing a) (wing b)) :=
      ⟨b,a,x,g.dual,max_comm ..,.inl rfl⟩
    exact (compatible strict nj l (reach x g.offCenter) (.inl rfl)).symm
  refine ⟨⟨f,?_,zero,?_,site,?_⟩⟩
  · intro x
    by_cases h : M.Center x
    · rw [(zero x).mpr h]
      decide
    obtain ⟨a,b,_,_,e,_⟩ := reach x h
    rw [e]
    exact (by decide : ∀ a b, max (wing a) (wing b) < 4) a b
  · intro i
    by_cases h : wing i = 0
    · exact ((zero _).mpr ⟨i,h,rfl⟩).trans h.symm
    exact (site (a := i) (b := i) (.inl ⟨rfl,rfl,h⟩)).trans (max_self _)
  · intro x y e hx hy
    have nx := mt (zero x).mpr hx
    obtain ⟨i,l⟩ := enter x nx
    exact (compatible strict nj l (reach x nx) (.inl rfl)).symm.trans
      (compatible strict nj l (reach y (mt (zero y).mpr hy)) (.inr e))

namespace Split

def dual (S : M.Split) : M.dual.Split where
  color := S.color
  bound := S.bound
  zero := S.zero
  branch := S.branch
  site := fun h => (S.site h.ofDual).trans (max_comm ..)
  edge := fun e hx hy => (S.edge e hy hx).symm

/-- Each center has exactly one neighbor in each of the three wings.
Thus completing the central square within one part restores degree three. -/
lemma onePerWing (S : M.Split) (hr : ∀ i, (univ.filter (adj i)).card = 3)
    (hx : S.color x = 0) (t : ℕ) (ht : 1 ≤ t) (lt : t < 4) :
    ∃! y, adj x (M.ρ y) ∧ S.color y = t := by
  obtain ⟨a,ha,rfl⟩ := (S.zero _).mp hx
  let N := univ.filter fun y => adj (M.e a) (M.ρ y)
  let T : Finset ℕ := {1,2,3}
  have sub : T ⊆ N.image S.color := by
    intro i hi
    obtain ⟨b,hab,e⟩ := (by decide : ∀ a, wing a = 0 →
      ∀ i ∈ ({1,2,3} : Finset ℕ), ∃ b, rotunda a b ∧ wing b = i) a ha i hi
    obtain ⟨y,edge,j,p⟩ := M.firstSpoke ha hab
    have hb := (by decide : ∀ a b, wing a = 0 → rotunda a b → wing b ≠ 0) a b ha hab
    refine mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,edge⟩,?_⟩
    rw [S.site p,← e]
    exact (by decide : ∀ i j, rotunda i j → wing j ≠ 0 → max (wing i) (wing j) = wing j)
      _ _ p.link hb
  have sz : N.card = 3 := degDual M.ρ hr (M.e a)
  have inj : Set.InjOn S.color N := injOn_of_card_image_eq (le_antisymm card_image_le
    (le_trans (sz.trans (by decide : 3 = T.card)).le (card_le_card sub)))
  have mem : t ∈ T := by simp [T]; omega
  obtain ⟨y,hy,ey⟩ := mem_image.mp (sub mem)
  exact ⟨y,⟨(mem_filter.mp hy).2,ey⟩,fun z hz =>
    inj (mem_filter.mpr ⟨mem_univ _,hz.1⟩) hy (hz.2.trans ey.symm)⟩

lemma onePerWingCol (S : M.Split) (hc : ∀ j, (univ.filter fun i => adj i j).card = 3)
    (hy : S.color y = 0) (t : ℕ) (ht : 1 ≤ t) (lt : t < 4) :
    ∃! x, adj x (M.ρ y) ∧ S.color x = t :=
  S.dual.onePerWing (fun i => hc (M.ρ i)) hy t ht lt

end Split

/-- The separation conclusion corresponding to RST 5.9. In the cubic
case the centers are saturated, so directed access in both directions
suffices to pass from no jumps to an undirected separation. -/
theorem separation (strict : M.Strict) (hr : ∀ i, (univ.filter (adj i)).card = 3)
    (hc : ∀ j, (univ.filter fun i => adj i j).card = 3) (he : Expands adj)
    (hs : Pfaffian adj) : Nonempty M.Split :=
  splitOfNoJump strict hr hc he (fun u v p => noJump strict hr hc he hs u v p)

end CubicBrace.Model

namespace CubicBrace.Model.Split
open Finset Equiv
open scoped Classical
variable {k n t : ℕ} {adj : Fin k → Fin k → Prop} {M : Model adj rotunda}
    {S : M.Split}

lemma centers (S : M.Split) (x : Fin k) :
    S.color x = 0 ↔ x = M.e 0 ∨ x = M.e 1 := by
  rw [S.zero]
  constructor
  · rintro ⟨i,h,rfl⟩
    rcases (by decide : ∀ i, wing i = 0 → i = 0 ∨ i = 1) i h with rfl | rfl <;> simp
  rintro (rfl | rfl)
  · exact ⟨0,by decide,rfl⟩
  · exact ⟨1,by decide,rfl⟩

/-- One wing and both centers, indexed afresh for induction. -/
structure Piece (S : M.Split) (t n : ℕ) where
  pos : 1 ≤ t
  lt : t < 4
  e : Fin n → Fin k
  inj : Function.Injective e
  range : ∀ x, x ∈ Set.range e ↔ S.color x = 0 ∨ S.color x = t

lemma pieceExists (S : M.Split) (ht : 1 ≤ t) (lt : t < 4) :
    ∃ n, Nonempty (S.Piece t n) := by
  let D := univ.filter fun x => S.color x = 0 ∨ S.color x = t
  let f := D.equivFin.symm
  refine ⟨D.card,⟨⟨ht,lt,fun i => (f i).val,fun _ _ h => f.injective (Subtype.ext h),?_⟩⟩⟩
  intro x
  constructor
  · rintro ⟨i,rfl⟩
    exact (mem_filter.mp (f i).property).2
  · intro h
    obtain ⟨i,e⟩ := f.surjective ⟨x,mem_filter.mpr ⟨mem_univ _,h⟩⟩
    exact ⟨i,congrArg Subtype.val e⟩

namespace Piece
variable (P : S.Piece t n)

def central (i : Fin n) := S.color (P.e i) = 0

def graph (i j : Fin n) :=
  adj (P.e i) (M.ρ (P.e j)) ∨ (P.central i ∧ P.central j)

def dual : S.dual.Piece t n := ⟨P.pos,P.lt,P.e,P.inj,P.range⟩

include P in
lemma smaller : n < k := by
  have someWing : ∃ i, wing i ≠ 0 ∧ wing i ≠ t := by
    by_cases h : t = 1
    · exact ⟨4,by decide,by rw [h]; decide⟩
    exact ⟨2,by decide,Ne.symm h⟩
  obtain ⟨i,hi,ne⟩ := someWing
  have miss : M.e i ∉ univ.image P.e := by
    intro h
    obtain ⟨j,_,e⟩ := mem_image.mp h
    have m := (P.range _).mp ⟨j,e⟩
    rw [S.branch] at m
    exact m.elim hi ne
  have h := card_lt_card ((ssubset_iff_of_subset (subset_univ _)).mpr
    ⟨_,mem_univ _,miss⟩)
  rwa [card_image_of_injective _ P.inj,card_univ,card_univ,Fintype.card_fin,Fintype.card_fin] at h

lemma inside {i : Fin n} (h : ¬ P.central i) {y} (a : adj (P.e i) (M.ρ y)) :
    y ∈ Set.range P.e := by
  rw [P.range]
  by_cases z : S.color y = 0
  · exact .inl z
  exact .inr ((S.edge a h z).symm.trans (((P.range _).mp ⟨i,rfl⟩).resolve_left h))

lemma row (hr : ∀ i, (univ.filter (adj i)).card = 3) (i : Fin n) :
    (univ.filter (P.graph i)).card = 3 := by
  rw [← card_image_of_injective _ P.inj]
  by_cases hi : P.central i
  · obtain ⟨z,⟨az,hz⟩,uz⟩ := S.onePerWing hr hi t P.pos P.lt
    have eq : (univ.filter (P.graph i)).image P.e = {M.e 0,M.e 1,z} := by
      ext y
      simp only [mem_image,mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
      constructor
      · rintro ⟨j,h,rfl⟩
        rcases (P.range _).mp ⟨j,rfl⟩ with c | w
        · exact ((S.centers _).mp c).imp_right Or.inl
        have a := h.resolve_right fun q => Nat.ne_of_gt P.pos (w.symm.trans q.2)
        exact .inr (.inr (uz _ ⟨a,w⟩))
      · intro h
        rcases (or_assoc ..).mpr h with c | rfl
        · have cy := (S.centers _).mpr c
          obtain ⟨j,rfl⟩ := (P.range y).mpr (.inl cy)
          exact ⟨j,.inr ⟨hi,cy⟩,rfl⟩
        · obtain ⟨j,rfl⟩ := (P.range _).mpr (.inr hz)
          exact ⟨j,.inl az,rfl⟩
    have nz : S.color z ≠ 0 := hz.symm ▸ Nat.ne_of_gt P.pos
    have nh := mt (S.centers z).mpr nz
    exact card_eq_three.mpr ⟨_,_,_,M.inj.ne (by decide : (0 : Fin 8) ≠ 1),
      Ne.symm (not_or.mp nh).1,Ne.symm (not_or.mp nh).2,eq⟩
  · have eq : (univ.filter (P.graph i)).image P.e =
        univ.filter fun y => adj (P.e i) (M.ρ y) := by
      ext y
      simp only [mem_image,mem_filter,mem_univ,true_and]
      constructor
      · rintro ⟨j,h,rfl⟩
        exact h.resolve_right fun q => hi q.1
      · intro a
        obtain ⟨j,rfl⟩ := P.inside hi a
        exact ⟨j,.inl a,rfl⟩
    rw [eq]
    exact degDual M.ρ hr _

lemma col (hc : ∀ j, (univ.filter fun i => adj i j).card = 3) (j : Fin n) :
    (univ.filter fun i => P.graph i j).card = 3 := by
  have flip : (fun i => P.graph i j) = P.dual.graph j := by
    funext i
    exact propext (or_congr Iff.rfl and_comm)
  exact (congrArg (fun f : Fin n → Prop => (univ.filter f).card) flip).trans
    (P.dual.row (fun i => hc (M.ρ i)) _)

end Piece
end CubicBrace.Model.Split

namespace CubicBrace.Model.Split
open Finset Equiv
open scoped Classical
variable {k n t : ℕ} {adj : Fin k → Fin k → Prop} {M : Model adj rotunda}
    {S : M.Split}

namespace Piece
variable (P : S.Piece t n)

/-- For noncentral rows, restriction to the piece loses no neighbors. -/
lemma escapeWing (he : Expands adj) (hc : ∀ j, (univ.filter fun i => adj i j).card = 3)
    (A C : Finset (Fin n)) (pos : A.Nonempty) (small : C.card ≤ A.card + 1)
    (none : ∀ i ∈ A, ¬ P.central i) :
    ∃ i ∈ A, ∃ j ∉ C, adj (P.e i) (M.ρ (P.e j)) := by
  have size : (C.image P.e).card ≤ (A.image P.e).card + 1 := by
    rwa [card_image_of_injective _ P.inj,card_image_of_injective _ P.inj]
  have miss : ∃ z, z ∉ C.image P.e := by
    by_contra! h
    have le := card_le_card (show univ ⊆ C.image P.e from fun z _ => h z)
    rw [card_univ,Fintype.card_fin,card_image_of_injective _ P.inj] at le
    have bound := card_le_univ C
    rw [Fintype.card_fin] at bound
    exact (not_lt.mpr (le.trans bound)) P.smaller
  obtain ⟨x,hx,y,hy,a⟩ := escapeCover he hc M.ρ _ _ (pos.image P.e) size miss
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,rfl⟩ := P.inside (none i hi) a
  exact ⟨i,hi,j,fun h => hy (mem_image_of_mem _ h),a⟩

/-- A set containing a center sees both central columns. In this case
apply expansion in the opposite direction to the missed columns. -/
lemma expands (hr : ∀ i, (univ.filter (adj i)).card = 3)
    (hc : ∀ j, (univ.filter fun i => adj i j).card = 3) (he : Expands adj) :
    Expands P.graph := by
  intro A pos bound
  let N := univ.filter fun j => ∃ i ∈ A, P.graph i j
  change A.card + 2 ≤ N.card
  by_contra! h
  by_cases c : ∃ i ∈ A, P.central i
  · obtain ⟨i,hi,ci⟩ := c
    have nonempty : Nᶜ.Nonempty := card_pos.mp (by rw [card_compl,Fintype.card_fin]; omega)
    have small : Aᶜ.card ≤ Nᶜ.card + 1 := by rw [card_compl,card_compl,Fintype.card_fin]; omega
    have none : ∀ j ∈ Nᶜ, ¬ P.dual.central j :=
      fun j hj cj => mem_compl.mp hj (mem_filter.mpr ⟨mem_univ _,i,hi,.inr ⟨ci,cj⟩⟩)
    obtain ⟨j,hj,u,hu,a⟩ := P.dual.escapeWing (reverseExpansion he hc M.ρ) (degDual M.ρ hr)
      _ _ nonempty small none
    exact mem_compl.mp hj (mem_filter.mpr ⟨mem_univ _,u,by simpa using hu,.inl a⟩)
  · push Not at c
    obtain ⟨i,hi,j,hj,a⟩ := P.escapeWing he hc A N (card_pos.mp pos) (by omega) c
    exact hj (mem_filter.mpr ⟨mem_univ _,i,hi,.inl a⟩)

include P in
lemma large (hr : ∀ i, (univ.filter (adj i)).card = 3) : 3 ≤ n := by
  obtain ⟨i,_⟩ := (P.range _).mpr (.inl ((S.centers _).mpr (.inl rfl)))
  simpa only [P.row hr,Fintype.card_fin] using card_le_univ (univ.filter (P.graph i))

end Piece
end CubicBrace.Model.Split

namespace CubicBrace.Model.Split.Piece
open Finset Equiv
open scoped Classical
variable {k n t : ℕ} {adj : Fin k → Fin k → Prop} {M : Model adj rotunda}
    {S : M.Split} (P : S.Piece t n)

/-- Prescribe both central pairs in the graph with the central square
filled. The other matched edges must stay in their wings. Use this
matching only outside the selected piece. -/
lemma outsideMatching (he : Expands adj) :
    ∃ σ : Perm (Fin k), (∀ x, S.color (σ x) = S.color x) ∧
      (∀ x ∈ Set.range P.e, σ x = x) ∧
      (∀ x ∉ Set.range P.e, adj x (M.ρ (σ x))) := by
  let r := fun x y => adj x y ∨ S.color x = 0
  have mono (g : Fin k → Fin k → Prop) (sub : ∀ x y, adj x y → g x y) : Expands g := by
    intro A ha bound
    refine le_trans (he A ha bound) (card_le_card ?_)
    intro y hy
    obtain ⟨m,x,hx,a⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨m,x,hx,sub x y a⟩
  have exp := mono r fun _ _ a => .inl a
  have ne := M.inj.ne (by decide : (0 : Fin 8) ≠ 1)
  obtain ⟨τ,ok,l,h⟩ := extendTwo r exp ne (M.ρ.injective.ne ne)
    (.inr ((S.centers _).mpr (.inl rfl))) (.inr ((S.centers _).mpr (.inr rfl)))
  let π := M.ρ⁻¹ * τ
  have fix (x) (hx : S.color x = 0) : π x = x := by
    rcases (S.centers _).mp hx with rfl | rfl <;> simp [π,l,h]
  have edge (x) (hx : S.color x ≠ 0) : adj x (M.ρ (π x)) := by
    simpa [π] using (ok x).resolve_right hx
  have col (x) : S.color (π x) = S.color x := by
    by_cases c : S.color x = 0
    · rw [fix x c]
    have nc : S.color (π x) ≠ 0 := fun z => c (π.injective (fix _ z) ▸ z)
    exact (S.edge (edge x c) c nc).symm
  have mem (x) : π x ∈ Set.range P.e ↔ x ∈ Set.range P.e := by
    rw [P.range,P.range,col]
  let f := fun x => if x ∈ Set.range P.e then x else π x
  have inj : Function.Injective f := by
    intro x y eq
    by_cases a : x ∈ Set.range P.e <;> by_cases b : y ∈ Set.range P.e <;>
      simp only [f,a,b,ite_true,ite_false,π.injective.eq_iff] at eq
    · exact eq
    · exact (b ((mem y).mp (eq ▸ a))).elim
    · exact (a ((mem x).mp (eq.symm ▸ b))).elim
    · exact eq
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,rfl⟩),
    ?_,?_,?_⟩
  · intro x
    change S.color (f x) = _
    unfold f
    split
    · rfl
    exact col x
  · intro x hx
    exact if_pos hx
  · intro x hx
    change adj x (M.ρ (f x))
    rw [show f x = π x from if_neg hx]
    exact edge x fun z => hx ((P.range x).mpr (.inl z))

end CubicBrace.Model.Split.Piece

namespace CubicBrace.Model.Split.Piece
open Finset Equiv
open scoped Classical
variable {k n t : ℕ} {adj : Fin k → Fin k → Prop} {M : Model adj rotunda}
    {S : M.Split} (P : S.Piece t n)

/-- With any fixed matching in an omitted wing, every central row
can reach either central column through that wing. Start with its
unique spoke and forbid a return to that pair or the other column. -/
lemma throughWing (hr : ∀ i, (univ.filter (adj i)).card = 3)
    (hc : ∀ j, (univ.filter fun i => adj i j).card = 3) (he : Expands adj)
    (σ : Perm (Fin k)) (col : ∀ x, S.color (σ x) = S.color x)
    (off : ∀ x ∉ Set.range P.e, adj x (M.ρ (σ x)))
    {x y} (hx : S.color x = 0) (hy : S.color y = 0)
    {b : ℕ} (pos : 1 ≤ b) (lt : b < 4) (ne : b ≠ t) :
    ∃ L : List (Fin k), L.Nodup ∧ (∀ v ∈ L, S.color v = b) ∧
      (x :: (L ++ [y])).IsChain (fun i j => adj i (M.ρ (σ j))) := by
  obtain ⟨w,⟨a,c⟩,_⟩ := S.onePerWing hr hx b pos lt
  obtain ⟨u,rfl⟩ := σ.surjective w
  rw [col] at c
  obtain ⟨z,zy,choice⟩ : ∃ z, z ≠ y ∧ ∀ v, S.color v = 0 → v ≠ z → v = y := by
    have n := M.inj.ne (by decide : (0 : Fin 8) ≠ 1)
    rcases (S.centers _).mp hy with rfl | rfl
    · exact ⟨_,n.symm,fun v h d => ((S.centers _).mp h).resolve_right d⟩
    · exact ⟨_,n,fun v h d => ((S.centers _).mp h).resolve_left d⟩
  let B := insert u (univ.filter fun v => S.color v ≠ b)
  have ub : u ∈ B := mem_insert_self ..
  have out (v) (h : v ∉ B) : v ≠ u ∧ S.color v = b := by simpa [B] using h
  have ext (v) (h : v ∉ B) : adj v ((M.ρ * σ) v) := by
    apply off
    rw [P.range,(out v h).2]
    exact not_or.mpr ⟨Nat.ne_of_gt pos,ne⟩
  have miss : ∃ v ∈ B, v ∉ ({u,z} : Finset (Fin k)) := by
    have yu : y ≠ u := fun e => Nat.ne_of_gt pos (c.symm.trans (e ▸ hy))
    exact ⟨y,mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,by omega⟩),by simp [yu,zy.symm]⟩
  obtain ⟨i,hi,v,hv,avoid,L,nd,inner,path⟩ :=
    augment he hc (M.ρ * σ) B {u} {u,z} ext (singleton_subset_iff.mpr ub)
      (singleton_nonempty _) (by rw [card_singleton]; exact card_insert_le ..) miss
  obtain rfl := mem_singleton.mp hi
  have outside : S.color v ≠ b :=
    (mem_filter.mp ((mem_insert.mp hv).resolve_left fun h => avoid (mem_insert.mpr (.inl h)))).2
  have last (l : List (Fin k)) (p : (l ++ [v]).IsChain (fun i j => adj i (M.ρ (σ j))))
      (nonempty : l ≠ []) (all : ∀ i ∈ l, S.color i = b) : S.color v = 0 := by
    induction l with
    | nil => contradiction
    | cons r l ih =>
      cases l with
      | nil =>
        have e := List.isChain_pair.mp p
        have cr := all r (by simp)
        by_contra nv
        exact outside ((col v).symm.trans ((S.edge e (by omega) (by rw [col]; exact nv)).symm.trans cr))
      | cons s l =>
        exact ih (List.isChain_cons_cons.mp p).2 (by simp)
          (fun i m => all i (List.mem_cons_of_mem _ m))
  have colors : ∀ j ∈ i :: L, S.color j = b := by
    intro j hj
    rcases List.mem_cons.mp hj with rfl | m
    · exact c
    exact (out _ (inner _ m).1).2
  have zero := last (i :: L) path (by simp) colors
  have vy := choice _ zero fun h => avoid (by simp [h])
  subst v
  refine ⟨i :: L,List.nodup_cons.mpr ⟨?_,nd⟩,colors,List.isChain_cons_cons.mpr ⟨a,path⟩⟩
  exact fun m => (inner _ m).1 ub

end CubicBrace.Model.Split.Piece

namespace CubicBrace.Model.Split.Piece
open Finset Equiv
open scoped Classical
variable {k n t : ℕ} {adj : Fin k → Fin k → Prop} {M : Model adj rotunda}
    {S : M.Split} (P : S.Piece t n)

/-- Assign the two omitted wings to different central rows. Paths
sharing such a wing can only compete for the very same row, hence
cannot occur together in a matching. -/
lemma routing (hr : ∀ i, (univ.filter (adj i)).card = 3)
    (hc : ∀ j, (univ.filter fun i => adj i j).card = 3) (he : Expands adj) :
    ∃ D : Model adj P.graph, D.e = P.e ∧ (∀ i, D.ρ (P.e i) = M.ρ (P.e i)) ∧
      ∀ i j, D.path i j ≠ [] → P.central i ∧ P.central j := by
  obtain ⟨σ,col,fix,off⟩ := P.outsideMatching he
  obtain ⟨u,v,hu,hv,ut,vt,ne⟩ : ∃ u v : ℕ, (1 ≤ u ∧ u < 4) ∧ (1 ≤ v ∧ v < 4) ∧
      u ≠ t ∧ v ≠ t ∧ u ≠ v := by
    by_cases h : t = 1
    · exact ⟨2,3,by decide,by decide,by omega,by omega,by decide⟩
    by_cases g : t = 2
    · exact ⟨1,3,by decide,by decide,by omega,by omega,by decide⟩
    exact ⟨1,2,by decide,by decide,Ne.symm h,Ne.symm g,by decide⟩
  let b := fun i => if P.e i = M.e 0 then u else v
  have valid (i) : (1 ≤ b i ∧ b i < 4) ∧ b i ≠ t := by
    unfold b
    split
    · exact ⟨hu,ut⟩
    exact ⟨hv,vt⟩
  have uniq (i j) (hi : P.central i) (hj : P.central j) (eq : b i = b j) : i = j := by
    apply P.inj
    have m := M.inj.ne (by decide : (0 : Fin 8) ≠ 1)
    rcases (S.centers _).mp hi with e | e <;> rcases (S.centers _).mp hj with f | f <;>
      simp [b,e,f,ne,ne.symm,m.symm] at eq ⊢
  have paths (i j) : ∃ L : List (Fin k), L.Nodup ∧ (∀ x ∈ L, S.color x = b i) ∧
      (L ≠ [] → P.central i ∧ P.central j) ∧
      (P.graph i j → (P.e i :: (L ++ [P.e j])).IsChain (fun x y => adj x (M.ρ (σ y)))) := by
    by_cases c : P.central i ∧ P.central j
    · obtain ⟨L,h,g,a⟩ := P.throughWing hr hc he σ col off c.1 c.2
        (valid i).1.1 (valid i).1.2 (valid i).2
      exact ⟨L,h,g,fun _ => c,fun _ => a⟩
    refine ⟨[],by simp,by simp,by simp,fun h => List.isChain_pair.mpr ?_⟩
    rw [fix _ ⟨j,rfl⟩]
    exact h.resolve_right c
  choose L h g central chain using paths
  have inner : ∀ i j, P.graph i j → ∀ x ∈ L i j, x ∉ Set.range P.e := by
    intro i j _ x hx
    rw [P.range,g _ _ _ hx]
    exact not_or.mpr ⟨Nat.ne_of_gt (valid i).1.1,(valid i).2⟩
  have sep : ∀ i j a d, P.graph i j → P.graph a d →
      ∀ x ∈ L i j, x ∈ L a d → i = a ∨ j = d := by
    intro i j a d _ _ x hx kx
    exact .inl (uniq _ _ (central i j (List.ne_nil_of_mem hx)).1
      (central a d (List.ne_nil_of_mem kx)).1 ((g _ _ _ hx).symm.trans (g _ _ _ kx)))
  exact ⟨⟨P.e,P.inj,M.ρ * σ,L,off,chain,fun i j _ => h i j,inner,sep⟩,
    rfl,fun i => congrArg M.ρ (fix _ ⟨i,rfl⟩),central⟩

end CubicBrace.Model.Split.Piece

namespace CubicBrace
open Finset Equiv
open scoped Classical
variable {k n : ℕ} {adj : Fin k → Fin k → Prop}

/-- A four-cycle, presented as a two-by-two rectangle. In a cubic
graph two squares meeting in a row have an edge in common. -/
structure Square (adj : Fin k → Fin k → Prop) where
  row : Bool → Fin k
  col : Bool → Fin k
  rows : Function.Injective row
  cols : Function.Injective col
  full : ∀ a b, adj (row a) (col b)

/-- The stronger conclusion used during induction. In the second
case we can always avoid the rows of a given square. -/
def Outcome (adj : Fin k → Fin k → Prop) : Prop :=
  (k = 7 ∧ Nonempty (Model adj fano) ∧ IsEmpty (Square adj)) ∨ (Nonempty (Square adj) ∧
    ∀ C : Square adj, ∃ D : Square adj, ∀ i j, D.row i ≠ C.row j)

theorem Model.heawoodOutcome {M : Model adj fano} (strict : M.Strict)
    (hr : ∀ i, (univ.filter (adj i)).card = 3)
    (hc : ∀ j, (univ.filter fun i => adj i j).card = 3)
    (he : Expands adj) (hs : Pfaffian adj) : Outcome adj := by
  have size := heawood_order strict hr hc he hs
  left
  refine ⟨size,⟨M⟩,⟨fun C => ?_⟩⟩
  have sur := ((Fintype.bijective_iff_injective_and_card M.e).mpr
    ⟨M.inj,by simp [size]⟩).2
  choose r er using fun i => sur (C.row i)
  choose c ec using fun j => sur (M.ρ.symm (C.col j))
  have link (i j) : fano (r i) (c j) := by
    have h : M.Via (fun x y => x = r i ∨ y = c j) (M.e (r i)) (M.e (c j)) := by
      refine ⟨[],by simp,List.isChain_pair.mpr ?_⟩
      simpa [er,ec] using C.full i j
    exact h.incident hs
  have different : r false ≠ r true := fun e => Bool.false_ne_true
    (C.rows ((er _).symm.trans ((congrArg M.e e).trans (er _))))
  have equal := (by decide : ∀ i j a b, i ≠ j → fano i a → fano i b → fano j a → fano j b →
      a = b) _ _ _ _ different (link _ false) (link _ true) (link _ _) (link _ _)
  exact Bool.false_ne_true (C.cols (M.ρ.symm.injective
    ((ec _).symm.trans ((congrArg M.e equal).trans (ec _)))))

end CubicBrace

namespace CubicBrace
open Finset Equiv
open scoped Classical
variable {k n t : ℕ} {adj : Fin k → Fin k → Prop} {M : Model adj rotunda}
    {S : M.Split}

namespace Model.Split.Piece
variable (P : S.Piece t n)

lemma middle : ∃ C : Square P.graph, ∀ i, P.central i → ∃ j, C.row j = i := by
  obtain ⟨x,hx⟩ := (P.range _).mpr (.inl ((S.centers _).mpr (.inl rfl)))
  obtain ⟨y,hy⟩ := (P.range _).mpr (.inl ((S.centers _).mpr (.inr rfl)))
  have ne : x ≠ y := fun e => M.inj.ne (by decide : (0 : Fin 8) ≠ 1)
    (hx.symm.trans ((congrArg P.e e).trans hy))
  let f := fun b : Bool => if b then y else x
  have inj : Function.Injective f := by
    intro a b eq
    cases a <;> cases b <;> simp [f,ne,ne.symm] at eq ⊢
  have cen (a) : P.central (f a) := by
    apply (S.centers _).mpr
    cases a
    · exact .inl hx
    · exact .inr hy
  refine ⟨⟨f,f,inj,inj,fun a b => .inr ⟨cen a,cen b⟩⟩,?_⟩
  intro i hi
  rcases (S.centers _).mp hi with h | h
  · exact ⟨false,P.inj (hx.trans h.symm)⟩
  · exact ⟨true,P.inj (hy.trans h.symm)⟩

/-- Avoiding the central rows suffices to avoid every added edge. -/
lemma liftSquare (h : Outcome P.graph) : ∃ C : Square adj, ∀ i, S.color (C.row i) = t := by
  obtain ⟨Q,cover⟩ := P.middle
  obtain ⟨D,dis⟩ := (h.resolve_left fun p => p.2.2.false Q).2 Q
  have rim (i) : ¬ P.central (D.row i) := by
    intro c
    obtain ⟨j,e⟩ := cover _ c
    exact dis i j e.symm
  exact ⟨⟨P.e ∘ D.row,M.ρ ∘ P.e ∘ D.col,P.inj.comp D.rows,
    M.ρ.injective.comp (P.inj.comp D.cols),
    fun i j => (D.full i j).resolve_right fun p => rim i p.1⟩,
    fun i => ((P.range _).mp ⟨D.row i,rfl⟩).resolve_left (rim i)⟩

end Model.Split.Piece

def Smaller (k : ℕ) := ∀ n < k, ∀ g : Fin n → Fin n → Prop, 3 ≤ n →
    (∀ i, (univ.filter (g i)).card = 3) → (∀ j, (univ.filter fun i => g i j).card = 3) →
    Expands g → Pfaffian g → Outcome g

/-- Rotunda induction step, following the square argument of Gorsky,
Johanni and Wiederrecht §3 (https://arxiv.org/abs/2408.08128).
Of three wings at least one avoids any prescribed two rows. -/
theorem Model.rotundaOutcome (strict : M.Strict)
    (hr : ∀ i, (univ.filter (adj i)).card = 3)
    (hc : ∀ j, (univ.filter fun i => adj i j).card = 3)
    (he : Expands adj) (hs : Pfaffian adj) (ih : Smaller k) : Outcome adj := by
  obtain ⟨S⟩ := separation strict hr hc he hs
  have find (t) (pos : 1 ≤ t) (lt : t < 4) :
      ∃ C : Square adj, ∀ i, S.color (C.row i) = t := by
    obtain ⟨n,⟨P⟩⟩ := S.pieceExists pos lt
    obtain ⟨D,_⟩ := P.routing hr hc he
    exact P.liftSquare (ih n P.smaller P.graph (P.large hr) (P.row hr) (P.col hc)
      (P.expands hr hc he) (D.signing hs))
  obtain ⟨A,_⟩ := find 1 (by decide) (by decide)
  refine .inr ⟨⟨A⟩,fun C => ?_⟩
  obtain ⟨u,p,l,m,q⟩ : ∃ u : ℕ, 1 ≤ u ∧ u < 4 ∧
      u ≠ S.color (C.row false) ∧ u ≠ S.color (C.row true) := by
    by_cases a : 1 ≠ S.color (C.row false) ∧ 1 ≠ S.color (C.row true)
    · exact ⟨1,by decide,by decide,a⟩
    by_cases b : 2 ≠ S.color (C.row false) ∧ 2 ≠ S.color (C.row true)
    · exact ⟨2,by decide,by decide,b⟩
    exact ⟨3,by decide,by decide,by omega,by omega⟩
  obtain ⟨D,g⟩ := find u p l
  refine ⟨D,fun i j e => ?_⟩
  have h := (g i).symm.trans (congrArg S.color e)
  cases j
  · exact m h
  · exact q h

end CubicBrace

namespace CubicBrace
open Finset Equiv
open scoped Classical
variable {k : ℕ} {adj : Fin k → Fin k → Prop}

/-- Data needed from a sphere embedding of a cubic bipartite brace.
There are k+2 faces by Euler, of total length 6k. Each face other
than a square has length at least six. A column lies on at most three
faces. At a row incident to y, only one of its three corners avoids y. -/
structure Faces (adj : Fin k → Fin k → Prop) where
  short : ℕ
  long : ℕ
  euler : short + long = k + 2
  perimeter : 4 * short + 6 * long ≤ 6 * k
  face : Fin short → Square adj
  column : ∀ y, (univ.filter fun i => y ∈ Set.range (face i).col).card ≤ 3
  corner : ∀ x y, adj x y → (univ.filter fun i =>
    x ∈ Set.range (face i).row ∧ y ∉ Set.range (face i).col).card ≤ 1

/-- The planar square count of Gorsky, Johanni and Wiederrecht §3.
For the cubic case a direct count also handles nonfacial squares.
At most three square faces use the chosen column. Of the rest at
most one meets each of the two rows of the given square. -/
lemma Faces.outcome (F : Faces adj) : Outcome adj := by
  have count : 6 ≤ F.short := by
    have := F.euler
    have := F.perimeter
    omega
  refine .inr ⟨⟨F.face ⟨0,by omega⟩⟩,fun C => ?_⟩
  let y := C.col false
  let U := univ.filter fun i => y ∈ Set.range (F.face i).col
  let V := fun b => univ.filter fun i =>
    C.row b ∈ Set.range (F.face i).row ∧ y ∉ Set.range (F.face i).col
  have small : (U ∪ (V false ∪ V true)).card ≤ 5 := by
    have a : U.card ≤ 3 := F.column y
    have b : (V false).card ≤ 1 := F.corner _ _ (C.full false false)
    have c : (V true).card ≤ 1 := F.corner _ _ (C.full true false)
    have := card_union_le U (V false ∪ V true)
    have := card_union_le (V false) (V true)
    omega
  obtain ⟨i,hi⟩ : ∃ i, i ∉ U ∪ (V false ∪ V true) := by
    by_contra! h
    rw [eq_univ_of_forall h,card_univ,Fintype.card_fin] at small
    omega
  obtain ⟨hu,hv⟩ := not_or.mp (mem_union.not.mp hi)
  refine ⟨F.face i,fun a b e => ?_⟩
  have h : i ∈ V b := mem_filter.mpr ⟨mem_univ _,⟨a,e⟩,
    fun m => hu (mem_filter.mpr ⟨mem_univ _,m⟩)⟩
  cases b
  · exact hv (mem_union_left _ h)
  · exact hv (mem_union_right _ h)

/-- Remaining structural alternative, in the cubic case. The fourth
alternative (a K₃,₃ model) is permitted because signs exclude it. -/
def Alternatives (adj : Fin k → Fin k → Prop) :=
  Nonempty (Faces adj) ∨ (∃ M : Model adj fano, M.Strict) ∨
    (∃ M : Model adj rotunda, M.Strict) ∨ Nonempty (Model adj (fun _ _ : Fin 3 => True))

def StructureTheorem := ∀ n : ℕ, ∀ g : Fin n → Fin n → Prop, 3 ≤ n →
  (∀ i, (univ.filter (g i)).card = 3) → (∀ j, (univ.filter fun i => g i j).card = 3) →
  Expands g → Pfaffian g → Alternatives g

theorem inductionStep (structureThm : StructureTheorem) (k : ℕ)
    (adj : Fin k → Fin k → Prop) (hk : 3 ≤ k)
    (hr : ∀ i, (univ.filter (adj i)).card = 3)
    (hc : ∀ j, (univ.filter fun i => adj i j).card = 3)
    (he : Expands adj) (hs : Pfaffian adj) : Outcome adj := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases structureThm k adj hk hr hc he hs with F | ⟨M,strict⟩ | ⟨M,strict⟩ | M
    · exact F.some.outcome
    · exact Model.heawoodOutcome strict hr hc he hs
    · exact Model.rotundaOutcome strict hr hc he hs ih
    · exact (noK33 hs M.some).elim

end CubicBrace

namespace CubicBrace
open Finset Equiv
open scoped Classical
variable {k : ℕ} {adj : Fin k → Fin k → Prop}

/-- One dart in the row-to-column direction for each incidence. -/
abbrev Dart (adj : Fin k → Fin k → Prop) := Σ x, {y // adj x y}

/-- On a cubic graph a fixed-point-free permutation preserving each
star rotates the three edges of each star in one of the two orders. -/
structure Rotation (adj : Fin k → Fin k → Prop) where
  R : Perm (Dart adj)
  C : Perm (Dart adj)
  row : ∀ d, (R d).1 = d.1
  col : ∀ d, (C d).2.val = d.2.val
  turnR : ∀ d, R d ≠ d
  turnC : ∀ d, C d ≠ d

namespace Rotation
variable (A : Rotation adj)

lemma dart_ext {d e : Dart adj} (h : d.1 = e.1) (g : d.2.val = e.2.val) : d = e := by
  rcases d with ⟨x,y⟩
  rcases e with ⟨z,w⟩
  change x = z at h
  subst z
  exact congrArg (Sigma.mk x) (Subtype.ext g)

lemma dart_count (hr : ∀ i, (univ.filter (adj i)).card = 3) :
    Fintype.card (Dart adj) = 3 * k := by
  unfold Dart
  rw [Fintype.card_sigma]
  simp [Fintype.card_subtype, hr, Nat.mul_comm]

/-- Two successive turns trace the boundary back to the first color class. -/
def step := A.C * A.R

lemma step_row (d : Dart adj) : (A.step d).1 ≠ d.1 := by
  intro e
  exact A.turnC (A.R d) (dart_ext (e.trans (A.row d).symm) (A.col _))

lemma step_col (d : Dart adj) : (A.step d).2.val ≠ d.2.val := by
  intro e
  exact A.turnR d (dart_ext (A.row d) ((A.col _).symm.trans e))

lemma side (d : Dart adj) : adj d.1 (A.step d).2.val := by
  exact (congrArg₂ adj (A.row d) (A.col (A.R d)).symm).mp (A.R d).2.property

noncomputable def orbits := univ.image A.step.cycleOf

noncomputable def boundary (p : Perm (Dart adj)) :=
  univ.filter fun d => A.step.cycleOf d = p

lemma on_boundary {p : Perm (Dart adj)} {d : Dart adj} :
    d ∈ A.boundary p ↔ A.step.cycleOf d = p := by simp [boundary]

lemma next_on {p : Perm (Dart adj)} {d : Dart adj} (hd : d ∈ A.boundary p) :
    A.step d ∈ A.boundary p :=
  (A.on_boundary).mpr ((A.step.cycleOf_self_apply d).trans (A.on_boundary.mp hd))

lemma pair_on {p : Perm (Dart adj)} {d : Dart adj} (hd : d ∈ A.boundary p) :
    {A.step d, d} ⊆ A.boundary p := by
  simpa only [insert_subset_iff, singleton_subset_iff] using And.intro (A.next_on hd) hd

lemma moved (d : Dart adj) : A.step d ≠ d :=
  fun h => A.step_row d (congrArg Sigma.fst h)

lemma base {p : Perm (Dart adj)} (hp : p ∈ A.orbits) : (A.boundary p).Nonempty := by
  obtain ⟨d,_,hd⟩ := mem_image.mp hp
  exact ⟨d,A.on_boundary.mpr hd⟩

lemma two_le {p : Perm (Dart adj)} (hp : p ∈ A.orbits) :
    2 ≤ (A.boundary p).card := by
  obtain ⟨d,hd⟩ := A.base hp
  simpa only [card_pair (A.moved d)] using card_le_card (A.pair_on hd)

lemma perimeter (hr : ∀ i, (univ.filter (adj i)).card = 3) :
    ∑ p ∈ A.orbits, (A.boundary p).card = 3 * k := by
  have h : ∀ d ∈ (univ : Finset (Dart adj)), A.step.cycleOf d ∈ A.orbits :=
    fun d hd => mem_image_of_mem _ hd
  simpa only [boundary, sum_const, smul_eq_mul, mul_one, card_univ, dart_count hr]
    using sum_fiberwise_of_maps_to h (fun _ => (1 : ℕ))

noncomputable def short := A.orbits.filter fun p => (A.boundary p).card = 2
noncomputable def long := A.orbits.filter fun p => (A.boundary p).card ≠ 2

lemma lengths (hr : ∀ i, (univ.filter (adj i)).card = 3) :
    4 * A.short.card + 6 * A.long.card ≤ 6 * k := by
  have h : ∑ p ∈ A.short, (A.boundary p).card = A.short.card * 2 := by
    calc
      _ = ∑ _p ∈ A.short, 2 := sum_congr rfl fun _ h => (mem_filter.mp h).2
      _ = _ := by simp
  have g : A.long.card * 3 ≤ ∑ p ∈ A.long, (A.boundary p).card := by
    calc
      _ = ∑ _p ∈ A.long, 3 := by simp
      _ ≤ _ := by
        refine sum_le_sum fun p hp => ?_
        obtain ⟨a,b⟩ := mem_filter.mp hp
        have := A.two_le a
        omega
  have eq : (∑ p ∈ A.short, (A.boundary p).card) +
      (∑ p ∈ A.long, (A.boundary p).card) = 3 * k :=
    (sum_filter_add_sum_filter_not A.orbits (fun p => (A.boundary p).card = 2)
      (fun p => (A.boundary p).card)).trans (A.perimeter hr)
  omega

lemma close {p : Perm (Dart adj)} (hp : p ∈ A.short) {d : Dart adj}
    (hd : d ∈ A.boundary p) : A.step (A.step d) = d := by
  have eq := eq_of_subset_of_card_le (A.pair_on hd)
    (by rw [(mem_filter.mp hp).2, card_pair (A.moved d)])
  have hh := A.next_on (A.next_on hd)
  rw [← eq, mem_insert, mem_singleton] at hh
  exact hh.resolve_left (A.moved _)

noncomputable def label (i : Fin A.short.card) := A.short.equivFin.symm i

noncomputable def start (i : Fin A.short.card) :=
  (A.base (mem_filter.mp (A.label i).property).1).choose

noncomputable def dart (i : Fin A.short.card) (a : Bool) :=
  if a then A.step (A.start i) else A.start i

lemma start_on (i : Fin A.short.card) : A.start i ∈ A.boundary (A.label i).val :=
  (A.base (mem_filter.mp (A.label i).property).1).choose_spec

lemma opposite (i : Fin A.short.card) (a : Bool) :
    A.step (A.dart i a) = A.dart i (!a) := by
  cases a
  · rfl
  · exact A.close (A.label i).property (A.start_on i)

lemma unique {i j : Fin A.short.card} {a b : Bool} (h : A.dart i a = A.dart j b) :
    i = j := by
  have key (u : Fin A.short.card) (c : Bool) :
      A.step.cycleOf (A.dart u c) = (A.label u).val := by
    apply A.on_boundary.mp
    cases c
    · exact A.start_on u
    · exact A.next_on (A.start_on u)
  exact A.short.equivFin.symm.injective (Subtype.ext
    ((key i a).symm.trans ((congrArg A.step.cycleOf h).trans (key j b))))

noncomputable def square (i : Fin A.short.card) : Square adj where
  row a := (A.dart i a).1
  col b := (A.dart i b).2.val
  rows := by
    intro a b h
    cases a <;> cases b
    · rfl
    · exact (A.step_row (A.start i) h.symm).elim
    · exact (A.step_row (A.start i) h).elim
    · rfl
  cols := by
    intro a b h
    cases a <;> cases b
    · rfl
    · exact (A.step_col (A.start i) h.symm).elim
    · exact (A.step_col (A.start i) h).elim
    · rfl
  full := by
    intro a b
    by_cases h : a = b
    · subst b
      exact (A.dart i a).2.property
    have e : (!a) = b := by cases a <;> cases b <;> simp_all
    have t := A.side (A.dart i a)
    rw [A.opposite, e] at t
    exact t

lemma column (hc : ∀ j, (univ.filter fun i => adj i j).card = 3) (y : Fin k) :
    (univ.filter fun i => y ∈ Set.range (A.square i).col).card ≤ 3 := by
  let f := fun i => if h : y ∈ Set.range (A.square i).col then h.choose else false
  have hit (i) (h : y ∈ Set.range (A.square i).col) : (A.dart i (f i)).2.val = y := by
    change (A.square i).col (f i) = y
    simpa only [f, dif_pos h] using h.choose_spec
  rw [← hc y]
  apply card_le_card_of_injOn (fun i => (A.dart i (f i)).1)
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(congrArg (adj _) (hit i (mem_filter.mp hi).2)).mp
      (A.dart i (f i)).2.property⟩
  · intro i hi j hj e
    exact A.unique (dart_ext e ((hit i (mem_filter.mp hi).2).trans
      (hit j (mem_filter.mp hj).2).symm))

/-- If the turn at a row avoids a neighbor y, it starts immediately
after y in the cyclic order of that row. -/
lemma after (hr : ∀ i, (univ.filter (adj i)).card = 3) (d e : Dart adj)
    (same : d.1 = e.1) (left : d.2.val ≠ e.2.val) (right : (A.R d).2.val ≠ e.2.val) :
    A.R e = d := by
  have nd : (A.R d).2.val ≠ d.2.val :=
    fun h => A.turnR d (dart_ext (A.row d) h)
  have mem (a : Dart adj) (h : a.1 = e.1) : a.2.val ∈ univ.filter (adj e.1) :=
    mem_filter.mpr ⟨mem_univ _,(congrArg (fun x => adj x a.2.val) h).mp a.2.property⟩
  have all : {(A.R d).2.val,d.2.val,e.2.val} = univ.filter (adj e.1) := by
    apply eq_of_subset_of_card_le
    · exact insert_subset (mem _ ((A.row d).trans same))
        (insert_subset (mem _ same) (singleton_subset_iff.mpr (mem _ rfl)))
    · rw [hr, card_insert_of_notMem (by simp [nd,right]), card_pair left]
  have h := mem _ (A.row e)
  rw [← all,mem_insert,mem_insert,mem_singleton] at h
  rcases h with a | a | a
  · have eq := A.R.injective (dart_ext ((A.row e).trans ((A.row d).trans same).symm) a)
    exact (left (congrArg (fun b : Dart adj => b.2.val) eq.symm)).elim
  · exact dart_ext ((A.row e).trans same.symm) a
  · exact (A.turnR e (dart_ext (A.row e) a)).elim

lemma corner (hr : ∀ i, (univ.filter (adj i)).card = 3) (x y : Fin k) (hxy : adj x y) :
    (univ.filter fun i =>
      x ∈ Set.range (A.square i).row ∧ y ∉ Set.range (A.square i).col).card ≤ 1 := by
  let e : Dart adj := ⟨x,y,hxy⟩
  have forced (i : Fin A.short.card) (h : x ∈ Set.range (A.square i).row ∧
      y ∉ Set.range (A.square i).col) : ∃ b, A.R e = A.dart i b := by
    obtain ⟨⟨b,hb⟩,hy⟩ := h
    refine ⟨b,A.after hr _ e hb (fun g => hy ⟨b,g⟩) (fun g => hy ⟨!b,?_⟩)⟩
    change (A.dart i (!b)).2.val = y
    rw [← A.opposite]
    exact (A.col (A.R (A.dart i b))).trans g
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨a,ha⟩ := forced i (mem_filter.mp hi).2
  obtain ⟨b,hb⟩ := forced j (mem_filter.mp hj).2
  exact A.unique (ha.symm.trans hb)

noncomputable def faces (hr : ∀ i, (univ.filter (adj i)).card = 3)
    (hc : ∀ j, (univ.filter fun i => adj i j).card = 3)
    (sphere : A.orbits.card = k + 2) : Faces adj where
  short := A.short.card
  long := A.long.card
  euler := (card_filter_add_card_filter_not (s := A.orbits)
    (fun p => (A.boundary p).card = 2)).trans sphere
  perimeter := A.lengths hr
  face := A.square
  column := A.column hc
  corner := A.corner hr

end Rotation
end CubicBrace

namespace CubicBrace
open Finset Equiv
open scoped Classical
variable {k : ℕ} {g : Fin k → Fin k → Prop}

/-- Strict Hall inequalities for a connected 1-extendable graph. -/
def Elementary (g : Fin k → Fin k → Prop) :=
  ∀ X : Finset (Fin k), X.Nonempty → X.card < k →
    X.card < (univ.filter fun j => ∃ i ∈ X, g i j).card

lemma Expands.elementary (he : Expands g)
    (hc : ∀ j, (univ.filter fun i => g i j).card = 3) : Elementary g := by
  intro X hx lt
  by_cases small : X.card + 2 ≤ k
  · have := he X (card_pos.mpr hx) small
    omega
  suffices (univ.filter fun j => ∃ i ∈ X, g i j) = univ by
    simpa [this] using lt
  apply eq_univ_of_forall
  intro j
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  by_contra! h
  have sub : (univ.filter fun i => g i j) ⊆ Xᶜ := fun i hi =>
    mem_compl.mpr fun m => h i m (mem_filter.mp hi).2
  have := card_le_card sub
  rw [hc, card_compl, Fintype.card_fin] at this
  omega

lemma Elementary.through (hg : Elementary g) {x y} (h : g x y) :
    ∃ σ : Perm (Fin k), (∀ i, g i (σ i)) ∧ σ x = y := by
  obtain ⟨σ,a,b⟩ := extend g {x} (fun _ => y) (by simp)
    (fun i hi => by simpa [mem_singleton.mp hi] using h) (by
      rw [card_singleton]
      exact fun X p lt => hg X (card_pos.mp p) lt)
  exact ⟨σ,a,b x (mem_singleton_self _)⟩

namespace Removal

abbrev Edge (k : ℕ) := Fin k × Fin k

def erase (g : Fin k → Fin k → Prop) (e : Edge k) (i j : Fin k) :=
  g i j ∧ (i,j) ≠ e

def crosses (X Y : Finset (Fin k)) (e : Edge k) :=
  ¬ (e.1 ∈ X ↔ e.2 ∈ Y)

/-- The only property of a circuit needed below. -/
def Bridgeless (D : Finset (Edge k)) :=
  ∀ X Y, ∀ e ∈ D, crosses X Y e → ∃ f ∈ D, f ≠ e ∧ crosses X Y f

def NoPairCut (g : Fin k → Fin k → Prop) :=
  ∀ X Y, ∀ e f : Edge k, g e.1 e.2 → g f.1 f.2 → e.1 ≠ f.1 → e.2 ≠ f.2 →
    crosses X Y e → crosses X Y f →
    ∃ p : Edge k, g p.1 p.2 ∧ p ≠ e ∧ p ≠ f ∧ crosses X Y p

noncomputable def uses (g : Fin k → Fin k → Prop) (e : Edge k) :=
  univ.filter fun σ : Perm (Fin k) => (∀ i, g i (σ i)) ∧ σ e.1 = e.2

/-- A nonremovable edge is the only forward edge of a balanced cut.
The matching avoiding it identifies the two sides of that cut. -/
lemma tight (hg : Elementary g) {σ : Perm (Fin k)} (hσ : ∀ i, g i (σ i))
    {e : Edge k} (skip : σ e.1 ≠ e.2) (bad : ¬ Elementary (erase g e)) :
    ∃ X Y : Finset (Fin k), X.image σ = Y ∧ e.1 ∈ X ∧ e.2 ∉ Y ∧
      ∀ i ∈ X, ∀ j ∉ Y, g i j → (i,j) = e := by
  unfold Elementary at bad
  push Not at bad
  obtain ⟨X,hx,lt,h⟩ := bad
  let Y := univ.filter fun j => ∃ i ∈ X, erase g e i j
  have inc : X.image σ ⊆ Y := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact mem_filter.mpr ⟨mem_univ _,i,hi,hσ i,fun eq => skip (by rw [← eq])⟩
  have eq := eq_of_subset_of_card_le inc (by rw [card_image_of_injective _ σ.injective]; exact h)
  have key (i) (hi : i ∈ X) (j) (hj : j ∉ Y) (a : g i j) : (i,j) = e :=
    by_contra fun ne => hj (mem_filter.mpr ⟨mem_univ _,i,hi,a,ne⟩)
  have n : ¬ (univ.filter fun j => ∃ i ∈ X, g i j) ⊆ Y :=
    fun sub => (hg X hx lt).not_ge ((card_le_card sub).trans h)
  obtain ⟨j,hj,m⟩ := not_subset.mp n
  obtain ⟨_,i,hi,a⟩ := mem_filter.mp hj
  exact ⟨X,Y,eq,by rw [← key i hi j m a]; exact hi,by rw [← key i hi j m a]; exact m,key⟩

/-- A perfect matching using a backward edge necessarily uses the
unique forward edge, and cannot use a second backward edge. -/
lemma balance {X Y : Finset (Fin k)} (size : X.card = Y.card)
    {e f : Edge k} (ex : e.1 ∈ X) (fx : f.1 ∉ X) (fy : f.2 ∈ Y)
    (key : ∀ i ∈ X, ∀ j ∉ Y, g i j → (i,j) = e)
    {π : Perm (Fin k)} (hπ : π ∈ uses g f) :
    π ∈ uses g e ∧ ∀ i ∉ X, π i ∈ Y → i = f.1 := by
  obtain ⟨_,a,b⟩ := mem_filter.mp hπ
  let U := insert f.1 (X.erase e.1)
  have val : U.card = Y.card := by
    unfold U
    rw [card_insert_of_notMem (fun h => fx (mem_of_mem_erase h)),card_erase_add_one ex,size]
  have eq : U.image π = Y := by
    apply eq_of_subset_of_card_le _ (by rw [card_image_of_injective _ π.injective,val])
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    rcases mem_insert.mp hi with rfl | hi
    · exact b.symm ▸ fy
    obtain ⟨ne,mem⟩ := mem_erase.mp hi
    by_contra h
    exact ne (congrArg Prod.fst (key _ mem _ h (a i)))
  have inside (i) (h : π i ∈ Y) : i ∈ U := by
    rw [← eq] at h
    obtain ⟨j,m,jj⟩ := mem_image.mp h
    exact π.injective jj ▸ m
  have out : π e.1 ∉ Y := by
    intro h
    rcases mem_insert.mp (inside _ h) with h | h
    · exact fx (h ▸ ex)
    · exact notMem_erase _ _ h
  exact ⟨mem_filter.mpr ⟨mem_univ _,a,congrArg Prod.snd (key _ ex _ out (a _))⟩,
    fun i hi m => (mem_insert.mp (inside _ m)).resolve_right
      fun h => hi (mem_of_mem_erase h)⟩

/-- Robertson, Seymour and Thomas 3.3. Instead of counting alternating
circuits, minimize the number of perfect matchings through an edge.
Every matching using the reverse cut edge f uses e, so minimality
forces equality of the two sets of matchings. -/
theorem removable (hg : Elementary g) (cut : NoPairCut g)
    {D : Finset (Edge k)} (sub : ∀ e ∈ D, g e.1 e.2) (circ : Bridgeless D)
    {σ : Perm (Fin k)} (hσ : ∀ i, g i (σ i)) (avoid : ∃ e ∈ D, σ e.1 ≠ e.2) :
    ∃ e ∈ D, σ e.1 ≠ e.2 ∧ Elementary (erase g e) := by
  obtain ⟨e,he,minimal⟩ := exists_min_image (D.filter fun e => σ e.1 ≠ e.2)
    (fun e => (uses g e).card) (by obtain ⟨e,m,h⟩ := avoid; exact ⟨e,mem_filter.mpr ⟨m,h⟩⟩)
  obtain ⟨ed,skip⟩ := mem_filter.mp he
  refine ⟨e,ed,skip,?_⟩
  by_contra bad
  obtain ⟨X,Y,eq,ex,ey,key⟩ := tight hg hσ skip bad
  have size : X.card = Y.card := by rw [← eq,card_image_of_injective _ σ.injective]
  have back (p : Edge k) (hp : g p.1 p.2) (ne : p ≠ e) (cr : crosses X Y p) :
      p.1 ∉ X ∧ p.2 ∈ Y := by
    by_cases a : p.1 ∈ X
    · have b : p.2 ∉ Y := fun b => cr (iff_of_true a b)
      exact (ne (key _ a _ b hp)).elim
    exact ⟨a,by_contra fun b => cr (iff_of_false a b)⟩
  have ce : crosses X Y e := fun h => ey (h.mp ex)
  obtain ⟨f,fd,fe,cf⟩ := circ X Y e ed ce
  obtain ⟨fx,fy⟩ := back f (sub _ fd) fe cf
  have sf : σ f.1 ≠ f.2 := by
    intro h
    rw [← eq,← h] at fy
    obtain ⟨i,hi,eqi⟩ := mem_image.mp fy
    exact fx (σ.injective eqi ▸ hi)
  have both : uses g f = uses g e :=
    eq_of_subset_of_card_le (fun _ m => (balance size ex fx fy key m).1)
      (minimal _ (mem_filter.mpr ⟨fd,sf⟩))
  obtain ⟨p,hp,pe,pf,cp⟩ := cut X Y e f (sub e ed) (sub f fd)
    (fun h => fx (h ▸ ex)) (fun h => ey (h.symm ▸ fy)) ce cf
  obtain ⟨px,py⟩ := back p hp pe cp
  obtain ⟨π,a,b⟩ := hg.through hp
  have mp : π ∈ uses g p := mem_filter.mpr ⟨mem_univ _,a,b⟩
  have mf : π ∈ uses g f := both.symm ▸ (balance size ex px py key mp).1
  have same := (balance size ex fx fy key mf).2 p.1 px (b.symm ▸ py)
  exact pf (Prod.ext same (b.symm.trans ((congrArg π same).trans (mem_filter.mp mf).2.2)))


/-- A sphere face certificate. Each nonempty boundary crosses no cut
just once, each edge lies on exactly two boundaries, and the number
of boundaries satisfies Euler's formula. Repetitions are allowed, for
instance the two faces of a single circuit. -/
abbrev Boundaries (n : ℕ) := Multiset (Finset (Edge n))

noncomputable def edges {n : ℕ} (r : Fin n → Fin n → Prop) :=
  univ.filter fun e : Edge n => r e.1 e.2

def SoundFace {n : ℕ} (F : Finset (Edge n)) := F.Nonempty ∧ Bridgeless F

structure Cover (E : Finset (Edge k)) (v : ℕ) (L : Boundaries k) : Prop where
  sound : ∀ F ∈ L, SoundFace F
  count : ∀ e : Edge k, L.countP (fun F => e ∈ F) = if e ∈ E then 2 else 0
  euler : L.card + v = E.card + 2

def Planar (g : Fin k → Fin k → Prop) := ∃ L, Cover (edges g) (2*k) L

namespace Cover
variable {n : ℕ} {E T : Finset (Edge k)} {v w : ℕ}
    {L N : Boundaries k} {p : Edge k}

lemma subset (h : Cover E v L) {F} (m : F ∈ L) : F ⊆ E := by
  intro e a
  have t : 0 < L.countP (fun B => e ∈ B) := Multiset.countP_pos.mpr ⟨F,m,a⟩
  rw [h.count] at t
  split at t
  · assumption
  · omega

lemma split (h : Cover E v L) (hp : p ∈ E) :
    ∃ A B M, L = A ::ₘ B ::ₘ M ∧ p ∈ A ∧ p ∈ B := by
  have c := h.count p
  rw [if_pos hp] at c
  obtain ⟨A,m,a⟩ := Multiset.countP_pos.mp (show 0 < L.countP (fun F => p ∈ F) by omega)
  obtain ⟨U,rfl⟩ := Multiset.exists_cons_of_mem m
  rw [Multiset.countP_cons, if_pos a] at c
  obtain ⟨B,m,b⟩ := Multiset.countP_pos.mp (show 0 < U.countP (fun F => p ∈ F) by omega)
  obtain ⟨M,rfl⟩ := Multiset.exists_cons_of_mem m
  exact ⟨A,B,M,rfl,a,b⟩

lemma transport (h : Cover E v L) (x y : Fin k → Fin n)
    (hx : Function.Injective x) (hy : Function.Injective y) :
    ∃ M, Cover (E.image (Prod.map x y)) v M := by
  let f := Prod.map x y
  have inj : Function.Injective f := fun _ _ e =>
    Prod.ext (hx (congrArg Prod.fst e)) (hy (congrArg Prod.snd e))
  refine ⟨L.map (fun A => A.image f), ?_, ?_, ?_⟩
  · intro B m
    obtain ⟨A,ma,rfl⟩ := Multiset.mem_map.mp m
    obtain ⟨ne,b⟩ := h.sound A ma
    refine ⟨ne.image f, fun X Y e me ce => ?_⟩
    obtain ⟨u,mu,rfl⟩ := mem_image.mp me
    let U := univ.filter fun i => x i ∈ X
    let V := univ.filter fun i => y i ∈ Y
    have eq (z) : crosses U V z ↔ crosses X Y (f z) := by simp [U,V,crosses,f]
    obtain ⟨z,mz,ne,c⟩ := b U V u mu ((eq u).mpr ce)
    exact ⟨f z,mem_image_of_mem _ mz,inj.ne ne,(eq z).mp c⟩
  · intro e
    rw [Multiset.countP_map, ← Multiset.countP_eq_card_filter]
    by_cases ex : ∃ z, f z = e
    · obtain ⟨z,rfl⟩ := ex
      change _ = if f z ∈ E.image f then _ else _
      have eq (S : Finset (Edge k)) : f z ∈ S.image f ↔ z ∈ S := by simp [mem_image,inj.eq_iff]
      simpa only [eq] using h.count z
    · rw [if_neg (fun m => by obtain ⟨z,_,eq⟩ := mem_image.mp m; exact ex ⟨z,eq⟩)]
      apply Multiset.countP_eq_zero.mpr
      intro A _ m
      obtain ⟨z,_,eq⟩ := mem_image.mp m
      exact ex ⟨z,eq⟩
  · rw [Multiset.card_map,card_image_of_injective _ inj]
    exact h.euler

/-- Splice two boundaries along their sole common edge. If a cut
loses its second crossing, it gains one from the other boundary. -/
lemma splice {A B : Finset (Edge k)} (a : SoundFace A) (b : SoundFace B)
    (pa : p ∈ A) (pb : p ∈ B) (only : ∀ u ∈ A, u ∈ B → u = p) :
    SoundFace ((A ∪ B).erase p) := by
  constructor
  · obtain ⟨e,m,n,_⟩ := a.2 {p.1} ∅ p pa (by simp [crosses])
    exact ⟨e,mem_erase.mpr ⟨n,mem_union_left _ m⟩⟩
  intro X Y e m c
  obtain ⟨ne,u⟩ := mem_erase.mp m
  have aux (U V : Finset (Edge k)) (hu : SoundFace U) (hv : SoundFace V)
      (pv : p ∈ V) (me : e ∈ U) (dis : ∀ z ∈ U, z ∈ V → z = p)
      (eq : U ∪ V = A ∪ B) :
      ∃ f ∈ (A ∪ B).erase p, f ≠ e ∧ crosses X Y f := by
    rw [← eq]
    obtain ⟨z,mz,d,hz⟩ := hu.2 X Y e me c
    by_cases t : z = p
    · subst z
      obtain ⟨f,mf,q,cf⟩ := hv.2 X Y p pv hz
      exact ⟨f,mem_erase.mpr ⟨q,mem_union_right _ mf⟩,
        fun h => ne (dis e me (h ▸ mf)),cf⟩
    exact ⟨z,mem_erase.mpr ⟨t,mem_union_left _ mz⟩,d,hz⟩
  rcases mem_union.mp u with l|r
  · exact aux A B a b pb l only rfl
  · exact aux B A b a pa r (fun z s t => only z t s) (union_comm ..)

/-- Keep the common edge by joining one pair of faces, or drop it
by joining both pairs. Two vertex labels are identified in either case. -/
lemma glue (h : Cover E v L) (t : Cover T w N) (meet : E ∩ T = {p})
    (cost : 2 ≤ v+w) (keep : Prop) [Decidable keep] :
    ∃ M, Cover (if keep then E ∪ T else (E ∪ T).erase p) (v+w-2) M := by
  have both : p ∈ E ∧ p ∈ T := mem_inter.mp (by rw [meet]; simp)
  have only (u) (a : u ∈ E) (b : u ∈ T) : u = p :=
    mem_singleton.mp (meet ▸ mem_inter.mpr ⟨a,b⟩ : u ∈ ({p} : Finset _))
  obtain ⟨A,B,I,rfl,pa,pb⟩ := h.split both.1
  obtain ⟨C,D,J,rfl,pc,pd⟩ := t.split both.2
  have ma : A ∈ A ::ₘ B ::ₘ I := Multiset.mem_cons_self ..
  have mb : B ∈ A ::ₘ B ::ₘ I := by simp
  have mc : C ∈ C ::ₘ D ::ₘ J := Multiset.mem_cons_self ..
  have md : D ∈ C ::ₘ D ::ₘ J := by simp
  have ac := splice (h.sound _ ma) (t.sound _ mc) pa pc
    (fun u a b => only u (h.subset ma a) (t.subset mc b))
  have bd := splice (h.sound _ mb) (t.sound _ md) pb pd
    (fun u a b => only u (h.subset mb a) (t.subset md b))
  have hi := h.euler
  have hj := t.euler
  simp only [Multiset.card_cons] at hi hj
  have len := card_union_add_card_inter E T
  rw [meet,card_singleton] at len
  have hits {U V : Finset (Edge k)} (mu : U ⊆ E) (mv : V ⊆ T)
      (pu : p ∈ U) (pv : p ∈ V) (u : Edge k) :
      (if u ∈ (U ∪ V).erase p then 1 else 0 : ℕ) + (if u = p then 2 else 0) =
      (if u ∈ U then 1 else 0) + (if u ∈ V then 1 else 0) := by
    by_cases e : u = p
    · subst u; simp [pu,pv]
    by_cases a : u ∈ U
    · simp [e,a,show u ∉ V from fun b => e (only _ (mu a) (mv b))]
    simp [e,a]
  have top := hits (h.subset ma) (t.subset mc) pa pc
  have bot := hits (h.subset mb) (t.subset md) pb pd
  have total (u : Edge k) :
      (if u ∈ E ∪ T then 2 else 0 : ℕ) + (if u = p then 2 else 0) =
      (if u ∈ E then 2 else 0) + (if u ∈ T then 2 else 0) := by
    by_cases e : u = p
    · subst u; simp [both]
    by_cases a : u ∈ E
    · simp [e,a,show u ∉ T from fun b => e (only _ a b)]
    simp [e,a]
  have rest : ∀ F ∈ I+J, SoundFace F := by
    intro F m
    rcases Multiset.mem_add.mp m with a|b
    · exact h.sound _ (by simp [a])
    · exact t.sound _ (by simp [b])
  split
  · refine ⟨(A ∪ C).erase p ::ₘ B ::ₘ D ::ₘ (I+J),?_,?_,?_⟩
    · simp only [Multiset.mem_cons,forall_eq_or_imp]
      exact ⟨ac,h.sound _ mb,t.sound _ md,rest⟩
    · intro u
      have a := h.count u
      have b := t.count u
      simp only [Multiset.countP_cons, Multiset.countP_add] at a b ⊢
      have := top u
      have := total u
      omega
    · simp only [Multiset.card_cons,Multiset.card_add]
      omega
  · refine ⟨(A ∪ C).erase p ::ₘ (B ∪ D).erase p ::ₘ (I+J),?_,?_,?_⟩
    · simp only [Multiset.mem_cons,forall_eq_or_imp]
      exact ⟨ac,bd,rest⟩
    · intro u
      have a := h.count u
      have b := t.count u
      simp only [Multiset.countP_cons, Multiset.countP_add] at a b ⊢
      have := top u
      have := bot u
      have := total u
      have z : (if u ∈ (E ∪ T).erase p then 2 else 0 : ℕ) + (if u = p then 2 else 0) =
          (if u ∈ E ∪ T then 2 else 0) := by
        by_cases e : u = p
        · subst u; simp [both]
        simp [e]
      omega
    · rw [card_erase_of_mem (mem_union_left T both.1)]
      simp only [Multiset.card_cons,Multiset.card_add]
      omega
end Cover

lemma indexed_count {α : Type} (l : List α) (p : α → Prop) [DecidablePred p] :
    (univ.filter fun i => p (l.get i)).card = Multiset.countP p (↑l) := by
  rw [card_filter]
  induction l with
  | nil => simp
  | cons a l ih =>
    change (∑ i : Fin (l.length + 1), if p ((a :: l).get i) then 1 else 0) = _
    change _ = Multiset.countP p (a ::ₘ (↑l : Multiset α))
    rw [Fin.sum_univ_succ (n := l.length),Multiset.countP_cons,← ih,add_comm]
    rfl

lemma edges_count (hr : ∀ i, (univ.filter (g i)).card = 3) : (edges g).card = 3*k := by
  rw [card_eq_sum_card_fiberwise (s := edges g) (t := univ) (f := Prod.fst)
    (fun _ _ => mem_univ _)]
  have aux (x) : ((edges g).filter fun e => e.1 = x).card = 3 := by
    have eq : ((edges g).filter fun e => e.1 = x) = (univ.filter (g x)).image (Prod.mk x) := by
      ext ⟨i,j⟩
      by_cases a : i = x
      · simp [edges,a]
      simp [edges,a,Ne.symm a]
    rw [eq,card_image_of_injective _ (fun _ _ e => congrArg Prod.snd e),hr]
  simp [aux,Nat.mul_comm]

namespace SoundFace
variable {F : Finset (Edge k)}

lemma turn (h : SoundFace F) {x y} (e : (x,y) ∈ F) : ∃ z ≠ y, (x,z) ∈ F := by
  obtain ⟨⟨i,j⟩,a,b,c⟩ := h.2 {x} ∅ (x,y) e (by simp [crosses])
  simp only [crosses,mem_singleton,notMem_empty,iff_false,not_not] at c
  subst i
  exact ⟨j,fun t => b (Prod.ext rfl t),a⟩

lemma bend (h : SoundFace F) {x y} (e : (x,y) ∈ F) : ∃ z ≠ x, (z,y) ∈ F := by
  obtain ⟨⟨i,j⟩,a,b,c⟩ := h.2 ∅ {y} (x,y) e (by simp [crosses])
  simp only [crosses,mem_singleton,notMem_empty,false_iff,not_not] at c
  subst j
  exact ⟨i,fun t => b (Prod.ext t rfl),a⟩

lemma lower (h : SoundFace F) : 2 ≤ (F.image Prod.fst).card := by
  obtain ⟨⟨x,y⟩,m⟩ := h.1
  obtain ⟨z,ne,a⟩ := h.bend m
  exact one_lt_card.mpr ⟨z,mem_image_of_mem _ a,x,mem_image_of_mem _ m,ne⟩

lemma volume (h : SoundFace F) :
    2 * (F.image Prod.fst).card ≤ F.card ∧ 2 * (F.image Prod.snd).card ≤ F.card := by
  have aux (f : Edge k → Fin k) (t : ∀ e ∈ F, ∃ z ∈ F, z ≠ e ∧ f z = f e) :
      2 * (F.image f).card ≤ F.card := by
    have a (x) (m : x ∈ F.image f) : 2 ≤ (F.filter fun e => f e = x).card := by
      obtain ⟨e,b,rfl⟩ := mem_image.mp m
      obtain ⟨z,c,n,d⟩ := t _ b
      exact one_lt_card.mpr ⟨z,mem_filter.mpr ⟨c,d⟩,e,mem_filter.mpr ⟨b,rfl⟩,n⟩
    have b := sum_le_sum a
    rw [sum_const,smul_eq_mul,mul_comm,← card_eq_sum_card_fiberwise
      (show Set.MapsTo f ↑F ↑(F.image f) from fun _ m => mem_image_of_mem _ m)] at b
    exact b
  constructor
  · apply aux
    rintro ⟨x,y⟩ m
    obtain ⟨z,n,a⟩ := h.turn m
    exact ⟨(x,z),a,fun e => n (congrArg Prod.snd e),rfl⟩
  apply aux
  rintro ⟨x,y⟩ m
  obtain ⟨z,n,a⟩ := h.bend m
  exact ⟨(z,y),a,fun e => n (congrArg Prod.fst e),rfl⟩

lemma short (h : SoundFace F) (sub : F ⊆ edges g)
    (len : (F.image Prod.fst).card = 2) :
    ∃ C : Square g, ∀ i j, (C.row i,C.col j) ∈ F := by
  obtain ⟨x,z,ne,eq⟩ := card_eq_two.mp len
  obtain ⟨⟨u,y⟩,m,rfl⟩ := mem_image.mp (show x ∈ F.image Prod.fst by simp [eq])
  obtain ⟨w,nw,a⟩ := h.turn m
  let r : Bool → Fin k := fun i => if i then z else u
  let c : Bool → Fin k := fun i => if i then w else y
  have rows : Function.Injective r := by
    intro i j
    cases i <;> cases j <;> simp [r,ne,Ne.symm ne]
  have cols : Function.Injective c := by
    intro i j
    cases i <;> cases j <;> simp [c,nw,nw.symm]
  have all (i j) : (r i,c j) ∈ F := by
    have t : (u,c j) ∈ F := by cases j <;> assumption
    cases i
    · exact t
    obtain ⟨v,d,b⟩ := h.bend t
    have s : v ∈ F.image Prod.fst := mem_image_of_mem _ b
    rw [eq,mem_insert,mem_singleton] at s
    rw [s.resolve_left d] at b
    exact b
  exact ⟨⟨r,c,rows,cols,fun i j => (mem_filter.mp (sub (all i j))).2⟩,all⟩
end SoundFace

/-- Count faces at a vertex by charging at least two incidences per
face against the six available in the cubic case. -/
lemma star_bound {m : ℕ} (P : Fin m → Prop) [DecidablePred P]
    (U : Fin m → Fin k → Prop) [∀ i, DecidablePred (U i)]
    (two : ∀ i, P i → 2 ≤ (univ.filter (U i)).card)
    (cap : (∑ j, (univ.filter fun i => U i j).card) ≤ 6) :
    (univ.filter P).card ≤ 3 := by
  have aux : 2 * (univ.filter P).card ≤ ∑ i, (univ.filter (U i)).card := by
    rw [card_filter,mul_sum]
    apply sum_le_sum
    intro i _
    split
    · simpa using two i (by assumption)
    simp
  simp only [card_filter] at cap
  rw [sum_comm] at cap
  simp only [card_filter] at aux ⊢
  omega

structure Indexed (g : Fin k → Fin k → Prop) (m : ℕ) where
  F : Fin m → Finset (Edge k)
  sound : ∀ i, SoundFace (F i)
  sub : ∀ i, F i ⊆ edges g
  count : ∀ x y, (univ.filter fun i => (x,y) ∈ F i).card = if g x y then 2 else 0
  euler : m = k + 2

namespace Indexed
variable {m : ℕ} (A : Indexed g m)

lemma row (hr : ∀ i, (univ.filter (g i)).card = 3) (x : Fin k) :
    (univ.filter fun i => x ∈ (A.F i).image Prod.fst).card ≤ 3 := by
  apply star_bound _ (fun i j => (x,j) ∈ A.F i)
  · intro i a
    obtain ⟨⟨u,y⟩,b,rfl⟩ := mem_image.mp a
    obtain ⟨z,ne,c⟩ := (A.sound i).turn b
    exact one_lt_card.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,c⟩,y,mem_filter.mpr ⟨mem_univ _,b⟩,ne⟩
  · simp only [A.count,← sum_filter,sum_const,smul_eq_mul,hr,le_refl]

lemma col (hc : ∀ j, (univ.filter fun i => g i j).card = 3) (y : Fin k) :
    (univ.filter fun i => y ∈ (A.F i).image Prod.snd).card ≤ 3 := by
  apply star_bound _ (fun i x => (x,y) ∈ A.F i)
  · intro i a
    obtain ⟨⟨x,v⟩,b,rfl⟩ := mem_image.mp a
    obtain ⟨z,ne,c⟩ := (A.sound i).bend b
    exact one_lt_card.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,c⟩,x,mem_filter.mpr ⟨mem_univ _,b⟩,ne⟩
  · simp only [A.count,← sum_filter,sum_const,smul_eq_mul,hc,le_refl]

noncomputable def tiny := univ.filter fun i => (A.F i).card < 6

lemma budget (hr : ∀ i, (univ.filter (g i)).card = 3) :
    4 * A.tiny.card + 6 * A.tinyᶜ.card ≤ 6*k := by
  have cap : (∑ i, (A.F i).card) = 6*k := by
    have a (e : Edge k) :
        (univ.filter fun i => e ∈ A.F i).card = if e ∈ edges g then 2 else 0 := by
      rcases e with ⟨x,y⟩
      simpa [edges] using A.count x y
    have q := sum_congr (s₁ := univ) rfl (fun e _ => a e)
    simp only [card_filter] at q
    rw [sum_comm,← sum_filter] at q
    simp only [sum_boole,Nat.cast_id,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul,
      edges_count hr] at q
    omega
  have s (i) (_ : i ∈ A.tiny) : 4 ≤ (A.F i).card :=
    le_trans (Nat.mul_le_mul_left 2 (A.sound i).lower) (A.sound i).volume.1
  have t (i) (hi : i ∈ A.tinyᶜ) : 6 ≤ (A.F i).card :=
    le_of_not_gt fun e => mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _,e⟩)
  rw [← sum_add_sum_compl A.tiny] at cap
  have l := sum_le_sum t
  have a := sum_le_sum s
  simp only [sum_const,smul_eq_mul] at l a
  omega

include A in
lemma faces (hr : ∀ i, (univ.filter (g i)).card = 3)
    (hc : ∀ j, (univ.filter fun i => g i j).card = 3) :
    Nonempty (Faces g) := by
  let f : Fin A.tiny.card → Fin m := fun i => (A.tiny.equivFin.symm i).val
  have inj : Function.Injective f :=
    fun _ _ e => A.tiny.equivFin.symm.injective (Subtype.ext e)
  have lt (i) : (A.F (f i)).card < 6 := (mem_filter.mp (A.tiny.equivFin.symm i).property).2
  have small (i) : ((A.F (f i)).image Prod.fst).card = 2 := by
    have := lt i
    have := (A.sound (f i)).lower
    have := (A.sound (f i)).volume.1
    omega
  choose C full using fun i => (A.sound (f i)).short (A.sub (f i)) (small i)
  refine ⟨A.tiny.card,A.tinyᶜ.card,?_,A.budget hr,C,?_,?_⟩
  · rw [add_comm,card_compl_add_card,Fintype.card_fin,A.euler]
  · intro y
    refine le_trans (card_le_card_of_injOn f ?_ inj.injOn) (A.col hc y)
    intro i hi
    obtain ⟨j,rfl⟩ := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _,mem_image_of_mem Prod.snd (full i false j)⟩
  · intro x y e
    let U := univ.filter fun i => x ∈ (A.F i).image Prod.fst
    let V := univ.filter fun i => (x,y) ∈ A.F i
    have sub : V ⊆ U := fun i hi =>
      mem_filter.mpr ⟨mem_univ _,mem_image_of_mem Prod.fst (mem_filter.mp hi).2⟩
    have l : (U \ V).card ≤ 1 := by
      rw [card_sdiff_of_subset sub]
      have a : U.card ≤ 3 := A.row hr x
      have b : V.card = 2 := (A.count x y).trans (if_pos e)
      omega
    refine le_trans (card_le_card_of_injOn f ?_ inj.injOn) l
    intro i hi
    obtain ⟨⟨j,rfl⟩,miss⟩ := (mem_filter.mp hi).2
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,mem_image_of_mem Prod.fst
      (full i j false)⟩,?_⟩
    intro m
    have edge := (mem_filter.mp m).2
    let S := (A.F (f i)).image Prod.snd
    have size : S.card ≤ 2 := by
      have := lt i
      have z : 2*S.card ≤ (A.F (f i)).card := (A.sound (f i)).volume.2
      omega
    have eq : univ.image (C i).col = S := by
      apply eq_of_subset_of_card_le
      · intro u hu
        obtain ⟨b,_,rfl⟩ := mem_image.mp hu
        exact mem_image_of_mem Prod.snd (full i j b)
      rw [card_image_of_injective _ (C i).cols,card_univ,Fintype.card_bool]
      exact size
    have my : y ∈ S := mem_image_of_mem Prod.snd edge
    rw [← eq,mem_image] at my
    exact miss ⟨my.choose,my.choose_spec.2⟩
end Indexed

lemma planarFaces (hr : ∀ i, (univ.filter (g i)).card = 3)
    (hc : ∀ j, (univ.filter fun i => g i j).card = 3)
    (h : Planar g) : Nonempty (Faces g) := by
  obtain ⟨L,h⟩ := h
  have m (i) : L.toList.get i ∈ L := by simpa only [Multiset.mem_toList] using List.get_mem L.toList i
  have a : Indexed g L.toList.length := {
    F := L.toList.get
    sound := fun i => h.sound _ (m i)
    sub := fun i => h.subset (m i)
    count := by
      intro x y
      rw [indexed_count L.toList (fun F => (x,y) ∈ F),Multiset.coe_toList,h.count]
      simp [edges]
    euler := by
      have z := h.euler
      rw [edges_count hr] at z
      rw [Multiset.length_toList]
      omega }
  exact a.faces hr hc

lemma planarOutcome (hr : ∀ i, (univ.filter (g i)).card = 3)
    (hc : ∀ j, (univ.filter fun i => g i j).card = 3)
    (h : Planar g) : Outcome g := (planarFaces hr hc h).some.outcome

lemma degrees (hk : 2 ≤ k) (hg : Elementary g) (x y : Fin k) :
    2 ≤ (univ.filter (g x)).card ∧ 2 ≤ (univ.filter fun i => g i y).card := by
  constructor
  · have h := hg {x} (singleton_nonempty _) (by rw [card_singleton]; omega)
    simp at h
    exact h
  · by_contra! h
    obtain ⟨a,ha⟩ : ∃ a, ∀ i, g i y → i = a := by
      by_cases z : ∃ i, g i y
      · obtain ⟨a,ha⟩ := z
        have small : (univ.filter fun i => g i y).card ≤ 1 := by omega
        exact ⟨a,fun i hi => card_le_one.mp small i (mem_filter.mpr ⟨mem_univ _,hi⟩) a
          (mem_filter.mpr ⟨mem_univ _,ha⟩)⟩
      exact ⟨x,fun i hi => (z ⟨i,hi⟩).elim⟩
    have len (u : Fin k) : (univ.erase u).card = k - 1 := by simp
    have big := hg (univ.erase a) (by rw [← card_pos,len]; omega) (by rw [len]; omega)
    have sub : (univ.filter fun j => ∃ i ∈ univ.erase a, g i j) ⊆ univ.erase y := by
      intro j hj
      obtain ⟨m,i,hi,b⟩ := mem_filter.mp hj
      exact mem_erase.mpr ⟨fun e => (mem_erase.mp hi).1 (ha i (e ▸ b)),m⟩
    exact (big.trans_le (card_le_card sub)).ne ((len _).trans (len _).symm)

def Good (g : Fin k → Fin k → Prop) (e : Edge k) :=
  Planar (erase g e) ∧ 3 ≤ (univ.filter (g e.1)).card ∧
    3 ≤ (univ.filter fun i => g i e.2).card ∧ Elementary (erase g e)

lemma good (hk : 2 ≤ k) {e : Edge k} (h : g e.1 e.2)
    (he : Elementary (erase g e)) (hp : Planar (erase g e)) : Good g e := by
  have a : (univ.filter (erase g e e.1)) = (univ.filter (g e.1)).erase e.2 := by
    ext i
    cases e
    rw [mem_filter,mem_erase,mem_filter]
    simp [erase,and_comm]
  have b : (univ.filter fun i => erase g e i e.2) =
      (univ.filter fun i => g i e.2).erase e.1 := by
    ext i
    cases e
    rw [mem_filter,mem_erase,mem_filter]
    simp [erase,and_comm]
  obtain ⟨r,c⟩ := degrees hk he e.1 e.2
  rw [a,card_erase_of_mem (mem_filter.mpr ⟨mem_univ _,h⟩)] at r
  rw [b,card_erase_of_mem (show e.1 ∈ univ.filter fun i => g i e.2 from mem_filter.mpr ⟨mem_univ _,h⟩)] at c
  exact ⟨hp,by omega,by omega,he⟩

/-- RST 3.5 under the two-edge cut conclusion of 3.4. Every nonempty
bridgeless set has at least two distinct planarizing edges whose ends
both have degree at least three. -/
theorem noMagic (hk : 2 ≤ k) (hg : Elementary g) (cut : NoPairCut g)
    (minimal : ∀ e : Edge k, g e.1 e.2 → Elementary (erase g e) → Planar (erase g e))
    {D : Finset (Edge k)} (sub : ∀ e ∈ D, g e.1 e.2) (circ : Bridgeless D)
    (ne : D.Nonempty) : ∃ e ∈ D, ∃ f ∈ D, e ≠ f ∧ Good g e ∧ Good g f := by
  have other (e : Edge k) (he : e ∈ D) : ∃ f ∈ D, f ≠ e ∧ Good g f := by
    obtain ⟨σ,a,b⟩ := hg.through (sub e he)
    obtain ⟨p,hp,pe,cp⟩ := circ {e.1} ∅ e he (by simp [crosses])
    have r : p.1 = e.1 := by simpa [crosses] using cp
    have sk : σ p.1 ≠ p.2 := fun h => pe (Prod.ext r (h.symm.trans ((congrArg σ r).trans b)))
    obtain ⟨f,hf,skip,h⟩ := removable hg cut sub circ a ⟨p,hp,sk⟩
    exact ⟨f,hf,fun eq => skip (eq.symm ▸ b), good hk (sub f hf) h (minimal f (sub f hf) h)⟩
  obtain ⟨p,hp⟩ := ne
  obtain ⟨e,he,_,ge⟩ := other p hp
  obtain ⟨f,hf,fe,gf⟩ := other e he
  exact ⟨e,he,f,hf,fe.symm,ge,gf⟩

/-- In a disjoint subdivision the first steps out of one branch
are all distinct. This also applies to paths read backwards. -/
lemma branches {n : ℕ} (e : Fin n → Fin k) (inj : Function.Injective e)
    (P : Fin n → List (Fin k)) (r : Fin n → Prop) (Q : Fin k → Fin k → Prop)
    (x : Fin k)
    (paths : ∀ i, r i → (x :: (P i ++ [e i])).IsChain Q)
    (inside : ∀ i, r i → ∀ z ∈ P i, z ∉ Set.range e)
    (disjoint : ∀ i j, r i → r j → ∀ z ∈ P i, z ∈ P j → i = j) :
    (univ.filter r).card ≤ (univ.filter (Q x)).card := by
  let f := fun i => (P i).headD (e i)
  have h (i) (hi : r i) : Q x (f i) ∧ (f i = e i ∨ f i ∈ P i) := by
    have a := paths i hi
    cases eq : P i with
    | nil =>
      rw [eq,List.nil_append,List.isChain_pair] at a
      simp [f,eq,a]
    | cons u l =>
      rw [eq] at a
      simp [f,eq,(List.isChain_cons_cons.mp a).1]
  refine card_le_card_of_injOn f (fun i hi =>
    mem_filter.mpr ⟨mem_univ _,(h i (mem_filter.mp hi).2).1⟩) ?_
  intro i hi j hj eq
  have a := (mem_filter.mp hi).2
  have b := (mem_filter.mp hj).2
  rcases (h i a).2 with p | p <;> rcases (h j b).2 with q | q
  · exact inj (p.symm.trans (eq.trans q))
  · exact (inside _ b _ q ⟨i,p.symm.trans eq⟩).elim
  · exact (inside _ a _ p ⟨j,q.symm.trans eq.symm⟩).elim
  · exact disjoint i j a b _ p (eq.symm ▸ q)

def Subcubic (g : Fin k → Fin k → Prop) :=
  (∀ i, (univ.filter (g i)).card ≤ 3) ∧ (∀ j, (univ.filter fun i => g i j).card ≤ 3)

lemma inherited {n : ℕ} {r : Fin n → Fin n → Prop}
    {M : Model g r} (strict : M.Strict) (hg : Subcubic g) : Subcubic r := by
  constructor
  · intro i
    have b := branches M.e M.inj (M.path i) (r i) (fun x y => g x (M.ρ y))
      (M.e i) (M.chain i) (M.inner i) (fun a b ha hb z p q => (strict i a i b ha hb z p q).2)
    refine b.trans (le_trans ?_ (hg.1 (M.e i)))
    exact card_le_card_of_injOn M.ρ
      (fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩) M.ρ.injective.injOn
  · intro j
    refine le_trans (branches M.e M.inj (fun i => (M.path i j).reverse)
      (fun i => r i j) (fun x y => g y (M.ρ x)) (M.e j) ?_ ?_ ?_) (hg.2 _)
    · intro i a
      have rev : (M.e i :: (M.path i j ++ [M.e j])).reverse.IsChain
          (fun x y => g y (M.ρ x)) := List.isChain_reverse.mpr (M.chain i j a)
      simpa using rev
    · exact fun i a z p => M.inner i j a z (List.mem_reverse.mp p)
    · exact fun i l a b z p q =>
        (strict i j l j a b z (List.mem_reverse.mp p) (List.mem_reverse.mp q)).1

variable {n : ℕ} {r : Fin n → Fin n → Prop}

/-- The search for a containment-minimal graph takes place inside the
original host. First minimize the number of vertices, then of edges. -/
def Candidate (g : Fin k → Fin k → Prop) (r : Fin n → Fin n → Prop) :=
  2 ≤ n ∧ Elementary r ∧ ¬ Planar r ∧ ∃ M : Model g r, M.Strict

structure Minimal (g : Fin k → Fin k → Prop) (r : Fin n → Fin n → Prop) : Prop where
  candidate : Candidate g r
  order : ∀ m (s : Fin m → Fin m → Prop), Candidate g s → n ≤ m
  size : ∀ s : Fin n → Fin n → Prop, Candidate g s → (edges r).card ≤ (edges s).card

lemma self (hk : 2 ≤ k) (hg : Elementary g) (np : ¬ Planar g) : Candidate g g := by
  let M : Model g g := {
    e := id
    inj := Function.injective_id
    ρ := 1
    path := fun _ _ => []
    off := fun x h => (h ⟨x,rfl⟩).elim
    chain := by intro i j a; simpa using a
    simple := by simp
    inner := by simp
    separate := by simp }
  exact ⟨hk,hg,np,M,by simp [Model.Strict,M]⟩

lemma exists_minimal (hk : 2 ≤ k) (hg : Elementary g) (np : ¬ Planar g) :
    ∃ n, ∃ r : Fin n → Fin n → Prop, Minimal g r := by
  have h : ∃ m, ∃ s : Fin m → Fin m → Prop, Candidate g s := ⟨k,g,self hk hg np⟩
  obtain ⟨s,hs⟩ := Nat.find_spec h
  have b : ∃ l, ∃ r : Fin (Nat.find h) → Fin (Nat.find h) → Prop,
      Candidate g r ∧ (edges r).card = l := ⟨_,s,hs,rfl⟩
  obtain ⟨r,hr,len⟩ := Nat.find_spec b
  exact ⟨_,r,hr,fun m t a => Nat.find_min' h ⟨t,a⟩,fun t a =>
    len.symm ▸ Nat.find_min' b ⟨t,a,rfl⟩⟩

lemma Minimal.deletion (h : Minimal g r) (e : Edge n) (he : r e.1 e.2)
    (a : Elementary (erase r e)) : Planar (erase r e) := by
  by_contra np
  obtain ⟨large,_,_,M,strict⟩ := h.candidate
  let N : Model g (erase r e) := {
    e := M.e
    inj := M.inj
    ρ := M.ρ
    path := M.path
    off := M.off
    chain := fun i j b => M.chain i j b.1
    simple := fun i j b => M.simple i j b.1
    inner := fun i j b => M.inner i j b.1
    separate := fun i j u v b c => M.separate i j u v b.1 c.1 }
  have bound := h.size _ ⟨large,a,np,N,fun i j u v b c => strict i j u v b.1 c.1⟩
  refine (not_lt_of_ge bound) (card_lt_card ⟨?_,?_⟩)
  · exact fun _ m => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2.1⟩
  · intro sub
    exact (mem_filter.mp (sub (show e ∈ edges r from
      mem_filter.mpr ⟨mem_univ _,he⟩))).2.2 rfl

lemma Minimal.noMagic (h : Minimal g r) (cut : NoPairCut r)
    {D : Finset (Edge n)} (sub : ∀ e ∈ D, r e.1 e.2) (circ : Bridgeless D)
    (ne : D.Nonempty) : ∃ e ∈ D, ∃ f ∈ D, e ≠ f ∧ Good r e ∧ Good r f :=
  Removal.noMagic h.candidate.1 h.candidate.2.1 cut h.deletion sub circ ne


/-- A cut with exactly two independent crossing edges, oriented so
that the first one leaves the row set X. -/
structure PairCut (r : Fin n → Fin n → Prop) where
  X : Finset (Fin n)
  Y : Finset (Fin n)
  e : Edge n
  f : Edge n
  first : r e.1 e.2
  second : r f.1 f.2
  rows : e.1 ≠ f.1
  cols : e.2 ≠ f.2
  ex : e.1 ∈ X
  ey : e.2 ∉ Y
  other : crosses X Y f
  only : ∀ i j, r i j → crosses X Y (i,j) → (i,j) = e ∨ (i,j) = f

lemma cut_exists (bad : ¬ NoPairCut r) : Nonempty (PairCut r) := by
  unfold NoPairCut at bad
  push Not at bad
  obtain ⟨X,Y,e,f,a,b,row,col,ce,cf,h⟩ := bad
  have only (i j) (g : r i j) (c : crosses X Y (i,j)) : (i,j) = e ∨ (i,j) = f := by
    by_contra! ne
    exact h (i,j) g ne.1 ne.2 c
  by_cases x : e.1 ∈ X
  · exact ⟨X,Y,e,f,a,b,row,col,x,fun y => ce (iff_of_true x y),cf,only⟩
  have y : e.2 ∈ Y := by_contra fun t => ce (iff_of_false x t)
  refine ⟨Xᶜ,Yᶜ,e,f,a,b,row,col,mem_compl.mpr x,fun hy => mem_compl.mp hy y,?_,?_⟩
  · simp only [crosses,mem_compl] at *; tauto
  · exact fun i j g c => only i j g (by simp only [crosses,mem_compl] at c ⊢; tauto)

namespace PairCut
variable (P : PairCut r)

lemma proper (hk : 2 ≤ n) (hg : Elementary r) : P.X.card < n := by
  obtain ⟨i,hi,ne⟩ := exists_mem_ne (degrees hk hg P.e.1 P.e.2).2 P.e.1
  have m : i ∉ P.X := by
    intro h
    rcases P.only i P.e.2 (mem_filter.mp hi).2 (fun a => P.ey (a.mp h)) with e | e
    · exact ne (congrArg Prod.fst e)
    · exact P.cols (show P.e.2 = P.f.2 from (congrArg Prod.snd e : (i,P.e.2).2 = P.f.2))
  have len := card_le_card (show P.X ⊆ univ.erase i from fun j hj =>
    mem_erase.mpr ⟨fun e => m (e ▸ hj),mem_univ _⟩)
  rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at len
  omega

/-- The two alternatives at the start of RST 3.4. If f returns,
the two parts of the cut are balanced. If f leaves X, the surplus
on the row side is exactly one. -/
lemma sizes (hk : 2 ≤ n) (hg : Elementary r) :
    (P.f.1 ∉ P.X ∧ P.f.2 ∈ P.Y ∧ P.X.card = P.Y.card) ∨
    (P.f.1 ∈ P.X ∧ P.f.2 ∉ P.Y ∧ P.X.card = P.Y.card + 1) := by
  have lt := P.proper hk hg
  have pos : 0 < P.X.card := card_pos.mpr ⟨_,P.ex⟩
  have left := hg P.X (card_pos.mp pos) lt
  have right := hg P.Xᶜ (by rw [← card_pos,card_compl,Fintype.card_fin]; omega)
    (by rw [card_compl,Fintype.card_fin]; omega)
  rw [card_compl,Fintype.card_fin] at right
  have small : P.Y.card ≤ n := by simpa using card_le_univ P.Y
  by_cases h : P.f.1 ∈ P.X
  · have out : P.f.2 ∉ P.Y := fun m => P.other (iff_of_true h m)
    have a : P.X.card < (insert P.e.2 (insert P.f.2 P.Y)).card := by
      refine left.trans_le (card_le_card ?_)
      intro j hj
      obtain ⟨_,i,hi,e⟩ := mem_filter.mp hj
      by_cases m : j ∈ P.Y
      · exact mem_insert_of_mem (mem_insert_of_mem m)
      rcases P.only i j e (fun g => m (g.mp hi)) with e | e
      · exact mem_insert.mpr (.inl (congrArg Prod.snd e))
      · exact mem_insert_of_mem (mem_insert.mpr (.inl (congrArg Prod.snd e)))
    have b : n - P.X.card < P.Yᶜ.card := by
      refine right.trans_le (card_le_card ?_)
      intro j hj
      obtain ⟨_,i,hi,e⟩ := mem_filter.mp hj
      refine mem_compl.mpr fun m => ?_
      rcases P.only i j e (fun g => mem_compl.mp hi (g.mpr m)) with e | e
      · exact P.ey ((show j = P.e.2 from congrArg Prod.snd e) ▸ m)
      · exact out ((show j = P.f.2 from congrArg Prod.snd e) ▸ m)
    rw [card_compl,Fintype.card_fin] at b
    have := card_insert_le P.e.2 (insert P.f.2 P.Y)
    have := card_insert_le P.f.2 P.Y
    exact .inr ⟨h,out,by omega⟩
  have inside : P.f.2 ∈ P.Y := by_contra fun m => P.other (iff_of_false h m)
  have a : P.X.card < (insert P.e.2 P.Y).card := by
    refine left.trans_le (card_le_card ?_)
    intro j hj
    obtain ⟨_,i,hi,e⟩ := mem_filter.mp hj
    by_cases m : j ∈ P.Y
    · exact mem_insert_of_mem m
    have eq := (P.only i j e (fun g => m (g.mp hi))).resolve_right
      fun q => h ((show i = P.f.1 from congrArg Prod.fst q) ▸ hi)
    exact mem_insert.mpr (.inl (congrArg Prod.snd eq))
  have b : n - P.X.card < (insert P.f.2 P.Yᶜ).card := by
    refine right.trans_le (card_le_card ?_)
    intro j hj
    obtain ⟨_,i,hi,e⟩ := mem_filter.mp hj
    by_cases m : j ∈ P.Y
    · have eq := (P.only i j e (fun g => mem_compl.mp hi (g.mpr m))).resolve_left
        fun q => P.ey ((show j = P.e.2 from congrArg Prod.snd q) ▸ m)
      exact mem_insert.mpr (.inl (congrArg Prod.snd eq))
    exact mem_insert_of_mem (mem_compl.mpr m)
  rw [card_insert_of_notMem P.ey] at a
  rw [card_insert_of_notMem (by simpa using inside),card_compl,Fintype.card_fin] at b
  exact .inl ⟨h,inside,by omega⟩

end PairCut

/-- Route only the selected rows of a branch matching. All other
branch pairs and the interiors of all unused edges stay untouched. -/
lemma partialRoute {M : Model g r} (st : M.Strict)
    (π : Perm (Fin n)) (hp : ∀ i, r i (π i)) (S : Finset (Fin n)) :
    ∃ τ : Perm (Fin k),
      (∀ i ∉ S, τ (M.e i) = M.ρ (M.e (π i))) ∧
      (∀ i j, r i j → (i ∉ S ∨ π i ≠ j) → ∀ x ∈ M.path i j, τ x = M.ρ x) ∧
      ∀ x, (∀ i, M.e i = x → i ∈ S) → g x (τ x) := by
  induction S using Finset.induction_on with
  | empty =>
    let f := Equiv.ofInjective M.e M.inj
    let τ := M.ρ * π.extendDomain f
    have fix (x) (h : x ∉ Set.range M.e) : τ x = M.ρ x := by
      simp only [τ,Perm.mul_apply,Perm.extendDomain_apply_not_subtype π f h]
    refine ⟨τ,fun i _ => congrArg M.ρ (Perm.extendDomain_apply_image π f i),
      fun i j a _ x hx => fix x (M.inner i j a x hx),?_⟩
    intro x h
    have out : x ∉ Set.range M.e := fun ⟨i,m⟩ => notMem_empty i (h i m)
    rw [fix x out]
    exact M.off _ out
  | @insert a S ha ih =>
    obtain ⟨σ,br,path,done⟩ := ih
    have nd := List.nodup_cons.mpr (show M.e a ∉ M.path a (π a) ∧ (M.path a (π a)).Nodup from
      ⟨fun h => M.inner _ _ (hp a) _ h ⟨a,rfl⟩, M.simple _ _ (hp a)⟩)
    obtain ⟨τ,_,ok,fix⟩ := route g (fun _ _ => 1) M.ρ σ _ _ _ (M.chain _ _ (hp a)) nd
      (br a ha) (path _ _ (hp a) (.inl ha))
    refine ⟨τ,?_,?_,?_⟩
    · intro i hi
      rw [fix,br _ (fun m => hi (mem_insert_of_mem m))]
      intro h
      rcases List.mem_cons.mp h with e | e
      · exact hi (mem_insert.mpr (.inl (M.inj e)))
      exact M.inner _ _ (hp a) _ e ⟨i,rfl⟩
    · intro i j h skip x hx
      rw [fix,path i j h (skip.imp_left fun m t => m (mem_insert_of_mem t)) x hx]
      intro m
      rcases List.mem_cons.mp m with e | e
      · exact M.inner _ _ h _ hx ⟨a,e.symm⟩
      obtain ⟨rfl,rfl⟩ := st _ _ _ _ (hp a) h x e hx
      simp at skip
    · intro x h
      by_cases m : x ∈ M.e a :: M.path a (π a)
      · exact ok _ m
      rw [fix _ m]
      exact done _ fun i e => (mem_insert.mp (h i e)).resolve_left fun eq =>
        m (List.mem_cons.mpr (.inl (by rw [← e,eq])))

/-- The symmetric difference argument in RST 3.4. All but one
of the protected rows have their second partner among the protected
columns, leaving one such column free. A walk from the exceptional
row must eventually reach this column. -/
lemma switchPath (σ τ : Perm (Fin k)) (P : Fin k → Prop) (x y : Fin k)
    (px : P x)
    (matchOut : ∀ z, ¬ P z ∨ z = x → g z (τ z))
    (cover : ∀ u, P u → u ≠ y → ∃ v, P v ∧ v ≠ x ∧ τ v = σ u) :
    ∃ L : List (Fin k), L.Nodup ∧ (∀ z ∈ L, ¬ P z) ∧
      (x :: (L ++ [y])).IsChain (fun u v => g u (σ v)) := by
  let R := fun u v => g u (σ v)
  let reach := fun z => ∃ L : List (Fin k), (∀ u ∈ L, ¬ P u) ∧ (x :: (L ++ [z])).IsChain R
  by_cases found : reach y
  · obtain ⟨L,h,c⟩ := found
    obtain ⟨K,sub,nd,t⟩ := Model.eraseLoops c
    exact ⟨K,nd,fun _ m => h _ (sub.subset m),t⟩
  let A := univ.filter fun z => reach z ∧ ¬ P z
  let f := σ⁻¹ * τ
  have sub : (insert x A).image f ⊆ A := by
    intro u hu
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
    have out : ¬ P z ∨ z = x := (mem_insert.mp hz).symm.imp_left fun h => (mem_filter.mp h).2.2
    have eq : σ (f z) = τ z := by simp [f]
    have step : R z (f z) := by unfold R; rw [eq]; exact matchOut _ out
    have h : reach (f z) := by
      rcases mem_insert.mp hz with rfl | m
      · exact ⟨[],by simp,List.isChain_pair.mpr step⟩
      obtain ⟨⟨L,b,c⟩,p⟩ := (mem_filter.mp m).2
      refine ⟨L ++ [z],?_,?_⟩
      · intro u hu
        exact (List.mem_append.mp hu).elim (b u) (fun m => (List.mem_singleton.mp m).symm ▸ p)
      · have d : ([z] ++ [f z]).IsChain R := List.isChain_pair.mpr step
        have c' : ((x :: L) ++ [z]).IsChain R := c
        simpa using c'.append_overlap d (by simp)
    refine mem_filter.mpr ⟨mem_univ _,h,fun p => ?_⟩
    obtain ⟨v,pv,ne,e⟩ := cover _ p (fun e => found (e ▸ h))
    have vz := τ.injective (e.trans eq)
    exact out.elim (fun n => n (vz ▸ pv)) (fun a => ne (vz.trans a))
  have len := card_le_card sub
  rw [card_image_of_injective _ f.injective,
    card_insert_of_notMem (fun h => (mem_filter.mp h).2.2 px)] at len
  omega

/-- A balanced part with one possible row of exit and one possible
column of entry. Besides the balanced cut, this describes either
side of a surplus-one cut after retaining one endpoint across it. -/
structure Side (r : Fin n → Fin n → Prop) where
  X : Finset (Fin n)
  Y : Finset (Fin n)
  a : Fin n
  b : Fin n
  size : X.card = Y.card
  ax : a ∈ X
  byMem : b ∈ Y
  exitRow : ∀ i ∈ X, ∀ j ∉ Y, r i j → i = a
  entryCol : ∀ i ∉ X, ∀ j ∈ Y, r i j → j = b
  inside : ∃ j ∈ Y, r a j
  outside : ∃ j ∉ Y, r a j

namespace Side
variable (D : Side r)

noncomputable def row (i : Fin D.X.card) := (D.X.equivFin.symm i).val

lemma inj : Function.Injective D.row :=
  fun _ _ h => D.X.equivFin.symm.injective (Subtype.ext h)

lemma mem (i) : D.row i ∈ D.X := (D.X.equivFin.symm i).property

lemma onto {i} (m : i ∈ D.X) : ∃ u, D.row u = i := by
  obtain ⟨u,h⟩ := D.X.equivFin.symm.surjective ⟨i,m⟩
  exact ⟨u,congrArg Subtype.val h⟩

lemma smaller : D.X.card < n := by
  obtain ⟨j,m,_⟩ := D.outside
  rw [D.size]
  simpa using card_lt_card ((ssubset_iff_of_subset (subset_univ D.Y)).mpr ⟨j,mem_univ _,m⟩)

lemma internal (hg : Elementary r) :
    ∃ σ : Perm (Fin n), (∀ i, r i (σ i)) ∧ ∀ i, σ i ∈ D.Y ↔ i ∈ D.X := by
  obtain ⟨j,hj,h⟩ := D.inside
  obtain ⟨σ,ok,e⟩ := hg.through h
  have eq : D.X.image σ = D.Y := by
    apply eq_of_subset_of_card_le _ (by rw [card_image_of_injective _ σ.injective,D.size])
    intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    by_contra m
    apply m
    rw [D.exitRow _ hi _ m (ok i),e]
    exact hj
  exact ⟨σ,ok,fun i => by rw [← eq]; simp [mem_image,σ.injective.eq_iff]⟩

lemma external (hg : Elementary r) :
    ∃ π : Perm (Fin n), (∀ i, r i (π i)) ∧ π D.a ∉ D.Y ∧
      (D.X.erase D.a).image π = D.Y.erase D.b := by
  obtain ⟨j,hj,h⟩ := D.outside
  obtain ⟨π,ok,e⟩ := hg.through h
  have out : π D.a ∉ D.Y := e.symm ▸ hj
  have sub : D.Y.erase D.b ⊆ (D.X.erase D.a).image π := by
    intro y hy
    obtain ⟨i,rfl⟩ := π.surjective y
    obtain ⟨ne,m⟩ := mem_erase.mp hy
    exact mem_image_of_mem _ (mem_erase.mpr ⟨fun t => out (t ▸ m),
      by_contra fun z => ne (D.entryCol i z _ m (ok i))⟩)
  exact ⟨π,ok,out,(eq_of_subset_of_card_le sub (by
    rw [card_image_of_injective _ π.injective,card_erase_of_mem D.ax,
      card_erase_of_mem D.byMem,D.size])).symm⟩

/-- Use a matching respecting the cut to number the columns. -/
def close (σ : Perm (Fin n)) (i j : Fin D.X.card) :=
  r (D.row i) (σ (D.row j)) ∨ D.row i = D.a ∧ σ (D.row j) = D.b

lemma elementary (hg : Elementary r) {σ : Perm (Fin n)}
    (maps : ∀ i, σ i ∈ D.Y ↔ i ∈ D.X) : Elementary (D.close σ) := by
  intro A ne lt
  let B := univ.filter fun j => ∃ i ∈ A, D.close σ i j
  let U := A.image D.row
  let V := B.image (σ ∘ D.row)
  have cu : U.card = A.card := card_image_of_injective _ D.inj
  have cv : V.card = B.card := card_image_of_injective _ (σ.injective.comp D.inj)
  have sub : U ⊆ D.X := by
    intro i hi
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    exact D.mem a
  have cover (i) (hi : i ∈ U) (j) (hj : j ∈ D.Y)
      (h : r i j ∨ i = D.a ∧ j = D.b) : j ∈ V := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    obtain ⟨u,rfl⟩ := σ.surjective j
    obtain ⟨b,rfl⟩ := D.onto ((maps _).mp hj)
    exact mem_image.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,a,ha,h⟩,rfl⟩
  change A.card < B.card
  rw [← cu,← cv]
  by_cases a : D.a ∈ U
  · have union : (U ∪ D.Xᶜ).card = U.card + (n - D.X.card) := by
      rw [card_union_of_disjoint (disjoint_left.mpr fun _ m t => mem_compl.mp t (sub m)),
        card_compl,Fintype.card_fin]
    have l := D.smaller
    have bound := hg (U ∪ D.Xᶜ) ⟨_,mem_union_left _ a⟩ (by rw [union]; omega)
    have upper : (U ∪ D.Xᶜ).card < (V ∪ D.Yᶜ).card := by
      refine bound.trans_le (card_le_card ?_)
      intro j hj
      obtain ⟨_,i,hi,h⟩ := mem_filter.mp hj
      by_cases m : j ∈ D.Y
      · apply mem_union_left
        rcases mem_union.mp hi with t | t
        · exact cover i t j m (.inl h)
        exact cover D.a a j m (.inr ⟨rfl,D.entryCol i (mem_compl.mp t) _ m h⟩)
      exact mem_union_right _ (mem_compl.mpr m)
    have b := upper.trans_le (card_union_le _ _)
    rw [union,card_compl,Fintype.card_fin,← D.size] at b
    omega
  · refine (hg U (ne.image _) (by rw [cu]; exact lt.trans D.smaller)).trans_le (card_le_card ?_)
    intro j hj
    obtain ⟨_,i,hi,h⟩ := mem_filter.mp hj
    exact cover i hi j (by_contra fun m => a (D.exitRow _ (sub hi) j m h ▸ hi)) (.inl h)

/-- The vertices whose assigned columns are fixed when routing
outside the part, including all pairs internal to a retained edge. -/
def protectedAt (M : Model g r) (z : Fin k) : Prop :=
  (∃ i ∈ D.X, M.e i = z) ∨
  ∃ i ∈ D.X, ∃ j ∈ D.Y, r i j ∧ z ∈ M.path i j

lemma connector {M : Model g r} (st : M.Strict) (hg : Elementary r)
    {σ : Perm (Fin n)} (ok : ∀ i, r i (σ i)) (maps : ∀ i, σ i ∈ D.Y ↔ i ∈ D.X) :
    ∃ (μ : Perm (Fin k)) (L : List (Fin k)),
      (∀ i ∈ D.X, μ (M.e i) = M.ρ (M.e (σ i))) ∧
      (∀ i ∈ D.X, ∀ j ∈ D.Y, r i j → ∀ z ∈ M.path i j, μ z = M.ρ z) ∧
      (∀ z, (∀ i ∈ D.X, M.e i ≠ z) → g z (μ z)) ∧
      L.Nodup ∧ (∀ z ∈ L, ¬ D.protectedAt M z) ∧
      (M.e D.a :: (L ++ [M.e (σ.symm D.b)])).IsChain (fun u v => g u (μ v)) := by
  obtain ⟨π,hπ,out,eq⟩ := D.external hg
  obtain ⟨μ,fixed,old,ext⟩ := partialRoute st σ ok D.Xᶜ
  obtain ⟨τ,fixed',old',ext'⟩ := partialRoute st π hπ (D.X.erase D.a)ᶜ
  have br (i) (hi : i ∈ D.X) := fixed i (fun h => mem_compl.mp h hi)
  have inner (i) (hi : i ∈ D.X) (j) (_ : j ∈ D.Y) (a : r i j) :=
    old i j a (.inl fun h => mem_compl.mp h hi)
  have last (z) (h : ∀ i ∈ D.X, M.e i ≠ z) : g z (μ z) :=
    ext z fun i e => mem_compl.mpr fun m => h i m e
  have edge (z) (h : ¬ D.protectedAt M z ∨ z = M.e D.a) : g z (τ z) := by
    apply ext'
    intro i e
    refine mem_compl.mpr fun m => ?_
    exact h.elim (fun p => p (.inl ⟨i,mem_of_mem_erase m,e⟩))
      fun t => (mem_erase.mp m).1 (M.inj (e.trans t))
  have cover (z) (p : D.protectedAt M z) (ne : z ≠ M.e (σ.symm D.b)) :
      ∃ v, D.protectedAt M v ∧ v ≠ M.e D.a ∧ τ v = μ z := by
    rcases p with ⟨i,m,rfl⟩ | ⟨i,m,j,t,a,hz⟩
    · have b : σ i ≠ D.b := fun h => ne (congrArg M.e (σ.injective (by simpa using h)))
      have u : σ i ∈ (D.X.erase D.a).image π := eq.symm ▸ mem_erase.mpr ⟨b,(maps _).mpr m⟩
      obtain ⟨v,hv,e⟩ := mem_image.mp u
      exact ⟨_,.inl ⟨v,mem_of_mem_erase hv,rfl⟩,M.inj.ne (mem_erase.mp hv).1,by
        rw [br _ m,fixed' _ (fun h => mem_compl.mp h hv),e]⟩
    · have skip : i ∉ (D.X.erase D.a)ᶜ ∨ π i ≠ j := by
        by_cases e : i = D.a
        · subst i; exact .inr fun h => out (h.symm ▸ t)
        exact .inl fun h => mem_compl.mp h (mem_erase.mpr ⟨e,m⟩)
      exact ⟨z,.inr ⟨i,m,j,t,a,hz⟩,fun e => M.inner i j a z hz ⟨_,e.symm⟩,by
        rw [inner i m j t a z hz,old' i j a skip z hz]⟩
  obtain ⟨L,nd,b,c⟩ := switchPath μ τ (D.protectedAt M) (M.e D.a) (M.e (σ.symm D.b))
    (.inl ⟨_,D.ax,rfl⟩) edge cover
  exact ⟨μ,L,br,inner,last,nd,b,c⟩

lemma reindexChain {μ ρ : Perm (Fin k)} {x y z : Fin k} {L : List (Fin k)}
    (h : (x :: (L ++ [y])).IsChain fun u v => g u (ρ v))
    (inner : ∀ u ∈ L, μ u = ρ u) (last : μ z = ρ y) :
    (x :: (L ++ [z])).IsChain fun u v => g u (μ v) := by
  induction L generalizing x with
  | nil => simpa [last] using h
  | cons u L ih =>
    obtain ⟨e,c⟩ := List.isChain_cons_cons.mp h
    exact List.isChain_cons_cons.mpr ⟨by rw [inner u (by simp)]; exact e,
      ih c fun v m => inner v (List.mem_cons_of_mem _ m)⟩

/-- Lift the closure directly into the ambient host. In particular,
the replacement edge uses no interior vertex of a retained edge. -/
theorem contained {M : Model g r} (st : M.Strict) (hg : Elementary r)
    {σ : Perm (Fin n)} (ok : ∀ i, r i (σ i)) (maps : ∀ i, σ i ∈ D.Y ↔ i ∈ D.X) :
    ∃ N : Model g (D.close σ), N.Strict := by
  obtain ⟨μ,L,br,inner,ext,nd,avoid,chain⟩ := D.connector st hg ok maps
  let e := M.e ∘ D.row
  let exceptional := fun i j => D.row i = D.a ∧ σ (D.row j) = D.b
  let path := fun i j => if exceptional i j then L else M.path (D.row i) (σ (D.row j))
  have m (j) := (maps _).mpr (D.mem j)
  have old (i j) (a : D.close σ i j) (h : ¬ exceptional i j) :
      r (D.row i) (σ (D.row j)) := a.resolve_right h
  have protectedOld (i j) (a : D.close σ i j) (h : ¬ exceptional i j) (z)
      (hz : z ∈ path i j) : D.protectedAt M z := by
    rw [show path i j = _ from if_neg h] at hz
    exact .inr ⟨_,D.mem i,_,m j,old i j a h,hz⟩
  have unique (i j u v) (a : D.close σ i j) (b : D.close σ u v)
      (z) (p : z ∈ path i j) (q : z ∈ path u v) : i = u ∧ j = v := by
    by_cases h : exceptional i j
    · rw [show path i j = _ from if_pos h] at p
      by_cases t : exceptional u v
      · exact ⟨D.inj (h.1.trans t.1.symm),D.inj (σ.injective (h.2.trans t.2.symm))⟩
      exact (avoid _ p (protectedOld _ _ b t z q)).elim
    by_cases t : exceptional u v
    · rw [show path u v = _ from if_pos t] at q
      exact (avoid _ q (protectedOld _ _ a h z p)).elim
    rw [show path i j = _ from if_neg h] at p
    rw [show path u v = _ from if_neg t] at q
    obtain ⟨eq,eq'⟩ := st _ _ _ _ (old i j a h) (old u v b t) _ p q
    exact ⟨D.inj eq,D.inj (σ.injective eq')⟩
  refine ⟨{ e := e
            inj := M.inj.comp D.inj
            ρ := μ
            path := path
            off := ?_
            chain := ?_
            simple := ?_
            inner := ?_
            separate := fun i j u v a b z p q => .inl (unique i j u v a b z p q).1 },
          unique⟩
  · intro z h
    apply ext
    intro i hi eq
    obtain ⟨u,rfl⟩ := D.onto hi
    exact h ⟨u,eq⟩
  · intro i j a
    by_cases h : exceptional i j
    · have eq : D.row j = σ.symm D.b := σ.injective (by simpa using h.2)
      simp only [path,if_pos h,e,Function.comp_apply,h.1,eq]
      exact chain
    rw [show path i j = _ from if_neg h]
    exact reindexChain (M.chain _ _ (old i j a h))
      (inner _ (D.mem i) _ (m j) (old i j a h)) (br _ (D.mem j))
  · intro i j a
    unfold path
    split
    · exact nd
    next h => exact M.simple _ _ (old i j a h)
  · intro i j a z p
    rintro ⟨u,rfl⟩
    unfold path at p
    split at p
    · exact avoid _ p (.inl ⟨_,D.mem u,rfl⟩)
    next h => exact M.inner _ _ (old i j a h) _ p ⟨D.row u,rfl⟩

theorem planar (h : Minimal g r) {σ : Perm (Fin n)}
    (ok : ∀ i, r i (σ i)) (maps : ∀ i, σ i ∈ D.Y ↔ i ∈ D.X)
    (big : 2 ≤ D.X.card) : Planar (D.close σ) := by
  obtain ⟨_,hg,_,M,st⟩ := h.candidate
  by_contra np
  exact (not_le_of_gt D.smaller) (h.order _ _ ⟨big,D.elementary hg maps,np,D.contained st hg ok maps⟩)

end Side

namespace Side
variable (D : Side r)

/-- The opposite piece retains both boundary vertices. This makes
the two closures overlap precisely in the edge a–b, even if that
edge was missing from the original graph. -/
def opposite (hg : Elementary r) (big : 2 ≤ D.X.card) : Side r where
  X := insert D.a D.Xᶜ
  Y := insert D.b D.Yᶜ
  a := D.a
  b := D.b
  size := by
    rw [card_insert_of_notMem (by simpa using D.ax),
      card_insert_of_notMem (show D.b ∉ D.Yᶜ by simpa using D.byMem),card_compl,card_compl,D.size]
  ax := mem_insert_self ..
  byMem := mem_insert_self ..
  exitRow := by
    intro i hi j hj a
    rcases mem_insert.mp hi with e | m
    · exact e
    have t : j ∈ D.Y := by_contra fun h => hj (mem_insert_of_mem (mem_compl.mpr h))
    exact (hj (mem_insert.mpr (.inl (D.entryCol _ (mem_compl.mp m) _ t a)))).elim
  entryCol := by
    intro i hi j hj a
    rcases mem_insert.mp hj with e | m
    · exact e
    have t : i ∈ D.X := by_contra fun h => hi (mem_insert_of_mem (mem_compl.mpr h))
    exact (hi (mem_insert.mpr (.inl (D.exitRow _ t _ (mem_compl.mp m) a)))).elim
  inside := by
    obtain ⟨j,h,a⟩ := D.outside
    exact ⟨j,mem_insert_of_mem (mem_compl.mpr h),a⟩
  outside := by
    by_contra! bad
    let U := insert D.a D.Xᶜ
    have len : U.card = n - D.X.card + 1 := by
      unfold U
      rw [card_insert_of_notMem (by simpa using D.ax),card_compl,Fintype.card_fin]
    have lt := D.smaller
    have h := hg U ⟨_,mem_insert_self ..⟩ (by omega)
    have l : U.card < (insert D.b D.Yᶜ).card := by
      refine h.trans_le (card_le_card ?_)
      intro j hj
      obtain ⟨_,i,m,e⟩ := mem_filter.mp hj
      rcases mem_insert.mp m with rfl | t
      · exact by_contra fun z => bad j z e
      by_cases y : j ∈ D.Y
      · exact mem_insert.mpr (.inl (D.entryCol _ (mem_compl.mp t) _ y e))
      exact mem_insert_of_mem (mem_compl.mpr y)
    rw [card_insert_of_notMem (show D.b ∉ D.Yᶜ by simpa using D.byMem),card_compl,Fintype.card_fin,
      ← D.size,← len] at l
    exact lt_irrefl _ l

lemma opposite_big (hg : Elementary r) (big : 2 ≤ D.X.card) :
    2 ≤ (D.opposite hg big).X.card := by
  change 2 ≤ (insert D.a D.Xᶜ).card
  rw [card_insert_of_notMem (by simpa using D.ax),card_compl,Fintype.card_fin]
  have := D.smaller
  omega

def Embeds : Prop := ∃ σ : Perm (Fin n), (∀ i, σ i ∈ D.Y ↔ i ∈ D.X) ∧ Planar (D.close σ)

lemma embeds (h : Minimal g r) (big : 2 ≤ D.X.card) : D.Embeds := by
  obtain ⟨σ,ok,maps⟩ := D.internal h.candidate.2.1
  exact ⟨σ,maps,D.planar h ok maps big⟩

end Side

namespace PairCut
variable (P : PairCut r)

def flip (fx : P.f.1 ∉ P.X) (fy : P.f.2 ∈ P.Y) : PairCut r where
  X := P.Xᶜ
  Y := P.Yᶜ
  e := P.f
  f := P.e
  first := P.second
  second := P.first
  rows := P.rows.symm
  cols := P.cols.symm
  ex := mem_compl.mpr fx
  ey := fun h => mem_compl.mp h fy
  other := fun h => mem_compl.mp (h.mpr (mem_compl.mpr P.ey)) P.ex
  only := fun i j a h => (P.only _ _ a (by simp only [crosses,mem_compl] at h ⊢; tauto)).symm

lemma inside (hk : 2 ≤ n) (hg : Elementary r) : ∃ j ∈ P.Y, r P.e.1 j := by
  obtain ⟨j,h,ne⟩ := exists_mem_ne (degrees hk hg P.e.1 P.e.2).1 P.e.2
  have a := (mem_filter.mp h).2
  refine ⟨j,by_contra fun m => ?_,a⟩
  rcases P.only _ _ a (fun t => m (t.mp P.ex)) with e | e
  · exact ne (congrArg Prod.snd e)
  exact P.rows (show (P.e.1,j).1 = P.f.1 from congrArg Prod.fst e)

def balanced (hk : 2 ≤ n) (hg : Elementary r) (fx : P.f.1 ∉ P.X)
    (fy : P.f.2 ∈ P.Y) (eq : P.X.card = P.Y.card) : Side r where
  X := P.X
  Y := P.Y
  a := P.e.1
  b := P.f.2
  size := eq
  ax := P.ex
  byMem := fy
  exitRow := by
    intro i hi j hj a
    rcases P.only _ _ a (fun t => hj (t.mp hi)) with e | e
    · exact congrArg Prod.fst e
    exact (fx ((show i = P.f.1 from congrArg Prod.fst e) ▸ hi)).elim
  entryCol := by
    intro i hi j hj a
    rcases P.only _ _ a (fun t => hi (t.mpr hj)) with e | e
    · exact (P.ey ((show j = P.e.2 from congrArg Prod.snd e) ▸ hj)).elim
    exact congrArg Prod.snd e
  inside := P.inside hk hg
  outside := ⟨_,P.ey,P.first⟩

def surplus (hk : 2 ≤ n) (hg : Elementary r) (fx : P.f.1 ∈ P.X)
    (fy : P.f.2 ∉ P.Y) (eq : P.X.card = P.Y.card + 1) : Side r where
  X := P.X
  Y := insert P.f.2 P.Y
  a := P.e.1
  b := P.f.2
  size := by rw [card_insert_of_notMem fy,eq]
  ax := P.ex
  byMem := mem_insert_self ..
  exitRow := by
    intro i hi j hj a
    rcases P.only _ _ a (fun t => hj (mem_insert_of_mem (t.mp hi))) with e | e
    · exact congrArg Prod.fst e
    exact (hj (mem_insert.mpr (.inl (congrArg Prod.snd e)))).elim
  entryCol := by
    intro i hi j hj a
    rcases mem_insert.mp hj with e | m
    · exact e
    rcases P.only _ _ a (fun t => hi (t.mpr m)) with e | e
    · exact (hi ((show i = P.e.1 from congrArg Prod.fst e).symm ▸ P.ex)).elim
    exact (hi ((show i = P.f.1 from congrArg Prod.fst e).symm ▸ fx)).elim
  inside := by
    obtain ⟨j,m,a⟩ := P.inside hk hg
    exact ⟨j,mem_insert_of_mem m,a⟩
  outside := ⟨_,fun h => (mem_insert.mp h).elim P.cols P.ey,P.first⟩

include P in
lemma side (hk : 3 ≤ n) (hg : Elementary r) :
    ∃ D : Side r, 2 ≤ D.X.card := by
  have l : 2 ≤ n := by omega
  rcases P.sizes l hg with ⟨x,y,e⟩ | ⟨x,y,e⟩
  · by_cases b : 2 ≤ P.X.card
    · exact ⟨P.balanced l hg x y e,b⟩
    let Q := P.flip x y
    have eq : Q.X.card = Q.Y.card := by
      change P.Xᶜ.card = P.Yᶜ.card
      rw [card_compl,card_compl,e]
    refine ⟨Q.balanced l hg (fun t => mem_compl.mp t P.ex) (mem_compl.mpr P.ey) eq,?_⟩
    change 2 ≤ P.Xᶜ.card
    rw [card_compl,Fintype.card_fin]
    omega
  · exact ⟨P.surplus l hg x y e,one_lt_card.mpr ⟨_,P.ex,_,x,P.rows⟩⟩

end PairCut

/-- With two vertices in each part, strict Hall forces a square.
Both of its boundaries use all four edges. -/
lemma planar_two {s : Fin 2 → Fin 2 → Prop} (h : Elementary s) : Planar s := by
  have full (i j) : s i j := by
    have row : (univ.filter (s i)).card = 2 :=
      le_antisymm (by simpa using card_le_univ (univ.filter (s i))) (degrees le_rfl h i i).1
    have u := eq_univ_of_card _ (row.trans (Fintype.card_fin 2).symm)
    exact (mem_filter.mp (u.symm ▸ mem_univ j : j ∈ univ.filter (s i))).2
  have eq : edges s = univ := eq_univ_of_forall fun e => mem_filter.mpr ⟨mem_univ _,full ..⟩
  have good : SoundFace (univ : Finset (Edge 2)) := by
    refine ⟨univ_nonempty,?_⟩
    intro X Y e _ c
    obtain ⟨i,_,hi⟩ := exists_mem_ne (show 1 < (univ : Finset (Fin 2)).card by simp) e.1
    obtain ⟨j,_,hj⟩ := exists_mem_ne (show 1 < (univ : Finset (Fin 2)).card by simp) e.2
    by_cases a : crosses X Y (i,e.2)
    · exact ⟨_,mem_univ _,fun l => hi (congrArg Prod.fst l),a⟩
    by_cases b : crosses X Y (e.1,j)
    · exact ⟨_,mem_univ _,fun l => hj (congrArg Prod.snd l),b⟩
    exact ⟨(i,j),mem_univ _,fun l => hi (congrArg Prod.fst l),
      fun l => c (((not_not.mp b).trans l.symm).trans (not_not.mp a))⟩
  unfold Planar
  rw [eq]
  refine ⟨univ ::ₘ univ ::ₘ 0,?_,?_,?_⟩
  · simpa
  · intro e
    rw [Multiset.countP_cons, Multiset.countP_cons]
    simp
  · simp [Edge]

namespace Side
variable (D : Side r)

/-- View a closure on the original vertex labels. -/
noncomputable def block := univ.filter fun e : Edge n =>
  e.1 ∈ D.X ∧ e.2 ∈ D.Y ∧ (r e.1 e.2 ∨ e = (D.a,D.b))

lemma mem_block (e : Edge n) : e ∈ D.block ↔
    e.1 ∈ D.X ∧ e.2 ∈ D.Y ∧ (r e.1 e.2 ∨ e = (D.a,D.b)) := by simp [block]

lemma embedded (b : D.Embeds) : ∃ L, Cover D.block (2*D.X.card) L := by
  obtain ⟨σ,maps,L,h⟩ := b
  have eq : (edges (D.close σ)).image (Prod.map D.row (σ ∘ D.row)) = D.block := by
    ext ⟨x,y⟩
    rw [D.mem_block,mem_image]
    constructor
    · rintro ⟨⟨i,j⟩,a,eq⟩
      change (D.row i,σ (D.row j)) = (x,y) at eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      refine ⟨D.mem i,(maps _).mpr (D.mem j),?_⟩
      simpa [close] using (mem_filter.mp a).2
    rintro ⟨mx,my,a⟩
    obtain ⟨i,rfl⟩ := D.onto mx
    obtain ⟨z,rfl⟩ := σ.surjective y
    obtain ⟨j,rfl⟩ := D.onto ((maps _).mp my)
    exact ⟨(i,j),mem_filter.mpr ⟨mem_univ _,by simpa [close] using a⟩,rfl⟩
  rw [← eq]
  exact h.transport _ _ D.inj (σ.injective.comp D.inj)

lemma join (hg : Elementary r) (big : 2 ≤ D.X.card)
    (l : D.Embeds) (t : (D.opposite hg big).Embeds) : Planar r := by
  let O := D.opposite hg big
  let p := (D.a,D.b)
  have meet : D.block ∩ O.block = {p} := by
    ext ⟨x,y⟩
    simp only [mem_inter,mem_block,mem_singleton]
    constructor
    · rintro ⟨⟨mx,my,_⟩,⟨a,b,_⟩⟩
      exact Prod.ext ((mem_insert.mp a).resolve_right fun u => mem_compl.mp u mx)
        ((mem_insert.mp b).resolve_right fun u => mem_compl.mp u my)
    intro eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨⟨D.ax,D.byMem,.inr rfl⟩,⟨O.ax,O.byMem,.inr rfl⟩⟩
  have all : D.block ∪ O.block = insert p (edges r) := by
    ext ⟨x,y⟩
    simp only [mem_union,mem_block,mem_insert,edges,mem_filter,mem_univ,true_and]
    constructor
    · rintro (⟨_,_,a⟩|⟨_,_,a⟩) <;> exact a.symm
    rintro (eq|e)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact .inl ⟨D.ax,D.byMem,.inr rfl⟩
    by_cases a : x ∈ D.X
    · by_cases b : y ∈ D.Y
      · exact .inl ⟨a,b,.inl e⟩
      exact .inr ⟨mem_insert.mpr (.inl (D.exitRow x a y b e)),
        mem_insert_of_mem (mem_compl.mpr b),.inl e⟩
    refine .inr ⟨mem_insert_of_mem (mem_compl.mpr a),?_,.inl e⟩
    by_cases b : y ∈ D.Y
    · exact mem_insert.mpr (.inl (D.entryCol x a y b e))
    exact mem_insert_of_mem (mem_compl.mpr b)
  have size : O.X.card = n - D.X.card + 1 := by
    change (insert D.a D.Xᶜ).card = _
    rw [card_insert_of_notMem (by simpa using D.ax), card_compl,Fintype.card_fin]
  obtain ⟨L,h⟩ := D.embedded l
  obtain ⟨N,h'⟩ := O.embedded t
  have sm := D.smaller
  have proof := h.glue h' meet (by omega) (p ∈ edges r)
  rw [all, show 2*D.X.card+2*O.X.card-2 = 2*n by omega] at proof
  by_cases e : p ∈ edges r
  · rwa [if_pos e,insert_eq_of_mem e] at proof
  rwa [if_neg e,erase_insert e] at proof

end Side

lemma Minimal.large (h : Minimal g r) : 3 ≤ n := by
  have := h.candidate.1
  by_contra! bad
  obtain rfl : n = 2 := by omega
  exact h.candidate.2.2.1 (planar_two h.candidate.2.1)

lemma Minimal.noSide (h : Minimal g r)
    (D : Side r) : D.X.card < 2 := by
  by_contra! big
  have hg := h.candidate.2.1
  exact h.candidate.2.2.1 (D.join hg big (D.embeds h big)
    ((D.opposite hg big).embeds h (D.opposite_big hg big)))

lemma Minimal.noCut (h : Minimal g r) : NoPairCut r := by
  by_contra bad
  obtain ⟨P⟩ := cut_exists bad
  obtain ⟨D,big⟩ := P.side h.large h.candidate.2.1
  exact (not_lt_of_ge big) (h.noSide D)

/-- The first step after RST 3.5. No path of the suppressed graph
has two consecutive internal vertices. -/
lemma isolated (hk : 2 ≤ n) (hg : Elementary r) (cut : NoPairCut r)
    {i j} (e : r i j) :
    3 ≤ (univ.filter (r i)).card ∨ 3 ≤ (univ.filter fun x => r x j).card := by
  by_contra! small
  obtain ⟨row,col⟩ := degrees hk hg i j
  obtain ⟨b,mb,bj⟩ := exists_mem_ne row j
  obtain ⟨a,ma,ai⟩ := exists_mem_ne col i
  have x : (univ.filter (r i)).erase j = {b} := by
    symm
    apply eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_erase.mpr ⟨bj,mb⟩))
    rw [card_erase_of_mem (mem_filter.mpr ⟨mem_univ _,e⟩),card_singleton]
    omega
  have y : (univ.filter fun x => r x j).erase i = {a} := by
    symm
    apply eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_erase.mpr ⟨ai,ma⟩))
    rw [card_erase_of_mem (show i ∈ univ.filter fun x => r x j from mem_filter.mpr ⟨mem_univ _,e⟩),card_singleton]
    omega
  obtain ⟨⟨u,v⟩,m,p,q,c⟩ := cut {i} {j} (i,b) (a,j)
    (mem_filter.mp mb).2 (mem_filter.mp ma).2 ai.symm bj (by simp [crosses,bj]) (by simp [crosses,ai])
  simp only [crosses,mem_singleton] at c
  by_cases z : u = i
  · subst u
    have t : v ≠ j := fun eq => c (iff_of_true rfl eq)
    have w : v ∈ (univ.filter (r i)).erase j := mem_erase.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,m⟩⟩
    rw [x,mem_singleton] at w
    exact p (Prod.ext rfl w)
  have t : v = j := by_contra fun l => c (iff_of_false z l)
  subst v
  have w : u ∈ (univ.filter fun x => r x j).erase i :=
    mem_erase.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,m⟩⟩
  rw [y,mem_singleton] at w
  exact q (Prod.ext w rfl)


/- A subdivision obstruction for the face certificate. Think of the
two face indices at an edge as labels. After identifying some indices,
mark the edges with exactly one label in a prescribed class. -/

variable {m : ℕ}

def Mark (p : Fin m → Fin m) (a : Fin m) (s : Finset (Fin m)) :=
  (∃ i ∈ s, p i = a) ∧ (∃ j ∈ s, p j ≠ a)

lemma shared {s t u : Finset (Fin m)} (hs : s.card = 2) (ht : t.card = 2)
    (su : s ⊆ u) (tu : t ⊆ u) (small : u.card ≤ 3) : ∃ i ∈ s, i ∈ t := by
  by_contra h
  have dis : Disjoint s t := disjoint_left.mpr fun i a b => h ⟨i,a,b⟩
  have l := card_le_card (union_subset su tu)
  rw [card_union_of_disjoint dis,hs,ht] at l
  omega

/-- In a subcubic star any two incident edges share a face. Hence
a class boundary cannot end at the center of the star. -/
lemma star_labels (U : Fin k → Finset (Fin m)) (r : Fin k → Prop)
    (d : (univ.filter r).card ≤ 3)
    (size : ∀ x, (U x).card = if r x then 2 else 0)
    (twice : ∀ x i, i ∈ U x → ∃ y ≠ x, i ∈ U y) :
    (∀ x y, r x → r y → ∃ i ∈ U x, i ∈ U y) ∧
    (∀ p a x, Mark p a (U x) → ∃ y ≠ x, Mark p a (U y)) := by
  let P := fun i => ∃ x, i ∈ U x
  have bound : (univ.filter P).card ≤ 3 := by
    apply star_bound P (fun i x => i ∈ U x)
    · rintro i ⟨x,hx⟩
      obtain ⟨y,ne,hy⟩ := twice x i hx
      exact one_lt_card.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,hy⟩,x,mem_filter.mpr ⟨mem_univ _,hx⟩,ne⟩
    · have eq (x) : (univ.filter fun i => i ∈ U x) = U x := by ext; simp
      simp only [eq,size,← sum_filter,sum_const,smul_eq_mul]
      convert Nat.mul_le_mul_right 2 d using 1
  have sub (x) : U x ⊆ univ.filter P := fun i hi => mem_filter.mpr ⟨mem_univ _,x,hi⟩
  have inter (x y) (hx : r x) (hy : r y) :=
    shared ((size x).trans (if_pos hx)) ((size y).trans (if_pos hy)) (sub x) (sub y) bound
  refine ⟨inter,?_⟩
  rintro p a x ⟨⟨i,hi,pi⟩,⟨j,hj,pj⟩⟩
  obtain ⟨y,ny,my⟩ := twice x i hi
  obtain ⟨z,nz,mz⟩ := twice x j hj
  have yes (w b) (h : b ∈ U w) : r w := by
    by_contra no
    have l := card_pos.mpr ⟨b,h⟩
    rw [size,if_neg no] at l
    omega
  obtain ⟨b,by',bz⟩ := inter y z (yes _ _ my) (yes _ _ mz)
  by_cases pb : p b = a
  · exact ⟨z,nz,⟨b,bz,pb⟩,j,mz,pj⟩
  exact ⟨y,ny,⟨i,my,pi⟩,b,by',pb⟩

def Leafless (D : Finset (Edge k)) :=
  ∀ e ∈ D, (∃ f ∈ D, f ≠ e ∧ f.1 = e.1) ∧ (∃ f ∈ D, f ≠ e ∧ f.2 = e.2)

structure Labels (g : Fin k → Fin k → Prop) (m : ℕ) where
  S : Edge k → Finset (Fin m)
  size : ∀ x y, (S (x,y)).card = if g x y then 2 else 0
  all : ∀ i, ∃ e, i ∈ S e
  row : ∀ x y i, i ∈ S (x,y) → ∃ z ≠ y, i ∈ S (x,z)
  col : ∀ x y i, i ∈ S (x,y) → ∃ z ≠ x, i ∈ S (z,y)
  euler : m + 2*k = (edges g).card + 2

lemma Cover.index {L : Boundaries k} (h : Cover (edges g) (2*k) L) :
    ∃ A : Labels g L.toList.length, ∀ e i, i ∈ A.S e ↔ e ∈ L.toList.get i := by
  have snd (i) : SoundFace (L.toList.get i) :=
    h.sound _ (by simpa only [Multiset.mem_toList] using List.get_mem L.toList i)
  refine ⟨{
    S := fun e => univ.filter fun i => e ∈ L.toList.get i
    size := ?_
    all := ?_
    row := ?_
    col := ?_
    euler := by simpa using h.euler },by simp⟩
  · intro x y
    rw [indexed_count L.toList (fun F => (x,y) ∈ F),Multiset.coe_toList,h.count]
    simp [edges]
  · intro i
    obtain ⟨e,he⟩ := (snd i).1
    exact ⟨e,mem_filter.mpr ⟨mem_univ _,he⟩⟩
  · intro x y i a
    obtain ⟨z,n,b⟩ := (snd i).turn (mem_filter.mp a).2
    exact ⟨z,n,mem_filter.mpr ⟨mem_univ _,b⟩⟩
  · intro x y i a
    obtain ⟨z,n,b⟩ := (snd i).bend (mem_filter.mp a).2
    exact ⟨z,n,mem_filter.mpr ⟨mem_univ _,b⟩⟩

lemma labels (h : Planar g) : ∃ m, Nonempty (Labels g m) := by
  obtain ⟨L,h⟩ := h
  obtain ⟨A,_⟩ := h.index
  exact ⟨_,⟨A⟩⟩

namespace Labels
variable (A : Labels g m)

noncomputable def marks (p : Fin m → Fin m) (a : Fin m) :=
  (edges g).filter fun e => Mark p a (A.S e)

lemma edge {e i} (h : i ∈ A.S e) : g e.1 e.2 := by
  by_contra no
  have l : 0 < (A.S (e.1,e.2)).card := card_pos.mpr ⟨i,h⟩
  rw [A.size,if_neg no] at l
  omega

lemma leafless (sub : Subcubic g) (p : Fin m → Fin m) (a : Fin m) :
    Leafless (A.marks p a) := by
  have mem (e) (h : Mark p a (A.S e)) : e ∈ A.marks p a := by
    obtain ⟨i,hi,_⟩ := h.1
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,A.edge hi⟩,h⟩
  rintro ⟨x,y⟩ h
  have t := (mem_filter.mp h).2
  obtain ⟨z,n,b⟩ := (star_labels (fun j => A.S (x,j)) _ (sub.1 x) (A.size x) (A.row x)).2 p a y t
  obtain ⟨w,l,c⟩ := (star_labels (fun i => A.S (i,y)) _ (sub.2 y)
    (fun i => A.size i y) (fun i => A.col i y)).2 p a x t
  exact ⟨⟨(x,z),mem _ b,fun e => n (congrArg Prod.snd e),rfl⟩,
    (w,y),mem _ c,fun e => l (congrArg Prod.fst e),rfl⟩

end Labels

lemma spans (hg : Elementary g) (X Y : Finset (Fin k)) (hx : X.Nonempty)
    (closed : ∀ x y, g x y → (x ∈ X ↔ y ∈ Y)) : X = univ := by
  by_contra h
  have lt : X.card < k := by simpa using card_lt_card (ssubset_univ_iff.mpr h)
  have nz : 0 < X.card := card_pos.mpr hx
  have ct : Xᶜ.card = k - X.card := by simp [card_compl]
  have strict (U V : Finset (Fin k)) (hu : 0 < U.card) (lu : U.card < k)
      (inc : ∀ x y, g x y → x ∈ U → y ∈ V) : U.card < V.card := by
    apply lt_of_lt_of_le (hg U (card_pos.mp hu) lu)
    apply card_le_card
    intro y m
    obtain ⟨x,mx,e⟩ := (mem_filter.mp m).2
    exact inc x y e mx
  have a := strict X Y nz lt fun x y e => (closed x y e).mp
  have b := strict Xᶜ Yᶜ (by omega) (by omega) fun x y e u =>
    mem_compl.mpr fun v => mem_compl.mp u ((closed x y e).mpr v)
  have : Yᶜ.card = k - Y.card := by simp [card_compl]
  omega

namespace Labels
variable (A : Labels g m)

lemma visible (hg : Elementary g) (sub : Subcubic g) (p : Fin m → Fin m)
    (a : Fin m) (ha : a ∈ univ.image p) (big : 2 ≤ (univ.image p).card) :
    (A.marks p a).Nonempty := by
  by_contra no
  let seen := fun e => ∃ i ∈ A.S e, p i = a
  have pass {e f} (he : seen e) (common : ∃ i ∈ A.S e, i ∈ A.S f) : seen f := by
    obtain ⟨i,ie,if'⟩ := common
    refine ⟨i,if',?_⟩
    by_contra ne
    exact no ⟨e,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,A.edge ie⟩,he,i,ie,ne⟩⟩
  let X := univ.filter fun x => ∃ y, seen (x,y)
  let Y := univ.filter fun y => ∃ x, seen (x,y)
  have row (x y) (gxy : g x y) (hx : x ∈ X) : seen (x,y) := by
    obtain ⟨z,i,hi,pi⟩ := (mem_filter.mp hx).2
    exact pass ⟨i,hi,pi⟩ ((star_labels (fun j => A.S (x,j)) _ (sub.1 x) (A.size x)
      (A.row x)).1 z y (A.edge hi) gxy)
  have closed (x y) (h : g x y) : x ∈ X ↔ y ∈ Y := by
    refine ⟨fun hx => mem_filter.mpr ⟨mem_univ _,x,row x y h hx⟩,?_⟩
    intro hy
    obtain ⟨w,i,hi,pi⟩ := (mem_filter.mp hy).2
    exact mem_filter.mpr ⟨mem_univ _,y,pass ⟨i,hi,pi⟩
      ((star_labels (fun u => A.S (u,y)) _ (sub.2 y) (fun u => A.size u y)
        (fun u => A.col u y)).1 w x (A.edge hi) h)⟩
  obtain ⟨i,_,pi⟩ := mem_image.mp ha
  obtain ⟨⟨x,y⟩,hi⟩ := A.all i
  have full := spans hg X Y ⟨x,mem_filter.mpr ⟨mem_univ _,y,i,hi,pi⟩⟩ closed
  have tiny : univ.image p ⊆ {a} := by
    intro b hb
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    obtain ⟨⟨u,v⟩,hj⟩ := A.all j
    have h : g u v := A.edge hj
    have s := row u v h (full ▸ mem_univ _)
    apply mem_singleton.mpr
    by_contra ne
    exact no ⟨(u,v),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,s,j,hj,ne⟩⟩
  have l := card_le_card tiny
  rw [card_singleton] at l
  omega

/-- Merge the two classes on each discarded edge. Each such operation
loses at most one class. -/
lemma merge (T : Finset (Edge k)) (sub : T ⊆ edges g) :
    ∃ p : Fin m → Fin m, m ≤ (univ.image p).card + T.card ∧
      ∀ e ∈ T, ∀ i ∈ A.S e, ∀ j ∈ A.S e, p i = p j := by
  induction T using Finset.induction_on with
  | empty => exact ⟨id,by simp,by simp⟩
  | @insert e T he ih =>
    obtain ⟨p,hp,same⟩ := ih ((subset_insert _ _).trans sub)
    have eg := (mem_filter.mp (sub (mem_insert_self e T))).2
    obtain ⟨i,j,_,eq⟩ := card_eq_two.mp ((A.size e.1 e.2).trans (if_pos eg))
    let f := fun x => if x = p i then p j else x
    have cover : univ.image p ⊆ insert (p i) (univ.image (f ∘ p)) := by
      intro b hb
      obtain ⟨x,_,rfl⟩ := mem_image.mp hb
      by_cases t : p x = p i
      · exact mem_insert.mpr (.inl t)
      exact mem_insert.mpr (.inr (mem_image.mpr ⟨x,mem_univ _,by simp [f,t]⟩))
    refine ⟨f ∘ p,?_,?_⟩
    · have l := (card_le_card cover).trans (card_insert_le ..)
      rw [card_insert_of_notMem he]
      omega
    intro u hu a ha b hb
    rcases mem_insert.mp hu with rfl|h
    · have same' (x) (hx : x ∈ A.S u) : f (p x) = p j := by
        rw [eq,mem_insert,mem_singleton] at hx
        rcases hx with rfl|rfl <;> simp [f]
      exact (same' a ha).trans (same' b hb).symm
    exact congrArg f (same u h a ha b hb)

end Labels

noncomputable def vertices (D : Finset (Edge k)) :=
  (D.image Prod.fst).card + (D.image Prod.snd).card

lemma grow (hk : 2 ≤ k) (hg : Elementary g) {D : Finset (Edge k)}
    (ne : D.Nonempty) (small : vertices D < 2*k) :
    ∃ e ∈ edges g, crosses (D.image Prod.fst) (D.image Prod.snd) e := by
  by_contra h
  have closed (x y) (gxy : g x y) : x ∈ D.image Prod.fst ↔ y ∈ D.image Prod.snd :=
    by_contra fun no => h ⟨(x,y),mem_filter.mpr ⟨mem_univ _,gxy⟩,no⟩
  have a := spans hg _ _ (ne.image Prod.fst) closed
  have b : D.image Prod.snd = univ := by
    apply eq_univ_of_forall
    intro y
    have l := (degrees hk hg y y).2
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (univ.filter fun i => g i y).card by omega)
    exact (closed x y (mem_filter.mp hx).2).mp (a ▸ mem_univ _)
  simp [vertices,a,b] at small
  omega

lemma peel {D Z : Finset (Edge k)} {e : Edge k}
    (c : crosses (D.image Prod.fst) (D.image Prod.snd) e)
    (h : Leafless Z) (sub : Z ⊆ insert e D) : Z ⊆ D := by
  intro f hf
  rcases mem_insert.mp (sub hf) with rfl|t
  · obtain ⟨⟨u,hu,nu,eu⟩,v,hv,nv,ev⟩ := h f hf
    exact False.elim (c (iff_of_true
      (mem_image.mpr ⟨u,(mem_insert.mp (sub hu)).resolve_left nu,eu⟩)
      (mem_image.mpr ⟨v,(mem_insert.mp (sub hv)).resolve_left nv,ev⟩)))
  exact t

namespace Labels
variable (A : Labels g m)

/-- Extend the chosen subgraph to a spanning subgraph by attaching
trees. Identify labels outside that extension and peel the trees. -/
lemma restrict (hk : 2 ≤ k) (hg : Elementary g) (sub : Subcubic g)
    (D : Finset (Edge k)) (ne : D.Nonempty) (incl : D ⊆ edges g) :
    ∃ p : Fin m → Fin m, D.card + 2 ≤ (univ.image p).card + vertices D ∧
      ∀ a, A.marks p a ⊆ D := by
  by_cases small : vertices D < 2*k
  · obtain ⟨e,he,c⟩ := grow hk hg ne small
    have new : e ∉ D := fun h => c (iff_of_true (mem_image_of_mem _ h) (mem_image_of_mem _ h))
    have inc : vertices (insert e D) = vertices D + 1 := by
      simp only [vertices,image_insert]
      by_cases x : e.1 ∈ D.image Prod.fst
      · have y : e.2 ∉ D.image Prod.snd := fun y => c (iff_of_true x y)
        rw [insert_eq_of_mem x,card_insert_of_notMem y]
        omega
      have y : e.2 ∈ D.image Prod.snd := by_contra fun y => c (iff_of_false x y)
      rw [insert_eq_of_mem y,card_insert_of_notMem x]
      omega
    obtain ⟨p,b,u⟩ := restrict hk hg sub (insert e D) (insert_nonempty ..)
      (insert_subset he incl)
    rw [inc,card_insert_of_notMem new] at b
    exact ⟨p,by omega,fun a => peel c (A.leafless sub p a) (u a)⟩
  obtain ⟨p,b,u⟩ := A.merge (edges g \ D) sdiff_subset
  refine ⟨p,?_,?_⟩
  · have eq := card_sdiff_add_card_eq_card incl
    have h := A.euler
    omega
  intro a e h
  obtain ⟨he,⟨i,hi,pi⟩,j,hj,pj⟩ := mem_filter.mp h
  by_contra no
  exact pj ((u e (mem_sdiff.mpr ⟨he,no⟩) j hj i hi).trans pi)
termination_by 2*k - vertices D
decreasing_by omega

lemma capacity (p : Fin m → Fin m) (e : Edge k) (he : e ∈ edges g) :
    ((univ.image p).filter fun a => e ∈ A.marks p a).card ≤ 2 := by
  have le : (univ.image p).filter (fun a => e ∈ A.marks p a) ⊆ (A.S e).image p := by
    intro a ha
    exact mem_image.mpr (mem_filter.mp (mem_filter.mp ha).2).2.1
  exact (card_le_card le).trans (card_image_le.trans
    ((A.size e.1 e.2).trans (if_pos (mem_filter.mp he).2)).le)

end Labels

/-- A graph with a planar certificate obeys the girth bound even
after restricting to a subgraph and suppressing degree-two vertices.
Here B selects one edge per path, and each nonempty leafless subset
of D must meet B at least t times. -/
theorem girth_bound (hk : 2 ≤ k) (hg : Elementary g) (sub : Subcubic g) (h : Planar g)
    {D B : Finset (Edge k)} (incl : D ⊆ edges g) (ne : D.Nonempty)
    (large : vertices D ≤ D.card) (sel : B ⊆ D) (t : ℕ)
    (cost : ∀ Z ⊆ D, Z.Nonempty → Leafless Z → t ≤ (B ∩ Z).card) :
    t * (D.card + 2 - vertices D) ≤ B.card * 2 := by
  obtain ⟨m,⟨A⟩⟩ := labels h
  obtain ⟨p,b,u⟩ := A.restrict hk hg sub D ne incl
  calc
    _ ≤ t * (univ.image p).card := Nat.mul_le_mul_left _ (by omega)
    _ = ∑ _a ∈ univ.image p, t := by simp [mul_comm]
    _ ≤ ∑ a ∈ univ.image p, (B.filter fun e => e ∈ A.marks p a).card := by
      apply sum_le_sum
      intro a ha
      have eq : (B.filter fun e => e ∈ A.marks p a) = B ∩ A.marks p a := by ext; simp
      rw [eq]
      exact cost _ (u a) (A.visible hg sub p a ha (by omega)) (A.leafless sub p a)
    _ = ∑ e ∈ B, ((univ.image p).filter fun a => e ∈ A.marks p a).card := by
      simp only [card_filter]
      rw [sum_comm]
    _ ≤ ∑ _e ∈ B, 2 := sum_le_sum fun e he => A.capacity p e (incl (sel he))
    _ = _ := by simp

/-- An unoriented vertex. The branches of an ordinary subdivision
need not respect the bipartition of the ambient graph. -/
abbrev Vertex (k : ℕ) := Fin k ⊕ Fin k

noncomputable def ends (e : Edge k) : Finset (Vertex k) :=
  {Sum.inl e.1, Sum.inr e.2}

noncomputable def star (D : Finset (Edge k)) (v : Vertex k) :=
  D.filter fun e => v ∈ ends e

lemma Leafless.turn {Z : Finset (Edge k)} (h : Leafless Z) {v : Vertex k}
    {e} (a : e ∈ Z) (b : v ∈ ends e) : ∃ f ∈ star Z v, f ≠ e := by
  simp only [ends,mem_insert,mem_singleton] at b
  rcases b with rfl|rfl
  · obtain ⟨f,m,n,eq⟩ := (h e a).1
    exact ⟨f,mem_filter.mpr ⟨m,by simp [ends,eq]⟩,n⟩
  obtain ⟨f,m,n,eq⟩ := (h e a).2
  exact ⟨f,mem_filter.mpr ⟨m,by simp [ends,eq]⟩,n⟩

/-- The relation generated by passage through a degree-two vertex. -/
inductive Linked (D : Finset (Edge k)) : Edge k → Edge k → Prop
  | refl (e) : Linked D e e
  | step {e f t} (v : Vertex k) : Linked D e f → star D v = {f,t} → Linked D e t

lemma Linked.follow {D Z : Finset (Edge k)} (sub : Z ⊆ D) (h : Leafless Z)
    {e f} (p : Linked D e f) : e ∈ Z ↔ f ∈ Z := by
  have aux (v : Vertex k) (x y) (pair : star D v = {x,y}) (hx : x ∈ Z) : y ∈ Z := by
    have inc := (mem_filter.mp (show x ∈ star D v by rw [pair]; simp)).2
    obtain ⟨z,hz,n⟩ := h.turn hx inc
    have m : z ∈ star D v := mem_filter.mpr ⟨sub (mem_filter.mp hz).1,(mem_filter.mp hz).2⟩
    rw [pair,mem_insert,mem_singleton] at m
    exact (m.resolve_left n) ▸ (mem_filter.mp hz).1
  induction p with
  | refl => rfl
  | @step f t v _ pair ih =>
    exact ih.trans ⟨aux v f t pair,aux v t f (pair.trans (pair_comm ..))⟩

/-- Double counting endpoints. Each of six distinct branch vertices
contributes at least one extra incidence beyond the minimum two. -/
lemma excess {D : Finset (Edge k)} (h : Leafless D) {B : Finset (Vertex k)}
    (six : B.card = 6) (deg : ∀ v ∈ B, 3 ≤ (star D v).card) :
    vertices D + 3 ≤ D.card := by
  let V := (D.image Prod.fst).image (Sum.inl : Fin k → Vertex k) ∪
    (D.image Prod.snd).image (Sum.inr : Fin k → Vertex k)
  have eq : V.card = vertices D := by
    unfold V vertices
    rw [card_union_of_disjoint,card_image_of_injective _ Sum.inl_injective,
      card_image_of_injective _ Sum.inr_injective]
    exact disjoint_left.mpr fun _ a b => by
      obtain ⟨_,_,rfl⟩ := mem_image.mp a
      obtain ⟨_,_,eq⟩ := mem_image.mp b
      cases eq
  have inside (e) (m : e ∈ D) : ends e ⊆ V := by
    intro v hv
    simp only [ends,mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl
    · exact mem_union_left _ (mem_image_of_mem _ (mem_image_of_mem _ m))
    exact mem_union_right _ (mem_image_of_mem _ (mem_image_of_mem _ m))
  have bv : B ⊆ V := by
    intro v hv
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < (star D v).card by have := deg v hv; omega)
    exact inside e (mem_filter.mp he).1 (mem_filter.mp he).2
  have two (v) (hv : v ∈ V) : 2 ≤ (star D v).card := by
    have ex : ∃ e ∈ D, v ∈ ends e := by
      rcases mem_union.mp hv with a|b
      · obtain ⟨x,m,rfl⟩ := mem_image.mp a
        obtain ⟨e,he,rfl⟩ := mem_image.mp m
        exact ⟨e,he,by simp [ends]⟩
      obtain ⟨y,m,rfl⟩ := mem_image.mp b
      obtain ⟨e,he,rfl⟩ := mem_image.mp m
      exact ⟨e,he,by simp [ends]⟩
    obtain ⟨e,he,u⟩ := ex
    obtain ⟨f,hf,n⟩ := h.turn he u
    exact one_lt_card.mpr ⟨f,hf,e,mem_filter.mpr ⟨he,u⟩,n⟩
  have aux : (∑ v ∈ V, (2 + if v ∈ B then 1 else 0 : ℕ)) ≤ ∑ v ∈ V, (star D v).card := by
    apply sum_le_sum
    intro v hv
    split
    · exact deg v (by assumption)
    · exact two v hv
  have filt : (V.filter fun v => v ∈ B) = B := by ext; simp; exact fun a => bv a
  have total : (∑ v ∈ V, (star D v).card) = D.card * 2 := by
    simp only [star,card_filter]
    rw [sum_comm]
    have edge (e) (he : e ∈ D) : (∑ v ∈ V, if v ∈ ends e then 1 else 0 : ℕ) = 2 := by
      have l : (V.filter fun v => v ∈ ends e) = ends e := by
        ext; simp; exact fun a => inside e he a
      rw [← card_filter,l]
      simp [ends]
    rw [sum_congr rfl edge,sum_const,smul_eq_mul]
  rw [total,sum_add_distrib,sum_const,smul_eq_mul,← card_filter,filt,eq,six] at aux
  omega

/-- A K₃,₃ subdivision specified by its six stars and nine paths.
The first and last edges of a path may coincide. -/
structure Nine (D : Finset (Edge k)) where
  branch : Vertex 3 ↪ Vertex k
  arm : Vertex 3 → Fin 3 → Edge k
  rows : Function.Injective (fun e : Edge 3 => arm (.inl e.1) e.2)
  distinct : ∀ v, Function.Injective (arm v)
  exactStar : ∀ v, star D (branch v) = univ.image (arm v)
  path : ∀ i j, Linked D (arm (.inl i) j) (arm (.inr j) i)
  cover : ∀ e ∈ D, ∃ i j, Linked D e (arm (.inl i) j)
  full : Leafless D

namespace Nine
variable {D : Finset (Edge k)} (N : Nine D)

lemma atBranch (v i) : N.arm v i ∈ star D (N.branch v) := by
  rw [N.exactStar]
  exact mem_image_of_mem _ (mem_univ i)

include N in
lemma size : vertices D + 3 ≤ D.card := by
  apply excess N.full (B := univ.image N.branch)
  · rw [card_image_of_injective _ N.branch.injective]
    simp [Vertex]
  intro b hb
  obtain ⟨v,_,rfl⟩ := mem_image.mp hb
  rw [N.exactStar,card_image_of_injective _ (N.distinct v)]
  simp

lemma second {Z : Finset (Edge k)} (sub : Z ⊆ D) (h : Leafless Z)
    (v i) (m : N.arm v i ∈ Z) : ∃ j ≠ i, N.arm v j ∈ Z := by
  obtain ⟨e,he,n⟩ := h.turn m (mem_filter.mp (N.atBranch v i)).2
  obtain ⟨a,b⟩ := mem_filter.mp he
  have l : e ∈ star D (N.branch v) := mem_filter.mpr ⟨sub a,b⟩
  rw [N.exactStar] at l
  obtain ⟨j,_,rfl⟩ := mem_image.mp l
  exact ⟨j,fun eq => n (congrArg (N.arm v) eq),a⟩

noncomputable def reps := univ.image fun e : Edge 3 => N.arm (.inl e.1) e.2

lemma cost {Z : Finset (Edge k)} (sub : Z ⊆ D) (ne : Z.Nonempty) (h : Leafless Z) :
    4 ≤ (N.reps ∩ Z).card := by
  obtain ⟨e,m⟩ := ne
  obtain ⟨i,j,p⟩ := N.cover e (sub m)
  have a := (p.follow sub h).mp m
  obtain ⟨l,nl,b⟩ := N.second sub h _ _ a
  obtain ⟨u,nu,c⟩ := N.second sub h _ _ (((N.path i j).follow sub h).mp a)
  have d := ((N.path u j).follow sub h).mpr c
  obtain ⟨w,nw,f⟩ := N.second sub h _ _ d
  let Q : Finset (Edge 3) := {(i,j),(i,l),(u,j),(u,w)}
  have four : Q.card = 4 := by
    simp [Q,nl.symm,nu.symm,nw.symm]
  rw [← four]
  apply card_le_card_of_injOn _ _ N.rows.injOn
  intro z mz
  refine mem_inter.mpr ⟨mem_image_of_mem _ (mem_univ z),?_⟩
  simp only [Q,mem_coe,mem_insert,mem_singleton] at mz
  rcases mz with rfl|rfl|rfl|rfl
  · exact a
  · exact b
  · exact d
  · exact f

theorem obstruction (hk : 2 ≤ k) (hg : Elementary g) (sub : Subcubic g)
    (incl : D ⊆ edges g) (N : Nine D) : ¬ Planar g := by
  intro hp
  have large := N.size
  have ne : D.Nonempty := card_pos.mp (by omega)
  have sel : N.reps ⊆ D := by
    intro e m
    obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp m
    exact (mem_filter.mp (N.atBranch (.inl i) j)).1
  have le := girth_bound hk hg sub hp incl ne (by omega) sel 4 (fun _ => N.cost)
  have nine : N.reps.card = 9 := by
    rw [reps,card_image_of_injective _ N.rows]
    simp [Edge]
  omega

end Nine

lemma suberase (sub : Subcubic g) (e : Edge k) : Subcubic (erase g e) := by
  constructor
  · intro x
    exact le_trans (card_le_card fun _ m => mem_filter.mpr
      ⟨mem_univ _,(mem_filter.mp m).2.1⟩) (sub.1 x)
  intro y
  exact le_trans (card_le_card fun _ m => mem_filter.mpr
    ⟨mem_univ _,(mem_filter.mp m).2.1⟩) (sub.2 y)

/-- A planarizing deletion must meet every ordinary K₃,₃ subdivision.
This uses no parity or perfect-matching condition on the nine paths. -/
lemma hits (hk : 2 ≤ k) (sub : Subcubic g) {e : Edge k}
    (el : Elementary (erase g e)) (pl : Planar (erase g e))
    {D : Finset (Edge k)} (incl : D ⊆ edges g) (N : Nine D) : e ∈ D := by
  by_contra no
  have d := suberase sub e
  apply N.obstruction hk el d _ pl
  intro u m
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (incl m)).2,fun eq => no (eq ▸ m)⟩

/-- If no cut separates just e from a given set of edges, e lies in
a bridgeless subset. Remove the other edges with singleton cuts, using
symmetric difference to keep e inseparable. -/
lemma circuit_or_cut (D : Finset (Edge k)) (e : Edge k) (he : e ∈ D) :
    (∃ C ⊆ D, e ∈ C ∧ Bridgeless C) ∨
    ∃ X Y, crosses X Y e ∧ ∀ f ∈ D, crosses X Y f → f = e := by
  by_cases h : Bridgeless D
  · exact .inl ⟨D,Subset.rfl,he,h⟩
  unfold Bridgeless at h
  push Not at h
  obtain ⟨U,V,t,m,c,only⟩ := h
  by_cases eq : t = e
  · subst t
    exact .inr ⟨U,V,c,fun f a b => by_contra fun ne => only f a ne b⟩
  rcases circuit_or_cut (D.erase t) e (mem_erase.mpr ⟨(Ne.symm eq),he⟩) with
    ⟨C,s,a,b⟩|⟨X,Y,x,u⟩
  · exact .inl ⟨C,s.trans (erase_subset ..),a,b⟩
  right
  by_cases y : crosses X Y t
  · let diff := fun A B : Finset (Fin k) => univ.filter fun i => ¬ (i ∈ A ↔ i ∈ B)
    have flip (f : Edge k) : crosses (diff X U) (diff Y V) f ↔
        ¬ (crosses X Y f ↔ crosses U V f) := by
      simp only [crosses,diff,mem_filter,mem_univ,true_and]
      by_cases a : f.1 ∈ X <;> by_cases b : f.1 ∈ U <;>
        by_cases d : f.2 ∈ Y <;> simp [a,b,d]
    refine ⟨diff X U,diff Y V,(flip e).mpr (fun z => only e he (Ne.symm eq) (z.mp x)),?_⟩
    intro f a b
    by_cases q : f = t
    · subst f
      exact False.elim ((flip t).mp b (iff_of_true y c))
    exact u f (mem_erase.mpr ⟨q,a⟩) (by_contra fun z =>
      (flip f).mp b (iff_of_false z (only f a q)))
  refine ⟨X,Y,x,?_⟩
  intro f a b
  exact u f (mem_erase.mpr ⟨fun q => y (q ▸ b),a⟩) b
termination_by D.card
decreasing_by exact card_lt_card (erase_ssubset m)

lemma isolating_cut
    (nm : ∀ D : Finset (Edge k), (∀ e ∈ D, g e.1 e.2) → Bridgeless D →
      D.Nonempty → ∃ e ∈ D, ∃ f ∈ D, e ≠ f ∧ Good g e ∧ Good g f)
    (e : Edge k) (he : g e.1 e.2) :
    ∃ X Y, crosses X Y e ∧ ∀ f ∈ edges g, f ≠ e → crosses X Y f → Good g f := by
  let D := (edges g).filter fun f => f = e ∨ ¬ Good g f
  have m : e ∈ D := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,he⟩,.inl rfl⟩
  rcases circuit_or_cut D e m with ⟨C,s,a,b⟩|⟨X,Y,x,u⟩
  · obtain ⟨i,hi,j,hj,ne,gi,gj⟩ := nm C
      (fun _ w => (mem_filter.mp (mem_filter.mp (s w)).1).2) b ⟨e,a⟩
    have same (f) (h : f ∈ C) (g' : Good g f) : f = e :=
      (mem_filter.mp (s h)).2.resolve_right (not_not.mpr g')
    exact False.elim (ne ((same i hi gi).trans (same j hj gj).symm))
  refine ⟨X,Y,x,?_⟩
  intro f a n c
  by_contra no
  exact n (u f (mem_filter.mpr ⟨a,.inr no⟩) c)

/-- Every edge in the minimal graph lies in a cut whose *other*
edges have degree-three ends and occur in every K₃,₃ subdivision. -/
def EssentialCuts (r : Fin n → Fin n → Prop) :=
  ∀ e : Edge n, r e.1 e.2 → ∃ X Y, crosses X Y e ∧
    ∀ f ∈ edges r, f ≠ e → crosses X Y f → Good r f ∧
      ∀ D ⊆ edges r, Nine D → f ∈ D

lemma Minimal.essential (h : Minimal g r) (d : Subcubic r) : EssentialCuts r := by
  intro e he
  obtain ⟨X,Y,a,b⟩ := isolating_cut (fun _ => h.noMagic h.noCut) e he
  refine ⟨X,Y,a,?_⟩
  intro f m n c
  have l := b f m n c
  exact ⟨l,fun _ incl N => hits h.candidate.1 d l.2.2.2 l.1 incl N⟩


/-- Grow a tree from one end of the distinguished edge, avoiding the
edge until both ends have been reached. Closing the tree gives an
edge set with at least as many edges as vertices. -/
lemma close_tree {C : Finset (Edge k)} {e : Edge k} (he : e ∈ C)
    (free : Bridgeless C) (X Y : Finset (Fin k)) (D : Finset (Edge k))
    (start : e.1 ∈ X) (skip : e ∉ D) (inC : D ⊆ C)
    (inX : D.image Prod.fst ⊆ X) (inY : D.image Prod.snd ⊆ Y)
    (size : D.card + 1 = X.card + Y.card)
    (tree : ∀ Z ⊆ D, Leafless Z → ¬ Z.Nonempty) :
    ∃ B ⊆ C, B.Nonempty ∧ vertices B ≤ B.card ∧
      ∀ Z ⊆ B, Leafless Z → Z.Nonempty → e ∈ Z := by
  by_cases stop : e.2 ∈ Y
  · refine ⟨insert e D,insert_subset he inC,insert_nonempty ..,?_,?_⟩
    · rw [vertices,card_insert_of_notMem skip,image_insert,image_insert,size]
      exact Nat.add_le_add (card_le_card (insert_subset start inX))
        (card_le_card (insert_subset stop inY))
    intro Z sub h ne
    by_contra no
    exact tree Z (fun _ m => (mem_insert.mp (sub m)).resolve_left fun eq => no (eq ▸ m)) h ne
  obtain ⟨f,hf,nf,c⟩ := free X Y e he (fun t => stop (t.mp start))
  have new : f ∉ D := fun m => c (iff_of_true (inX (mem_image_of_mem _ m))
    (inY (mem_image_of_mem _ m)))
  have inc : (insert f.1 X).card + (insert f.2 Y).card = X.card + Y.card + 1 := by
    by_cases a : f.1 ∈ X
    · have b : f.2 ∉ Y := fun b => c (iff_of_true a b)
      rw [insert_eq_of_mem a,card_insert_of_notMem b]; omega
    have b : f.2 ∈ Y := by_contra fun b => c (iff_of_false a b)
    rw [insert_eq_of_mem b,card_insert_of_notMem a]; omega
  refine close_tree he free (insert f.1 X) (insert f.2 Y) (insert f D)
    (mem_insert_of_mem start) (by simp [Ne.symm nf,skip]) (insert_subset hf inC)
    (by rw [image_insert]; exact insert_subset_insert _ inX)
    (by rw [image_insert]; exact insert_subset_insert _ inY)
    (by rw [inc,card_insert_of_notMem new,size]) ?_
  intro Z sub h
  apply tree Z _ h
  intro u m
  rcases mem_insert.mp (sub m) with rfl|t
  · obtain ⟨⟨v,hv,nv,ev⟩,w,hw,nw,ew⟩ := h u m
    exact False.elim (c (iff_of_true
      (inX (mem_image.mpr ⟨v,(mem_insert.mp (sub hv)).resolve_left nv,ev⟩))
      (inY (mem_image.mpr ⟨w,(mem_insert.mp (sub hw)).resolve_left nw,ew⟩))))
  exact t
termination_by C.card - D.card
decreasing_by
  have l := card_le_card (insert_subset hf inC)
  rw [card_insert_of_notMem new] at l ⊢
  omega

namespace Labels
variable (A : Labels g m)

/-- Every edge of a bridgeless subgraph belongs to a nonempty
boundary between two classes of faces entirely inside that subgraph. -/
lemma inside (hk : 2 ≤ k) (hg : Elementary g) (sub : Subcubic g)
    {C : Finset (Edge k)} (inc : C ⊆ edges g) (free : Bridgeless C)
    {e : Edge k} (he : e ∈ C) :
    ∃ p a, e ∈ A.marks p a ∧ A.marks p a ⊆ C := by
  obtain ⟨B,hB,ne,big,through⟩ := close_tree he free {e.1} ∅ ∅ (by simp) (by simp)
    (empty_subset _) (by simp) (by simp) (by simp) (by simp)
  obtain ⟨p,b,u⟩ := A.restrict hk hg sub B ne (hB.trans inc)
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (univ.image p).card by omega)
  exact ⟨p,a,through _ (u a) (A.leafless sub p a) (A.visible hg sub p a ha (by omega)),
    (u a).trans hB⟩

lemma pairCut (hk : 2 ≤ k) (hg : Elementary g) (sub : Subcubic g)
    {e f : Edge k} (he : e ∈ edges g) (ne : e ≠ f) (same : A.S e = A.S f) :
    ∃ X Y, crosses X Y e ∧ ∀ t ∈ edges g, crosses X Y t → t = e ∨ t = f := by
  rcases circuit_or_cut ((edges g).erase f) e (mem_erase.mpr ⟨ne,he⟩) with
    ⟨C,s,a,b⟩|⟨X,Y,c,u⟩
  · obtain ⟨p,i,m,h⟩ := A.inside hk hg sub (s.trans (erase_subset ..)) b a
    have mark := (mem_filter.mp m).2
    rw [same] at mark
    obtain ⟨j,hj,_⟩ := mark.1
    exact False.elim (notMem_erase _ _ (s (h (mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,A.edge hj⟩,mark⟩))))
  exact ⟨X,Y,c,fun t m z => or_iff_not_imp_right.mpr fun n => u t (mem_erase.mpr ⟨n,m⟩) z⟩
end Labels

/-- If a matching crosses a cut once, every matching crosses that cut. -/
lemma cross_forced (X Y : Finset (Fin k)) (σ τ : Perm (Fin k)) (x : Fin k)
    (hit : crosses X Y (x,σ x)) (only : ∀ i, i ≠ x → ¬ crosses X Y (i,σ i)) :
    ∃ i, crosses X Y (i,τ i) := by
  by_contra! h
  have image : X.image τ = Y := by
    ext j
    obtain ⟨i,rfl⟩ := τ.surjective j
    simpa [τ.injective.eq_iff] using (not_not.mp (h i) : i ∈ X ↔ τ i ∈ Y)
  have eq : (X.image σ).card = Y.card := by
    rw [← image,card_image_of_injective _ σ.injective,card_image_of_injective _ τ.injective]
  have iff (i) (n : i ≠ x) : σ i ∈ X.image σ ↔ σ i ∈ Y := by
    simpa [σ.injective.eq_iff] using (not_not.mp (only i n) : i ∈ X ↔ σ i ∈ Y)
  have same : X.image σ = Y := by
    by_cases a : σ x ∈ Y
    · apply eq_of_subset_of_card_le _ eq.ge
      intro j hj
      obtain ⟨i,rfl⟩ := σ.surjective j
      exact if n : i = x then n.symm ▸ a else (iff i n).mp hj
    symm
    apply eq_of_subset_of_card_le _ eq.le
    intro j hj
    obtain ⟨i,rfl⟩ := σ.surjective j
    exact (iff i (fun e => a (e ▸ hj))).mpr hj
  apply hit
  change x ∈ X ↔ σ x ∈ Y
  rw [← same]
  simp [σ.injective.eq_iff]

namespace Labels
variable (A : Labels g m)

lemma separate (hk : 2 ≤ k) (hg : Elementary g) (sub : Subcubic g)
    {e f t : Edge k} (he : e ∈ edges g) (ht : t ∈ edges g)
    (ef : e ≠ f) (te : t ≠ e) (tf : t ≠ f)
    (share : (e.1 = f.1 ∧ e.1 = t.1) ∨ (e.2 = f.2 ∧ e.2 = t.2)) :
    A.S e ≠ A.S f := by
  intro eq
  obtain ⟨X,Y,c,u⟩ := A.pairCut hk hg sub he ef eq
  obtain ⟨σ,a,b⟩ := hg.through (mem_filter.mp he).2
  obtain ⟨τ,d,l⟩ := hg.through (mem_filter.mp ht).2
  have unique (π : Perm (Fin k)) (i j) (s : i = j ∨ π i = π j) : i = j :=
    s.elim id (fun z => π.injective z)
  have only (i) (n : i ≠ e.1) (z : crosses X Y (i,σ i)) : False := by
    rcases u _ (mem_filter.mpr ⟨mem_univ _,a i⟩) z with s|s
    · exact n (congrArg Prod.fst s)
    apply n
    apply unique σ
    rcases share with ⟨p,_⟩|⟨p,_⟩
    · exact .inl ((congrArg Prod.fst s).trans p.symm)
    exact .inr ((congrArg Prod.snd s).trans (b.trans p).symm)
  obtain ⟨i,z⟩ := cross_forced X Y σ τ e.1 (by rw [b]; exact c) only
  have r := u _ (mem_filter.mpr ⟨mem_univ _,d i⟩) z
  have h : i = t.1 := by
    apply unique τ
    rcases share with ⟨p,q⟩|⟨p,q⟩
    · left
      rcases r with s|s
      · exact (congrArg Prod.fst s).trans q
      exact (congrArg Prod.fst s).trans (p.symm.trans q)
    right
    rw [l]
    rcases r with s|s
    · exact (congrArg Prod.snd s).trans q
    exact (congrArg Prod.snd s).trans (p.symm.trans q)
  rw [h,l] at r
  exact r.elim te tf
end Labels

/-- At a vertex, deleting one face label leaves a connected set of
labels. To see this, a color constant on each pair avoiding the deleted
label must agree at all remaining labels. -/
lemma trace_star (U : Fin k → Finset (Fin m)) (r : Fin k → Prop)
    (d : (univ.filter r).card ≤ 3)
    (size : ∀ x, (U x).card = if r x then 2 else 0)
    (twice : ∀ x i, i ∈ U x → ∃ y ≠ x, i ∈ U y)
    (i : Fin m) (P : Fin m → Prop)
    (agree : ∀ x, i ∉ U x → ∀ j ∈ U x, ∀ l ∈ U x, P j → P l)
    {x y j l} (a : j ∈ U x) (b : l ∈ U y) (nj : j ≠ i) (nl : l ≠ i)
    (yes : P j) : P l := by
  by_contra no
  have pos (w t) (h : t ∈ U w) : r w := by
    by_contra bad
    have := card_pos.mpr ⟨t,h⟩
    rw [size,if_neg bad] at this
    omega
  have apart (w) (h : j ∈ U w) (t : l ∈ U w) : False := by
    have hi : i ∈ U w := by_contra fun n => no (agree w n j h l t yes)
    have ne : j ≠ l := fun e => no (e ▸ yes)
    have le := card_le_card (show ({j,l,i} : Finset _) ⊆ U w by exact insert_subset h (insert_subset t (singleton_subset_iff.mpr hi)))
    rw [size,if_pos (pos _ _ h)] at le
    simp [ne,nj,nl] at le
  obtain ⟨u,ux,hu⟩ := twice x j a
  obtain ⟨v,vy,hv⟩ := twice y l b
  have bound : ({x,u} ∪ {y,v} : Finset _) ⊆ univ.filter r := by
    apply union_subset <;> simp only [insert_subset_iff,singleton_subset_iff,mem_filter,mem_univ,true_and]
    · exact ⟨pos _ _ a,pos _ _ hu⟩
    exact ⟨pos _ _ b,pos _ _ hv⟩
  have dis : Disjoint ({x,u} : Finset _) {y,v} := by
    apply disjoint_left.mpr
    intro w hw mw
    apply apart w
    · simp only [mem_insert,mem_singleton] at hw
      rcases hw with rfl|rfl <;> assumption
    simp only [mem_insert,mem_singleton] at mw
    rcases mw with rfl|rfl <;> assumption
  have le := (card_le_card bound).trans d
  rw [card_union_of_disjoint dis] at le
  simp [Ne.symm ux,Ne.symm vy] at le

namespace Labels
variable (A : Labels g m)

lemma other {e} (h : e ∈ edges g) (i : Fin m) : ∃ j ∈ A.S e, j ≠ i := by
  obtain ⟨j,l,n,eq⟩ := card_eq_two.mp ((A.size e.1 e.2).trans (if_pos (mem_filter.mp h).2))
  rw [eq]
  by_cases a : j = i
  · exact ⟨l,by simp,fun z => n (a.trans z.symm)⟩
  exact ⟨j,by simp,a⟩

lemma propagate (hg : Elementary g) (sub : Subcubic g) (i : Fin m)
    (P : Fin m → Prop)
    (agree : ∀ e, i ∉ A.S e → ∀ j ∈ A.S e, ∀ l ∈ A.S e, P j → P l)
    {j l} (nj : j ≠ i) (nl : l ≠ i) (yes : P j) : P l := by
  let seen := fun e => ∃ a ∈ A.S e, a ≠ i ∧ P a
  let X := univ.filter fun x => ∃ y, seen (x,y)
  let Y := univ.filter fun y => ∃ x, seen (x,y)
  have row (x y) (hx : x ∈ X) (a) (m : a ∈ A.S (x,y)) (n : a ≠ i) : P a := by
    obtain ⟨z,b,hb,nb,pb⟩ := (mem_filter.mp hx).2
    exact trace_star (fun u => A.S (x,u)) _ (sub.1 x) (A.size x) (A.row x) i P
      (fun u => agree (x,u)) hb m nb n pb
  have closed (x y) (h : g x y) : x ∈ X ↔ y ∈ Y := by
    obtain ⟨a,m,n⟩ := A.other (e := (x,y)) (mem_filter.mpr ⟨mem_univ _,h⟩) i
    refine ⟨fun hx => mem_filter.mpr ⟨mem_univ _,x,a,m,n,row x y hx a m n⟩,?_⟩
    intro hy
    obtain ⟨z,b,hb,nb,pb⟩ := (mem_filter.mp hy).2
    exact mem_filter.mpr ⟨mem_univ _,y,a,m,n,trace_star (fun u => A.S (u,y)) _
      (sub.2 y) (fun u => A.size u y) (fun u => A.col u y) i P (fun u => agree (u,y))
      hb m nb n pb⟩
  obtain ⟨⟨x,y⟩,m⟩ := A.all j
  have full := spans hg X Y ⟨x,mem_filter.mpr ⟨mem_univ _,y,j,m,nj,yes⟩⟩ closed
  obtain ⟨⟨u,v⟩,t⟩ := A.all l
  exact row u v (full ▸ mem_univ _) l t nl

/-- No proper part of the boundary of one face contains a circuit.
A dual cut inside that boundary cannot separate two other labels. -/
lemma minimal (hk : 2 ≤ k) (hg : Elementary g) (sub : Subcubic g)
    (i : Fin m) (C : Finset (Edge k)) (ne : C.Nonempty) (free : Bridgeless C)
    (inside : ∀ e ∈ C, i ∈ A.S e) : ∀ e, i ∈ A.S e → e ∈ C := by
  obtain ⟨e,he⟩ := ne
  have inc : C ⊆ edges g := fun t h => mem_filter.mpr ⟨mem_univ _,A.edge (inside t h)⟩
  obtain ⟨p,a,h,s⟩ := A.inside hk hg sub inc free he
  have agree (t) (n : i ∉ A.S t) (j) (hj : j ∈ A.S t) (l) (hl : l ∈ A.S t)
      (yes : p j = a) : p l = a := by
    by_contra no
    exact n (inside t (s (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,A.edge hj⟩,
      ⟨j,hj,yes⟩,l,hl,no⟩)))
  obtain ⟨⟨j,hj,yes⟩,l,hl,no⟩ := (mem_filter.mp h).2
  have prop : ∀ {u v}, u ≠ i → v ≠ i → p u = a → p v = a := A.propagate hg sub i (fun b => p b = a) agree
  intro t ht
  have eg : t ∈ edges g := mem_filter.mpr ⟨mem_univ _,A.edge ht⟩
  obtain ⟨b,hb,n⟩ := A.other eg i
  apply s
  refine mem_filter.mpr ⟨eg,?_⟩
  by_cases q : p i = a
  · exact ⟨⟨i,ht,q⟩,b,hb,fun y => no (prop n (fun eq => no (eq.symm ▸ q)) y)⟩
  exact ⟨⟨b,hb,prop (fun eq => q (eq ▸ yes)) n yes⟩,i,ht,q⟩
end Labels

/-- Every cut crosses a circuit evenly. Minimality through just one
edge suffices. For every other edge there is a cut picking out exactly
that pair. Toggle such cuts until only the chosen edge can remain. -/
lemma circuit_parity {D : Finset (Edge k)} {e : Edge k} (m : e ∈ D)
    (b : Bridgeless D) (small : ∀ C ⊆ D, e ∈ C → Bridgeless C → D ⊆ C)
    (X Y : Finset (Fin k)) : (D.filter (crosses X Y)).card % 2 = 0 := by
  by_cases z : ((D.filter (crosses X Y)).erase e).Nonempty
  · obtain ⟨f,hf⟩ := z
    obtain ⟨n,h⟩ := mem_erase.mp hf
    obtain ⟨mf,cf⟩ := mem_filter.mp h
    rcases circuit_or_cut (D.erase f) e (mem_erase.mpr ⟨Ne.symm n,m⟩) with
      ⟨C,s,a,c⟩|⟨U,V,hit,only⟩
    · exact False.elim (notMem_erase _ _ (s (small C (s.trans (erase_subset ..)) a c mf)))
    have hitf : crosses U V f := by
      obtain ⟨t,mt,nt,ct⟩ := b U V e m hit
      have eq : t = f := by_contra fun no => nt (only t (mem_erase.mpr ⟨no,mt⟩) ct)
      exact eq ▸ ct
    let diff := fun A B : Finset (Fin k) => univ.filter fun i => ¬ (i ∈ A ↔ i ∈ B)
    let X' := diff X U
    let Y' := diff Y V
    have flip (t : Edge k) : crosses X' Y' t ↔ ¬ (crosses X Y t ↔ crosses U V t) := by
      simp only [X',Y',crosses,diff,mem_filter,mem_univ,true_and]
      by_cases a : t.1 ∈ X <;> by_cases b : t.1 ∈ U <;>
        by_cases d : t.2 ∈ Y <;> simp [a,b,d]
    have erased : (D.filter (crosses X' Y')).erase e =
        ((D.filter (crosses X Y)).erase e).erase f := by
      ext t
      simp only [mem_erase,mem_filter,flip]
      by_cases q : t = f
      · subst t; simp [cf,hitf]
      by_cases a : t = e
      · simp [a]
      by_cases mt : t ∈ D
      · have u : ¬ crosses U V t := fun w => a (only _ (mem_erase.mpr ⟨q,mt⟩) w)
        simp [a,q,mt,u]
      simp [mt]
    have ih := circuit_parity m b small X' Y'
    have l := card_erase_add_one hf
    rw [← erased] at l
    by_cases ce : crosses X Y e
    · have me := card_erase_add_one (mem_filter.mpr ⟨m,ce⟩)
      have out : e ∉ D.filter (crosses X' Y') :=
        fun t => (flip e).mp (mem_filter.mp t).2 (iff_of_true ce hit)
      rw [erase_eq_of_notMem out] at l
      omega
    have out : e ∉ D.filter (crosses X Y) := fun t => ce (mem_filter.mp t).2
    have me := card_erase_add_one (mem_filter.mpr ⟨m,(flip e).mpr (fun t => ce (t.mpr hit))⟩)
    rw [erase_eq_of_notMem out] at l
    omega
  have empty : D.filter (crosses X Y) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro t ht
    obtain ⟨mt,ct⟩ := mem_filter.mp ht
    have eq : t = e := by_contra fun n => z ⟨t,mem_erase.mpr ⟨n,ht⟩⟩
    subst t
    obtain ⟨f,mf,n,c⟩ := b X Y e mt ct
    exact z ⟨f,mem_erase.mpr ⟨n,mem_filter.mpr ⟨mf,c⟩⟩⟩
  simp [empty]
termination_by ((D.filter (crosses X Y)).erase e).card
decreasing_by
  rw [erased]
  exact card_lt_card (erase_ssubset hf)

def Circuit (F : Finset (Edge k)) :=
  SoundFace F ∧ ∀ C ⊆ F, C.Nonempty → Bridgeless C → F ⊆ C

lemma Circuit.connected {F : Finset (Edge k)} (h : Circuit F)
    {e : Edge k} (x : e.1 ∈ F.image Prod.fst) (y : e.2 ∈ F.image Prod.snd)
    (X Y : Finset (Fin k)) (c : crosses X Y e) :
    ∃ t ∈ F, crosses X Y t := by
  by_contra! no
  have same (t) (m : t ∈ F) : t.1 ∈ X ↔ t.2 ∈ Y := not_not.mp (no t m)
  let P := fun i => i ∈ X ↔ e.1 ∈ X
  let Q := fun j => j ∈ Y ↔ e.1 ∈ X
  let C := F.filter fun t => P t.1
  obtain ⟨u,mu,eu⟩ := mem_image.mp x
  obtain ⟨v,mv,ev⟩ := mem_image.mp y
  have ne : C.Nonempty := ⟨u,mem_filter.mpr ⟨mu,by simp [P,eu]⟩⟩
  have free : Bridgeless C := by
    intro A B t mt a
    obtain ⟨m,p⟩ := mem_filter.mp mt
    have cut (f) (mf : f ∈ F) :
        crosses (A.filter P) (B.filter Q) f ↔ P f.1 ∧ crosses A B f := by
      have eq : Q f.2 ↔ P f.1 := by simp only [Q,P,same f mf]
      simp only [crosses,mem_filter,eq]
      by_cases l : P f.1 <;> simp [l]
    obtain ⟨f,mf,nf,b⟩ := h.1.2 _ _ t m ((cut t m).mpr ⟨p,a⟩)
    obtain ⟨q,r⟩ := (cut f mf).mp b
    exact ⟨f,mem_filter.mpr ⟨mf,q⟩,nf,r⟩
  have q := (mem_filter.mp (h.2 C (filter_subset ..) ne free mv)).2
  apply c
  rw [← ev,← same v mv]
  exact Iff.symm q

/-- Adding a chord splits a circuit. Minimize the circuit through
the chord. Its symmetric difference with the old circuit has no
singleton cut by parity. -/
lemma Circuit.split {F : Finset (Edge k)} (h : Circuit F)
    {e : Edge k} (new : e ∉ F) (x : e.1 ∈ F.image Prod.fst) (y : e.2 ∈ F.image Prod.snd) :
    ∃ A ⊆ F, SoundFace (insert e A) ∧ SoundFace (insert e (F \ A)) := by
  let D := insert e F
  have existsC : ∃ C ⊆ D, e ∈ C ∧ Bridgeless C := by
    rcases circuit_or_cut D e (mem_insert_self ..) with p|⟨X,Y,c,only⟩
    · exact p
    obtain ⟨t,m,b⟩ := h.connected x y X Y c
    exact False.elim (new ((only _ (mem_insert_of_mem m) b) ▸ m))
  let S := D.powerset.filter fun C => e ∈ C ∧ Bridgeless C
  obtain ⟨C,s,a,b⟩ := existsC
  obtain ⟨B,mb,minimal⟩ := exists_min_image S card
    ⟨C,mem_filter.mpr ⟨mem_powerset.mpr s,a,b⟩⟩
  obtain ⟨sb,me,free⟩ := mem_filter.mp mb
  have inc := mem_powerset.mp sb
  have small (T) (sub : T ⊆ B) (m : e ∈ T) (br : Bridgeless T) : B ⊆ T :=
    (eq_of_subset_of_card_le sub (minimal T
      (mem_filter.mpr ⟨mem_powerset.mpr (sub.trans inc),m,br⟩))).ge
  let A := B.erase e
  have inside : A ⊆ F := fun t mt =>
    (mem_insert.mp (inc (mem_erase.mp mt).2)).resolve_left (mem_erase.mp mt).1
  have eq : insert e A = B := insert_erase me
  refine ⟨A,inside,by rw [eq]; exact ⟨⟨e,me⟩,free⟩,insert_nonempty ..,?_⟩
  intro X Y t m ct
  by_contra! no
  let p := crosses X Y
  obtain ⟨f,mf⟩ := h.1.1
  have fpar := circuit_parity mf h.1.2 (fun Z z u => h.2 Z z ⟨f,u⟩) X Y
  have bpar := circuit_parity me free small X Y
  have one : (insert e (F \ A)).filter p = {t} := by
    ext u
    exact ⟨fun hu => mem_singleton.mpr (by_contra fun n =>
      no u (mem_filter.mp hu).1 n (mem_filter.mp hu).2),
      fun hu => (mem_singleton.mp hu).symm ▸ mem_filter.mpr ⟨m,ct⟩⟩
  have parts : ((F \ A).filter p).card + (A.filter p).card = (F.filter p).card := by
    have r : (F \ A).filter p = F.filter p \ A.filter p := by ext; simp; tauto
    rw [r,card_sdiff_add_card_eq_card (filter_subset_filter _ inside)]
  have len := congrArg card one
  change (B.filter p).card % 2 = 0 at bpar
  change (F.filter p).card % 2 = 0 at fpar
  rw [← eq,filter_insert] at bpar
  rw [filter_insert,card_singleton] at len
  have na : e ∉ A.filter p := fun a => new (inside (mem_filter.mp a).1)
  have nf : e ∉ (F \ A).filter p := fun a => new (mem_sdiff.mp (mem_filter.mp a).1).1
  by_cases ce : p e
  · rw [if_pos ce,card_insert_of_notMem na] at bpar
    rw [if_pos ce,card_insert_of_notMem nf] at len
    omega
  rw [if_neg ce] at bpar len
  omega

lemma Cover.insert_edge {L : Boundaries k} {E : Finset (Edge k)}
    {v : ℕ} (h : Cover E v L) {F} (m : F ∈ L) (c : Circuit F)
    {e : Edge k} (new : e ∉ E) (x : e.1 ∈ F.image Prod.fst) (y : e.2 ∈ F.image Prod.snd) :
    ∃ M, Cover (insert e E) v M := by
  obtain ⟨A,sub,a,b⟩ := c.split (fun u => new (h.subset m u)) x y
  obtain ⟨N,rfl⟩ := Multiset.exists_cons_of_mem m
  refine ⟨insert e A ::ₘ insert e (F \ A) ::ₘ N,?_,?_,?_⟩
  · intro B mb
    simp only [Multiset.mem_cons] at mb
    rcases mb with rfl|rfl|u
    · exact a
    · exact b
    exact h.sound _ (Multiset.mem_cons.mpr (.inr u))
  · intro t
    have cnt := h.count t
    rw [Multiset.countP_cons] at cnt
    rw [Multiset.countP_cons,Multiset.countP_cons]
    by_cases q : t = e
    · subst t
      simp [new] at cnt
      simp [cnt]
    simp only [mem_insert,q,false_or,mem_sdiff]
    by_cases ma : t ∈ A
    · simp [ma,sub ma] at cnt ⊢
      exact cnt
    simp [ma] at cnt ⊢
    exact cnt
  have eu := h.euler
  rw [Multiset.card_cons] at eu
  rw [Multiset.card_cons,Multiset.card_cons,card_insert_of_notMem new]
  omega

lemma Cover.circuit (hk : 2 ≤ k) (hg : Elementary g) (sub : Subcubic g)
    {L : Boundaries k} (h : Cover (edges g) (2*k) L) {F} (m : F ∈ L) :
    Circuit F := by
  obtain ⟨A,eq⟩ := h.index
  have l : F ∈ L.toList := by simpa using m
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp l
  refine ⟨h.sound _ m,?_⟩
  intro C inc ne free e he
  exact A.minimal hk hg sub i C ne free (fun t mt => (eq t i).mpr (inc mt)) e
    ((eq e i).mpr he)

/-- Planar data for a single edge deletion. In the minimal nonplanar
graph the two ends of the deleted edge cannot share a face. -/
structure Drawing (g : Fin k → Fin k → Prop) (e : Edge k) (m : ℕ)
    extends Labels (erase g e) m where
  circuits : ∀ i, Circuit ((edges (erase g e)).filter fun t => i ∈ S t)
  apart : ∀ y x i, i ∈ S (e.1,y) → i ∉ S (x,e.2)

theorem drawing (hk : 2 ≤ k) (sub : Subcubic g) (np : ¬ Planar g) {e : Edge k}
    (he : g e.1 e.2) (hg : Elementary (erase g e)) (pl : Planar (erase g e)) : ∃ m, Nonempty (Drawing g e m) := by
  obtain ⟨L,h⟩ := pl
  obtain ⟨A,eq⟩ := h.index
  have face (i) : L.toList.get i ∈ L := by
    simpa only [Multiset.mem_toList] using List.get_mem L.toList i
  have cir (i) := h.circuit hk hg (suberase sub e) (face i)
  refine ⟨_,⟨{ toLabels := A, circuits := ?_, apart := ?_ }⟩⟩
  · intro i
    have s : ((edges (erase g e)).filter fun t => i ∈ A.S t) = L.toList.get i := by
      ext t
      rw [mem_filter,eq]
      exact and_iff_right_of_imp fun w => h.subset (face i) w
    rw [s]
    exact cir i
  intro y x i a b
  have new : e ∉ edges (erase g e) := fun w => (mem_filter.mp w).2.2 rfl
  obtain ⟨M,u⟩ := h.insert_edge (face i) (cir i) new
    (mem_image.mpr ⟨(e.1,y),(eq _ i).mp a,rfl⟩) (mem_image.mpr ⟨(x,e.2),(eq _ i).mp b,rfl⟩)
  have same : insert e (edges (erase g e)) = edges g := by
    ext t
    by_cases q : t = e
    · subst t; simp [edges,he]
    simp [edges,erase,q]
  rw [same] at u
  exact np ⟨M,u⟩

/-- On the boundary of a face exactly two edges meet at each
incident vertex. Three would force two identical label pairs. -/
lemma corner_pair (U : Fin k → Finset (Fin m)) (r : Fin k → Prop)
    (d : (univ.filter r).card ≤ 3)
    (size : ∀ x, (U x).card = if r x then 2 else 0)
    (twice : ∀ x i, i ∈ U x → ∃ y ≠ x, i ∈ U y)
    (distinct : ∀ x y z, r x → r z → x ≠ y → z ≠ x → z ≠ y → U x ≠ U y)
    {i x} (h : i ∈ U x) : ∃ y ≠ x, ∀ z, i ∈ U z ↔ z = x ∨ z = y := by
  have pos (w t) (a : t ∈ U w) : r w := by
    by_contra bad
    have := card_pos.mpr ⟨t,a⟩
    rw [size,if_neg bad] at this
    omega
  have pair (w a b) (n : a ≠ b) (u : a ∈ U w) (v : b ∈ U w) : U w = {a,b} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset u (singleton_subset_iff.mpr v))
    rw [size,if_pos (pos w a u)]
    simp [n]
  obtain ⟨y,ny,hy⟩ := twice _ _ h
  refine ⟨y,ny,fun z => ⟨?_,?_⟩⟩
  · intro hz
    by_contra! ne
    have dx := pos _ _ h
    have dy := pos _ _ hy
    have dz := pos _ _ hz
    obtain ⟨j,hj,nj⟩ : ∃ j ∈ U x, j ≠ i := by
      by_contra! no
      have b := card_le_card (show U x ⊆ {i} from fun t a => mem_singleton.mpr (no t a))
      rw [size,if_pos dx,card_singleton] at b
      omega
    obtain ⟨t,nt,ht⟩ := twice x j hj
    have b : univ.filter r ⊆ {x,y,z} := by
      apply le_of_eq
      symm
      apply eq_of_subset_of_card_le
      · simp only [insert_subset_iff,singleton_subset_iff,mem_filter,mem_univ,true_and]
        exact ⟨dx,dy,dz⟩
      simpa [Ne.symm ny,Ne.symm ne.1,Ne.symm ne.2] using d
    have q := b (mem_filter.mpr ⟨mem_univ _,pos _ _ ht⟩)
    simp only [mem_insert,mem_singleton,nt,false_or] at q
    rcases q with rfl|rfl
    · exact distinct x t z dx dz (Ne.symm nt) ne.1 ne.2
        ((pair x j i nj hj h).trans (pair t j i nj ht hy).symm)
    exact distinct x t y dx dy (Ne.symm nt) ny (Ne.symm ne.2)
      ((pair x j i nj hj h).trans (pair t j i nj ht hz).symm)
  rintro (rfl|rfl) <;> assumption

namespace Labels
variable (A : Labels g m)

lemma corner (hk : 2 ≤ k) (hg : Elementary g) (sub : Subcubic g)
    {i x y} (h : i ∈ A.S (x,y)) :
    (∃ v ≠ y, ∀ z, i ∈ A.S (x,z) ↔ z = y ∨ z = v) ∧
    (∃ u ≠ x, ∀ z, i ∈ A.S (z,y) ↔ z = x ∨ z = u) := by
  constructor
  · apply corner_pair (fun j => A.S (x,j)) _ (sub.1 x) (A.size x) (A.row x) _ h
    intro a b c ha hc n p q
    exact A.separate hk hg sub (e := (x,a)) (f := (x,b)) (t := (x,c))
      (mem_filter.mpr ⟨mem_univ _,ha⟩) (mem_filter.mpr ⟨mem_univ _,hc⟩)
      (fun s => n (congrArg Prod.snd s)) (fun s => p (congrArg Prod.snd s))
      (fun s => q (congrArg Prod.snd s)) (.inl ⟨rfl,rfl⟩)
  apply corner_pair (fun j => A.S (j,y)) _ (sub.2 y) (fun j => A.size j y)
    (fun j => A.col j y) _ h
  intro a b c ha hc n p q
  exact A.separate hk hg sub (e := (a,y)) (f := (b,y)) (t := (c,y))
    (mem_filter.mpr ⟨mem_univ _,ha⟩) (mem_filter.mpr ⟨mem_univ _,hc⟩)
    (fun s => n (congrArg Prod.fst s)) (fun s => p (congrArg Prod.fst s))
    (fun s => q (congrArg Prod.fst s)) (.inr ⟨rfl,rfl⟩)
end Labels

/-- Equal pairs on independent edges of the deletion give a cut
with exactly three edges in the minimal nonplanar graph. -/
lemma Drawing.triad {e : Edge k} (A : Drawing g e m) (hk : 2 ≤ k)
    (hg : Elementary (erase g e)) (sub : Subcubic g) (cut : NoPairCut g)
    {a b : Edge k} (ha : a ∈ edges (erase g e)) (hb : b ∈ edges (erase g e))
    (x : a.1 ≠ b.1) (y : a.2 ≠ b.2) (same : A.S a = A.S b) :
    ∃ X Y, ∀ t ∈ edges g, crosses X Y t ↔ t = a ∨ t = b ∨ t = e := by
  obtain ⟨X,Y,c,u⟩ := A.toLabels.pairCut hk hg (suberase sub e) ha
    (fun s => x (congrArg Prod.fst s)) same
  obtain ⟨i,m⟩ := card_pos.mp (show 0 < (A.S a).card by
    rw [A.size,if_pos (mem_filter.mp ha).2]; decide)
  have F := (A.circuits i).1.2
  obtain ⟨t,h,n,d⟩ := F X Y a (mem_filter.mpr ⟨ha,m⟩) c
  have eq : t = b := (u t (mem_filter.mp h).1 d).resolve_left n
  subst t
  have only (p) (w : g p.1 p.2) (ne : p ≠ e) (z : crosses X Y p) :=
    u p (mem_filter.mpr ⟨mem_univ _,w,ne⟩) z
  obtain ⟨p,w,na,nb,z⟩ := cut X Y a b (mem_filter.mp ha).2.1 (mem_filter.mp hb).2.1 x y c d
  have pe : p = e := by_contra fun no => (only p w no z).elim na nb
  subst p
  refine ⟨X,Y,fun f mf => ⟨fun l => ?_,?_⟩⟩
  · by_cases q : f = e
    · exact .inr (.inr q)
    exact (only f (mem_filter.mp mf).2 q l).imp_right Or.inl
  rintro (rfl|rfl|rfl) <;> assumption

lemma all_bridgeless (hk : 2 ≤ k) (hg : Elementary g) : Bridgeless (edges g) := by
  intro X Y e m c
  by_contra! no
  obtain ⟨σ,a,b⟩ := hg.through (mem_filter.mp m).2
  obtain ⟨y,my,z,mz,ny⟩ := one_lt_card.mp (degrees hk hg e.1 e.2).1
  obtain ⟨w,hw,nw⟩ : ∃ w, g e.1 w ∧ w ≠ e.2 := by
    by_cases q : y = e.2
    · exact ⟨z,(mem_filter.mp mz).2,fun h => ny (q.trans h.symm)⟩
    exact ⟨y,(mem_filter.mp my).2,q⟩
  obtain ⟨τ,d,l⟩ := hg.through hw
  have only (i) (n : i ≠ e.1) := no (i,σ i) (mem_filter.mpr ⟨mem_univ _,a i⟩)
    (fun s => n (congrArg Prod.fst s))
  obtain ⟨i,z'⟩ := cross_forced X Y σ τ e.1 (by rw [b]; exact c) only
  apply no (i,τ i) (mem_filter.mpr ⟨mem_univ _,d i⟩) _ z'
  intro eq
  have u : i = e.1 := congrArg Prod.fst eq
  subst i
  exact nw (l.symm.trans (congrArg Prod.snd eq))

/-- There are at least two possible choices for the deleted edge. -/
lemma Minimal.choices (h : Minimal g r) :
    ∃ e ∈ edges r, ∃ f ∈ edges r, e ≠ f ∧ Good r e ∧ Good r f := by
  obtain ⟨hk,hg,_⟩ := h.candidate
  let x : Fin n := ⟨0,by omega⟩
  obtain ⟨y,m⟩ := card_pos.mp (show 0 < (univ.filter (r x)).card by
    have := (degrees hk hg x x).1
    omega)
  exact h.noMagic h.noCut (fun _ a => (mem_filter.mp a).2) (all_bridgeless hk hg)
    ⟨(x,y),mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2⟩⟩

lemma Minimal.drawings (h : Minimal g r) (d : Subcubic r) :
    ∀ e ∈ edges r, Good r e → ∃ m, Nonempty (Drawing r e m) := by
  intro e he good
  exact drawing h.candidate.1 d h.candidate.2.2.1 (mem_filter.mp he).2 good.2.2.2 good.1


section Frames

/- Faces around the row of a deleted edge. The two faces there have
a common path, with one or two edges on either side of that row. -/

lemma row_pair {e : Edge k} (hk : 2 ≤ k) (hg : Elementary (erase g e))
    (sub : Subcubic g) (he : g e.1 e.2) :
    ∃ a b, a ≠ b ∧ ∀ y, erase g e e.1 y ↔ y = a ∨ y = b := by
  obtain ⟨a,ha,b,hb,n⟩ := one_lt_card.mp (degrees hk hg e.1 e.2).1
  have eq : univ.filter (erase g e e.1) = {a,b} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset ha (singleton_subset_iff.mpr hb))
    have aux : univ.filter (erase g e e.1) = (univ.filter (g e.1)).erase e.2 := by
      ext t
      cases e; simp [erase,and_comm]
    rw [aux,card_erase_of_mem (mem_filter.mpr ⟨mem_univ _,he⟩)]
    have := sub.1 e.1
    simp [n]
    omega
  exact ⟨a,b,n,fun y => by simpa using (show y ∈ univ.filter (erase g e e.1) ↔
    y ∈ ({a,b} : Finset (Fin k)) from by rw [eq])⟩

namespace Drawing
variable {e : Edge k} (A : Drawing g e m) {a b : Fin k}

lemma row_eq (pair : ∀ y, erase g e e.1 y ↔ y = a ∨ y = b) :
    A.S (e.1,a) = A.S (e.1,b) := by
  ext i
  constructor
  · intro h
    obtain ⟨z,nz,hz⟩ := A.row _ _ _ h
    rwa [((pair z).mp (A.toLabels.edge hz)).resolve_left nz] at hz
  intro h
  obtain ⟨z,nz,hz⟩ := A.row _ _ _ h
  rwa [((pair z).mp (A.toLabels.edge hz)).resolve_right nz] at hz

/-- Toggling the deleted row in the cut replaces the two edges
through it by the other surviving edge there. -/
lemma near_row (hk : 2 ≤ k) (hg : Elementary (erase g e)) (sub : Subcubic g)
    (cut : NoPairCut g) (n : a ≠ b) (pair : ∀ y, erase g e e.1 y ↔ y = a ∨ y = b)
    {f} (hf : f ∈ edges (erase g e)) (same : A.S (e.1,a) = A.S f) :
    f.2 = a ∨ f.2 = b := by
  by_contra! bad
  have ha := (pair a).mpr (.inl rfl)
  have hb := (pair b).mpr (.inr rfl)
  have off : f.1 ≠ e.1 := by
    intro eq
    have h : erase g e f.1 f.2 := (mem_filter.mp hf).2
    rw [eq] at h
    exact ((pair _).mp h).elim bad.1 bad.2
  obtain ⟨X,Y,h⟩ := A.triad hk hg sub cut (a := (e.1,a))
    (mem_filter.mpr ⟨mem_univ _,ha⟩) hf (Ne.symm off) (Ne.symm bad.1) same
  let U := univ.filter fun i => ¬ (i ∈ X ↔ i = e.1)
  have flip (t : Edge k) : crosses U Y t ↔ ¬ (crosses X Y t ↔ t.1 = e.1) := by
    simp only [crosses,U,mem_filter,mem_univ,true_and]
    by_cases p : t.1 ∈ X <;> by_cases q : t.2 ∈ Y <;> simp [p,q]
  have cb : crosses U Y (e.1,b) := by
    apply (flip _).mpr
    intro z
    rcases (h _ (mem_filter.mpr ⟨mem_univ _,hb.1⟩)).mp (z.mpr rfl) with u|u|u
    · exact n (congrArg Prod.snd u.symm)
    · exact off (show f.1 = (e.1,b).1 from congrArg Prod.fst u.symm)
    exact hb.2 u
  have cf := (flip f).mpr (fun z => off (z.mp ((h _ (mem_filter.mpr
    ⟨mem_univ _,(mem_filter.mp hf).2.1⟩)).mpr (.inr (.inl rfl)))))
  obtain ⟨t,mt,p,q,c⟩ := cut U Y (e.1,b) f hb.1 (mem_filter.mp hf).2.1
    (Ne.symm off) (Ne.symm bad.2) cb cf
  apply (flip _).mp c
  rw [h _ (mem_filter.mpr ⟨mem_univ _,mt⟩)]
  constructor
  · rintro (rfl|w|rfl)
    · rfl
    · contradiction
    rfl
  intro eq
  by_cases w : t = e
  · exact .inr (.inr w)
  have row : erase g e e.1 t.2 := by rw [← eq]; exact ⟨mt,w⟩
  exact .inl (Prod.ext eq (((pair _).mp row).resolve_right fun u => p (Prod.ext eq u)))

end Drawing

noncomputable def supportV (D : Finset (Edge k)) : Finset (Vertex k) :=
  (D.image Prod.fst).image Sum.inl ∪ (D.image Prod.snd).image Sum.inr

noncomputable def tips (D : Finset (Edge k)) :=
  univ.filter fun v => (star D v).card = 1

def Thin (D : Finset (Edge k)) := ∀ v, (star D v).card ≤ 2

variable {C D F G : Finset (Edge k)}

lemma mem_supportV {v : Vertex k} : v ∈ supportV D ↔ (star D v).Nonempty := by
  cases v <;> simp [supportV,star,ends,Finset.Nonempty,mem_image]

lemma star_sub (h : C ⊆ D) (v) : star C v ⊆ star D v := filter_subset_filter _ h

lemma Thin.sub (h : Thin D) (s : C ⊆ D) : Thin C :=
  fun v => (card_le_card (star_sub s v)).trans (h v)

/-- Counting incident edges counts internal vertices twice and ends once. -/
lemma Thin.count (d : Thin D) : (tips D).card + 2*D.card = 2*vertices D := by
  have eq : (supportV D).card = vertices D := by
    unfold supportV vertices
    rw [card_union_of_disjoint,card_image_of_injective _ Sum.inl_injective,
      card_image_of_injective _ Sum.inr_injective]
    exact disjoint_left.mpr fun _ a b => by
      obtain ⟨_,_,rfl⟩ := mem_image.mp a
      obtain ⟨_,_,eq⟩ := mem_image.mp b
      cases eq
  have inc (e) (m : e ∈ D) : ends e ⊆ supportV D :=
    fun _ h => mem_supportV.mpr ⟨e,mem_filter.mpr ⟨m,h⟩⟩
  have total : (∑ v ∈ supportV D, (star D v).card) = D.card * 2 := by
    simp only [star,card_filter]
    rw [sum_comm]
    have edge (e) (he : e ∈ D) : (∑ v ∈ supportV D, if v ∈ ends e then 1 else 0 : ℕ) = 2 := by
      have l : ((supportV D).filter fun v => v ∈ ends e) = ends e := by
        ext; simp; exact fun a => inc e he a
      rw [← card_filter,l]
      simp [ends]
    rw [sum_congr rfl edge,sum_const,smul_eq_mul]
  have count : (∑ v ∈ supportV D,
      ((if (star D v).card = 1 then 1 else 0 : ℕ) + (star D v).card)) =
      ∑ _v ∈ supportV D, (2 : ℕ) := by
    apply sum_congr rfl
    intro v hv
    have := card_pos.mpr (mem_supportV.mp hv)
    have := d v
    split <;> omega
  have same : ((supportV D).filter fun v => (star D v).card = 1) = tips D := by
    ext v
    simp only [tips,mem_filter,mem_univ,true_and,mem_supportV,← card_pos]
    exact and_iff_right_of_imp fun h => by omega
  rw [sum_add_distrib,← card_filter,same,total,sum_const,smul_eq_mul,eq] at count
  omega

lemma Thin.ends_of_part (d : Thin F) (circ : Circuit F)
    (s : C ⊆ F) (ne : C.Nonempty) (proper : ¬ F ⊆ C) : 2 ≤ (tips C).card := by
  have pos : (tips C).Nonempty := by
    by_contra no
    have full (v) (m : (star C v).Nonempty) : star C v = star F v := by
      apply eq_of_subset_of_card_le (star_sub s v)
      have u := card_pos.mpr m
      have l := d v
      have q : (star C v).card ≠ 1 := fun a => no ⟨v,mem_filter.mpr ⟨mem_univ _,a⟩⟩
      omega
    have free : Bridgeless C := by
      intro X Y e me ce
      let U := C.image Prod.fst
      let V := C.image Prod.snd
      have loc (f) (mf : f ∈ F) :
          crosses (X ∩ U) (Y ∩ V) f ↔ f ∈ C ∧ crosses X Y f := by
        by_cases h : f ∈ C
        · have u : f.1 ∈ U := mem_image_of_mem _ h
          have v : f.2 ∈ V := mem_image_of_mem _ h
          simp [crosses,h,u,v]
        have absent (v) (hv : v ∈ ends f) : v ∉ supportV C := fun p =>
          h (mem_filter.mp ((full v (mem_supportV.mp p)).symm ▸
            (show f ∈ star F v from mem_filter.mpr ⟨mf,hv⟩) : f ∈ star C v)).1
        have a : f.1 ∉ U := fun p => absent (.inl f.1) (by simp [ends])
          (mem_union_left _ (mem_image_of_mem _ p))
        have b : f.2 ∉ V := fun p => absent (.inr f.2) (by simp [ends])
          (mem_union_right _ (mem_image_of_mem _ p))
        simp [crosses,h,a,b]
      obtain ⟨f,m,n,c⟩ := circ.1.2 _ _ e (s me) ((loc e (s me)).mpr ⟨me,ce⟩)
      exact ⟨f,((loc f m).mp c).1,n,((loc f m).mp c).2⟩
    exact proper (circ.2 _ s ne free)
  have := card_pos.mpr pos
  have := (d.sub s).count
  omega

lemma SoundFace.free (h : SoundFace D) : Leafless D := by
  rintro ⟨x,y⟩ a
  obtain ⟨z,n,b⟩ := h.turn a
  obtain ⟨w,l,c⟩ := h.bend a
  exact ⟨⟨(x,z),b,fun e => n (congrArg Prod.snd e),rfl⟩,
    (w,y),c,fun e => l (congrArg Prod.fst e),rfl⟩

lemma Thin.two (d : Thin F) (h : SoundFace F) {v} (m : (star F v).Nonempty) :
    (star F v).card = 2 := by
  obtain ⟨e,a⟩ := m
  obtain ⟨f,b,n⟩ := h.free.turn (mem_filter.mp a).1 (mem_filter.mp a).2
  exact le_antisymm (d v) (one_lt_card.mpr ⟨f,b,e,a,n⟩)

lemma Thin.complement (d : Thin F) (h : SoundFace F) (s : C ⊆ F) :
    tips (F \ C) = tips C := by
  ext v
  have l : star (F \ C) v = star F v \ star C v := by
    ext t
    by_cases q : v ∈ ends t <;> simp [star,q]
  simp only [tips,mem_filter,mem_univ,true_and,l]
  have n := card_sdiff_add_card_eq_card (star_sub s v)
  by_cases m : (star F v).Nonempty
  · have := d.two h m
    omega
  have z := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp m)
  omega

lemma chain_of_forest (thin : Thin C)
    (forest : ∀ H ⊆ C, H.Nonempty → 2 ≤ (tips H).card)
    (bound : (tips C).card ≤ 2)
    (ambient : ∀ v, (star C v).card = 2 → star D v = star C v)
    {e f} (he : e ∈ C) (hf : f ∈ C) : Linked D e f := by
  by_contra no
  let L := C.filter (Linked D e)
  let R := C \ L
  have le : e ∈ L := mem_filter.mpr ⟨he,.refl _⟩
  have rf : f ∈ R := mem_sdiff.mpr ⟨hf,fun t => no (mem_filter.mp t).2⟩
  have ls : L ⊆ C := filter_subset ..
  have rs : R ⊆ C := sdiff_subset
  have ll := forest L ls ⟨e,le⟩
  have rr := forest R rs ⟨f,rf⟩
  have sep (v) (l : (star L v).Nonempty) (r : (star R v).Nonempty) : False := by
    obtain ⟨a,ma⟩ := l
    obtain ⟨b,mb⟩ := r
    have q := (mem_filter.mp ma).1
    have t := (mem_filter.mp mb).1
    have n : a ≠ b := fun eq => (mem_sdiff.mp t).2 (eq ▸ q)
    have eq : star C v = {a,b} := by
      symm
      apply eq_of_subset_of_card_le (insert_subset (star_sub ls v ma)
        (singleton_subset_iff.mpr (star_sub rs v mb)))
      simpa [n] using thin v
    have step := Linked.step v (mem_filter.mp q).2
      ((ambient v (by simp [eq,n])).trans eq)
    exact (mem_sdiff.mp t).2 (mem_filter.mpr ⟨rs t,step⟩)
  have total (v) : star C v = star L v ∪ star R v := by
    ext t
    by_cases q : t ∈ L
    · simp [star,q,ls q]
    simp [star,R,q]
  have both : tips L ∪ tips R ⊆ tips C := by
    intro v hv
    simp only [mem_union,tips,mem_filter,mem_univ,true_and] at hv ⊢
    rw [total]
    rcases hv with a|b
    · have empty := not_nonempty_iff_eq_empty.mp (sep v (card_pos.mp (by omega)))
      simpa [empty]
    have empty := not_nonempty_iff_eq_empty.mp (fun p => sep v p (card_pos.mp (by omega)))
    simpa [empty]
  have dis : Disjoint (tips L) (tips R) := by
    apply disjoint_left.mpr
    intro v a b
    simp only [tips,mem_filter,mem_univ,true_and] at a b
    exact sep v (card_pos.mp (by omega)) (card_pos.mp (by omega))
  have h := card_le_card both
  rw [card_union_of_disjoint dis] at h
  omega

/-- Any part of a circuit with only two ends is one path.
The ambient edges may enter that path only at its ends. -/
lemma Thin.chain (d : Thin F) (circ : Circuit F) (s : C ⊆ F)
    (proper : ¬ F ⊆ C) (bound : (tips C).card ≤ 2)
    (ambient : ∀ v, (star C v).card = 2 → star D v = star C v)
    {e f} (he : e ∈ C) (hf : f ∈ C) : Linked D e f := by
  exact chain_of_forest (d.sub s) (fun _ l m => d.ends_of_part circ (l.trans s) m
    (fun u => proper (u.trans l))) bound ambient he hf

lemma star_union (F G : Finset (Edge k)) (v) :
    star (F ∪ G) v = star F v ∪ star G v := by simp [star,filter_union]

lemma Thin.arc (d : Thin F) (circ : Circuit F) (g : SoundFace G)
    (deg : ∀ v, (star (F ∪ G) v).card ≤ 3) (meet : (F ∩ G).Nonempty)
    (small : (tips (F ∩ G)).card ≤ 2) {e f}
    (he : e ∈ F \ G) (hf : f ∈ F \ G) : Linked (F ∪ G) e f := by
  have proper : ¬ F ⊆ F \ G := by
    obtain ⟨t,h⟩ := meet
    exact fun z => (mem_sdiff.mp (z (mem_inter.mp h).1)).2 (mem_inter.mp h).2
  have tips_eq : tips (F \ G) = tips (F ∩ G) := by
    rw [← d.complement circ.1 (inter_subset_left (s₁ := F) (s₂ := G))]
    congr 1
    ext t
    by_cases h : t ∈ F <;> simp [h]
  apply d.chain circ sdiff_subset proper (tips_eq.symm ▸ small) _ he hf
  intro v size
  have eq := eq_of_subset_of_card_le (star_sub (show F \ G ⊆ F from sdiff_subset) v)
    ((d v).trans size.ge)
  rw [star_union,← eq]
  by_cases w : (star G v).Nonempty
  · obtain ⟨a,ha⟩ := w
    obtain ⟨b,hb,n⟩ := g.free.turn (mem_filter.mp ha).1 (mem_filter.mp ha).2
    have big := one_lt_card.mpr ⟨b,hb,a,ha,n⟩
    have dis : Disjoint (star (F \ G) v) (star G v) :=
      disjoint_left.mpr fun _ x y => (mem_sdiff.mp (mem_filter.mp x).1).2 (mem_filter.mp y).1
    have bnd := deg v
    rw [star_union,← eq,card_union_of_disjoint dis] at bnd
    omega
  simp [not_nonempty_iff_eq_empty.mp w]

/-- Two circuits meeting in a path. The three parts are chains
between the same two tips. -/
structure Theta (F G : Finset (Edge k)) : Prop where
  left : Circuit F
  right : Circuit G
  thinL : Thin F
  thinR : Thin G
  deg : ∀ v, (star (F ∪ G) v).card ≤ 3
  meet : (F ∩ G).Nonempty
  diff : (F \ G).Nonempty
  bound : (tips (F ∩ G)).card ≤ 2

namespace Theta
variable (T : Theta F G)

lemma flip (T : Theta F G) : Theta G F := by
  refine ⟨T.right,T.left,T.thinR,T.thinL,by rw [union_comm]; exact T.deg,
    by rw [inter_comm]; exact T.meet,?_,by rw [inter_comm]; exact T.bound⟩
  obtain ⟨t,h⟩ := T.diff
  by_contra n
  have sub : G ⊆ F := fun u hu => by_contra fun a => n ⟨u,mem_sdiff.mpr ⟨hu,a⟩⟩
  exact (mem_sdiff.mp h).2 (T.left.2 _ sub T.right.1.1 T.right.1.2 (mem_sdiff.mp h).1)

include T
lemma tip_count : (tips (F ∩ G)).card = 2 := by
  obtain ⟨t,h⟩ := T.diff
  exact le_antisymm T.bound (T.thinL.ends_of_part T.left inter_subset_left T.meet
    (fun s => (mem_sdiff.mp h).2 (mem_inter.mp (s (mem_sdiff.mp h).1)).2))

lemma common {e f} (he : e ∈ F ∩ G) (hf : f ∈ F ∩ G) :
    Linked (F ∪ G) e f := by
  obtain ⟨t,h⟩ := T.diff
  apply T.thinL.chain T.left inter_subset_left
    (fun s => (mem_sdiff.mp h).2 (mem_inter.mp (s (mem_sdiff.mp h).1)).2) T.bound _ he hf
  intro v size
  have a := eq_of_subset_of_card_le (star_sub (show F ∩ G ⊆ F from inter_subset_left) v)
    ((T.thinL v).trans size.ge)
  have b := eq_of_subset_of_card_le (star_sub (show F ∩ G ⊆ G from inter_subset_right) v)
    ((T.thinR v).trans size.ge)
  rw [star_union,← a,← b,union_idempotent]

lemma arc {e f} (he : e ∈ F \ G) (hf : f ∈ F \ G) : Linked (F ∪ G) e f :=
  T.thinL.arc T.left T.right.1 T.deg T.meet T.bound he hf

lemma either (sub : C ⊆ (F \ G) ∪ (G \ F)) (free : SoundFace C)
    {e} (me : e ∈ C) (le : e ∈ F \ G) : (F \ G) ∪ (G \ F) ⊆ C := by
  have inc : C ⊆ F ∪ G := sub.trans (union_subset_union sdiff_subset sdiff_subset)
  have all : F \ G ⊆ C := fun t h => (Linked.follow inc free.free (T.arc le h)).mp me
  have other : ∃ t ∈ C, t ∈ G \ F := by
    by_contra! no
    have l : C ⊆ F := fun t h => (mem_sdiff.mp ((mem_union.mp (sub h)).resolve_right (no t h))).1
    have full := T.left.2 _ l free.1 free.2
    obtain ⟨t,h⟩ := T.meet
    have m := full (mem_inter.mp h).1
    exact (mem_sdiff.mp ((mem_union.mp (sub m)).resolve_right (no t m))).2 (mem_inter.mp h).2
  obtain ⟨t,h,w⟩ := other
  rw [union_comm] at inc
  exact union_subset all (fun _ u => (Linked.follow inc free.free (T.flip.arc w u)).mp h)
end Theta

lemma Circuit.even (h : Circuit F) (X Y : Finset (Fin k)) :
    (F.filter (crosses X Y)).card % 2 = 0 := by
  obtain ⟨t,m⟩ := h.1.1
  exact circuit_parity m h.1.2 (fun C s a => h.2 C s ⟨t,a⟩) X Y

lemma Circuit.xor_free (h : Circuit F) (q : Circuit G) :
    Bridgeless ((F \ G) ∪ (G \ F)) := by
  intro X Y t mt c
  by_contra! no
  have single : ((F \ G) ∪ (G \ F)).filter (crosses X Y) = {t} := by
    ext u
    rw [mem_filter,mem_singleton]
    exact ⟨fun ⟨a,b⟩ => by_contra fun n => no _ a n b,by rintro rfl; exact ⟨mt,c⟩⟩
  let A := F.filter (crosses X Y)
  let B := G.filter (crosses X Y)
  have eq : (A \ B) ∪ (B \ A) = {t} := by
    rw [← single]
    ext u
    by_cases z : crosses X Y u <;> simp [A,B,z]
  have dis : Disjoint (A \ B) (B \ A) := disjoint_left.mpr fun _ a b =>
    (mem_sdiff.mp a).2 (mem_sdiff.mp b).1
  have l := congrArg Finset.card eq
  rw [card_union_of_disjoint dis,card_singleton] at l
  have a : A.card % 2 = 0 := h.even X Y
  have b : B.card % 2 = 0 := q.even X Y
  have u := card_sdiff_add_card_inter A B
  have w := card_sdiff_add_card_inter B A
  rw [inter_comm] at w
  omega

lemma Theta.rim (T : Theta F G) : Circuit ((F \ G) ∪ (G \ F)) := by
  refine ⟨⟨T.diff.mono subset_union_left,T.left.xor_free T.right⟩,?_⟩
  intro C sub ne free
  obtain ⟨e,he⟩ := ne
  rcases mem_union.mp (sub he) with a|b
  · exact T.either sub ⟨⟨e,he⟩,free⟩ he a
  rw [union_comm] at sub ⊢
  exact T.flip.either sub ⟨⟨e,he⟩,free⟩ he b

lemma Subcubic.star_bound (sub : Subcubic g) (s : D ⊆ edges g) (v) :
    (star D v).card ≤ 3 := by
  cases v with
  | inl x =>
    have inc : star D (.inl x) ⊆ (univ.filter (g x)).image (fun y => (x,y)) := by
      rintro ⟨u,y⟩ m
      obtain ⟨h,b⟩ := mem_filter.mp m
      simp [ends] at b
      subst u
      exact mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (s h)).2⟩,rfl⟩
    exact (card_le_card inc).trans (card_image_le.trans (sub.1 x))
  | inr y =>
    have inc : star D (.inr y) ⊆ (univ.filter fun x => g x y).image (fun x => (x,y)) := by
      rintro ⟨x,u⟩ m
      obtain ⟨h,b⟩ := mem_filter.mp m
      simp [ends] at b
      subst u
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (s h)).2⟩,rfl⟩
    exact (card_le_card inc).trans (card_image_le.trans (sub.2 y))

lemma Circuit.thin (h : Circuit F) (d : ∀ v, (star F v).card ≤ 3) : Thin F := by
  intro v
  have parity : (star F v).card % 2 = 0 := by
    cases v with
    | inl x =>
      have u : star F (.inl x) = F.filter (crosses {x} ∅) := by
        ext t; simp [star,ends,crosses,eq_comm]
      rw [u]
      exact h.even _ _
    | inr y =>
      have u : star F (.inr y) = F.filter (crosses ∅ {y}) := by
        ext t; simp [star,ends,crosses,eq_comm]
      rw [u]
      exact h.even _ _
  have := d v
  omega

lemma Thin.short_common (d : Thin C) {x a b : Fin k} (n : a ≠ b)
    (ma : (x,a) ∈ C) (mb : (x,b) ∈ C)
    (near : ∀ t ∈ C, t.2 = a ∨ t.2 = b) : (tips C).card ≤ 2 := by
  have col : C.image Prod.snd ⊆ {a,b} := by
    intro y my
    obtain ⟨t,h,rfl⟩ := mem_image.mp my
    simpa only [mem_insert,mem_singleton] using near t h
  have cols := card_le_card col
  simp [n] at cols
  have row : C.image Prod.fst ⊆ (C.erase (x,a)).image Prod.fst := by
    intro y my
    obtain ⟨t,h,rfl⟩ := mem_image.mp my
    by_cases eq : t = (x,a)
    · subst t
      exact mem_image.mpr ⟨(x,b),mem_erase.mpr ⟨by simp [Ne.symm n],mb⟩,rfl⟩
    exact mem_image_of_mem _ (mem_erase.mpr ⟨eq,h⟩)
  have rows := (card_le_card row).trans card_image_le
  have := card_erase_add_one ma
  have v := d.count
  unfold vertices at v
  omega

namespace Drawing
variable {e : Edge k} (A : Drawing g e m)

noncomputable def face (i : Fin m) :=
  (edges (erase g e)).filter fun t => i ∈ A.S t

lemma face_mem {i t} : t ∈ A.face i ↔ i ∈ A.S t :=
  mem_filter.trans (and_iff_right_of_imp fun h =>
    mem_filter.mpr ⟨mem_univ _,A.toLabels.edge h⟩)

lemma exclusive (hk : 2 ≤ k) (hg : Elementary (erase g e)) (sub : Subcubic g)
    {i j : Fin m} (ij : i ≠ j) {a} (mi : i ∈ A.S (e.1,a)) :
    (A.face i \ A.face j).Nonempty := by
  by_contra empty
  have imp (t) (h : i ∈ A.S t) : j ∈ A.S t := by
    by_contra n
    exact empty ⟨t,mem_sdiff.mpr ⟨(A.face_mem).mpr h,fun p => n (A.face_mem.mp p)⟩⟩
  obtain ⟨z,mz⟩ := card_pos.mp (show 0 < (univ.filter (fun z => erase g e z e.2)).card by
    have := (degrees hk hg e.1 e.2).2
    omega)
  obtain ⟨l,ml,n⟩ := A.toLabels.other (e := (z,e.2))
    (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp mz).2⟩) j
  have eq : l = i := by
    apply A.toLabels.propagate hg (suberase sub e) j (fun u => u = i) _ ij n rfl
    rintro t absent u hu w _ rfl
    exact (absent (imp t hu)).elim
  exact A.apart a z i mi (eq ▸ ml)

lemma both_labels {i j a} (ij : i ≠ j) (lab : A.S (e.1,a) = {i,j}) {t}
    (h : t ∈ A.face i ∩ A.face j) : A.S (e.1,a) = A.S t := by
  obtain ⟨u,v⟩ := mem_inter.mp h
  rw [lab]
  apply eq_of_subset_of_card_le (insert_subset (A.face_mem.mp u)
    (singleton_subset_iff.mpr (A.face_mem.mp v)))
  rw [A.size,if_pos (A.toLabels.edge (A.face_mem.mp u))]
  simp [ij]

/-- The rim avoids both ends of the deleted edge. The column end
is outside the entire theta, and the row end lies on its common path. -/
theorem theta (hk : 2 ≤ k) (hg : Elementary (erase g e)) (sub : Subcubic g)
    (cut : NoPairCut g) (he : g e.1 e.2) :
    ∃ i j : Fin m, i ≠ j ∧ Theta (A.face i) (A.face j) ∧
      (∀ t ∈ edges (erase g e), t.1 = e.1 → t ∈ A.face i ∩ A.face j) ∧
      (∀ t ∈ A.face i ∪ A.face j, t.2 ≠ e.2) ∧
      (∀ t ∈ A.face i ∩ A.face j, erase g e e.1 t.2) := by
  obtain ⟨a,b,n,pair⟩ := row_pair hk hg sub he
  have ha := (pair a).mpr (.inl rfl)
  obtain ⟨i,j,ij,lab⟩ := card_eq_two.mp ((A.size e.1 a).trans (if_pos ha))
  have mi : i ∈ A.S (e.1,a) := by simp [lab]
  have mj : j ∈ A.S (e.1,a) := by simp [lab]
  have ma : (e.1,a) ∈ A.face i ∩ A.face j :=
    mem_inter.mpr ⟨A.face_mem.mpr mi,A.face_mem.mpr mj⟩
  have mb : (e.1,b) ∈ A.face i ∩ A.face j := by
    rw [mem_inter,A.face_mem,A.face_mem,← A.row_eq pair]
    exact ⟨mi,mj⟩
  have near (t) (h : t ∈ A.face i ∩ A.face j) := A.near_row hk hg sub cut n pair
    (mem_filter.mp (mem_inter.mp h).1).1 (A.both_labels ij lab h)
  have incl (l) : A.face l ⊆ edges (erase g e) := filter_subset ..
  have thin (l) := (A.circuits l).thin ((suberase sub e).star_bound (incl l))
  refine ⟨i,j,ij,⟨A.circuits i,A.circuits j,thin i,thin j,
    (suberase sub e).star_bound (union_subset (incl i) (incl j)),⟨_,ma⟩,
    A.exclusive hk hg sub ij mi,
    ((thin i).sub inter_subset_left).short_common n ma mb near⟩,?_,?_,
    fun t ht => (pair _).mpr (near t ht)⟩
  · rintro ⟨x,y⟩ h (eq : x = e.1)
    subst x
    rcases (pair y).mp (mem_filter.mp h).2 with rfl|rfl
    · exact ma
    exact mb
  rintro ⟨x,y⟩ h (eq : y = e.2)
  subst y
  rcases mem_union.mp h with u|u
  · exact A.apart a x i mi (A.face_mem.mp u)
  exact A.apart a x j mj (A.face_mem.mp u)
end Drawing

/-- Reach v from y without meeting the given edge set before v. -/
inductive Access (D U : Finset (Edge k)) (y : Vertex k) : Vertex k → Prop
  | start : Access D U y y
  | step {v w t} : Access D U y v → v ∉ supportV U → t ∈ D →
      v ∈ ends t → w ∈ ends t → Access D U y w

lemma support_union : supportV (F ∪ G) = supportV F ∪ supportV G := by
  ext v
  rw [mem_union,mem_supportV,mem_supportV,mem_supportV,star_union,union_nonempty]

lemma outside_unique (sub : Subcubic g) (s : D ⊆ edges g)
    (free : Leafless D) {v} (hv : v ∈ supportV D)
    {e f} (he : e ∈ star (edges g) v) (hf : f ∈ star (edges g) v)
    (a : e ∉ D) (b : f ∉ D) : e = f := by
  obtain ⟨t,m⟩ := mem_supportV.mp hv
  obtain ⟨u,n,ne⟩ := free.turn (mem_filter.mp m).1 (mem_filter.mp m).2
  have big := one_lt_card.mpr ⟨u,n,t,m,ne⟩
  by_contra diff
  have inc : {e,f} ∪ star D v ⊆ star (edges g) v :=
    union_subset (insert_subset he (singleton_subset_iff.mpr hf)) (star_sub s v)
  have dis : Disjoint {e,f} (star D v) := by
    apply disjoint_left.mpr
    intro x hx m
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact a (mem_filter.mp m).1
    exact b (mem_filter.mp m).1
  have l := (card_le_card inc).trans (sub.star_bound Subset.rfl v)
  rw [card_union_of_disjoint dis] at l
  simp [diff] at l
  omega

lemma component_cut {D : Finset (Edge k)} (hk : 2 ≤ k) (hg : Elementary g)
    {x y : Fin k} (inside : Sum.inl x ∈ supportV D) (outside : Sum.inr y ∉ supportV D) :
    ∃ X Y, (∃ t ∈ edges g, crosses X Y t) ∧
      ∀ t ∈ edges g, crosses X Y t →
        ∃ v ∈ supportV D, Access (edges g) D (.inr y) v ∧
          t ∈ star (edges g) v ∧ t ∉ D := by
  let W := fun v => Access (edges g) D (.inr y) v ∧ v ∉ supportV D
  let X := univ.filter fun i => W (.inl i)
  let Y := univ.filter fun j => W (.inr j)
  have base : y ∈ Y := mem_filter.mpr ⟨mem_univ _,.start,outside⟩
  have miss : x ∉ X := fun h => (mem_filter.mp h).2.2 inside
  have boundary : ∃ t ∈ edges g, crosses X Y t := by
    by_contra! no
    have eq (i j) (a : g i j) : i ∈ X ↔ j ∈ Y :=
      not_not.mp (no (i,j) (mem_filter.mpr ⟨mem_univ _,a⟩))
    obtain ⟨i,m⟩ := card_pos.mp (show 0 < (univ.filter (fun i => g i y)).card by
      have := (degrees hk hg x y).2
      omega)
    have all := spans hg X Y ⟨i,(eq i y (mem_filter.mp m).2).mpr base⟩ eq
    exact miss (all ▸ mem_univ _)
  have attach (t) (m : t ∈ edges g) (c : crosses X Y t) :
      ∃ v ∈ supportV D, Access (edges g) D (.inr y) v ∧
        t ∈ star (edges g) v ∧ t ∉ D := by
    by_cases a : t.1 ∈ X
    · have b : t.2 ∉ Y := fun h => c (iff_of_true a h)
      obtain ⟨p,u⟩ := (mem_filter.mp a).2
      have st : Access (edges g) D (.inr y) (.inr t.2) :=
        .step p u m (by simp [ends]) (by simp [ends])
      exact ⟨_,by_contra fun n => b (mem_filter.mpr ⟨mem_univ _,st,n⟩),st,
        mem_filter.mpr ⟨m,by simp [ends]⟩,fun h => u (mem_supportV.mpr
          ⟨t,mem_filter.mpr ⟨h,by simp [ends]⟩⟩)⟩
    have b : t.2 ∈ Y := by_contra fun n => c (iff_of_false a n)
    obtain ⟨p,u⟩ := (mem_filter.mp b).2
    have st : Access (edges g) D (.inr y) (.inl t.1) :=
      .step p u m (by simp [ends]) (by simp [ends])
    exact ⟨_,by_contra fun n => a (mem_filter.mpr ⟨mem_univ _,st,n⟩),st,
      mem_filter.mpr ⟨m,by simp [ends]⟩,fun h => u (mem_supportV.mpr
        ⟨t,mem_filter.mpr ⟨h,by simp [ends]⟩⟩)⟩
  exact ⟨X,Y,boundary,attach⟩

/-- The component of the outside column has at least two distinct
attachments. A unique boundary edge would be a bridge. -/
lemma outside_pair (hk : 2 ≤ k) (hg : Elementary g) (sub : Subcubic g)
    (s : D ⊆ edges g) (free : Leafless D) {x y : Fin k}
    (inside : Sum.inl x ∈ supportV D) (outside : Sum.inr y ∉ supportV D) :
    ∃ v w, v ≠ w ∧ v ∈ supportV D ∧ w ∈ supportV D ∧
      Access (edges g) D (.inr y) v ∧ Access (edges g) D (.inr y) w := by
  obtain ⟨X,Y,boundary,attach⟩ := component_cut hk hg inside outside
  obtain ⟨e,me,ce⟩ := boundary
  obtain ⟨f,mf,n,cf⟩ := all_bridgeless hk hg X Y e me ce
  obtain ⟨v,a,b,c,d⟩ := attach e me ce
  obtain ⟨w,h,i,j,l⟩ := attach f mf cf
  refine ⟨v,w,?_,a,h,b,i⟩
  rintro rfl
  exact n (outside_unique sub s free a j c l d)

lemma Access.last {y v} (p : Access D F y v) (off : y ∉ supportV F)
    (hit : v ∈ supportV F) : ∃ t ∈ star D v, t ∉ F := by
  cases p with
  | start => exact (off hit).elim
  | @step w u t _ out m a b =>
    exact ⟨t,mem_filter.mpr ⟨m,b⟩,fun h =>
      out (mem_supportV.mpr ⟨t,mem_filter.mpr ⟨h,a⟩⟩)⟩

lemma Leafless.union (a : Leafless F) (b : Leafless G) : Leafless (F ∪ G) := by
  intro t h
  rcases mem_union.mp h with l|r
  · obtain ⟨⟨u,m,n,p⟩,w,k,q,s⟩ := a t l
    exact ⟨⟨u,mem_union_left _ m,n,p⟩,w,mem_union_left _ k,q,s⟩
  obtain ⟨⟨u,m,n,p⟩,w,k,q,s⟩ := b t r
  exact ⟨⟨u,mem_union_right _ m,n,p⟩,w,mem_union_right _ k,q,s⟩

/-- A third edge at a vertex cannot enter both faces there. -/
lemma Drawing.landing {e : Edge k} (A : Drawing g e m)
    (hk : 2 ≤ k) (hg : Elementary (erase g e)) (sub : Subcubic g)
    {i j} (ij : i ≠ j) (T : Theta (A.face i) (A.face j))
    {v t} (ht : t ∈ star (edges (erase g e)) v) (out : t ∉ A.face i ∪ A.face j)
    (left : v ∈ supportV (A.face i)) (right : v ∈ supportV (A.face j)) : False := by
  let U := A.face i ∪ A.face j
  have incl : U ⊆ edges (erase g e) := union_subset (filter_subset ..) (filter_subset ..)
  have small : (star U v).card ≤ 2 := by
    have l := (card_le_card (insert_subset ht (star_sub incl v))).trans
      ((suberase sub e).star_bound Subset.rfl v)
    rw [card_insert_of_notMem (show t ∉ star U v from fun h => out (mem_filter.mp h).1)] at l
    omega
  have u := eq_of_subset_of_card_le (star_sub (show A.face i ⊆ U from subset_union_left) v)
    (small.trans (T.thinL.two T.left.1 (mem_supportV.mp left)).ge)
  have w := eq_of_subset_of_card_le (star_sub (show A.face j ⊆ U from subset_union_right) v)
    (small.trans (T.thinR.two T.right.1 (mem_supportV.mp right)).ge)
  have pair (x) (a : x ∈ star U v) : A.S x = {i,j} := by
    have l : i ∈ A.S x := A.face_mem.mp (mem_filter.mp (u.symm ▸ a : x ∈ star (A.face i) v)).1
    have r : j ∈ A.S x := A.face_mem.mp (mem_filter.mp (w.symm ▸ a : x ∈ star (A.face j) v)).1
    symm
    apply eq_of_subset_of_card_le (insert_subset l (singleton_subset_iff.mpr r))
    rw [A.size,if_pos (A.toLabels.edge l)]
    simp [ij]
  obtain ⟨f,mf⟩ := mem_supportV.mp left
  obtain ⟨b,mb,n⟩ := T.left.1.free.turn (mem_filter.mp mf).1 (mem_filter.mp mf).2
  rw [u] at mf mb
  have share : (b.1 = f.1 ∧ b.1 = t.1) ∨ (b.2 = f.2 ∧ b.2 = t.2) := by
    have a := (mem_filter.mp mb).2
    have c := (mem_filter.mp mf).2
    have d := (mem_filter.mp ht).2
    cases v <;> simp [ends] at a c d <;> simp [← a,← c,← d]
  exact A.toLabels.separate hk hg (suberase sub e) (incl (mem_filter.mp mb).1)
    (mem_filter.mp ht).1 n (fun eq => out (eq.symm ▸ (mem_filter.mp mb).1))
    (fun eq => out (eq.symm ▸ (mem_filter.mp mf).1)) share ((pair _ mb).trans (pair _ mf).symm)

def Lands (g : Fin k → Fin k → Prop) (e : Edge k)
    (F G : Finset (Edge k)) (v : Vertex k) :=
  v ∈ supportV F ∧ v ∉ supportV G ∧ Access (edges (erase g e)) (F ∪ G) (.inr e.2) v

structure Frame (g : Fin k → Fin k → Prop) (e : Edge k)
    (F G : Finset (Edge k)) : Prop extends Theta F G where
  incl : F ∪ G ⊆ edges (erase g e)
  center : ∀ t ∈ edges (erase g e), t.1 = e.1 → t ∈ F ∩ G
  outside : Sum.inr e.2 ∉ supportV (F ∪ G)
  short : ∀ t ∈ F ∩ G, erase g e e.1 t.2
  enter : ∃ v w, v ≠ w ∧ (Lands g e F G v ∨ Lands g e G F v) ∧
    (Lands g e F G w ∨ Lands g e G F w)

theorem Drawing.frame {e : Edge k} (A : Drawing g e m)
    (hk : 2 ≤ k) (hg : Elementary (erase g e)) (sub : Subcubic g)
    (cut : NoPairCut g) (he : g e.1 e.2) :
    ∃ i j : Fin m, i ≠ j ∧ Frame g e (A.face i) (A.face j) := by
  obtain ⟨i,j,n,T,c,o,s⟩ := A.theta hk hg sub cut he
  let U := A.face i ∪ A.face j
  have inc : U ⊆ edges (erase g e) := union_subset (filter_subset ..) (filter_subset ..)
  have off : Sum.inr e.2 ∉ supportV U := by
    intro h
    obtain ⟨t,m⟩ := mem_supportV.mp h
    have q := (mem_filter.mp m).2
    simp [ends] at q
    exact o t (mem_filter.mp m).1 q.symm
  refine ⟨i,j,n,T,inc,c,off,s,?_⟩
  have inside : Sum.inl e.1 ∈ supportV U := by
    obtain ⟨a,b,_,p⟩ := row_pair hk hg sub he
    have m := c (e.1,a) (mem_filter.mpr ⟨mem_univ _,(p a).mpr (.inl rfl)⟩) rfl
    exact mem_supportV.mpr ⟨(e.1,a),mem_filter.mpr
      ⟨mem_union_left _ (mem_inter.mp m).1,by simp [ends]⟩⟩
  have side (v) (m : v ∈ supportV U) (p : Access (edges (erase g e)) U (.inr e.2) v) :
      Lands g e (A.face i) (A.face j) v ∨ Lands g e (A.face j) (A.face i) v := by
    obtain ⟨t,h,out⟩ := p.last off m
    have sep := A.landing hk hg sub n T h out
    unfold U at m p
    rw [support_union,mem_union] at m
    rcases m with l|r
    · exact .inl ⟨l,sep l,p⟩
    rw [union_comm] at p
    exact .inr ⟨r,fun q => sep q r,p⟩
  obtain ⟨v,w,d,l,r,p,q⟩ := outside_pair hk hg (suberase sub e) inc
    (T.left.1.free.union T.right.1.free) inside off
  exact ⟨v,w,d,side _ l p,side _ r q⟩

theorem Minimal.frames (h : Minimal g r) (d : Subcubic r) :
    ∀ e ∈ edges r, Good r e →
      ∃ m, ∃ A : Drawing r e m, ∃ i j : Fin m, i ≠ j ∧ Frame r e (A.face i) (A.face j) := by
  intro e he good
  obtain ⟨m,⟨A⟩⟩ := h.drawings d e he good
  exact ⟨m,A,A.frame h.candidate.1 good.2.2.2 d h.noCut (mem_filter.mp he).2⟩

end Frames


section ThreeCuts
noncomputable def shore (E : Finset (Edge k)) (X Y : Finset (Fin k)) :=
  E.filter fun t => t.1 ∈ X ∧ t.2 ∈ Y

noncomputable def seam (E : Finset (Edge k)) (X Y : Finset (Fin k)) :=
  E.filter (crosses X Y)

lemma seam_flip (E : Finset (Edge k)) (X Y : Finset (Fin k)) :
    seam E Xᶜ Yᶜ = seam E X Y := by
  ext t
  by_cases h : t.1 ∈ X <;> simp [seam,crosses,h]

lemma shore_count (E : Finset (Edge k)) (X Y : Finset (Fin k)) :
    (shore E X Y).card + (shore E Xᶜ Yᶜ).card + (seam E X Y).card = E.card := by
  simp only [shore,seam,card_filter,← sum_add_distrib]
  conv => rhs; rw [card_eq_sum_ones]
  apply sum_congr rfl
  intro t _
  by_cases a : t.1 ∈ X <;> by_cases b : t.2 ∈ Y <;> simp [a,b,crosses]

namespace Drawing
variable {e : Edge k} (A : Drawing g e m)
  {X Y : Finset (Fin k)} {T : Finset (Edge k)}

noncomputable def passing (T : Finset (Edge k)) :=
  univ.filter fun i => (T ∩ A.face i).Nonempty

noncomputable def inner (X Y : Finset (Fin k)) :=
  univ.filter fun i => A.face i ⊆ shore (edges (erase g e)) X Y

lemma face_size (t : Edge k) (ht : t ∈ edges (erase g e)) :
    (univ.filter fun i => t ∈ A.face i).card = 2 := by
  have u : (univ.filter fun i => t ∈ A.face i) = A.S t := by ext; simp [A.face_mem]
  rw [u,A.size t.1 t.2,if_pos (mem_filter.mp ht).2]

lemma trace_size (cut : T = seam (edges (erase g e)) X Y) (three : T.card = 3)
    (i : Fin m) : (T ∩ A.face i).card = if i ∈ A.passing T then 2 else 0 := by
  have eq : T ∩ A.face i = (A.face i).filter (crosses X Y) := by
    ext t
    rw [cut,seam,mem_inter,mem_filter,mem_filter]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨(mem_filter.mp h.1).1,h.2⟩,h.1⟩⟩
  have even : (T ∩ A.face i).card % 2 = 0 := by rw [eq]; exact (A.circuits i).even X Y
  have b := card_le_card (show T ∩ A.face i ⊆ T from inter_subset_left)
  simp only [passing,mem_filter,mem_univ,true_and,← card_pos]
  split <;> omega

lemma three_faces (cut : T = seam (edges (erase g e)) X Y) (three : T.card = 3) :
    (A.passing T).card = 3 := by
  have h := sum_congr (s₁ := univ) rfl (fun i _ => A.trace_size cut three i)
  have a := sum_congr (s₁ := T) rfl (fun t ht => A.face_size t
    (mem_filter.mp (show t ∈ seam (edges (erase g e)) X Y by rwa [← cut])).1)
  simp only [← filter_mem_eq_inter,card_filter] at h
  rw [sum_comm] at h
  simp only [card_filter] at a
  rw [a] at h
  simp only [sum_const,smul_eq_mul,three,← sum_filter,filter_mem_eq_inter,univ_inter] at h
  omega

/-- On a three-edge cut the three passing faces are indexed by
the unique edge of the cut which they miss. -/
lemma index_three (cut : T = seam (edges (erase g e)) X Y) (three : T.card = 3) :
    ∃ p : Edge k → Fin m, T.image p = A.passing T ∧ Set.InjOn p T ∧
      ∀ t ∈ T, T ∩ A.face (p t) = T.erase t := by
  have size := A.three_faces cut three
  have ex (t) (ht : t ∈ T) : ∃ i, T ∩ A.face i = T.erase t := by
    obtain ⟨i,hi,out⟩ := exists_mem_notMem_of_card_lt_card
      (show (univ.filter fun i => t ∈ A.face i).card < (A.passing T).card by
        rw [size,A.face_size t (mem_filter.mp (show t ∈ seam (edges (erase g e)) X Y by
          rwa [← cut])).1]; decide)
    refine ⟨i,eq_of_subset_of_card_le (fun z hz => mem_erase.mpr ⟨?_,(mem_inter.mp hz).1⟩) ?_⟩
    · rintro rfl
      exact out (mem_filter.mpr ⟨mem_univ _,(mem_inter.mp hz).2⟩)
    rw [A.trace_size cut three,if_pos hi,card_erase_of_mem ht,three]
  obtain ⟨i,_⟩ := card_pos.mp (show 0 < (A.passing T).card by omega)
  let : Nonempty (Fin m) := ⟨i⟩
  choose! p hp using ex
  have inj : Set.InjOn p T := by
    intro a ha b hb eq
    have w := hp a ha
    rw [eq,hp b hb] at w
    by_contra ne
    exact notMem_erase a T (w ▸ (mem_erase.mpr ⟨ne,ha⟩ : a ∈ T.erase b))
  refine ⟨p,eq_of_subset_of_card_le ?_ ?_,inj,hp⟩
  · intro j hj
    obtain ⟨t,m,rfl⟩ := mem_image.mp hj
    exact mem_filter.mpr ⟨mem_univ _,card_pos.mp (by rw [hp t m,card_erase_of_mem m,three]; decide)⟩
  rw [card_image_of_injOn inj,size,three]

lemma stay (cut : T = seam (edges (erase g e)) X Y) {i : Fin m}
    (np : i ∉ A.passing T) {t} (ht : t ∈ A.face i) (x : t.1 ∈ X) : i ∈ A.inner X Y := by
  have same (z) (hz : z ∈ A.face i) : z.1 ∈ X ↔ z.2 ∈ Y := by
    by_contra n
    exact np (mem_filter.mpr ⟨mem_univ _,z,mem_inter.mpr
      ⟨cut.symm ▸ mem_filter.mpr ⟨(mem_filter.mp hz).1,n⟩,hz⟩⟩)
  refine mem_filter.mpr ⟨mem_univ _,fun z hz => ?_⟩
  have a : z.1 ∈ X := by
    by_contra n
    obtain ⟨f,h,c⟩ := (A.circuits i).connected (e := (z.1,t.2))
      (mem_image.mpr ⟨z,hz,rfl⟩) (mem_image.mpr ⟨t,ht,rfl⟩) X Y
      (fun eq => n (eq.mpr ((same t ht).mp x)))
    exact c (same _ h)
  exact mem_filter.mpr ⟨(mem_filter.mp hz).1,a,(same z hz).mp a⟩

lemma avoid (cut : T = seam (edges (erase g e)) X Y)
    {i : Fin m} (h : i ∈ A.inner X Y) : i ∉ A.passing T := by
  intro m
  obtain ⟨t,ht⟩ := (mem_filter.mp m).2
  obtain ⟨c,b⟩ := mem_inter.mp ht
  rw [cut] at c
  obtain ⟨_,x,y⟩ := mem_filter.mp ((mem_filter.mp h).2 b)
  exact (mem_filter.mp c).2 (iff_of_true x y)

lemma partition (cut : T = seam (edges (erase g e)) X Y) (three : T.card = 3) :
    (A.inner X Y).card + (A.inner Xᶜ Yᶜ).card + 3 = m := by
  have flip := cut.trans (seam_flip _ _ _).symm
  have dis : Disjoint (A.inner X Y) (A.inner Xᶜ Yᶜ) := by
    apply disjoint_left.mpr
    intro i a b
    obtain ⟨t,h⟩ := (A.circuits i).1.1
    exact mem_compl.mp (mem_filter.mp ((mem_filter.mp b).2 h)).2.1
      (mem_filter.mp ((mem_filter.mp a).2 h)).2.1
  have other : Disjoint (A.inner X Y ∪ A.inner Xᶜ Yᶜ) (A.passing T) :=
    disjoint_left.mpr fun _ h => (mem_union.mp h).elim (A.avoid cut) (A.avoid flip)
  have all : A.inner X Y ∪ A.inner Xᶜ Yᶜ ∪ A.passing T = univ := by
    refine eq_univ_of_forall fun i => mem_union.mpr (or_iff_not_imp_right.mpr fun n => ?_)
    obtain ⟨t,h⟩ := (A.circuits i).1.1
    by_cases x : t.1 ∈ X
    · exact mem_union_left _ (A.stay cut n h x)
    exact mem_union_right _ (A.stay flip n h (mem_compl.mpr x))
  have b := congrArg Finset.card all
  rwa [card_union_of_disjoint other,card_union_of_disjoint dis,A.three_faces cut three,
    card_univ,Fintype.card_fin] at b

lemma lower (hk : 2 ≤ k) (hg : Elementary (erase g e)) (sub : Subcubic (erase g e))
    (cut : T = seam (edges (erase g e)) X Y) (three : T.card = 3)
    (ne : (shore (edges (erase g e)) X Y).Nonempty) :
    (shore (edges (erase g e)) X Y).card + 1 ≤ (A.inner X Y).card + X.card + Y.card := by
  let D := shore (edges (erase g e)) X Y
  obtain ⟨p,b,u⟩ := A.toLabels.restrict hk hg sub D ne (filter_subset ..)
  have small : vertices D ≤ X.card + Y.card := by
    apply Nat.add_le_add <;> apply card_le_card <;> intro i hi <;>
      obtain ⟨z,m,rfl⟩ := mem_image.mp hi
    · exact (mem_filter.mp m).2.1
    exact (mem_filter.mp m).2.2
  have eq {i j : Fin m} (a : i ∈ A.passing T) (d : j ∈ A.passing T) : p i = p j := by
    have l : ¬ Disjoint (T ∩ A.face i) (T ∩ A.face j) := by
      intro w
      have q := card_le_card (union_subset (show T ∩ A.face i ⊆ T from inter_subset_left)
        (show T ∩ A.face j ⊆ T from inter_subset_left))
      rw [card_union_of_disjoint w,A.trace_size cut three,A.trace_size cut three,if_pos a,
        if_pos d,three] at q
      omega
    obtain ⟨t,m,h⟩ := not_disjoint_iff.mp l
    obtain ⟨c,mi⟩ := mem_inter.mp m
    rw [cut] at c
    by_contra n
    have mark : t ∈ A.toLabels.marks p (p i) := mem_filter.mpr
      ⟨(mem_filter.mp c).1,⟨i,A.face_mem.mp mi,rfl⟩,j,A.face_mem.mp (mem_inter.mp h).2,Ne.symm n⟩
    obtain ⟨_,x,y⟩ := mem_filter.mp (u _ mark)
    exact (mem_filter.mp c).2 (iff_of_true x y)
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (A.passing T).card by rw [A.three_faces cut three]; decide)
  by_cases big : 2 ≤ (univ.image p).card
  · have incl : univ.image p ⊆ insert (p i) ((A.inner X Y).image p) := by
      intro a ha
      obtain ⟨t,h⟩ := A.toLabels.visible hg sub p a ha big
      obtain ⟨j,hj,pj⟩ := (mem_filter.mp h).2.1
      by_cases w : j ∈ A.passing T
      · exact mem_insert.mpr (.inl (pj.symm.trans (eq w hi)))
      exact mem_insert.mpr (.inr (mem_image.mpr
        ⟨j,A.stay cut w (A.face_mem.mpr hj) (mem_filter.mp (u _ h)).2.1,pj⟩))
    have z := (card_le_card incl).trans (card_insert_le ..)
    have w := card_image_le (s := A.inner X Y) (f := p)
    change D.card + 1 ≤ _
    omega
  change D.card + 1 ≤ _
  omega

lemma inner_count (hk : 2 ≤ k) (hg : Elementary (erase g e)) (sub : Subcubic (erase g e))
    (cut : T = seam (edges (erase g e)) X Y) (three : T.card = 3)
    (ne : (shore (edges (erase g e)) X Y).Nonempty)
    (op : (shore (edges (erase g e)) Xᶜ Yᶜ).Nonempty) :
    (A.inner X Y).card + X.card + Y.card = (shore (edges (erase g e)) X Y).card + 1 := by
  have l := A.lower hk hg sub cut three ne
  have r := A.lower hk hg sub (cut.trans (seam_flip _ _ _).symm) three op
  have size := A.partition cut three
  have b := shore_count (edges (erase g e)) X Y
  rw [← cut,three] at b
  have c := A.euler
  have x := card_add_card_compl X
  have y := card_add_card_compl Y
  simp only [Fintype.card_fin] at x y
  omega

lemma inner_cover (cut : T = seam (edges (erase g e)) X Y)
    {t} (ht : t ∈ shore (edges (erase g e)) X Y) :
    ((A.inner X Y).filter fun i => t ∈ A.face i).card +
      ((A.passing T).filter fun i => t ∈ A.face i).card = 2 := by
  have dis : Disjoint (A.inner X Y) (A.passing T) := disjoint_left.mpr fun _ => A.avoid cut
  have eq : (A.inner X Y ∪ A.passing T).filter (fun i => t ∈ A.face i) =
      univ.filter (fun i => t ∈ A.face i) := by
    ext i
    simp only [mem_filter,mem_univ,true_and]
    exact and_iff_right_of_imp fun h => mem_union.mpr
      (or_iff_not_imp_right.mpr fun n => A.stay cut n h (mem_filter.mp ht).2.1)
  rw [← A.face_size t (mem_filter.mp ht).1,← eq,filter_union,
    card_union_of_disjoint (dis.mono (filter_subset ..) (filter_subset ..))]

end Drawing

structure Sector (E T : Finset (Edge k)) (X Y : Finset (Fin k)) where
  L : Boundaries k
  F : Edge k → Finset (Edge k)
  sound : ∀ C ∈ L, SoundFace C ∧ C ⊆ shore E X Y
  faces : ∀ t ∈ T, Circuit (F t) ∧ F t ⊆ E ∧ T ∩ F t = T.erase t
  count : ∀ z ∈ shore E X Y,
    L.countP (fun C => z ∈ C) + (T.filter fun t => z ∈ F t).card = 2
  size : L.card + X.card + Y.card = (shore E X Y).card + 1

lemma count_map {α : Type} (I : Finset α) (f : α → Finset (Edge k)) (z : Edge k) :
    (I.val.map f).countP (fun C => z ∈ C) = (I.filter fun i => z ∈ f i).card := by
  rw [Multiset.countP_map]
  rfl

lemma Drawing.sector {e : Edge k} (A : Drawing g e m) (hk : 2 ≤ k)
    (hg : Elementary (erase g e)) (sub : Subcubic (erase g e))
    {X Y : Finset (Fin k)} {T : Finset (Edge k)}
    (cut : T = seam (edges (erase g e)) X Y) (three : T.card = 3)
    (ne : (shore (edges (erase g e)) X Y).Nonempty)
    (op : (shore (edges (erase g e)) Xᶜ Yᶜ).Nonempty) :
    Nonempty (Sector (edges (erase g e)) T X Y) := by
  obtain ⟨p,all,inj,trace⟩ := A.index_three cut three
  refine ⟨⟨(A.inner X Y).val.map A.face,A.face ∘ p,?_,?_,?_,?_⟩⟩
  · intro C h
    obtain ⟨i,m,rfl⟩ := Multiset.mem_map.mp h
    exact ⟨(A.circuits i).1,(mem_filter.mp (show i ∈ A.inner X Y from m)).2⟩
  · exact fun t ht => ⟨A.circuits _,filter_subset ..,trace t ht⟩
  · intro z h
    have s := A.inner_cover cut h
    rw [← all,filter_image,card_image_of_injOn (inj.mono (filter_subset ..))] at s
    rw [count_map]
    exact s
  rw [Multiset.card_map]
  exact A.inner_count hk hg sub cut three ne op

namespace Sector
variable {E T : Finset (Edge k)} {X Y : Finset (Fin k)}

lemma enlarge {D : Finset (Edge k)} (A : Sector D T X Y) (sub : D ⊆ E)
    (eq : shore E X Y = shore D X Y) : Nonempty (Sector E T X Y) := by
  refine ⟨⟨A.L,A.F,?_,?_,?_,?_⟩⟩
  · rw [eq]; exact A.sound
  · intro t ht
    obtain ⟨c,s,b⟩ := A.faces t ht
    exact ⟨c,s.trans sub,b⟩
  · rw [eq]; exact A.count
  rw [eq]; exact A.size

variable (A : Sector E T X Y) (B : Sector E T Xᶜ Yᶜ)

noncomputable def splice (t : Edge k) :=
  (shore E X Y ∩ A.F t) ∪ (shore E Xᶜ Yᶜ ∩ B.F t) ∪ T.erase t

lemma splice_sound (cut : T = seam E X Y) (three : T.card = 3) (t : Edge k) (ht : t ∈ T) :
    SoundFace (A.splice B t) := by
  obtain ⟨fa,sa,ta⟩ := A.faces t ht
  obtain ⟨fb,sb,tb⟩ := B.faces t ht
  refine ⟨(card_pos.mp (show 0 < (T.erase t).card by
    rw [card_erase_of_mem ht,three]; decide)).mono subset_union_right,?_⟩
  intro P Q z m c
  let U := (A.F t).filter (crosses (P ∩ X) (Q ∩ Y))
  let V := (B.F t).filter (crosses (P \ X) (Q \ Y))
  have eq : (U \ V) ∪ (V \ U) = (A.splice B t).filter (crosses P Q) := by
    ext f
    have tc : f ∈ T ↔ f ∈ E ∧ crosses X Y f := by rw [cut]; exact mem_filter
    have l : f ∈ T.erase t ↔ f ∈ E ∧ crosses X Y f ∧ f ∈ A.F t := by
      rw [← ta,mem_inter,tc,and_assoc]
    have r : f ∈ T.erase t ↔ f ∈ E ∧ crosses X Y f ∧ f ∈ B.F t := by
      rw [← tb,mem_inter,tc,and_assoc]
    have a : f ∈ A.F t → f ∈ E := fun h => sa h
    have b : f ∈ B.F t → f ∈ E := fun h => sb h
    clear * - l r a b
    simp only [U,V,splice,shore,mem_union,mem_inter,mem_sdiff,mem_filter,mem_compl,crosses] at *
    grind only
  by_contra! no
  have one : (U \ V) ∪ (V \ U) = {z} := by
    rw [eq]
    ext f
    rw [mem_filter,mem_singleton]
    exact ⟨fun ⟨a,b⟩ => by_contra fun n => no _ a n b,by rintro rfl; exact ⟨m,c⟩⟩
  have dis : Disjoint (U \ V) (V \ U) := disjoint_left.mpr fun _ a b =>
    (mem_sdiff.mp a).2 (mem_sdiff.mp b).1
  have count := congrArg Finset.card one
  rw [card_union_of_disjoint dis,card_singleton] at count
  have a : U.card % 2 = 0 := fa.even _ _
  have b : V.card % 2 = 0 := fb.even _ _
  have u := card_sdiff_add_card_inter U V
  have v := card_sdiff_add_card_inter V U
  rw [inter_comm] at v
  omega

lemma absent {z} (out : z ∉ shore E X Y) :
    A.L.countP (fun C => z ∈ C) = 0 :=
  Multiset.countP_eq_zero.mpr fun C h m => out ((A.sound C h).2 m)

lemma join (cut : T = seam E X Y) (three : T.card = 3) :
    Cover E (2*k) (A.L + B.L + T.val.map (A.splice B)) := by
  constructor
  · intro C h
    rcases Multiset.mem_add.mp h with ab|s
    · exact (Multiset.mem_add.mp ab).elim (fun u => (A.sound _ u).1) (fun u => (B.sound _ u).1)
    obtain ⟨t,m,rfl⟩ := Multiset.mem_map.mp s
    exact A.splice_sound B cut three t m
  · intro z
    rw [Multiset.countP_add,Multiset.countP_add,count_map]
    have eq : z ∈ T ↔ z ∈ E ∧ crosses X Y z := by rw [cut]; exact mem_filter
    by_cases l : z ∈ shore E X Y
    · obtain ⟨m,x,y⟩ := mem_filter.mp l
      have out : z ∉ shore E Xᶜ Yᶜ := fun h => mem_compl.mp (mem_filter.mp h).2.1 x
      have off : z ∉ T := fun h => (eq.mp h).2 (iff_of_true x y)
      simp only [B.absent out,add_zero,if_pos m,splice,mem_union,mem_inter,l,out,
        mem_erase,off,true_and,false_and,and_false,or_false]
      exact A.count _ l
    by_cases r : z ∈ shore E Xᶜ Yᶜ
    · obtain ⟨m,x,y⟩ := mem_filter.mp r
      have off : z ∉ T := fun h => (eq.mp h).2 (iff_of_false (mem_compl.mp x) (mem_compl.mp y))
      simp only [A.absent l,zero_add,if_pos m,splice,mem_union,mem_inter,r,l,
        mem_erase,off,true_and,false_and,and_false,or_false,false_or]
      exact B.count _ r
    rw [A.absent l,B.absent r,zero_add,zero_add]
    have outside : (T.filter fun t => z ∈ A.splice B t) = if z ∈ E then T.erase z else ∅ := by
      by_cases m : z ∈ E
      · have c : z ∈ T := by
          apply eq.mpr
          refine ⟨m,fun same => ?_⟩
          by_cases h : z.1 ∈ X
          · exact l (mem_filter.mpr ⟨m,h,same.mp h⟩)
          exact r (mem_filter.mpr ⟨m,mem_compl.mpr h,mem_compl.mpr (mt same.mpr h)⟩)
        ext t
        simp [splice,l,r,m,c,ne_comm,and_comm]
      have off : z ∉ T := fun h => m (eq.mp h).1
      ext t
      simp [splice,l,r,m,off]
    rw [outside]
    split
    · next m =>
        have c : z ∈ T := by
          rw [eq]
          simp only [shore,mem_filter,mem_compl,crosses] at l r ⊢
          grind only
        rw [card_erase_of_mem c,three]
    rfl
  · rw [Multiset.card_add,Multiset.card_add,Multiset.card_map]
    change A.L.card + B.L.card + T.card + 2*k = _
    have a := A.size
    have b := B.size
    have c := shore_count E X Y
    rw [← cut] at c
    have x := card_add_card_compl X
    have y := card_add_card_compl Y
    simp only [Fintype.card_fin] at x y
    omega

end Sector

/-- Two edges on a circuit can be deleted separately with planar
results. In particular, one deletion leaves both shores nonempty. -/
lemma Minimal.sector (h : Minimal g r) (d : Subcubic r)
    {X Y : Finset (Fin n)} {T : Finset (Edge n)}
    (cut : T = seam (edges r) X Y) (three : T.card = 3)
    (ne : (shore (edges r) X Y).Nonempty)
    {C} (s : C ⊆ shore (edges r) Xᶜ Yᶜ) (b : SoundFace C) :
    Nonempty (Sector (edges r) T X Y) := by
  have inc : C ⊆ edges r := s.trans (filter_subset ..)
  obtain ⟨e,m,f,w,neq,good,_⟩ := h.noMagic h.noCut
    (fun _ a => (mem_filter.mp (inc a)).2) b.2 b.1
  obtain ⟨j,⟨A⟩⟩ := h.drawings d _ (inc m) good
  obtain ⟨_,x,y⟩ := mem_filter.mp (s m)
  have sub : edges (erase r e) ⊆ edges r := fun _ a =>
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp a).2.1⟩
  have keep (z) (a : z ∈ edges r) (n : z ≠ e) : z ∈ edges (erase r e) :=
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp a).2,n⟩
  have eq : shore (edges r) X Y = shore (edges (erase r e)) X Y := by
    apply Subset.antisymm _ (filter_subset_filter _ sub)
    intro z a
    obtain ⟨u,v⟩ := mem_filter.mp a
    exact mem_filter.mpr ⟨keep _ u (by rintro rfl; exact mem_compl.mp x v.1),v⟩
  have co : T = seam (edges (erase r e)) X Y := by
    rw [cut]
    apply Subset.antisymm _ (filter_subset_filter _ sub)
    intro z a
    obtain ⟨u,v⟩ := mem_filter.mp a
    refine mem_filter.mpr ⟨keep _ u ?_,v⟩
    rintro rfl
    exact v (iff_of_false (mem_compl.mp x) (mem_compl.mp y))
  have op : (shore (edges (erase r e)) Xᶜ Yᶜ).Nonempty :=
    ⟨f,mem_filter.mpr ⟨keep _ (inc w) (Ne.symm neq),(mem_filter.mp (s w)).2⟩⟩
  obtain ⟨B⟩ := A.sector h.candidate.1 good.2.2.2 (suberase d e) co three (eq ▸ ne) op
  exact B.enlarge sub eq

def NoCyclicThree (r : Fin n → Fin n → Prop) :=
  ∀ X Y, (seam (edges r) X Y).card = 3 →
    ∀ C ⊆ shore (edges r) X Y, SoundFace C →
      ∀ D ⊆ shore (edges r) Xᶜ Yᶜ, SoundFace D → False

/-- A minimal nonplanar candidate has no cyclic three-edge cut.
Take the drawing on each shore from a deletion on the opposite
shore. Match the crossing faces by their missing cut edges. -/
theorem Minimal.noCyclicThree (h : Minimal g r) (d : Subcubic r) : NoCyclicThree r := by
  intro X Y three C s a D u b
  obtain ⟨A⟩ := h.sector d rfl three (a.1.mono s) u b
  obtain ⟨B⟩ := h.sector d (seam_flip _ X Y).symm three (b.1.mono u)
    (by simpa only [compl_compl] using s : C ⊆ shore (edges r) Xᶜᶜ Yᶜᶜ) a
  exact h.candidate.2.2.1 ⟨_,A.join B rfl three⟩

end ThreeCuts

section FaceIntersections
variable {C D F G : Finset (Edge k)} {X Y U V : Finset (Fin k)}

/-- Every partition separating two edges cuts a third edge of C. -/
def Joined (C : Finset (Edge k)) :=
  ∀ X Y, ∀ a ∈ C, ∀ b ∈ C, a.1 ∈ X → b.1 ∉ X → ∃ t ∈ C, crosses X Y t

lemma Joined.grow (j : Joined C) {D : Finset (Edge k)} (s : D ⊆ C) (ne : D.Nonempty)
    (size : vertices D ≤ D.card + 1) : vertices C ≤ C.card + 1 := by
  by_cases all : ∀ t ∈ C, t.1 ∈ D.image Prod.fst ∧ t.2 ∈ D.image Prod.snd
  · have a : C.image Prod.fst ⊆ D.image Prod.fst := by
      intro x h
      obtain ⟨t,m,rfl⟩ := mem_image.mp h
      exact (all t m).1
    have b : C.image Prod.snd ⊆ D.image Prod.snd := by
      intro y h
      obtain ⟨t,m,rfl⟩ := mem_image.mp h
      exact (all t m).2
    exact (Nat.add_le_add (card_le_card a) (card_le_card b)).trans
      (size.trans (Nat.add_le_add_right (card_le_card s) 1))
  have step : ∃ t ∈ C, crosses (D.image Prod.fst) (D.image Prod.snd) t := by
    push Not at all
    obtain ⟨b,h,n⟩ := all
    by_cases x : b.1 ∈ D.image Prod.fst
    · exact ⟨b,h,fun l => n x (l.mp x)⟩
    obtain ⟨a,m⟩ := ne
    exact j _ _ a (s m) _ h (mem_image_of_mem _ m) x
  obtain ⟨t,m,c⟩ := step
  have new : t ∉ D := fun w => c (iff_of_true (mem_image_of_mem _ w) (mem_image_of_mem _ w))
  refine Joined.grow j (insert_subset m s) (insert_nonempty ..) ?_
  rw [vertices,image_insert,image_insert,card_insert_of_notMem new]
  unfold vertices at size
  by_cases x : t.1 ∈ D.image Prod.fst
  · rw [insert_eq_of_mem x]
    have := card_insert_le t.2 (D.image Prod.snd)
    omega
  have y : t.2 ∈ D.image Prod.snd := by_contra fun y => c (iff_of_false x y)
  rw [insert_eq_of_mem y]
  have := card_insert_le t.1 (D.image Prod.fst)
  omega
termination_by C.card - D.card
decreasing_by
  have l := card_le_card (insert_subset m s)
  rw [card_insert_of_notMem new] at l ⊢
  omega

lemma Joined.bound (j : Joined C) (d : Thin C) : (tips C).card ≤ 2 := by
  rcases C.eq_empty_or_nonempty with rfl|⟨t,m⟩
  · simp [tips,star]
  have := j.grow (singleton_subset_iff.mpr m) (singleton_nonempty _) (by simp [vertices])
  have := d.count
  omega

lemma Bridgeless.shore_free (h : Bridgeless D) (none : ∀ t ∈ D, ¬ crosses X Y t) :
    Bridgeless (shore D X Y) := by
  intro P Q t m c
  have loc (f) (hf : f ∈ D) :
      crosses (P ∩ X) (Q ∩ Y) f ↔ f ∈ shore D X Y ∧ crosses P Q f := by
    have a : f.1 ∈ X ↔ f.2 ∈ Y := not_not.mp (none f hf)
    by_cases b : f.2 ∈ Y <;> simp [shore,hf,crosses,a,b]
  have a := (mem_filter.mp m).1
  obtain ⟨f,b,n,u⟩ := h _ _ t a ((loc _ a).mpr ⟨m,c⟩)
  exact ⟨f,((loc _ b).mp u).1,n,((loc _ b).mp u).2⟩

/-- If a and b separate the two shores and are in different
components of the common edges, the symmetric difference contains
a nonempty bridgeless part in this shore. -/
lemma Circuit.witness (hf : Circuit F) (hg : Circuit G) {a b : Edge k}
    (ha : a ∈ F ∩ G) (hb : b ∈ F ∩ G) (pa : a.1 ∈ U) (pb : b.1 ∉ U)
    (same : ∀ t ∈ F ∩ G, ¬ crosses U V t)
    (cut : ∀ t ∈ F ∪ G, crosses X Y t ↔ t = a ∨ t = b) :
    SoundFace (shore ((F \ G) ∪ (G \ F)) X Y) := by
  have z (t) (m : t ∈ F ∩ G) : t.1 ∈ U ↔ t.2 ∈ V := not_not.mp (same t m)
  refine ⟨?_,(hf.xor_free hg).shore_free ?_⟩
  · have ma := (mem_inter.mp ha).1
    have ca := (cut a (mem_union_left _ ma)).mpr (.inl rfl)
    have c : crosses (X ∩ U) (Y ∩ V) a := by simpa [crosses,pa,(z _ ha).mp pa] using ca
    obtain ⟨t,m,n,w⟩ := hf.1.2 _ _ a ma c
    have nb : t ≠ b := by
      rintro rfl
      simp [crosses,pb,mt (z _ hb).mpr pb] at w
    have q : t.1 ∈ X ↔ t.2 ∈ Y := by_contra fun p =>
      ((cut t (mem_union_left _ m)).mp p).elim n nb
    have y : t.2 ∈ Y := by_contra fun p => w (by simp [q,p])
    have x := q.mpr y
    have off : t ∉ G := fun l => w (by simp [x,y,z t (mem_inter.mpr ⟨m,l⟩)])
    exact ⟨t,mem_filter.mpr ⟨mem_union_left _ (mem_sdiff.mpr ⟨m,off⟩),x,y⟩⟩
  intro t m c
  have u : t ∈ F ∪ G := (union_subset (sdiff_subset.trans subset_union_left)
    (sdiff_subset.trans subset_union_right)) m
  have out : t ∉ F ∩ G := fun h => (mem_union.mp m).elim
    (fun l => (mem_sdiff.mp l).2 (mem_inter.mp h).2)
    (fun l => (mem_sdiff.mp l).2 (mem_inter.mp h).1)
  rcases (cut t u).mp c with rfl|rfl <;> contradiction

lemma Drawing.joined {e : Edge k} (A : Drawing g e m) (hk : 2 ≤ k)
    (hg : Elementary (erase g e)) (sub : Subcubic g) (pair : NoPairCut g)
    (three : NoCyclicThree g) {i j} (ij : i ≠ j) :
    Joined (A.face i ∩ A.face j) := by
  intro U V a ha b hb pa pb
  by_contra! same
  have x : a.1 ≠ b.1 := fun h => pb (h ▸ pa)
  have y : a.2 ≠ b.2 := by
    intro h
    have u : a.1 ∈ U ↔ a.2 ∈ V := not_not.mp (same _ ha)
    have v : b.1 ∈ U ↔ b.2 ∈ V := not_not.mp (same _ hb)
    exact pb (v.mpr (h ▸ u.mp pa))
  have labels (t) (m : t ∈ A.face i ∩ A.face j) : A.S t = {i,j} := by
    obtain ⟨p,q⟩ := mem_inter.mp m
    have l := A.face_mem.mp p
    symm
    apply eq_of_subset_of_card_le (insert_subset l (singleton_subset_iff.mpr (A.face_mem.mp q)))
    rw [A.size,if_pos (A.toLabels.edge l)]
    simp [ij]
  have ma := (mem_filter.mp (mem_inter.mp ha).1).1
  have mb := (mem_filter.mp (mem_inter.mp hb).1).1
  obtain ⟨X,Y,cut⟩ := A.triad hk hg sub pair ma mb x y ((labels _ ha).trans (labels _ hb).symm)
  have inc : A.face i ∪ A.face j ⊆ edges (erase g e) := union_subset (filter_subset ..) (filter_subset ..)
  have old : edges (erase g e) ⊆ edges g := fun _ h =>
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩
  have co (t) (m : t ∈ A.face i ∪ A.face j) : crosses X Y t ↔ t = a ∨ t = b := by
    rw [cut _ (old (inc m)),or_iff_left (mem_filter.mp (inc m)).2.2]
  have flip (t) (m : t ∈ A.face i ∪ A.face j) : crosses Xᶜ Yᶜ t ↔ t = a ∨ t = b := by
    rw [← co t m]
    by_cases h : t.1 ∈ X <;> simp [crosses,h]
  have ea : a ≠ e := (mem_filter.mp ma).2.2
  have eb : b ≠ e := (mem_filter.mp mb).2.2
  have ab : a ≠ b := fun h => x (congrArg Prod.fst h)
  have he : e ∈ edges g := by
    by_contra no
    obtain ⟨t,m,n,l,w⟩ := pair X Y a b (mem_filter.mp ma).2.1 (mem_filter.mp mb).2.1 x y
      ((cut a (old ma)).mpr (.inl rfl)) ((cut b (old mb)).mpr (.inr (.inl rfl)))
    have u : t ∈ edges g := mem_filter.mpr ⟨mem_univ _,m⟩
    exact no ((((cut t u).mp w).resolve_left n).resolve_left l ▸ u)
  have eq : seam (edges g) X Y = {a,b,e} := by
    ext t
    simp only [seam,mem_filter,mem_insert,mem_singleton]
    exact ⟨fun h => (cut _ h.1).mp h.2,fun z => by
      have m : t ∈ edges g := by rcases z with rfl|rfl|rfl; exact old ma; exact old mb; exact he
      exact ⟨m,(cut t m).mpr z⟩⟩
  have s : (A.face i \ A.face j) ∪ (A.face j \ A.face i) ⊆ edges g :=
    (union_subset (sdiff_subset.trans subset_union_left)
      (sdiff_subset.trans subset_union_right)).trans (inc.trans old)
  have witness {P Q : Finset (Fin k)} := Circuit.witness (X := P) (Y := Q) (F := A.face i) (G := A.face j) (A.circuits i) (A.circuits j)
    ha hb pa pb same
  exact three X Y (by simp [eq,ea,eb,ab]) _ (filter_subset_filter _ s) (witness co)
    _ (filter_subset_filter _ s) (witness flip)

end FaceIntersections

section Attachments
variable {F G D : Finset (Edge k)}

lemma red_tip (sub : Subcubic g) (s : F ⊆ edges g) (u : G ⊆ edges g)
    (a : SoundFace F) (b : SoundFace G) (d : Thin G)
    {v t} (h : t ∈ star G v) (out : t ∉ F) (hit : v ∈ supportV F) :
    v ∈ tips (F ∩ G) := by
  obtain ⟨z,m,n⟩ := b.free.turn (mem_filter.mp h).1 (mem_filter.mp h).2
  have yes : z ∈ F := by_contra fun no =>
    n (outside_unique sub s a.free hit (star_sub u _ m) (star_sub u _ h) no out)
  have pos := card_pos.mpr (show (star (F ∩ G) v).Nonempty from
    ⟨z,mem_filter.mpr ⟨mem_inter.mpr ⟨yes,(mem_filter.mp m).1⟩,(mem_filter.mp m).2⟩⟩)
  have off : t ∉ star (F ∩ G) v := fun p => out (mem_inter.mp (mem_filter.mp p).1).1
  have l := (card_le_card (insert_subset h
    (star_sub (show F ∩ G ⊆ G from inter_subset_right) v))).trans (d v)
  rw [card_insert_of_notMem off] at l
  exact mem_filter.mpr ⟨mem_univ _,by omega⟩

namespace Drawing
variable {e : Edge k} (A : Drawing g e m) {i : Fin m} {X Y : Finset (Fin k)}

/-- Color a face when it crosses the component cut. If every
crossing touches F then the two tips of its overlap with F are
both incident to crossing edges. -/
lemma red_ends (hk : 2 ≤ k) (hg : Elementary (erase g e)) (sub : Subcubic g)
    (pair : NoPairCut g) (three : NoCyclicThree g)
    (touch : ∀ t ∈ edges (erase g e), crosses X Y t →
      t ∉ A.face i ∧ ∃ v ∈ ends t, v ∈ supportV (A.face i))
    {j} (hot : ∃ t ∈ A.face j, crosses X Y t)
    {v} (tip : v ∈ tips (A.face i ∩ A.face j)) :
    ∃ t ∈ star (edges (erase g e)) v, crosses X Y t := by
  obtain ⟨t,m,c⟩ := hot
  obtain ⟨f,u,n,q⟩ := (A.circuits j).1.2 X Y t m c
  have inc (l) : A.face l ⊆ edges (erase g e) := filter_subset ..
  have ij : i ≠ j := by rintro rfl; exact (touch t (inc _ m) c).1 m
  have d (l) := (A.circuits l).thin ((suberase sub e).star_bound (inc l))
  have bound := (A.joined hk hg sub pair three ij).bound ((d i).sub inter_subset_left)
  obtain ⟨a,x,ha⟩ := (touch t (inc _ m) c).2
  obtain ⟨b,y,hb⟩ := (touch f (inc _ u) q).2
  have ta := red_tip (suberase sub e) (inc i) (inc j) (A.circuits i).1 (A.circuits j).1
    (d j) (mem_filter.mpr ⟨m,x⟩) (touch t (inc _ m) c).1 ha
  have tb := red_tip (suberase sub e) (inc i) (inc j) (A.circuits i).1 (A.circuits j).1
    (d j) (mem_filter.mpr ⟨u,y⟩) (touch f (inc _ u) q).1 hb
  have left : t ∈ star (edges (erase g e)) a := mem_filter.mpr ⟨inc _ m,x⟩
  have right : f ∈ star (edges (erase g e)) b := mem_filter.mpr ⟨inc _ u,y⟩
  have ab : a ≠ b := by
    rintro rfl
    exact n (outside_unique (suberase sub e) (inc i) (A.circuits i).1.free ha right left
      (touch f (inc _ u) q).1 (touch t (inc _ m) c).1)
  have eq := eq_of_subset_of_card_le (insert_subset ta (singleton_subset_iff.mpr tb))
    (by simpa [ab] using bound)
  rw [← eq,mem_insert,mem_singleton] at tip
  rcases tip with rfl|rfl
  · exact ⟨_,left,c⟩
  exact ⟨_,right,q⟩

lemma same_corner (sub : Subcubic (erase g e)) {t f : Edge k} {v}
    (a : t ∈ star (edges (erase g e)) v) (b : f ∈ star (edges (erase g e)) v) :
    ∃ l, t ∈ A.face l ∧ f ∈ A.face l := by
  obtain ⟨h,p⟩ := mem_filter.mp a
  obtain ⟨m,q⟩ := mem_filter.mp b
  have ht := (mem_filter.mp h).2
  have hf := (mem_filter.mp m).2
  simp only [A.face_mem]
  cases v with
  | inl x =>
    simp [ends] at p q
    rw [← p] at ht
    rw [← q] at hf
    obtain ⟨l,u,w⟩ := (star_labels (fun y => A.S (x,y)) _ (sub.1 x)
      (A.size x) (A.row x)).1 _ _ ht hf
    exact ⟨l,by rw [p] at u; exact u,by rw [q] at w; exact w⟩
  | inr y =>
    simp [ends] at p q
    rw [← p] at ht
    rw [← q] at hf
    obtain ⟨l,u,w⟩ := (star_labels (fun x => A.S (x,y)) _ (sub.2 y)
      (fun x => A.size x y) (fun x => A.col x y)).1 _ _ ht hf
    exact ⟨l,by rw [p] at u; exact u,by rw [q] at w; exact w⟩

lemma red_all (hk : 2 ≤ k) (hg : Elementary (erase g e)) (sub : Subcubic g)
    (pair : NoPairCut g) (three : NoCyclicThree g)
    (touch : ∀ t ∈ edges (erase g e), crosses X Y t →
      t ∉ A.face i ∧ ∃ v ∈ ends t, v ∈ supportV (A.face i))
    (start : ∃ t ∈ edges (erase g e), crosses X Y t)
    {j} (ij : i ≠ j) (meet : (A.face i ∩ A.face j).Nonempty) :
    ∃ t ∈ A.face j, crosses X Y t := by
  let hot := fun l => ∃ t ∈ A.face l, crosses X Y t
  let C := (A.face i).filter fun z => ∃ l, z ∈ A.face l ∧ hot l
  have inc (l) : A.face l ⊆ edges (erase g e) := filter_subset ..
  have thin : Thin (A.face i) := (A.circuits i).thin ((suberase sub e).star_bound (inc i))
  have spread (v) (h : ∃ t ∈ star (edges (erase g e)) v, crosses X Y t) :
      star (A.face i) v ⊆ star C v := by
    obtain ⟨t,m,c⟩ := h
    intro z hz
    obtain ⟨l,u,w⟩ := A.same_corner (suberase sub e) m (star_sub (inc i) v hz)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hz).1,l,w,t,u,c⟩,(mem_filter.mp hz).2⟩
  have ne : C.Nonempty := by
    obtain ⟨t,m,c⟩ := start
    obtain ⟨v,a,b⟩ := (touch t m c).2
    obtain ⟨z,h⟩ := mem_supportV.mp b
    exact ⟨z,(mem_filter.mp (spread v ⟨t,mem_filter.mpr ⟨m,a⟩,c⟩ h)).1⟩
  have full : A.face i ⊆ C := by
    by_contra n
    have l := thin.ends_of_part (A.circuits i) (show C ⊆ A.face i from filter_subset ..) ne n
    obtain ⟨v,w⟩ := card_pos.mp (show 0 < (tips C).card by omega)
    have one := (mem_filter.mp w).2
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (star C v).card by omega)
    obtain ⟨a,b⟩ := mem_filter.mp hz
    obtain ⟨m,r,u,yes⟩ := mem_filter.mp a
    have tip : v ∈ tips (A.face i ∩ A.face r) := by
      have s : A.face i ∩ A.face r ⊆ C := fun f h =>
        mem_filter.mpr ⟨(mem_inter.mp h).1,r,(mem_inter.mp h).2,yes⟩
      have pos := card_pos.mpr (show (star (A.face i ∩ A.face r) v).Nonempty from
        ⟨z,mem_filter.mpr ⟨mem_inter.mpr ⟨m,u⟩,b⟩⟩)
      have le := card_le_card (star_sub s v)
      exact mem_filter.mpr ⟨mem_univ _,by omega⟩
    have le := card_le_card (spread v (A.red_ends hk hg sub pair three touch yes tip))
    rw [thin.two (A.circuits i).1 ⟨z,mem_filter.mpr ⟨m,b⟩⟩,one] at le
    omega
  obtain ⟨t,h⟩ := meet
  obtain ⟨l,m,p⟩ := (mem_filter.mp (full (mem_inter.mp h).1)).2
  have a := A.face_mem.mp (mem_inter.mp h).1
  have b := A.face_mem.mp (mem_inter.mp h).2
  have eq : ({i,j} : Finset _) = A.S t := by
    apply eq_of_subset_of_card_le (insert_subset a (singleton_subset_iff.mpr b))
    rw [A.size,if_pos (A.toLabels.edge a)]
    simp [ij]
  have ml := A.face_mem.mp m
  rw [← eq,mem_insert,mem_singleton] at ml
  rcases ml with rfl|rfl
  · obtain ⟨z,u,c⟩ := p
    exact False.elim ((touch z (inc _ u) c).1 u)
  exact p
end Drawing

lemma Drawing.reaches {e : Edge k} (A : Drawing g e m)
    (hk : 2 ≤ k) (hg : Elementary (erase g e)) (sub : Subcubic g)
    (pair : NoPairCut g) (three : NoCyclicThree g)
    {i j} (ij : i ≠ j) (T : Theta (A.face i) (A.face j))
    (off : Sum.inr e.2 ∉ supportV (A.face i ∪ A.face j)) :
    ∃ v, Lands g e (A.face j) (A.face i) v := by
  obtain ⟨z,hz⟩ := T.meet
  have inside : Sum.inl z.1 ∈ supportV (A.face i ∪ A.face j) := mem_supportV.mpr
    ⟨z,mem_filter.mpr ⟨mem_union_left _ (mem_inter.mp hz).1,by simp [ends]⟩⟩
  obtain ⟨X,Y,start,boundary⟩ := component_cut hk hg inside off
  by_contra! no
  have touch (t) (m : t ∈ edges (erase g e)) (c : crosses X Y t) :
      t ∉ A.face i ∧ ∃ v ∈ ends t, v ∈ supportV (A.face i) := by
    obtain ⟨v,h,p,a,n⟩ := boundary t m c
    refine ⟨fun w => n (mem_union_left _ w),v,(mem_filter.mp a).2,?_⟩
    rw [support_union,mem_union] at h
    apply or_iff_not_imp_right.mp h
    intro f
    rw [union_comm] at p
    exact False.elim (no v ⟨f,fun l => A.landing hk hg sub ij T a n l f,p⟩)
  obtain ⟨t,m,c⟩ := A.red_all hk hg sub pair three touch start ij T.meet
  obtain ⟨_,_,_,_,n⟩ := boundary t (mem_filter.mp m).1 c
  exact n (mem_union_right _ m)

structure Fork (g : Fin k → Fin k → Prop) (e : Edge k)
    (F G : Finset (Edge k)) : Prop extends Frame g e F G where
  leftEntry : ∃ v, Lands g e F G v
  rightEntry : ∃ w, Lands g e G F w

theorem Minimal.forks (h : Minimal g r) (d : Subcubic r) :
    ∀ e ∈ edges r, Good r e →
      ∃ m, ∃ A : Drawing r e m, ∃ i j : Fin m, i ≠ j ∧ Fork r e (A.face i) (A.face j) := by
  intro e he good
  obtain ⟨m,A,i,j,ij,T⟩ := h.frames d e he good
  have reach {a b : Fin m} := A.reaches (i := a) (j := b) h.candidate.1 good.2.2.2 d h.noCut (h.noCyclicThree d)
  exact ⟨m,A,i,j,ij,T,reach (Ne.symm ij) T.toTheta.flip (by rw [union_comm]; exact T.outside),
    reach ij T.toTheta T.outside⟩

end Attachments


section Subdivision
variable {C D F G L R : Finset (Edge k)} {x y z v : Vertex k}

/-- A simple path with distinct ends. The last condition precludes stray circuits. -/
structure Segment (C : Finset (Edge k)) (x y : Vertex k) : Prop where
  thin : Thin C
  ne : x ≠ y
  boundary : tips C = {x,y}
  forest : ∀ H ⊆ C, H.Nonempty → (tips H).Nonempty

lemma tip_iff : v ∈ tips C ↔ (star C v).card = 1 := by simp [tips]

lemma tip_on (h : v ∈ tips C) : v ∈ supportV C :=
  mem_supportV.mpr (card_pos.mp (by rw [tip_iff.mp h]; decide))

lemma support_sub (s : L ⊆ C) : supportV L ⊆ supportV C :=
  fun v hv => mem_supportV.mpr ((mem_supportV.mp hv).mono (star_sub s v))

lemma edge_support {e : Edge k} (m : e ∈ C) (h : v ∈ ends e) : v ∈ supportV C :=
  mem_supportV.mpr ⟨e,mem_filter.mpr ⟨m,h⟩⟩

lemma star_empty (h : v ∉ supportV C) : star C v = ∅ :=
  not_nonempty_iff_eq_empty.mp fun a => h (mem_supportV.mpr a)

namespace Segment
variable (P : Segment C x y)
include P

lemma first : x ∈ supportV C := tip_on (by rw [P.boundary]; simp)
lemma last : y ∈ supportV C := tip_on (by rw [P.boundary]; simp)
lemma flip : Segment C y x := ⟨P.thin,P.ne.symm,P.boundary.trans (pair_comm ..),P.forest⟩

lemma two (h : v ∈ supportV C) (a : v ≠ x) (b : v ≠ y) : (star C v).card = 2 := by
  have n : (star C v).card ≠ 1 := fun l => by
    have := tip_iff.mpr l
    simp [P.boundary,a,b] at this
  have := P.thin v
  have := card_pos.mpr (mem_supportV.mp h)
  omega

lemma ends_of_sub (s : L ⊆ C) (h : L.Nonempty) : 2 ≤ (tips L).card := by
  have := (P.thin.sub s).count
  have := card_pos.mpr (P.forest L s h)
  omega

lemma bridge {e} (m : e ∈ C) :
    ∃ X Y, crosses X Y e ∧ ∀ f ∈ C, crosses X Y f → f = e := by
  rcases circuit_or_cut C e m with ⟨H,s,h,b⟩|p
  · obtain ⟨v,hv⟩ := P.forest H s ⟨e,h⟩
    have := (P.thin.sub s).two ⟨⟨e,h⟩,b⟩ (mem_supportV.mp (tip_on hv))
    have := tip_iff.mp hv
    omega
  exact p

/-- Cutting a path at an interior vertex leaves two paths. -/
lemma split (h : v ∈ supportV C) (a : v ≠ x) (b : v ≠ y) :
    ∃ L R, Segment L v x ∧ Segment R v y ∧ L ∪ R = C ∧ Disjoint L R ∧
      ∀ w ∈ supportV L, w ∈ supportV R → w = v := by
  obtain ⟨t,mt,u,mu,n⟩ := one_lt_card.mp (show 1 < (star C v).card by rw [P.two h a b]; decide)
  obtain ⟨X,Y,c,only⟩ := P.bridge (mem_filter.mp mt).1
  let side : Vertex k → Prop := Sum.elim (· ∈ X) (· ∈ Y)
  let away := fun (w : Vertex k) => ¬ (side w ↔ side v)
  let L := C.filter fun e => ∃ w ∈ ends e, away w
  let R := C \ L
  have ls : L ⊆ C := filter_subset ..
  have rs : R ⊆ C := sdiff_subset
  have cover : L ∪ R = C := union_sdiff_of_subset ls
  have dis : Disjoint L R := disjoint_sdiff
  have both (e : Edge k) (m : e ∈ C) (p : e ≠ t) (w) (hw : w ∈ ends e) :
      side w ↔ e.1 ∈ X := by
    have same : e.1 ∈ X ↔ e.2 ∈ Y := by_contra fun q => p (only e m q)
    simp only [ends,mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl
    · rfl
    exact same.symm
  have tl : t ∈ L := by
    apply mem_filter.mpr
    refine ⟨(mem_filter.mp mt).1,?_⟩
    by_contra! no
    exact c ((not_not.mp (no (.inl t.1) (by simp [ends]))).trans
      (not_not.mp (no (.inr t.2) (by simp [ends]))).symm)
  have ur : u ∈ R := by
    refine mem_sdiff.mpr ⟨(mem_filter.mp mu).1,?_⟩
    intro q
    obtain ⟨w,m,p⟩ := (mem_filter.mp q).2
    have same := both u (mem_filter.mp mu).1 n.symm
    exact p ((same w m).trans (same v (mem_filter.mp mu).2).symm)
  have sep (w) (l : w ∈ supportV L) (r : w ∈ supportV R) : w = v := by
    obtain ⟨e,me⟩ := mem_supportV.mp l
    obtain ⟨f,mf⟩ := mem_supportV.mp r
    have near : side w ↔ side v := by_contra fun z =>
      (mem_sdiff.mp (mem_filter.mp mf).1).2 (mem_filter.mpr
        ⟨rs (mem_filter.mp mf).1,w,(mem_filter.mp mf).2,z⟩)
    have eq : e = t := by
      by_contra p
      obtain ⟨z,m,q⟩ := (mem_filter.mp (mem_filter.mp me).1).2
      have same := both e (ls (mem_filter.mp me).1) p
      exact q (((same z m).trans (same w (mem_filter.mp me).2).symm).trans near)
    subst e
    have hw := (mem_filter.mp me).2
    have hv := (mem_filter.mp mt).2
    simp only [ends,mem_insert,mem_singleton] at hw hv
    rcases hw with rfl|rfl <;> rcases hv with rfl|rfl
    · rfl
    · exact (c near).elim
    · exact (c near.symm).elim
    · rfl
  have part {A B : Finset (Edge k)} (s : A ⊆ C) (eq : A ∪ B = C)
      (na : A.Nonempty) (q : ∀ w ∈ supportV A, w ∈ supportV B → w = v) :
      ∃ z, (z = x ∨ z = y) ∧ z ∈ supportV A := by
    obtain ⟨z,m,nz⟩ := exists_mem_ne (P.ends_of_sub s na) v
    have e := star_empty (show z ∉ supportV B from fun l => nz (q z (tip_on m) l))
    have t : z ∈ tips C := by
      rw [tip_iff,← eq,star_union,e,union_empty]
      exact tip_iff.mp m
    exact ⟨z,by simpa [P.boundary] using t,tip_on m⟩
  have make {A B : Finset (Edge k)} {z w} (s : A ⊆ C) (eq : A ∪ B = C)
      (na : A.Nonempty) (q : ∀ d ∈ supportV A, d ∈ supportV B → d = v)
      (bd : tips C = {z,w}) (m : w ∈ supportV B) (n : v ≠ z) : Segment A v z := by
    have sub : tips A ⊆ {v,z} := by
      intro d md
      by_cases dv : d = v
      · simp [dv]
      have off : d ∉ supportV B := fun l => dv (q d (tip_on md) l)
      have t : d ∈ tips C := by
        rw [tip_iff,← eq,star_union,star_empty off,union_empty]
        exact tip_iff.mp md
      rw [bd,mem_insert,mem_singleton] at t
      exact mem_insert_of_mem (mem_singleton.mpr (t.resolve_right fun p => off (p ▸ m)))
    exact ⟨P.thin.sub s,n,eq_of_subset_of_card_le sub
      (by simpa [n] using P.ends_of_sub s na),fun H i => P.forest H (i.trans s)⟩
  have rev (w) (r : w ∈ supportV R) (l : w ∈ supportV L) := sep w l r
  have rc : R ∪ L = C := (union_comm ..).trans cover
  obtain ⟨z,p,m⟩ := part ls cover ⟨t,tl⟩ sep
  obtain ⟨w,q,o⟩ := part rs rc ⟨u,ur⟩ rev
  rcases p with rfl|rfl <;> rcases q with rfl|rfl
  · exact (a (sep _ m o).symm).elim
  · exact ⟨L,R,make ls cover ⟨t,tl⟩ sep P.boundary o a,
      make rs rc ⟨u,ur⟩ rev P.flip.boundary m b,cover,dis,sep⟩
  · exact ⟨R,L,make rs rc ⟨u,ur⟩ rev P.boundary m a,
      make ls cover ⟨t,tl⟩ sep P.flip.boundary o b,rc,dis.symm,rev⟩
  exact (b (sep _ m o).symm).elim

end Segment

lemma ends_pair {t : Edge k} (a : x ∈ ends t) (b : y ∈ ends t) (n : x ≠ y) :
    ends t = {x,y} := by
  symm
  apply eq_of_subset_of_card_le (insert_subset a (singleton_subset_iff.mpr b))
  simp [ends,n]

lemma single_support (t : Edge k) : supportV {t} = ends t := by simp [supportV,ends]

lemma single_star (t : Edge k) (w : Vertex k) : star {t} w = if w ∈ ends t then {t} else ∅ := by
  simp [star,filter_singleton]

lemma Segment.single {t : Edge k} (a : x ∈ ends t) (b : y ∈ ends t) (n : x ≠ y) :
    Segment {t} x y := by
  have bd : tips {t} = {x,y} := by
    ext w
    rw [tip_iff,single_star,ends_pair a b n]
    split <;> simp_all
  refine ⟨fun w => by rw [single_star]; split <;> simp,n,bd,?_⟩
  intro H s ne
  have eq := eq_of_subset_of_card_le s (by simpa using card_pos.mpr ne)
  rw [eq,bd]
  exact insert_nonempty ..

lemma Segment.extend (p : Segment C x y) {t : Edge k} (a : y ∈ ends t)
    (b : z ∈ ends t) (fresh : z ∉ supportV C) : Segment (insert t C) x z := by
  have n : y ≠ z := fun eq => fresh (eq ▸ p.last)
  have m : x ≠ z := fun eq => fresh (eq ▸ p.first)
  have out : t ∉ C := fun l => fresh (edge_support l b)
  have before := tip_iff.mp (show y ∈ tips C by rw [p.boundary]; simp)
  have t1 (w) : star (insert t C) w =
      if w = y ∨ w = z then insert t (star C w) else star C w := by
    simp [star,filter_insert,ends_pair a b n]
  have deg (w) : (star (insert t C) w).card =
      if w = y then 2 else if w = z then 1 else (star C w).card := by
    rw [t1]
    have ot : t ∉ star C w := fun l => out (mem_filter.mp l).1
    by_cases h : w = y
    · subst w
      simp [card_insert_of_notMem ot,before]
    by_cases q : w = z
    · subst w
      simp [h,star_empty fresh]
    simp [h,q]
  refine ⟨fun w => by rw [deg]; split; decide; split; decide; exact p.thin w,m,?_,?_⟩
  · ext w
    rw [tip_iff,deg]
    split
    · subst w
      simp [n,p.ne.symm]
    split
    · subst w; simp
    next aa bb => simp [← tip_iff,p.boundary,aa,bb]
  intro H s h
  by_cases q : t ∈ H
  · refine ⟨z,tip_iff.mpr ?_⟩
    have u := card_le_card (star_sub s z)
    rw [deg,if_neg n.symm,if_pos rfl] at u
    exact le_antisymm u (card_pos.mpr ⟨t,mem_filter.mpr ⟨q,b⟩⟩)
  exact p.forest H (fun f hf => (mem_insert.mp (s hf)).resolve_left fun e => q (e ▸ hf)) h

/-- Stop at the last visit to S and erase loops. -/
lemma Access.extract {U : Finset (Edge k)} {S : Finset (Vertex k)}
    (p : Access D U y v) (start : y ∈ S) (out : v ∉ S) :
    ∃ z ∈ S, ∃ C ⊆ D, Segment C z v ∧
      (∀ w ∈ supportV C, w ∈ S → w = z) ∧
      ∀ w ∈ supportV C, w ∈ supportV U → w = v := by
  induction p with
  | start => exact (out start).elim
  | @step r w t _ off mt a b ih =>
    by_cases h : r ∈ S
    · have n : r ≠ w := fun e => out (e ▸ h)
      refine ⟨r,h,{t},singleton_subset_iff.mpr mt,.single a b n,?_,?_⟩
      · intro d m l
        rw [single_support,ends_pair a b n,mem_insert,mem_singleton] at m
        exact m.resolve_right fun eq => out (eq ▸ l)
      intro d m l
      rw [single_support,ends_pair a b n,mem_insert,mem_singleton] at m
      exact m.resolve_left fun eq => off (eq ▸ l)
    obtain ⟨z,m,C,s,P,source,target⟩ := ih h
    by_cases q : w = r
    · subst w; exact ⟨z,m,C,s,P,source,target⟩
    by_cases l : w ∈ supportV C
    · obtain ⟨L,R,left,_,eq,_,_⟩ := P.split l (fun e => out (e ▸ m)) q
      have ls : L ⊆ C := eq ▸ subset_union_left
      exact ⟨z,m,L,ls.trans s,left.flip,fun d h => source d (support_sub ls h),
        fun d h u => (off (target d (support_sub ls h) u ▸ u)).elim⟩
    refine ⟨z,m,insert t C,insert_subset mt s,P.extend a b l,?_,?_⟩
    · intro d m' l'
      rw [← singleton_union,support_union,single_support,ends_pair a b (Ne.symm q),
        mem_union,mem_insert,mem_singleton] at m'
      rcases m' with (rfl|rfl)|o
      · exact (h l').elim
      · exact (out l').elim
      exact source d o l'
    intro d m' l'
    rw [← singleton_union,support_union,single_support,ends_pair a b (Ne.symm q),
      mem_union,mem_insert,mem_singleton] at m'
    rcases m' with (rfl|rfl)|o
    · exact (off l').elim
    · rfl
    exact (off (target d o l' ▸ l')).elim

/-- A subdivision given by edge-disjoint paths in the host. -/
structure Grid (g : Fin k → Fin k → Prop) where
  X : Fin 3 → Vertex k
  Y : Fin 3 → Vertex k
  M : Fin 3 → Fin 3 → Finset (Edge k)
  seg : ∀ i j, Segment (M i j) (X i) (Y j)
  inc : ∀ i j, M i j ⊆ edges g
  uniq : ∀ i j a b t, t ∈ M i j → t ∈ M a b → i = a ∧ j = b

namespace Grid
variable (K : Grid g)

noncomputable def carrier := univ.biUnion fun i => univ.biUnion (K.M i)

lemma mem (t) : t ∈ K.carrier ↔ ∃ i j, t ∈ K.M i j := by simp [carrier]
lemma subset : K.carrier ⊆ edges g := by
  intro t m
  obtain ⟨i,j,h⟩ := (K.mem t).mp m
  exact K.inc i j h

/-- In a subcubic graph edge disjointness already rules out all unintended
meetings of these paths, including coincidence of two branch vertices. -/
lemma nine (sub : Subcubic g) : Nonempty (Nine K.carrier) := by
  obtain ⟨X,Y,M,seg,inc,uniq⟩ := K
  let D := univ.biUnion fun i => univ.biUnion (M i)
  have mem (t) : t ∈ D ↔ ∃ i j, t ∈ M i j := by simp [D]
  have ds : D ⊆ edges g := by
    intro t m
    obtain ⟨i,j,h⟩ := (mem t).mp m
    exact inc i j h
  have ins (i j) : M i j ⊆ D := fun t h => (mem t).mpr ⟨i,j,h⟩
  have deg := sub.star_bound ds
  choose A ha using fun i j => mem_supportV.mp (seg i j).first
  choose B hb using fun j i => mem_supportV.mp (seg i j).last
  have ma (i j) := (mem_filter.mp (ha i j)).1
  have mb (j i) := (mem_filter.mp (hb j i)).1
  have ia (i) : Function.Injective (A i) := by
    intro j b e
    exact (uniq i j i b _ (ma i j) (e.symm ▸ ma i b)).2
  have ib (j) : Function.Injective (B j) := by
    intro i a e
    exact (uniq i j a j _ (mb j i) (e.symm ▸ mb j a)).1
  have left (i) : star D (X i) = univ.image (A i) := by
    symm
    apply eq_of_subset_of_card_le
    · intro t m
      obtain ⟨j,_,rfl⟩ := mem_image.mp m
      exact star_sub (ins i j) _ (ha i j)
    rw [card_image_of_injective _ (ia i)]
    simpa using deg (X i)
  have right (j) : star D (Y j) = univ.image (B j) := by
    symm
    apply eq_of_subset_of_card_le
    · intro t m
      obtain ⟨i,_,rfl⟩ := mem_image.mp m
      exact star_sub (ins i j) _ (hb j i)
    rw [card_image_of_injective _ (ib j)]
    simpa using deg (Y j)
  have xi : Function.Injective X := by
    intro i a eq
    have m := star_sub (ins i 0) _ (ha i 0)
    rw [eq,left] at m
    obtain ⟨b,_,e⟩ := mem_image.mp m
    exact (uniq i 0 a b _ (ma i 0) (e ▸ ma a b)).1
  have yi : Function.Injective Y := by
    intro j b eq
    have m := star_sub (ins 0 j) _ (hb j 0)
    rw [eq,right] at m
    obtain ⟨a,_,e⟩ := mem_image.mp m
    exact (uniq 0 j a b _ (mb j 0) (e ▸ mb b a)).2
  let branch : Vertex 3 ↪ Vertex k := ⟨Sum.elim X Y,by
    rintro (i|j) (a|b) e
    · exact congrArg Sum.inl (xi e)
    · exact ((seg i b).ne e).elim
    · exact ((seg a j).ne e.symm).elim
    · exact congrArg Sum.inr (yi e)⟩
  have unique_end {i j v t} (sz : (star (M i j) v).card = 2)
      (m : t ∈ star D v) : t ∈ star (M i j) v := by
    obtain ⟨mt,hv⟩ := mem_filter.mp m
    obtain ⟨a,b,at'⟩ := (mem t).mp mt
    by_cases p : i = a ∧ j = b
    · obtain ⟨rfl,rfl⟩ := p
      exact mem_filter.mpr ⟨at',hv⟩
    exfalso
    have dx : v ≠ X a := by
      rintro rfl
      obtain ⟨s,h⟩ := card_pos.mp (show 0 < (star (M i j) (X a)).card by omega)
      have w := star_sub (ins i j) _ h
      rw [left] at w
      obtain ⟨l,_,e⟩ := mem_image.mp w
      have u := uniq i j a l _ (mem_filter.mp h).1 (e ▸ ma a l)
      have h1 := tip_iff.mp (show X i ∈ tips (M i j) by rw [(seg i j).boundary]; simp)
      rw [u.1] at h1
      rw [u.1] at sz
      omega
    have dy : v ≠ Y b := by
      rintro rfl
      obtain ⟨s,h⟩ := card_pos.mp (show 0 < (star (M i j) (Y b)).card by omega)
      have w := star_sub (ins i j) _ h
      rw [right] at w
      obtain ⟨l,_,e⟩ := mem_image.mp w
      have u := uniq i j l b _ (mem_filter.mp h).1 (e ▸ mb b l)
      have h1 := tip_iff.mp (show Y j ∈ tips (M i j) by rw [(seg i j).boundary]; simp)
      rw [u.2] at h1
      rw [u.2] at sz
      omega
    have other := (seg a b).two (edge_support at' hv) dx dy
    have dis : Disjoint (star (M i j) v) (star (M a b) v) :=
      disjoint_left.mpr fun s h q => p (uniq i j a b s (mem_filter.mp h).1 (mem_filter.mp q).1)
    have le := (card_le_card (union_subset (star_sub (ins i j) v)
      (star_sub (ins a b) v))).trans (deg v)
    rw [card_union_of_disjoint dis,sz,other] at le
    omega
  have chain (i j) {t f} (h : t ∈ M i j) (l : f ∈ M i j) : Linked D t f :=
    chain_of_forest (seg i j).thin (fun _ => (seg i j).ends_of_sub)
      (by rw [(seg i j).boundary]; exact card_le_two)
      (fun v sz => Subset.antisymm (fun _ => unique_end sz) (star_sub (ins i j) v)) h l
  refine ⟨⟨branch,Sum.elim A B,?_,?_,?_,fun i j => chain i j (ma i j) (mb j i),?_,?_⟩⟩
  · rintro ⟨i,j⟩ ⟨a,b⟩ e
    change A i j = A a b at e
    exact Prod.ext (uniq i j a b _ (ma i j) (e.symm ▸ ma a b)).1
      (uniq i j a b _ (ma i j) (e.symm ▸ ma a b)).2
  · rintro (i|j)
    · exact ia i
    exact ib j
  · rintro (i|j)
    · exact left i
    exact right j
  · intro t h
    obtain ⟨i,j,l⟩ := (mem t).mp h
    exact ⟨i,j,chain i j l (ma i j)⟩
  have turn (t) (h : t ∈ D) (v) (l : v ∈ ends t) : ∃ f ∈ star D v, f ≠ t := by
    obtain ⟨i,j,q⟩ := (mem t).mp h
    have big : 1 < (star D v).card := by
      by_cases p : v = X i
      · rw [p,left,card_image_of_injective _ (ia i)]; simp
      by_cases w : v = Y j
      · rw [w,right,card_image_of_injective _ (ib j)]; simp
      have s := card_le_card (star_sub (ins i j) v)
      rw [(seg i j).two (edge_support q l) p w] at s
      exact s
    exact exists_mem_ne big t
  intro t h
  obtain ⟨f,m,n⟩ := turn t h (.inl t.1) (by simp [ends])
  obtain ⟨u,b,c⟩ := turn t h (.inr t.2) (by simp [ends])
  refine ⟨⟨f,(mem_filter.mp m).1,n,?_⟩,u,(mem_filter.mp b).1,c,?_⟩
  · exact Eq.symm (by simpa [ends] using (mem_filter.mp m).2)
  exact Eq.symm (by simpa [ends] using (mem_filter.mp b).2)

end Grid

def threeItems {α : Type} (a b c : α) (i : Fin 3) : α :=
  if i = 0 then a else if i = 1 then b else c

lemma threeCases {p : Fin 3 → Prop} (a : p 0) (b : p 1) (c : p 2) : ∀ i, p i := by
  intro i
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl|rfl|rfl <;> assumption

lemma threeDistinct (ab : Disjoint C L) (ac : Disjoint C R) (bc : Disjoint L R) :
    ∀ i j t, t ∈ threeItems C L R i → t ∈ threeItems C L R j → i = j := by
  apply threeCases <;> apply threeCases
  · exact fun _ _ _ => rfl
  · exact fun _ l r => (disjoint_left.mp ab l r).elim
  · exact fun _ l r => (disjoint_left.mp ac l r).elim
  · exact fun _ l r => (disjoint_left.mp ab r l).elim
  · exact fun _ _ _ => rfl
  · exact fun _ l r => (disjoint_left.mp bc l r).elim
  · exact fun _ l r => (disjoint_left.mp ac r l).elim
  · exact fun _ l r => (disjoint_left.mp bc r l).elim
  exact fun _ _ _ => rfl

lemma single_meet {w : Vertex k} (h : ∀ v ∈ supportV C, v ∈ supportV L → v = w) :
    Disjoint C L := by
  apply disjoint_left.mpr
  intro t a b
  have eq (v) (m : v ∈ ends t) := h v (edge_support a m) (edge_support b m)
  exact Sum.inl_ne_inr ((eq (.inl t.1) (by simp [ends])).trans
    (eq (.inr t.2) (by simp [ends])).symm)

/-- A common stem is permitted. Its last vertex is the third branch
opposite the three selected points of the theta graph. -/
lemma outside_fan {e : Edge k} {U : Finset (Edge k)} {a b : Vertex k}
    (he : e ∈ edges g) (row : Sum.inl e.1 ∈ supportV U) (col : Sum.inr e.2 ∉ supportV U)
    (ha : a ∈ supportV U) (hb : b ∈ supportV U) (ab : a ≠ b)
    (ax : a ≠ .inl e.1) (bx : b ≠ .inl e.1)
    (pa : Access (edges (erase g e)) U (.inr e.2) a)
    (pb : Access (edges (erase g e)) U (.inr e.2) b) :
    ∃ z, ∃ M : Fin 3 → Finset (Edge k),
      (∀ i, Segment (M i) z (threeItems (.inl e.1) a b i)) ∧
      (∀ i, M i ⊆ edges g ∧ Disjoint (M i) U) ∧
      ∀ i j t, t ∈ M i → t ∈ M j → i = j := by
  let x : Vertex k := .inl e.1
  let y : Vertex k := .inr e.2
  have subset : edges (erase g e) ⊆ edges g := fun _ m =>
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2.1⟩
  have ya : a ≠ y := fun eq => col (show y ∈ supportV U from eq ▸ ha)
  obtain ⟨d,md,C,cs,P,_,toA⟩ := pa.extract (S := {y}) (mem_singleton_self _)
    (by simpa using ya)
  rw [mem_singleton] at md
  subst d
  have fresh : x ∉ supportV C := fun m => ax (toA _ m row).symm
  let T := insert e C
  have seg : Segment T x a :=
    (P.flip.extend (t := e) (by simp [ends,y]) (by simp [ends,x]) fresh).flip
  have ts : T ⊆ edges g := insert_subset he (cs.trans subset)
  have sup : supportV T = insert x (supportV C) := by
    change supportV (insert e C) = _
    rw [← singleton_union,support_union,single_support]
    have h : y ∈ supportV C := P.first
    ext v
    simp [ends,x,show Sum.inr e.2 ∈ supportV C from h]
  have meet (v) (m : v ∈ supportV T) (l : v ∈ supportV U) : v = x ∨ v = a := by
    rw [sup,mem_insert] at m
    exact m.imp_right fun q => toA v q l
  have off : Disjoint T U := by
    apply disjoint_left.mpr
    intro t mt h
    rcases mem_insert.mp mt with rfl|q
    · exact col (edge_support h (by simp [ends]))
    have dis : Disjoint C U := single_meet toA
    exact disjoint_left.mp dis q h
  have ot : b ∉ supportV T := fun h => ab ((meet b h hb).resolve_left bx).symm
  obtain ⟨z,m,R,rs,Q,fromT,toB⟩ := pb.extract (S := supportV T)
    (by rw [sup]; exact mem_insert_of_mem P.first) ot
  have ou : z ∉ supportV U := fun h => Q.ne (toB z Q.first h)
  obtain ⟨L,N,l,n,cov,dis,_⟩ := seg.split m (fun eq => ou (eq ▸ row)) (fun eq => ou (eq ▸ ha))
  have ls : L ⊆ T := cov ▸ subset_union_left
  have ns : N ⊆ T := cov ▸ subset_union_right
  have rt : Disjoint R T := single_meet fromT
  exact ⟨z,threeItems L N R,threeCases l n Q,
    threeCases ⟨ls.trans ts,off.mono_left ls⟩ ⟨ns.trans ts,off.mono_left ns⟩
      ⟨rs.trans subset,single_meet toB⟩,
    threeDistinct dis (rt.symm.mono_left ls) (rt.symm.mono_left ns)⟩

lemma fan_grid {U : Finset (Edge k)} (s : U ⊆ edges g)
    (x y z : Vertex k) (V : Fin 3 → Vertex k)
    (P Q : Fin 3 → Finset (Edge k))
    (path : ∀ j, Segment (P j) x y) (inside : ∀ j, P j ⊆ U)
    (apart : ∀ j b t, t ∈ P j → t ∈ P b → j = b)
    (mark : ∀ j, V j ∈ supportV (P j) ∧ V j ≠ x ∧ V j ≠ y)
    (outside : ∀ j, Segment (Q j) z (V j))
    (free : ∀ j, Q j ⊆ edges g ∧ Disjoint (Q j) U)
    (different : ∀ j b t, t ∈ Q j → t ∈ Q b → j = b) :
    Nonempty (Grid g) := by
  choose L R l r cover dis _ using fun j =>
    (path j).split (mark j).1 (mark j).2.1 (mark j).2.2
  have ls (j) : L j ⊆ P j := (cover j) ▸ subset_union_left
  have rs (j) : R j ⊆ P j := (cover j) ▸ subset_union_right
  have separate (j b) : Disjoint (L j) (R b) := by
    apply disjoint_left.mpr
    intro t m h
    obtain rfl := apart j b t (ls j m) (rs b h)
    exact disjoint_left.mp (dis j) m h
  refine ⟨threeItems x y z, V, threeItems L R Q, ?_, ?_, ?_⟩
  · exact threeCases (fun j => (l j).flip) (fun j => (r j).flip) outside
  · exact threeCases (fun j => (ls j).trans ((inside j).trans s))
      (fun j => (rs j).trans ((inside j).trans s)) (fun j => (free j).1)
  have lq (j b) := (free b).2.symm.mono_left ((ls j).trans (inside j))
  have rq (j b) := (free b).2.symm.mono_left ((rs j).trans (inside j))
  apply threeCases <;> intro j <;> apply threeCases
  · exact fun b t m h => ⟨rfl,apart j b t (ls j m) (ls b h)⟩
  · exact fun b _ m h => (disjoint_left.mp (separate j b) m h).elim
  · exact fun b _ m h => (disjoint_left.mp (lq j b) m h).elim
  · exact fun b _ m h => (disjoint_left.mp (separate b j) h m).elim
  · exact fun b t m h => ⟨rfl,apart j b t (rs j m) (rs b h)⟩
  · exact fun b _ m h => (disjoint_left.mp (rq j b) m h).elim
  · exact fun b _ m h => (disjoint_left.mp (lq b j) h m).elim
  · exact fun b _ m h => (disjoint_left.mp (rq b j) h m).elim
  exact fun b t m h => ⟨rfl,different j b t m h⟩

lemma Theta.segments (T : Theta F G) (n : x ≠ y) (bd : tips (F ∩ G) = {x,y}) :
    Segment (F ∩ G) x y ∧ Segment (F \ G) x y := by
  have mk {H : Finset (Edge k)} (s : H ⊆ F) (p : ¬ F ⊆ H)
      (t : tips H = {x,y}) : Segment H x y :=
    ⟨T.thinL.sub s,n,t,fun _ l m => card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2)
      (T.thinL.ends_of_part T.left (l.trans s) m (fun q => p (q.trans l))))⟩
  obtain ⟨t,h⟩ := T.diff
  obtain ⟨u,m⟩ := T.meet
  refine ⟨mk inter_subset_left (fun l => (mem_sdiff.mp h).2
    (mem_inter.mp (l (mem_sdiff.mp h).1)).2) bd,
    mk sdiff_subset (fun l => (mem_sdiff.mp (l (mem_inter.mp m).1)).2 (mem_inter.mp m).2) ?_⟩
  rw [← bd,← T.thinL.complement T.left.1 (inter_subset_left (s₁ := F) (s₂ := G))]
  congr 1
  ext f
  by_cases a : f ∈ F <;> simp [a]

lemma Theta.mark (_T : Theta F G) (bd : tips (F ∩ G) = {x,y})
    (a : v ∈ supportV F) (b : v ∉ supportV G) :
    v ∈ supportV (F \ G) ∧ v ≠ x ∧ v ≠ y := by
  have nt : v ∉ tips (F ∩ G) := fun m => b (support_sub inter_subset_right (tip_on m))
  rw [bd,mem_insert,mem_singleton,not_or] at nt
  obtain ⟨e,m⟩ := mem_supportV.mp a
  obtain ⟨q,w⟩ := mem_filter.mp m
  exact ⟨edge_support (mem_sdiff.mpr ⟨q,fun l => b (edge_support l w)⟩) w,nt⟩

/-- The two landing sites and the row of the missing edge split
the three arcs. Their three routes to a common junction complete K₃,₃. -/
theorem Fork.grid {e : Edge k} (T : Fork g e F G)
    (hk : 2 ≤ k) (el : Elementary (erase g e)) (sub : Subcubic g) (he : e ∈ edges g) :
    Nonempty (Grid g) := by
  obtain ⟨x,y,n,bd⟩ := card_eq_two.mp T.tip_count
  obtain ⟨p,q⟩ := T.toTheta.segments n bd
  have rev : tips (G ∩ F) = {x,y} := by rw [inter_comm,bd]
  have r := (T.toTheta.flip.segments n rev).2
  have center : (star (F ∩ G) (.inl e.1)).card = 2 := by
    obtain ⟨a,b,ne,pair⟩ := row_pair hk el sub (mem_filter.mp he).2
    have both (z) (h : z = a ∨ z = b) : (e.1,z) ∈ star (F ∩ G) (.inl e.1) :=
      mem_filter.mpr ⟨T.center _ (mem_filter.mpr ⟨mem_univ _,(pair z).mpr h⟩) rfl,
        by simp [ends]⟩
    exact le_antisymm (p.thin _) (one_lt_card.mpr ⟨_,both a (.inl rfl),_,both b (.inr rfl),
      fun eq => ne (congrArg Prod.snd eq)⟩)
  have row : Sum.inl e.1 ∈ supportV (F ∩ G) := mem_supportV.mpr (card_pos.mp (by omega))
  have tip : Sum.inl e.1 ∉ tips (F ∩ G) := by rw [tip_iff,center]; decide
  rw [bd,mem_insert,mem_singleton,not_or] at tip
  obtain ⟨a,af,ag,pa⟩ := T.leftEntry
  obtain ⟨b,bg,bf,pb⟩ := T.rightEntry
  rw [union_comm] at pb
  have fr := support_sub (show F ∩ G ⊆ F from inter_subset_left) row
  have gr := support_sub (show F ∩ G ⊆ G from inter_subset_right) row
  have onL := support_sub (show F ⊆ F ∪ G from subset_union_left)
  have onR := support_sub (show G ⊆ F ∪ G from subset_union_right)
  obtain ⟨z,M,m,off,u⟩ := outside_fan he (onL fr) T.outside (onL af) (onR bg)
    (fun eq => bf (eq ▸ af)) (fun eq => ag (eq ▸ gr)) (fun eq => bf (eq ▸ fr)) pa pb
  have s : F ∪ G ⊆ edges g := fun _ h => mem_filter.mpr
    ⟨mem_univ _,(mem_filter.mp (T.incl h)).2.1⟩
  apply fan_grid s x y z (threeItems (.inl e.1) a b)
    (threeItems (F ∩ G) (F \ G) (G \ F)) M (threeCases p q r) _ _ _ m off u
  · exact threeCases (inter_subset_left.trans subset_union_left)
      (sdiff_subset.trans subset_union_left) (sdiff_subset.trans subset_union_right)
  · exact threeDistinct (disjoint_left.mpr fun _ h l => (mem_sdiff.mp l).2 (mem_inter.mp h).2)
      (disjoint_left.mpr fun _ h l => (mem_sdiff.mp l).2 (mem_inter.mp h).1)
      (disjoint_left.mpr fun _ h l => (mem_sdiff.mp l).2 (mem_sdiff.mp h).1)
  exact threeCases ⟨row,tip⟩ (T.toTheta.mark bd af ag) (T.toTheta.flip.mark rev bg bf)

theorem Minimal.grid (h : Minimal g r) (d : Subcubic r) :
    Nonempty (Grid r) := by
  obtain ⟨e,m,_,_,_,a,_⟩ := h.choices
  obtain ⟨_,_,_,_,_,T⟩ := h.forks d e m a
  exact T.grid h.candidate.1 a.2.2.2 d m

end Subdivision


section Rerouting
variable {C D F G : Finset (Edge k)} {x y z v : Vertex k}

/-- Connectivity tested on all two-colourings of the vertices. -/
def Tied (C : Finset (Edge k)) (x y : Vertex k) :=
  ∀ p : Vertex k → Prop, (∀ t ∈ C, p (.inl t.1) ↔ p (.inr t.2)) → (p x ↔ p y)

lemma Tied.symm (h : Tied C x y) : Tied C y x := fun p a => (h p a).symm
lemma Tied.trans (h : Tied C x y) (l : Tied C y z) : Tied C x z :=
  fun p a => (h p a).trans (l p a)
lemma Tied.mono (h : Tied C x y) (s : C ⊆ D) : Tied D x y :=
  fun p a => h p (fun t m => a t (s m))

lemma Tied.edge {t} (m : t ∈ C) (a : x ∈ ends t) (b : y ∈ ends t) : Tied C x y := by
  intro p h
  simp only [ends,mem_insert,mem_singleton] at a b
  rcases a with rfl|rfl <;> rcases b with rfl|rfl
  · rfl
  · exact h t m
  · exact (h t m).symm
  rfl

lemma Linked.tied {e f} (l : Linked C e f) (m : e ∈ C) :
    ∀ x ∈ ends e, ∀ y ∈ ends f, Tied C x y := by
  induction l with
  | refl => exact fun _ a _ b => Tied.edge m a b
  | @step f t v _ pair ih =>
    have a := mem_filter.mp (show f ∈ star C v by rw [pair]; simp)
    have b := mem_filter.mp (show t ∈ star C v by rw [pair]; simp)
    exact fun _ h _ q => (ih _ h v a.2).trans (Tied.edge b.1 b.2 q)

lemma Segment.tied (P : Segment C x y) {a b} (ha : a ∈ supportV C)
    (hb : b ∈ supportV C) : Tied C a b := by
  obtain ⟨e,m⟩ := mem_supportV.mp ha
  obtain ⟨f,l⟩ := mem_supportV.mp hb
  obtain ⟨u,w⟩ := mem_filter.mp m
  obtain ⟨q,r⟩ := mem_filter.mp l
  have p := chain_of_forest P.thin (fun _ => P.ends_of_sub)
    (by rw [P.boundary]; exact card_le_two) (D := C) (fun _ _ => rfl) u q
  exact p.tied u _ w _ r

lemma Tied.access (h : Tied C x y) : Access C ∅ x y := by
  apply (h (Access C ∅ x) ?_).mp .start
  intro t m
  exact ⟨fun p => p.step (by simp [supportV]) m (by simp [ends]) (by simp [ends]),
    fun p => p.step (by simp [supportV]) m (by simp [ends]) (by simp [ends])⟩

lemma Tied.segment (h : Tied C x y) (n : x ≠ y) : ∃ F ⊆ C, Segment F x y := by
  obtain ⟨z,m,F,s,l,_⟩ := h.access.extract (S := {x}) (mem_singleton_self _)
    (by simpa using n.symm)
  rw [mem_singleton] at m
  exact ⟨F,s,m ▸ l⟩

lemma Tied.erase (h : Tied C x y) (s : F ⊆ C) (free : Bridgeless F) {e : Edge k} (me : e ∈ F) :
    Tied (C.erase e) x y := by
  intro p a
  apply h p
  intro t m
  by_cases n : t = e
  · subst t
    by_contra u
    let X := univ.filter fun i => p (.inl i)
    let Y := univ.filter fun j => p (.inr j)
    have cross (t) : crosses X Y t ↔ ¬ (p (.inl t.1) ↔ p (.inr t.2)) := by
      simp [crosses,X,Y]
    obtain ⟨f,l,b,c⟩ := free X Y e me ((cross e).mpr u)
    exact (cross f).mp c (a f (mem_erase.mpr ⟨b,s l⟩))
  exact a t (mem_erase.mpr ⟨n,m⟩)

lemma star_add (s : F ⊆ C) (t : G ⊆ C) (d : Disjoint F G) (v : Vertex k) :
    (star F v).card + (star G v).card ≤ (star C v).card := by
  have dis : Disjoint (star F v) (star G v) :=
    d.mono (filter_subset ..) (filter_subset ..)
  rw [← card_union_of_disjoint dis]
  exact card_le_card (union_subset (star_sub s v) (star_sub t v))

/-- Three distinct terminals of degree at most one in a connected piece
give three disjoint paths with one common starting point. -/
lemma tripod (Y : Fin 3 → Vertex k) (inj : Function.Injective Y)
    (tied : ∀ j b, Tied C (Y j) (Y b)) (deg : ∀ j, (star C (Y j)).card ≤ 1) :
    ∃ z, ∃ M : Fin 3 → Finset (Edge k), (∀ j, Segment (M j) z (Y j)) ∧
      (∀ j, M j ⊆ C) ∧ ∀ i j t, t ∈ M i → t ∈ M j → i = j := by
  have ne {i j} (n : i ≠ j) : Y i ≠ Y j := fun e => n (inj e)
  obtain ⟨P,s,p⟩ := (tied 0 1).segment (ne (by decide))
  have out : Y 2 ∉ supportV P := by
    intro m
    have l := (card_le_card (star_sub s (Y 2))).trans (deg 2)
    rw [p.two m (ne (by decide)) (ne (by decide))] at l
    omega
  obtain ⟨z,m,Q,t,q,only,_⟩ := (tied 0 2).access.extract p.first out
  have d : Disjoint Q P := single_meet only
  have off (j) : z ≠ Y j := by
    intro eq
    have a := card_pos.mpr (mem_supportV.mp m)
    have b := card_pos.mpr (mem_supportV.mp q.first)
    have l := star_add t s d z
    have u := deg j
    rw [← eq] at u
    omega
  obtain ⟨L,R,l,r,cov,dis,_⟩ := p.split m (off 0) (off 1)
  have ls : L ⊆ P := cov ▸ subset_union_left
  have rs : R ⊆ P := cov ▸ subset_union_right
  refine ⟨z,threeItems L R Q,?_,threeCases (ls.trans s) (rs.trans s) t,
    threeDistinct dis (d.symm.mono_left ls) (d.symm.mono_left rs)⟩
  exact threeCases l r q

lemma Tied.on (h : Tied C x y) (n : x ≠ y) : x ∈ supportV C := by
  obtain ⟨_,s,p⟩ := h.segment n
  exact support_sub s p.first

/-- Three edge-disjoint connected sets each spanning the same three vertices
suffice. Subcubicity forces each terminal to have degree one in each set. -/
lemma grid_of_trees (sub : Subcubic g) (Y : Fin 3 → Vertex k) (inj : Function.Injective Y)
    (A : Fin 3 → Finset (Edge k)) (s : ∀ i, A i ⊆ edges g)
    (tied : ∀ i j b, Tied (A i) (Y j) (Y b))
    (dis : ∀ i a, i ≠ a → Disjoint (A i) (A a)) :
    ∃ K : Grid g, ∀ t ∈ K.carrier, ∃ i, t ∈ A i := by
  have bound (i j) : (star (A i) (Y j)).card ≤ 1 := by
    let J := (univ : Finset (Fin 3)).erase i
    have count : J.card = 2 := by simp [J]
    obtain ⟨a,b,n,pair⟩ := card_eq_two.mp count
    have ma : a ∈ J := by rw [pair]; simp
    have mb : b ∈ J := by rw [pair]; simp
    have both : Disjoint (A i) (A a ∪ A b) :=
      disjoint_union_right.mpr ⟨dis i a (mem_erase.mp ma).1.symm,dis i b (mem_erase.mp mb).1.symm⟩
    have pos (l) : 0 < (star (A l) (Y j)).card := by
      obtain ⟨w,_,d⟩ := exists_mem_ne (show 1 < (univ : Finset (Fin 3)).card by simp) j
      exact card_pos.mpr (mem_supportV.mp ((tied l j w).on (fun e => d (inj e).symm)))
    have h := (star_add (s i) (union_subset (s a) (s b)) both (Y j)).trans
      (sub.star_bound Subset.rfl _)
    have u := star_add (subset_union_left (s₂ := A b)) (subset_union_right (s₁ := A a))
      (dis a b n) (Y j)
    have := pos a
    have := pos b
    omega
  choose X M seg inc uniq using fun i => tripod Y inj (tied i) (bound i)
  let K : Grid g := ⟨X,Y,M,seg,fun i j => (inc i j).trans (s i),by
    intro i j a b t h l
    obtain rfl : i = a := by_contra fun n =>
      disjoint_left.mp (dis i a n) (inc i j h) (inc a b l)
    exact ⟨rfl,uniq i j b t h l⟩⟩
  refine ⟨K,?_⟩
  intro t h
  obtain ⟨i,j,m⟩ := (K.mem t).mp h
  exact ⟨i,inc i j m⟩

/-- No row can contain a circuit, even after enlargement by unused edges.
Otherwise delete a planarizing edge of that circuit and rebuild K₃,₃. -/
theorem Minimal.three_forests (h : Minimal g r) (d : Subcubic r)
    (Y : Fin 3 → Vertex n) (inj : Function.Injective Y)
    (A : Fin 3 → Finset (Edge n)) (s : ∀ i, A i ⊆ edges r)
    (tied : ∀ i j b, Tied (A i) (Y j) (Y b))
    (dis : ∀ i a, i ≠ a → Disjoint (A i) (A a))
    (i : Fin 3) {F} (l : F ⊆ A i) (free : Bridgeless F) : ¬ F.Nonempty := by
  intro ne
  obtain ⟨e,m,_,_,_,good,_⟩ := h.noMagic h.noCut
    (fun _ a => (mem_filter.mp (s i (l a))).2) free ne
  let B := fun j => (A j).erase e
  have sub (j) : B j ⊆ A j := erase_subset ..
  have keep (j a b) : Tied (B j) (Y a) (Y b) := by
    by_cases p : j = i
    · subst j
      exact (tied i a b).erase l free m
    exact (tied j a b).mono fun t mt => mem_erase.mpr
      ⟨fun eq => disjoint_left.mp (dis j i p) (eq ▸ mt) (l m),mt⟩
  obtain ⟨K,inc⟩ := grid_of_trees d Y inj B (fun j => (sub j).trans (s j)) keep
    (fun a b p => (dis a b p).mono (sub a) (sub b))
  obtain ⟨N⟩ := K.nine d
  obtain ⟨j,q⟩ := inc e (hits h.candidate.1 d good.2.2.2 good.1 K.subset N)
  exact (mem_erase.mp q).1 rfl

/-- Two disjoint connections between distinct points contain a circuit.
Toggle one endpoint in any cut isolating the first edge of a simple path. -/
lemma Tied.loop (a : Tied C x y) (b : Tied D x y) (n : x ≠ y) (d : Disjoint C D) :
    ∃ F ⊆ C ∪ D, F.Nonempty ∧ Bridgeless F := by
  obtain ⟨L,s,p⟩ := b.segment n
  have one : (star L x).card = 1 := tip_iff.mp (by rw [p.boundary]; simp)
  obtain ⟨e,pair⟩ := card_eq_one.mp one
  obtain ⟨m,l⟩ := mem_filter.mp (show e ∈ star L x by rw [pair]; simp)
  rcases circuit_or_cut (C ∪ D) e (mem_union_right _ (s m)) with ⟨F,i,h,u⟩|⟨X,Y,c,w⟩
  · exact ⟨F,i,⟨e,h⟩,u⟩
  let f : Vertex k → Prop := Sum.elim (· ∈ X) (· ∈ Y)
  have same := a f (fun t mt => by_contra fun q =>
    disjoint_left.mp d ((w t (mem_union_left D mt) q) ▸ mt) (s m))
  have diff := p.tied p.first p.last (fun v => f v ↔ v ≠ x) (by
    intro t mt
    by_cases eq : t = e
    · subst t
      change ¬ (f (.inl e.1) ↔ f (.inr e.2)) at c
      simp only [ends,mem_insert,mem_singleton] at l
      rcases l with rfl|rfl <;> simp <;> tauto
    have no : x ∉ ends t := fun h =>
      eq (mem_singleton.mp (pair ▸ (show t ∈ star L x from mem_filter.mpr ⟨mt,h⟩)))
    have h : f (.inl t.1) ↔ f (.inr t.2) :=
      by_contra fun q => eq (w t (mem_union_right C (s mt)) q)
    have u : Sum.inl t.1 ≠ x := fun eq => no (by simp [ends,← eq])
    have v : Sum.inr t.2 ≠ x := fun eq => no (by simp [ends,← eq])
    simpa [u,v] using h)
  simp [n.symm] at diff
  tauto

namespace Grid
variable (K : Grid g)

def flip : Grid g := ⟨K.Y,K.X,fun i j => K.M j i,fun i j => (K.seg j i).flip,
  fun i j => K.inc j i,fun i j a b t h l => (K.uniq j i b a t h l).symm⟩

lemma flip_carrier : K.flip.carrier = K.carrier := by
  ext t
  rw [K.flip.mem,K.mem]
  exact ⟨fun ⟨i,j,m⟩ => ⟨j,i,m⟩,fun ⟨i,j,m⟩ => ⟨j,i,m⟩⟩

noncomputable def arm (i) := univ.biUnion (K.M i)
lemma arm_mem (i t) : t ∈ K.arm i ↔ ∃ j, t ∈ K.M i j := by simp [arm]
lemma arm_sub (i) : K.arm i ⊆ K.carrier := by
  intro t m
  exact (K.mem t).mpr ⟨i,(K.arm_mem i t).mp m⟩
lemma arm_inc (i j) : K.M i j ⊆ K.arm i := fun t m => (K.arm_mem i t).mpr ⟨j,m⟩
lemma arm_dis (i a) (n : i ≠ a) : Disjoint (K.arm i) (K.arm a) := by
  apply disjoint_left.mpr
  intro t m l
  obtain ⟨j,u⟩ := (K.arm_mem i t).mp m
  obtain ⟨b,h⟩ := (K.arm_mem a t).mp l
  exact n (K.uniq i j a b t u h).1

lemma from_center (i j) (h : v ∈ supportV (K.M i j)) : Tied (K.arm i) (K.X i) v :=
  ((K.seg i j).tied (K.seg i j).first h).mono (K.arm_inc i j)

lemma full (sub : Subcubic g) (i) :
    star (edges g) (K.X i) = star (K.arm i) (K.X i) := by
  symm
  apply eq_of_subset_of_card_le (star_sub ((K.arm_sub i).trans K.subset) _)
  choose A m using fun j => mem_supportV.mp (K.seg i j).first
  have inj : Function.Injective A := by
    intro j b e
    exact (K.uniq i j i b _ (mem_filter.mp (m j)).1 (e.symm ▸ (mem_filter.mp (m b)).1)).2
  have l : univ.image A ⊆ star (K.arm i) (K.X i) := by
    intro t h
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact star_sub (K.arm_inc i j) _ (m j)
  have h := card_le_card l
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin] at h
  exact (sub.star_bound Subset.rfl _).trans h

lemma injective (sub : Subcubic g) : Function.Injective K.X := by
  intro i a e
  obtain ⟨t,m⟩ := mem_supportV.mp (K.seg i 0).first
  have h := star_sub (K.inc i 0) _ m
  rw [e,K.full sub] at h
  exact by_contra fun q => disjoint_left.mp (K.arm_dis i a q)
    (K.arm_inc i 0 (mem_filter.mp m).1) (mem_filter.mp h).1

end Grid

namespace Grid
variable (K : Grid r)

lemma forest (h : Minimal g r) (d : Subcubic r) (i)
    {F} (l : F ⊆ K.arm i ∪ (edges r \ K.carrier)) (free : Bridgeless F) : ¬ F.Nonempty := by
  let A := fun a => K.arm a ∪ (if a = i then edges r \ K.carrier else ∅)
  have inc (a) : K.arm a ⊆ A a := subset_union_left
  have s (a) : A a ⊆ edges r := union_subset ((K.arm_sub a).trans K.subset)
    (by split; exact sdiff_subset; exact empty_subset _)
  have path (a j) := (K.from_center a j (K.seg a j).last).mono (inc a)
  have dis (a b) (n : a ≠ b) : Disjoint (A a) (A b) := by
    apply disjoint_left.mpr
    intro t m u
    have test (a) : t ∈ A a ↔ t ∈ K.arm a ∨ a = i ∧ t ∈ edges r ∧ t ∉ K.carrier := by
      by_cases p : a = i <;> simp [A,p]
    rw [test] at m u
    rcases m with m|m <;> rcases u with u|u
    · exact disjoint_left.mp (K.arm_dis a b n) m u
    · exact u.2.2 (K.arm_sub a m)
    · exact m.2.2 (K.arm_sub b u)
    exact n (m.1.trans u.1.symm)
  exact h.three_forests d K.Y (K.flip.injective d) A s
    (fun a j b => (path a j).symm.trans (path a b)) dis i (by simpa [A] using l) free

lemma separate (h : Minimal g r) (d : Subcubic r) (i j b) {x y}
    (m : x ∈ supportV (K.M i j)) (u : y ∈ supportV (K.M i b))
    (p : Tied (edges r \ K.carrier) x y) : x = y := by
  by_contra n
  have w := (K.from_center i j m).symm.trans (K.from_center i b u)
  obtain ⟨F,l,ne,free⟩ := w.loop p n (disjoint_sdiff.mono_left (K.arm_sub i))
  exact K.forest h d i l free ne

/-- No outside component joins paths incident at a branch on either side. -/
theorem independent (h : Minimal g r) (d : Subcubic r) {i j a b x y}
    (m : x ∈ supportV (K.M i j)) (u : y ∈ supportV (K.M a b))
    (p : Tied (edges r \ K.carrier) x y) (n : x ≠ y) : i ≠ a ∧ j ≠ b := by
  constructor
  · rintro rfl
    exact n (K.separate h d i j b m u p)
  rintro rfl
  exact n (K.flip.separate h d j i a m u (by rw [K.flip_carrier]; exact p))

end Grid

lemma Tied.endpoint {e : Edge k} (m : e ∈ C) : Tied C (.inl e.1) (.inr e.2) :=
  fun _ h => h e m

lemma Tied.refl (C : Finset (Edge k)) (x : Vertex k) : Tied C x x := fun _ _ => Iff.rfl

/-- Starting from either endpoint of an edge outside a fixed subgraph,
one can always reach that subgraph without using the chosen edge, provided
it is a bridge in the complement and the whole graph has no bridges. -/
lemma bridge_exit (br : Bridgeless C) (D : Finset (Edge k)) {e : Edge k}
    (m : e ∈ C \ D) (X Y : Finset (Fin k)) (c : crosses X Y e)
    (alone : ∀ t ∈ C \ D, crosses X Y t → t = e) :
    ∃ x ∈ supportV D, ∃ y ∈ supportV D, x ≠ y ∧ Tied (C \ D) x y ∧
      Tied (C \ D) (.inl e.1) x ∧
      ∀ F ⊆ C \ D, Tied F x y → e ∈ F := by
  let W := (C \ D).erase e
  let a : Vertex k := .inl e.1
  let b : Vertex k := .inr e.2
  have no : ¬ Tied W a b := by
    intro p
    apply c
    apply p (Sum.elim (· ∈ X) (· ∈ Y))
    intro t h
    exact by_contra fun q => (mem_erase.mp h).1 (alone t (mem_erase.mp h).2 q)
  have reach {v w} (p : Tied (C.erase e) v w) (n : ¬ Tied W v w) :
      ∃ x ∈ supportV D, Tied W v x := by
    by_contra! none
    apply n
    apply (p (Tied W v) ?_).mp (.refl W v)
    intro t mt
    by_cases u : t ∈ D
    · exact iff_of_false (none _ (edge_support u (by simp [ends])))
        (none _ (edge_support u (by simp [ends])))
    have link := Tied.endpoint (show t ∈ W from mem_erase.mpr
      ⟨(mem_erase.mp mt).1,mem_sdiff.mpr ⟨(mem_erase.mp mt).2,u⟩⟩)
    exact ⟨fun h => h.trans link,fun h => h.trans link.symm⟩
  have path : Tied (C.erase e) a b :=
    (Tied.endpoint (mem_sdiff.mp m).1).erase Subset.rfl br (mem_sdiff.mp m).1
  obtain ⟨x,hx,p⟩ := reach path no
  obtain ⟨y,hy,q⟩ := reach path.symm (fun t => no t.symm)
  have s : W ⊆ C \ D := erase_subset ..
  refine ⟨x,hx,y,hy,fun eq => no ((eq ▸ p : Tied W a y).trans q.symm),
    ((p.symm.mono s).trans (.endpoint m)).trans (q.mono s),p.mono s,?_⟩
  intro F l tie
  by_contra out
  have sub : F ⊆ W := fun t mt => mem_erase.mpr ⟨fun eq => out (eq ▸ mt),l mt⟩
  exact no ((p.trans (tie.mono sub)).trans q.symm)

namespace Grid
variable (K : Grid r)

lemma locate {x} (m : x ∈ supportV K.carrier) :
    ∃ i j, x ∈ supportV (K.M i j) := by
  obtain ⟨t,l⟩ := mem_supportV.mp m
  obtain ⟨i,j,q⟩ := (K.mem t).mp (mem_filter.mp l).1
  exact ⟨i,j,edge_support q (mem_filter.mp l).2⟩

lemma outside_branch (d : Subcubic r) {x} (m : x ∈ supportV (edges r \ K.carrier)) (i) :
    x ≠ K.X i := by
  rintro rfl
  obtain ⟨t,l⟩ := mem_supportV.mp m
  have a := mem_sdiff.mp (mem_filter.mp l).1
  have b := star_sub (show edges r \ K.carrier ⊆ edges r from sdiff_subset) _ l
  rw [K.full d] at b
  exact a.2 (K.arm_sub i (mem_filter.mp b).1)

lemma outside_column (d : Subcubic r) {x} (m : x ∈ supportV (edges r \ K.carrier)) (j) :
    x ≠ K.Y j := K.flip.outside_branch d (by rw [K.flip_carrier]; exact m) j

/-- Each edge outside the grid belongs to a forest. Cutting it gives
two shores, each with access to the grid. -/
lemma extra (h : Minimal g r) (d : Subcubic r) (ne : K.carrier ≠ edges r) :
    ∃ i j a b x y, x ∈ supportV (K.M i j) ∧ y ∈ supportV (K.M a b) ∧
      x ≠ y ∧ Tied (edges r \ K.carrier) x y ∧ i ≠ a ∧ j ≠ b := by
  obtain ⟨e,m⟩ := sdiff_nonempty.mpr (show ¬ edges r ⊆ K.carrier from
    fun s => ne (Subset.antisymm K.subset s))
  rcases circuit_or_cut _ e m with ⟨F,l,u,b⟩|⟨X,Y,c,alone⟩
  · exact (K.forest h d 0 (l.trans subset_union_right) b ⟨e,u⟩).elim
  obtain ⟨x,p,y,q,n,w,_⟩ := bridge_exit (all_bridgeless h.candidate.1 h.candidate.2.1)
    K.carrier m X Y c alone
  obtain ⟨i,j,l⟩ := K.locate p
  obtain ⟨a,b,u⟩ := K.locate q
  exact ⟨i,j,a,b,x,y,l,u,n,w,K.independent h d l u w n⟩

end Grid

/-- A set of edges spanning three terminals via a common centre. -/
def SpansThree (C : Finset (Edge k)) (a b c : Vertex k) :=
  ∀ i j, Tied C (threeItems a b c i) (threeItems a b c j)

lemma SpansThree.make {a b c} (h : Tied C v a) (p : Tied D v b) (q : Tied F v c) :
    SpansThree (C ∪ D ∪ F) a b c := by
  have all : ∀ i, Tied (C ∪ D ∪ F) v (threeItems a b c i) :=
    threeCases (h.mono (subset_union_left.trans subset_union_left))
      (p.mono (subset_union_right.trans subset_union_left)) (q.mono subset_union_right)
  exact fun i j => (all i).symm.trans (all j)

lemma Tied.join (h : Tied C x y) (p : Tied D y z) : Tied (C ∪ D) x z :=
  (h.mono subset_union_left).trans (p.mono subset_union_right)

lemma inject_three {a b c : Vertex k} (p : a ≠ b) (q : a ≠ c) (r : b ≠ c) :
    Function.Injective (threeItems a b c) := by
  change ∀ i j, threeItems a b c i = threeItems a b c j → i = j
  apply threeCases <;> apply threeCases
  · exact fun _ => rfl
  · exact fun h => (p h).elim
  · exact fun h => (q h).elim
  · exact fun h => (p h.symm).elim
  · exact fun _ => rfl
  · exact fun h => (r h).elim
  · exact fun h => (q h.symm).elim
  · exact fun h => (r h.symm).elim
  exact fun _ => rfl

def Silent (g : Fin k → Fin k → Prop) (C : Finset (Edge k)) :=
  ∀ t ∈ C, ¬ Good g t

lemma silent_of_three (hk : 2 ≤ k) (sub : Subcubic g)
    {a b c : Vertex k} (inj : Function.Injective (threeItems a b c))
    (f : SpansThree C a b c) (l : SpansThree D a b c) (u : SpansThree F a b c)
    (s : C ⊆ edges g) (t : D ⊆ edges g) (w : F ⊆ edges g)
    (cd : Disjoint C D) (cf : Disjoint C F) (df : Disjoint D F)
    (gc : Disjoint G C) (gd : Disjoint G D) (gf : Disjoint G F) : Silent g G := by
  let A := threeItems C D F
  have dis (i j) (n : i ≠ j) : Disjoint (A i) (A j) := disjoint_left.mpr
    fun e p q => n (threeDistinct cd cf df i j e p q)
  obtain ⟨K,inc⟩ := grid_of_trees sub _ inj A (threeCases s t w) (threeCases f l u) dis
  obtain ⟨N⟩ := K.nine sub
  intro e m good
  obtain ⟨i,mi⟩ := inc _ (hits hk sub good.2.2.2 good.1 K.subset N)
  have off : ∀ i, Disjoint G (A i) := threeCases gc gd gf
  exact disjoint_left.mp (off i) m mi

lemma Segment.connect (p : Segment C x y) : Tied C x y := p.tied p.first p.last

namespace Grid
variable (K : Grid r) {i j a b c f : Fin 3} {x y : Vertex n}

lemma apart (i j a b) (u : i ≠ a ∨ j ≠ b) : Disjoint (K.M i j) (K.M a b) :=
  disjoint_left.mpr fun t p q => u.elim (fun l => l (K.uniq i j a b t p q).1)
    (fun l => l (K.uniq i j a b t p q).2)

lemma away (i j) : Disjoint (K.M i j) (edges r \ K.carrier) :=
  disjoint_sdiff.mono_left ((K.arm_inc i j).trans (K.arm_sub i))

lemma split_at (d : Subcubic r) (m : x ∈ supportV (K.M i j))
    (u : x ∈ supportV (edges r \ K.carrier)) :
    ∃ L R, Tied L (K.X i) x ∧ Tied R x (K.Y j) ∧
      L ⊆ K.M i j ∧ R ⊆ K.M i j ∧ Disjoint L R := by
  obtain ⟨L,R,l,p,h,w,_⟩ := (K.seg i j).split m (K.outside_branch d u i) (K.outside_column d u j)
  exact ⟨L,R,l.flip.connect,p.connect,h ▸ subset_union_left,h ▸ subset_union_right,w⟩

lemma cross_silent (hk : 2 ≤ n) (d : Subcubic r)
    (ia : i ≠ a) (ic : i ≠ c) (ac : a ≠ c) (jb : j ≠ b) (jf : j ≠ f) (bf : b ≠ f)
    (m : x ∈ supportV (K.M i j)) (u : y ∈ supportV (K.M a b))
    (nxy : x ≠ y) (p : Tied (edges r \ K.carrier) x y) :
    Silent r (K.M i b) := by
  obtain ⟨By,yb,ly,ry,sBy,syb,dy⟩ := K.split_at d u (p.symm.on nxy.symm)
  obtain ⟨Ax,xa,lx,_,sAx,_,_⟩ := K.split_at d m (p.on nxy)
  have inj := inject_three (K.outside_column d (p.symm.on nxy.symm) j).symm
    (show K.Y j ≠ K.Y f from fun eq => jf (K.flip.injective d eq))
    (K.outside_column d (p.symm.on nxy.symm) f)
  apply silent_of_three hk d inj
    (SpansThree.make (K.seg a j).connect ly (K.seg a f).connect)
    (SpansThree.make (K.seg c j).connect ((K.seg c b).connect.join ry.symm) (K.seg c f).connect)
    (SpansThree.make (K.seg i j).connect (lx.join p) (K.seg i f).connect)
  all_goals simp only [union_subset_iff,disjoint_union_left,disjoint_union_right]
  all_goals repeat' apply And.intro
  all_goals try assumption
  all_goals try exact K.inc _ _
  all_goals try exact sdiff_subset
  all_goals try exact sAx.trans (K.inc _ _)
  all_goals try exact sBy.trans (K.inc _ _)
  all_goals try exact syb.trans (K.inc _ _)
  all_goals try apply Disjoint.mono_left sBy
  all_goals try apply Disjoint.mono_left syb
  all_goals try apply Disjoint.mono_right sAx
  all_goals try apply Disjoint.mono_right sBy
  all_goals try apply Disjoint.mono_right syb
  all_goals first
    | exact K.away _ _
    | exact (K.away _ _).symm
    | apply K.apart; first | left; assumption | right; assumption | left; exact Ne.symm (by assumption) | right; exact Ne.symm (by assumption)

lemma opposite_silent (hk : 2 ≤ n) (d : Subcubic r)
    (ia : i ≠ a) (ic : i ≠ c) (ac : a ≠ c) (jb : j ≠ b) (jf : j ≠ f) (bf : b ≠ f)
    (m : x ∈ supportV (K.M i j)) (u : y ∈ supportV (K.M a b))
    (nxy : x ≠ y) (p : Tied (edges r \ K.carrier) x y) :
    Silent r (K.M c f) := by
  obtain ⟨Ax,xa,lx,rx,sAx,sxa,dx⟩ := K.split_at d m (p.on nxy)
  obtain ⟨By,yb,ly,ry,sBy,syb,dy⟩ := K.split_at d u (p.symm.on nxy.symm)
  have inj := inject_three (K.seg a b).ne (K.outside_branch d (p.on nxy) a).symm
    (K.outside_column d (p.on nxy) b).symm
  apply silent_of_three hk d inj
    (SpansThree.make ((K.seg i f).connect.join (K.seg a f).flip.connect)
      (K.seg i b).connect lx)
    (SpansThree.make (K.seg a j).flip.connect
      ((K.seg c j).flip.connect.join (K.seg c b).connect) rx.symm)
    (SpansThree.make ly.symm ry p.symm)
  all_goals simp only [union_subset_iff,disjoint_union_left,disjoint_union_right]
  all_goals repeat' apply And.intro
  all_goals try assumption
  all_goals try exact sxa.trans (K.inc _ _)
  all_goals try exact K.inc _ _
  all_goals try exact sdiff_subset
  all_goals try exact sAx.trans (K.inc _ _)
  all_goals try exact sBy.trans (K.inc _ _)
  all_goals try exact syb.trans (K.inc _ _)
  all_goals try apply Disjoint.mono_left sAx
  all_goals try apply Disjoint.mono_right sAx
  all_goals try apply Disjoint.mono_right sBy
  all_goals try apply Disjoint.mono_right syb
  all_goals try apply Disjoint.mono_right sxa
  all_goals try apply Disjoint.mono_left sxa
  all_goals first
    | exact K.away _ _
    | exact (K.away _ _).symm
    | apply K.apart; first | left; assumption | right; assumption | left; exact Ne.symm (by assumption) | right; exact Ne.symm (by assumption)

/-- Two perfect matchings of the branch graph made entirely out of
paths containing no planarizing deletion would form a forbidden circuit. -/
lemma unique_matching (h : Minimal g r) {σ τ : Perm (Fin 3)}
    (s : ∀ i, Silent r (K.M i (σ i))) (t : ∀ i, Silent r (K.M i (τ i))) : σ = τ := by
  apply Equiv.ext
  intro i
  by_contra diff
  let B := (edges r).filter (fun e => ¬ Good r e)
  let P := K.M i (σ i)
  let C := B \ P
  have inc (j) : K.M j (τ j) ⊆ C := by
    intro e m
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨K.inc j _ m,t j e m⟩,?_⟩
    intro l
    obtain ⟨rfl,eq⟩ := K.uniq i _ j _ e l m
    exact diff eq
  have other (j) (n : j ≠ i) : K.M j (σ j) ⊆ C := fun e m => mem_sdiff.mpr
    ⟨mem_filter.mpr ⟨K.inc j _ m,s j e m⟩,fun l => n (K.uniq j _ i _ e m l).1⟩
  have recon : Tied C (K.X i) (K.Y (σ i)) := by
    intro p a
    let f := fun j => if p (K.Y j) then 1 else (0 : ℕ)
    have eq : ∑ j, f (σ j) = ∑ j, f (τ j) := (Equiv.sum_comp σ f).trans (Equiv.sum_comp τ f).symm
    have e : ∑ j ∈ univ.erase i, f (σ j) = ∑ j ∈ univ.erase i, f (τ j) := by
      apply sum_congr rfl
      intro j m
      have q := ((K.seg j (σ j)).connect.mono (other j (mem_erase.mp m).1)) p a
      have u := ((K.seg j (τ j)).connect.mono (inc j)) p a
      simp only [f,← q,← u]
    rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add _ (fun j => f (τ j)) (mem_univ i),e] at eq
    have same := Nat.add_left_cancel eq
    have u := ((K.seg i (τ i)).connect.mono (inc i)) p a
    rw [u]
    by_cases l : p (K.Y (σ i)) <;> by_cases w : p (K.Y (τ i)) <;> simp [f,l,w] at same ⊢
  obtain ⟨F,l,ne,free⟩ := (K.seg i (σ i)).connect.loop recon (K.seg i _).ne disjoint_sdiff
  have sub : P ∪ C ⊆ B := union_subset (fun e m => mem_filter.mpr
    ⟨K.inc i _ m,s i e m⟩) sdiff_subset
  obtain ⟨e,m,_,_,_,good,_⟩ := h.noMagic h.noCut
    (fun _ q => (mem_filter.mp (mem_filter.mp (sub (l q))).1).2) free ne
  exact (mem_filter.mp (sub (l m))).2 good

lemma third (_ia : i ≠ a) : ∃ c : Fin 3, i ≠ c ∧ a ≠ c := by
  by_cases h : i ≠ 0 ∧ a ≠ 0
  · exact ⟨0,h⟩
  by_cases q : i ≠ 1 ∧ a ≠ 1
  · exact ⟨1,q⟩
  exact ⟨2,by omega,by omega⟩

/-- The attachment and the original six branches determine four rungs
of an eight-vertex Möbius ladder. Deleting any one leaves a subdivision
of K₃,₃, so none of the three old rungs contains a Good edge. -/
lemma matching (h : Minimal g r) (d : Subcubic r)
    (m : x ∈ supportV (K.M i j)) (u : y ∈ supportV (K.M a b))
    (nxy : x ≠ y) (p : Tied (edges r \ K.carrier) x y) :
    ∃ σ : Perm (Fin 3), (∀ l, Silent r (K.M l (σ l))) ∧ σ i = b ∧ σ a = j := by
  obtain ⟨ia,jb⟩ := K.independent h d m u p nxy
  obtain ⟨c,ic,ac⟩ := third ia
  obtain ⟨f,jf,bf⟩ := third jb
  let s := fun l => if l = i then b else if l = a then j else f
  have tr (l : Fin 3) : l = i ∨ l = a ∨ l = c := by omega
  have si : s i = b := by simp [s]
  have sa : s a = j := by simp [s,ia.symm]
  have sc : s c = f := by simp [s,ic.symm,ac.symm]
  have inj : Function.Injective s := by
    intro l w eq
    rcases tr l with e|e|e <;> rcases tr w with q|q|q <;> rw [e,q] at eq <;>
      simp only [si,sa,sc] at eq <;> omega
  refine ⟨Equiv.ofBijective s (Finite.injective_iff_bijective.mp inj),?_,si,sa⟩
  intro l
  change Silent r (K.M l (s l))
  rcases tr l with e|e|e
  · rw [e,si]
    exact K.cross_silent h.candidate.1 d ia ic ac jb jf bf m u nxy p
  · rw [e,sa]
    exact K.cross_silent h.candidate.1 d ia.symm ac ic jb.symm bf jf u m nxy.symm p.symm
  rw [e,sc]
  exact K.opposite_silent h.candidate.1 d ia ic ac jb jf bf m u nxy p

/-- The same matching works for every pair of distinct attachment points.
The six other paths form the rim, and an outside connection must join
opposite paths there. -/
def Pattern : Prop := ∃ σ : Perm (Fin 3), (∀ i, Silent r (K.M i (σ i))) ∧
  ∀ i j a b x y, x ∈ supportV (K.M i j) → y ∈ supportV (K.M a b) → x ≠ y →
    Tied (edges r \ K.carrier) x y → i ≠ a ∧ j ≠ b ∧ σ i = b ∧ σ a = j

lemma pattern (h : Minimal g r) (d : Subcubic r) (ne : K.carrier ≠ edges r) :
    K.Pattern := by
  obtain ⟨i,j,a,b,x,y,m,u,n,p,_⟩ := K.extra h d ne
  obtain ⟨σ,s,_⟩ := K.matching h d m u n p
  refine ⟨σ,s,?_⟩
  intro l o v w x y m u n p
  obtain ⟨ia,jb⟩ := K.independent h d m u p n
  obtain ⟨τ,t,q,l⟩ := K.matching h d m u n p
  rw [K.unique_matching h s t]
  exact ⟨ia,jb,q,l⟩

lemma two_landings (h : Minimal g r) (d : Subcubic r) {z}
    (m : x ∈ supportV K.carrier) (u : y ∈ supportV K.carrier) (l : z ∈ supportV K.carrier)
    (xy : x ≠ y) (xz : x ≠ z) (p : Tied (edges r \ K.carrier) x y)
    (q : Tied (edges r \ K.carrier) x z) : y = z := by
  obtain ⟨i,j,o⟩ := K.locate m
  obtain ⟨a,b,v⟩ := K.locate u
  obtain ⟨c,f,w⟩ := K.locate l
  obtain ⟨σ,s,_,sa⟩ := K.matching h d o v xy p
  obtain ⟨τ,t,_,tc⟩ := K.matching h d o w xz q
  rw [← K.unique_matching h s t] at tc
  obtain rfl := σ.injective (sa.trans tc.symm)
  exact K.separate h d a b f v w (p.symm.trans q)

end Grid

lemma Minimal.pattern (h : Minimal g r) (d : Subcubic r) :
    ∃ K : Grid r, K.carrier = edges r ∨ K.Pattern := by
  obtain ⟨K⟩ := h.grid d
  exact ⟨K,or_iff_not_imp_left.mpr (K.pattern h d)⟩

end Rerouting


section Ladder
variable {C D F : Finset (Edge k)} {x y z v : Vertex k}

namespace Grid
variable (K : Grid r) {x y z u v : Vertex n} {F : Finset (Edge n)}

lemma on_grid {i j} (m : x ∈ supportV (K.M i j)) : x ∈ supportV K.carrier :=
  support_sub ((K.arm_inc i j).trans (K.arm_sub i)) m

lemma paired (h : Minimal g r) (d : Subcubic r) {t} (m : t ∈ edges r \ K.carrier) :
    ∃ x ∈ supportV K.carrier, ∃ y ∈ supportV K.carrier, x ≠ y ∧
      Tied (edges r \ K.carrier) x y ∧ Tied (edges r \ K.carrier) (.inl t.1) x ∧
      ∀ F ⊆ edges r \ K.carrier, Tied F x y → t ∈ F := by
  rcases circuit_or_cut _ t m with ⟨F,l,u,b⟩|⟨X,Y,c,alone⟩
  · exact (K.forest h d 0 (l.trans subset_union_right) b ⟨t,u⟩).elim
  exact bridge_exit (all_bridgeless h.candidate.1 h.candidate.2.1) K.carrier m X Y c alone

/-- A connection between landings uses every edge of its component.
Each bridge separates two landings and the component has only two. -/
lemma whole (h : Minimal g r) (d : Subcubic r)
    (a : x ∈ supportV K.carrier) (b : y ∈ supportV K.carrier) (xy : x ≠ y)
    (s : F ⊆ edges r \ K.carrier) (p : Tied F x y)
    {t} (m : t ∈ edges r \ K.carrier) (q : Tied (edges r \ K.carrier) x (.inl t.1)) :
    t ∈ F := by
  obtain ⟨u,l,v,w,n,uv,tu,must⟩ := K.paired h d m
  have either (z) (mz : z ∈ supportV K.carrier) (xz : Tied (edges r \ K.carrier) x z) :
      z = x ∨ z = y := or_iff_not_imp_left.mpr fun ne =>
    K.two_landings h d a mz b (Ne.symm ne) xy xz (p.mono s)
  apply must F s
  rcases either u l (q.trans tu) with rfl|rfl <;>
    rcases either v w ((q.trans tu).trans uv) with eq|eq
  all_goals first | exact (n eq.symm).elim | rw [eq]; exact p | rw [eq]; exact p.symm

lemma component_star (h : Minimal g r) (d : Subcubic r)
    (a : x ∈ supportV K.carrier) (b : y ∈ supportV K.carrier)
    (s : F ⊆ edges r \ K.carrier) (p : Segment F x y)
    (m : v ∈ supportV F) (vx : v ≠ x) (vy : v ≠ y) :
    star (edges r) v = star F v := by
  have xv := (p.tied p.first m).mono s
  have off : v ∉ supportV K.carrier := fun l =>
    vy (K.two_landings h d a l b vx.symm p.ne xv (p.connect.mono s))
  apply Subset.antisymm _ (star_sub (s.trans sdiff_subset) _)
  intro t mt
  obtain ⟨l,u⟩ := mem_filter.mp mt
  have w := mem_sdiff.mpr ⟨l,fun z => off (edge_support z u)⟩
  exact mem_filter.mpr ⟨K.whole h d a b p.ne s p.connect w
    (xv.trans (.edge w u (by simp [ends]))),u⟩

lemma outside_silent (hk : 2 ≤ n) (d : Subcubic r) :
    Silent r (edges r \ K.carrier) := by
  obtain ⟨N⟩ := K.nine d
  exact fun _ m good => (mem_sdiff.mp m).2 (hits hk d good.2.2.2 good.1 K.subset N)

end Grid

lemma degree_left (g : Fin k → Fin k → Prop) (i) :
    (univ.filter (g i)).card ≤ (star (edges g) (.inl i)).card := by
  apply card_le_card_of_injOn (fun j => (i,j))
  · intro j h
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩,by simp [ends]⟩
  exact fun _ _ _ _ e => (Prod.mk.inj e).2

lemma degree_right (g : Fin k → Fin k → Prop) (j) :
    (univ.filter fun i => g i j).card ≤ (star (edges g) (.inr j)).card := by
  apply card_le_card_of_injOn (fun i => (i,j))
  · intro i h
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩,by simp [ends]⟩
  exact fun _ _ _ _ e => (Prod.mk.inj e).1

/-- An unsubdivided edge or a path with just one bivalent vertex. -/
def Straight (g : Fin k → Fin k → Prop) (F : Finset (Edge k)) (x y : Vertex k) :=
  ∀ v ∈ supportV F, v ≠ x → v ≠ y → star (edges g) v = star F v

namespace Segment
variable {F : Finset (Edge n)} {x y : Vertex n}

lemma short (p : Segment F x y) (st : Straight r F x y) (s : F ⊆ edges r)
    (h : Minimal g r) : F.card ≤ 2 := by
  have side (v) (m : v ∈ supportV F) (big : 3 ≤ (star (edges r) v).card) :
      v = x ∨ v = y := by
    by_contra! off
    rw [st v m off.1 off.2] at big
    exact Nat.not_le.mpr (Nat.lt_succ_of_le (p.thin v)) big
  have sub : F ⊆ star F x ∪ star F y := by
    intro t mt
    have land (v) (u : v ∈ ends t) (l : 3 ≤ (star (edges r) v).card) :
        t ∈ star F x ∪ star F y := by
      have m : t ∈ star F v := mem_filter.mpr ⟨mt,u⟩
      rcases side v (edge_support mt u) l with rfl|rfl
      · exact mem_union_left _ m
      exact mem_union_right _ m
    rcases isolated h.candidate.1 h.candidate.2.1 h.noCut (mem_filter.mp (s mt)).2 with a|a
    · exact land (.inl t.1) (by simp [ends]) (a.trans (degree_left r _))
    exact land (.inr t.2) (by simp [ends]) (a.trans (degree_right r _))
  have l := (card_le_card sub).trans (card_union_le _ _)
  have a : (star F x).card = 1 := tip_iff.mp (by rw [p.boundary]; simp)
  have b : (star F y).card = 1 := tip_iff.mp (by rw [p.boundary]; simp)
  omega

end Segment

namespace Grid
variable (K : Grid r)

/-- The graph outside the subdivision consists of short, disjoint paths. -/
def ShortLinks : Prop := ∀ t ∈ edges r \ K.carrier,
  ∃ x ∈ supportV K.carrier, ∃ y ∈ supportV K.carrier, ∃ F ⊆ edges r \ K.carrier,
    t ∈ F ∧ Segment F x y ∧ Straight r F x y ∧ F.card ≤ 2

theorem shortLinks (h : Minimal g r) (d : Subcubic r) : K.ShortLinks := by
  intro t mt
  obtain ⟨x,a,y,b,n,p,_,must⟩ := K.paired h d mt
  obtain ⟨F,s,l⟩ := p.segment n
  have u : Straight r F x y := fun _ m i j => K.component_star h d a b s l m i j
  exact ⟨x,a,y,b,F,s,must F s l.connect,l,u,l.short u (s.trans sdiff_subset) h⟩

end Grid

/-- Three successive parts of a path, with the two interior points
listed in the direction from the first end to the second end. -/
def InOrder (D : Finset (Edge k)) (a x u b : Vertex k) :=
  ∃ L M R, Tied L a x ∧ Tied M x u ∧ Tied R u b ∧
    L ⊆ D ∧ M ⊆ D ∧ R ⊆ D ∧ Disjoint L M ∧ Disjoint L R ∧ Disjoint M R

lemma Segment.order (p : Segment D x y) (m : v ∈ supportV D) (u : z ∈ supportV D)
    (a : v ≠ x) (b : v ≠ y) (c : z ≠ x) (f : z ≠ y) (ne : v ≠ z) :
    InOrder D x v z y ∨ InOrder D x z v y := by
  obtain ⟨L,R,l,r,e,d,_⟩ := p.split m a b
  subst D
  rw [support_union,mem_union] at u
  rcases u with w|w
  · obtain ⟨M,N,q,t,h,j,_⟩ := l.split w ne.symm c
    have sm : M ⊆ L := h ▸ subset_union_left
    have sn : N ⊆ L := h ▸ subset_union_right
    exact .inr ⟨N,M,R,t.flip.connect,q.connect,r.connect,sn.trans subset_union_left,
      sm.trans subset_union_left,subset_union_right,j.symm,d.mono_left sn,d.mono_left sm⟩
  obtain ⟨M,N,q,t,h,j,_⟩ := r.split w ne.symm f
  have sm : M ⊆ R := h ▸ subset_union_left
  have sn : N ⊆ R := h ▸ subset_union_right
  exact .inl ⟨L,M,N,l.flip.connect,q.flip.connect,t.connect,subset_union_left,
    sm.trans subset_union_right,sn.trans subset_union_right,d.mono_right sm,d.mono_right sn,j⟩

namespace Grid
variable (K : Grid r) {x y u v : Vertex n} {i j a b c f : Fin 3}

lemma separate_links (h : Minimal g r) (d : Subcubic r) {P Q : Finset (Edge n)}
    (m : x ∈ supportV (K.M i j)) (l : u ∈ supportV (K.M i j)) (ne : x ≠ u)
    (s : P ⊆ edges r \ K.carrier) (t : Q ⊆ edges r \ K.carrier)
    (p : Segment P x y) (q : Segment Q u v) : Disjoint P Q := by
  apply disjoint_left.mpr
  intro e w z
  have e1 := edge_support w (show Sum.inl e.1 ∈ ends e by simp [ends])
  have e2 := edge_support z (show Sum.inl e.1 ∈ ends e by simp [ends])
  exact ne (K.separate h d i j j m l
    (((p.tied p.first e1).mono s).trans ((q.tied e2 q.first).mono t)))

/-- With connections x–y and u–v, the orders Xᵢ–x–u–Yⱼ and
Xₐ–y–v–Yᵦ permit a new subdivision avoiding both a–f and c–b.
The new branches on one side are Xᵢ, y and u. -/
lemma bypass (h : Minimal g r) (d : Subcubic r)
    (ia : i ≠ a) (ic : i ≠ c) (ac : a ≠ c) (jb : j ≠ b) (jf : j ≠ f) (bf : b ≠ f)
    (m : x ∈ supportV (K.M i j)) (l : u ∈ supportV (K.M i j)) (ne : x ≠ u)
    (xy : x ≠ y) (uv : u ≠ v) (p : Tied (edges r \ K.carrier) x y)
    (q : Tied (edges r \ K.carrier) u v)
    (o : InOrder (K.M i j) (K.X i) x u (K.Y j))
    (w : InOrder (K.M a b) (K.X a) y v (K.Y b))
    {G} (target : G = K.M a f ∨ G = K.M c b) : Silent r G := by
  obtain ⟨P,sP,rP⟩ := p.segment xy
  obtain ⟨Q,sQ,rQ⟩ := q.segment uv
  have dis := K.separate_links h d m l ne sP sQ rP rQ
  have inj := inject_three (K.outside_branch d (p.symm.on xy.symm) i).symm
    (K.outside_branch d (q.on uv) i).symm
    (show y ≠ u from fun e => ne (K.separate h d i j j m l (e ▸ p)))
  obtain ⟨Ax,xu,uj,hAx,hxu,huj,sAx,sxu,suj,dx,dj,du⟩ := o
  obtain ⟨By,yv,vb,hBy,hyv,hvb,sBy,syv,svb,dy,db,dv⟩ := w
  apply silent_of_three h.candidate.1 d inj
    (SpansThree.make hAx.symm rP.connect hxu)
    (SpansThree.make (hvb.join (K.seg i b).flip.connect) hyv.symm rQ.flip.connect)
    (SpansThree.make (((K.seg c j).flip.connect.join (K.seg c f).connect).join
      (K.seg i f).flip.connect) ((K.seg a j).flip.connect.join hBy) huj.symm)
  case' gc => rcases target with rfl|rfl
  case' gd => rcases target with rfl|rfl
  case' gf => rcases target with rfl|rfl
  all_goals simp only [union_subset_iff,disjoint_union_left,disjoint_union_right]
  all_goals repeat' apply And.intro
  all_goals try assumption
  all_goals try exact K.inc _ _
  all_goals try exact sP.trans sdiff_subset
  all_goals try exact sQ.trans sdiff_subset
  -- generated
  all_goals try exact sAx.trans (K.inc _ _)
  all_goals try exact sxu.trans (K.inc _ _)
  all_goals try exact suj.trans (K.inc _ _)
  all_goals try exact sBy.trans (K.inc _ _)
  all_goals try exact syv.trans (K.inc _ _)
  all_goals try exact svb.trans (K.inc _ _)
  all_goals try (first | exact dx.symm | exact dj.symm | exact du.symm | exact dy.symm | exact db.symm | exact dv.symm | exact dis.symm)
  all_goals try apply Disjoint.mono_left sAx
  all_goals try apply Disjoint.mono_right sAx
  all_goals try apply Disjoint.mono_left sxu
  all_goals try apply Disjoint.mono_right sxu
  all_goals try apply Disjoint.mono_right suj
  all_goals try apply Disjoint.mono_right sBy
  all_goals try apply Disjoint.mono_left syv
  all_goals try apply Disjoint.mono_right syv
  all_goals try apply Disjoint.mono_left svb
  all_goals try apply Disjoint.mono_right svb
  all_goals try apply Disjoint.mono_left sP
  all_goals try apply Disjoint.mono_right sP
  all_goals try apply Disjoint.mono_left sQ
  all_goals try apply Disjoint.mono_right sQ
  all_goals first
    | exact K.away _ _
    | exact (K.away _ _).symm
    | apply K.apart; first | left; assumption | right; assumption | left; exact Ne.symm (by assumption) | right; exact Ne.symm (by assumption)

/-- The two connections cannot occur in the same order when both
opposite paths are traversed from an X branch to a Y branch. -/
theorem no_parallel (h : Minimal g r) (d : Subcubic r)
    (m : x ∈ supportV (K.M i j)) (l : u ∈ supportV (K.M i j)) (ne : x ≠ u)
    (my : y ∈ supportV (K.M a b)) (mv : v ∈ supportV (K.M a b)) (ny : y ≠ v)
    (xy : x ≠ y) (uv : u ≠ v) (p : Tied (edges r \ K.carrier) x y)
    (q : Tied (edges r \ K.carrier) u v)
    (o : InOrder (K.M i j) (K.X i) x u (K.Y j))
    (w : InOrder (K.M a b) (K.X a) y v (K.Y b)) : False := by
  obtain ⟨ia,jb⟩ := K.independent h d m my p xy
  obtain ⟨c,ic,ac⟩ := third ia
  obtain ⟨σ,s,si,sa⟩ := K.matching h d m my xy p
  have jf : j ≠ σ c := sa ▸ σ.injective.ne ac
  have bf : b ≠ σ c := si ▸ σ.injective.ne ic
  have cb := K.bypass h d ia ic ac jb jf bf m l ne xy uv p q o w (.inr rfl)
  have fi := K.bypass h d ia.symm ac ic jb.symm bf jf my mv ny xy.symm uv.symm
    p.symm q.symm w o (.inl rfl)
  let τ := (Equiv.swap i c).trans σ
  have ok (z) : Silent r (K.M z (τ z)) := by
    by_cases e : z = i
    · subst z
      simpa [τ] using fi
    by_cases f : z = c
    · subst z
      simpa [τ,si] using cb
    simpa [τ,Equiv.swap_apply_of_ne_of_ne e f] using s z
  have eq := DFunLike.congr_fun (K.unique_matching h s ok) i
  exact ic (σ.injective (by simpa [τ] using eq))

/-- Along opposite sides of the rim the rungs are consistently ordered. -/
def OrderedLinks : Prop :=
  ∀ i j a b x y u v, x ∈ supportV (K.M i j) → u ∈ supportV (K.M i j) → x ≠ u →
    y ∈ supportV (K.M a b) → v ∈ supportV (K.M a b) →
    x ≠ y → u ≠ v → Tied (edges r \ K.carrier) x y → Tied (edges r \ K.carrier) u v →
    InOrder (K.M i j) (K.X i) x u (K.Y j) → InOrder (K.M a b) (K.X a) v y (K.Y b)

theorem orderedLinks (h : Minimal g r) (d : Subcubic r) : K.OrderedLinks := by
  intro i j a b x y u v m l ne my mv xy uv p q o
  have ny : y ≠ v := fun e => ne (K.separate h d i j j m l (p.trans (e ▸ q.symm)))
  exact ((K.seg a b).order my mv (K.outside_branch d (p.symm.on xy.symm) a)
    (K.outside_column d (p.symm.on xy.symm) b) (K.outside_branch d (q.symm.on uv.symm) a)
    (K.outside_column d (q.symm.on uv.symm) b) ny).resolve_left
      (K.no_parallel h d m l ne my mv ny xy uv p q o)

end Grid

section Rails
variable {A B C D E F G L M N : Finset (Edge n)} {a b c x y z u v w : Vertex n}

def RailPoint (r : Fin n → Fin n → Prop) (F : Finset (Edge n)) (x : Vertex n) :=
  2 ≤ (star F x).card ∧ 3 ≤ (star (edges r) x).card

lemma RailPoint.on (p : RailPoint r F x) : x ∈ supportV F :=
  mem_supportV.mpr (card_pos.mp (lt_of_lt_of_le (by decide) p.1))

lemma RailPoint.mono (p : RailPoint r F x) (s : F ⊆ G) : RailPoint r G x :=
  ⟨p.1.trans (card_le_card (star_sub s _)),p.2⟩

lemma RailPoint.left (p : RailPoint r F x) (q : Segment F a b) : x ≠ a := by
  rintro rfl
  have h := tip_iff.mp (show x ∈ tips F by rw [q.boundary]; simp)
  exact (Nat.not_le.mpr (by omega)) p.1

lemma RailPoint.right (p : RailPoint r F x) (q : Segment F a b) : x ≠ b := p.left q.flip

structure Halves (C A B : Finset (Edge n)) (a x b : Vertex n) : Prop where
  l : Segment A a x
  rgt : Segment B x b
  union : A ∪ B = C
  dis : Disjoint A B
  only : ∀ v ∈ supportV A, v ∈ supportV B → v = x

lemma RailPoint.cut (p : RailPoint r C x) (s : Segment C a b) : ∃ A B, Halves C A B a x b := by
  obtain ⟨A,B,l,t,e,d,o⟩ := s.split p.on (p.left s) (p.right s)
  exact ⟨A,B,l.flip,t,e,d,o⟩

namespace Halves
variable (H : Halves C A B a x b)
include H

lemma flip : Halves C B A b x a :=
  ⟨H.rgt.flip,H.l.flip,(union_comm ..).trans H.union,H.dis.symm,fun _ m l => H.only _ l m⟩

lemma first : A ⊆ C := H.union ▸ subset_union_left
lemma second : B ⊆ C := H.flip.first

lemma lt : A.card < C.card := by
  have pos := card_pos.mpr ((mem_supportV.mp H.rgt.first).mono (filter_subset ..))
  rw [← H.union,card_union_of_disjoint H.dis]
  omega

lemma place (p : RailPoint r C z) : RailPoint r A z ∨ z = x ∨ RailPoint r B z := by
  by_cases e : z = x
  · exact .inr (.inl e)
  have eq : star C z = star A z ∪ star B z := by rw [← H.union,star_union]
  by_cases l : z ∈ supportV A
  · rw [star_empty (fun h => e (H.only _ l h)),union_empty] at eq
    exact .inl ⟨eq ▸ p.1,p.2⟩
  rw [star_empty l,empty_union] at eq
  exact .inr (.inr ⟨eq ▸ p.1,p.2⟩)

lemma before (p : RailPoint r A z) : InOrder C a z x b := by
  obtain ⟨L,M,U⟩ := p.cut H.l
  exact ⟨L,M,B,U.l.connect,U.rgt.connect,H.rgt.connect,U.first.trans H.first,
    U.second.trans H.first,H.second,U.dis,H.dis.mono_left U.first,H.dis.mono_left U.second⟩

lemma after (p : RailPoint r B z) : InOrder C a x z b := by
  obtain ⟨L,M,U⟩ := p.cut H.rgt
  exact ⟨A,L,M,H.l.connect,U.l.connect,U.rgt.connect,H.first,U.first.trans H.second,
    U.second.trans H.second,H.dis.mono_right U.first,H.dis.mono_right U.second,U.dis⟩

lemma at_cut : InOrder C a x x b :=
  ⟨A,∅,B,H.l.connect,.refl _ _,H.rgt.connect,H.first,empty_subset _,H.second,
    by simp,H.dis,by simp⟩

lemma append (o : InOrder A a u v x) : InOrder C a u v b := by
  obtain ⟨L,M,N,l,m,q,s,t,w,d,e,f⟩ := o
  exact ⟨L,M,N ∪ B,l,m,q.join H.rgt.connect,s.trans H.first,t.trans H.first,
    union_subset (w.trans H.first) H.second,d,disjoint_union_right.mpr ⟨e,H.dis.mono_left s⟩,
    disjoint_union_right.mpr ⟨f,H.dis.mono_left t⟩⟩

lemma prepend (o : InOrder B x u v b) : InOrder C a u v b := by
  obtain ⟨L,M,N,l,m,q,s,t,w,d,e,f⟩ := o
  exact ⟨A ∪ L,M,N,H.l.connect.join l,m,q,union_subset H.first (s.trans H.second),
    t.trans H.second,w.trans H.second,disjoint_union_left.mpr ⟨H.dis.mono_right t,d⟩,
    disjoint_union_left.mpr ⟨H.dis.mono_right w,e⟩,f⟩

end Halves

/-- A pair of paths between successive old rungs, read in opposite
directions. D contains the rungs, E the exterior of the old grid. -/
structure Rails (r : Fin n → Fin n → Prop) (D E F G : Finset (Edge n))
    (a b c w : Vertex n) : Prop where
  l : Segment F a b
  rgt : Segment G c w
  s : F ⊆ edges r
  t : G ⊆ edges r
  apart : Disjoint F G
  ld : Disjoint F D
  rd : Disjoint G D
  start : Tied D a w
  stop : Tied D b c
  across : ∀ x, RailPoint r F x → ∃ y, RailPoint r G y ∧ x ≠ y ∧ Tied E x y
  back : ∀ y, RailPoint r G y → ∃ x, RailPoint r F x ∧ x ≠ y ∧ Tied E x y
  order : ∀ x y u v, RailPoint r F x → RailPoint r G y → RailPoint r F u → RailPoint r G v →
    x ≠ y → u ≠ v → Tied E x y → Tied E u v → InOrder F a x u b → InOrder G c y v w →
    x = u ∧ y = v

namespace Rails
variable (H : Rails r D E F G a b c w)
include H

lemma flip : Rails r D E G F c w a b := by
  refine ⟨H.rgt,H.l,H.t,H.s,H.apart.symm,H.rd,H.ld,H.stop.symm,H.start.symm,?_,?_,?_⟩
  · intro y p
    obtain ⟨x,m,n,z⟩ := H.back y p
    exact ⟨x,m,n.symm,z.symm⟩
  · intro x p
    obtain ⟨y,m,n,z⟩ := H.across x p
    exact ⟨y,m,n.symm,z.symm⟩
  intro y x v u l m p q e f h i j k
  exact (H.order x y u v m l q p e.symm f.symm h.symm i.symm k j).symm

/-- Cutting at a rung preserves the pairing. A point stranded on
the other side would put two rungs in the forbidden order. -/
lemma split (le : E ⊆ D) (p : RailPoint r F x) (q : RailPoint r G y)
    (ne : x ≠ y) (tie : Tied E x y) (I : Halves F A B a x b) (J : Halves G L M c y w) :
    Rails r D E A M a x y w := by
  refine ⟨I.l,J.rgt,I.first.trans H.s,J.second.trans H.t,H.apart.mono I.first J.second,
    H.ld.mono_left I.first,H.rd.mono_left J.second,H.start,tie.mono le,?_,?_,?_⟩
  · intro u l
    have m := l.mono I.first
    obtain ⟨v,t,n,h⟩ := H.across u m
    refine ⟨v,?_,n,h⟩
    rcases J.place t with z|rfl|z
    · exact ((l.right I.l) (H.order u v x y m t p q n ne h tie (I.before l) (J.before z)).1).elim
    · exact ((l.right I.l) (H.order u v x v m t p q n ne h tie (I.before l) J.at_cut).1).elim
    exact z
  · intro v l
    have m := l.mono J.second
    obtain ⟨u,t,n,h⟩ := H.back v m
    refine ⟨u,?_,n,h⟩
    rcases I.place t with z|rfl|z
    · exact z
    · exact ((l.left J.rgt) (H.order u y u v p q t m ne n tie h I.at_cut (J.after l)).2.symm).elim
    exact ((l.left J.rgt) (H.order x y u v p q t m ne n tie h (I.after z) (J.after l)).2.symm).elim
  intro i j k l m t z f n e h u o s
  exact H.order i j k l (m.mono I.first) (t.mono J.second) (z.mono I.first) (f.mono J.second)
    n e h u (I.append o) (J.prepend s)

end Rails

lemma Segment.direct (P : Segment F a b) {t} (m : t ∈ F)
    (u : a ∈ ends t) (v : b ∈ ends t) : F = {t} := by
  by_contra e
  obtain ⟨s,l,n⟩ := exists_mem_ne (show 1 < F.card from by
    by_contra! h
    exact e (eq_of_subset_of_card_le (singleton_subset_iff.mpr m)
      (by simpa using h)).symm) t
  obtain ⟨z,hz⟩ := P.forest (F.erase t) (erase_subset ..) ⟨s,mem_erase.mpr ⟨n,l⟩⟩
  by_cases p : z ∈ ends t
  · have o := ends_pair u v P.ne
    have h : z ∈ tips F := by rw [P.boundary,← o]; exact p
    obtain ⟨f,w⟩ := mem_supportV.mp (tip_on hz)
    have i : t ∈ star F z := mem_filter.mpr ⟨m,p⟩
    have j := star_sub (erase_subset t F) z w
    obtain ⟨g,eq⟩ := card_eq_one.mp (tip_iff.mp h)
    rw [eq,mem_singleton] at i j
    exact (mem_erase.mp (mem_filter.mp w).1).1 (j.trans i.symm)
  have eq : star (F.erase t) z = star F z := by
    ext f
    rw [star,star,mem_filter,mem_filter,mem_erase]
    exact ⟨fun l => ⟨l.1.2,l.2⟩,fun l => ⟨⟨fun h => p (h ▸ l.2),l.1⟩,l.2⟩⟩
  have h := tip_iff.mpr (eq ▸ tip_iff.mp hz : (star F z).card = 1)
  rw [P.boundary,← ends_pair u v P.ne] at h
  exact p h

lemma Segment.unmarked (P : Segment F a b) (none : ∀ x, ¬ RailPoint r F x)
    {t} (m : t ∈ F) (l : Good r t) : F = {t} := by
  have side (v) (h : v ∈ ends t) (big : 3 ≤ (star (edges r) v).card) : v ∈ ({a,b} : Finset _) := by
    by_contra e
    simp only [mem_insert,mem_singleton,not_or] at e
    exact none v ⟨(P.two (edge_support m h) e.1 e.2).ge,big⟩
  have sub : ends t ⊆ {a,b} := by
    intro v hv
    apply side v hv
    simp only [ends,mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl
    · exact l.2.1.trans (degree_left _ _)
    exact l.2.2.1.trans (degree_right _ _)
  have eq := eq_of_subset_of_card_le sub (by simpa [ends] using (card_le_two (a := a) (b := b)))
  exact P.direct m (by rw [eq]; simp) (by rw [eq]; simp)

namespace Rails
variable (H : Rails r D E F G a b c w)
include H

lemma base (h : Minimal g r) (s : D ⊆ edges r) (silent : Silent r D)
    (none : ∀ x, ¬ RailPoint r F x) :
    (∀ e ∈ F, Good r e) ∧ (∀ e ∈ G, Good r e) ∧ F.card = G.card := by
  have other (y) : ¬ RailPoint r G y := by
    intro u
    obtain ⟨x,l,_⟩ := H.back y u
    exact none x l
  have q : Tied (G ∪ D) a b := ((H.start.mono subset_union_right).trans
    (H.rgt.flip.connect.mono subset_union_left)).trans (H.stop.symm.mono subset_union_right)
  obtain ⟨Z,z,ne,free⟩ := H.l.connect.loop q H.l.ne (disjoint_union_right.mpr ⟨H.apart,H.ld⟩)
  have sub := z.trans (union_subset H.s (union_subset H.t s))
  obtain ⟨e,m,f,l,n,ge,gf⟩ := h.noMagic h.noCut (fun _ u => (mem_filter.mp (sub u)).2) free ne
  have one {t} (u : t ∈ Z) (b : Good r t) : F = {t} ∨ G = {t} := by
    rcases mem_union.mp (z u) with w|w
    · exact .inl (H.l.unmarked none w b)
    exact .inr (H.rgt.unmarked other ((mem_union.mp w).resolve_right (fun a => silent t a b)) b)
  rcases one m ge with w|w <;> rcases one l gf with z|z
  · exact (n (singleton_inj.mp (w.symm.trans z))).elim
  · simp [w,z,ge,gf]
  · simp [w,z,ge,gf]
  exact (n (singleton_inj.mp (w.symm.trans z))).elim

omit H in
/-- Every rim edge permits planarizing deletion. The two paths
have equal length, as each interval between rungs is one edge. -/
theorem rim {F G : Finset (Edge n)} {a b c w : Vertex n} (H : Rails r D E F G a b c w) (h : Minimal g r) (s : D ⊆ edges r) (silent : Silent r D) (le : E ⊆ D) :
    (∀ e ∈ F, Good r e) ∧ (∀ e ∈ G, Good r e) ∧ F.card = G.card := by
  by_cases m : ∃ x, RailPoint r F x
  · obtain ⟨x,p⟩ := m
    obtain ⟨y,q,n,t⟩ := H.across x p
    obtain ⟨A,B,I⟩ := p.cut H.l
    obtain ⟨L,M,J⟩ := q.cut H.rgt
    have u := I.lt
    have v := J.lt
    have z := I.flip.lt
    have w := J.flip.lt
    obtain ⟨f,m,l⟩ := rim (H.split le p q n t I J) h s silent le
    obtain ⟨k,b,o⟩ := rim (H.flip.split le q p n.symm t.symm J I) h s silent le
    rw [← I.union,← J.union,card_union_of_disjoint I.dis,card_union_of_disjoint J.dis]
    exact ⟨fun _ a => (mem_union.mp a).elim (f _) (b _),
      fun _ a => (mem_union.mp a).elim (k _) (m _),by omega⟩
  exact H.base h s silent (not_exists.mp m)
termination_by F.card + G.card
decreasing_by all_goals omega

end Rails
end Rails

/-- Record the given bipartition independently of grid labels. -/
def tone : Vertex k → ℕ := Sum.elim (fun _ => 0) (fun _ => 1)

lemma tone_lt (x : Vertex k) : tone x < 2 := by cases x <;> simp [tone]

section Parity
variable {A B C D E F G : Finset (Edge n)} {a b c w x y : Vertex n}

lemma Segment.parity {F : Finset (Edge n)} {a b : Vertex n} (p : Segment F a b) : (F.card + tone a) % 2 = tone b := by
  by_cases m : ∃ x ∈ supportV F, x ≠ a ∧ x ≠ b
  · obtain ⟨x,u,l,t⟩ := m
    obtain ⟨A,B,q,r,e,d,o⟩ := p.split u l t
    have h : Halves F A B a x b := ⟨q.flip,r,e,d,o⟩
    have la := h.lt
    have lb := h.flip.lt
    have one := parity q.flip
    have two := parity r
    rw [← e,card_union_of_disjoint d]
    omega
  obtain ⟨t,w⟩ := mem_supportV.mp p.first
  obtain ⟨l,u⟩ := mem_filter.mp w
  have both (x) (h : x ∈ ends t) : x = a ∨ x = b := by
    by_contra! e
    exact m ⟨x,edge_support l h,e⟩
  have left := both (.inl t.1) (by simp [ends])
  have right := both (.inr t.2) (by simp [ends])
  rcases left with rfl|rfl <;> rcases right with e|e <;> cases e <;>
    rw [p.direct l (by simp [ends]) (by simp [ends]),card_singleton] <;> simp [tone]
termination_by F.card
decreasing_by all_goals omega

lemma Segment.compare {u v} (p : Segment F a b) (q : Segment G u v)
    (l : F.card = G.card) : (tone a = tone v ↔ tone b = tone u) := by
  have := p.parity
  have := q.parity
  have := tone_lt a
  have := tone_lt u
  omega

lemma Segment.short_compare {u v} (p : Segment F a b) (q : Segment G u v)
    (l : F.card ≤ 2) (t : G.card ≤ 2) (e : tone a = tone b ↔ tone u = tone v) :
    F.card = G.card := by
  have := p.parity
  have := q.parity
  have := tone_lt a
  have := tone_lt u
  have := card_pos.mpr ((mem_supportV.mp p.first).mono (filter_subset ..))
  have := card_pos.mpr ((mem_supportV.mp q.first).mono (filter_subset ..))
  omega

lemma Rails.same_side (H : Rails r D E F G a b c w) (h : Minimal g r)
    (s : D ⊆ edges r) (silent : Silent r D) (le : E ⊆ D)
    (p : RailPoint r F x) (q : RailPoint r G y) (ne : x ≠ y) (tie : Tied E x y) :
    (tone a = tone w ↔ tone x = tone y) := by
  obtain ⟨A,B,I⟩ := p.cut H.l
  obtain ⟨L,M,J⟩ := q.cut H.rgt
  exact I.l.compare J.rgt ((H.split le p q ne tie I J).rim h s silent le).2.2

end Parity

namespace Grid
variable (K : Grid r) {x y u v : Vertex n} {i j a b : Fin 3}

lemma internal_row (d : Subcubic r) (h : 2 ≤ (star (K.M i j) x).card) (a) :
    x ≠ K.X a := by
  rintro rfl
  obtain ⟨t,m⟩ := card_pos.mp (show 0 < (star (K.M i j) (K.X a)).card by omega)
  have l := star_sub (K.inc i j) _ m
  rw [K.full d] at l
  obtain ⟨b,w⟩ := (K.arm_mem _ _).mp (mem_filter.mp l).1
  obtain rfl := (K.uniq i j a b _ (mem_filter.mp m).1 w).1
  have := tip_iff.mp (show K.X i ∈ tips (K.M i j) by rw [(K.seg i j).boundary]; simp)
  omega

lemma internal_star (d : Subcubic r) (h : 2 ≤ (star (K.M i j) x).card) :
    star K.carrier x = star (K.M i j) x := by
  apply Subset.antisymm _ (star_sub ((K.arm_inc _ _).trans (K.arm_sub _)) _)
  intro t mt
  obtain ⟨m,u⟩ := mem_filter.mp mt
  obtain ⟨a,b,l⟩ := (K.mem t).mp m
  by_cases e : i = a ∧ j = b
  · obtain ⟨rfl,rfl⟩ := e
    exact mem_filter.mpr ⟨l,u⟩
  have off : x ≠ K.Y b := K.flip.internal_row d (i := j) (j := i) h b
  have two := (K.seg a b).two (edge_support l u) (K.internal_row d h a) off
  have dis := K.apart i j a b (by tauto)
  have bound := (star_add (K.inc i j) (K.inc a b) dis x).trans (d.star_bound Subset.rfl x)
  omega

lemma exterior (d : Subcubic r) (m : RailPoint r (K.M i j) x) :
    x ∈ supportV (edges r \ K.carrier) := by
  by_contra h
  have s : star (edges r) x ⊆ star K.carrier x := by
    intro t l
    obtain ⟨a,u⟩ := mem_filter.mp l
    exact mem_filter.mpr ⟨by_contra fun e => h (edge_support (mem_sdiff.mpr ⟨a,e⟩) u),u⟩
  rw [K.internal_star d m.1] at s
  exact (by decide : ¬ 3 ≤ 2) (m.2.trans ((card_le_card s).trans ((K.seg i j).thin x)))

lemma point (d : Subcubic r) (m : x ∈ supportV (K.M i j))
    (e : x ∈ supportV (edges r \ K.carrier)) : RailPoint r (K.M i j) x := by
  have t := (K.seg i j).two m (K.outside_branch d e i) (K.outside_column d e j)
  have z := card_pos.mpr (mem_supportV.mp e)
  have b := star_add (K.inc i j) sdiff_subset (K.away i j) x
  exact ⟨t.ge,by omega⟩

lemma partner (h : Minimal g r) (d : Subcubic r) (m : RailPoint r (K.M i j) x) :
    ∃ a b y, RailPoint r (K.M a b) y ∧ x ≠ y ∧ Tied (edges r \ K.carrier) x y := by
  obtain ⟨t,w⟩ := mem_supportV.mp (K.exterior d m)
  obtain ⟨l,z⟩ := mem_filter.mp w
  obtain ⟨u,p,v,q,n,tie,s,_⟩ := K.paired h d l
  have u1 := (Tied.edge l z (show Sum.inl t.1 ∈ ends t by simp [ends])).trans s
  obtain ⟨y,my,ne,r⟩ : ∃ y ∈ supportV K.carrier, x ≠ y ∧ Tied (edges r \ K.carrier) x y := by
    by_cases e : x = u
    · subst u
      exact ⟨v,q,n,tie⟩
    exact ⟨u,p,e,u1⟩
  obtain ⟨a,b,f⟩ := K.locate my
  exact ⟨a,b,y,K.point d f (r.symm.on ne.symm),ne,r⟩

lemma mate (h : Minimal g r) (d : Subcubic r) {σ : Perm (Fin 3)}
    (s : ∀ i, Silent r (K.M i (σ i))) (ib : σ i = b) (aj : σ a = j)
    (m : RailPoint r (K.M i j) x) :
    ∃ y, RailPoint r (K.M a b) y ∧ x ≠ y ∧ Tied (edges r \ K.carrier) x y := by
  obtain ⟨c,f,y,l,ne,p⟩ := K.partner h d m
  obtain ⟨τ,t,e,w⟩ := K.matching h d m.on l.on ne p
  rw [← K.unique_matching h s t] at e w
  obtain rfl := σ.injective (w.trans aj.symm)
  obtain rfl := e.symm.trans ib
  exact ⟨y,l,ne,p⟩

lemma rung (h : Minimal g r) (d : Subcubic r) {σ : Perm (Fin 3)}
    (s : ∀ i, Silent r (K.M i (σ i))) (i) :
    Straight r (K.M i (σ i)) (K.X i) (K.Y (σ i)) := by
  intro x m l t
  apply Subset.antisymm _ (star_sub (K.inc _ _) _)
  intro e w
  by_contra z
  have two := (K.seg i (σ i)).two m l t
  have u := card_lt_card (show star (K.M i (σ i)) x ⊂ star (edges r) x from
    ⟨star_sub (K.inc _ _) _,fun inc => z (inc w)⟩)
  have p : RailPoint r (K.M i (σ i)) x := ⟨two.ge,by omega⟩
  obtain ⟨y,q,n,r⟩ := K.mate h d s (a := i) rfl rfl p
  exact n (K.separate h d i _ _ m q.on r)

/-- A matched pair of opposite paths satisfies the hypotheses of
the cutting argument. Include the two old rungs in D. -/
lemma paired_rails (h : Minimal g r) (d : Subcubic r) {σ : Perm (Fin 3)}
    (s : ∀ i, Silent r (K.M i (σ i))) (ia : i ≠ a) :
    ∃ D, D ⊆ edges r ∧ Silent r D ∧ edges r \ K.carrier ⊆ D ∧
      Rails r D (edges r \ K.carrier) (K.M i (σ a)) (K.M a (σ i)) (K.X i) (K.Y (σ a)) (K.X a) (K.Y (σ i)) := by
  let E := edges r \ K.carrier
  let D := E ∪ K.M i (σ i) ∪ K.M a (σ a)
  have le : E ⊆ D := subset_union_left.trans subset_union_left
  have inc : D ⊆ edges r := union_subset (union_subset sdiff_subset (K.inc _ _)) (K.inc _ _)
  have silent : Silent r D := by
    intro e m
    rcases mem_union.mp m with p|p
    · exact (mem_union.mp p).elim (K.outside_silent h.candidate.1 d e) (s i e)
    exact s a e p
  refine ⟨D,inc,silent,le,?_⟩
  refine ⟨K.seg _ _,K.seg _ _,K.inc _ _,K.inc _ _,K.apart _ _ _ _ (.inl ia),?_,?_,
    (K.seg _ _).connect.mono (subset_union_right.trans subset_union_left),
    (K.seg _ _).flip.connect.mono subset_union_right,?_,?_,?_⟩
  · exact disjoint_union_right.mpr ⟨disjoint_union_right.mpr ⟨K.away _ _,
      K.apart _ _ _ _ (.inr (σ.injective.ne ia.symm))⟩,K.apart _ _ _ _ (.inl ia)⟩
  · exact disjoint_union_right.mpr ⟨disjoint_union_right.mpr ⟨K.away _ _,
      K.apart _ _ _ _ (.inl ia.symm)⟩,K.apart _ _ _ _ (.inr (σ.injective.ne ia))⟩
  · exact fun _ p => K.mate h d s rfl rfl p
  · intro y p
    obtain ⟨x,q,n,t⟩ := K.mate h d s (a := i) rfl rfl p
    exact ⟨x,q,n.symm,t.symm⟩
  intro x y u v m l p q n e t z o w
  by_cases eq : x = u
  · subst u
    exact ⟨rfl,K.separate h d _ _ _ l.on q.on (t.symm.trans z)⟩
  have yz : y ≠ v := by
    rintro rfl
    exact eq (K.separate h d _ _ _ m.on p.on (t.trans z.symm))
  exact (K.no_parallel h d m.on p.on eq l.on q.on yz n e t z o w).elim

lemma opposite_rim (h : Minimal g r) (d : Subcubic r) {σ : Perm (Fin 3)}
    (s : ∀ i, Silent r (K.M i (σ i))) (ia : i ≠ a) (ib : σ i = b) (aj : σ a = j) :
    (∀ e ∈ K.M i j, Good r e) ∧ (∀ e ∈ K.M a b, Good r e) ∧
      (K.M i j).card = (K.M a b).card ∧
      ∀ x y, RailPoint r (K.M i j) x → RailPoint r (K.M a b) y → x ≠ y →
        Tied (edges r \ K.carrier) x y → (tone (K.X i) = tone (K.Y b) ↔ tone x = tone y) := by
  subst b j
  obtain ⟨D,inc,silent,le,H⟩ := K.paired_rails h d s ia
  obtain ⟨f,l,t⟩ := H.rim h inc silent le
  exact ⟨f,l,t,fun _ _ => H.same_side h inc silent le⟩

/-- The lengths of all old and new rungs agree. -/
def Uniform (σ : Perm (Fin 3)) : Prop :=
  ∃ m : ℕ, (m = 1 ∨ m = 2) ∧ (∀ i, (K.M i (σ i)).card = m) ∧
    ∀ F ⊆ edges r \ K.carrier, ∀ x ∈ supportV K.carrier, ∀ y ∈ supportV K.carrier,
      Segment F x y → F.card = m

theorem uniform (h : Minimal g r) (d : Subcubic r) {σ : Perm (Fin 3)}
    (s : ∀ i, Silent r (K.M i (σ i))) : K.Uniform σ := by
  have short (i) := (K.seg i (σ i)).short (K.rung h d s i) (K.inc _ _) h
  have pos : 0 < (K.M 0 (σ 0)).card :=
    card_pos.mpr ((mem_supportV.mp (K.seg 0 (σ 0)).first).mono (filter_subset ..))
  have same (i) : (K.M i (σ i)).card = (K.M 0 (σ 0)).card := by
    by_cases e : i = 0
    · rw [e]
    apply (K.seg _ _).short_compare (K.seg _ _) (short i) (short 0)
    have eq := (K.opposite_rim h d s e rfl rfl).2.2.1
    exact ((K.seg _ _).compare (K.seg _ _) eq).trans eq_comm
  refine ⟨(K.M 0 (σ 0)).card,by have := short 0; omega,same,?_⟩
  intro F l x m y u p
  obtain ⟨i,j,o⟩ := K.locate m
  obtain ⟨a,b,w⟩ := K.locate u
  have tie := p.connect.mono l
  obtain ⟨ia,_⟩ := K.independent h d o w tie p.ne
  obtain ⟨τ,t,ib,aj⟩ := K.matching h d o w p.ne tie
  rw [← K.unique_matching h s t] at ib aj
  have st : Straight r F x y := fun _ v z f => K.component_star h d m u l p v z f
  have eq := (K.opposite_rim h d s ia ib aj).2.2.2 x y
    (K.point d o (tie.on p.ne)) (K.point d w (tie.symm.on p.ne.symm)) p.ne tie
  rw [← ib] at eq
  exact (p.short_compare (K.seg i (σ i)) (p.short st (l.trans sdiff_subset) h)
    (short i) eq.symm).trans (same i)

/-- A subdivided Möbius ladder described relative to a K₃,₃ grid.
The three matched paths and all outside connections are the rungs.
All other edges are unsubdivided rim edges. -/
def Ladder : Prop := K.ShortLinks ∧ K.OrderedLinks ∧ K.Pattern ∧
  ∃ σ : Perm (Fin 3), (∀ i, Silent r (K.M i (σ i))) ∧
    K.Uniform σ ∧
    (∀ i, Straight r (K.M i (σ i)) (K.X i) (K.Y (σ i)) ∧ (K.M i (σ i)).card ≤ 2) ∧
    ∀ i a, i ≠ a → (∀ e ∈ K.M i (σ a), Good r e) ∧
      (K.M i (σ a)).card = (K.M a (σ i)).card

theorem ladder (h : Minimal g r) (d : Subcubic r) (ne : K.carrier ≠ edges r) :
    K.Ladder := by
  have p := K.pattern h d ne
  refine ⟨K.shortLinks h d,K.orderedLinks h d,p,?_⟩
  obtain ⟨σ,s,_⟩ := p
  refine ⟨σ,s,K.uniform h d s,fun i => ⟨K.rung h d s i,(K.seg _ _).short (K.rung h d s i) (K.inc _ _) h⟩,?_⟩
  intro i a ia
  have l := K.opposite_rim h d s ia rfl rfl
  exact ⟨l.1,l.2.2.1⟩

end Grid


namespace Grid
variable (K : Grid r)

def Bare : Prop := K.carrier = edges r ∧
  ∀ i j, Straight r (K.M i j) (K.X i) (K.Y j) ∧ (K.M i j).card ≤ 2

lemma bare (h : Minimal g r) (d : Subcubic r) (e : K.carrier = edges r) : K.Bare := by
  refine ⟨e,?_⟩
  intro i j
  have p : Straight r (K.M i j) (K.X i) (K.Y j) := by
    intro v m l t
    rw [← e]
    exact K.internal_star d ((K.seg i j).two m l t).ge
  exact ⟨p,(K.seg i j).short p (K.inc _ _) h⟩

end Grid

theorem Minimal.ladder (h : Minimal g r) (d : Subcubic r) :
    ∃ K : Grid r, K.Bare ∨ K.Ladder := by
  obtain ⟨K⟩ := h.grid d
  exact ⟨K,(Classical.em (K.carrier = edges r)).imp (K.bare h d) (K.ladder h d)⟩

end Ladder


section Spanning
variable {D F : Finset (Edge n)} {a b x : Vertex n}

/-- Peel the first edge, retaining all vertices except the initial one. -/
lemma Segment.peel (p : Segment D a b) {e} (m : e ∈ D)
    (u : a ∈ ends e) (v : x ∈ ends e) (ne : a ≠ x) (off : x ≠ b) :
    ∃ F, Segment F x b ∧ F ⊆ D ∧ F.card < D.card ∧
      a ∉ supportV F ∧ supportV D = insert a (supportV F) := by
  obtain ⟨L,F,q,t,w,d,o⟩ := p.split (edge_support m v) ne.symm off
  have h : Halves D L F a x b := ⟨q.flip,t,w,d,o⟩
  have out : a ∉ supportV F := fun l => ne (o _ q.last l)
  have l : e ∈ L := (mem_union.mp (w.symm ▸ m : e ∈ L ∪ F)).resolve_right
    fun z => out (edge_support z u)
  refine ⟨F,t,h.second,h.flip.lt,out,?_⟩
  rw [← w,support_union,q.direct l v u,single_support,ends_pair u v ne]
  ext z
  simp only [mem_union,mem_insert,mem_singleton]
  have : z = x → z ∈ supportV F := fun eq => eq.symm ▸ t.first
  tauto

/-- Consecutive internal columns and rows are paired. The chain can
be read using any permutation that extends those pairs. -/
structure Thread (D : Finset (Edge n)) (a b : Fin n)
    (P : Fin n → Fin n → Prop) (L : List (Fin n)) : Prop where
  row : ∀ i, (∃ j, P i j) ↔ Sum.inl i ∈ supportV D ∧ i ≠ a
  col : ∀ i j, P i j → Sum.inr j ∈ supportV D ∧ j ≠ b
  agree : ∀ i j x y, P i j → P x y → (i = x ↔ j = y)
  edge : ∀ i j, P i j → (i,j) ∈ D
  simple : L.Nodup
  inner : ∀ i ∈ L, ∃ j, P i j
  chain : ∀ (ρ : Perm (Fin n)) (z : Fin n), ρ z = b → (∀ i j, P i j → ρ i = j) →
    (a :: (L ++ [z])).IsChain (fun i j => (i,ρ j) ∈ D)

lemma Segment.thread {F : Finset (Edge n)} {a b : Fin n}
    (p : Segment F (.inl a) (.inr b)) : ∃ P L, Thread F a b P L := by
  obtain ⟨⟨u,j⟩,m⟩ := mem_supportV.mp p.first
  obtain ⟨l,h⟩ := mem_filter.mp m
  obtain rfl : a = u := by simpa [ends] using h
  by_cases eq : j = b
  · subst j
    rw [p.direct l h (by simp [ends])]
    refine ⟨fun _ _ => False,[],?_,by simp,by simp,by simp,by simp,by simp,?_⟩
    · simp [single_support,ends]
    intro ρ z e _
    simp [e]
  obtain ⟨G,q,s,lt,out,w⟩ := p.peel l h (x := .inr j) (by simp [ends])
    (by simp) (by simp [eq])
  obtain ⟨⟨x,y⟩,v⟩ := mem_supportV.mp q.first
  obtain ⟨d,o⟩ := mem_filter.mp v
  obtain rfl : j = y := by simpa [ends] using o
  obtain ⟨H,t,r,lt',out',w'⟩ := q.peel d o (x := .inl x) (by simp [ends])
    (by simp) (by simp)
  obtain ⟨P,L,A⟩ := thread t
  have ax : x ≠ a := fun e => out (e ▸ edge_support d (by simp [ends] : Sum.inl x ∈ ends (x,j)))
  have left (i y) (m : P i y) : i ≠ x := ((A.row i).mp ⟨y,m⟩).2
  have right (i y) (m : P i y) : y ≠ j := fun e => out' (e ▸ (A.col i y m).1)
  refine ⟨fun i y => i = x ∧ y = j ∨ P i y,x :: L,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    rw [w,w']
    simp only [mem_insert,Sum.inl.injEq,reduceCtorEq,false_or]
    constructor
    · rintro ⟨y,⟨rfl,_⟩|m⟩
      · exact ⟨.inr t.first,ax⟩
      have mi := ((A.row i).mp ⟨y,m⟩).1
      exact ⟨.inr mi,fun e => out (e ▸ support_sub r mi)⟩
    rintro ⟨l,n⟩
    rcases l with l|l
    · exact (n l).elim
    by_cases e : i = x
    · exact ⟨j,.inl ⟨e,rfl⟩⟩
    obtain ⟨y,m⟩ := (A.row i).mpr ⟨l,e⟩
    exact ⟨y,.inr m⟩
  · rintro i y (⟨rfl,rfl⟩|m)
    · exact ⟨edge_support l (by simp [ends]),eq⟩
    exact ⟨support_sub (r.trans s) (A.col i y m).1,(A.col i y m).2⟩
  · rintro i y a b (⟨rfl,rfl⟩|m) (⟨e,f⟩|n)
    · simp [e,f]
    · exact iff_of_false (left _ _ n).symm (right _ _ n).symm
    · subst a b
      exact iff_of_false (left _ _ m) (right _ _ m)
    exact A.agree i y a b m n
  · rintro i y (⟨rfl,rfl⟩|m)
    · exact s d
    exact s (r (A.edge i y m))
  · exact List.nodup_cons.mpr ⟨fun h => ((A.row x).mp (A.inner x h)).2 rfl,A.simple⟩
  · intro i mi
    rcases List.mem_cons.mp mi with e|l
    · exact ⟨j,.inl ⟨e,rfl⟩⟩
    obtain ⟨y,m⟩ := A.inner i l
    exact ⟨y,.inr m⟩
  intro ρ z e f
  apply List.isChain_cons_cons.mpr
  refine ⟨by rw [f x j (.inl ⟨rfl,rfl⟩)]; exact l,?_⟩
  exact (A.chain ρ z e fun i y m => f i y (.inr m)).imp fun _ _ h => s (r h)
termination_by F.card
decreasing_by omega

namespace Grid
variable (K : Grid r) {i j u v : Fin 3}

lemma interior_unique (d : Subcubic r) (m : 2 ≤ (star (K.M i j) x).card)
    (l : x ∈ supportV (K.M u v)) : i = u ∧ j = v := by
  obtain ⟨t,h⟩ := mem_supportV.mp l
  have s := star_sub ((K.arm_inc u v).trans (K.arm_sub u)) _ h
  rw [K.internal_star d m] at s
  exact K.uniq _ _ _ _ _ (mem_filter.mp s).1 (mem_filter.mp h).1

def Spans : Prop := ∀ x : Vertex n, x ∈ supportV K.carrier

/-- When the branches respect the bipartition and the grid spans,
the internal pairs on the nine paths give the required permutation. -/
theorem model (d : Subcubic r) (cover : K.Spans)
    (A B : Fin 3 → Fin n) (ha : ∀ i, K.X i = Sum.inl (A i)) (hb : ∀ j, K.Y j = Sum.inr (B j)) :
    Nonempty (Model r (fun _ _ : Fin 3 => True)) := by
  have seg (i j) : Segment (K.M i j) (.inl (A i)) (.inr (B j)) := by
    rw [← ha,← hb]
    exact K.seg i j
  choose P L h using fun i j => (seg i j).thread
  have ix : Function.Injective A := fun i j e => K.injective d (by rw [ha,ha,e])
  have iy : Function.Injective B := fun i j e => K.flip.injective d
    (show K.Y i = K.Y j by rw [hb,hb,e])
  have row {i j x y} (m : P i j x y) : 2 ≤ (star (K.M i j) (.inl x)).card := by
    obtain ⟨l,u⟩ := ((h i j).row x).mp ⟨y,m⟩
    exact ((seg i j).two l (by simp [u]) (by simp)).ge
  have col {i j x y} (m : P i j x y) : 2 ≤ (star (K.M i j) (.inr y)).card := by
    obtain ⟨l,u⟩ := (h i j).col x y m
    exact ((seg i j).two l (by simp) (by simp [u])).ge
  have outside {i j x y} (m : P i j x y) (a) : x ≠ A a ∧ y ≠ B a := by
    refine ⟨fun e => K.internal_row d (row m) a (by rw [ha,e]),?_⟩
    exact fun e => K.flip.internal_row d (i := j) (j := i) (col m) a
      (show Sum.inr y = K.Y a by rw [hb,e])
  let R := fun x y => (∃ i, x = A i ∧ y = B i) ∨ ∃ i j, P i j x y
  have total (x) : ∃ y, R x y := by
    obtain ⟨i,j,m⟩ := K.locate (cover (.inl x))
    by_cases e : x = A i
    · exact ⟨B i,.inl ⟨i,e,rfl⟩⟩
    obtain ⟨y,l⟩ := ((h i j).row x).mpr ⟨m,e⟩
    exact ⟨y,.inr ⟨i,j,l⟩⟩
  have agree (x y a b) (m : R x y) (l : R a b) : x = a ↔ y = b := by
    rcases m with ⟨i,rfl,rfl⟩|⟨i,j,m⟩ <;> rcases l with ⟨u,rfl,rfl⟩|⟨u,v,l⟩
    · exact ix.eq_iff.trans iy.eq_iff.symm
    · exact iff_of_false (outside l i).1.symm (outside l i).2.symm
    · exact iff_of_false (outside m u).1 (outside m u).2
    constructor
    · intro e
      subst a
      obtain ⟨rfl,rfl⟩ := K.interior_unique d (row m) (((h u v).row x).mp ⟨b,l⟩).1
      exact ((h i j).agree _ _ _ _ m l).mp rfl
    intro e
    subst b
    obtain ⟨rfl,rfl⟩ := K.interior_unique d (col m) ((h u v).col a y l).1
    exact ((h i j).agree _ _ _ _ m l).mpr rfl
  choose f hf using total
  have inj : Function.Injective f := fun x y => (agree _ _ _ _ (hf x) (hf y)).mpr
  let ρ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  have ext (x y) (m : R x y) : ρ x = y := (agree _ _ _ _ (hf x) m).mp rfl
  refine ⟨A,ix,ρ,L,?_,?_,fun i j _ => (h i j).simple,?_,?_⟩
  · intro x m
    change r x (f x)
    rcases hf x with ⟨i,e,_⟩|⟨i,j,p⟩
    · exact (m ⟨i,e.symm⟩).elim
    exact (mem_filter.mp (K.inc i j ((h i j).edge _ _ p))).2
  · intro i j _
    have t := (h i j).chain ρ (A j) (ext _ _ (.inl ⟨j,rfl,rfl⟩))
      fun x y p => ext _ _ (.inr ⟨i,j,p⟩)
    exact t.imp fun _ _ m => (mem_filter.mp (K.inc i j m)).2
  · rintro i j _ x m ⟨a,e⟩
    obtain ⟨y,p⟩ := (h i j).inner x m
    exact (outside p a).1 e.symm
  intro i j a b _ _ x m l
  obtain ⟨y,p⟩ := (h i j).inner x m
  exact .inl (K.interior_unique d (row p) (((h a b).row x).mp ((h a b).inner x l)).1).1

lemma no_mono (d : Subcubic r) (cover : K.Spans) (pf : Pfaffian r)
    (hx : ∀ i, tone (K.X i) = 0) (hy : ∀ i, tone (K.Y i) = 1) : False := by
  have left (i) : ∃ a, K.X i = Sum.inl a := by
    have h := hx i
    cases e : K.X i <;> simp [e,tone] at *
  have right (i) : ∃ b, K.Y i = Sum.inr b := by
    have h := hy i
    cases e : K.Y i <;> simp [e,tone] at *
  choose A ha using left
  choose B hb using right
  exact noK33 pf (K.model d cover A B ha hb).some

lemma no_uniform (d : Subcubic r) (cover : K.Spans) (pf : Pfaffian r) (z : ℕ)
    (hx : ∀ i, tone (K.X i) = z) (hy : ∀ i, tone (K.Y i) ≠ z) : False := by
  have := tone_lt (K.X 0)
  have := hx 0
  by_cases e : z = 0
  · exact K.no_mono d cover pf (fun i => (hx i).trans e)
      fun i => by have := tone_lt (K.Y i); have := hy i; omega
  have cover' : K.flip.Spans := fun x => by rw [K.flip_carrier]; exact cover x
  exact K.flip.no_mono d cover' pf
    (fun i => show tone (K.Y i) = 0 by have := tone_lt (K.Y i); have := hy i; omega)
    fun i => show tone (K.X i) = 1 by have := hx i; omega

end Grid
end Spanning

section Rungs
variable {F : Finset (Edge n)} {a b : Vertex n}

lemma all_vertices (h : Minimal g r) (x : Vertex n) : x ∈ supportV (edges r) := by
  apply mem_supportV.mpr
  apply card_pos.mp
  cases x with
  | inl i => exact lt_of_lt_of_le (by decide : 0 < 2) ((degrees h.candidate.1 h.candidate.2.1 i i).1.trans (degree_left _ _))
  | inr j => exact lt_of_lt_of_le (by decide : 0 < 2) ((degrees h.candidate.1 h.candidate.2.1 j j).2.trans (degree_right _ _))

lemma Segment.one (p : Segment F a b) (l : F.card = 1) : supportV F = {a,b} := by
  obtain ⟨t,rfl⟩ := card_eq_one.mp l
  have u := p.first
  have v := p.last
  rw [single_support] at u v ⊢
  exact ends_pair u v p.ne

lemma opposite_ends {t : Edge n} (u : a ∈ ends t) (v : b ∈ ends t) (e : a ≠ b) :
    tone a ≠ tone b := by
  simp only [ends,mem_insert,mem_singleton] at u v
  rcases u with rfl|rfl <;> rcases v with rfl|rfl <;> simp_all [tone]

lemma Segment.first_point (p : Segment F a b) (l : ∀ e ∈ F, Good r e)
    (same : tone a = tone b) : ∃ x, RailPoint r F x ∧ tone x ≠ tone a := by
  obtain ⟨t,m⟩ := mem_supportV.mp p.first
  obtain ⟨mt,u⟩ := mem_filter.mp m
  have h := l t mt
  obtain ⟨x,v,e,big⟩ : ∃ x ∈ ends t, x ≠ a ∧ 3 ≤ (star (edges r) x).card := by
    simp only [ends,mem_insert,mem_singleton] at u
    rcases u with rfl|rfl
    · exact ⟨.inr t.2,by simp [ends],by simp,h.2.2.1.trans (degree_right _ _)⟩
    exact ⟨.inl t.1,by simp [ends],by simp,h.2.1.trans (degree_left _ _)⟩
  have ne := opposite_ends v u e
  exact ⟨x,⟨(p.two (edge_support mt v) e (fun eq => ne (by rw [eq,same]))).ge,big⟩,ne⟩

def AllGridsSpan (r : Fin n → Fin n → Prop) := ∀ K : Grid r, K.Spans

namespace Grid
variable (K : Grid r)

/-- Every vertex lies on a rim path. Each such path consists of
planarizing edges, which belong to every grid. -/
lemma all_span (h : Minimal g r) (d : Subcubic r) (links : K.ShortLinks)
    (σ : Perm (Fin 3)) (old : ∀ i, (K.M i (σ i)).card = 1)
    (new : ∀ F ⊆ edges r \ K.carrier, ∀ x ∈ supportV K.carrier, ∀ y ∈ supportV K.carrier,
      Segment F x y → F.card = 1)
    (rim : ∀ i a, i ≠ a → ∀ t ∈ K.M i (σ a), Good r t) : AllGridsSpan r := by
  intro J x
  have span : K.Spans := by
    intro v
    obtain ⟨t,l⟩ := mem_supportV.mp (all_vertices h v)
    obtain ⟨m,u⟩ := mem_filter.mp l
    by_cases e : t ∈ K.carrier
    · exact edge_support e u
    obtain ⟨a,ma,b,mb,F,s,l,q,_⟩ := links t (mem_sdiff.mpr ⟨m,e⟩)
    have z := edge_support l u
    rw [q.one (new F s a ma b mb q),mem_insert,mem_singleton] at z
    rcases z with rfl|rfl <;> assumption
  obtain ⟨N⟩ := J.nine d
  have sub (i a) (ne : i ≠ a) : K.M i (σ a) ⊆ J.carrier := by
    intro t m
    have p := rim i a ne t m
    exact hits h.candidate.1 d p.2.2.2 p.1 J.subset N
  obtain ⟨i,j,m⟩ := K.locate (span x)
  obtain ⟨a,rfl⟩ := σ.surjective j
  by_cases e : i = a
  · subst a
    obtain ⟨b,_,ne⟩ := exists_mem_ne (show 1 < (univ : Finset (Fin 3)).card by simp) i
    rw [(K.seg _ _).one (old i),mem_insert,mem_singleton] at m
    rcases m with rfl|rfl
    · exact support_sub (sub i b ne.symm) (K.seg _ _).first
    exact support_sub (sub b i ne) (K.seg _ _).last
  exact support_sub (sub i a e) m

end Grid

/-- Disjoint routes to the three target branches. -/
structure Trio (r : Fin n → Fin n → Prop) (x : Vertex n) (Y : Fin 3 → Vertex n)
    (D : Finset (Edge n)) : Prop where
  paths : ∃ A : Fin 3 → Finset (Edge n), (∀ j, A j ⊆ D) ∧
    (∀ j, A j ⊆ edges r) ∧ (∀ j, Tied (A j) x (Y j)) ∧
    ∀ i j t, t ∈ A i → t ∈ A j → i = j

lemma Trio.make {x y z w : Vertex n} {A B C : Finset (Edge n)}
    (a : Tied A x y) (b : Tied B x z) (c : Tied C x w)
    (sa : A ⊆ edges r) (sb : B ⊆ edges r) (sc : C ⊆ edges r)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C) :
    Trio r x (threeItems y z w) (A ∪ B ∪ C) := by
  refine ⟨threeItems A B C,?_,threeCases sa sb sc,threeCases a b c,threeDistinct ab ac bc⟩
  exact threeCases (subset_union_left.trans subset_union_left)
    (subset_union_right.trans subset_union_left) subset_union_right

lemma no_trios (d : Subcubic r) (pf : Pfaffian r) (span : AllGridsSpan r)
    {x y z : Vertex n} {Y : Fin 3 → Vertex n} {A B C : Finset (Edge n)}
    (a : Trio r x Y A) (b : Trio r y Y B) (c : Trio r z Y C)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C)
    (t : ℕ) (u : tone x = t) (v : tone y = t) (w : tone z = t)
    (col : ∀ i, tone (Y i) ≠ t) : False := by
  let X := threeItems x y z
  let D := threeItems A B C
  have hx : ∀ i, tone (X i) = t := threeCases u v w
  have rows : ∀ i, Trio r (X i) Y (D i) := threeCases a b c
  choose F s inc p uniq using fun i => (rows i).paths
  choose M sub seg using fun i j => (p i j).segment (fun e => col j (e ▸ hx i))
  let J : Grid r := ⟨X,Y,M,seg,fun i j => (sub i j).trans (inc i j),by
    intro i j a b t m l
    obtain rfl := threeDistinct ab ac bc i a t (s i j (sub i j m)) (s a b (sub a b l))
    exact ⟨rfl,uniq i j b t (sub i j m) (sub i b l)⟩⟩
  exact J.no_uniform d (span J) pf t hx col

namespace Grid
variable (K : Grid r) {i a c j b f : Fin 3} {x y : Vertex n}

/-- Shift two opposite branches onto the new rung. The old branch
vertices now lie inside the two routes to the third pair of branches. -/
lemma shift (d : Subcubic r) (pf : Pfaffian r) (span : AllGridsSpan r)
    (ia : i ≠ a) (ic : i ≠ c) (ac : a ≠ c) (jb : j ≠ b) (jf : j ≠ f) (bf : b ≠ f)
    (m : x ∈ supportV (K.M i j)) (u : y ∈ supportV (K.M a b))
    (nxy : x ≠ y) (p : Tied (edges r \ K.carrier) x y)
    (tx : tone x = tone (K.X a)) (tc : tone (K.X c) = tone (K.X a))
    (tj : tone (K.Y j) ≠ tone (K.X a)) (ty : tone y ≠ tone (K.X a))
    (tf : tone (K.Y f) ≠ tone (K.X a)) : False := by
  obtain ⟨L,R,l,t,sL,sR,e⟩ := K.split_at d m (p.on nxy)
  obtain ⟨A,B,q,w,sA,sB,z⟩ := K.split_at d u (p.symm.on nxy.symm)
  apply no_trios d pf span
    (Trio.make t p (l.symm.join (K.seg i f).connect) _ _ _ _ _ _)
    (Trio.make (K.seg a j).connect q (K.seg a f).connect _ _ _ _ _ _)
    (Trio.make (K.seg c j).connect ((K.seg c b).connect.join w.symm) (K.seg c f).connect _ _ _ _ _ _)
    _ _ _ _ tx rfl tc (threeCases tj ty tf)
  all_goals try simp only [union_subset_iff,disjoint_union_left,disjoint_union_right]
  all_goals repeat' apply And.intro
  all_goals try exact K.inc _ _
  all_goals try exact sdiff_subset
  all_goals try exact sL.trans (K.inc _ _)
  all_goals try exact sR.trans (K.inc _ _)
  all_goals try exact sA.trans (K.inc _ _)
  all_goals try exact sB.trans (K.inc _ _)
  all_goals try exact e.symm
  all_goals try exact z
  all_goals try apply Disjoint.mono_left sL
  all_goals try apply Disjoint.mono_left sR
  all_goals try apply Disjoint.mono_left sA
  all_goals try apply Disjoint.mono_left sB
  all_goals try apply Disjoint.mono_right sL
  all_goals try apply Disjoint.mono_right sA
  all_goals try apply Disjoint.mono_right sB
  all_goals first
    | exact K.away _ _
    | exact (K.away _ _).symm
    | apply K.apart; first | left; assumption | right; assumption | right; exact Ne.symm (by assumption)

end Grid

lemma split_tones (X : Fin 3 → Vertex n) :
    (∀ i, tone (X i) = tone (X 0)) ∨
    ∃ i a c, i ≠ a ∧ i ≠ c ∧ a ≠ c ∧ tone (X i) ≠ tone (X a) ∧ tone (X c) = tone (X a) := by
  have := tone_lt (X 0)
  have := tone_lt (X 1)
  have := tone_lt (X 2)
  by_cases e : tone (X 1) = tone (X 0)
  · by_cases f : tone (X 2) = tone (X 0)
    · exact .inl (threeCases rfl e f)
    exact .inr ⟨2,0,1,by decide,by decide,by decide,f,e⟩
  by_cases f : tone (X 2) = tone (X 0)
  · exact .inr ⟨1,0,2,by decide,by decide,by decide,e,f⟩
  exact .inr ⟨0,1,2,by decide,by decide,by decide,Ne.symm e,by omega⟩

namespace Grid
variable (K : Grid r)

theorem no_short_rungs (h : Minimal g r) (d : Subcubic r) (pf : Pfaffian r)
    (links : K.ShortLinks) (σ : Perm (Fin 3)) (s : ∀ i, Silent r (K.M i (σ i)))
    (old : ∀ i, (K.M i (σ i)).card = 1)
    (new : ∀ F ⊆ edges r \ K.carrier, ∀ x ∈ supportV K.carrier, ∀ y ∈ supportV K.carrier,
      Segment F x y → F.card = 1)
    (rim : ∀ i a, i ≠ a → ∀ t ∈ K.M i (σ a), Good r t) : False := by
  have span := K.all_span h d links σ old new rim
  have opp (i) : tone (K.Y (σ i)) ≠ tone (K.X i) := by
    have p := (K.seg i (σ i)).parity
    rw [old] at p
    have := tone_lt (K.X i)
    omega
  rcases split_tones K.X with mono|⟨i,a,c,ia,ic,ac,ne,eq⟩
  · apply K.no_uniform d (span K) pf _ mono
    intro j
    obtain ⟨i,rfl⟩ := σ.surjective j
    exact (mono i) ▸ opp i
  have same : tone (K.X i) = tone (K.Y (σ a)) := by
    have := tone_lt (K.X i)
    have := tone_lt (K.X a)
    have := tone_lt (K.Y (σ a))
    have := opp a
    omega
  obtain ⟨x,m,tx⟩ := (K.seg _ _).first_point (rim i a ia) same
  obtain ⟨y,u,nxy,tie⟩ := K.mate h d s (i := i) (a := a) rfl rfl m
  obtain ⟨F,l,p⟩ := tie.segment nxy
  have one := new F l x (K.on_grid m.on) y (K.on_grid u.on) p
  have par := p.parity
  rw [one] at par
  have := tone_lt x
  have := tone_lt (K.X i)
  have := tone_lt (K.X a)
  exact K.shift d pf span ia ic ac (σ.injective.ne ia.symm) (σ.injective.ne ac)
    (σ.injective.ne ic) m.on u.on nxy tie (by omega) eq (opp a) (by omega)
    (by have := opp c; omega)

def Stem : Prop := K.Ladder ∧ ∃ σ : Perm (Fin 3), (∀ i, Silent r (K.M i (σ i))) ∧
    (∀ i, (K.M i (σ i)).card = 2) ∧
    ∀ F ⊆ edges r \ K.carrier, ∀ x ∈ supportV K.carrier, ∀ y ∈ supportV K.carrier,
      Segment F x y → F.card = 2

lemma stem (h : Minimal g r) (d : Subcubic r) (pf : Pfaffian r) (l : K.Ladder) :
    K.Stem := by
  obtain ⟨σ,s,⟨m,e,old,new⟩,_,rim⟩ := l.2.2.2
  rcases e with rfl|rfl
  · exact (K.no_short_rungs h d pf l.1 σ s old new fun i a ne => (rim i a ne).1).elim
  exact ⟨l,σ,s,old,new⟩

end Grid
end Rungs

section Bud
namespace Grid
variable (K : Grid r)

lemma branch_degree (d : Subcubic r) (i) : (star (edges r) (K.X i)).card = 3 := by
  apply le_antisymm (d.star_bound Subset.rfl _)
  choose A m using fun j => mem_supportV.mp (K.seg i j).first
  have inj : Function.Injective A := by
    intro j b e
    exact (K.uniq i j i b _ (mem_filter.mp (m j)).1 (e.symm ▸ (mem_filter.mp (m b)).1)).2
  have l : univ.image A ⊆ star (edges r) (K.X i) := by
    intro t h
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact star_sub (K.inc i j) _ (m j)
  simpa [card_image_of_injective _ inj] using card_le_card l

lemma degree_eq (h : Minimal g r) (d : Subcubic r) (l : K.Bare) (v : Vertex n) :
    (star (edges r) v).card = 2 + (∑ i, if v = K.X i then 1 else 0) +
      (∑ i, if v = K.Y i then 1 else 0) := by
  have m := all_vertices h v
  rw [← l.1] at m
  obtain ⟨i,j,p⟩ := K.locate m
  have left := K.injective d
  have right : Function.Injective K.Y := K.flip.injective d
  by_cases a : v = K.X i
  · subst v
    simp [(K.branch_degree d i),left.eq_iff,fun j => (K.seg i j).ne]
  by_cases b : v = K.Y j
  · subst v
    have deg : (star (edges r) (K.Y j)).card = 3 := K.flip.branch_degree d j
    simp [deg,right.eq_iff,fun i => (K.seg i j).ne.symm]
  have two := (K.seg i j).two p a b
  have off (u) : v ≠ K.Y u := K.flip.internal_row d (i := j) (j := i) two.ge u
  rw [(l.2 i j).1 v p a b,two]
  simp [K.internal_row d two.ge,off]

/-- The six branches split evenly between the two color classes:
each class has the same degree sum, and the excess above degree two
is exactly one at each branch and zero elsewhere. -/
lemma balance (h : Minimal g r) (d : Subcubic r) (l : K.Bare) :
    (∑ i, tone (K.X i)) + (∑ i, tone (K.Y i)) = 3 ∧ (edges r).card = 2*n + 3 := by
  have count (w : Vertex n → ℕ) :
      (∑ v, w v * (star (edges r) v).card) =
      (∑ v, w v * 2) + (∑ i, w (K.X i)) + (∑ i, w (K.Y i)) := by
    simp only [K.degree_eq h d l,Nat.mul_add,Finset.mul_sum,sum_add_distrib]
    have turn (X : Fin 3 → Vertex n) :
        (∑ v, ∑ i, w v * (if v = X i then 1 else 0)) = ∑ i, w (X i) := by
      rw [sum_comm]
      simp [mul_ite]
    rw [turn,turn]
  have total : (∑ v, (1 : ℕ) * (star (edges r) v).card) = (edges r).card * 2 := by
    simp only [one_mul,star,card_filter]
    rw [sum_comm]
    have pair (t : Edge n) : (∑ v : Vertex n, if v ∈ ends t then 1 else 0 : ℕ) = 2 := by
      rw [← card_filter,show (univ.filter fun v => v ∈ ends t) = ends t by ext; simp]
      simp [ends]
    simp [pair]
  have half : (∑ v, tone v * (star (edges r) v).card) = (edges r).card := by
    rw [Fintype.sum_sum_type]
    simp only [tone,Sum.elim_inl,Sum.elim_inr,zero_mul,one_mul,sum_const_zero,zero_add,star,card_filter]
    rw [sum_comm]
    simp [ends]
  have a := count (fun _ => 1)
  have b := count tone
  rw [total] at a
  rw [half,Fintype.sum_sum_type] at b
  simp [Vertex] at a
  simp [tone] at b ⊢
  omega

end Grid

lemma two_colors (X : Fin 3 → Vertex n) (h : (∑ i, tone (X i)) = 2) :
    ∃ σ : Perm (Fin 3), ∀ i, tone (X (σ i)) = if i = 0 then 0 else 1 := by
  rw [Fin.sum_univ_three] at h
  have := tone_lt (X 0)
  have := tone_lt (X 1)
  have := tone_lt (X 2)
  by_cases l : tone (X 0) = 0
  · refine ⟨1,?_⟩
    apply threeCases <;> simp <;> omega
  by_cases e : tone (X 1) = 0
  · refine ⟨Equiv.swap 0 1,?_⟩
    apply threeCases <;> simp [Equiv.swap_apply_def] <;> omega
  refine ⟨Equiv.swap 0 2,?_⟩
  apply threeCases <;> simp [Equiv.swap_apply_def] <;> omega

lemma one_color (Y : Fin 3 → Vertex n) (h : (∑ i, tone (Y i)) = 1) :
    ∃ σ : Perm (Fin 3), ∀ i, tone (Y (σ i)) = if i = 0 then 1 else 0 := by
  rw [Fin.sum_univ_three] at h
  have := tone_lt (Y 0)
  have := tone_lt (Y 1)
  have := tone_lt (Y 2)
  by_cases l : tone (Y 0) = 1
  · refine ⟨1,?_⟩
    apply threeCases <;> simp <;> omega
  by_cases e : tone (Y 1) = 1
  · refine ⟨Equiv.swap 0 1,?_⟩
    apply threeCases <;> simp [Equiv.swap_apply_def] <;> omega
  refine ⟨Equiv.swap 0 2,?_⟩
  apply threeCases <;> simp [Equiv.swap_apply_def] <;> omega

namespace Grid
variable (K : Grid r)

def renumber (σ τ : Perm (Fin 3)) : Grid r :=
  ⟨K.X ∘ σ,K.Y ∘ τ,fun i j => K.M (σ i) (τ j),fun _ _ => K.seg _ _,fun _ _ => K.inc _ _,
    fun _ _ _ _ t m l => (K.uniq _ _ _ _ t m l).imp (fun e => σ.injective e) (fun e => τ.injective e)⟩

lemma renumber_bare (l : K.Bare) (σ τ : Perm (Fin 3)) : (K.renumber σ τ).Bare := by
  refine ⟨Subset.antisymm (K.renumber σ τ).subset ?_,fun i j => l.2 _ _⟩
  intro t m
  obtain ⟨i,j,p⟩ := (K.mem t).mp (l.1.symm ▸ m)
  obtain ⟨a,rfl⟩ := σ.surjective i
  obtain ⟨b,rfl⟩ := τ.surjective j
  exact ((K.renumber σ τ).mem t).mpr ⟨a,b,p⟩

lemma flip_bare (l : K.Bare) : K.flip.Bare := by
  refine ⟨K.flip_carrier.trans l.1,?_⟩
  intro i j
  exact ⟨fun v m a b => (l.2 j i).1 v m b a,(l.2 j i).2⟩

/-- The four long arms of Bud join each hub to two rim vertices.
The other five paths are the hub edge and the four rim edges. -/
def Bud : Prop := K.Bare ∧
    (∀ i, tone (K.X i) = if i = 0 then 0 else 1) ∧
    (∀ i, tone (K.Y i) = if i = 0 then 1 else 0) ∧
    ∀ i j, (K.M i j).card = if (i = 0 ↔ j = 0) then 1 else 2

lemma normalize (l : K.Bare) (x : (∑ i, tone (K.X i)) = 2)
    (y : (∑ i, tone (K.Y i)) = 1) : ∃ J : Grid r, J.Bud := by
  obtain ⟨σ,a⟩ := two_colors _ x
  obtain ⟨τ,b⟩ := one_color _ y
  refine ⟨K.renumber σ τ,K.renumber_bare l σ τ,a,b,?_⟩
  intro i j
  change (K.M (σ i) (τ j)).card = _
  have p := K.seg (σ i) (τ j)
  have pos := card_pos.mpr ((mem_supportV.mp p.first).mono (filter_subset ..))
  have par := p.parity
  have le := (l.2 (σ i) (τ j)).2
  rw [a,b] at par
  by_cases e : i = 0 <;> by_cases f : j = 0 <;>
    simp only [if_pos,if_neg,e,f,not_false_eq_true,iff_self,iff_true,iff_false,not_true_eq_false] at par pos le ⊢ <;> omega

lemma bud (h : Minimal g r) (d : Subcubic r) (pf : Pfaffian r) (l : K.Bare) :
    ∃ J : Grid r, J.Bud := by
  have cov : K.Spans := fun v => by rw [l.1]; exact all_vertices h v
  have a := (K.balance h d l).1
  by_cases e : (∑ i, tone (K.X i)) = 2
  · exact K.normalize l e (by omega)
  by_cases f : (∑ i, tone (K.X i)) = 1
  · exact K.flip.normalize (K.flip_bare l) (show (∑ i, tone (K.Y i)) = 2 by omega) f
  exfalso
  rw [Fin.sum_univ_three,Fin.sum_univ_three] at a
  rw [Fin.sum_univ_three] at e f
  have := tone_lt (K.X 0)
  have := tone_lt (K.X 1)
  have := tone_lt (K.X 2)
  have := tone_lt (K.Y 0)
  have := tone_lt (K.Y 1)
  have := tone_lt (K.Y 2)
  apply K.no_uniform d cov pf (tone (K.X 0))
  · apply threeCases <;> omega
  apply threeCases <;> omega

end Grid

namespace Grid
variable (K : Grid r)

lemma bud_size (h : Minimal g r) (d : Subcubic r) (l : K.Bud) : n = 5 := by
  have count (i) : (K.arm i).card = ∑ j, (K.M i j).card :=
    card_biUnion (fun j _ b _ n => K.apart i j i b (.inr n))
  have size : (edges r).card = 13 := by
    rw [← l.1.1]
    change (univ.biUnion K.arm).card = 13
    rw [card_biUnion (fun i _ a _ n => K.arm_dis i a n)]
    simp only [count,l.2.2.2,Fin.sum_univ_three]
    decide
  have := (K.balance h d l.1).2
  omega

end Grid

/-- The subcubic Pfaffian case of the minimal nonplanar alternatives.
The stem is described relative to three distinguished rungs. -/
theorem Minimal.bud_or_stem (h : Minimal g r) (d : Subcubic r) (pf : Pfaffian r) :
    ∃ K : Grid r, (K.Bud ∧ n = 5) ∨ K.Stem := by
  obtain ⟨K,l|l⟩ := h.ladder d
  · obtain ⟨J,u⟩ := K.bud h d pf l
    exact ⟨J,.inl ⟨u,J.bud_size h d u⟩⟩
  exact ⟨K,.inr (K.stem h d pf l)⟩

end Bud

section Relabel

/-- Change the branch labels on the two shores independently. The
permutation changes only at branch rows, so the same interior lists work
even if we also discard some edges of the represented graph. -/
theorem relabel_model {s : Fin m → Fin m → Prop} {M : Model g r} (st : M.Strict)
    (A B : Fin m ≃ Fin n) (inc : ∀ i j, s i j → r (A i) (B j)) :
    ∃ N : Model g s, N.Strict := by
  let π : Perm (Fin n) := A.symm.trans B
  let f := Equiv.ofInjective M.e M.inj
  let μ := M.ρ * π.extendDomain f
  have fixed (x) (h : x ∉ Set.range M.e) : μ x = M.ρ x := by
    simp only [μ,Perm.mul_apply,Perm.extendDomain_apply_not_subtype π f h]
  have last (i) : μ (M.e (A i)) = M.ρ (M.e (B i)) := by
    have e := congrArg M.ρ (Perm.extendDomain_apply_image π f (A i))
    have eq : π (A i) = B i := by simp [π]
    rw [eq] at e
    exact e
  have uniq (i j a b) (h : s i j) (l : s a b) (x)
      (p : x ∈ M.path (A i) (B j)) (q : x ∈ M.path (A a) (B b)) :
      i = a ∧ j = b := by
    obtain ⟨e,v⟩ := st _ _ _ _ (inc _ _ h) (inc _ _ l) _ p q
    exact ⟨A.injective e,B.injective v⟩
  refine ⟨{ e := M.e ∘ A
            inj := M.inj.comp A.injective
            ρ := μ
            path := fun i j => M.path (A i) (B j)
            off := ?_
            chain := ?_
            simple := fun i j h => M.simple _ _ (inc i j h)
            inner := ?_
            separate := fun i j a b h l x p q => .inl (uniq i j a b h l x p q).1 },uniq⟩
  · intro x h
    have out : x ∉ Set.range M.e := by
      rintro ⟨i,rfl⟩
      exact h ⟨A.symm i, by simp⟩
    rw [fixed x out]
    exact M.off x out
  · intro i j h
    exact Side.reindexChain (M.chain _ _ (inc i j h))
      (fun x p => fixed x (M.inner _ _ (inc i j h) x p)) (last j)
  rintro i j h x p ⟨a,e⟩
  exact M.inner _ _ (inc i j h) x p ⟨A a,e⟩

end Relabel
section BudSupport
variable {D : Finset (Edge n)} {a b : Fin n}

lemma Segment.unit_edge (p : Segment D (.inl a) (.inr b)) (l : D.card = 1) :
    (a,b) ∈ D := by
  obtain ⟨⟨i,j⟩,rfl⟩ := card_eq_one.mp l
  have h := p.first
  have v := p.last
  simp only [single_support,ends,mem_insert,mem_singleton,Sum.inl.injEq,Sum.inr.injEq,
    reduceCtorEq,false_or,or_false] at h v
  simp [h,v]

lemma Segment.row_spoke (p : Segment D (.inr a) (.inr b)) (l : D.card = 2) :
    ∃ x, (x,a) ∈ D ∧ (x,b) ∈ D ∧ 2 ≤ (star D (.inl x)).card := by
  obtain ⟨⟨x,y⟩,m⟩ := mem_supportV.mp p.first
  obtain ⟨u,v⟩ := mem_filter.mp m
  obtain rfl : a = y := by simpa [ends] using v
  have w : Sum.inl x ∈ ends (x,a) := by simp [ends]
  obtain ⟨F,q,s,lt,_⟩ := p.peel u v w (by simp) (by simp)
  have := card_pos.mpr ((mem_supportV.mp q.first).mono (filter_subset ..))
  exact ⟨x,u,s (q.unit_edge (by omega)),(p.two (edge_support u w) (by simp) (by simp)).ge⟩

lemma Segment.col_spoke (p : Segment D (.inl a) (.inl b)) (l : D.card = 2) :
    ∃ y, (a,y) ∈ D ∧ (b,y) ∈ D ∧ 2 ≤ (star D (.inr y)).card := by
  obtain ⟨⟨x,y⟩,m⟩ := mem_supportV.mp p.first
  obtain ⟨u,v⟩ := mem_filter.mp m
  obtain rfl : a = x := by simpa [ends] using v
  have w : Sum.inr y ∈ ends (a,y) := by simp [ends]
  obtain ⟨F,q,s,lt,_⟩ := p.peel u v w (by simp) (by simp)
  have := card_pos.mpr ((mem_supportV.mp q.first).mono (filter_subset ..))
  exact ⟨y,u,s (q.flip.unit_edge (by omega)),(p.two (edge_support u w) (by simp) (by simp)).ge⟩
def five {α : Type} (a b c d e : α) (i : Fin 5) :=
  if i = 0 then a else if i = 1 then b else if i = 2 then c else if i = 3 then d else e

lemma five_inj {α : Type} {a b c d e : α}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (de : d ≠ e) :
    Function.Injective (five a b c d e) := by
  intro i j h
  have cases5 (x : Fin 5) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
  rcases cases5 i with rfl|rfl|rfl|rfl|rfl <;>
    rcases cases5 j with rfl|rfl|rfl|rfl|rfl <;>
    first | rfl | exact absurd h (by assumption) | exact absurd h.symm (by assumption)

namespace Grid
variable (K : Grid r)

lemma bud_inj (d : Subcubic r) (f : Fin n → Vertex n) {a b c u v : Fin n}
    (ha : K.X 0 = f a) (hb : K.Y 1 = f b) (hc : K.Y 2 = f c)
    (hu : 2 ≤ (star (K.M 1 0) (f u)).card)
    (hv : 2 ≤ (star (K.M 2 0) (f v)).card) :
    Function.Injective (five a b c u v) := by
  have out {i x} (h : 2 ≤ (star (K.M i 0) (f x)).card) :
      x ≠ a ∧ x ≠ b ∧ x ≠ c := by
    refine ⟨fun e => K.internal_row d h 0 (by rw [ha,e]),?_,?_⟩
    · exact fun e => K.flip.internal_row d (i := 0) (j := i) h 1
        (show f x = K.Y 1 by rw [hb,e])
    exact fun e => K.flip.internal_row d (i := 0) (j := i) h 2
      (show f x = K.Y 2 by rw [hc,e])
  obtain ⟨au,bu,cu⟩ := out hu
  obtain ⟨av,bv,cv⟩ := out hv
  refine five_inj (fun e => (K.seg 0 1).ne (by rw [ha,hb,e]))
    (fun e => (K.seg 0 2).ne (by rw [ha,hc,e])) ?_ au bu cu av bv cv ?_
  · exact fun e => (by decide : (1 : Fin 3) ≠ 2)
      (K.flip.injective d (show K.Y 1 = K.Y 2 by rw [hb,hc,e]))
  rintro rfl
  have l := mem_supportV.mpr (card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) hv))
  exact (by decide : (1 : Fin 3) ≠ 2) (K.interior_unique d hu l).1

end Grid

/-- Bud in Figure 2 of Robertson, Seymour and Thomas. On each shore the
order is hub, two rim vertices, two vertices subdividing the spokes. -/
def budGraph (i j : Fin 5) : Prop :=
  (i,j) ∈ ([(0,0),(1,1),(1,2),(2,1),(2,2),
    (0,3),(1,3),(0,4),(2,4),(3,0),(3,1),(4,0),(4,2)] : List (Fin 5 × Fin 5))

namespace Grid
variable (K : Grid r)

lemma bud_labels (l : K.Bud) : ∃ a b c p q t : Fin n,
    K.X 0 = .inl a ∧ K.Y 1 = .inl b ∧ K.Y 2 = .inl c ∧
    K.Y 0 = .inr p ∧ K.X 1 = .inr q ∧ K.X 2 = .inr t := by
  have left (x : Vertex n) (h : tone x = 0) : ∃ a, x = .inl a := by
    cases x <;> simp [tone] at *
  have right (x : Vertex n) (h : tone x = 1) : ∃ a, x = .inr a := by
    cases x <;> simp [tone] at *
  obtain ⟨a,ha⟩ := left _ (l.2.1 0)
  obtain ⟨b,hb⟩ := left _ (l.2.2.1 1)
  obtain ⟨c,hc⟩ := left _ (l.2.2.1 2)
  obtain ⟨p,hp⟩ := right _ (l.2.2.1 0)
  obtain ⟨q,hq⟩ := right _ (l.2.1 1)
  obtain ⟨t,ht⟩ := right _ (l.2.1 2)
  exact ⟨a,b,c,p,q,t,ha,hb,hc,hp,hq,ht⟩

/-- Read off the thirteen edges, preserving the distinction between the
two copies of the index set. -/
theorem bud_support (d : Subcubic r) (l : K.Bud) (size : n = 5) :
    ∃ A B : Fin 5 ≃ Fin n, ∀ i j, budGraph i j → r (A i) (B j) := by
  subst n
  obtain ⟨a,b,c,p,q,t,ha,hb,hc,hp,hq,ht⟩ := K.bud_labels l
  have seg {i j x y} (h : K.X i = x) (k : K.Y j = y) : Segment (K.M i j) x y :=
    h ▸ k ▸ K.seg i j
  have inc {i j x y} (m : (x,y) ∈ K.M i j) : r x y := (mem_filter.mp (K.inc i j m)).2
  have len := l.2.2.2
  obtain ⟨u,uq,up,hu⟩ := (seg hq hp).row_spoke (len 1 0)
  obtain ⟨v,vt,vp,hv⟩ := (seg ht hp).row_spoke (len 2 0)
  obtain ⟨w,aw,bw,hw⟩ := (seg ha hb).col_spoke (len 0 1)
  obtain ⟨z,az,cz,hz⟩ := (seg ha hc).col_spoke (len 0 2)
  let A := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp
    (K.bud_inj d Sum.inl ha hb hc hu hv))
  let B := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp
    (K.flip.bud_inj d Sum.inr hp hq ht hw hz))
  refine ⟨A,B,?_⟩
  intro i j h
  simp only [budGraph,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact inc ((seg ha hp).unit_edge (len 0 0))
  · exact inc ((seg hq hb).flip.unit_edge (len 1 1))
  · exact inc ((seg ht hb).flip.unit_edge (len 2 1))
  · exact inc ((seg hq hc).flip.unit_edge (len 1 2))
  · exact inc ((seg ht hc).flip.unit_edge (len 2 2))
  · exact inc aw
  · exact inc bw
  · exact inc az
  · exact inc cz
  · exact inc up
  · exact inc uq
  · exact inc vp
  · exact inc vt

theorem bud_model (d : Subcubic r) (l : K.Bud) (size : n = 5)
    {M : Model g r} (st : M.Strict) : ∃ N : Model g budGraph, N.Strict := by
  obtain ⟨A,B,inc⟩ := K.bud_support d l size
  exact relabel_model st A B inc

end Grid
end BudSupport

section AugmentRoute
variable {M : Model g r}

/-- The first part can borrow paths only in the departure row,
the last part only in the arrival column. -/
structure OrderedRoute (M : Model g r) (a b : Fin n) (P : Fin n → Fin n → Prop) where
  A : List (Fin k)
  L : List (Fin k)
  C : List (Fin k)
  simple : (A ++ L ++ C).Nodup
  first : ∀ x ∈ A, M.Allowed (fun i _ => i = a) x
  middle : ∀ x ∈ L, M.Allowed P x
  last : ∀ x ∈ C, M.Allowed (fun _ j => j = b) x
  chain : (M.e a :: ((A ++ L ++ C) ++ [M.e b])).IsChain (fun u v => g u (M.ρ v))

lemma ordered_route {a b : Fin n} {P : Fin n → Fin n → Prop}
    (A L C : List (Fin k))
    (f : ∀ x ∈ A, M.Allowed (fun i _ => i = a) x)
    (m : ∀ x ∈ L, M.Allowed P x)
    (l : ∀ x ∈ C, M.Allowed (fun _ j => j = b) x)
    (h : (M.e a :: ((A ++ L ++ C) ++ [M.e b])).IsChain (fun u v => g u (M.ρ v))) :
    Nonempty (OrderedRoute M a b P) := by
  obtain ⟨S,sub,nd,c⟩ := Model.eraseLoops h
  obtain ⟨U,V,rfl,s,t⟩ := List.sublist_append_iff.mp sub
  obtain ⟨D,E,rfl,u,v⟩ := List.sublist_append_iff.mp s
  exact ⟨D,E,V,nd,fun _ x => f _ (u.subset x),fun _ x => m _ (v.subset x),
    fun _ x => l _ (t.subset x),c⟩

/-- An alternating path from a small set S to a column outside T.
Taking the last departure from a path out of S and the first arrival
on a path into the complementary columns limits the incidences used
in between. This is the first step of the augmentation in RST §4. -/
theorem augment_route (st : M.Strict) (he : Expands g)
    (hc : ∀ j, (univ.filter fun i => g i j).card = 3)
    (S T : Finset (Fin n)) (pos : S.Nonempty) (small : T.card ≤ S.card + 1)
    (miss : ∃ j, j ∉ T) :
    ∃ a ∈ S, ∃ b ∉ T, Nonempty (OrderedRoute M a b (fun i j => i ∉ S ∧ j ∈ T)) := by
  let U := univ.filter fun x => ∃ i ∈ S, ∃ j, r i j ∧ x ∈ M.path i j
  let V := univ.filter fun x => ∃ i j, j ∉ T ∧ r i j ∧ x ∈ M.path i j
  let B := univ.image M.e ∪ U ∪ V
  have off (x) (h : x ∉ B) : x ∉ Set.range M.e := by
    rintro ⟨i,rfl⟩
    exact h (mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_univ i))))
  have out (i) : M.e i ∉ U := by
    intro m
    obtain ⟨a,_,b,f,p⟩ := (mem_filter.mp m).2
    exact M.inner a b f _ p ⟨i,rfl⟩
  have size : (T.image M.e ∪ U).card ≤ (S.image M.e ∪ U).card + 1 := by
    have dis : Disjoint (S.image M.e) U := by
      rw [disjoint_left]
      rintro _ h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact out i
    have le := card_union_le (T.image M.e) U
    rw [card_image_of_injective _ M.inj] at le
    rw [card_union_of_disjoint dis,card_image_of_injective _ M.inj]
    omega
  have gap : ∃ z ∈ B, z ∉ T.image M.e ∪ U := by
    obtain ⟨j,h⟩ := miss
    exact ⟨M.e j,mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_univ j))),
      by simp [M.inj.eq_iff,h,out]⟩
  have sub : S.image M.e ∪ U ⊆ B :=
    (union_subset_union (image_subset_image (subset_univ S)) Subset.rfl).trans subset_union_left
  obtain ⟨x,mx,y,my,ny,L,_,l,c⟩ := augment he hc M.ρ B _ _
    (fun x h => M.off x (off x h)) sub ((pos.image _).mono subset_union_left) size gap
  let P := fun i j => i ∉ S ∧ j ∈ T
  have mid : ∀ z ∈ L, M.Allowed P z := by
    intro z m
    have zoff := (l z m).1
    refine ⟨off z zoff,?_⟩
    intro i j f h
    constructor
    · exact fun a => zoff (mem_union_left _ (mem_union_right _
        (mem_filter.mpr ⟨mem_univ _,i,a,j,f,h⟩)))
    exact Classical.byContradiction fun b => zoff (mem_union_right _
      (mem_filter.mpr ⟨mem_univ _,i,j,b,f,h⟩))
  let R := fun u v => g u (M.ρ v)
  have left : ∃ a ∈ S, ∃ A : List (Fin k), (∀ z ∈ A, M.Allowed (fun i _ => i = a) z) ∧
      (M.e a :: ((A ++ L) ++ [y])).IsChain R := by
    rcases mem_union.mp mx with m|m
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp m
      exact ⟨a,ha,[],by simp,c⟩
    obtain ⟨a,ha,j,f,h⟩ := (mem_filter.mp m).2
    let Q := fun (i _ : Fin n) => i = a
    obtain ⟨D,d,p⟩ := (Model.segments (P := Q) st f h rfl).1
    refine ⟨a,ha,D ++ [x],?_,?_⟩
    · intro z m
      rcases List.mem_append.mp m with e|e
      · exact d z e
      obtain rfl := List.mem_singleton.mp e
      exact Model.allowed_on (P := Q) st f h rfl
    have u : ((M.e a :: D) ++ [x]).IsChain R := p
    have v : ([x] ++ (L ++ [y])).IsChain R := c
    simpa using u.append_overlap v (by simp)
  obtain ⟨a,ha,A,fst,p⟩ := left
  refine ⟨a,ha,?_⟩
  rcases mem_union.mp my with m|m
  · rcases mem_union.mp m with m|m
    · obtain ⟨b,_,rfl⟩ := mem_image.mp m
      exact ⟨b,fun h => ny (mem_union_left _ (mem_image_of_mem _ h)),
        ordered_route A L [] fst mid (by simp) (by simpa using p)⟩
    exact (ny (mem_union_right _ m)).elim
  obtain ⟨i,b,hb,f,h⟩ := (mem_filter.mp m).2
  let Q := fun (_ j : Fin n) => j = b
  obtain ⟨D,d,q⟩ := (Model.segments (P := Q) st f h rfl).2
  refine ⟨b,hb,ordered_route A L (y :: D) fst mid ?_ ?_⟩
  · intro z m
    rcases List.mem_cons.mp m with rfl|e
    · exact Model.allowed_on (P := Q) st f h rfl
    exact d z e
  have u : ((M.e a :: (A ++ L)) ++ [y]).IsChain R := p
  have v : ([y] ++ (D ++ [M.e b])).IsChain R := q
  simpa using u.append_overlap v (by simp)

end AugmentRoute

namespace Bud
instance (i j : Fin 5) : Decidable (budGraph i j) := by unfold budGraph; infer_instance

def spoke (a : Fin 5) := a = 3 ∨ a = 4
def rim (a : Fin 5) := a = 1 ∨ a = 2
instance (a : Fin 5) : Decidable (spoke a) := by unfold spoke; infer_instance
instance (a : Fin 5) : Decidable (rim a) := by unfold rim; infer_instance

def openHub (i j : Fin 5) := budGraph i j ∧ ¬ (i = 0 ∧ j = 0)
def joined (i j : Fin 5) := openHub i j ∨ (i = 3 ∧ j = 3)
instance (i j : Fin 5) : Decidable (openHub i j) := by unfold openHub; infer_instance
instance (i j : Fin 5) : Decidable (joined i j) := by unfold joined; infer_instance

/-- The first obstruction in RST 4.12. Joining opposite spokes after
removing the hub edge gives a subdivision of the complete bipartite
graph on two triples. The six matching signs certify the obstruction. -/
lemma obstruction {w : Fin 5 → Fin 5 → ℤˣ} {s : ℤˣ}
    (h : ∀ π : Perm (Fin 5), (∀ i, joined i (π i)) → Perm.sign π * ∏ i, w i (π i) = s) :
    False := by
  let a : Perm (Fin 5) := swap 0 3 * swap 1 2 * swap 2 4 * swap 3 4
  let b : Perm (Fin 5) := swap 0 4
  let c : Perm (Fin 5) := swap 0 4 * swap 1 3 * swap 2 3 * swap 3 4
  let d : Perm (Fin 5) := swap 0 3 * swap 2 4
  let e : Perm (Fin 5) := swap 0 4 * swap 1 2
  let f : Perm (Fin 5) := swap 0 4 * swap 1 3
  refine triple_obstruction h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

def rename (a b : Fin 5) : Perm (Fin 5) :=
  swap 3 a * (if b = 3 then 1 else swap 1 2)

lemma symmetry {a b : Fin 5} (ha : spoke a) (hb : spoke b) :
    ∀ i j, joined i j → openHub (rename a b i) (rename b a j) ∨
      (rename a b i = a ∧ rename b a j = b) := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> decide

variable {M : Model g budGraph} {a b : Fin 5}

lemma no_shortcut (hs : Pfaffian g) (ha : spoke a) (hb : spoke b)
    (p : M.Via (fun i j => i = a ∨ j = b ∨ (i = 0 ∧ j = 0)) (M.e a) (M.e b)) :
    False := by
  have bad : ¬ openHub a b := (by decide : ∀ i j, spoke i → spoke j → ¬ openHub i j) a b ha hb
  obtain ⟨L,nd,hl,c⟩ := p.simple
  obtain ⟨N,_⟩ := M.detour openHub (fun _ _ h => h.1) bad L nd (fun _ h => (hl _ h).1) c (by
    intro i j f hi hj x m u
    exact ((hl x m).2 i j f.1 u).elim (Ne.symm hi)
      (fun h => h.elim (Ne.symm hj) f.2))
  obtain ⟨w,s,h⟩ := N.signing hs
  obtain ⟨_,v⟩ := relabel_signing (r := fun i j => openHub i j ∨ (i = a ∧ j = b))
    (r' := joined) (w := w) h (rename a b) (rename b a) (symmetry ha hb)
  exact obstruction (w := fun i j => w (rename a b i) (rename b a j)) v

def core (i j : Fin 5) := (i = 0 ∧ j = 0) ∨ (rim i ∧ rim j)

def Hit (p : OrderedRoute M a b core) := ∃ i j, rim i ∧ rim j ∧ budGraph i j ∧
  ∃ x ∈ p.L, x ∈ M.path i j

/-- The middle of every such route passes through an interior pair
of a rim edge. In particular the rim cannot be bare. -/
theorem hit_rim (hs : Pfaffian g) (sa : spoke a) (sb : spoke b)
    (p : OrderedRoute M a b core) : Hit p := by
  by_contra bad
  apply no_shortcut hs sa sb (M := M)
  refine ⟨_,?_,p.chain⟩
  intro x m
  rcases List.mem_append.mp m with m|m
  · rcases List.mem_append.mp m with m|m
    · exact ⟨(p.first x m).1,fun i j f u => .inl ((p.first x m).2 i j f u)⟩
    refine ⟨(p.middle x m).1,?_⟩
    intro i j f u
    exact .inr (.inr (((p.middle x m).2 i j f u).resolve_right
      fun r => bad ⟨i,j,r.1,r.2,f,x,m,u⟩))
  exact ⟨(p.last x m).1,fun i j f u => .inr (.inl ((p.last x m).2 i j f u))⟩

theorem traverse (st : M.Strict) (he : Expands g)
    (hc : ∀ j, (univ.filter fun i => g i j).card = 3) (hs : Pfaffian g) :
    ∃ a b, spoke a ∧ spoke b ∧ ∃ p : OrderedRoute M a b core, Hit p := by
  let S : Finset (Fin 5) := {3,4}
  let T : Finset (Fin 5) := {0,1,2}
  obtain ⟨a,ha,b,hb,⟨p⟩⟩ := augment_route st he hc S T (by decide) (by decide) (by decide)
  have sa : spoke a := (by decide : ∀ x ∈ S, spoke x) a ha
  have sb : spoke b := (by decide : ∀ x ∉ T, spoke x) b hb
  have sub : ∀ i j, budGraph i j → i ∉ S ∧ j ∈ T → core i j := by
    unfold core
    decide
  let q : OrderedRoute M a b core :=
    ⟨p.A,p.L,p.C,p.simple,p.first,fun x m => ⟨(p.middle x m).1,fun i j f u =>
      sub i j f ((p.middle x m).2 i j f u)⟩,p.last,p.chain⟩
  exact ⟨a,b,sa,sb,q,hit_rim hs sa sb q⟩

end Bud

def BudRoute (g : Fin k → Fin k → Prop) :=
  ∃ M : Model g budGraph, M.Strict ∧ ∃ a b, Bud.spoke a ∧ Bud.spoke b ∧
    ∃ p : OrderedRoute M a b Bud.core, Bud.Hit p

theorem Minimal.route_or_stem (h : Minimal g r) (d : Subcubic r)
    (he : Expands g) (hc : ∀ j, (univ.filter fun i => g i j).card = 3)
    (hs : Pfaffian g) : BudRoute g ∨ ∃ K : Grid r, K.Stem := by
  obtain ⟨_,_,_,M,st⟩ := h.candidate
  obtain ⟨K,⟨l,size⟩|s⟩ := h.bud_or_stem d (M.signing hs)
  · obtain ⟨N,t⟩ := K.bud_model d l size st
    exact .inl ⟨N,t,Bud.traverse t he hc hs⟩
  exact .inr ⟨K,s⟩

section BranchMove
variable {M N D : Model g r} {a b : Fin n} {x : Fin k}

/-- At a degree-two row either incident path can be shortened by
extending the other one in the reverse direction. Track the matching
on the complement of the moving row, including the branch columns. -/
structure Moves (M N : Model g r) (a : Fin n) : Prop where
  cols : ∀ j, N.ρ (N.e j) = M.ρ (M.e j)
  rest : ∀ z, M.Allowed (fun i _ => i ≠ a) z → N.ρ z = M.ρ z ∧
    ∀ P, M.Allowed P z → N.Allowed P z

lemma Moves.trans (h : Moves M N a) (l : Moves N D a) : Moves M D a := by
  refine ⟨fun j => (l.cols j).trans (h.cols j),?_⟩
  intro z m
  obtain ⟨e,f⟩ := h.rest z m
  obtain ⟨u,v⟩ := l.rest z (f _ m)
  exact ⟨u.trans e,fun P w => v P (f P w)⟩

def TwoArms (r : Fin n → Fin n → Prop) (a : Fin n) :=
  ∀ j i l, r a j → r a i → r a l → i ≠ j → l ≠ j → i = l

lemma move_once (st : M.Strict) (deg : TwoArms r a) (edge : r a b)
    {L : List (Fin k)} (eq : M.path a b = x :: L) :
    ∃ N : Model g r, N.Strict ∧ Moves M N a ∧ N.e a = x ∧ N.path a b = L ∧
      ∀ i j, i ≠ a → N.path i j = M.path i j := by
  let y := M.e a
  let τ := swap y x
  let μ := M.ρ * τ
  let e := τ ∘ M.e
  let p := fun i j => if i = a then (if j = b then L else y :: M.path i j)
    else M.path i j
  have mx : x ∈ M.path a b := by simp [eq]
  have out := M.inner a b edge x mx
  have xy : x ≠ y := fun h => out ⟨a,h.symm⟩
  have col (j) : μ (e j) = M.ρ (M.e j) := by simp [μ,e,τ]
  have ea : e a = x := swap_apply_left _ _
  have other (i) (ne : i ≠ a) : e i = M.e i :=
    swap_apply_of_ne_of_ne (fun h => ne (M.inj h)) (fun h => out ⟨i,h⟩)
  have yn : y ∉ Set.range e := by
    rintro ⟨i,h⟩
    by_cases u : i = a
    · subst i; exact xy (ea.symm.trans h)
    rw [other i u] at h
    exact u (M.inj h)
  have fixed (z) (f : z ∉ Set.range M.e) (v : z ≠ x) : μ z = M.ρ z := by
    rw [show μ z = M.ρ (swap y x z) from rfl,
      swap_apply_of_ne_of_ne (fun h => f ⟨a,h.symm⟩) v]
  have keep (i j) (f : r i j) (ne : i = a → j ≠ b) (z) (m : z ∈ M.path i j) :
      μ z = M.ρ z := by
    apply fixed z (M.inner i j f z m)
    rintro rfl
    obtain ⟨h,l⟩ := st _ _ _ _ f edge _ m mx
    exact ne h l
  have part (i j) (f : r i j) (z) (m : z ∈ p i j) :
      (z = y ∧ i = a ∧ j ≠ b) ∨ (z ∈ M.path i j ∧ z ≠ x) := by
    by_cases u : i = a
    · subst i
      by_cases v : j = b
      · subst j
        simp only [p,if_true] at m
        have w := M.simple a b edge
        rw [eq,List.nodup_cons] at w
        exact .inr ⟨by simp [eq,m],by rintro rfl; exact w.1 m⟩
      simp only [p,if_true,if_neg v,List.mem_cons] at m
      rcases m with t|m
      · exact .inl ⟨t,rfl,v⟩
      exact .inr ⟨m,by rintro rfl; exact v (st _ _ _ _ f edge _ m mx).2⟩
    simp only [p,if_neg u] at m
    exact .inr ⟨m,by rintro rfl; exact u (st _ _ _ _ f edge _ m mx).1⟩
  have uniq (i j t u) (f : r i j) (q : r t u) (z)
      (m : z ∈ p i j) (w : z ∈ p t u) : i = t ∧ j = u := by
    rcases part i j f z m with ⟨rfl,rfl,v⟩|⟨m,_⟩
    · rcases part t u q _ w with ⟨_,rfl,h⟩|⟨w,_⟩
      · exact ⟨rfl,deg b j u edge f q v h⟩
      exact (M.inner t u q _ w ⟨_,rfl⟩).elim
    rcases part t u q z w with ⟨h,_,_⟩|⟨w,_⟩
    · exact (M.inner i j f z m ⟨a,h.symm⟩).elim
    exact st i j t u f q z m w
  have old := M.chain a b edge
  rw [eq,List.cons_append,List.isChain_cons_cons] at old
  have chain (i j) (f : r i j) :
      (e i :: (p i j ++ [e j])).IsChain (fun u v => g u (μ v)) := by
    by_cases u : i = a
    · subst i
      rw [ea]
      by_cases v : j = b
      · subst j
        simp only [p,if_true]
        apply Side.reindexChain old.2 _ (col b)
        intro z m
        apply fixed z (M.inner a b edge z (by simp [eq,m]))
        rintro rfl
        have nd := M.simple a b edge
        rw [eq,List.nodup_cons] at nd
        exact nd.1 m
      simp only [p,if_true,if_neg v,List.cons_append,List.isChain_cons_cons]
      exact ⟨by simpa [μ,τ] using M.off x out,
        Side.reindexChain (M.chain _ _ f) (keep a j f fun _ => v) (col j)⟩
    rw [other i u,show p i j = M.path i j from if_neg u]
    exact Side.reindexChain (M.chain _ _ f) (keep i j f fun t => (u t).elim) (col j)
  have nd (i j) (f : r i j) : (p i j).Nodup := by
    by_cases u : i = a
    · subst i
      by_cases v : j = b
      · subst j
        have d := M.simple a b edge
        rw [eq,List.nodup_cons] at d
        simpa [p] using d.2
      simp only [p,if_true,if_neg v,List.nodup_cons]
      exact ⟨fun m => M.inner a j f y m ⟨a,rfl⟩,M.simple _ _ f⟩
    simpa [p,u] using M.simple i j f
  have inner (i j) (f : r i j) (z) (m : z ∈ p i j) : z ∉ Set.range e := by
    rcases part i j f z m with ⟨h,_,_⟩|⟨m,v⟩
    · exact h.symm ▸ yn
    rintro ⟨l,t⟩
    by_cases u : l = a
    · subst l; exact v (t.symm.trans ea)
    exact M.inner i j f z m ⟨l,(other l u).symm.trans t⟩
  have off (z) (h : z ∉ Set.range e) : g z (μ z) := by
    by_cases t : z = y
    · subst z; simpa [μ,τ,y] using old.1
    have w : z ∉ Set.range M.e := by
      rintro ⟨i,rfl⟩
      by_cases u : i = a
      · exact t (congrArg M.e u)
      exact h ⟨i,other i u⟩
    rw [fixed z w (fun u => h ⟨a,ea.trans u.symm⟩)]
    exact M.off z w
  let N : Model g r := ⟨e,τ.injective.comp M.inj,μ,p,off,chain,nd,inner,
    fun i j t u f q z m w => .inl (uniq i j t u f q z m w).1⟩
  refine ⟨N,uniq,⟨col,?_⟩,ea,by simp [N,p],fun _ _ h => if_neg h⟩
  intro z h
  have v : z ≠ x := by rintro rfl; exact h.2 _ _ edge mx rfl
  refine ⟨fixed z h.1 v,?_⟩
  intro P l
  constructor
  · rintro ⟨i,t⟩
    by_cases u : i = a
    · subst i; exact v (t.symm.trans ea)
    exact h.1 ⟨i,(other i u).symm.trans t⟩
  intro i j f m
  rcases part i j f z m with ⟨t,_,_⟩|⟨m,_⟩
  · exact (h.1 ⟨a,t.symm⟩).elim
  exact l.2 i j f m
lemma move_along (st : M.Strict) (deg : TwoArms r a) (edge : r a b)
    (m : x ∈ M.path a b) :
    ∃ N : Model g r, N.Strict ∧ Moves M N a ∧ N.e a = x := by
  obtain ⟨U,V,u⟩ := List.mem_iff_append.mp m
  clear m
  induction U generalizing M with
  | nil =>
    obtain ⟨N,t,s,e,_⟩ := move_once st deg edge u
    exact ⟨N,t,s,e⟩
  | cons z U ih =>
    obtain ⟨N,t,s,e,l,_⟩ := move_once st deg edge (x := z) (L := U ++ x :: V) u
    obtain ⟨D,d,f,w⟩ := ih t l
    exact ⟨D,d,s.trans f,w⟩

/-- Drop the initial part up through the last pair lying on a
path from the departure branch. -/
lemma last_visit {α : Type} (P : α → Prop) (L : List α) :
    (∀ z ∈ L, ¬ P z) ∨ ∃ U x V, L = U ++ x :: V ∧ P x ∧ ∀ z ∈ V, ¬ P z := by
  induction L with
  | nil => exact .inl (by simp)
  | cons z L ih =>
    rcases ih with h|⟨U,x,V,rfl,t,w⟩
    · by_cases u : P z
      · exact .inr ⟨[],z,L,rfl,u,h⟩
      exact .inl (by simp [u]; exact h)
    exact .inr ⟨z :: U,x,V,rfl,t,w⟩

theorem clean_start (st : M.Strict) (deg : TwoArms r a)
    {P : Fin n → Fin n → Prop}
    (via : M.Via (fun i j => i = a ∨ P i j) (M.e a) (M.e b)) :
    ∃ N : Model g r, N.Strict ∧ N.Via P (N.e a) (N.e b) := by
  obtain ⟨L,l,c⟩ := via
  let onRow := fun z => ∃ j, r a j ∧ z ∈ M.path a j
  have avoid (z) (m : z ∈ L) (h : ¬ onRow z) :
      M.Allowed (fun i _ => i ≠ a) z ∧ M.Allowed P z := by
    have v (i j) (f : r i j) (w : z ∈ M.path i j) : i ≠ a := by
      rintro rfl
      exact h ⟨j,f,w⟩
    exact ⟨⟨(l z m).1,v⟩,⟨(l z m).1,fun i j f w =>
      ((l z m).2 i j f w).resolve_left (v i j f w)⟩⟩
  rcases last_visit onRow L with h|⟨U,x,V,eq,⟨j,f,m⟩,h⟩
  · exact ⟨M,st,L,fun z m => (avoid z m (h z m)).2,c⟩
  obtain ⟨N,t,s,e⟩ := move_along st deg f m
  have rest (z) (p : z ∈ V) : N.ρ z = M.ρ z ∧ N.Allowed P z := by
    obtain ⟨d,w⟩ := avoid z (by simp [eq,p]) (h z p)
    obtain ⟨u,v⟩ := s.rest z d
    exact ⟨u,v P w⟩
  have cut : ((M.e a :: U) ++ (x :: (V ++ [M.e b]))).IsChain
      (fun u v => g u (M.ρ v)) := by simpa [eq] using c
  refine ⟨N,t,V,fun z p => (rest z p).2,?_⟩
  rw [e]
  exact Side.reindexChain cut.right_of_append (fun z p => (rest z p).1) (s.cols b)

def mirror (M : Model g r) : Model (fun i j => g j i) (fun i j => r j i) where
  e := M.ρ ∘ M.e
  inj := M.ρ.injective.comp M.inj
  ρ := M.ρ.symm
  path i j := (M.path j i).reverse.map M.ρ
  off := by
    intro x h
    have f : M.ρ.symm x ∉ Set.range M.e := by
      rintro ⟨i,e⟩
      exact h ⟨i,by simp [e]⟩
    simpa using M.off _ f
  chain := by
    intro i j f
    have t : (M.e j :: (M.path j i ++ [M.e i])).reverse.IsChain
        (fun u v => g v (M.ρ u)) := List.isChain_reverse.mpr (M.chain j i f)
    have w : ((M.e j :: (M.path j i ++ [M.e i])).reverse.map M.ρ).IsChain
        (fun u v => g (M.ρ.symm v) u) := by
      rw [List.isChain_map]
      simpa using t
    simpa using w
  simple i j f := (List.nodup_reverse.mpr (M.simple j i f)).map M.ρ.injective
  inner := by
    intro i j f z h
    obtain ⟨u,pm,rfl⟩ := List.mem_map.mp h
    rintro ⟨l,e⟩
    exact M.inner j i f u (List.mem_reverse.mp pm) ⟨l,M.ρ.injective e⟩
  separate := by
    intro i j a b f h z p q
    obtain ⟨u,pm,rfl⟩ := List.mem_map.mp p
    obtain ⟨v,qm,e⟩ := List.mem_map.mp q
    obtain rfl := M.ρ.injective e
    exact (M.separate j i b a f h _ (List.mem_reverse.mp pm) (List.mem_reverse.mp qm)).symm

lemma mirror_strict (st : M.Strict) : (mirror M).Strict := by
  intro i j a b f h z p q
  obtain ⟨u,pm,rfl⟩ := List.mem_map.mp p
  obtain ⟨v,qm,e⟩ := List.mem_map.mp q
  obtain rfl := M.ρ.injective e
  exact (st j i b a f h _ (List.mem_reverse.mp pm) (List.mem_reverse.mp qm)).symm

lemma mirror_via {P : Fin n → Fin n → Prop} (h : M.Via P (M.e a) (M.e b)) :
    (mirror M).Via (fun i j => P j i) ((mirror M).e b) ((mirror M).e a) := by
  obtain ⟨L,l,c⟩ := h
  refine ⟨L.reverse.map M.ρ,?_,?_⟩
  · intro z p
    obtain ⟨u,pm,rfl⟩ := List.mem_map.mp p
    obtain ⟨v,w⟩ := l u (List.mem_reverse.mp pm)
    refine ⟨?_,?_⟩
    · rintro ⟨i,e⟩
      exact v ⟨i,M.ρ.injective e⟩
    intro i j f h
    obtain ⟨y,m,e⟩ := List.mem_map.mp h
    obtain rfl := M.ρ.injective e
    exact w j i f (List.mem_reverse.mp m)
  have t : (M.e a :: (L ++ [M.e b])).reverse.IsChain
      (fun u v => g v (M.ρ u)) := List.isChain_reverse.mpr c
  have w : ((M.e a :: (L ++ [M.e b])).reverse.map M.ρ).IsChain
      (fun u v => g (M.ρ.symm v) u) := by
    rw [List.isChain_map]
    simpa using t
  simpa [mirror] using w

/-- In a strict model, an alternating connection between two
degree-two branches can be made to avoid all the borrowed paths at
both ends, retaining only the permitted internal incidences. -/
theorem clean_ends (st : M.Strict) (da : TwoArms r a) (db : TwoArms (fun i j => r j i) b)
    {P : Fin n → Fin n → Prop}
    (via : M.Via (fun i j => i = a ∨ j = b ∨ P i j) (M.e a) (M.e b)) :
    ∃ N : Model g r, N.Strict ∧ N.Via P (N.e a) (N.e b) := by
  obtain ⟨N,t,h⟩ := clean_start st da (P := fun i j => j = b ∨ P i j) via
  obtain ⟨D,d,l⟩ := clean_start (mirror_strict t) db (P := fun i j => P j i) (mirror_via h)
  exact ⟨mirror D,mirror_strict d,mirror_via l⟩

end BranchMove
section Splicing

/-- RST §4, adjoining a path from a to the new column of a subdivided
edge (i,j). Both new vertices have index zero. -/
def attach (r : Fin n → Fin n → Prop) (a i j : Fin n) :
    Fin (n+1) → Fin (n+1) → Prop :=
  Fin.cases (motive := fun _ => Fin (n+1) → Prop)
    (fun v => v = 0 ∨ v = j.succ)
    (fun t => Fin.cases (motive := fun _ => Prop) (t = i ∨ t = a)
      (fun u => r t u ∧ ¬ (t = i ∧ u = j)))

/-- After using an edge, its next eligible part is the portion
incident to the original row. -/
def remaining (P : Fin n → Fin n → Prop) (i : Fin n) :
    Fin (n+1) → Fin (n+1) → Prop :=
  Fin.cases (motive := fun _ => Fin (n+1) → Prop)
    (fun _ => False) (fun t => Fin.cases (motive := fun _ => Prop) (t = i) (P t))

variable {M : Model g r} {a b i j : Fin n} {x : Fin k} {P : Fin n → Fin n → Prop}

lemma attach_cases {t u : Fin (n+1)} (h : attach r a i j t u) :
    (t = 0 ∧ u = 0) ∨ (t = 0 ∧ u = j.succ) ∨ (t = i.succ ∧ u = 0) ∨
    (t = a.succ ∧ u = 0) ∨
    ∃ c d, t = c.succ ∧ u = d.succ ∧ r c d ∧ ¬ (c = i ∧ d = j) := by
  cases t using Fin.cases with
  | zero =>
    change u = 0 ∨ u = j.succ at h
    exact h.elim (fun e => .inl ⟨rfl,e⟩) (fun e => .inr (.inl ⟨rfl,e⟩))
  | succ c =>
    cases u using Fin.cases with
    | zero =>
      simp only [attach,Fin.cases_succ,Fin.cases_zero] at h
      rcases h with rfl|rfl
      · exact .inr (.inr (.inl ⟨rfl,rfl⟩))
      exact .inr (.inr (.inr (.inl ⟨rfl,rfl⟩)))
    | succ d =>
      simp only [attach,Fin.cases_succ] at h
      exact .inr (.inr (.inr (.inr ⟨c,d,rfl,rfl,h⟩)))

lemma fresh_arms (r : Fin n → Fin n → Prop) (a i j : Fin n) :
    TwoArms (attach r a i j) 0 := by
  intro u v w f h l vu wu
  change u = 0 ∨ u = j.succ at f
  change v = 0 ∨ v = j.succ at h
  change w = 0 ∨ w = j.succ at l
  rcases f with rfl|rfl <;> rcases h with rfl|rfl <;> rcases l with rfl|rfl <;> simp_all

/-- Expose a matched pair x inside an old path and attach a new
path A to it. The rest of the connection D may meet the suffix of
the split path. It cannot reuse any part of A. -/
theorem splice_route (st : M.Strict) (f : r i j) (ne : i ≠ a)
    (mx : x ∈ M.path i j) {A D : List (Fin k)}
    (nd : (A ++ x :: D).Nodup)
    (out : ∀ z ∈ A, M.Allowed (fun _ _ => False) z)
    (rest : ∀ z ∈ D, M.Allowed P z)
    (route : (M.e a :: ((A ++ x :: D) ++ [M.e b])).IsChain fun u v => g u (M.ρ v)) :
    ∃ N : Model g (attach r a i j), N.Strict ∧
      N.Via (fun c d => c = 0 ∨ remaining P i c d) (N.e 0) (N.e b.succ) := by
  obtain ⟨U,V,eq⟩ := List.mem_iff_append.mp mx
  let e : Fin (n+1) → Fin k := Fin.cases (motive := fun _ => Fin k) x M.e
  let p : Fin (n+1) → Fin (n+1) → List (Fin k) :=
    Fin.cases (motive := fun _ => Fin (n+1) → List (Fin k))
      (fun v => if v = 0 then [] else V)
      (fun t => Fin.cases (motive := fun _ => List (Fin k))
        (if t = i then U else A) (M.path t))
  have xout := M.inner i j f x mx
  have inj : Function.Injective e := by
    intro c d h
    cases c using Fin.cases <;> cases d using Fin.cases <;> simp [e,M.inj.eq_iff] at h ⊢
    · exact (xout ⟨_,h.symm⟩).elim
    exact (xout ⟨_,h⟩).elim
    exact h
  have off (z) (h : z ∉ Set.range e) : g z (M.ρ z) := by
    apply M.off
    rintro ⟨t,rfl⟩
    exact h ⟨t.succ,by simp [e]⟩
  have c := M.chain i j f
  rw [eq] at c
  have left : (((M.e i :: U) ++ [x]) ++ (V ++ [M.e j])).IsChain
      (fun u v => g u (M.ρ v)) := by simpa using c
  have right : ((M.e i :: U) ++ (x :: (V ++ [M.e j]))).IsChain
      (fun u v => g u (M.ρ v)) := by simpa using c
  have dep : (((M.e a :: A) ++ [x]) ++ (D ++ [M.e b])).IsChain
      (fun u v => g u (M.ρ v)) := by simpa using route
  have arr : ((M.e a :: A) ++ (x :: (D ++ [M.e b]))).IsChain
      (fun u v => g u (M.ρ v)) := by simpa using route
  have chain (t u) (h : attach r a i j t u) :
      (e t :: (p t u ++ [e u])).IsChain (fun z w => g z (M.ρ w)) := by
    rcases attach_cases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨t,u,rfl,rfl,l,_⟩
    · exact List.isChain_pair.mpr (M.off _ xout)
    · simpa [p,e] using right.right_of_append
    · simpa [p,e] using left.left_of_append
    · simpa [p,e,ne.symm] using dep.left_of_append
    simpa [p,e] using M.chain t u l
  have old := M.simple i j f
  rw [eq,List.nodup_append,List.nodup_cons] at old
  rw [List.nodup_append,List.nodup_cons] at nd
  have simple (t u) (h : attach r a i j t u) : (p t u).Nodup := by
    rcases attach_cases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨t,u,rfl,rfl,l,_⟩
    · simp [p]
    · simpa [p] using old.2.1.2
    · simpa [p] using old.1
    · simpa [p,ne.symm] using nd.1
    simpa [p] using M.simple t u l
  let tag := fun (z : Fin k) (c d : Fin n) =>
    if c = i ∧ d = j then
      if z ∈ U then (i.succ,(0 : Fin (n+1))) else (0,j.succ)
    else (c.succ,d.succ)
  have origin (t u) (h : attach r a i j t u) (z) (m : z ∈ p t u) :
      z ≠ x ∧ ((z ∈ A ∧ t = a.succ ∧ u = 0) ∨
        ∃ c d, r c d ∧ z ∈ M.path c d ∧ (t,u) = tag z c d) := by
    rcases attach_cases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨t,u,rfl,rfl,l,w⟩
    · simp [p] at m
    · simp [p] at m
      have no : z ∉ U := fun h => old.2.2 z h z (by simp [m]) rfl
      exact ⟨fun h => old.2.1.1 (h ▸ m),.inr ⟨i,j,f,by simp [eq,m],by simp [tag,no]⟩⟩
    · simp [p] at m
      exact ⟨old.2.2 z m x (by simp),.inr ⟨i,j,f,by simp [eq,m],by simp [tag,m]⟩⟩
    · simp [p,ne.symm] at m
      exact ⟨nd.2.2 z m x (by simp),.inl ⟨m,rfl,rfl⟩⟩
    simp [p] at m
    exact ⟨by rintro rfl; exact w (st _ _ _ _ l f _ m mx),
      .inr ⟨t,u,l,m,by simp [tag,w]⟩⟩
  have inner (t u) (h : attach r a i j t u) (z) (m : z ∈ p t u) :
      z ∉ Set.range e := by
    obtain ⟨v,l⟩ := origin _ _ h z m
    have init : z ∉ Set.range M.e := by
      rcases l with ⟨w,_⟩|⟨c,d,q,w,_⟩
      · exact (out z w).1
      exact M.inner c d q z w
    rintro ⟨b,t⟩
    cases b using Fin.cases with
    | zero => exact v t.symm
    | succ b => exact init ⟨b,by simpa [e] using t⟩
  have uniq (t u v w) (h : attach r a i j t u) (l : attach r a i j v w)
      (z) (m : z ∈ p t u) (q : z ∈ p v w) : t = v ∧ u = w := by
    rcases (origin _ _ h z m).2 with ⟨s,rfl,rfl⟩|⟨c,d,o,s,E⟩ <;>
      rcases (origin _ _ l z q).2 with ⟨t,rfl,rfl⟩|⟨b,y,F,t,H⟩
    · exact ⟨rfl,rfl⟩
    · exact ((out z s).2 b y F t).elim
    · exact ((out z t).2 c d o s).elim
    obtain ⟨rfl,rfl⟩ := st _ _ _ _ o F z s t
    exact Prod.mk.inj (E.trans H.symm)
  let N : Model g (attach r a i j) := ⟨e,inj,M.ρ,p,off,chain,simple,inner,
    fun t u v w h l z m q => .inl (uniq t u v w h l z m q).1⟩
  refine ⟨N,uniq,D,?_,?_⟩
  · intro z m
    constructor
    · rintro ⟨t,h⟩
      cases t using Fin.cases with
      | zero => change x = z at h; exact nd.2.1.1 (h.symm ▸ m)
      | succ t => exact (rest z m).1 ⟨t,by simpa [N,e] using h⟩
    intro t u h l
    rcases attach_cases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨t,u,rfl,rfl,w,_⟩
    · exact .inl rfl
    · exact .inl rfl
    · exact .inr (by simp [remaining])
    · exact (nd.2.2 z (by simpa [N,p,ne.symm] using l) z (by simp [m]) rfl).elim
    have val := (rest z m).2 t u w (by simpa [N,p] using l)
    exact .inr (by simpa [remaining] using val)
  simpa [N,e] using arr.right_of_append

def addEdge (r : Fin n → Fin n → Prop) (a b : Fin n) :=
  fun i j => r i j ∨ (i = a ∧ j = b)

lemma add_outside (st : M.Strict) (miss : ¬ r a b)
    (v : M.Via (fun _ _ => False) (M.e a) (M.e b)) :
    ∃ N : Model g (addEdge r a b), N.Strict := by
  obtain ⟨L,nd,l,c⟩ := v.simple
  obtain ⟨N,_,_,e,old⟩ := M.detour r (fun _ _ h => h) miss L nd
    (fun z m => (l z m).1) c (fun i j f _ _ z m w => (l z m).2 i j f w)
  refine ⟨N,?_⟩
  intro i j t u f q z m w
  rcases f with f|⟨rfl,rfl⟩ <;> rcases q with q|⟨rfl,rfl⟩
  · rw [old i j f] at m
    rw [old t u q] at w
    exact st _ _ _ _ f q z m w
  · rw [old i j f] at m
    rw [e] at w
    exact ((l z w).2 i j f m).elim
  · rw [e] at m
    rw [old t u q] at w
    exact ((l z m).2 t u q w).elim
  exact ⟨rfl,rfl⟩

lemma first_visit {α : Type} (P : α → Prop) (L : List α) :
    (∀ z ∈ L, ¬ P z) ∨ ∃ U x V, L = U ++ x :: V ∧ P x ∧ ∀ z ∈ U, ¬ P z := by
  rcases last_visit P L.reverse with h|⟨U,x,V,e,t,l⟩
  · exact .inl fun z m => h _ (List.mem_reverse.mpr m)
  exact .inr ⟨V.reverse,x,U.reverse,by simpa using congrArg List.reverse e,
    t,fun z m => l z (List.mem_reverse.mp m)⟩

lemma next_route (st : M.Strict) (miss : ¬ r a b)
    (fresh : ∀ j, ¬ P a j)
    (via : M.Via P (M.e a) (M.e b)) :
    (∃ N : Model g (addEdge r a b), N.Strict) ∨
    ∃ i j, r i j ∧ P i j ∧ ∃ N : Model g (attach r a i j), N.Strict ∧
      N.Via (remaining P i) (N.e 0) (N.e b.succ) := by
  obtain ⟨L,nd,l,c⟩ := via.simple
  let here := fun z => ∃ i j, r i j ∧ z ∈ M.path i j
  have outside (z) (m : z ∈ L) (h : ¬ here z) : M.Allowed (fun _ _ => False) z :=
    ⟨(l _ m).1,fun i j f p => h ⟨i,j,f,p⟩⟩
  rcases first_visit here L with h|⟨A,x,D,rfl,⟨i,j,f,m⟩,h⟩
  · exact .inl (add_outside st miss ⟨L,fun z m => outside z m (h z m),c⟩)
  have v := (l x (by simp)).2 i j f m
  have ne : i ≠ a := by rintro rfl; exact fresh j v
  obtain ⟨N,t,s⟩ := splice_route st f ne m nd
    (fun z u => outside z (List.mem_append_left _ u) (h z u))
    (fun z u => l z (by simp [u])) c
  exact .inr ⟨i,j,f,v,clean_start t (fresh_arms _ _ _ _) s⟩

/-- A finite sequence of edge attachments, ending with an edge to
the target column or to the interior of an edge meeting that column.
The length counts the new vertex pairs.
Every partial graph has a conformal subdivision in the same host. -/
inductive Augmented (g : Fin k → Fin k → Prop) :
    {n : ℕ} → (Fin n → Fin n → Prop) → (Fin n → Fin n → Prop) →
      Fin n → Fin n → ℕ → Prop where
  | finish {n : ℕ} {r P : Fin n → Fin n → Prop} {a b : Fin n}
      (done : ∃ N : Model g (addEdge r a b), N.Strict) :
      Augmented g r P a b 0
  | land {n : ℕ} {r P : Fin n → Fin n → Prop} {a b i : Fin n}
      (edge : r i b) (allowed : P i b)
      (done : ∃ N : Model g (attach r a i b), N.Strict) :
      Augmented g r P a b 1
  | step {n : ℕ} {r P : Fin n → Fin n → Prop} {a b i j : Fin n} {s : ℕ}
      (edge : r i j) (allowed : P i j) (away : j ≠ b)
      (partialModel : ∃ N : Model g (attach r a i j), N.Strict)
      (tail : Augmented g (attach r a i j) (remaining P i) 0 b.succ s) :
      Augmented g r P a b (s+1)

/-- Each splice uses another pair of host vertices, so the process
must terminate. The new starting branch always has two arms. -/
theorem to_augmentation {n : ℕ} {r P : Fin n → Fin n → Prop} {M : Model g r}
    {a b : Fin n} (st : M.Strict) (miss : ¬ r a b)
    (fresh : ∀ j, ¬ P a j)
    (via : M.Via P (M.e a) (M.e b)) :
    ∃ s, s + n ≤ k ∧ Augmented g r P a b s := by
  have size : n ≤ k := by simpa using Fintype.card_le_of_injective _ M.inj
  rcases next_route st miss fresh via with done|⟨i,j,f,h,N,t,l⟩
  · exact ⟨0,by omega,.finish done⟩
  have big : n+1 ≤ k := by simpa using Fintype.card_le_of_injective _ N.inj
  by_cases v : j = b
  · subst j
    exact ⟨1,by omega,.land f h ⟨N,t⟩⟩
  have gap : ¬ attach r a i j 0 b.succ := by simp [attach,Ne.symm v]
  have small (u) : ¬ remaining P i 0 u := by simp [remaining]
  obtain ⟨s,d,p⟩ := to_augmentation t gap small l
  exact ⟨s+1,by omega,.step f h v ⟨N,t⟩ p⟩
termination_by k - n
decreasing_by omega

end Splicing

section ObtainAugmentation
variable {M : Model g r} {a b : Fin n} {P : Fin n → Fin n → Prop}

lemma OrderedRoute.via (p : OrderedRoute M a b P) :
    M.Via (fun i j => i = a ∨ j = b ∨ P i j) (M.e a) (M.e b) := by
  refine ⟨_,?_,p.chain⟩
  intro z m
  rcases List.mem_append.mp m with m|m
  · rcases List.mem_append.mp m with m|m
    · exact ⟨(p.first z m).1,fun i j f w => .inl ((p.first z m).2 i j f w)⟩
    exact ⟨(p.middle z m).1,fun i j f w => .inr (.inr ((p.middle z m).2 i j f w))⟩
  exact ⟨(p.last z m).1,fun i j f w => .inr (.inl ((p.last z m).2 i j f w))⟩

/-- The degree-two case of RST 4.3 in the cubic host. When b also
has degree at most two we can insist that the last attachment is
directly to b, as in the application to Bud. -/
theorem augmentation (st : M.Strict) (he : Expands g)
    (hc : ∀ j, (univ.filter fun i => g i j).card = 3)
    (S T : Finset (Fin n)) (pos : S.Nonempty) (small : T.card ≤ S.card + 1)
    (miss : ∃ j, j ∉ T) (cov : ∀ i ∈ S, ∀ j, r i j → j ∈ T)
    (deg : ∀ i ∈ S, TwoArms r i) :
    ∃ a ∈ S, ∃ b ∉ T, ∃ s, s + n ≤ k ∧
      Augmented g r (fun i j => i ∉ S ∧
        (j ∈ T ∨ (j = b ∧ ¬ TwoArms (fun x y => r y x) b))) a b s := by
  obtain ⟨a,ha,b,hb,⟨p⟩⟩ := augment_route st he hc S T pos small miss
  have gap : ¬ r a b := fun h => hb (cov a ha b h)
  let Q := fun i j => i ∉ S ∧ (j ∈ T ∨ (j = b ∧ ¬ TwoArms (fun x y => r y x) b))
  have fresh (j) : ¬ Q a j := fun h => h.1 ha
  refine ⟨a,ha,b,hb,?_⟩
  by_cases d : TwoArms (fun x y => r y x) b
  · obtain ⟨N,t,v⟩ := clean_ends st (deg a ha) d p.via
    exact to_augmentation t gap fresh (v.mono fun _ _ h => ⟨h.1,.inl h.2⟩)
  have q : M.Via (fun i j => i = a ∨ Q i j) (M.e a) (M.e b) := by
    obtain ⟨L,l,c⟩ := p.via
    refine ⟨L,?_,c⟩
    intro z m
    refine ⟨(l z m).1,?_⟩
    intro i j f w
    rcases (l z m).2 i j f w with h|rfl|h
    · exact .inl h
    · exact .inr ⟨fun u => hb (cov i u _ f),.inr ⟨rfl,d⟩⟩
    exact .inr ⟨h.1,.inl h.2⟩
  obtain ⟨N,t,v⟩ := clean_start st (deg a ha) q
  exact to_augmentation t gap fresh v

end ObtainAugmentation

namespace Bud
variable {a b : Fin 5}

lemma arms (h : spoke a) : TwoArms budGraph a := by
  rcases h with rfl|rfl <;> unfold TwoArms <;> decide

lemma arms_col (h : spoke b) : TwoArms (fun i j => budGraph j i) b := by
  rcases h with rfl|rfl <;> unfold TwoArms <;> decide

lemma core_away (sa : spoke a) : ∀ j, ¬ core a j := by
  rcases sa with rfl|rfl <;> unfold core <;> decide

lemma core_away_col (sb : spoke b) : ∀ i, ¬ core i b := by
  rcases sb with rfl|rfl <;> unfold core <;> decide

lemma no_finish (hs : Pfaffian g) (sa : spoke a) (sb : spoke b)
    (h : ∃ N : Model g (addEdge budGraph a b), N.Strict) : False := by
  obtain ⟨N,_⟩ := h
  obtain ⟨w,s,h⟩ := N.signing hs
  have sub (i j) (q : joined i j) : addEdge budGraph a b (rename a b i) (rename b a j) :=
    (symmetry sa sb i j q).imp (fun t => t.1) id
  obtain ⟨_,v⟩ := relabel_signing (w := w) h (rename a b) (rename b a) sub
  exact obstruction (w := fun i j => w (rename a b i) (rename b a j)) v

theorem extend_route (hs : Pfaffian g) {M : Model g budGraph} (st : M.Strict)
    (sa : spoke a) (sb : spoke b) (p : OrderedRoute M a b core) :
    ∃ s, 1 ≤ s ∧ s + 5 ≤ k ∧ Augmented g budGraph core a b s := by
  obtain ⟨N,t,v⟩ := clean_ends st (arms sa) (arms_col sb) p.via
  have gap := (by decide : ∀ i j, spoke i → spoke j → ¬ budGraph i j) a b sa sb
  obtain ⟨s,d,h⟩ := to_augmentation t gap (core_away sa) v
  refine ⟨s,?_,d,h⟩
  cases h with
  | finish h => exact (no_finish hs sa sb h).elim
  | land _ h => exact (core_away_col sb _ h).elim
  | step => omega

end Bud

def BudAugmentation (g : Fin k → Fin k → Prop) :=
  ∃ a b, Bud.spoke a ∧ Bud.spoke b ∧ ∃ s, 1 ≤ s ∧ s + 5 ≤ k ∧
    Augmented g budGraph Bud.core a b s

theorem Minimal.augmentation_or_stem (h : Minimal g r) (d : Subcubic r)
    (he : Expands g) (hc : ∀ j, (univ.filter fun i => g i j).card = 3)
    (hs : Pfaffian g) : BudAugmentation g ∨ ∃ K : Grid r, K.Stem := by
  rcases h.route_or_stem d he hc hs with ⟨M,st,a,b,sa,sb,p,_⟩|s
  · exact .inl ⟨a,b,sa,sb,Bud.extend_route hs st sa sb p⟩
  exact .inr s

section Flatten
variable {M : Model g r}

/-- Sweep a branch past every internal pair on one arm. -/
lemma flatten_at (st : M.Strict) {a : Fin n} (deg : TwoArms r a) (h : r a a) :
    ∃ N : Model g r, N.Strict ∧ N.path a a = [] ∧
      ∀ i, i ≠ a → N.path i i = M.path i i := by
  obtain ⟨l,eq⟩ : ∃ l, M.path a a = l := ⟨_,rfl⟩
  induction l generalizing M with
  | nil => exact ⟨M,st,eq,fun _ _ => rfl⟩
  | cons z l ih =>
    obtain ⟨N,t,_,_,e,f⟩ := move_once st deg h eq
    obtain ⟨D,d,u,v⟩ := ih t e
    exact ⟨D,d,u,fun i ne => (v i ne).trans (f i i ne)⟩

lemma flatten_set (st : M.Strict) (S : Finset (Fin n))
    (h : ∀ i ∈ S, r i i ∧ TwoArms r i) :
    ∃ N : Model g r, N.Strict ∧ ∀ i ∈ S, N.path i i = [] := by
  induction S using Finset.induction_on with
  | empty => exact ⟨M,st,by simp⟩
  | @insert a S ne ih =>
    obtain ⟨N,t,e⟩ := ih fun i m => h i (mem_insert_of_mem m)
    obtain ⟨f,d⟩ := h a (mem_insert_self _ _)
    obtain ⟨D,u,v,w⟩ := flatten_at t d f
    refine ⟨D,u,?_⟩
    intro i m
    rcases mem_insert.mp m with rfl|mi
    · exact v
    exact (w i (by rintro rfl; exact ne mi)).trans (e i mi)
end Flatten

/-- Each edge goes straight to its column or through one spare pair.
The first column encountered is F i j. All indices here are aligned
so the spare pairs are diagonal. -/
structure Layout (r : Fin n → Fin n → Prop) (A : Fin n → Fin m)
    (F : Fin n → Fin n → Fin m) : Prop where
  inj : Function.Injective A
  reach : ∀ i j, r i j → F i j = A j ∨ F i j ∉ Set.range A
  unique : ∀ i j t u, r i j → r t u → F i j = F t u →
    (i = t ∨ F i j ∉ Set.range A) → i = t ∧ j = u

namespace Layout
variable {A : Fin n → Fin m} {F : Fin n → Fin n → Fin m}
  {s : Fin m → Fin m → Prop} {D : Perm (Fin m)}

def trace (r : Fin n → Fin n → Prop) (A : Fin n → Fin m)
    (F : Fin n → Fin n → Fin m) (x y : Fin m) : Prop :=
  (x ∉ Set.range A ∧ y = x) ∨
  (∃ i j, r i j ∧ x = A i ∧ y = F i j) ∨
  (∃ i j, r i j ∧ F i j ∉ Set.range A ∧ x = F i j ∧ y = A j)

lemma spare (l : Layout r A F) {x : Fin m} (o : x ∉ Set.range A) :
    trace r A F x x ∧ TwoArms (trace r A F) x := by
  have alt (y) (h : trace r A F x y) (ne : y ≠ x) :
      ∃ i j, r i j ∧ x = F i j ∧ y = A j := by
    rcases h with ⟨_,e⟩|⟨i,j,_,e,_⟩|⟨i,j,h,_,e,v⟩
    · exact (ne e).elim
    · exact (o ⟨i,e.symm⟩).elim
    exact ⟨i,j,h,e,v⟩
  have same (y z) (h : trace r A F x y) (q : trace r A F x z)
      (v : y ≠ x) (w : z ≠ x) : y = z := by
    obtain ⟨i,j,f,e,rfl⟩ := alt y h v
    obtain ⟨t,u,g,d,rfl⟩ := alt z q w
    exact congrArg A (l.unique i j t u f g (e.symm.trans d) (.inr (e ▸ o))).2
  refine ⟨.inl ⟨o,rfl⟩,?_⟩
  intro j i t h f q v w
  by_cases e : j = x
  · exact same i t f q (e ▸ v) (e ▸ w)
  by_cases d : i = x
  · by_cases b : t = x
    · exact d.trans b.symm
    exact (w (same t j q h b e)).elim
  exact (v (same i j f h d e)).elim

variable {i j : Fin n}
lemma first (h : r i j) : trace r A F (A i) (F i j) :=
  .inr (.inl ⟨i,j,h,rfl,rfl⟩)

lemma last (h : r i j) (o : F i j ∉ Set.range A) : trace r A F (F i j) (A j) :=
  .inr (.inr ⟨i,j,h,o,rfl,rfl⟩)

/-- Suppress all the spare pairs simultaneously. Flattening their
diagonals makes the same permutation work for the smaller model. -/
theorem contract (l : Layout r A F) {M : Model g (trace r A F)} (st : M.Strict) :
    ∃ N : Model g r, N.Strict := by
  obtain ⟨N,t,flat⟩ := flatten_set st (univ.filter fun z => z ∉ Set.range A)
    (fun _ h => l.spare (mem_filter.mp h).2)
  let p := fun i j => N.path (A i) (F i j) ++
    (if F i j ∈ Set.range A then [] else N.e (F i j) :: N.path (F i j) (A j))
  have part (i j) (_h : r i j) (x) (hx : x ∈ p i j) :
      x ∈ N.path (A i) (F i j) ∨
      (F i j ∉ Set.range A ∧ (x = N.e (F i j) ∨ x ∈ N.path (F i j) (A j))) := by
    rcases List.mem_append.mp hx with q|q
    · exact .inl q
    split at q
    · simp at q
    exact .inr ⟨by assumption,List.mem_cons.mp q⟩
  have uniq (i j a b) (h : r i j) (f : r a b) (x) (hx : x ∈ p i j)
      (fx : x ∈ p a b) : i = a ∧ j = b := by
    rcases part i j h x hx with u|⟨o,rfl|u⟩
    · rcases part a b f x fx with v|⟨w,rfl|v⟩
      · obtain ⟨e,d⟩ := t _ _ _ _ (first h) (first f) _ u v
        exact l.unique i j a b h f d (.inl (l.inj e))
      · exact (N.inner _ _ (first h) _ u ⟨_,rfl⟩).elim
      exact (w ⟨_,(t _ _ _ _ (first h) (last f w) _ u v).1⟩).elim
    · rcases part a b f _ fx with v|⟨w,e|v⟩
      · exact (N.inner _ _ (first f) _ v ⟨_,rfl⟩).elim
      · exact l.unique i j a b h f (N.inj e) (.inr o)
      exact (N.inner _ _ (last f w) _ v ⟨_,rfl⟩).elim
    rcases part a b f x fx with v|⟨w,rfl|v⟩
    · exact (o ⟨_,(t _ _ _ _ (first f) (last h o) _ v u).1⟩).elim
    · exact (N.inner _ _ (last h o) _ u ⟨_,rfl⟩).elim
    exact l.unique i j a b h f (t _ _ _ _ (last h o) (last f w) _ u v).1 (.inr o)
  refine ⟨{ e := N.e ∘ A
            inj := N.inj.comp l.inj
            ρ := N.ρ
            path := p
            off := ?_
            chain := ?_
            simple := ?_
            inner := ?_
            separate := fun i j a b h f x u v => .inl (uniq i j a b h f x u v).1 },uniq⟩
  · intro x h
    by_cases e : x ∈ Set.range N.e
    · obtain ⟨z,rfl⟩ := e
      have o : z ∉ Set.range A := by rintro ⟨i,rfl⟩; exact h ⟨i,rfl⟩
      have c := N.chain _ _ (l.spare o).1
      rw [flat z (mem_filter.mpr ⟨mem_univ _,o⟩)] at c
      simpa using c
    exact N.off _ e
  · intro i j h
    have c := N.chain _ _ (first h)
    rcases l.reach i j h with e|o
    · simpa [p,e,Set.mem_range_self] using c
    let R := fun u v => g u (N.ρ v)
    have u : ((N.e (A i) :: N.path (A i) (F i j)) ++ [N.e (F i j)]).IsChain R := c
    have v : ([N.e (F i j)] ++ (N.path (F i j) (A j) ++ [N.e (A j)])).IsChain R :=
      N.chain _ _ (last h o)
    simp only [p,if_neg o]; simpa [R] using u.append_overlap v (by simp)
  · intro i j h
    have d := N.simple _ _ (first h)
    by_cases o : F i j ∈ Set.range A
    · simpa only [p,if_pos o,List.append_nil] using d
    simp only [p,if_neg o,List.nodup_append,List.nodup_cons]
    refine ⟨d,⟨fun h' => N.inner _ _ (last h o) _ h' ⟨_,rfl⟩,
      N.simple _ _ (last h o)⟩,?_⟩
    intro x hx y hy e
    subst y
    rcases List.mem_cons.mp hy with rfl|hy
    · exact N.inner _ _ (first h) _ hx ⟨_,rfl⟩
    exact o ⟨_,(t _ _ _ _ (first h) (last h o) _ hx hy).1⟩
  · rintro i j h x hx ⟨u,rfl⟩
    rcases part i j h _ hx with v|⟨o,e|v⟩
    · exact N.inner _ _ (first h) _ v ⟨A u,rfl⟩
    · exact o ⟨u,N.inj e⟩
    exact N.inner _ _ (last h o) _ v ⟨A u,rfl⟩

/-- The row labels already encode the branch injection. D chooses
the corresponding column for each row, including every spare pair. -/
theorem realize (l : Layout r A F) (inc : ∀ x y, trace r A F x y → s x (D y))
    (h : ∃ N : Model g s, N.Strict) : ∃ N : Model g r, N.Strict := by
  obtain ⟨N,t⟩ := h
  obtain ⟨M,u⟩ := relabel_model t (Equiv.refl _) D inc
  exact l.contract u

end Layout

namespace Layout

def liftMap (A : Fin n → Fin m) : Fin (n+1) → Fin (m+1) :=
  Fin.cases (motive := fun _ => Fin (m+1)) 0 (fun i => (A i).succ)

@[simp] lemma lift_zero (A : Fin n → Fin m) : liftMap A 0 = 0 := rfl

@[simp] lemma lift_succ (A : Fin n → Fin m) (i : Fin n) :
    liftMap A i.succ = (A i).succ := rfl

lemma lift_inj {A : Fin n → Fin m} (h : Function.Injective A) :
    Function.Injective (liftMap A) := by
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [h.eq_iff, Ne.symm (Fin.succ_ne_zero _)]

def liftPerm (D : Perm (Fin m)) : Perm (Fin (m+1)) where
  toFun := liftMap D
  invFun := liftMap D.symm
  left_inv := by intro i; cases i using Fin.cases <;> simp
  right_inv := by intro i; cases i using Fin.cases <;> simp

@[simp] lemma perm_zero (D : Perm (Fin m)) : liftPerm D 0 = 0 := rfl
@[simp] lemma perm_succ (D : Perm (Fin m)) (i : Fin m) :
    liftPerm D i.succ = (D i).succ := rfl

lemma spare_succ {A : Fin n → Fin m} {x : Fin m} :
    x.succ ∉ Set.range (liftMap A) ↔ x ∉ Set.range A := by
  constructor
  · rintro h ⟨i,rfl⟩
    exact h ⟨i.succ,rfl⟩
  rintro h ⟨i,e⟩
  cases i using Fin.cases with
  | zero => exact Fin.succ_ne_zero _ e.symm
  | succ i => exact h ⟨i,Fin.succ_inj.mp e⟩

end Layout

/-- Map each eligible incidence of the larger graph to the first
edge of a path. The departure row may also have a spare pair in
front of it, which the next new edge must traverse. -/
structure Transfer (r P : Fin n → Fin n → Prop) (a b : Fin n)
    (s Q : Fin m → Fin m → Prop) (x y : Fin m)
    (A : Fin n → Fin m) (D : Perm (Fin m)) (F : Fin n → Fin n → Fin m)
    : Prop extends Layout r A F where
  diag : ∀ z, z ∉ Set.range A → s z (D z)
  front : ∀ i j, r i j → s (A i) (D (F i j))
  back : ∀ i j, r i j → F i j ∉ Set.range A → s (F i j) (D (A j))
  start : x = A a ∨ (x ∉ Set.range A ∧ s (A a) (D x) ∧ ∀ i j, r i j → F i j ≠ x)
  dest : y = D (A b)
  fresh : ∀ i j, P i j → i ≠ a
  terminal : ∀ i, P i b → F i b = A b
  active : ∀ u v, s u v → Q u v → ∃ i j, r i j ∧ P i j ∧ u = A i ∧ v = D (F i j)

namespace Transfer
open Layout
variable {P : Fin n → Fin n → Prop} {a b i j : Fin n}
  {s Q : Fin m → Fin m → Prop} {x y : Fin m}
  {A : Fin n → Fin m} {D : Perm (Fin m)} {F : Fin n → Fin n → Fin m}
  (T : Transfer r P a b s Q x y A D F)
include T

lemma model (h : ∃ N : Model g s, N.Strict) : ∃ N : Model g r, N.Strict := by
  refine T.toLayout.realize (D := D) ?_ h
  rintro _ _ (⟨w,rfl⟩|⟨i,j,f,rfl,rfl⟩|⟨i,j,f,o,rfl,rfl⟩)
  · exact T.diag _ w
  · exact T.front i j f
  exact T.back i j f o

lemma finish (h : ∃ N : Model g (addEdge s x y), N.Strict) :
    ∃ N : Model g (addEdge r a b), N.Strict := by
  by_cases gap : r a b
  · obtain ⟨N,t⟩ := h
    obtain ⟨L,u⟩ := T.model (relabel_model t (Equiv.refl _) (Equiv.refl _)
      (fun _ _ q => Or.inl q))
    refine relabel_model u (Equiv.refl _) (Equiv.refl _) ?_
    rintro i j (q|⟨rfl,rfl⟩)
    · exact q
    exact gap
  let z := if x = A a then A b else x
  let H := fun i j => if i = a ∧ j = b then z else F i j
  have old (i j) (q : r i j) : H i j = F i j := by
    exact if_neg (by rintro ⟨rfl,rfl⟩; exact gap q)
  have new : H a b = z := if_pos ⟨rfl,rfl⟩
  have either : (x = A a ∧ z = A b) ∨ (z = x ∧ x ∉ Set.range A ∧
      s (A a) (D x) ∧ ∀ i j, r i j → F i j ≠ x) := by
    rcases T.start with e|⟨o,u,v⟩
    · exact .inl ⟨e,if_pos e⟩
    exact .inr ⟨if_neg (fun e => o ⟨a,e.symm⟩),o,u,v⟩
  have sep (i j) (q : r i j) (e : H i j = H a b) (u : i = a ∨ H i j ∉ Set.range A) :
      False := by
    rw [old i j q,new] at e
    rcases either with ⟨_,v⟩|⟨v,_,_,d⟩
    · have eq := e.trans v
      have m : F i j ∈ Set.range A := ⟨b,eq.symm⟩
      have ij := T.inj (((T.reach i j q).resolve_right (not_not.mpr m)).symm.trans eq)
      rw [old i j q] at u
      exact gap ((u.resolve_right (not_not.mpr m)) ▸ ij ▸ q)
    exact d i j q (e.trans v)
  have l : Layout (addEdge r a b) A H := by
    refine ⟨T.inj,?_,?_⟩
    · rintro i j (q|⟨rfl,rfl⟩)
      · rw [old i j q]; exact T.reach i j q
      rw [new]
      exact either.elim (fun e => .inl e.2) (fun v => .inr (v.1.symm ▸ v.2.1))
    rintro i j t u (q|⟨rfl,rfl⟩) (f|⟨rfl,rfl⟩) e w
    · rw [old i j q,old t u f] at e
      rw [old i j q] at w
      exact T.unique i j t u q f e w
    · exact (sep _ _ q e w).elim
    · exact (sep _ _ f e.symm (w.imp Eq.symm (by rw [e]; exact id))).elim
    exact ⟨rfl,rfl⟩
  refine l.realize (D := D) ?_ h
  rintro _ _ (⟨o,rfl⟩|⟨i,j,f,rfl,rfl⟩|⟨i,j,f,o,rfl,rfl⟩)
  · exact .inl (T.diag _ o)
  · rcases f with q|⟨rfl,rfl⟩
    · rw [old i j q]; exact .inl (T.front i j q)
    rw [new]
    rcases either with ⟨e,v⟩|⟨v,_,d,_⟩
    · rw [v]; exact .inr ⟨e.symm,T.dest.symm⟩
    rw [v]; exact .inl d
  rcases f with q|⟨rfl,rfl⟩
  · rw [old i j q] at o ⊢; exact .inl (T.back i j q o)
  rw [new] at o ⊢
  rcases either with ⟨_,v⟩|⟨v,_,_,_⟩
  · exact (o ⟨_,v.symm⟩).elim
  exact .inr ⟨v,T.dest.symm⟩

/-- The next split moves a previously inserted spare pair to
the second half of the old edge. A pending spare pair moves to
the new edge from a. -/
def next (F : Fin n → Fin n → Fin m) (i j a : Fin n) (w : Fin (m+1)) :
    Fin (n+1) → Fin (n+1) → Fin (m+1) :=
  Fin.cases (motive := fun _ => Fin (n+1) → Fin (m+1))
    (Fin.cases (motive := fun _ => Fin (m+1)) 0 (fun _ => (F i j).succ))
    (fun t => Fin.cases (motive := fun _ => Fin (m+1))
      (if t = a then w else 0) (fun u => (F t u).succ))

lemma step_layout (h : r i j) (ia : i ≠ a) {w : Fin (m+1)}
    (pend : w = 0 ∨ (w ∉ Set.range (liftMap A) ∧
      ∀ t u, r t u → (F t u).succ ≠ w)) :
    Layout (attach r a i j) (liftMap A) (next F i j a w) := by
  have reach (t u) (f : r t u) :
      (F t u).succ = (A u).succ ∨ (F t u).succ ∉ Set.range (liftMap A) :=
    (T.reach t u f).imp (congrArg Fin.succ) spare_succ.mpr
  have diff (t u) (f : r t u) : (F t u).succ ≠ w := by
    rcases pend with rfl|⟨_,v⟩
    · exact Fin.succ_ne_zero _
    exact v t u f
  refine ⟨lift_inj T.inj,?_,?_⟩
  · intro t u f
    rcases attach_cases f with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨c,d,rfl,rfl,q,_⟩
    · exact .inl rfl
    · exact reach i j h
    · exact .inl (if_neg ia)
    · simp only [next,Fin.cases_succ,Fin.cases_zero,if_true,lift_zero]
      exact pend.imp_right And.left
    exact reach c d q
  have both (t u) (f : r t u) (d : ¬ (t = i ∧ u = j)) (e : F t u = F i j)
      (o : F t u ∉ Set.range A) : False :=
    d (T.unique t u i j f h e (.inr o))
  have wz : w = 0 → w ∈ Set.range (liftMap A) := fun e => ⟨0,e.symm⟩
  intro t u c d f q
  rcases attach_cases f with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨p,l,rfl,rfl,v,b⟩ <;>
    rcases attach_cases q with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨z,o,rfl,rfl,k,c⟩ <;>
    simp only [next,Fin.cases_zero,Fin.cases_succ,if_neg ia,if_true,
      Fin.succ_inj,Fin.succ_ne_zero,Ne.symm (Fin.succ_ne_zero _),false_or,
      true_or,false_and,and_false,and_true,imp_self,
      false_implies,spare_succ]
  · exact fun _ d => d ⟨0,rfl⟩
  · exact fun _ d => d ⟨0,rfl⟩
  · exact fun e _ => diff i j h e
  · exact fun e d => both z o k c e.symm (e ▸ d)
  · exact fun _ d => d ⟨0,rfl⟩
  · exact fun _ u => u.resolve_right (fun d => d ⟨0,rfl⟩)
  · exact fun e d => d (wz e)
  · exact fun e _ => diff i j h e.symm
  · exact fun e u => u.resolve_right (fun d => d (wz e))
  · exact fun e _ => diff z o k e.symm
  · exact both p l v b
  · exact fun e _ => diff p l v e
  exact T.unique p l z o v k

theorem advance (h : r i j) (p : P i j) :
    ∃ H, Transfer (attach r a i j) (remaining P i) 0 b.succ
      (attach s x (A i) (D (F i j))) (remaining Q (A i)) 0 y.succ
      (liftMap A) (liftPerm D) H := by
  have ia := T.fresh i j p
  let w : Fin (m+1) := if x = A a then 0 else x.succ
  have pending : (w = 0 ∧ x = A a) ∨ (w = x.succ ∧ x ∉ Set.range A ∧
      s (A a) (D x) ∧ ∀ t u, r t u → F t u ≠ x) := by
    rcases T.start with e|⟨o,u,v⟩
    · exact .inl ⟨if_pos e,e⟩
    exact .inr ⟨if_neg (fun e => o ⟨_,e.symm⟩),o,u,v⟩
  have l : Layout (attach r a i j) (liftMap A) (next F i j a w) := by
    apply T.step_layout h ia
    rcases pending with ⟨e,_⟩|⟨e,o,_,v⟩
    · exact .inl e
    rw [e]
    exact .inr ⟨spare_succ.mpr o,fun t u f eq => v t u f (Fin.succ_inj.mp eq)⟩
  have keep (z) (o : z ∉ Set.range A) (v) (f : s z v) :
      attach s x (A i) (D (F i j)) z.succ v.succ :=
    ⟨f,fun e => o ⟨i,e.1.symm⟩⟩
  refine ⟨_,l,?_,?_,?_,.inl rfl,congrArg Fin.succ T.dest,?_,?_,?_⟩
  · intro z o
    cases z using Fin.cases with
    | zero => exact (o ⟨0,rfl⟩).elim
    | succ z => exact keep z (spare_succ.mp o) _ (T.diag z (spare_succ.mp o))
  · intro t u q
    rcases attach_cases q with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨c,d,rfl,rfl,f,v⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · simp only [lift_succ,next,Fin.cases_succ,Fin.cases_zero,if_neg ia,perm_zero]
      exact Or.inl rfl
    · simp only [lift_succ,next,Fin.cases_succ,Fin.cases_zero,if_true]
      rcases pending with ⟨e,u⟩|⟨e,_,u,_⟩
      · rw [e]; exact Or.inr u.symm
      rw [e]; exact ⟨u,fun q => ia (T.inj q.1).symm⟩
    refine ⟨T.front c d f,?_⟩
    rintro ⟨eq,e⟩
    exact v (T.unique c d i j f h (D.injective e) (.inl (T.inj eq)))
  · intro t u q o
    rcases attach_cases q with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨c,d,rfl,rfl,f,_⟩
    · exact (o ⟨0,rfl⟩).elim
    · exact keep _ (spare_succ.mp o) _ (T.back i j h (spare_succ.mp o))
    · exact (o ⟨0,(if_neg ia).symm⟩).elim
    · simp only [next,Fin.cases_succ,Fin.cases_zero,if_true,lift_zero,perm_zero] at o ⊢
      rcases pending with ⟨e,_⟩|⟨e,_⟩
      · exact (o ⟨0,e.symm⟩).elim
      rw [e]; exact Or.inr rfl
    exact keep _ (spare_succ.mp o) _ (T.back c d f (spare_succ.mp o))
  · intro t u q
    cases t using Fin.cases with
    | zero => exact False.elim q
    | succ t => exact Fin.succ_ne_zero _
  · intro t q
    cases t using Fin.cases with
    | zero => exact False.elim q
    | succ t => exact congrArg Fin.succ (T.terminal t q)
  intro t u f v
  cases t using Fin.cases with
  | zero => exact False.elim v
  | succ t =>
    cases u using Fin.cases with
    | zero =>
      change t = A i at v
      subst t
      refine ⟨i.succ,0,Or.inl rfl,rfl,rfl,?_⟩
      simp only [next,Fin.cases_succ,Fin.cases_zero,if_neg ia,perm_zero]
    | succ u =>
      change s t u ∧ ¬ (t = A i ∧ u = D (F i j)) at f
      obtain ⟨c,d,q,w,e,v'⟩ := T.active t u f.1 v
      subst t u
      refine ⟨c.succ,d.succ,⟨q,?_⟩,w,rfl,rfl⟩
      rintro ⟨rfl,rfl⟩
      exact f.2 ⟨rfl,rfl⟩

end Transfer

/-- Transfer an arbitrary continuation along a collection of
shortcuts. The length counts just the remaining new pairs. -/
theorem pull_augmentation {s Q : Fin m → Fin m → Prop} {x y : Fin m} {d : ℕ}
    (aug : Augmented g s Q x y d) {P : Fin n → Fin n → Prop} {a b : Fin n}
    {A : Fin n → Fin m} {D : Perm (Fin m)} {F : Fin n → Fin n → Fin m}
    (T : Transfer r P a b s Q x y A D F) : Augmented g r P a b d := by
  induction aug generalizing n with
  | finish h => exact .finish (T.finish h)
  | land h p model =>
    obtain ⟨i,j,f,q,rfl,e⟩ := T.active _ _ h p
    have v := D.injective (e.symm.trans T.dest)
    have jb := T.inj (((T.reach i j f).resolve_right
      (fun o => o ⟨b,v.symm⟩)).symm.trans v)
    subst j
    obtain ⟨H,U⟩ := T.advance f q
    rw [e] at model
    exact .land f q (U.model model)
  | step h p away model _ ih =>
    obtain ⟨i,j,f,q,rfl,rfl⟩ := T.active _ _ h p
    obtain ⟨H,U⟩ := T.advance f q
    refine .step f q ?_ (U.model model) (ih U)
    rintro rfl
    exact away ((congrArg D (T.terminal i q)).trans T.dest.symm)

/-- Rule R1 of RST 4.7. Two successive splits on the same active
edge can be bypassed, whatever the subsequent choices. The second
new pair supplies the pending departure of the shorter route. -/
theorem skip_repeat_at {P : Fin n → Fin n → Prop} {a b i j : Fin n} {d : ℕ}
    (jb : j ≠ b) (fresh : ∀ t u, P t u → t ≠ a)
    (h : r i j) (p : P i j)
    (tail : Augmented g (attach (attach r a i j) 0 i.succ 0)
      (remaining (remaining P i) i.succ) 0 b.succ.succ d) :
    Augmented g r P a b d := by
  let A := fun u : Fin n => u.succ.succ
  let one : Fin (n+2) := (0 : Fin (n+1)).succ
  let D := swap 0 one
  let F := fun t u => if t = i ∧ u = j then one else A u
  have inj : Function.Injective A := fun _ _ e => Fin.succ_inj.mp (Fin.succ_inj.mp e)
  have zo : (0 : Fin (n+2)) ∉ Set.range A := by rintro ⟨_,e⟩; exact Fin.succ_ne_zero _ e
  have oo : one ∉ Set.range A := by
    rintro ⟨_,e⟩
    exact Fin.succ_ne_zero _ (Fin.succ_inj.mp e)
  have fix (u) : D (A u) = A u :=
    swap_apply_of_ne_of_ne (fun e => zo ⟨_,e⟩) (fun e => oo ⟨_,e⟩)
  have dz : D 0 = one := swap_apply_left _ _
  have do' : D one = 0 := swap_apply_right _ _
  have hit : F i j = one := if_pos ⟨rfl,rfl⟩
  have l : Layout r A F := by
    refine ⟨inj,?_,?_⟩
    · intro t u _
      unfold F
      split
      · exact .inr oo
      exact .inl rfl
    intro t u c v _ _ e q
    unfold F at e q
    split at e
    · next w =>
        split at e
        · next z => exact ⟨w.1.trans z.1.symm,w.2.trans z.2.symm⟩
        exact (oo ⟨_,e.symm⟩).elim
    next w =>
      split at e
      · exact (oo ⟨_,e⟩).elim
      rw [if_neg w] at q
      exact ⟨q.resolve_right (fun o => o ⟨_,rfl⟩),inj e⟩
  refine pull_augmentation tail (A := A) (D := D) (F := F)
    ⟨l,?_,?_,?_,?_,(fix b).symm,fresh,?_,?_⟩
  · intro z o
    cases z using Fin.cases with
    | zero => rw [dz]; exact Or.inr rfl
    | succ z =>
      cases z using Fin.cases with
      | zero => rw [show (0 : Fin (n+1)).succ = one from rfl,do']; exact Or.inr rfl
      | succ z => exact (o ⟨z,rfl⟩).elim
  · intro t u f
    by_cases w : t = i ∧ u = j
    · obtain ⟨rfl,rfl⟩ := w
      rw [hit,do']
      exact Or.inl rfl
    rw [show F t u = A u from if_neg w,fix]
    exact ⟨⟨f,w⟩,fun e => Fin.succ_ne_zero _ e.2⟩
  · intro t u _ o
    have e : t = i ∧ u = j := by
      by_contra q
      exact o ⟨u,(if_neg q).symm⟩
    obtain ⟨rfl,rfl⟩ := e
    rw [hit,fix]
    exact ⟨Or.inr rfl,fun e => Fin.succ_ne_zero _ e.2⟩
  · refine .inr ⟨zo,?_,?_⟩
    · rw [dz]
      exact ⟨Or.inr rfl,fun e => (fresh i j p) (Fin.succ_inj.mp e.1).symm⟩
    intro t u _
    unfold F
    split <;> exact Fin.succ_ne_zero _
  · exact fun _ _ => if_neg (fun e => jb e.2.symm)
  intro z v f q
  cases z using Fin.cases with
  | zero => exact False.elim q
  | succ z =>
    cases v using Fin.cases with
    | zero =>
      change z = i.succ at q
      subst z
      exact ⟨i,j,h,p,rfl,by rw [hit,do']⟩
    | succ v =>
      change attach r a i j z v ∧ ¬ (z = i.succ ∧ v = 0) at f
      cases z using Fin.cases with
      | zero => exact False.elim q
      | succ t =>
        cases v using Fin.cases with
        | zero => exact (f.2 ⟨congrArg Fin.succ (show t = i from q),rfl⟩).elim
        | succ u =>
          change (r t u ∧ ¬ (t = i ∧ u = j)) ∧ _ at f
          exact ⟨t,u,f.1.1,q,rfl,by rw [show F t u = A u from if_neg f.1.2,fix]⟩

theorem skip_repeat {P : Fin n → Fin n → Prop} {a b i j : Fin n} {d : ℕ}
    (_gap : ¬ r a b) (fresh : ∀ t u, P t u → t ≠ a ∧ u ≠ b)
    (h : r i j) (p : P i j)
    (tail : Augmented g (attach (attach r a i j) 0 i.succ 0)
      (remaining (remaining P i) i.succ) 0 b.succ.succ d) :
    Augmented g r P a b d :=
  skip_repeat_at (fresh i j p).2 (fun t u q => (fresh t u q).1) h p tail

namespace Bud
instance (i j : Fin 5) : Decidable (core i j) := by unfold core; infer_instance

instance decidableAttach {s : Fin n → Fin n → Prop} [DecidableRel s]
    (a i j : Fin n) (t u : Fin (n+1)) : Decidable (attach s a i j t u) := by
  cases t using Fin.cases <;> cases u using Fin.cases <;>
    dsimp only [attach,Fin.cases_zero,Fin.cases_succ] <;> infer_instance

instance decidableRemaining {s : Fin n → Fin n → Prop} [DecidableRel s]
    (i : Fin n) (t u : Fin (n+1)) : Decidable (remaining s i t u) := by
  cases t using Fin.cases <;> cases u using Fin.cases <;>
    dsimp only [remaining,Fin.cases_zero,Fin.cases_succ] <;> infer_instance

instance decidableAdd {s : Fin n → Fin n → Prop} [DecidableRel s]
    (i j t u : Fin n) : Decidable (addEdge s i j t u) := by
  unfold addEdge
  infer_instance

/-- RST 4.9, rule R4. The hub split leaves a copy of Bud
with the departure moved to the other spoke. -/
def hubRow (i : Fin 5) : Fin 6 := if i = 4 then 0 else i.succ
def hubFirst (i j : Fin 5) : Fin 6 := if i = 4 ∧ j = 2 then 5 else hubRow j
def hubPerm : Perm (Fin 6) := swap 1 5 * swap 0 1

theorem skip_hub {b : Fin 5} (sb : spoke b) {d : ℕ}
    (tail : Augmented g (attach budGraph 3 0 0) (remaining core 0) 0 b.succ d) :
    Augmented g budGraph core 4 b d := by
  refine pull_augmentation tail (A := hubRow) (D := hubPerm) (F := hubFirst)
    ⟨⟨?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals rcases sb with rfl|rfl <;> (try simp only [Set.mem_range,Function.Injective]) <;> decide

def turnRow (w i : Fin 5) : Fin 7 := if i = w then 0 else i.succ.succ

def turnFirst (w j t u : Fin 5) : Fin 7 :=
  if t = w ∧ u = 0 then w.succ.succ else
  if t = 1 ∧ u = j then 1 else turnRow w u

def turnPerm (w j : Fin 5) : Perm (Fin 7) :=
  swap w.succ.succ j.succ.succ * swap 0 j.succ.succ

/-- The two rim edges in the same column, after normalization.
The new starting spoke is the one incident to that column. -/
theorem skip_column {b j : Fin 5} (sb : spoke b) (rj : rim j) {d : ℕ}
    (tail : Augmented g (attach (attach budGraph 3 1 j) 0 (Fin.succ 2) j.succ)
      (remaining (remaining core 1) (Fin.succ 2)) 0 b.succ.succ d) :
    Augmented g budGraph core (j+2) b d := by
  refine pull_augmentation tail (A := turnRow (j+2)) (D := turnPerm (j+2) j)
    (F := turnFirst (j+2) j) ⟨⟨?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals rcases rj with rfl|rfl <;> rcases sb with rfl|rfl <;>
    (try simp only [Set.mem_range,Function.Injective]) <;> decide

def permute (a i : Fin 5) : Perm (Fin 5) := swap 3 a * swap 1 i

def changeLabels (a i : Fin 5) : Perm (Fin 5) :=
  permute (i+2) (a-2) * (permute a i)⁻¹

/-- Fix the departure spoke at 3 and let the first noncentral
split start on row 1. Swapping rim rows exchanges spoke columns. -/
lemma symmetry_transfer {a b i : Fin 5} (sa : spoke a) (_sb : spoke b) (ri : rim i) :
    Transfer budGraph core 3 ((permute (i+2) (a-2)).symm b)
      budGraph core a b (permute a i) (changeLabels a i)
      (fun _ j => permute a i j) := by
  have same : ∀ t u, (budGraph t u ↔ budGraph (permute a i t) (permute (i+2) (a-2) u)) ∧
      (core t u ↔ core (permute a i t) (permute (i+2) (a-2) u)) := by
    rcases sa with rfl|rfl <;> rcases ri with rfl|rfl <;> decide
  refine ⟨⟨(permute a i).injective,fun _ _ _ => .inl rfl,?_⟩,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t u c d _ _ e w
    exact ⟨w.resolve_right (fun o => o ⟨_,rfl⟩),(permute a i).injective e⟩
  · exact fun z o => (o ((permute a i).surjective z)).elim
  · intro t u h
    simpa [changeLabels] using (same t u).1.mp h
  · exact fun t u _ o => (o ⟨u,rfl⟩).elim
  · exact .inl ((by decide : ∀ a i, spoke a → rim i → a = permute a i 3) a i sa ri)
  · simp [changeLabels]
  · exact (by decide : ∀ t u, core t u → t ≠ 3)
  · exact fun _ _ => rfl
  intro u v f p
  obtain ⟨t,rfl⟩ := (permute a i).surjective u
  obtain ⟨w,rfl⟩ := (permute (i+2) (a-2)).surjective v
  exact ⟨t,w,(same t w).1.mpr f,(same t w).2.mpr p,rfl,by simp [changeLabels]⟩

def Tail (g : Fin k → Fin k → Prop) (b i j : Fin 5) (d : ℕ) :=
  (∃ N : Model g (attach budGraph 3 i j), N.Strict) ∧
    Augmented g (attach budGraph 3 i j) (remaining core i) 0 b.succ d

lemma normalize {a b i t u : Fin 5} {d : ℕ}
    (sa : spoke a) (sb : spoke b) (ri : rim i) (f : budGraph t u) (p : core t u)
    (model : ∃ N : Model g (attach budGraph a (permute a i t) (permute (i+2) (a-2) u)), N.Strict)
    (tail : Augmented g (attach budGraph a (permute a i t) (permute (i+2) (a-2) u))
      (remaining core (permute a i t)) 0 b.succ d) :
    ∃ c, spoke c ∧ Tail g c t u d := by
  have T := symmetry_transfer sa sb ri
  obtain ⟨H,U⟩ := T.advance f p
  simp [changeLabels] at U
  exact ⟨_,(by decide : ∀ a i b, spoke a → rim i → spoke b →
    spoke ((permute (i+2) (a-2)).symm b)) a i b sa ri sb,U.model model,
    pull_augmentation tail U⟩

/-- Minimal among all spoke pairs, so shortcuts may change either
endpoint. Includes length zero to simplify comparisons. -/
def IsShortest (g : Fin k → Fin k → Prop) (d : ℕ) :=
  ∀ a b, spoke a → spoke b → ∀ e, Augmented g budGraph core a b e → d ≤ e

theorem normalized {d : ℕ} (min : IsShortest g (d+1)) {a b : Fin 5}
    (sa : spoke a) (sb : spoke b) (aug : Augmented g budGraph core a b (d+1)) :
    ∃ b j, spoke b ∧ rim j ∧ Tail g b 1 j d := by
  cases aug with
  | land _ p => exact (core_away_col sb _ p).elim
  | @step _ _ _ _ _ i j _ _ p _ model tail =>
    rcases p with ⟨rfl,rfl⟩|⟨ri,rj⟩
    · have u : permute a 1 0 = 0 := (by decide : ∀ a, spoke a → permute a 1 0 = 0) a sa
      have v : permute (1+2) (a-2) 0 = 0 :=
        (by decide : ∀ a, spoke a → permute (1+2) (a-2) 0 = 0) a sa
      obtain ⟨c,sc,_,h⟩ := normalize (t := 0) (u := 0) sa sb (by decide : rim 1)
        (by decide) (by decide) (by rw [u,v]; exact model) (d := d) (by rw [u,v]; exact tail)
      exact (Nat.not_succ_le_self _ (min 4 c (by decide) sc d (skip_hub sc h))).elim
    let l := (permute (i+2) (a-2)).symm j
    have rl : rim l := (by decide : ∀ a i j, spoke a → rim i → rim j →
      rim ((permute (i+2) (a-2)).symm j)) a i j sa ri rj
    have u : permute a i 1 = i := (by decide : ∀ a i, spoke a → rim i →
      permute a i 1 = i) a i sa ri
    have v : permute (i+2) (a-2) l = j := Equiv.apply_symm_apply _ _
    obtain ⟨c,sc,h⟩ := normalize (t := 1) (u := l) sa sb ri
      ((by decide : ∀ j, rim j → budGraph 1 j) l rl) (.inr ⟨by decide,rl⟩)
      (by rw [u,v]; exact model) (d := d) (by rw [u,v]; exact tail)
    exact ⟨c,l,sc,rl,h⟩

/-- The second split, if any, must use a different original column.
Repeating exactly the first edge and using its partner are the two
ways to violate this restriction. -/
theorem second {b j : Fin 5} {d : ℕ} (sb : spoke b) (rj : rim j)
    (min : IsShortest g (d+1)) (t : Tail g b 1 j d) :
    (d = 0 ∧ ∃ N : Model g (addEdge (attach budGraph 3 1 j) 0 b.succ), N.Strict) ∨
    ∃ e, d = e+1 ∧ ∃ i u, core i u ∧ u ≠ j ∧
      (∃ N : Model g (attach (attach budGraph 3 1 j) 0 i.succ u.succ), N.Strict) ∧
      Augmented g (attach (attach budGraph 3 1 j) 0 i.succ u.succ)
        (remaining (remaining core 1) i.succ) 0 b.succ.succ e := by
  cases t.2 with
  | finish h => exact .inl ⟨rfl,h⟩
  | @land _ _ _ _ _ i _ p =>
    cases i using Fin.cases with
    | zero => exact False.elim p
    | succ i => exact (core_away_col sb i p).elim
  | @step _ _ _ _ _ i u e f p _ model tail =>
    cases i using Fin.cases with
    | zero => exact False.elim p
    | succ i =>
      cases u using Fin.cases with
      | zero =>
        change i = 1 at p
        subst i
        have q := skip_repeat (r := budGraph) (a := 3) (i := 1) (j := j)
          (b := b) (P := core) ((by decide : ∀ b, spoke b → ¬ budGraph 3 b) b sb)
          ((by decide : ∀ b, spoke b → ∀ i j, core i j → i ≠ 3 ∧ j ≠ b) b sb)
          ((by decide : ∀ j, rim j → budGraph 1 j) j rj) (.inr ⟨by decide,rj⟩) tail
        have := min 3 b (by decide) sb e q
        omega
      | succ u =>
        change core i u at p
        by_cases eq : u = j
        · subst u
          change budGraph i j ∧ ¬ (i = 1 ∧ j = j) at f
          have eq : i = 2 := (by decide : ∀ i j, core i j → rim j →
            ¬ (i = 1 ∧ j = j) → i = 2) i j p rj f.2
          subst i
          have := min _ b ((by decide : ∀ j, rim j → spoke (j+2)) j rj) sb e
            (skip_column sb rj tail)
          omega
        exact .inr ⟨e,rfl,i,u,p,eq,model,tail⟩

end Bud

def ShortBud (g : Fin k → Fin k → Prop) :=
  ∃ b j d, Bud.spoke b ∧ Bud.rim j ∧ d + 6 ≤ k ∧
    Bud.IsShortest g (d+1) ∧ Bud.Tail g b 1 j d

theorem BudAugmentation.shortest (aug : BudAugmentation g) (hs : Pfaffian g) :
    ShortBud g := by
  obtain ⟨a,b,sa,sb,d,_,size,t⟩ := aug
  have h : ∃ s, ∃ a b, Bud.spoke a ∧ Bud.spoke b ∧ Augmented g budGraph Bud.core a b s :=
    ⟨d,a,b,sa,sb,t⟩
  obtain ⟨u,v,su,sv,l⟩ := Nat.find_spec h
  have min : Bud.IsShortest g (Nat.find h) :=
    fun i j f p e q => Nat.find_min' h ⟨i,j,f,p,q⟩
  have le := min a b sa sb d t
  generalize eq : Nat.find h = e at min l le
  cases e with
  | zero =>
    cases l with
    | finish m => exact (Bud.no_finish hs su sv m).elim
  | succ e =>
    obtain ⟨c,j,sc,rj,w⟩ := Bud.normalized min su sv l
    exact ⟨c,j,e,sc,rj,by omega,min,w⟩

theorem Minimal.short_or_stem (h : Minimal g r) (d : Subcubic r)
    (he : Expands g) (hc : ∀ j, (univ.filter fun i => g i j).card = 3)
    (hs : Pfaffian g) : ShortBud g ∨ ∃ K : Grid r, K.Stem :=
  (h.augmentation_or_stem d he hc hs).imp_left fun q => q.shortest hs

namespace Bud

/- In the certificates below each two-digit group names an original
row and column in Bud, in the order split. The suffix end3 or end4
marks the final spoke. New pairs themselves are numbered from zero,
most recent first. Each obstruction gives two triples with identical
row multisets and opposite products of signs. -/
lemma bad11_00 (hs : Pfaffian g)
    (h : ∃ N : Model g (attach (attach budGraph 3 1 1) 0 1 1), N.Strict) : False := by
  obtain ⟨N,_⟩ := h
  obtain ⟨w,s,sign⟩ := N.signing hs
  let a : Perm (Fin 7) := swap 2 6 * swap 3 5 * swap 4 5 * swap 5 6
  let b : Perm (Fin 7) := swap 1 3 * swap 2 5 * swap 3 4 * swap 4 6 * swap 5 6
  let c : Perm (Fin 7) := swap 0 2 * swap 1 2 * swap 2 5 * swap 3 5 * swap 4 6
  let d : Perm (Fin 7) := swap 2 5 * swap 3 4 * swap 4 6 * swap 5 6
  let e : Perm (Fin 7) := swap 1 3 * swap 2 5 * swap 4 6
  let f : Perm (Fin 7) := swap 0 2 * swap 1 2 * swap 2 6 * swap 3 5 * swap 4 5 * swap 5 6
  refine triple_obstruction (w := w) sign a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma bad11_12 (hs : Pfaffian g)
    (h : ∃ N : Model g (attach (attach budGraph 3 1 1) 0 2 3), N.Strict) : False := by
  obtain ⟨N,_⟩ := h
  obtain ⟨w,s,sign⟩ := N.signing hs
  let a : Perm (Fin 7) := swap 2 6 * swap 3 5 * swap 4 5 * swap 5 6
  let b : Perm (Fin 7) := swap 1 3 * swap 3 5 * swap 4 6
  let c : Perm (Fin 7) := swap 0 4 * swap 1 4 * swap 2 5 * swap 3 4 * swap 4 6 * swap 5 6
  let d : Perm (Fin 7) := swap 3 5 * swap 4 6
  let e : Perm (Fin 7) := swap 1 3 * swap 2 5 * swap 4 6
  let f : Perm (Fin 7) := swap 0 4 * swap 1 4 * swap 2 6 * swap 3 5 * swap 4 5
  refine triple_obstruction (w := w) sign a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma bad11_22 (hs : Pfaffian g)
    (h : ∃ N : Model g (attach (attach budGraph 3 1 1) 0 3 3), N.Strict) : False := by
  obtain ⟨N,_⟩ := h
  obtain ⟨w,s,sign⟩ := N.signing hs
  let a : Perm (Fin 7) := swap 2 6 * swap 3 5 * swap 4 5 * swap 5 6
  let b : Perm (Fin 7) := swap 1 3 * swap 3 5 * swap 4 6
  let c : Perm (Fin 7) := swap 0 4 * swap 1 4 * swap 2 5 * swap 3 4 * swap 4 6 * swap 5 6
  let d : Perm (Fin 7) := swap 3 5 * swap 4 6
  let e : Perm (Fin 7) := swap 1 3 * swap 2 5 * swap 4 6
  let f : Perm (Fin 7) := swap 0 4 * swap 1 4 * swap 2 6 * swap 3 5 * swap 4 5
  refine triple_obstruction (w := w) sign a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma bad12end4 (hs : Pfaffian g)
    (h : ∃ N : Model g (addEdge (attach budGraph 3 1 2) 0 5), N.Strict) : False := by
  obtain ⟨N,_⟩ := h
  obtain ⟨w,s,sign⟩ := N.signing hs
  let a : Perm (Fin 6) := swap 1 4 * swap 3 5
  let b : Perm (Fin 6) := swap 1 5 * swap 2 4
  let c : Perm (Fin 6) := swap 0 5 * swap 2 4 * swap 3 4 * swap 4 5
  let d : Perm (Fin 6) := swap 2 4 * swap 3 5
  let e : Perm (Fin 6) := swap 1 5 * swap 2 4 * swap 3 4 * swap 4 5
  let f : Perm (Fin 6) := swap 0 5 * swap 1 4 * swap 4 5
  refine triple_obstruction (w := w) sign a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma bad12_11 (hs : Pfaffian g)
    (h : ∃ N : Model g (attach (attach budGraph 3 1 2) 0 2 2), N.Strict) : False := by
  obtain ⟨N,_⟩ := h
  obtain ⟨w,s,sign⟩ := N.signing hs
  let a : Perm (Fin 7) := swap 2 6 * swap 3 5 * swap 4 5 * swap 5 6
  let b : Perm (Fin 7) := swap 1 4 * swap 2 5 * swap 3 4 * swap 4 6 * swap 5 6
  let c : Perm (Fin 7) := swap 0 3 * swap 1 3 * swap 3 5 * swap 4 6
  let d : Perm (Fin 7) := swap 3 5 * swap 4 6
  let e : Perm (Fin 7) := swap 1 4 * swap 2 6 * swap 3 5 * swap 4 5
  let f : Perm (Fin 7) := swap 0 3 * swap 1 3 * swap 2 5 * swap 4 6
  refine triple_obstruction (w := w) sign a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma bad12_21 (hs : Pfaffian g)
    (h : ∃ N : Model g (attach (attach budGraph 3 1 2) 0 3 2), N.Strict) : False := by
  obtain ⟨N,_⟩ := h
  obtain ⟨w,s,sign⟩ := N.signing hs
  let a : Perm (Fin 7) := swap 2 5 * swap 4 6
  let b : Perm (Fin 7) := swap 1 4 * swap 2 5 * swap 3 4 * swap 4 6 * swap 5 6
  let c : Perm (Fin 7) := swap 0 3 * swap 1 3 * swap 3 5 * swap 4 6
  let d : Perm (Fin 7) := swap 3 5 * swap 4 6
  let e : Perm (Fin 7) := swap 1 4 * swap 2 5 * swap 4 6 * swap 5 6
  let f : Perm (Fin 7) := swap 0 3 * swap 1 3 * swap 2 5 * swap 4 6
  refine triple_obstruction (w := w) sign a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma bad12_00end3 (hs : Pfaffian g)
    (h : ∃ N : Model g (addEdge (attach (attach budGraph 3 1 2) 0 1 1) 0 5), N.Strict) : False := by
  obtain ⟨N,_⟩ := h
  obtain ⟨w,s,sign⟩ := N.signing hs
  let a : Perm (Fin 7) := swap 2 6 * swap 3 5 * swap 4 5 * swap 5 6
  let b : Perm (Fin 7) := swap 0 2 * swap 1 2 * swap 2 5 * swap 3 5 * swap 4 6
  let c : Perm (Fin 7) := swap 0 5 * swap 2 5 * swap 4 6
  let d : Perm (Fin 7) := swap 2 5 * swap 4 6
  let e : Perm (Fin 7) := swap 0 2 * swap 3 5 * swap 4 6
  let f : Perm (Fin 7) := swap 0 5 * swap 1 5 * swap 2 6 * swap 3 5 * swap 4 5 * swap 5 6
  refine triple_obstruction (w := w) sign a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma bad12_00_11 (hs : Pfaffian g)
    (h : ∃ N : Model g (attach (attach (attach budGraph 3 1 2) 0 1 1) 0 3 3), N.Strict) : False := by
  obtain ⟨N,_⟩ := h
  obtain ⟨w,s,sign⟩ := N.signing hs
  let a : Perm (Fin 8) := swap 3 7 * swap 4 6
  let b : Perm (Fin 8) := swap 2 5 * swap 3 7 * swap 4 6 * swap 5 6
  let c : Perm (Fin 8) := swap 0 4 * swap 1 4 * swap 2 4 * swap 3 6 * swap 5 7
  let d : Perm (Fin 8) := swap 3 7 * swap 4 6 * swap 5 6 * swap 6 7
  let e : Perm (Fin 8) := swap 2 5 * swap 3 6 * swap 4 5 * swap 5 7 * swap 6 7
  let f : Perm (Fin 8) := swap 0 4 * swap 1 4 * swap 2 4 * swap 3 7 * swap 4 6
  refine triple_obstruction (w := w) sign a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma bad12_00_12 (hs : Pfaffian g)
    (h : ∃ N : Model g (attach (attach (attach budGraph 3 1 2) 0 1 1) 0 3 1), N.Strict) : False := by
  obtain ⟨N,_⟩ := h
  obtain ⟨w,s,sign⟩ := N.signing hs
  let a : Perm (Fin 8) := swap 2 5 * swap 3 6 * swap 5 7 * swap 6 7
  let b : Perm (Fin 8) := swap 1 3 * swap 4 6 * swap 5 7
  let c : Perm (Fin 8) := swap 0 2 * swap 1 2 * swap 3 6 * swap 5 7
  let d : Perm (Fin 8) := swap 3 6 * swap 5 7
  let e : Perm (Fin 8) := swap 1 3 * swap 2 3 * swap 3 6 * swap 5 7
  let f : Perm (Fin 8) := swap 0 2 * swap 1 2 * swap 2 5 * swap 3 5 * swap 4 6 * swap 5 7
  refine triple_obstruction (w := w) sign a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma bad12_00_21 (hs : Pfaffian g)
    (h : ∃ N : Model g (attach (attach (attach budGraph 3 1 2) 0 1 1) 0 4 3), N.Strict) : False := by
  obtain ⟨N,_⟩ := h
  obtain ⟨w,s,sign⟩ := N.signing hs
  let a : Perm (Fin 8) := swap 3 7 * swap 4 6
  let b : Perm (Fin 8) := swap 2 5 * swap 3 6 * swap 5 7 * swap 6 7
  let c : Perm (Fin 8) := swap 0 4 * swap 1 4 * swap 2 4 * swap 3 6 * swap 5 7
  let d : Perm (Fin 8) := swap 3 6 * swap 5 7
  let e : Perm (Fin 8) := swap 2 5 * swap 3 6 * swap 4 5 * swap 5 7 * swap 6 7
  let f : Perm (Fin 8) := swap 0 4 * swap 1 4 * swap 2 4 * swap 3 7 * swap 4 6
  refine triple_obstruction (w := w) sign a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma bad12_00_22end3 (hs : Pfaffian g)
    (h : ∃ N : Model g (addEdge (attach (attach (attach budGraph 3 1 2) 0 1 1) 0 4 4) 0 6), N.Strict) : False := by
  obtain ⟨N,_⟩ := h
  obtain ⟨w,s,sign⟩ := N.signing hs
  let a : Perm (Fin 8) := swap 3 7 * swap 4 6 * swap 5 6 * swap 6 7
  let b : Perm (Fin 8) := swap 1 3 * swap 2 3 * swap 3 6 * swap 4 6 * swap 5 7
  let c : Perm (Fin 8) := swap 0 6 * swap 1 6 * swap 3 6 * swap 5 7
  let d : Perm (Fin 8) := swap 3 6 * swap 5 7
  let e : Perm (Fin 8) := swap 1 3 * swap 4 6 * swap 5 7
  let f : Perm (Fin 8) := swap 0 6 * swap 1 6 * swap 2 6 * swap 3 7 * swap 4 6 * swap 5 6 * swap 6 7
  refine triple_obstruction (w := w) sign a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma bad12_00_22end4 (hs : Pfaffian g)
    (h : ∃ N : Model g (addEdge (attach (attach (attach budGraph 3 1 2) 0 1 1) 0 4 4) 0 7), N.Strict) : False := by
  obtain ⟨N,_⟩ := h
  obtain ⟨w,s,sign⟩ := N.signing hs
  let a : Perm (Fin 8) := swap 3 7 * swap 4 6 * swap 5 6 * swap 6 7
  let b : Perm (Fin 8) := swap 0 5 * swap 1 5 * swap 2 5 * swap 3 6 * swap 4 5 * swap 5 7 * swap 6 7
  let c : Perm (Fin 8) := swap 0 7 * swap 3 6 * swap 5 7
  let d : Perm (Fin 8) := swap 3 6 * swap 5 7
  let e : Perm (Fin 8) := swap 0 5 * swap 3 7 * swap 4 6
  let f : Perm (Fin 8) := swap 0 7 * swap 1 7 * swap 2 7 * swap 3 6 * swap 4 7 * swap 5 7
  refine triple_obstruction (w := w) sign a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma bad12_00_22_00 (hs : Pfaffian g)
    (h : ∃ N : Model g (attach (attach (attach (attach budGraph 3 1 2) 0 1 1) 0 4 4) 0 3 1), N.Strict) : False := by
  obtain ⟨N,_⟩ := h
  obtain ⟨w,s,sign⟩ := N.signing hs
  let a : Perm (Fin 9) := swap 2 4 * swap 3 4 * swap 4 7 * swap 5 7 * swap 6 8
  let b : Perm (Fin 9) := swap 1 6 * swap 4 8 * swap 5 7
  let c : Perm (Fin 9) := swap 0 2 * swap 1 2 * swap 4 7 * swap 6 8
  let d : Perm (Fin 9) := swap 4 7 * swap 6 8
  let e : Perm (Fin 9) := swap 1 6 * swap 2 6 * swap 3 6 * swap 4 7 * swap 5 6 * swap 6 8 * swap 7 8
  let f : Perm (Fin 9) := swap 0 2 * swap 1 2 * swap 2 4 * swap 4 8 * swap 5 7 * swap 6 8
  refine triple_obstruction (w := w) sign a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma bad12_00_22_12 (hs : Pfaffian g)
    (h : ∃ N : Model g (attach (attach (attach (attach budGraph 3 1 2) 0 1 1) 0 4 4) 0 4 2), N.Strict) : False := by
  obtain ⟨N,_⟩ := h
  obtain ⟨w,s,sign⟩ := N.signing hs
  let a : Perm (Fin 9) := swap 3 6 * swap 4 7 * swap 6 8 * swap 7 8
  let b : Perm (Fin 9) := swap 2 4 * swap 5 7 * swap 6 8
  let c : Perm (Fin 9) := swap 0 3 * swap 1 3 * swap 2 3 * swap 4 7 * swap 6 8
  let d : Perm (Fin 9) := swap 4 7 * swap 6 8
  let e : Perm (Fin 9) := swap 2 4 * swap 3 4 * swap 4 7 * swap 6 8
  let f : Perm (Fin 9) := swap 0 3 * swap 1 3 * swap 2 3 * swap 3 6 * swap 4 6 * swap 5 7 * swap 6 8
  refine triple_obstruction (w := w) sign a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

end Bud

namespace Bud

/-- Superbud, with the first extra pair numbered zero. See RST
Figure 2 and 4.12. -/
abbrev superbud := addEdge (attach budGraph 3 1 1) 0 4

def HasSuperbud (g : Fin k → Fin k → Prop) := ∃ N : Model g superbud, N.Strict

lemma copy {s : Fin m → Fin m → Prop} (A : Fin 6 → Fin m) (D : Perm (Fin m))
    (F : Fin 6 → Fin 6 → Fin m) (l : Layout superbud A F)
    (diag : ∀ z, z ∉ Set.range A → s z (D z))
    (front : ∀ i j, superbud i j → s (A i) (D (F i j)))
    (back : ∀ i j, superbud i j → F i j ∉ Set.range A → s (F i j) (D (A j)))
    (h : ∃ N : Model g s, N.Strict) : HasSuperbud g := by
  refine l.realize (D := D) ?_ h
  rintro _ _ (⟨o,rfl⟩|⟨i,j,f,rfl,rfl⟩|⟨i,j,f,o,rfl,rfl⟩)
  · exact diag _ o
  · exact front i j f
  exact back i j f o

lemma good11end3
    (h : ∃ N : Model g (addEdge (attach budGraph 3 1 1) 0 4), N.Strict) : HasSuperbud g := by
  exact h

lemma good11end4
    (h : ∃ N : Model g (addEdge (attach budGraph 3 1 1) 0 5), N.Strict) : HasSuperbud g := by
  obtain ⟨N,t⟩ := h
  exact relabel_model (s := superbud) t (swap 2 3) (swap 0 2 * swap 4 5) (by decide)

lemma good12end3
    (h : ∃ N : Model g (addEdge (attach budGraph 3 1 2) 0 4), N.Strict) : HasSuperbud g := by
  obtain ⟨N,t⟩ := h
  exact relabel_model (s := superbud) t (swap 0 2) (1) (by decide)

lemma good12_00end4
    (h : ∃ N : Model g (addEdge (attach (attach budGraph 3 1 2) 0 1 1) 0 6), N.Strict) : HasSuperbud g := by
  let A : Fin 6 → Fin 7 := fun i => if i = 0 then 2 else if i = 1 then 4 else if i = 2 then 0 else if i = 3 then 5 else if i = 4 then 1 else 6
  let D : Perm (Fin 7) := swap 0 1 * swap 1 6 * swap 2 6 * swap 3 5 * swap 5 6
  let F : Fin 6 → Fin 6 → Fin 7 := fun i j => if i = 0 ∧ j = 2 then 3 else A j
  refine copy A D F ⟨?_,?_,?_⟩ ?_ ?_ ?_ h
  all_goals (try simp only [Set.mem_range,Function.Injective]); decide +revert

lemma good12_00_22_11
    (h : ∃ N : Model g (attach (attach (attach (attach budGraph 3 1 2) 0 1 1) 0 4 4) 0 4 4), N.Strict) : HasSuperbud g := by
  let A : Fin 6 → Fin 9 := fun i => if i = 0 then 6 else if i = 1 then 7 else if i = 2 then 1 else if i = 3 then 3 else if i = 4 then 2 else 8
  let D : Perm (Fin 9) := swap 1 2 * swap 2 5 * swap 3 6 * swap 4 8 * swap 5 7 * swap 6 7 * swap 7 8
  let F : Fin 6 → Fin 6 → Fin 9 := fun i j => if i = 2 ∧ j = 4 then 0 else if i = 0 ∧ j = 2 then 4 else A j
  refine copy A D F ⟨?_,?_,?_⟩ ?_ ?_ ?_ h
  all_goals (try simp only [Set.mem_range,Function.Injective]); decide +revert

lemma good12_00_22_21
    (h : ∃ N : Model g (attach (attach (attach (attach budGraph 3 1 2) 0 1 1) 0 4 4) 0 5 4), N.Strict) : HasSuperbud g := by
  let A : Fin 6 → Fin 9 := fun i => if i = 0 then 6 else if i = 1 then 7 else if i = 2 then 1 else if i = 3 then 3 else if i = 4 then 2 else 8
  let D : Perm (Fin 9) := swap 0 5 * swap 1 2 * swap 2 5 * swap 3 6 * swap 4 8 * swap 5 7 * swap 6 7 * swap 7 8
  let F : Fin 6 → Fin 6 → Fin 9 := fun i j => if i = 1 ∧ j = 4 then 0 else if i = 0 ∧ j = 2 then 4 else A j
  refine copy A D F ⟨?_,?_,?_⟩ ?_ ?_ ?_ h
  all_goals (try simp only [Set.mem_range,Function.Injective]); decide +revert

end Bud

namespace Bud

/-- The longer prefixes still possible after excluding shorter
obstructions. Indices shift up by one at every step. -/
abbrev firstGraph := attach budGraph 3 1 2
abbrev firstSet := remaining core 1
abbrev secondGraph := attach firstGraph 0 1 1
abbrev secondSet := remaining firstSet 1
abbrev thirdGraph := attach secondGraph 0 4 4
abbrev thirdSet := remaining secondSet 4

variable {b : Fin 5} {e : ℕ}

lemma one_shorter (sb : spoke b) (m : ∃ N : Model g firstGraph, N.Strict)
    (t : Augmented g firstGraph firstSet 0 b.succ e) :
    Augmented g budGraph core 3 b (e+1) :=
  .step (i := 1) (j := 2) (by decide) (by decide)
    ((by decide : ∀ b, spoke b → 2 ≠ b) b sb) m t

lemma two_shorter (sb : spoke b) (m : ∃ N : Model g firstGraph, N.Strict)
    (l : ∃ N : Model g secondGraph, N.Strict)
    (t : Augmented g secondGraph secondSet 0 b.succ.succ e) :
    Augmented g budGraph core 3 b (e+2) :=
  one_shorter sb m (.step (i := 1) (j := 1) (by decide) (by decide)
    ((by decide : ∀ b : Fin 5, spoke b → 1 ≠ b.succ) b sb) l t)

lemma fourth (hs : Pfaffian g) (sb : spoke b) (min : IsShortest g (e+3))
    (m : ∃ N : Model g firstGraph, N.Strict) (l : ∃ N : Model g secondGraph, N.Strict)
    (t : Augmented g thirdGraph thirdSet 0 b.succ.succ.succ e) :
    HasSuperbud g := by
  cases t with
  | finish h =>
    rcases sb with rfl|rfl
    · exact (bad12_00_22end3 hs h).elim
    exact (bad12_00_22end4 hs h).elim
  | @land _ _ _ _ _ i _ p =>
    exact ((by decide : ∀ b : Fin 5, spoke b → ∀ i, ¬ thirdSet i b.succ.succ.succ) b sb i p).elim
  | @step _ _ _ _ _ i j d f p _ model tail =>
    have choices : ∀ i j, thirdGraph i j → thirdSet i j →
        (i = 3 ∧ j = 1) ∨ (i = 4 ∧ j = 4) ∨ (i = 4 ∧ j = 2) ∨
        (i = 5 ∧ j = 4) ∨ (i = 5 ∧ j = 0) := by decide
    rcases choices i j f p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (bad12_00_22_00 hs model).elim
    · exact good12_00_22_11 model
    · exact (bad12_00_22_12 hs model).elim
    · exact good12_00_22_21 model
    have q := skip_repeat (r := secondGraph) (P := secondSet) (i := 4) (j := 4)
      (a := 0) (b := b.succ.succ)
      ((by decide : ∀ b : Fin 5, spoke b → ¬ secondGraph 0 b.succ.succ) b sb)
      ((by decide : ∀ b : Fin 5, spoke b → ∀ t u, secondSet t u →
        t ≠ 0 ∧ u ≠ b.succ.succ) b sb) (by decide) (by decide) tail
    have := min 3 b (by decide) sb _ (two_shorter sb m l q)
    omega

lemma third (hs : Pfaffian g) (sb : spoke b) (min : IsShortest g (e+2))
    (m : ∃ N : Model g firstGraph, N.Strict) (l : ∃ N : Model g secondGraph, N.Strict)
    (t : Augmented g secondGraph secondSet 0 b.succ.succ e) :
    HasSuperbud g := by
  cases t with
  | finish h =>
    rcases sb with rfl|rfl
    · exact (bad12_00end3 hs h).elim
    exact good12_00end4 h
  | @land _ _ _ _ _ i _ p =>
    exact ((by decide : ∀ b : Fin 5, spoke b → ∀ i, ¬ secondSet i b.succ.succ) b sb i p).elim
  | @step _ _ _ _ _ i j d f p _ model tail =>
    have choices : ∀ i j, secondGraph i j → secondSet i j →
        (i = 3 ∧ j = 3) ∨ (i = 3 ∧ j = 1) ∨ (i = 4 ∧ j = 3) ∨
        (i = 4 ∧ j = 4) ∨ (i = 2 ∧ j = 0) := by decide
    rcases choices i j f p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (bad12_00_11 hs model).elim
    · exact (bad12_00_12 hs model).elim
    · exact (bad12_00_21 hs model).elim
    · exact fourth hs sb min m l tail
    have q := skip_repeat (r := firstGraph) (P := firstSet) (i := 1) (j := 1)
      (a := 0) (b := b.succ)
      ((by decide : ∀ b : Fin 5, spoke b → ¬ firstGraph 0 b.succ) b sb)
      ((by decide : ∀ b : Fin 5, spoke b → ∀ t u, firstSet t u →
        t ≠ 0 ∧ u ≠ b.succ) b sb) (by decide) (by decide) tail
    have := min 3 b (by decide) sb _ (one_shorter sb m q)
    omega

/-- RST 4.12 in this host. Shortcuts eliminate repetitions, six
matchings certify each forbidden prefix, and the surviving cases
give explicit subdivisions of Superbud. -/
theorem contains_superbud (hs : Pfaffian g) (h : ShortBud g) : HasSuperbud g := by
  obtain ⟨b,j,d,sb,rj,_,min,t⟩ := h
  rcases second sb rj min t with ⟨_,l⟩|⟨e,rfl,i,u,p,v,l,w⟩
  · rcases rj with rfl|rfl <;> rcases sb with rfl|rfl
    · exact good11end3 l
    · exact good11end4 l
    · exact good12end3 l
    exact (bad12end4 hs l).elim
  rcases rj with rfl|rfl
  · have choices : ∀ i u, core i u → u ≠ 1 →
        (i = 0 ∧ u = 0) ∨ (i = 1 ∧ u = 2) ∨ (i = 2 ∧ u = 2) := by decide
    rcases choices i u p v with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (bad11_00 hs l).elim
    · exact (bad11_12 hs l).elim
    exact (bad11_22 hs l).elim
  have choices : ∀ i u, core i u → u ≠ 2 →
      (i = 0 ∧ u = 0) ∨ (i = 1 ∧ u = 1) ∨ (i = 2 ∧ u = 1) := by decide
  rcases choices i u p v with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact third hs sb min t.1 l w
  · exact (bad12_11 hs l).elim
  exact (bad12_21 hs l).elim

end Bud

theorem Minimal.superbud_or_stem (h : Minimal g r) (d : Subcubic r)
    (he : Expands g) (hc : ∀ j, (univ.filter fun i => g i j).card = 3)
    (hs : Pfaffian g) : Bud.HasSuperbud g ∨ ∃ K : Grid r, K.Stem :=
  (h.short_or_stem d he hc hs).imp_left (Bud.contains_superbud hs)

namespace Extension

/-- A terminal attachment can be tested as though it were a direct
edge for signing purposes. Two paths share a pair, but they both
end at the same column, so no matching uses both. -/
lemma collapse {a b i : Fin n} (hs : Pfaffian (attach r a i b)) :
    Pfaffian (addEdge r a b) := by
  let L := fun t u : Fin n => if (t = i ∨ t = a) ∧ u = b then [(0 : Fin (n+1))] else []
  have M : Nonempty (Model (attach r a i b) (addEdge r a b)) := by
    refine ⟨⟨Fin.succ,Fin.succ_injective _,1,L,?_,?_,?_,?_,?_⟩⟩
    · intro x o
      cases x using Fin.cases with
      | zero => exact Or.inl rfl
      | succ t => exact (o ⟨t,rfl⟩).elim
    · intro t u e
      by_cases h : (t = i ∨ t = a) ∧ u = b
      · rw [show L t u = [0] from if_pos h]
        exact .cons_cons h.1 (.cons_cons (Or.inr (congrArg Fin.succ h.2)) (.singleton _))
      rw [show L t u = [] from if_neg h]
      rcases e with f|⟨rfl,rfl⟩
      · exact .cons_cons ⟨f,fun q => h ⟨.inl q.1,q.2⟩⟩ (.singleton _)
      exact (h ⟨.inr rfl,rfl⟩).elim
    · intro t u _
      unfold L
      split <;> simp
    · intro t u _ z v
      unfold L at v
      split at v <;> simp at v
      subst z
      exact fun ⟨x,q⟩ => Fin.succ_ne_zero x q
    intro t u x y _ _ z p q
    unfold L at p q
    split at p
    · next e =>
        split at q
        · next f => exact .inr (e.2.trans f.2.symm)
        simp at q
    simp at p
  exact M.some.signing hs

abbrev Copy (g : Fin k → Fin k → Prop) (r : Fin n → Fin n → Prop) :=
  ∃ N : Model g r, N.Strict

def EndAt (g : Fin k → Fin k → Prop) (r : Fin n → Fin n → Prop) (a b : Fin n) (heavy : Prop) :=
  Copy g (addEdge r a b) ∨ (heavy ∧ ∃ i, r i b ∧ Copy g (attach r a i b))

lemma EndAt.sign {a b : Fin n} {heavy : Prop} (e : EndAt g r a b heavy) (hs : Pfaffian g) :
    Pfaffian (addEdge r a b) := by
  rcases e with ⟨N,_⟩|⟨_,_,_,N,_⟩
  · exact N.signing hs
  exact collapse (N.signing hs)

def Heavy (r : Fin n → Fin n → Prop) (b : Fin n) := ¬ TwoArms (fun x y => r y x) b

def eligible (r : Fin n → Fin n → Prop) (a b i j : Fin n) :=
  i ≠ a ∧ (r a j ∨ (j = b ∧ Heavy r b))

def Arm (r : Fin n → Fin n → Prop) (a i j : Fin n) := i ≠ a ∧ r a j ∧ r i j

def Short (g : Fin k → Fin k → Prop) (r : Fin n → Fin n → Prop) (a : Fin n) :=
  (∃ b, ¬ r a b ∧ EndAt g r a b (Heavy r b)) ∨
  (∃ i j, Arm r a i j ∧ ∃ b, ¬ r a b ∧
    EndAt g (attach r a i j) 0 b.succ (Heavy r b)) ∨
  (∃ i j t u, Arm r a i j ∧ Arm r a t u ∧ j ≠ u ∧
    Copy g (attach (attach r a i j) 0 t.succ u.succ))

end Extension

namespace Extension

def twice (r : Fin n → Fin n → Prop) (a i j t : Fin n) :=
  attach (attach r a i j) 0 t.succ j.succ

def turnRow (a x : Fin n) : Fin (n+2) := if x = a then 0 else x.succ.succ

def turnFirst (a i j x y : Fin n) : Fin (n+2) :=
  if x = a ∧ y ≠ j then a.succ.succ else
  if x = i ∧ y = j then 1 else turnRow a y

def turnPerm (a j : Fin n) : Perm (Fin (n+2)) :=
  swap a.succ.succ j.succ.succ * swap 0 j.succ.succ

/-- A shortcut for two distinct attachments on the same column.
Move both the departure row and that column to the latest pair.
The first pair now lies on the arm out of i, while the old
departure and column are on the other arm from the new departure. -/
structure Turn (r : Fin n → Fin n → Prop) (a i j t : Fin n) : Prop
    extends Layout r (turnRow a) (turnFirst a i j) where
  diag : ∀ z, z ∉ Set.range (turnRow a) → twice r a i j t z (turnPerm a j z)
  front : ∀ x y, r x y → twice r a i j t (turnRow a x) (turnPerm a j (turnFirst a i j x y))
  back : ∀ x y, r x y → turnFirst a i j x y ∉ Set.range (turnRow a) →
    twice r a i j t (turnFirst a i j x y) (turnPerm a j (turnRow a y))
  dest : ∀ b, ¬ r a b → b.succ.succ = turnPerm a j (turnRow a b)
  terminal : ∀ x b, x ≠ a → ¬ r a b → turnFirst a i j x b = turnRow a b
  active : ∀ u v, twice r a i j t u v →
    remaining (remaining (fun x _ => x ≠ a) i) t.succ u v →
    ∃ x y, r x y ∧ x ≠ a ∧ (y = j ∨ v = y.succ.succ) ∧
      u = turnRow a x ∧ v = turnPerm a j (turnFirst a i j x y)

def Turns (r : Fin n → Fin n → Prop) (a : Fin n) :=
  ∀ i j t, Arm r a i j → Arm r a t j → i ≠ t → Turn r a i j t

lemma Turn.skip {a b i j t : Fin n} {d : ℕ} (h : Turn r a i j t) (aj : r a j) (ab : ¬ r a b)
    (tail : Augmented g (twice r a i j t)
      (remaining (remaining (eligible r a b) i) t.succ) 0 b.succ.succ d) :
    Augmented g r (eligible r a b) a b d := by
  refine pull_augmentation tail (A := turnRow a) (D := turnPerm a j) (F := turnFirst a i j)
    ⟨h.toLayout,h.diag,h.front,h.back,.inl (by simp [turnRow]),h.dest b ab,
      fun _ _ q => q.1,fun x q => h.terminal x b q.1 ab,?_⟩
  intro u v e p
  have q : remaining (remaining (fun x _ => x ≠ a) i) t.succ u v := by
    cases u using Fin.cases with
    | zero => exact False.elim p
    | succ u =>
      cases v using Fin.cases with
      | zero => exact p
      | succ v =>
        cases u using Fin.cases with
        | zero => exact False.elim p
        | succ u =>
          cases v using Fin.cases with
          | zero => exact p
          | succ v => exact (show eligible r a b u v from p).1
  obtain ⟨x,y,f,xa,l,eq,vq⟩ := h.active u v e q
  refine ⟨x,y,f,⟨xa,?_⟩,eq,vq⟩
  rcases l with rfl|rfl
  · exact .inl aj
  rw [eq,turnRow,if_neg xa] at p
  exact (show eligible r a b x y from p).2

/-- Minimize with fixed destination. After one interior attachment
there must be a terminal attachment or an attachment in the other
column. This version also permits a split at the destination. -/
theorem short {M : Model g r} {a : Fin n} (st : M.Strict)
    (he : Expands g) (hc : ∀ j, (univ.filter fun i => g i j).card = 3)
    (T : Finset (Fin n)) (small : T.card ≤ 2) (miss : ∃ j, j ∉ T)
    (cov : ∀ j, r a j ↔ j ∈ T) (deg : TwoArms r a) (turn : Turns r a) :
    Short g r a := by
  obtain ⟨x,hx,b,hb,d,_,aug⟩ := augmentation st he hc {a} T (by simp) (by simpa)
    miss (by simpa using fun j => (cov j).mp) (by simpa)
  obtain rfl := mem_singleton.mp hx
  have gap := mt (cov b).mp hb
  have ex : ∃ d, Augmented g r (eligible r x b) x b d := by
    refine ⟨d,?_⟩
    have eq : eligible r x b = (fun i j => i ∉ ({x} : Finset _) ∧
        (j ∈ T ∨ (j = b ∧ ¬ TwoArms (fun x y => r y x) b))) := by
      funext i j
      simp only [eligible,Heavy,mem_singleton,cov]
    rw [eq]
    exact aug
  have q := Nat.find_spec ex
  have min : ∀ l, Augmented g r (eligible r x b) x b l → Nat.find ex ≤ l :=
    fun _ w => Nat.find_min' ex w
  generalize Nat.find ex = l at min q
  cases q with
  | finish m => exact .inl ⟨b,gap,.inl m⟩
  | land f p m => exact .inl ⟨b,gap,.inr ⟨(p.2.resolve_left gap).2,_,f,m⟩⟩
  | @step _ _ _ _ _ i j _ f p jb _ tail =>
    have arm : Arm r x i j := ⟨p.1,p.2.resolve_right (fun h => jb h.1),f⟩
    cases tail with
    | finish m => exact .inr (.inl ⟨i,j,arm,b,gap,.inl m⟩)
    | @land _ _ _ _ _ t e w m =>
      cases t using Fin.cases with
      | zero => exact False.elim w
      | succ t =>
        change eligible r x b t b at w
        exact .inr (.inl ⟨i,j,arm,b,gap,.inr ⟨(w.2.resolve_left gap).2,_,e,m⟩⟩)
    | @step _ _ _ _ _ t u d e w ne m tail =>
      cases t using Fin.cases with
      | zero => exact False.elim w
      | succ t =>
        cases u using Fin.cases with
        | zero =>
          change t = i at w
          subst t
          have := min d (skip_repeat_at jb (fun _ _ h => h.1) f p tail)
          omega
        | succ u =>
          change eligible r x b t u at w
          change r t u ∧ ¬ (t = i ∧ u = j) at e
          have ar : Arm r x t u :=
            ⟨w.1,w.2.resolve_right (fun v => ne (congrArg Fin.succ v.1)),e.1⟩
          by_cases h : j = u
          · subst u
            have := min d ((turn i j t arm ar (fun eq => e.2 ⟨eq.symm,rfl⟩)).skip arm.2.1 gap tail)
            omega
          exact .inr (.inr ⟨i,j,t,u,arm,ar,h,m⟩)

end Extension

namespace Extension
open Bud

/-- The two ways to split a terminal edge into column zero,
up to symmetry. The second augmentation will use the opposite side. -/
abbrev center := attach superbud 5 0 0
abbrev side := attach superbud 5 2 0
abbrev tr (r : Fin n → Fin n → Prop) := fun i j => r j i
abbrev centerT := tr center
abbrev sideT := tr side

instance (i j : Fin 7) : Decidable (centerT i j) := by
  change Decidable (center j i)
  infer_instance
instance (i j : Fin 7) : Decidable (sideT i j) := by
  change Decidable (side j i)
  infer_instance

def First (g : Fin k → Fin k → Prop) := Copy g center ∨ Copy g side
def Outcome (g : Fin k → Fin k → Prop) := Copy g fano ∨ Copy g rotunda

lemma EndAt.direct {a b : Fin n} {heavy : Prop} (e : EndAt g r a b heavy) (light : ¬ heavy) :
    Copy g (addEdge r a b) :=
  e.resolve_right fun p => light p.1

lemma four {b : Fin n} (h : Copy g r) (dc : Subcubic g)
    (S : Finset (Fin n)) (large : 3 < S.card) (all : ∀ i ∈ S, r i b) : False := by
  obtain ⟨_,st⟩ := h
  have low := (inherited st dc).2 b
  refine large.not_ge (le_trans (card_le_card ?_) low)
  exact fun i m => mem_filter.mpr ⟨mem_univ i,all i m⟩

lemma EndAt.split {a b : Fin n} {heavy : Prop} (e : EndAt g r a b heavy) (dc : Subcubic g)
    (S : Finset (Fin n)) (large : 3 < S.card) (all : ∀ i ∈ S, addEdge r a b i b) :
    ∃ i, r i b ∧ Copy g (attach r a i b) := by
  exact (e.resolve_left fun h => four h dc S large all).2

lemma copy_side {s : Fin m → Fin m → Prop} (A : Fin 7 → Fin m) (D : Perm (Fin m))
    (F : Fin 7 → Fin 7 → Fin m) (l : Layout side A F)
    (diag : ∀ z, z ∉ Set.range A → s z (D z))
    (front : ∀ i j, side i j → s (A i) (D (F i j)))
    (back : ∀ i j, side i j → F i j ∉ Set.range A → s (F i j) (D (A j)))
    (h : Copy g s) : Copy g side := by
  refine l.realize (D := D) ?_ h
  rintro _ _ (⟨o,rfl⟩|⟨i,j,f,rfl,rfl⟩|⟨i,j,f,o,rfl,rfl⟩)
  · exact diag _ o
  · exact front i j f
  exact back i j f o

end Extension

namespace Extension
open Bud

lemma superbud_arms (i j : Fin 6) (p : Arm superbud 5 i j) :
    (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 3) ∨ (i = 4 ∧ j = 1) := by
  unfold Arm at p
  decide +revert

lemma superbud_turn11 : Turn superbud 5 1 1 4 := by
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩
  all_goals
    try simp only [Set.mem_range,Function.Injective]
    try unfold twice
    decide

lemma superbud_turn23 : Turn superbud 5 2 3 3 := by
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩
  all_goals
    try simp only [Set.mem_range,Function.Injective]
    try unfold twice
    decide

lemma superbud_turn33 : Turn superbud 5 3 3 2 := by
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩
  all_goals
    try simp only [Set.mem_range,Function.Injective]
    try unfold twice
    decide

lemma superbud_turn41 : Turn superbud 5 4 1 1 := by
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩
  all_goals
    try simp only [Set.mem_range,Function.Injective]
    try unfold twice
    decide

lemma superbud_short (h : Copy g superbud) (he : Expands g)
    (hc : ∀ j, (univ.filter fun i => g i j).card = 3) : Short g superbud 5 := by
  obtain ⟨M,st⟩ := h
  refine short st he hc {1,3} (by decide) (by decide) (by decide)
    (by unfold TwoArms; decide) ?_
  intro i j t p q ne
  rcases superbud_arms i j p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have eq : t = 4 := (by unfold Arm; decide : ∀ t, Arm superbud 5 t 1 → 1 ≠ t → t = 4) t q ne
    subst t
    exact superbud_turn11
  · have eq : t = 3 := (by unfold Arm; decide : ∀ t, Arm superbud 5 t 3 → 2 ≠ t → t = 3) t q ne
    subst t
    exact superbud_turn23
  · have eq : t = 2 := (by unfold Arm; decide : ∀ t, Arm superbud 5 t 3 → 3 ≠ t → t = 2) t q ne
    subst t
    exact superbud_turn33
  · have eq : t = 1 := (by unfold Arm; decide : ∀ t, Arm superbud 5 t 1 → 4 ≠ t → t = 1) t q ne
    subst t
    exact superbud_turn41

lemma centerT_arms (i j : Fin 7) (p : Arm centerT 6 i j) :
    (i = 2 ∧ j = 2) ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 4) ∨ (i = 5 ∧ j = 2) := by
  unfold Arm at p
  decide +revert

lemma centerT_turn22 : Turn centerT 6 2 2 5 := by
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩
  all_goals
    try simp only [Set.mem_range,Function.Injective]
    try unfold twice
    decide

lemma centerT_turn34 : Turn centerT 6 3 4 4 := by
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩
  all_goals
    try simp only [Set.mem_range,Function.Injective]
    try unfold twice
    decide

lemma centerT_turn44 : Turn centerT 6 4 4 3 := by
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩
  all_goals
    try simp only [Set.mem_range,Function.Injective]
    try unfold twice
    decide

lemma centerT_turn52 : Turn centerT 6 5 2 2 := by
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩
  all_goals
    try simp only [Set.mem_range,Function.Injective]
    try unfold twice
    decide

lemma centerT_short (h : Copy g centerT) (he : Expands g)
    (hc : ∀ j, (univ.filter fun i => g i j).card = 3) : Short g centerT 6 := by
  obtain ⟨M,st⟩ := h
  refine short st he hc {2,4} (by decide) (by decide) (by decide)
    (by unfold TwoArms; decide) ?_
  intro i j t p q ne
  rcases centerT_arms i j p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have eq : t = 5 := (by unfold Arm; decide : ∀ t, Arm centerT 6 t 2 → 2 ≠ t → t = 5) t q ne
    subst t
    exact centerT_turn22
  · have eq : t = 4 := (by unfold Arm; decide : ∀ t, Arm centerT 6 t 4 → 3 ≠ t → t = 4) t q ne
    subst t
    exact centerT_turn34
  · have eq : t = 3 := (by unfold Arm; decide : ∀ t, Arm centerT 6 t 4 → 4 ≠ t → t = 3) t q ne
    subst t
    exact centerT_turn44
  · have eq : t = 2 := (by unfold Arm; decide : ∀ t, Arm centerT 6 t 2 → 5 ≠ t → t = 2) t q ne
    subst t
    exact centerT_turn52

lemma sideT_arms (i j : Fin 7) (p : Arm sideT 6 i j) :
    (i = 2 ∧ j = 2) ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 4) ∨ (i = 5 ∧ j = 2) := by
  unfold Arm at p
  decide +revert

lemma sideT_turn22 : Turn sideT 6 2 2 5 := by
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩
  all_goals
    try simp only [Set.mem_range,Function.Injective]
    try unfold twice
    decide

lemma sideT_turn34 : Turn sideT 6 3 4 4 := by
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩
  all_goals
    try simp only [Set.mem_range,Function.Injective]
    try unfold twice
    decide

lemma sideT_turn44 : Turn sideT 6 4 4 3 := by
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩
  all_goals
    try simp only [Set.mem_range,Function.Injective]
    try unfold twice
    decide

lemma sideT_turn52 : Turn sideT 6 5 2 2 := by
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩
  all_goals
    try simp only [Set.mem_range,Function.Injective]
    try unfold twice
    decide

lemma sideT_short (h : Copy g sideT) (he : Expands g)
    (hc : ∀ j, (univ.filter fun i => g i j).card = 3) : Short g sideT 6 := by
  obtain ⟨M,st⟩ := h
  refine short st he hc {2,4} (by decide) (by decide) (by decide)
    (by unfold TwoArms; decide) ?_
  intro i j t p q ne
  rcases sideT_arms i j p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have eq : t = 5 := (by unfold Arm; decide : ∀ t, Arm sideT 6 t 2 → 2 ≠ t → t = 5) t q ne
    subst t
    exact sideT_turn22
  · have eq : t = 4 := (by unfold Arm; decide : ∀ t, Arm sideT 6 t 4 → 3 ≠ t → t = 4) t q ne
    subst t
    exact sideT_turn34
  · have eq : t = 3 := (by unfold Arm; decide : ∀ t, Arm sideT 6 t 4 → 4 ≠ t → t = 3) t q ne
    subst t
    exact sideT_turn44
  · have eq : t = 2 := (by unfold Arm; decide : ∀ t, Arm sideT 6 t 2 → 5 ≠ t → t = 2) t q ne
    subst t
    exact sideT_turn52

end Extension

namespace Extension
open Bud

/- Each paired digit records a split row and column in the original
Superbud numbering. The ending column can also be the most recently
added column of the first extension, denoted by 6. The six displayed
matchings in each case contradict any common weighted sign. -/

lemma reject_superbud_end2 (hs : Pfaffian (addEdge superbud 5 2)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 6) := swap 1 4 * swap 2 3 * swap 3 5
  let b : Perm (Fin 6) := swap 0 2 * swap 2 4 * swap 3 5
  let c : Perm (Fin 6) := swap 0 4 * swap 2 4 * swap 3 5
  let d : Perm (Fin 6) := swap 2 4 * swap 3 5
  let e : Perm (Fin 6) := swap 0 2 * swap 1 4 * swap 3 5
  let f : Perm (Fin 6) := swap 0 4 * swap 2 3 * swap 3 5
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_superbud_end4 (hs : Pfaffian (addEdge superbud 5 4)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 6) := swap 2 4 * swap 3 5
  let b : Perm (Fin 6) := swap 1 4 * swap 2 3 * swap 3 5 * swap 4 5
  let c : Perm (Fin 6) := swap 0 2 * swap 1 5 * swap 4 5
  let d : Perm (Fin 6) := swap 2 3 * swap 3 5 * swap 4 5
  let e : Perm (Fin 6) := swap 1 5 * swap 2 4
  let f : Perm (Fin 6) := swap 0 2 * swap 1 4 * swap 3 5
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_superbud_end5 (hs : Pfaffian (addEdge superbud 5 5)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 6) := swap 2 4 * swap 3 5
  let b : Perm (Fin 6) := swap 1 4 * swap 2 3
  let c : Perm (Fin 6) := swap 1 5 * swap 2 4
  let d : Perm (Fin 6) := swap 2 4
  let e : Perm (Fin 6) := swap 1 4 * swap 2 3 * swap 3 5 * swap 4 5
  let f : Perm (Fin 6) := swap 1 5 * swap 2 4 * swap 3 4 * swap 4 5
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_superbud_11_end0 (hs : Pfaffian (addEdge (attach superbud 5 1 1) 0 1)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 7) := swap 2 6 * swap 3 5 * swap 4 5 * swap 5 6
  let b : Perm (Fin 7) := swap 1 3 * swap 2 5 * swap 4 6
  let c : Perm (Fin 7) := swap 0 1 * swap 1 5 * swap 2 5 * swap 3 4 * swap 4 6 * swap 5 6
  let d : Perm (Fin 7) := swap 2 5 * swap 3 4 * swap 4 6 * swap 5 6
  let e : Perm (Fin 7) := swap 1 5 * swap 2 6 * swap 3 5 * swap 4 5 * swap 5 6
  let f : Perm (Fin 7) := swap 0 1 * swap 1 3 * swap 2 3 * swap 3 5 * swap 4 6
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_superbud_11_end4 (hs : Pfaffian (addEdge (attach superbud 5 1 1) 0 5)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 7) := swap 2 6 * swap 3 5 * swap 4 5 * swap 5 6
  let b : Perm (Fin 7) := swap 0 2 * swap 2 5 * swap 3 4 * swap 4 6 * swap 5 6
  let c : Perm (Fin 7) := swap 0 5 * swap 2 5 * swap 3 4 * swap 4 6 * swap 5 6
  let d : Perm (Fin 7) := swap 2 5 * swap 3 4 * swap 4 6 * swap 5 6
  let e : Perm (Fin 7) := swap 0 2 * swap 3 5 * swap 4 6
  let f : Perm (Fin 7) := swap 0 5 * swap 2 6 * swap 3 4 * swap 5 6
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_superbud_11_end5 (hs : Pfaffian (addEdge (attach superbud 5 1 1) 0 6)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 7) := swap 2 6 * swap 3 5
  let b : Perm (Fin 7) := swap 1 3 * swap 2 5 * swap 4 6
  let c : Perm (Fin 7) := swap 0 6 * swap 2 5 * swap 3 4
  let d : Perm (Fin 7) := swap 2 5 * swap 3 4 * swap 4 6 * swap 5 6
  let e : Perm (Fin 7) := swap 2 6 * swap 3 5 * swap 4 5 * swap 5 6
  let f : Perm (Fin 7) := swap 0 6 * swap 1 3 * swap 2 5
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_superbud_11_23 (hs : Pfaffian (attach (attach superbud 5 1 1) 0 3 4)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 8) := swap 3 7 * swap 4 6
  let b : Perm (Fin 8) := swap 1 3 * swap 4 6 * swap 5 7
  let c : Perm (Fin 8) := swap 0 5 * swap 1 5 * swap 3 7 * swap 4 6 * swap 5 6 * swap 6 7
  let d : Perm (Fin 8) := swap 3 7 * swap 4 6 * swap 5 6 * swap 6 7
  let e : Perm (Fin 8) := swap 1 3 * swap 3 7 * swap 4 6
  let f : Perm (Fin 8) := swap 0 5 * swap 1 5 * swap 3 5 * swap 4 6 * swap 5 7
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_superbud_11_33 (hs : Pfaffian (attach (attach superbud 5 1 1) 0 4 4)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 8) := swap 3 7 * swap 4 6 * swap 5 6 * swap 6 7
  let b : Perm (Fin 8) := swap 1 3 * swap 3 6 * swap 4 5 * swap 5 7 * swap 6 7
  let c : Perm (Fin 8) := swap 0 5 * swap 1 5 * swap 3 5 * swap 4 6 * swap 5 7
  let d : Perm (Fin 8) := swap 3 6 * swap 4 5 * swap 5 7 * swap 6 7
  let e : Perm (Fin 8) := swap 1 3 * swap 4 6 * swap 5 7
  let f : Perm (Fin 8) := swap 0 5 * swap 1 5 * swap 3 7 * swap 4 6 * swap 5 6 * swap 6 7
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_superbud_23_end0 (hs : Pfaffian (addEdge (attach superbud 5 2 3) 0 1)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 7) := swap 2 6 * swap 3 5 * swap 4 5 * swap 5 6
  let b : Perm (Fin 7) := swap 0 1 * swap 1 5 * swap 2 6 * swap 3 5
  let c : Perm (Fin 7) := swap 0 4 * swap 1 3 * swap 3 5 * swap 4 6
  let d : Perm (Fin 7) := swap 3 5 * swap 4 6
  let e : Perm (Fin 7) := swap 0 1 * swap 1 3 * swap 2 6 * swap 3 5 * swap 5 6
  let f : Perm (Fin 7) := swap 0 4 * swap 1 5 * swap 2 6 * swap 3 4
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_superbud_23_end2 (hs : Pfaffian (addEdge (attach superbud 5 2 3) 0 3)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 7) := swap 2 6 * swap 3 5 * swap 4 5 * swap 5 6
  let b : Perm (Fin 7) := swap 0 3 * swap 1 5 * swap 4 6
  let c : Perm (Fin 7) := swap 0 4 * swap 2 5 * swap 3 4 * swap 4 6 * swap 5 6
  let d : Perm (Fin 7) := swap 3 5 * swap 4 6
  let e : Perm (Fin 7) := swap 0 3 * swap 2 5 * swap 4 6
  let f : Perm (Fin 7) := swap 0 4 * swap 1 5 * swap 2 6 * swap 3 4
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_superbud_23_end5 (hs : Pfaffian (addEdge (attach superbud 5 2 3) 0 6)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 7) := swap 2 6 * swap 3 5 * swap 4 5 * swap 5 6
  let b : Perm (Fin 7) := swap 0 4 * swap 2 5 * swap 3 4 * swap 4 6 * swap 5 6
  let c : Perm (Fin 7) := swap 0 6 * swap 1 5 * swap 3 6 * swap 4 6
  let d : Perm (Fin 7) := swap 3 5 * swap 4 6
  let e : Perm (Fin 7) := swap 0 4 * swap 1 5 * swap 2 6 * swap 3 4
  let f : Perm (Fin 7) := swap 0 6 * swap 2 5 * swap 3 6 * swap 4 6
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_superbud_23_11 (hs : Pfaffian (attach (attach superbud 5 2 3) 0 2 2)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 8) := swap 3 7 * swap 4 6
  let b : Perm (Fin 8) := swap 1 5 * swap 3 7 * swap 4 6 * swap 5 6 * swap 6 7
  let c : Perm (Fin 8) := swap 0 3 * swap 1 3 * swap 3 6 * swap 4 6 * swap 5 7
  let d : Perm (Fin 8) := swap 3 7 * swap 4 6 * swap 5 6 * swap 6 7
  let e : Perm (Fin 8) := swap 1 5 * swap 3 6 * swap 4 5 * swap 5 7 * swap 6 7
  let f : Perm (Fin 8) := swap 0 3 * swap 1 3 * swap 3 7 * swap 4 6
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_superbud_23_41 (hs : Pfaffian (attach (attach superbud 5 2 3) 0 5 2)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 8) := swap 3 7 * swap 4 6
  let b : Perm (Fin 8) := swap 1 5 * swap 4 6 * swap 5 7
  let c : Perm (Fin 8) := swap 0 3 * swap 1 3 * swap 3 6 * swap 4 6 * swap 5 7
  let d : Perm (Fin 8) := swap 4 6 * swap 5 7
  let e : Perm (Fin 8) := swap 1 5 * swap 3 6 * swap 4 5 * swap 5 7 * swap 6 7
  let f : Perm (Fin 8) := swap 0 3 * swap 1 3 * swap 3 7 * swap 4 6
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_superbud_33_end0 (hs : Pfaffian (addEdge (attach superbud 5 3 3) 0 1)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 7) := swap 2 5 * swap 3 4 * swap 4 6 * swap 5 6
  let b : Perm (Fin 7) := swap 1 5 * swap 3 5 * swap 4 6
  let c : Perm (Fin 7) := swap 0 1 * swap 1 3 * swap 2 6 * swap 3 5 * swap 4 5 * swap 5 6
  let d : Perm (Fin 7) := swap 3 5 * swap 4 6
  let e : Perm (Fin 7) := swap 1 3 * swap 2 5 * swap 4 6
  let f : Perm (Fin 7) := swap 0 1 * swap 1 5 * swap 2 6 * swap 3 4 * swap 4 5
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_superbud_33_end2 (hs : Pfaffian (addEdge (attach superbud 5 3 3) 0 3)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 7) := swap 2 5 * swap 3 4 * swap 4 6 * swap 5 6
  let b : Perm (Fin 7) := swap 2 6 * swap 3 5 * swap 4 5 * swap 5 6
  let c : Perm (Fin 7) := swap 0 3 * swap 1 5 * swap 3 4 * swap 4 6
  let d : Perm (Fin 7) := swap 3 5 * swap 4 6
  let e : Perm (Fin 7) := swap 1 5 * swap 2 6 * swap 3 4
  let f : Perm (Fin 7) := swap 0 3 * swap 2 5 * swap 3 4 * swap 4 6
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_superbud_33_end5 (hs : Pfaffian (addEdge (attach superbud 5 3 3) 0 6)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 7) := swap 2 5 * swap 3 4 * swap 4 6 * swap 5 6
  let b : Perm (Fin 7) := swap 2 6 * swap 3 5 * swap 4 5 * swap 5 6
  let c : Perm (Fin 7) := swap 0 6 * swap 1 5 * swap 3 4
  let d : Perm (Fin 7) := swap 3 5 * swap 4 6
  let e : Perm (Fin 7) := swap 1 5 * swap 2 6 * swap 3 4
  let f : Perm (Fin 7) := swap 0 6 * swap 2 5 * swap 3 4
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_superbud_33_11 (hs : Pfaffian (attach (attach superbud 5 3 3) 0 2 2)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 8) := swap 3 7 * swap 4 6 * swap 5 6 * swap 6 7
  let b : Perm (Fin 8) := swap 1 5 * swap 3 7 * swap 4 6
  let c : Perm (Fin 8) := swap 0 3 * swap 1 3 * swap 3 6 * swap 4 5 * swap 5 7 * swap 6 7
  let d : Perm (Fin 8) := swap 3 6 * swap 4 5 * swap 5 7 * swap 6 7
  let e : Perm (Fin 8) := swap 1 5 * swap 3 7 * swap 4 6 * swap 5 6 * swap 6 7
  let f : Perm (Fin 8) := swap 0 3 * swap 1 3 * swap 3 7 * swap 4 6 * swap 5 7
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_superbud_33_41 (hs : Pfaffian (attach (attach superbud 5 3 3) 0 5 2)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 8) := swap 3 6 * swap 4 5 * swap 5 7 * swap 6 7
  let b : Perm (Fin 8) := swap 1 5 * swap 4 6 * swap 5 7
  let c : Perm (Fin 8) := swap 0 3 * swap 1 3 * swap 3 7 * swap 4 6 * swap 5 7
  let d : Perm (Fin 8) := swap 4 6 * swap 5 7
  let e : Perm (Fin 8) := swap 1 5 * swap 3 7 * swap 4 6
  let f : Perm (Fin 8) := swap 0 3 * swap 1 3 * swap 3 6 * swap 4 5 * swap 5 7 * swap 6 7
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_superbud_41_end0 (hs : Pfaffian (addEdge (attach superbud 5 4 1) 0 1)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 7) := swap 2 5 * swap 3 4 * swap 4 6 * swap 5 6
  let b : Perm (Fin 7) := swap 0 1 * swap 1 5 * swap 3 4 * swap 4 6 * swap 5 6
  let c : Perm (Fin 7) := swap 0 2 * swap 2 6 * swap 3 5 * swap 4 5 * swap 5 6
  let d : Perm (Fin 7) := swap 3 5 * swap 4 6
  let e : Perm (Fin 7) := swap 0 1 * swap 1 5 * swap 2 6 * swap 3 4
  let f : Perm (Fin 7) := swap 0 2 * swap 2 5 * swap 3 4 * swap 4 6 * swap 5 6
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_superbud_41_end4 (hs : Pfaffian (addEdge (attach superbud 5 4 1) 0 5)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 7) := swap 2 5 * swap 3 4 * swap 4 6 * swap 5 6
  let b : Perm (Fin 7) := swap 0 2 * swap 2 6 * swap 3 5 * swap 4 5 * swap 5 6
  let c : Perm (Fin 7) := swap 0 5 * swap 3 4 * swap 4 6 * swap 5 6
  let d : Perm (Fin 7) := swap 3 5 * swap 4 6
  let e : Perm (Fin 7) := swap 0 2 * swap 2 5 * swap 3 4 * swap 4 6 * swap 5 6
  let f : Perm (Fin 7) := swap 0 5 * swap 2 6 * swap 3 4
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_superbud_41_end5 (hs : Pfaffian (addEdge (attach superbud 5 4 1) 0 6)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 7) := swap 2 5 * swap 3 4 * swap 4 6 * swap 5 6
  let b : Perm (Fin 7) := swap 1 3 * swap 2 6 * swap 3 5
  let c : Perm (Fin 7) := swap 0 6 * swap 1 5 * swap 3 5 * swap 4 5 * swap 5 6
  let d : Perm (Fin 7) := swap 3 5 * swap 4 6
  let e : Perm (Fin 7) := swap 1 5 * swap 2 6 * swap 3 4
  let f : Perm (Fin 7) := swap 0 6 * swap 1 3 * swap 2 5 * swap 5 6
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_superbud_41_23 (hs : Pfaffian (attach (attach superbud 5 4 1) 0 3 4)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 8) := swap 3 7 * swap 4 6
  let b : Perm (Fin 8) := swap 1 3 * swap 3 7 * swap 4 6 * swap 5 6 * swap 6 7
  let c : Perm (Fin 8) := swap 0 5 * swap 1 5 * swap 4 6 * swap 5 7
  let d : Perm (Fin 8) := swap 4 6 * swap 5 7
  let e : Perm (Fin 8) := swap 1 3 * swap 3 7 * swap 4 6
  let f : Perm (Fin 8) := swap 0 5 * swap 1 5 * swap 3 7 * swap 4 6 * swap 5 6
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_superbud_41_33 (hs : Pfaffian (attach (attach superbud 5 4 1) 0 4 4)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 8) := swap 3 6 * swap 4 5 * swap 5 7 * swap 6 7
  let b : Perm (Fin 8) := swap 1 3 * swap 3 7 * swap 4 6 * swap 5 6 * swap 6 7
  let c : Perm (Fin 8) := swap 0 5 * swap 1 5 * swap 4 6 * swap 5 7
  let d : Perm (Fin 8) := swap 4 6 * swap 5 7
  let e : Perm (Fin 8) := swap 1 3 * swap 3 6 * swap 4 5 * swap 5 7 * swap 6 7
  let f : Perm (Fin 8) := swap 0 5 * swap 1 5 * swap 3 7 * swap 4 6 * swap 5 6
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_centerT_end0 (hs : Pfaffian (addEdge centerT 6 1)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 7) := swap 1 3 * swap 2 5 * swap 4 6
  let b : Perm (Fin 7) := swap 1 3 * swap 2 5 * swap 3 4 * swap 4 6 * swap 5 6
  let c : Perm (Fin 7) := swap 0 6 * swap 1 6 * swap 3 5
  let d : Perm (Fin 7) := swap 1 3 * swap 3 5 * swap 4 6
  let e : Perm (Fin 7) := swap 1 3 * swap 2 5 * swap 3 4 * swap 4 6
  let f : Perm (Fin 7) := swap 0 6 * swap 1 6 * swap 2 5 * swap 3 6 * swap 5 6
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_centerT_end2 (hs : Pfaffian (addEdge centerT 6 3)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 7) := swap 1 3 * swap 2 5 * swap 4 6
  let b : Perm (Fin 7) := swap 1 3 * swap 2 6 * swap 3 5
  let c : Perm (Fin 7) := swap 1 5 * swap 3 4 * swap 4 6
  let d : Perm (Fin 7) := swap 1 3 * swap 3 5 * swap 4 6
  let e : Perm (Fin 7) := swap 1 3 * swap 2 5 * swap 3 4 * swap 4 6 * swap 5 6
  let f : Perm (Fin 7) := swap 1 5 * swap 2 6 * swap 3 5 * swap 5 6
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_centerT_end4 (hs : Pfaffian (addEdge centerT 6 5)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 7) := swap 1 3 * swap 3 5 * swap 4 6
  let b : Perm (Fin 7) := swap 1 3 * swap 2 5 * swap 3 4 * swap 4 6 * swap 5 6
  let c : Perm (Fin 7) := swap 1 3 * swap 2 6 * swap 5 6
  let d : Perm (Fin 7) := swap 1 3 * swap 3 4 * swap 4 6 * swap 5 6
  let e : Perm (Fin 7) := swap 1 3 * swap 2 5 * swap 4 6
  let f : Perm (Fin 7) := swap 1 3 * swap 2 6 * swap 3 5
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_centerT_end5 (hs : Pfaffian (addEdge centerT 6 6)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 7) := swap 1 3 * swap 3 5 * swap 4 6
  let b : Perm (Fin 7) := swap 1 3 * swap 2 6 * swap 3 5
  let c : Perm (Fin 7) := swap 0 1 * swap 2 5 * swap 3 4
  let d : Perm (Fin 7) := swap 1 3 * swap 3 5
  let e : Perm (Fin 7) := swap 1 3 * swap 2 5 * swap 3 4 * swap 4 6 * swap 5 6
  let f : Perm (Fin 7) := swap 0 1 * swap 2 6 * swap 3 5 * swap 4 5 * swap 5 6
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_centerT_11_end0 (hs : Pfaffian (addEdge (attach centerT 6 2 2) 0 2)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 8) := swap 2 4 * swap 3 6 * swap 4 5 * swap 5 7 * swap 6 7
  let b : Perm (Fin 8) := swap 2 6 * swap 3 7 * swap 4 6
  let c : Perm (Fin 8) := swap 0 2 * swap 2 4 * swap 3 4 * swap 4 6 * swap 5 7
  let d : Perm (Fin 8) := swap 2 4 * swap 3 6 * swap 5 7
  let e : Perm (Fin 8) := swap 2 4 * swap 3 7 * swap 4 6
  let f : Perm (Fin 8) := swap 0 2 * swap 2 6 * swap 3 6 * swap 4 5 * swap 5 7 * swap 6 7
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_centerT_11_end2 (hs : Pfaffian (addEdge (attach centerT 6 2 2) 0 4)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 8) := swap 2 4 * swap 3 6 * swap 4 5 * swap 5 7 * swap 6 7
  let b : Perm (Fin 8) := swap 1 7 * swap 2 7 * swap 3 6 * swap 4 7 * swap 6 7
  let c : Perm (Fin 8) := swap 0 4 * swap 1 2 * swap 3 4 * swap 4 6 * swap 5 7
  let d : Perm (Fin 8) := swap 2 4 * swap 3 6 * swap 5 7
  let e : Perm (Fin 8) := swap 1 2 * swap 3 6 * swap 4 5 * swap 5 7 * swap 6 7
  let f : Perm (Fin 8) := swap 0 4 * swap 1 7 * swap 2 7 * swap 3 4 * swap 4 6 * swap 6 7
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_centerT_11_end4 (hs : Pfaffian (addEdge (attach centerT 6 2 2) 0 6)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 8) := swap 2 4 * swap 3 6 * swap 4 5 * swap 5 7 * swap 6 7
  let b : Perm (Fin 8) := swap 1 2 * swap 3 7 * swap 4 6 * swap 5 6 * swap 6 7
  let c : Perm (Fin 8) := swap 0 6 * swap 2 4 * swap 3 7 * swap 6 7
  let d : Perm (Fin 8) := swap 2 4 * swap 3 6 * swap 5 7
  let e : Perm (Fin 8) := swap 2 4 * swap 3 7 * swap 4 6
  let f : Perm (Fin 8) := swap 0 6 * swap 1 2 * swap 3 7 * swap 4 5 * swap 6 7
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_centerT_11_end5 (hs : Pfaffian (addEdge (attach centerT 6 2 2) 0 7)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 8) := swap 2 4 * swap 3 6 * swap 4 5 * swap 5 7 * swap 6 7
  let b : Perm (Fin 8) := swap 1 2 * swap 3 7 * swap 4 6 * swap 5 6 * swap 6 7
  let c : Perm (Fin 8) := swap 0 7 * swap 2 4 * swap 3 6
  let d : Perm (Fin 8) := swap 2 4 * swap 3 6 * swap 5 7
  let e : Perm (Fin 8) := swap 2 4 * swap 3 7 * swap 4 6
  let f : Perm (Fin 8) := swap 0 7 * swap 1 2 * swap 3 6 * swap 4 5
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_centerT_11_end6 (hs : Pfaffian (addEdge (attach centerT 6 2 2) 0 1)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 8) := swap 2 4 * swap 3 6 * swap 4 5 * swap 5 7 * swap 6 7
  let b : Perm (Fin 8) := swap 2 6 * swap 3 7 * swap 4 6
  let c : Perm (Fin 8) := swap 0 1 * swap 1 2 * swap 2 4 * swap 3 4 * swap 4 6 * swap 5 7
  let d : Perm (Fin 8) := swap 2 4 * swap 3 6 * swap 5 7
  let e : Perm (Fin 8) := swap 2 4 * swap 3 7 * swap 4 6
  let f : Perm (Fin 8) := swap 0 1 * swap 1 2 * swap 2 6 * swap 3 6 * swap 4 5 * swap 5 7 * swap 6 7
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_centerT_11_23 (hs : Pfaffian (attach (attach centerT 6 2 2) 0 4 5)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 9) := swap 3 5 * swap 4 8 * swap 5 7
  let b : Perm (Fin 9) := swap 1 4 * swap 3 5 * swap 5 7 * swap 6 8
  let c : Perm (Fin 9) := swap 0 6 * swap 1 6 * swap 3 5 * swap 4 7 * swap 6 8
  let d : Perm (Fin 9) := swap 3 5 * swap 4 7 * swap 6 8
  let e : Perm (Fin 9) := swap 1 4 * swap 3 5 * swap 4 8 * swap 5 7
  let f : Perm (Fin 9) := swap 0 6 * swap 1 6 * swap 3 5 * swap 4 6 * swap 5 7 * swap 6 8
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_centerT_11_33 (hs : Pfaffian (attach (attach centerT 6 2 2) 0 5 5)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 9) := swap 3 5 * swap 4 7 * swap 5 6 * swap 6 8 * swap 7 8
  let b : Perm (Fin 9) := swap 1 4 * swap 3 5 * swap 5 7 * swap 6 8
  let c : Perm (Fin 9) := swap 0 6 * swap 1 6 * swap 3 5 * swap 4 7 * swap 6 8
  let d : Perm (Fin 9) := swap 3 5 * swap 4 7 * swap 6 8
  let e : Perm (Fin 9) := swap 1 4 * swap 3 5 * swap 4 7 * swap 5 6 * swap 6 8 * swap 7 8
  let f : Perm (Fin 9) := swap 0 6 * swap 1 6 * swap 3 5 * swap 4 6 * swap 5 7 * swap 6 8
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_centerT_23_end0 (hs : Pfaffian (addEdge (attach centerT 6 3 4) 0 2)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 8) := swap 2 4 * swap 3 6 * swap 5 7
  let b : Perm (Fin 8) := swap 2 4 * swap 3 7 * swap 4 6
  let c : Perm (Fin 8) := swap 0 2 * swap 1 7 * swap 2 7 * swap 4 6
  let d : Perm (Fin 8) := swap 2 4 * swap 4 6 * swap 5 7
  let e : Perm (Fin 8) := swap 1 7 * swap 2 7 * swap 3 6 * swap 4 7 * swap 6 7
  let f : Perm (Fin 8) := swap 0 2 * swap 2 4 * swap 3 7 * swap 4 6 * swap 6 7
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_centerT_23_end2 (hs : Pfaffian (addEdge (attach centerT 6 3 4) 0 4)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 8) := swap 2 4 * swap 3 6 * swap 5 7
  let b : Perm (Fin 8) := swap 1 2 * swap 4 6 * swap 5 7
  let c : Perm (Fin 8) := swap 0 4 * swap 2 6 * swap 5 7
  let d : Perm (Fin 8) := swap 2 4 * swap 4 6 * swap 5 7
  let e : Perm (Fin 8) := swap 2 6 * swap 4 6 * swap 5 7
  let f : Perm (Fin 8) := swap 0 4 * swap 1 2 * swap 3 6 * swap 5 7
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_centerT_23_end4 (hs : Pfaffian (addEdge (attach centerT 6 3 4) 0 6)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 8) := swap 2 4 * swap 3 6 * swap 5 7
  let b : Perm (Fin 8) := swap 2 4 * swap 3 7 * swap 4 6
  let c : Perm (Fin 8) := swap 0 6 * swap 1 7 * swap 2 7 * swap 4 7 * swap 6 7
  let d : Perm (Fin 8) := swap 2 4 * swap 4 6 * swap 5 7
  let e : Perm (Fin 8) := swap 1 7 * swap 2 7 * swap 3 6 * swap 4 7 * swap 6 7
  let f : Perm (Fin 8) := swap 0 6 * swap 2 4 * swap 3 7 * swap 6 7
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_centerT_23_end5 (hs : Pfaffian (addEdge (attach centerT 6 3 4) 0 7)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 8) := swap 2 4 * swap 3 6 * swap 5 7
  let b : Perm (Fin 8) := swap 2 4 * swap 3 7 * swap 4 6
  let c : Perm (Fin 8) := swap 0 7 * swap 2 6 * swap 4 7 * swap 5 7
  let d : Perm (Fin 8) := swap 2 4 * swap 4 6 * swap 5 7
  let e : Perm (Fin 8) := swap 2 6 * swap 3 7 * swap 4 6 * swap 5 6 * swap 6 7
  let f : Perm (Fin 8) := swap 0 7 * swap 2 4 * swap 3 6 * swap 4 7 * swap 6 7
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_centerT_23_end6 (hs : Pfaffian (addEdge (attach centerT 6 3 4) 0 1)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 8) := swap 2 4 * swap 3 6 * swap 5 7
  let b : Perm (Fin 8) := swap 2 4 * swap 3 7 * swap 4 6
  let c : Perm (Fin 8) := swap 0 1 * swap 1 7 * swap 2 6 * swap 4 7 * swap 5 7
  let d : Perm (Fin 8) := swap 2 4 * swap 4 6 * swap 5 7
  let e : Perm (Fin 8) := swap 2 6 * swap 3 7 * swap 4 6 * swap 5 6 * swap 6 7
  let f : Perm (Fin 8) := swap 0 1 * swap 1 7 * swap 2 4 * swap 3 6 * swap 4 7 * swap 6 7
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_centerT_23_11 (hs : Pfaffian (attach (attach centerT 6 3 4) 0 3 3)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 9) := swap 3 5 * swap 4 8 * swap 5 7
  let b : Perm (Fin 9) := swap 1 6 * swap 3 5 * swap 4 7 * swap 6 8
  let c : Perm (Fin 9) := swap 0 4 * swap 1 4 * swap 3 5 * swap 4 7 * swap 5 7 * swap 6 8
  let d : Perm (Fin 9) := swap 3 5 * swap 4 7 * swap 6 8
  let e : Perm (Fin 9) := swap 1 6 * swap 3 5 * swap 4 7 * swap 5 6 * swap 6 8 * swap 7 8
  let f : Perm (Fin 9) := swap 0 4 * swap 1 4 * swap 3 5 * swap 4 8 * swap 5 7
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_centerT_23_41 (hs : Pfaffian (attach (attach centerT 6 3 4) 0 6 3)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 9) := swap 3 5 * swap 4 8 * swap 5 7
  let b : Perm (Fin 9) := swap 1 6 * swap 3 5 * swap 5 7 * swap 6 8
  let c : Perm (Fin 9) := swap 0 4 * swap 1 4 * swap 3 5 * swap 4 7 * swap 5 7 * swap 6 8
  let d : Perm (Fin 9) := swap 3 5 * swap 5 7 * swap 6 8
  let e : Perm (Fin 9) := swap 1 6 * swap 3 5 * swap 4 7 * swap 5 6 * swap 6 8 * swap 7 8
  let f : Perm (Fin 9) := swap 0 4 * swap 1 4 * swap 3 5 * swap 4 8 * swap 5 7
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_centerT_33_end0 (hs : Pfaffian (addEdge (attach centerT 6 4 4) 0 2)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 8) := swap 2 4 * swap 3 6 * swap 5 7
  let b : Perm (Fin 8) := swap 0 2 * swap 1 7 * swap 2 7 * swap 4 6 * swap 5 7
  let c : Perm (Fin 8) := swap 0 5 * swap 2 4 * swap 3 7 * swap 4 6
  let d : Perm (Fin 8) := swap 2 4 * swap 4 6 * swap 5 7
  let e : Perm (Fin 8) := swap 0 2 * swap 2 4 * swap 3 7 * swap 4 6 * swap 5 6 * swap 6 7
  let f : Perm (Fin 8) := swap 0 5 * swap 1 7 * swap 2 7 * swap 3 6 * swap 4 7 * swap 6 7
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_centerT_33_end2 (hs : Pfaffian (addEdge (attach centerT 6 4 4) 0 4)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 8) := swap 2 4 * swap 3 6 * swap 5 7
  let b : Perm (Fin 8) := swap 1 2 * swap 4 6 * swap 5 7
  let c : Perm (Fin 8) := swap 0 4 * swap 2 6 * swap 4 5 * swap 5 7
  let d : Perm (Fin 8) := swap 2 4 * swap 4 6 * swap 5 7
  let e : Perm (Fin 8) := swap 2 6 * swap 4 6 * swap 5 7
  let f : Perm (Fin 8) := swap 0 4 * swap 1 2 * swap 3 6 * swap 4 5 * swap 5 7
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_centerT_33_end4 (hs : Pfaffian (addEdge (attach centerT 6 4 4) 0 6)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 8) := swap 2 4 * swap 3 6 * swap 5 7
  let b : Perm (Fin 8) := swap 0 5 * swap 2 4 * swap 3 7 * swap 4 6
  let c : Perm (Fin 8) := swap 0 6 * swap 1 7 * swap 2 7 * swap 4 7 * swap 5 6 * swap 6 7
  let d : Perm (Fin 8) := swap 2 4 * swap 4 6 * swap 5 7
  let e : Perm (Fin 8) := swap 0 5 * swap 1 7 * swap 2 7 * swap 3 6 * swap 4 7 * swap 6 7
  let f : Perm (Fin 8) := swap 0 6 * swap 2 4 * swap 3 7 * swap 5 6 * swap 6 7
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_centerT_33_end5 (hs : Pfaffian (addEdge (attach centerT 6 4 4) 0 7)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 8) := swap 2 4 * swap 3 6 * swap 5 7
  let b : Perm (Fin 8) := swap 1 2 * swap 4 6 * swap 5 7
  let c : Perm (Fin 8) := swap 0 7 * swap 2 6 * swap 4 5
  let d : Perm (Fin 8) := swap 2 4 * swap 4 6 * swap 5 7
  let e : Perm (Fin 8) := swap 2 6 * swap 4 6 * swap 5 7
  let f : Perm (Fin 8) := swap 0 7 * swap 1 2 * swap 3 6 * swap 4 5
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_centerT_33_end6 (hs : Pfaffian (addEdge (attach centerT 6 4 4) 0 1)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 8) := swap 2 4 * swap 3 6 * swap 5 7
  let b : Perm (Fin 8) := swap 0 1 * swap 1 7 * swap 2 4 * swap 3 6 * swap 4 5 * swap 5 7 * swap 6 7
  let c : Perm (Fin 8) := swap 0 5 * swap 1 2 * swap 4 6 * swap 5 7
  let d : Perm (Fin 8) := swap 2 4 * swap 4 6 * swap 5 7
  let e : Perm (Fin 8) := swap 0 1 * swap 1 2 * swap 2 4 * swap 3 6 * swap 4 5 * swap 5 7
  let f : Perm (Fin 8) := swap 0 5 * swap 1 7 * swap 2 7 * swap 3 6 * swap 4 7 * swap 6 7
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_centerT_33_11 (hs : Pfaffian (attach (attach centerT 6 4 4) 0 3 3)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 9) := swap 3 5 * swap 4 7 * swap 5 6 * swap 6 8 * swap 7 8
  let b : Perm (Fin 9) := swap 1 6 * swap 3 5 * swap 4 7 * swap 6 8
  let c : Perm (Fin 9) := swap 0 4 * swap 1 4 * swap 3 5 * swap 4 8 * swap 5 7 * swap 6 8
  let d : Perm (Fin 9) := swap 3 5 * swap 4 7 * swap 6 8
  let e : Perm (Fin 9) := swap 1 6 * swap 3 5 * swap 4 8 * swap 5 7
  let f : Perm (Fin 9) := swap 0 4 * swap 1 4 * swap 3 5 * swap 4 7 * swap 5 6 * swap 6 8 * swap 7 8
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_centerT_33_41 (hs : Pfaffian (attach (attach centerT 6 4 4) 0 6 3)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 9) := swap 3 5 * swap 4 7 * swap 5 6 * swap 6 8 * swap 7 8
  let b : Perm (Fin 9) := swap 1 6 * swap 3 5 * swap 5 7 * swap 6 8
  let c : Perm (Fin 9) := swap 0 4 * swap 1 4 * swap 3 5 * swap 4 8 * swap 5 7 * swap 6 8
  let d : Perm (Fin 9) := swap 3 5 * swap 5 7 * swap 6 8
  let e : Perm (Fin 9) := swap 1 6 * swap 3 5 * swap 4 8 * swap 5 7
  let f : Perm (Fin 9) := swap 0 4 * swap 1 4 * swap 3 5 * swap 4 7 * swap 5 6 * swap 6 8 * swap 7 8
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_centerT_41_end0 (hs : Pfaffian (addEdge (attach centerT 6 5 2) 0 2)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 8) := swap 2 4 * swap 3 6 * swap 4 5 * swap 5 7 * swap 6 7
  let b : Perm (Fin 8) := swap 2 6 * swap 4 6 * swap 5 7
  let c : Perm (Fin 8) := swap 0 2 * swap 1 7 * swap 2 7 * swap 4 6
  let d : Perm (Fin 8) := swap 2 4 * swap 4 6 * swap 5 7
  let e : Perm (Fin 8) := swap 1 7 * swap 2 7 * swap 3 6 * swap 4 7 * swap 6 7
  let f : Perm (Fin 8) := swap 0 2 * swap 2 6 * swap 4 5 * swap 5 7 * swap 6 7
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_centerT_41_end2 (hs : Pfaffian (addEdge (attach centerT 6 5 2) 0 4)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 8) := swap 2 4 * swap 3 6 * swap 4 5 * swap 5 7 * swap 6 7
  let b : Perm (Fin 8) := swap 2 6 * swap 4 6 * swap 5 7
  let c : Perm (Fin 8) := swap 0 4 * swap 1 7 * swap 2 7 * swap 4 6 * swap 6 7
  let d : Perm (Fin 8) := swap 2 4 * swap 4 6 * swap 5 7
  let e : Perm (Fin 8) := swap 1 7 * swap 2 7 * swap 3 6 * swap 4 7 * swap 6 7
  let f : Perm (Fin 8) := swap 0 4 * swap 2 6 * swap 4 5 * swap 5 7
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_centerT_41_end4 (hs : Pfaffian (addEdge (attach centerT 6 5 2) 0 6)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 8) := swap 2 4 * swap 3 6 * swap 4 5 * swap 5 7 * swap 6 7
  let b : Perm (Fin 8) := swap 1 2 * swap 3 7 * swap 4 6
  let c : Perm (Fin 8) := swap 0 6 * swap 1 7 * swap 2 7 * swap 4 7 * swap 5 7
  let d : Perm (Fin 8) := swap 2 4 * swap 4 6 * swap 5 7
  let e : Perm (Fin 8) := swap 1 7 * swap 2 7 * swap 3 6 * swap 4 7 * swap 6 7
  let f : Perm (Fin 8) := swap 0 6 * swap 1 2 * swap 3 7 * swap 4 5
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_centerT_41_end5 (hs : Pfaffian (addEdge (attach centerT 6 5 2) 0 7)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 8) := swap 2 4 * swap 3 6 * swap 4 5 * swap 5 7 * swap 6 7
  let b : Perm (Fin 8) := swap 2 4 * swap 3 7 * swap 4 6
  let c : Perm (Fin 8) := swap 0 7 * swap 2 6 * swap 4 6 * swap 5 6 * swap 6 7
  let d : Perm (Fin 8) := swap 2 4 * swap 4 6 * swap 5 7
  let e : Perm (Fin 8) := swap 2 6 * swap 3 7 * swap 4 5
  let f : Perm (Fin 8) := swap 0 7 * swap 2 4 * swap 3 6 * swap 6 7
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_centerT_41_end6 (hs : Pfaffian (addEdge (attach centerT 6 5 2) 0 1)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 8) := swap 2 4 * swap 3 6 * swap 4 5 * swap 5 7 * swap 6 7
  let b : Perm (Fin 8) := swap 2 4 * swap 3 7 * swap 4 6
  let c : Perm (Fin 8) := swap 0 1 * swap 1 7 * swap 2 6 * swap 4 6 * swap 5 6 * swap 6 7
  let d : Perm (Fin 8) := swap 2 4 * swap 4 6 * swap 5 7
  let e : Perm (Fin 8) := swap 2 6 * swap 3 7 * swap 4 5
  let f : Perm (Fin 8) := swap 0 1 * swap 1 7 * swap 2 4 * swap 3 6 * swap 6 7
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_centerT_41_23 (hs : Pfaffian (attach (attach centerT 6 5 2) 0 4 5)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 9) := swap 3 5 * swap 4 8 * swap 5 7
  let b : Perm (Fin 9) := swap 1 4 * swap 3 5 * swap 4 7 * swap 6 8
  let c : Perm (Fin 9) := swap 0 6 * swap 1 6 * swap 3 5 * swap 5 7 * swap 6 8
  let d : Perm (Fin 9) := swap 3 5 * swap 5 7 * swap 6 8
  let e : Perm (Fin 9) := swap 1 4 * swap 3 5 * swap 4 8 * swap 5 7
  let f : Perm (Fin 9) := swap 0 6 * swap 1 6 * swap 3 5 * swap 4 7 * swap 6 8 * swap 7 8
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_centerT_41_33 (hs : Pfaffian (attach (attach centerT 6 5 2) 0 5 5)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 9) := swap 3 5 * swap 4 7 * swap 5 6 * swap 6 8 * swap 7 8
  let b : Perm (Fin 9) := swap 1 4 * swap 3 5 * swap 4 7 * swap 6 8
  let c : Perm (Fin 9) := swap 0 6 * swap 1 6 * swap 3 5 * swap 5 7 * swap 6 8
  let d : Perm (Fin 9) := swap 3 5 * swap 5 7 * swap 6 8
  let e : Perm (Fin 9) := swap 1 4 * swap 3 5 * swap 4 7 * swap 5 6 * swap 6 8 * swap 7 8
  let f : Perm (Fin 9) := swap 0 6 * swap 1 6 * swap 3 5 * swap 4 7 * swap 6 8 * swap 7 8
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_sideT_end0 (hs : Pfaffian (addEdge sideT 6 1)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 7) := swap 2 5 * swap 3 4 * swap 4 6 * swap 5 6
  let b : Perm (Fin 7) := swap 2 6 * swap 3 5 * swap 4 5 * swap 5 6
  let c : Perm (Fin 7) := swap 0 6 * swap 1 6 * swap 3 5
  let d : Perm (Fin 7) := swap 3 5 * swap 4 6
  let e : Perm (Fin 7) := swap 2 6 * swap 3 5
  let f : Perm (Fin 7) := swap 0 6 * swap 1 6 * swap 2 5 * swap 3 4
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_sideT_end2 (hs : Pfaffian (addEdge sideT 6 3)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 7) := swap 2 5 * swap 3 4 * swap 4 6
  let b : Perm (Fin 7) := swap 1 5 * swap 3 5 * swap 4 6
  let c : Perm (Fin 7) := swap 0 3 * swap 1 3 * swap 3 5 * swap 4 6
  let d : Perm (Fin 7) := swap 3 5 * swap 4 6
  let e : Perm (Fin 7) := swap 1 5 * swap 3 4 * swap 4 6
  let f : Perm (Fin 7) := swap 0 3 * swap 1 3 * swap 2 5 * swap 4 6
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_sideT_end4 (hs : Pfaffian (addEdge sideT 6 5)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 7) := swap 3 5 * swap 4 6
  let b : Perm (Fin 7) := swap 2 5 * swap 3 4 * swap 4 6 * swap 5 6
  let c : Perm (Fin 7) := swap 0 3 * swap 1 3 * swap 2 6 * swap 5 6
  let d : Perm (Fin 7) := swap 3 4 * swap 4 6 * swap 5 6
  let e : Perm (Fin 7) := swap 2 6 * swap 3 5
  let f : Perm (Fin 7) := swap 0 3 * swap 1 3 * swap 2 5 * swap 4 6
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_sideT_end5 (hs : Pfaffian (addEdge sideT 6 6)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 7) := swap 3 5 * swap 4 6
  let b : Perm (Fin 7) := swap 2 5 * swap 3 4
  let c : Perm (Fin 7) := swap 2 6 * swap 3 5
  let d : Perm (Fin 7) := swap 3 5
  let e : Perm (Fin 7) := swap 2 5 * swap 3 4 * swap 4 6 * swap 5 6
  let f : Perm (Fin 7) := swap 2 6 * swap 3 5 * swap 4 5 * swap 5 6
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_sideT_end6 (hs : Pfaffian (addEdge sideT 6 0)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 7) := swap 2 5 * swap 3 4 * swap 4 6 * swap 5 6
  let b : Perm (Fin 7) := swap 2 6 * swap 3 5 * swap 4 5 * swap 5 6
  let c : Perm (Fin 7) := swap 0 3 * swap 1 5 * swap 3 4 * swap 4 6
  let d : Perm (Fin 7) := swap 3 5 * swap 4 6
  let e : Perm (Fin 7) := swap 1 5 * swap 2 6 * swap 3 4
  let f : Perm (Fin 7) := swap 0 3 * swap 2 5 * swap 3 4 * swap 4 6
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_sideT_11_end0 (hs : Pfaffian (addEdge (attach sideT 6 2 2) 0 2)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 8) := swap 3 7 * swap 4 6 * swap 5 6 * swap 6 7
  let b : Perm (Fin 8) := swap 1 4 * swap 2 4 * swap 3 6 * swap 5 7
  let c : Perm (Fin 8) := swap 0 2 * swap 2 6 * swap 3 6 * swap 4 5 * swap 5 7 * swap 6 7
  let d : Perm (Fin 8) := swap 3 6 * swap 4 5 * swap 5 7 * swap 6 7
  let e : Perm (Fin 8) := swap 2 6 * swap 3 7 * swap 4 6 * swap 5 6 * swap 6 7
  let f : Perm (Fin 8) := swap 0 2 * swap 1 4 * swap 2 4 * swap 3 4 * swap 4 6 * swap 5 7
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_sideT_11_end2 (hs : Pfaffian (addEdge (attach sideT 6 2 2) 0 4)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 8) := swap 3 7 * swap 4 6 * swap 5 6 * swap 6 7
  let b : Perm (Fin 8) := swap 1 7 * swap 2 7 * swap 3 6 * swap 4 7 * swap 6 7
  let c : Perm (Fin 8) := swap 0 4 * swap 2 6 * swap 3 4 * swap 4 5 * swap 5 7
  let d : Perm (Fin 8) := swap 3 6 * swap 4 5 * swap 5 7 * swap 6 7
  let e : Perm (Fin 8) := swap 2 6 * swap 3 7 * swap 4 6 * swap 5 6 * swap 6 7
  let f : Perm (Fin 8) := swap 0 4 * swap 1 7 * swap 2 7 * swap 3 4 * swap 4 6 * swap 6 7
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_sideT_11_end4 (hs : Pfaffian (addEdge (attach sideT 6 2 2) 0 6)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 8) := swap 3 7 * swap 4 6 * swap 5 6 * swap 6 7
  let b : Perm (Fin 8) := swap 0 3 * swap 3 6 * swap 4 5 * swap 5 7 * swap 6 7
  let c : Perm (Fin 8) := swap 0 6 * swap 3 6 * swap 4 5 * swap 5 7 * swap 6 7
  let d : Perm (Fin 8) := swap 3 6 * swap 4 5 * swap 5 7 * swap 6 7
  let e : Perm (Fin 8) := swap 0 3 * swap 4 6 * swap 5 7
  let f : Perm (Fin 8) := swap 0 6 * swap 3 7 * swap 4 5 * swap 6 7
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_sideT_11_end5 (hs : Pfaffian (addEdge (attach sideT 6 2 2) 0 7)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 8) := swap 3 7 * swap 4 6
  let b : Perm (Fin 8) := swap 1 4 * swap 2 4 * swap 3 6 * swap 5 7
  let c : Perm (Fin 8) := swap 0 7 * swap 3 6 * swap 4 5
  let d : Perm (Fin 8) := swap 3 6 * swap 4 5 * swap 5 7 * swap 6 7
  let e : Perm (Fin 8) := swap 3 7 * swap 4 6 * swap 5 6 * swap 6 7
  let f : Perm (Fin 8) := swap 0 7 * swap 1 4 * swap 2 4 * swap 3 6
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_sideT_11_23 (hs : Pfaffian (attach (attach sideT 6 2 2) 0 4 5)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 9) := swap 4 8 * swap 5 7
  let b : Perm (Fin 9) := swap 1 4 * swap 5 7 * swap 6 8
  let c : Perm (Fin 9) := swap 0 6 * swap 1 6 * swap 4 8 * swap 5 7 * swap 6 7 * swap 7 8
  let d : Perm (Fin 9) := swap 4 8 * swap 5 7 * swap 6 7 * swap 7 8
  let e : Perm (Fin 9) := swap 1 4 * swap 4 8 * swap 5 7
  let f : Perm (Fin 9) := swap 0 6 * swap 1 6 * swap 4 6 * swap 5 7 * swap 6 8
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_sideT_11_33 (hs : Pfaffian (attach (attach sideT 6 2 2) 0 5 5)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 9) := swap 4 8 * swap 5 7 * swap 6 7 * swap 7 8
  let b : Perm (Fin 9) := swap 1 4 * swap 4 7 * swap 5 6 * swap 6 8 * swap 7 8
  let c : Perm (Fin 9) := swap 0 6 * swap 1 6 * swap 4 6 * swap 5 7 * swap 6 8
  let d : Perm (Fin 9) := swap 4 7 * swap 5 6 * swap 6 8 * swap 7 8
  let e : Perm (Fin 9) := swap 1 4 * swap 5 7 * swap 6 8
  let f : Perm (Fin 9) := swap 0 6 * swap 1 6 * swap 4 8 * swap 5 7 * swap 6 7 * swap 7 8
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_sideT_23_end0 (hs : Pfaffian (addEdge (attach sideT 6 3 4) 0 2)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 8) := swap 3 7 * swap 4 6 * swap 5 6 * swap 6 7
  let b : Perm (Fin 8) := swap 1 4 * swap 2 4 * swap 4 6 * swap 5 7
  let c : Perm (Fin 8) := swap 0 2 * swap 1 7 * swap 2 7 * swap 4 6
  let d : Perm (Fin 8) := swap 4 6 * swap 5 7
  let e : Perm (Fin 8) := swap 1 7 * swap 2 7 * swap 4 6 * swap 5 6 * swap 6 7
  let f : Perm (Fin 8) := swap 0 2 * swap 1 4 * swap 2 4 * swap 3 7 * swap 4 6 * swap 6 7
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_sideT_23_end2 (hs : Pfaffian (addEdge (attach sideT 6 3 4) 0 4)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 8) := swap 3 7 * swap 4 6 * swap 5 6 * swap 6 7
  let b : Perm (Fin 8) := swap 0 4 * swap 2 6 * swap 5 7
  let c : Perm (Fin 8) := swap 0 5 * swap 3 6 * swap 4 5 * swap 5 7 * swap 6 7
  let d : Perm (Fin 8) := swap 4 6 * swap 5 7
  let e : Perm (Fin 8) := swap 0 4 * swap 3 6 * swap 5 7
  let f : Perm (Fin 8) := swap 0 5 * swap 2 6 * swap 3 7 * swap 4 5
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_sideT_23_end4 (hs : Pfaffian (addEdge (attach sideT 6 3 4) 0 6)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 8) := swap 3 7 * swap 4 6 * swap 5 6 * swap 6 7
  let b : Perm (Fin 8) := swap 1 4 * swap 2 4 * swap 4 6 * swap 5 7
  let c : Perm (Fin 8) := swap 0 6 * swap 1 7 * swap 2 7 * swap 4 7 * swap 6 7
  let d : Perm (Fin 8) := swap 4 6 * swap 5 7
  let e : Perm (Fin 8) := swap 1 7 * swap 2 7 * swap 4 6 * swap 5 6 * swap 6 7
  let f : Perm (Fin 8) := swap 0 6 * swap 1 4 * swap 2 4 * swap 3 7 * swap 6 7
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_sideT_23_end5 (hs : Pfaffian (addEdge (attach sideT 6 3 4) 0 7)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 8) := swap 3 7 * swap 4 6 * swap 5 6 * swap 6 7
  let b : Perm (Fin 8) := swap 0 5 * swap 3 6 * swap 4 5 * swap 5 7 * swap 6 7
  let c : Perm (Fin 8) := swap 0 7 * swap 2 6 * swap 4 7 * swap 5 7
  let d : Perm (Fin 8) := swap 4 6 * swap 5 7
  let e : Perm (Fin 8) := swap 0 5 * swap 2 6 * swap 3 7 * swap 4 5
  let f : Perm (Fin 8) := swap 0 7 * swap 3 6 * swap 4 7 * swap 5 7
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_sideT_23_end6 (hs : Pfaffian (addEdge (attach sideT 6 3 4) 0 1)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 8) := swap 3 7 * swap 4 6 * swap 5 6 * swap 6 7
  let b : Perm (Fin 8) := swap 1 4 * swap 2 4 * swap 4 6 * swap 5 7
  let c : Perm (Fin 8) := swap 0 1 * swap 1 7 * swap 4 6
  let d : Perm (Fin 8) := swap 4 6 * swap 5 7
  let e : Perm (Fin 8) := swap 1 7 * swap 2 7 * swap 4 6 * swap 5 6 * swap 6 7
  let f : Perm (Fin 8) := swap 0 1 * swap 1 4 * swap 3 7 * swap 4 6 * swap 6 7
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_sideT_23_11 (hs : Pfaffian (attach (attach sideT 6 3 4) 0 3 3)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 9) := swap 4 8 * swap 5 7
  let b : Perm (Fin 9) := swap 1 6 * swap 4 8 * swap 5 7 * swap 6 7 * swap 7 8
  let c : Perm (Fin 9) := swap 0 4 * swap 1 4 * swap 4 7 * swap 5 7 * swap 6 8
  let d : Perm (Fin 9) := swap 4 8 * swap 5 7 * swap 6 7 * swap 7 8
  let e : Perm (Fin 9) := swap 1 6 * swap 4 7 * swap 5 6 * swap 6 8 * swap 7 8
  let f : Perm (Fin 9) := swap 0 4 * swap 1 4 * swap 4 8 * swap 5 7
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_sideT_23_41 (hs : Pfaffian (attach (attach sideT 6 3 4) 0 6 3)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 9) := swap 4 8 * swap 5 7
  let b : Perm (Fin 9) := swap 1 6 * swap 5 7 * swap 6 8
  let c : Perm (Fin 9) := swap 0 4 * swap 1 4 * swap 4 7 * swap 5 7 * swap 6 8
  let d : Perm (Fin 9) := swap 5 7 * swap 6 8
  let e : Perm (Fin 9) := swap 1 6 * swap 4 7 * swap 5 6 * swap 6 8 * swap 7 8
  let f : Perm (Fin 9) := swap 0 4 * swap 1 4 * swap 4 8 * swap 5 7
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_sideT_33_end0 (hs : Pfaffian (addEdge (attach sideT 6 4 4) 0 2)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 8) := swap 3 6 * swap 4 5 * swap 5 7 * swap 6 7
  let b : Perm (Fin 8) := swap 2 6 * swap 4 6 * swap 5 7
  let c : Perm (Fin 8) := swap 0 2 * swap 1 4 * swap 2 4 * swap 3 7 * swap 4 6 * swap 5 6 * swap 6 7
  let d : Perm (Fin 8) := swap 4 6 * swap 5 7
  let e : Perm (Fin 8) := swap 1 4 * swap 2 4 * swap 3 6 * swap 5 7
  let f : Perm (Fin 8) := swap 0 2 * swap 2 6 * swap 3 7 * swap 4 5 * swap 5 6
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_sideT_33_end2 (hs : Pfaffian (addEdge (attach sideT 6 4 4) 0 4)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 8) := swap 3 6 * swap 4 5 * swap 5 7 * swap 6 7
  let b : Perm (Fin 8) := swap 3 7 * swap 4 6 * swap 5 6 * swap 6 7
  let c : Perm (Fin 8) := swap 0 4 * swap 2 6 * swap 4 5 * swap 5 7
  let d : Perm (Fin 8) := swap 4 6 * swap 5 7
  let e : Perm (Fin 8) := swap 2 6 * swap 3 7 * swap 4 5
  let f : Perm (Fin 8) := swap 0 4 * swap 3 6 * swap 4 5 * swap 5 7
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_sideT_33_end4 (hs : Pfaffian (addEdge (attach sideT 6 4 4) 0 6)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 8) := swap 3 6 * swap 4 5 * swap 5 7 * swap 6 7
  let b : Perm (Fin 8) := swap 3 7 * swap 4 6 * swap 5 6 * swap 6 7
  let c : Perm (Fin 8) := swap 0 6 * swap 1 7 * swap 2 7 * swap 4 7 * swap 5 6 * swap 6 7
  let d : Perm (Fin 8) := swap 4 6 * swap 5 7
  let e : Perm (Fin 8) := swap 1 7 * swap 2 7 * swap 3 6 * swap 4 7 * swap 5 7
  let f : Perm (Fin 8) := swap 0 6 * swap 3 7 * swap 4 5 * swap 5 6
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_sideT_33_end5 (hs : Pfaffian (addEdge (attach sideT 6 4 4) 0 7)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 8) := swap 3 6 * swap 4 5 * swap 5 7 * swap 6 7
  let b : Perm (Fin 8) := swap 3 7 * swap 4 6 * swap 5 6 * swap 6 7
  let c : Perm (Fin 8) := swap 0 7 * swap 2 6 * swap 4 5
  let d : Perm (Fin 8) := swap 4 6 * swap 5 7
  let e : Perm (Fin 8) := swap 2 6 * swap 3 7 * swap 4 5
  let f : Perm (Fin 8) := swap 0 7 * swap 3 6 * swap 4 5
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_sideT_33_end6 (hs : Pfaffian (addEdge (attach sideT 6 4 4) 0 1)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 8) := swap 3 6 * swap 4 5 * swap 5 7 * swap 6 7
  let b : Perm (Fin 8) := swap 3 7 * swap 4 6 * swap 5 6 * swap 6 7
  let c : Perm (Fin 8) := swap 0 1 * swap 1 4 * swap 2 6 * swap 4 5 * swap 5 7
  let d : Perm (Fin 8) := swap 4 6 * swap 5 7
  let e : Perm (Fin 8) := swap 2 6 * swap 3 7 * swap 4 5
  let f : Perm (Fin 8) := swap 0 1 * swap 1 4 * swap 3 6 * swap 4 5 * swap 5 7
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_sideT_33_11 (hs : Pfaffian (attach (attach sideT 6 4 4) 0 3 3)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 9) := swap 4 8 * swap 5 7 * swap 6 7 * swap 7 8
  let b : Perm (Fin 9) := swap 1 6 * swap 4 8 * swap 5 7
  let c : Perm (Fin 9) := swap 0 4 * swap 1 4 * swap 4 7 * swap 5 6 * swap 6 8 * swap 7 8
  let d : Perm (Fin 9) := swap 4 7 * swap 5 6 * swap 6 8 * swap 7 8
  let e : Perm (Fin 9) := swap 1 6 * swap 4 8 * swap 5 7 * swap 6 7 * swap 7 8
  let f : Perm (Fin 9) := swap 0 4 * swap 1 4 * swap 4 8 * swap 5 7 * swap 6 8
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_sideT_33_41 (hs : Pfaffian (attach (attach sideT 6 4 4) 0 6 3)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 9) := swap 4 7 * swap 5 6 * swap 6 8 * swap 7 8
  let b : Perm (Fin 9) := swap 1 6 * swap 5 7 * swap 6 8
  let c : Perm (Fin 9) := swap 0 4 * swap 1 4 * swap 4 8 * swap 5 7 * swap 6 8
  let d : Perm (Fin 9) := swap 5 7 * swap 6 8
  let e : Perm (Fin 9) := swap 1 6 * swap 4 8 * swap 5 7
  let f : Perm (Fin 9) := swap 0 4 * swap 1 4 * swap 4 7 * swap 5 6 * swap 6 8 * swap 7 8
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_sideT_41_end0 (hs : Pfaffian (addEdge (attach sideT 6 5 2) 0 2)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 8) := swap 3 6 * swap 4 5 * swap 5 7 * swap 6 7
  let b : Perm (Fin 8) := swap 2 6 * swap 4 6 * swap 5 7
  let c : Perm (Fin 8) := swap 0 2 * swap 1 7 * swap 2 7 * swap 4 6
  let d : Perm (Fin 8) := swap 4 6 * swap 5 7
  let e : Perm (Fin 8) := swap 1 7 * swap 2 7 * swap 3 6 * swap 4 7 * swap 6 7
  let f : Perm (Fin 8) := swap 0 2 * swap 2 6 * swap 4 5 * swap 5 7 * swap 6 7
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_sideT_41_end2 (hs : Pfaffian (addEdge (attach sideT 6 5 2) 0 4)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 8) := swap 3 6 * swap 4 5 * swap 5 7 * swap 6 7
  let b : Perm (Fin 8) := swap 2 6 * swap 4 6 * swap 5 7
  let c : Perm (Fin 8) := swap 0 4 * swap 1 7 * swap 2 7 * swap 4 6 * swap 6 7
  let d : Perm (Fin 8) := swap 4 6 * swap 5 7
  let e : Perm (Fin 8) := swap 1 7 * swap 2 7 * swap 3 6 * swap 4 7 * swap 6 7
  let f : Perm (Fin 8) := swap 0 4 * swap 2 6 * swap 4 5 * swap 5 7
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_sideT_41_end4 (hs : Pfaffian (addEdge (attach sideT 6 5 2) 0 6)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 8) := swap 3 6 * swap 4 5 * swap 5 7 * swap 6 7
  let b : Perm (Fin 8) := swap 3 7 * swap 4 6
  let c : Perm (Fin 8) := swap 0 6 * swap 1 7 * swap 2 7 * swap 4 7 * swap 5 7
  let d : Perm (Fin 8) := swap 4 6 * swap 5 7
  let e : Perm (Fin 8) := swap 1 7 * swap 2 7 * swap 3 6 * swap 4 7 * swap 6 7
  let f : Perm (Fin 8) := swap 0 6 * swap 3 7 * swap 4 5
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_sideT_41_end5 (hs : Pfaffian (addEdge (attach sideT 6 5 2) 0 7)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 8) := swap 3 6 * swap 4 5 * swap 5 7 * swap 6 7
  let b : Perm (Fin 8) := swap 1 4 * swap 2 4 * swap 3 7 * swap 4 6
  let c : Perm (Fin 8) := swap 0 7 * swap 2 6 * swap 4 6 * swap 5 6 * swap 6 7
  let d : Perm (Fin 8) := swap 4 6 * swap 5 7
  let e : Perm (Fin 8) := swap 2 6 * swap 3 7 * swap 4 5
  let f : Perm (Fin 8) := swap 0 7 * swap 1 4 * swap 2 4 * swap 3 6 * swap 6 7
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_sideT_41_23 (hs : Pfaffian (attach (attach sideT 6 5 2) 0 4 5)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 9) := swap 4 8 * swap 5 7
  let b : Perm (Fin 9) := swap 1 4 * swap 4 8 * swap 5 7 * swap 6 7 * swap 7 8
  let c : Perm (Fin 9) := swap 0 6 * swap 1 6 * swap 5 7 * swap 6 8
  let d : Perm (Fin 9) := swap 5 7 * swap 6 8
  let e : Perm (Fin 9) := swap 1 4 * swap 4 8 * swap 5 7
  let f : Perm (Fin 9) := swap 0 6 * swap 1 6 * swap 4 8 * swap 5 7 * swap 6 7
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_sideT_41_33 (hs : Pfaffian (attach (attach sideT 6 5 2) 0 5 5)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 9) := swap 4 7 * swap 5 6 * swap 6 8 * swap 7 8
  let b : Perm (Fin 9) := swap 1 4 * swap 4 8 * swap 5 7 * swap 6 7 * swap 7 8
  let c : Perm (Fin 9) := swap 0 6 * swap 1 6 * swap 5 7 * swap 6 8
  let d : Perm (Fin 9) := swap 5 7 * swap 6 8
  let e : Perm (Fin 9) := swap 1 4 * swap 4 7 * swap 5 6 * swap 6 8 * swap 7 8
  let f : Perm (Fin 9) := swap 0 6 * swap 1 6 * swap 4 8 * swap 5 7 * swap 6 7
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

end Extension

namespace Extension
open Bud

lemma keep_superbud_end0_at0
    (h : Copy g (attach superbud 5 0 0)) : First g := by
  exact .inl h

lemma keep_superbud_end0_at2
    (h : Copy g (attach superbud 5 2 0)) : First g := by
  exact .inr h

lemma keep_superbud_end0_at4
    (h : Copy g (attach superbud 5 4 0)) : First g := by
  obtain ⟨M,u⟩ := h
  exact .inr (relabel_model (s := side) u (swap 2 4 * swap 3 5) (swap 2 4 * swap 3 5) (by decide))

lemma keep_superbud_end0 (dc : Subcubic g)
    (h : EndAt g superbud 5 0 (Heavy superbud 0)) : First g := by
  obtain ⟨i,f,m⟩ := h.split dc {0,2,4,5} (by decide) (by decide)
  have choices : ∀ i, superbud i 0 → i = 0 ∨ i = 2 ∨ i = 4 := by decide
  rcases choices i f with rfl|rfl|rfl
  · exact keep_superbud_end0_at0 m
  · exact keep_superbud_end0_at2 m
  · exact keep_superbud_end0_at4 m

lemma keep_superbud_11_end2_at0
    (h : Copy g (attach (attach superbud 5 1 1) 0 1 3)) : First g := by
  let A : Fin 7 → Fin 8 := fun x => if x = 0 then 6 else if x = 1 then 7 else if x = 2 then 5 else if x = 3 then 4 else if x = 4 then 3 else if x = 5 then 1 else 2
  let D : Perm (Fin 8) := swap 0 4 * swap 1 5 * swap 2 7 * swap 3 6 * swap 4 5 * swap 6 7
  let F : Fin 7 → Fin 7 → Fin 8 := fun x y => if x = 2 ∧ y = 2 then 0 else A y
  refine .inr (copy_side A D F ⟨?_,?_,?_⟩ ?_ ?_ ?_ h)
  all_goals
    try simp only [Set.mem_range,Function.Injective]
    decide +revert

lemma keep_superbud_11_end2_at3
    (h : Copy g (attach (attach superbud 5 1 1) 0 4 3)) : First g := by
  let A : Fin 7 → Fin 8 := fun x => if x = 0 then 6 else if x = 1 then 2 else if x = 2 then 5 else if x = 3 then 1 else if x = 4 then 3 else if x = 5 then 4 else 7
  let D : Perm (Fin 8) := swap 0 4 * swap 1 6 * swap 3 6
  let F : Fin 7 → Fin 7 → Fin 8 := fun x y => if x = 1 ∧ y = 5 then 0 else A y
  refine .inr (copy_side A D F ⟨?_,?_,?_⟩ ?_ ?_ ?_ h)
  all_goals
    try simp only [Set.mem_range,Function.Injective]
    decide +revert

lemma keep_superbud_11_end2_at4
    (h : Copy g (attach (attach superbud 5 1 1) 0 5 3)) : First g := by
  let A : Fin 7 → Fin 8 := fun x => if x = 0 then 6 else if x = 1 then 1 else if x = 2 then 5 else if x = 3 then 2 else if x = 4 then 3 else if x = 5 then 7 else 4
  let D : Perm (Fin 8) := swap 1 3 * swap 2 3 * swap 3 6 * swap 4 7
  let F : Fin 7 → Fin 7 → Fin 8 := fun x y => if x = 1 ∧ y = 5 then 0 else A y
  refine .inr (copy_side A D F ⟨?_,?_,?_⟩ ?_ ?_ ?_ h)
  all_goals
    try simp only [Set.mem_range,Function.Injective]
    decide +revert

lemma keep_superbud_11_end2 (dc : Subcubic g)
    (h : EndAt g (attach superbud 5 1 1) 0 3 (Heavy superbud 2)) : First g := by
  obtain ⟨i,f,m⟩ := h.split dc {1,4,5,0} (by decide) (by decide)
  have choices : ∀ i, (attach superbud 5 1 1) i 3 → i = 1 ∨ i = 4 ∨ i = 5 := by decide
  rcases choices i f with rfl|rfl|rfl
  · exact keep_superbud_11_end2_at0 m
  · exact keep_superbud_11_end2_at3 m
  · exact keep_superbud_11_end2_at4 m

lemma keep_superbud_23_end4_at0
    (h : Copy g (attach (attach superbud 5 2 3) 0 1 5)) : First g := by
  let A : Fin 7 → Fin 8 := fun x => if x = 0 then 4 else if x = 1 then 6 else if x = 2 then 3 else if x = 3 then 7 else if x = 4 then 5 else if x = 5 then 2 else 1
  let D : Perm (Fin 8) := swap 0 6 * swap 1 7 * swap 2 3 * swap 3 6 * swap 4 7
  let F : Fin 7 → Fin 7 → Fin 8 := fun x y => if x = 2 ∧ y = 2 then 0 else A y
  refine .inr (copy_side A D F ⟨?_,?_,?_⟩ ?_ ?_ ?_ h)
  all_goals
    try simp only [Set.mem_range,Function.Injective]
    decide +revert

lemma keep_superbud_23_end4_at1
    (h : Copy g (attach (attach superbud 5 2 3) 0 2 5)) : First g := by
  let A : Fin 7 → Fin 8 := fun x => if x = 0 then 4 else if x = 1 then 2 else if x = 2 then 3 else if x = 3 then 1 else if x = 4 then 5 else if x = 5 then 6 else 7
  let D : Perm (Fin 8) := swap 0 6 * swap 1 4
  let F : Fin 7 → Fin 7 → Fin 8 := fun x y => if x = 1 ∧ y = 5 then 0 else A y
  refine .inr (copy_side A D F ⟨?_,?_,?_⟩ ?_ ?_ ?_ h)
  all_goals
    try simp only [Set.mem_range,Function.Injective]
    decide +revert

lemma keep_superbud_23_end4_at2
    (h : Copy g (attach (attach superbud 5 2 3) 0 3 5)) : First g := by
  let A : Fin 7 → Fin 8 := fun x => if x = 0 then 4 else if x = 1 then 1 else if x = 2 then 3 else if x = 3 then 2 else if x = 4 then 5 else if x = 5 then 7 else 6
  let D : Perm (Fin 8) := swap 2 5 * swap 4 5 * swap 6 7
  let F : Fin 7 → Fin 7 → Fin 8 := fun x y => if x = 1 ∧ y = 5 then 0 else A y
  refine .inr (copy_side A D F ⟨?_,?_,?_⟩ ?_ ?_ ?_ h)
  all_goals
    try simp only [Set.mem_range,Function.Injective]
    decide +revert

lemma keep_superbud_23_end4 (dc : Subcubic g)
    (h : EndAt g (attach superbud 5 2 3) 0 5 (Heavy superbud 4)) : First g := by
  obtain ⟨i,f,m⟩ := h.split dc {1,2,3,0} (by decide) (by decide)
  have choices : ∀ i, (attach superbud 5 2 3) i 5 → i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rcases choices i f with rfl|rfl|rfl
  · exact keep_superbud_23_end4_at0 m
  · exact keep_superbud_23_end4_at1 m
  · exact keep_superbud_23_end4_at2 m

lemma keep_superbud_33_end4_at0
    (h : Copy g (attach (attach superbud 5 3 3) 0 1 5)) : First g := by
  let A : Fin 7 → Fin 8 := fun x => if x = 0 then 4 else if x = 1 then 7 else if x = 2 then 3 else if x = 3 then 6 else if x = 4 then 5 else if x = 5 then 1 else 2
  let D : Perm (Fin 8) := swap 0 6 * swap 1 3 * swap 2 7 * swap 3 6 * swap 4 7 * swap 5 7
  let F : Fin 7 → Fin 7 → Fin 8 := fun x y => if x = 2 ∧ y = 2 then 0 else A y
  refine .inr (copy_side A D F ⟨?_,?_,?_⟩ ?_ ?_ ?_ h)
  all_goals
    try simp only [Set.mem_range,Function.Injective]
    decide +revert

lemma keep_superbud_33_end4_at1
    (h : Copy g (attach (attach superbud 5 3 3) 0 2 5)) : First g := by
  let A : Fin 7 → Fin 8 := fun x => if x = 0 then 4 else if x = 1 then 2 else if x = 2 then 3 else if x = 3 then 1 else if x = 4 then 5 else if x = 5 then 6 else 7
  let D : Perm (Fin 8) := swap 0 6 * swap 1 4 * swap 4 5
  let F : Fin 7 → Fin 7 → Fin 8 := fun x y => if x = 1 ∧ y = 5 then 0 else A y
  refine .inr (copy_side A D F ⟨?_,?_,?_⟩ ?_ ?_ ?_ h)
  all_goals
    try simp only [Set.mem_range,Function.Injective]
    decide +revert

lemma keep_superbud_33_end4_at2
    (h : Copy g (attach (attach superbud 5 3 3) 0 3 5)) : First g := by
  let A : Fin 7 → Fin 8 := fun x => if x = 0 then 4 else if x = 1 then 1 else if x = 2 then 3 else if x = 3 then 2 else if x = 4 then 5 else if x = 5 then 7 else 6
  let D : Perm (Fin 8) := swap 1 5 * swap 2 5 * swap 4 5 * swap 6 7
  let F : Fin 7 → Fin 7 → Fin 8 := fun x y => if x = 1 ∧ y = 5 then 0 else A y
  refine .inr (copy_side A D F ⟨?_,?_,?_⟩ ?_ ?_ ?_ h)
  all_goals
    try simp only [Set.mem_range,Function.Injective]
    decide +revert

lemma keep_superbud_33_end4 (dc : Subcubic g)
    (h : EndAt g (attach superbud 5 3 3) 0 5 (Heavy superbud 4)) : First g := by
  obtain ⟨i,f,m⟩ := h.split dc {1,2,3,0} (by decide) (by decide)
  have choices : ∀ i, (attach superbud 5 3 3) i 5 → i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rcases choices i f with rfl|rfl|rfl
  · exact keep_superbud_33_end4_at0 m
  · exact keep_superbud_33_end4_at1 m
  · exact keep_superbud_33_end4_at2 m

lemma keep_superbud_41_end2_at0
    (h : Copy g (attach (attach superbud 5 4 1) 0 1 3)) : First g := by
  let A : Fin 7 → Fin 8 := fun x => if x = 0 then 6 else if x = 1 then 4 else if x = 2 then 5 else if x = 3 then 7 else if x = 4 then 3 else if x = 5 then 2 else 1
  let D : Perm (Fin 8) := swap 0 4 * swap 1 7 * swap 2 5 * swap 4 5 * swap 6 7
  let F : Fin 7 → Fin 7 → Fin 8 := fun x y => if x = 2 ∧ y = 2 then 0 else A y
  refine .inr (copy_side A D F ⟨?_,?_,?_⟩ ?_ ?_ ?_ h)
  all_goals
    try simp only [Set.mem_range,Function.Injective]
    decide +revert

lemma keep_superbud_41_end2_at3
    (h : Copy g (attach (attach superbud 5 4 1) 0 4 3)) : First g := by
  let A : Fin 7 → Fin 8 := fun x => if x = 0 then 6 else if x = 1 then 2 else if x = 2 then 5 else if x = 3 then 1 else if x = 4 then 3 else if x = 5 then 4 else 7
  let D : Perm (Fin 8) := swap 0 4 * swap 1 6
  let F : Fin 7 → Fin 7 → Fin 8 := fun x y => if x = 1 ∧ y = 5 then 0 else A y
  refine .inr (copy_side A D F ⟨?_,?_,?_⟩ ?_ ?_ ?_ h)
  all_goals
    try simp only [Set.mem_range,Function.Injective]
    decide +revert

lemma keep_superbud_41_end2_at4
    (h : Copy g (attach (attach superbud 5 4 1) 0 5 3)) : First g := by
  let A : Fin 7 → Fin 8 := fun x => if x = 0 then 6 else if x = 1 then 1 else if x = 2 then 5 else if x = 3 then 2 else if x = 4 then 3 else if x = 5 then 7 else 4
  let D : Perm (Fin 8) := swap 2 3 * swap 3 6 * swap 4 7
  let F : Fin 7 → Fin 7 → Fin 8 := fun x y => if x = 1 ∧ y = 5 then 0 else A y
  refine .inr (copy_side A D F ⟨?_,?_,?_⟩ ?_ ?_ ?_ h)
  all_goals
    try simp only [Set.mem_range,Function.Injective]
    decide +revert

lemma keep_superbud_41_end2 (dc : Subcubic g)
    (h : EndAt g (attach superbud 5 4 1) 0 3 (Heavy superbud 2)) : First g := by
  obtain ⟨i,f,m⟩ := h.split dc {1,4,5,0} (by decide) (by decide)
  have choices : ∀ i, (attach superbud 5 4 1) i 3 → i = 1 ∨ i = 4 ∨ i = 5 := by decide
  rcases choices i f with rfl|rfl|rfl
  · exact keep_superbud_41_end2_at0 m
  · exact keep_superbud_41_end2_at3 m
  · exact keep_superbud_41_end2_at4 m

lemma keep_centerT_end6 (h : EndAt g centerT 6 0 (Heavy centerT 0)) :
    Outcome (tr g) := by
  obtain ⟨M,u⟩ := h.direct (by unfold Heavy TwoArms; decide)
  exact .inl (relabel_model (s := fano) (mirror_strict u)
    (swap 1 3 * swap 2 4 * swap 3 4) (swap 2 4 * swap 3 6 * swap 4 5 * swap 5 6) (by decide))

lemma keep_sideT_11_end6 (h : EndAt g (attach sideT 6 2 2) 0 1 (Heavy sideT 0)) :
    Outcome (tr g) := by
  obtain ⟨M,u⟩ := h.direct (by unfold Heavy TwoArms; decide)
  exact .inr (relabel_model (s := rotunda) (mirror_strict u)
    (swap 0 1 * swap 1 5 * swap 2 5 * swap 4 7 * swap 5 7) (swap 0 3 * swap 1 6 * swap 2 3 * swap 3 7 * swap 4 6 * swap 6 7) (by decide))

lemma keep_sideT_41_end6 (h : EndAt g (attach sideT 6 5 2) 0 1 (Heavy sideT 0)) :
    Outcome (tr g) := by
  obtain ⟨M,u⟩ := h.direct (by unfold Heavy TwoArms; decide)
  exact .inr (relabel_model (s := rotunda) (mirror_strict u)
    (swap 0 1 * swap 1 5 * swap 2 3 * swap 3 5 * swap 4 7 * swap 5 7) (swap 0 3 * swap 1 6 * swap 2 3 * swap 3 7 * swap 4 6 * swap 6 7) (by decide))

end Extension

namespace Extension
open Bud

lemma superbud_ends (b : Fin 6) (ne : ¬ superbud 5 b) :
    b = 0 ∨ b = 2 ∨ b = 4 ∨ b = 5 := by decide +revert

lemma finish_superbud (hs : Pfaffian g) (dc : Subcubic g)
    (b : Fin 6) (ne : ¬ superbud 5 b)
    (h : EndAt g superbud 5 b (Heavy superbud b)) : First g := by
  rcases superbud_ends b ne with rfl|rfl|rfl|rfl
  · exact keep_superbud_end0 dc h
  · exact (reject_superbud_end2 (h.sign hs)).elim
  · exact (reject_superbud_end4 (h.sign hs)).elim
  · exact (reject_superbud_end5 (h.sign hs)).elim

lemma finish_superbud_11 (hs : Pfaffian g) (dc : Subcubic g)
    (b : Fin 6) (ne : ¬ superbud 5 b)
    (h : EndAt g (attach superbud 5 1 1) 0 b.succ (Heavy superbud b)) : First g := by
  rcases superbud_ends b ne with rfl|rfl|rfl|rfl
  · exact (reject_superbud_11_end0 (h.sign hs)).elim
  · exact keep_superbud_11_end2 dc h
  · exact (reject_superbud_11_end4 (h.sign hs)).elim
  · exact (reject_superbud_11_end5 (h.sign hs)).elim

lemma finish_superbud_23 (hs : Pfaffian g) (dc : Subcubic g)
    (b : Fin 6) (ne : ¬ superbud 5 b)
    (h : EndAt g (attach superbud 5 2 3) 0 b.succ (Heavy superbud b)) : First g := by
  rcases superbud_ends b ne with rfl|rfl|rfl|rfl
  · exact (reject_superbud_23_end0 (h.sign hs)).elim
  · exact (reject_superbud_23_end2 (h.sign hs)).elim
  · exact keep_superbud_23_end4 dc h
  · exact (reject_superbud_23_end5 (h.sign hs)).elim

lemma finish_superbud_33 (hs : Pfaffian g) (dc : Subcubic g)
    (b : Fin 6) (ne : ¬ superbud 5 b)
    (h : EndAt g (attach superbud 5 3 3) 0 b.succ (Heavy superbud b)) : First g := by
  rcases superbud_ends b ne with rfl|rfl|rfl|rfl
  · exact (reject_superbud_33_end0 (h.sign hs)).elim
  · exact (reject_superbud_33_end2 (h.sign hs)).elim
  · exact keep_superbud_33_end4 dc h
  · exact (reject_superbud_33_end5 (h.sign hs)).elim

lemma finish_superbud_41 (hs : Pfaffian g) (dc : Subcubic g)
    (b : Fin 6) (ne : ¬ superbud 5 b)
    (h : EndAt g (attach superbud 5 4 1) 0 b.succ (Heavy superbud b)) : First g := by
  rcases superbud_ends b ne with rfl|rfl|rfl|rfl
  · exact (reject_superbud_41_end0 (h.sign hs)).elim
  · exact keep_superbud_41_end2 dc h
  · exact (reject_superbud_41_end4 (h.sign hs)).elim
  · exact (reject_superbud_41_end5 (h.sign hs)).elim

theorem superbud_result (hs : Pfaffian g) (dc : Subcubic g) (h : Short g superbud 5) :
    First g := by
  rcases h with ⟨b,ne,m⟩|⟨i,j,p,b,ne,m⟩|⟨i,j,t,u,p,q,ne,M,_⟩
  · exact finish_superbud hs dc b ne m
  · rcases superbud_arms i j p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact finish_superbud_11 hs dc b ne m
    · exact finish_superbud_23 hs dc b ne m
    · exact finish_superbud_33 hs dc b ne m
    · exact finish_superbud_41 hs dc b ne m
  have w := M.signing hs
  rcases superbud_arms i j p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rcases superbud_arms t u q with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (ne rfl).elim
    · exact (reject_superbud_11_23 w).elim
    · exact (reject_superbud_11_33 w).elim
    · exact (ne rfl).elim
  · rcases superbud_arms t u q with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (reject_superbud_23_11 w).elim
    · exact (ne rfl).elim
    · exact (ne rfl).elim
    · exact (reject_superbud_23_41 w).elim
  · rcases superbud_arms t u q with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (reject_superbud_33_11 w).elim
    · exact (ne rfl).elim
    · exact (ne rfl).elim
    · exact (reject_superbud_33_41 w).elim
  · rcases superbud_arms t u q with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (ne rfl).elim
    · exact (reject_superbud_41_23 w).elim
    · exact (reject_superbud_41_33 w).elim
    · exact (ne rfl).elim

lemma centerT_ends (b : Fin 7) (ne : ¬ centerT 6 b) :
    b = 1 ∨ b = 3 ∨ b = 5 ∨ b = 6 ∨ b = 0 := by decide +revert

lemma finish_centerT (hs : Pfaffian g)
    (b : Fin 7) (ne : ¬ centerT 6 b)
    (h : EndAt g centerT 6 b (Heavy centerT b)) : Outcome (tr g) := by
  rcases centerT_ends b ne with rfl|rfl|rfl|rfl|rfl
  · exact (reject_centerT_end0 (h.sign hs)).elim
  · exact (reject_centerT_end2 (h.sign hs)).elim
  · exact (reject_centerT_end4 (h.sign hs)).elim
  · exact (reject_centerT_end5 (h.sign hs)).elim
  · exact keep_centerT_end6 h

lemma finish_centerT_11 (hs : Pfaffian g)
    (b : Fin 7) (ne : ¬ centerT 6 b)
    (h : EndAt g (attach centerT 6 2 2) 0 b.succ (Heavy centerT b)) : Outcome (tr g) := by
  rcases centerT_ends b ne with rfl|rfl|rfl|rfl|rfl
  · exact (reject_centerT_11_end0 (h.sign hs)).elim
  · exact (reject_centerT_11_end2 (h.sign hs)).elim
  · exact (reject_centerT_11_end4 (h.sign hs)).elim
  · exact (reject_centerT_11_end5 (h.sign hs)).elim
  · exact (reject_centerT_11_end6 (h.sign hs)).elim

lemma finish_centerT_23 (hs : Pfaffian g)
    (b : Fin 7) (ne : ¬ centerT 6 b)
    (h : EndAt g (attach centerT 6 3 4) 0 b.succ (Heavy centerT b)) : Outcome (tr g) := by
  rcases centerT_ends b ne with rfl|rfl|rfl|rfl|rfl
  · exact (reject_centerT_23_end0 (h.sign hs)).elim
  · exact (reject_centerT_23_end2 (h.sign hs)).elim
  · exact (reject_centerT_23_end4 (h.sign hs)).elim
  · exact (reject_centerT_23_end5 (h.sign hs)).elim
  · exact (reject_centerT_23_end6 (h.sign hs)).elim

lemma finish_centerT_33 (hs : Pfaffian g)
    (b : Fin 7) (ne : ¬ centerT 6 b)
    (h : EndAt g (attach centerT 6 4 4) 0 b.succ (Heavy centerT b)) : Outcome (tr g) := by
  rcases centerT_ends b ne with rfl|rfl|rfl|rfl|rfl
  · exact (reject_centerT_33_end0 (h.sign hs)).elim
  · exact (reject_centerT_33_end2 (h.sign hs)).elim
  · exact (reject_centerT_33_end4 (h.sign hs)).elim
  · exact (reject_centerT_33_end5 (h.sign hs)).elim
  · exact (reject_centerT_33_end6 (h.sign hs)).elim

lemma finish_centerT_41 (hs : Pfaffian g)
    (b : Fin 7) (ne : ¬ centerT 6 b)
    (h : EndAt g (attach centerT 6 5 2) 0 b.succ (Heavy centerT b)) : Outcome (tr g) := by
  rcases centerT_ends b ne with rfl|rfl|rfl|rfl|rfl
  · exact (reject_centerT_41_end0 (h.sign hs)).elim
  · exact (reject_centerT_41_end2 (h.sign hs)).elim
  · exact (reject_centerT_41_end4 (h.sign hs)).elim
  · exact (reject_centerT_41_end5 (h.sign hs)).elim
  · exact (reject_centerT_41_end6 (h.sign hs)).elim

theorem centerT_result (hs : Pfaffian g) (h : Short g centerT 6) :
    Outcome (tr g) := by
  rcases h with ⟨b,ne,m⟩|⟨i,j,p,b,ne,m⟩|⟨i,j,t,u,p,q,ne,M,_⟩
  · exact finish_centerT hs b ne m
  · rcases centerT_arms i j p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact finish_centerT_11 hs b ne m
    · exact finish_centerT_23 hs b ne m
    · exact finish_centerT_33 hs b ne m
    · exact finish_centerT_41 hs b ne m
  have w := M.signing hs
  rcases centerT_arms i j p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rcases centerT_arms t u q with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (ne rfl).elim
    · exact (reject_centerT_11_23 w).elim
    · exact (reject_centerT_11_33 w).elim
    · exact (ne rfl).elim
  · rcases centerT_arms t u q with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (reject_centerT_23_11 w).elim
    · exact (ne rfl).elim
    · exact (ne rfl).elim
    · exact (reject_centerT_23_41 w).elim
  · rcases centerT_arms t u q with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (reject_centerT_33_11 w).elim
    · exact (ne rfl).elim
    · exact (ne rfl).elim
    · exact (reject_centerT_33_41 w).elim
  · rcases centerT_arms t u q with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (ne rfl).elim
    · exact (reject_centerT_41_23 w).elim
    · exact (reject_centerT_41_33 w).elim
    · exact (ne rfl).elim

lemma sideT_ends (b : Fin 7) (ne : ¬ sideT 6 b) :
    b = 1 ∨ b = 3 ∨ b = 5 ∨ b = 6 ∨ b = 0 := by decide +revert

lemma finish_sideT (hs : Pfaffian g)
    (b : Fin 7) (ne : ¬ sideT 6 b)
    (h : EndAt g sideT 6 b (Heavy sideT b)) : Outcome (tr g) := by
  rcases sideT_ends b ne with rfl|rfl|rfl|rfl|rfl
  · exact (reject_sideT_end0 (h.sign hs)).elim
  · exact (reject_sideT_end2 (h.sign hs)).elim
  · exact (reject_sideT_end4 (h.sign hs)).elim
  · exact (reject_sideT_end5 (h.sign hs)).elim
  · exact (reject_sideT_end6 (h.sign hs)).elim

lemma finish_sideT_11 (hs : Pfaffian g)
    (b : Fin 7) (ne : ¬ sideT 6 b)
    (h : EndAt g (attach sideT 6 2 2) 0 b.succ (Heavy sideT b)) : Outcome (tr g) := by
  rcases sideT_ends b ne with rfl|rfl|rfl|rfl|rfl
  · exact (reject_sideT_11_end0 (h.sign hs)).elim
  · exact (reject_sideT_11_end2 (h.sign hs)).elim
  · exact (reject_sideT_11_end4 (h.sign hs)).elim
  · exact (reject_sideT_11_end5 (h.sign hs)).elim
  · exact keep_sideT_11_end6 h

lemma finish_sideT_23 (hs : Pfaffian g)
    (b : Fin 7) (ne : ¬ sideT 6 b)
    (h : EndAt g (attach sideT 6 3 4) 0 b.succ (Heavy sideT b)) : Outcome (tr g) := by
  rcases sideT_ends b ne with rfl|rfl|rfl|rfl|rfl
  · exact (reject_sideT_23_end0 (h.sign hs)).elim
  · exact (reject_sideT_23_end2 (h.sign hs)).elim
  · exact (reject_sideT_23_end4 (h.sign hs)).elim
  · exact (reject_sideT_23_end5 (h.sign hs)).elim
  · exact (reject_sideT_23_end6 (h.sign hs)).elim

lemma finish_sideT_33 (hs : Pfaffian g)
    (b : Fin 7) (ne : ¬ sideT 6 b)
    (h : EndAt g (attach sideT 6 4 4) 0 b.succ (Heavy sideT b)) : Outcome (tr g) := by
  rcases sideT_ends b ne with rfl|rfl|rfl|rfl|rfl
  · exact (reject_sideT_33_end0 (h.sign hs)).elim
  · exact (reject_sideT_33_end2 (h.sign hs)).elim
  · exact (reject_sideT_33_end4 (h.sign hs)).elim
  · exact (reject_sideT_33_end5 (h.sign hs)).elim
  · exact (reject_sideT_33_end6 (h.sign hs)).elim

lemma finish_sideT_41 (hs : Pfaffian g)
    (b : Fin 7) (ne : ¬ sideT 6 b)
    (h : EndAt g (attach sideT 6 5 2) 0 b.succ (Heavy sideT b)) : Outcome (tr g) := by
  rcases sideT_ends b ne with rfl|rfl|rfl|rfl|rfl
  · exact (reject_sideT_41_end0 (h.sign hs)).elim
  · exact (reject_sideT_41_end2 (h.sign hs)).elim
  · exact (reject_sideT_41_end4 (h.sign hs)).elim
  · exact (reject_sideT_41_end5 (h.sign hs)).elim
  · exact keep_sideT_41_end6 h

theorem sideT_result (hs : Pfaffian g) (h : Short g sideT 6) :
    Outcome (tr g) := by
  rcases h with ⟨b,ne,m⟩|⟨i,j,p,b,ne,m⟩|⟨i,j,t,u,p,q,ne,M,_⟩
  · exact finish_sideT hs b ne m
  · rcases sideT_arms i j p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact finish_sideT_11 hs b ne m
    · exact finish_sideT_23 hs b ne m
    · exact finish_sideT_33 hs b ne m
    · exact finish_sideT_41 hs b ne m
  have w := M.signing hs
  rcases sideT_arms i j p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rcases sideT_arms t u q with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (ne rfl).elim
    · exact (reject_sideT_11_23 w).elim
    · exact (reject_sideT_11_33 w).elim
    · exact (ne rfl).elim
  · rcases sideT_arms t u q with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (reject_sideT_23_11 w).elim
    · exact (ne rfl).elim
    · exact (ne rfl).elim
    · exact (reject_sideT_23_41 w).elim
  · rcases sideT_arms t u q with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (reject_sideT_33_11 w).elim
    · exact (ne rfl).elim
    · exact (ne rfl).elim
    · exact (reject_sideT_33_41 w).elim
  · rcases sideT_arms t u q with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (ne rfl).elim
    · exact (reject_sideT_41_23 w).elim
    · exact (reject_sideT_41_33 w).elim
    · exact (ne rfl).elim

/-- RST 4.13 in the cubic host. First augment at the row of
degree two. After discarding the forbidden sign patterns the
remaining graphs contain one of two extensions. Augment these
on the opposite side to get the Heawood graph or Rotunda. -/
theorem superbud_outcome (h : HasSuperbud g)
    (hr : ∀ i, (univ.filter (g i)).card = 3)
    (hc : ∀ j, (univ.filter fun i => g i j).card = 3)
    (he : Expands g) (hs : Pfaffian g) : Outcome g := by
  have dc : Subcubic g := ⟨fun i => (hr i).le,fun j => (hc j).le⟩
  have rev : Expands (tr g) := reverseExpansion he hc 1
  have sig : Pfaffian (tr g) := Model.signDual 1 hs
  rcases superbud_result hs dc (superbud_short h he hc) with ⟨M,u⟩|⟨M,u⟩
  · exact centerT_result sig (centerT_short ⟨mirror M,mirror_strict u⟩ rev hr)
  exact sideT_result sig (sideT_short ⟨mirror M,mirror_strict u⟩ rev hr)

end Extension

namespace Extension

theorem bud_outcome (h : Copy g budGraph)
    (hr : ∀ i, (univ.filter (g i)).card = 3)
    (hc : ∀ j, (univ.filter fun i => g i j).card = 3)
    (he : Expands g) (hs : Pfaffian g) : Outcome g := by
  obtain ⟨M,st⟩ := h
  obtain ⟨a,b,sa,sb,p,_⟩ := Bud.traverse st he hc hs
  have aug : BudAugmentation g := ⟨a,b,sa,sb,Bud.extend_route hs st sa sb p⟩
  exact superbud_outcome (Bud.contains_superbud hs (aug.shortest hs)) hr hc he hs

end Extension

namespace Spine
variable {D E F G : Finset (Edge n)} {a b c w : Vertex n}

def Near (r : Fin n → Fin n → Prop) (x y : Vertex n) :=
  ∃ t ∈ edges r, x ∈ ends t ∧ y ∈ ends t ∧ x ≠ y

lemma Near.rev (h : Near r a b) : Near r b a := by
  obtain ⟨t,u,p,q,l⟩ := h
  exact ⟨t,u,q,p,l.symm⟩

lemma Near.opp (h : Near r a b) : tone a ≠ tone b := by
  obtain ⟨_,_,p,q,l⟩ := h
  exact opposite_ends p q l

lemma Near.inc {i j : Fin n} (h : Near r (.inl i) (.inr j)) : r i j := by
  obtain ⟨⟨x,y⟩,m,u,v,_⟩ := h
  obtain rfl : i = x := by simpa [ends] using u
  obtain rfl : j = y := by simpa [ends] using v
  exact (mem_filter.mp m).2

def Bar (r : Fin n → Fin n → Prop) (x y : Vertex n) :=
  x ≠ y ∧ ∃ z, (star (edges r) z).card = 2 ∧ Near r x z ∧ Near r y z

lemma Bar.rev (h : Bar r a b) : Bar r b a := by
  obtain ⟨ne,z,w,p,q⟩ := h
  exact ⟨ne.symm,z,w,q,p⟩

lemma Bar.of_two (p : Segment F a b) (s : F ⊆ edges r) (l : F.card = 2)
    (st : Straight r F a b) : Bar r a b := by
  refine ⟨p.ne,?_⟩
  have t := p.parity
  rw [l] at t
  cases a <;> cases b <;> simp [tone] at t
  · obtain ⟨y,u,v,d⟩ := p.col_spoke l
    refine ⟨.inr y,?_,⟨_,s u,by simp [ends],by simp [ends],by simp⟩,
      ⟨_,s v,by simp [ends],by simp [ends],by simp⟩⟩
    rw [st _ (edge_support u (by simp [ends])) (by simp) (by simp)]
    exact p.two (edge_support u (by simp [ends])) (by simp) (by simp)
  obtain ⟨x,u,v,d⟩ := p.row_spoke l
  refine ⟨.inl x,?_,⟨_,s u,by simp [ends],by simp [ends],by simp⟩,
    ⟨_,s v,by simp [ends],by simp [ends],by simp⟩⟩
  rw [st _ (edge_support u (by simp [ends])) (by simp) (by simp)]
  exact p.two (edge_support u (by simp [ends])) (by simp) (by simp)

/-- Simultaneous numbering of opposite rim intervals. Each step owns
a set of rim edges disjoint from the sets of all other steps. -/
structure Strip (r : Fin n → Fin n → Prop) (D : Finset (Edge n))
    (a w b c : Vertex n) (l : ℕ) where
  P : ℕ → Bool → Vertex n
  U : ℕ → Finset (Edge n)
  start : P 0 false = a ∧ P 0 true = w
  stop : P l false = b ∧ P l true = c
  bar : ∀ i, i ≤ l → Bar r (P i false) (P i true)
  sub : ∀ i, i < l → U i ⊆ D
  dis : ∀ i j, i < l → j < l → i ≠ j → Disjoint (U i) (U j)
  step : ∀ i, i < l → ∀ z, ∃ e ∈ U i, e ∈ edges r ∧ Good r e ∧
    P i z ∈ ends e ∧ P (i+1) z ∈ ends e ∧ P i z ≠ P (i+1) z

namespace Strip
variable {l t : ℕ} {x y : Vertex n}

def turn (S : Strip r D a w b c l) : Strip r D c b w a l where
  P i z := S.P (l-i) (!z)
  U i := S.U (l-1-i)
  start := by simpa using S.stop.symm
  stop := by simpa using S.start.symm
  bar i _ := (S.bar _ (Nat.sub_le ..)).rev
  sub i h := S.sub _ (by omega)
  dis i j h e ne := S.dis _ _ (by omega) (by omega) (by omega)
  step i h z := by
    obtain ⟨e,u,m,g,f,v,ne⟩ := S.step (l-1-i) (by omega) (!z)
    rw [show l-i = l-1-i+1 by omega, show l-(i+1) = l-1-i by omega]
    exact ⟨e,u,m,g,v,f,ne.symm⟩

def join (S : Strip r D a w x y l) (T : Strip r E x y b c t)
    (d : Disjoint D E) : Strip r (D ∪ E) a w b c (l+t) where
  P i := if i ≤ l then S.P i else T.P (i-l)
  U i := if i < l then S.U i else T.U (i-l)
  start := by simpa using S.start
  stop := by
    by_cases e : t = 0
    · subst t
      simp [S.stop.1,S.stop.2,← T.stop.1,← T.stop.2,T.start.1,T.start.2]
    simpa [e] using T.stop
  bar i h := by
    split
    · exact S.bar _ (by omega)
    exact T.bar _ (by omega)
  sub i h := by
    split
    · exact (S.sub _ (by omega)).trans subset_union_left
    exact (T.sub _ (by omega)).trans subset_union_right
  dis i j h e ne := by
    split <;> split
    · exact S.dis _ _ (by omega) (by omega) ne
    · exact d.mono (S.sub _ (by omega)) (T.sub _ (by omega))
    · exact d.symm.mono (T.sub _ (by omega)) (S.sub _ (by omega))
    exact T.dis _ _ (by omega) (by omega) (by omega)
  step i h z := by
    by_cases p : i < l
    · simpa only [if_pos p,if_pos p.le,if_pos (show i+1 ≤ l by omega)] using S.step i p z
    have eq : (if i ≤ l then S.P i else T.P (i-l)) z = T.P (i-l) z := by
      split
      · obtain rfl : i = l := by omega
        cases z <;> simp [S.stop.1,S.stop.2,T.start.1,T.start.2]
      rfl
    rw [eq,if_neg p,if_neg (show ¬i+1 ≤ l by omega),show i+1-l = i-l+1 by omega]
    exact T.step _ (by omega) z

def widen (S : Strip r D a w b c l) (s : D ⊆ E) : Strip r E a w b c l :=
  { S with sub := fun i h => (S.sub i h).trans s }

end Strip

lemma single_step (p : Segment F a b) (s : F ⊆ edges r)
    (good : ∀ e ∈ F, Good r e) (none : ∀ x, ¬ RailPoint r F x) :
    ∃ t ∈ F, t ∈ edges r ∧ Good r t ∧ a ∈ ends t ∧ b ∈ ends t ∧ a ≠ b := by
  obtain ⟨t,m⟩ := mem_supportV.mp p.first
  have u := (mem_filter.mp m).1
  have v := p.last
  rw [p.unmarked none u (good _ u),single_support] at v
  exact ⟨t,u,s u,good _ u,(mem_filter.mp m).2,v,p.ne⟩

theorem number {F G : Finset (Edge n)} {a b c w : Vertex n}
    (H : Rails r D E F G a b c w) (h : Minimal g r) (s : D ⊆ edges r)
    (silent : Silent r D) (le : E ⊆ D) (left : Bar r a w) (right : Bar r b c)
    (mid : ∀ x ∈ supportV F, ∀ y ∈ supportV G, x ≠ y → Tied E x y → Bar r x y) :
    ∃ l, 0 < l ∧ Nonempty (Strip r (F ∪ G) a w b c l) := by
  by_cases m : ∃ x, RailPoint r F x
  · obtain ⟨x,p⟩ := m
    obtain ⟨y,q,n,t⟩ := H.across x p
    obtain ⟨A,B,I⟩ := p.cut H.l
    obtain ⟨L,M,J⟩ := q.cut H.rgt
    have u := I.lt
    have v := J.lt
    have z := I.flip.lt
    have w := J.flip.lt
    have xy := mid _ p.on _ q.on n t
    obtain ⟨i,hi,⟨S⟩⟩ := number (H.split le p q n t I J) h s silent le left xy
      (fun a ha b hb => mid a (support_sub I.first ha) b (support_sub J.second hb))
    obtain ⟨j,hj,⟨T⟩⟩ := number (H.flip.split le q p n.symm t.symm J I) h s silent le
      right.rev xy.rev (fun b hb a ha e l =>
        (mid a (support_sub I.second ha) b (support_sub J.first hb) e.symm l.symm).rev)
    have d : Disjoint (A ∪ M) (L ∪ B) := disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨H.apart.mono I.first J.first,I.dis⟩,
       disjoint_union_right.mpr ⟨J.dis.symm,H.apart.symm.mono J.second I.second⟩⟩
    exact ⟨i+j,by omega,⟨(S.join T.turn d).widen (union_subset
      (union_subset_union I.first J.second) (union_subset
        (J.first.trans subset_union_right) (I.second.trans subset_union_left)))⟩⟩
  obtain ⟨f,l,_⟩ := H.base h s silent (not_exists.mp m)
  have other (y) : ¬ RailPoint r G y := by
    intro v
    obtain ⟨x,p,_⟩ := H.back y v
    exact m ⟨x,p⟩
  refine ⟨1,by decide,⟨{
    P := fun i z => if i = 0 then (if z then w else a) else (if z then c else b)
    U := fun _ => F ∪ G
    start := ⟨rfl,rfl⟩
    stop := ⟨rfl,rfl⟩
    bar := ?_
    sub := fun _ _ => Subset.rfl
    dis := by intros; omega
    step := ?_ }⟩⟩
  · intro i _
    by_cases v : i = 0 <;> simp [v,left,right]
  intro i hi z
  obtain rfl : i = 0 := by omega
  cases z
  · obtain ⟨t,u,v⟩ := single_step H.l H.s f (not_exists.mp m)
    exact ⟨t,mem_union_left _ u,v⟩
  obtain ⟨t,u,v⟩ := single_step H.rgt.flip H.t l other
  exact ⟨t,mem_union_right _ u,v⟩
termination_by F.card + G.card
decreasing_by all_goals omega

end Spine

namespace Spine

def Strip.exchange {D : Finset (Edge n)} {a b c w : Vertex n} {l : ℕ}
    (S : Strip r D a w b c l) : Strip r D w a c b l where
  P i z := S.P i (!z)
  U := S.U
  start := S.start.symm
  stop := S.stop.symm
  bar i u := (S.bar i u).rev
  sub := S.sub
  dis := S.dis
  step i u z := S.step i u (!z)

theorem cycle (K : Grid r) (h : Minimal g r) (d : Subcubic r) (l : K.Stem) :
    ∃ D a b m, 2 ≤ m ∧ Nonempty (Strip r D a b b a (2*m)) := by
  obtain ⟨_,σ,s,old,new⟩ := l
  have initial (i) := Bar.of_two (K.seg i (σ i)) (K.inc _ _) (old i) (K.rung h d s i)
  let R (i j) := K.M i (σ j) ∪ K.M j (σ i)
  have strip (i j) (ne : i ≠ j) : ∃ u, 0 < u ∧
      Nonempty (Strip r (R i j) (K.X i) (K.Y (σ i)) (K.Y (σ j)) (K.X j) u) := by
    obtain ⟨D,inc,silent,le,H⟩ := K.paired_rails h d s ne
    apply number H h inc silent le (initial i) (initial j).rev
    intro x hx y hy n t
    obtain ⟨F,u,p⟩ := t.segment n
    have a := K.on_grid hx
    have b := K.on_grid hy
    exact Bar.of_two p (u.trans sdiff_subset) (new _ u _ a _ b p)
      (fun _ => K.component_star h d a b u p)
  have dis (i j t : Fin 3) (ij : i ≠ j) (it : i ≠ t) (jt : j ≠ t) :
      Disjoint (R i j) (R j t) := disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨K.apart _ _ _ _ (.inl ij),K.apart _ _ _ _ (.inl it)⟩,
      disjoint_union_right.mpr ⟨K.apart _ _ _ _ (.inr (σ.injective.ne it)),
        K.apart _ _ _ _ (.inl jt)⟩⟩
  obtain ⟨i,u,⟨A⟩⟩ := strip 0 1 (by decide)
  obtain ⟨j,v,⟨B⟩⟩ := strip 1 2 (by decide)
  obtain ⟨t,w,⟨C⟩⟩ := strip 2 0 (by decide)
  have S := (A.join B.exchange (dis 0 1 2 (by decide) (by decide) (by decide))).join C
    (disjoint_union_left.mpr ⟨(dis 2 0 1 (by decide) (by decide) (by decide)).symm,
      dis 1 2 0 (by decide) (by decide) (by decide)⟩)
  have parity (q) (hq : q ≤ i+j+t) : tone (S.P q false) = (tone (S.P 0 false) + q) % 2 := by
    induction q with
    | zero => have := tone_lt (S.P 0 false); omega
    | succ q ih =>
      obtain ⟨_,_,_,_,p,f,ne⟩ := S.step q hq false
      have := opposite_ends p f ne
      have := ih (by omega)
      have := tone_lt (S.P q false)
      have := tone_lt (S.P (q+1) false)
      omega
  have eq := parity _ (le_refl _)
  rw [S.start.1,S.stop.1] at eq
  have e := (K.seg 0 (σ 0)).parity
  rw [old] at e
  refine ⟨R 0 1 ∪ R 1 2 ∪ R 2 0,K.X 0,K.Y (σ 0),(i+j+t)/2,by omega,?_⟩
  rw [show 2*((i+j+t)/2) = i+j+t by omega]
  exact ⟨S⟩

end Spine

namespace Spine
variable {D : Finset (Edge n)} {a b x y : Vertex n} {e f : Edge n}

lemma other_end (p : x ∈ ends e) (u : a ∈ ends e) (v : b ∈ ends e)
    (s : x ≠ a) (t : x ≠ b) : a = b := by
  rw [ends_pair p u s,mem_insert,mem_singleton] at v
  exact (v.resolve_left t.symm).symm

lemma big (h : Good r e) (p : x ∈ ends e) : 3 ≤ (star (edges r) x).card := by
  simp only [ends,mem_insert,mem_singleton] at p
  rcases p with rfl|rfl
  · exact h.2.1.trans (degree_left _ _)
  exact h.2.2.1.trans (degree_right _ _)

lemma middle (c : (star (edges r) x).card = 2) (p : Near r a x) (q : Near r b x)
    (ne : a ≠ b) (t : Near r x y) : y = a ∨ y = b := by
  obtain ⟨e,m,u,v,s⟩ := p
  obtain ⟨f,l,w,z,d⟩ := q
  obtain ⟨g,h,i,j,k⟩ := t
  have dis : e ≠ f := by
    rintro rfl
    exact ne (other_end v u w s.symm d.symm)
  have eq : ({e,f} : Finset _) = star (edges r) x := eq_of_subset_of_card_le
    (insert_subset (mem_filter.mpr ⟨m,v⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨l,z⟩)))
    (by simp [c,dis])
  have mem : g ∈ star (edges r) x := mem_filter.mpr ⟨h,i⟩
  rw [← eq,mem_insert,mem_singleton] at mem
  rcases mem with rfl|rfl
  · exact .inl (other_end i j u k s.symm)
  exact .inr (other_end i j w k d.symm)

lemma full_star (d : Subcubic r) (c : (star (edges r) y).card = 2) (p : Near r x y)
    (u : e ∈ star (edges r) x) (v : f ∈ star (edges r) x)
    (h : Good r e) (l : Good r f) (ne : e ≠ f) :
    ∃ t, star (edges r) x = {e,f,t} ∧ ¬Good r t ∧ y ∈ ends t := by
  obtain ⟨t,m,i,j,_⟩ := p
  have ng : ¬Good r t := fun g => by have := big g j; omega
  have a : e ≠ t := fun q => ng (q ▸ h)
  have b : f ≠ t := fun q => ng (q ▸ l)
  refine ⟨t,Eq.symm (eq_of_subset_of_card_le
    (insert_subset u (insert_subset v (singleton_subset_iff.mpr (mem_filter.mpr ⟨m,i⟩)))) ?_),ng,j⟩
  rw [card_eq_three.mpr ⟨e,f,t,ne,a,b,rfl⟩]
  exact d.star_bound Subset.rfl _

namespace Strip
variable (S : Strip r D a b b a (2*m)) (hm : 2 ≤ m)
include S

lemma wrap (z) : S.P (2*m) z = S.P 0 (!z) := by
  cases z
  · exact S.stop.1.trans S.start.2.symm
  exact S.stop.2.trans S.start.1.symm

lemma next (i) (u : i < 2*m) (z) : Near r (S.P i z) (S.P (i+1) z) := by
  obtain ⟨e,_,m,_,p,q,v⟩ := S.step i u z
  exact ⟨e,m,p,q,v⟩

lemma large (i) (u : i < 2*m) (z) : 3 ≤ (star (edges r) (S.P i z)).card := by
  obtain ⟨_,_,_,h,p,_⟩ := S.step i u z
  exact big h p

def prev (m i : ℕ) := if i = 0 then 2*m-1 else i-1

include hm in
lemma around (i) (u : i < 2*m) (z) :
    ∃ e f, e ∈ S.U i ∧ f ∈ S.U (prev m i) ∧
      e ∈ star (edges r) (S.P i z) ∧ f ∈ star (edges r) (S.P i z) ∧
      Good r e ∧ Good r f ∧ e ≠ f ∧
      ∃ j < 2*m, ∃ w, S.P j w ∈ ends e ∧ S.P j w ≠ S.P i z ∧
      ∃ k < 2*m, ∃ y, S.P k y ∈ ends f ∧ S.P k y ≠ S.P i z := by
  let l := prev m i
  have lt : l < 2*m := by unfold l prev; split <;> omega
  have neq : i ≠ l := by unfold l prev; split <;> omega
  have before : ∃ b, S.P (l+1) b = S.P i z := by
    by_cases h : i = 0
    · subst i
      refine ⟨!z,?_⟩
      rw [show l+1 = 2*m by simp [l,prev]; omega,S.wrap,Bool.not_not]
    exact ⟨z,by rw [show l+1 = i by simp [l,prev,h]; omega]⟩
  have after : ∃ j < 2*m, ∃ w, S.P (i+1) z = S.P j w := by
    by_cases h : i+1 = 2*m
    · exact ⟨0,by omega,!z,by rw [h,S.wrap]⟩
    exact ⟨_,by exact lt_of_le_of_ne u h,z,rfl⟩
  obtain ⟨y,hy⟩ := before
  obtain ⟨j,hj,w,hw⟩ := after
  obtain ⟨e,t,s,g,p,q,v⟩ := S.step i u z
  obtain ⟨f,r,m,h,A,B,C⟩ := S.step l lt y
  rw [hy] at B C
  rw [hw] at q v
  exact ⟨e,f,t,r,mem_filter.mpr ⟨s,p⟩,mem_filter.mpr ⟨m,B⟩,g,h,
    fun eq => disjoint_left.mp (S.dis i l u lt neq) t (eq.symm ▸ r),j,hj,w,q,v.symm,l,lt,y,A,C⟩

include hm in
lemma shared (d : Subcubic r) {i j} (u : i < 2*m) (v : j < 2*m) (z w)
    (eq : S.P i z = S.P j w) (ne : i ≠ j) : j = prev m i := by
  obtain ⟨e,f,t,l,p,q,h,k,ef,_⟩ := S.around hm i u z
  obtain ⟨_,y,c,A,B⟩ := S.bar i u.le
  have N : Near r (S.P i z) y := by cases z <;> assumption
  obtain ⟨b,o,ng,_⟩ := full_star d c N p q h k ef
  obtain ⟨a,x,M,G,J,_⟩ := S.step j v w
  have m : a ∈ star (edges r) (S.P i z) := mem_filter.mpr ⟨M,eq.symm ▸ J⟩
  rw [o,mem_insert,mem_insert,mem_singleton] at m
  rcases m with rfl|rfl|rfl
  · exact (disjoint_left.mp (S.dis i j u v ne) t x).elim
  · by_contra bad
    exact disjoint_left.mp (S.dis j _ v (by unfold prev; split <;> omega) bad) x l
  exact (ng G).elim

include hm in
theorem unique (d : Subcubic r) {i j} (u : i < 2*m) (v : j < 2*m) {z w}
    (eq : S.P i z = S.P j w) : i = j ∧ z = w := by
  have same : i = j := by
    by_contra ne
    have a := S.shared hm d u v z w eq ne
    have b := S.shared hm d v u w z eq.symm (Ne.symm ne)
    unfold prev at a b
    split at a <;> split at b <;> omega
  subst j
  refine ⟨rfl,?_⟩
  cases z <;> cases w
  · rfl
  · exact ((S.bar i u.le).1 eq).elim
  · exact ((S.bar i u.le).1 eq.symm).elim
  rfl

end Strip
end Spine

namespace Spine

/-- Each layer consists of a center and two rim vertices. Only the
last link interchanges the two rails. -/
structure Atlas (r : Fin n → Fin n → Prop) (m : ℕ) where
  V : ℕ → Option Bool → Vertex n
  inj : ∀ i j, i < 2*m → j < 2*m → ∀ z w, V i z = V j w → i = j ∧ z = w
  all : ∀ x, ∃ i < 2*m, ∃ z, x = V i z
  rung : ∀ i, i < 2*m → ∀ z, Near r (V i (some z)) (V i none)
  link : ∀ i, i+1 < 2*m → ∀ z, Near r (V i (some z)) (V (i+1) (some z))
  twist : ∀ z, Near r (V (2*m-1) (some z)) (V 0 (some (!z)))

lemma cover (hg : Elementary r) (P : Vertex n → Prop)
    (p : ∃ i, P (.inl i)) (closed : ∀ x y, P x → Near r x y → P y)
    (hn : 2 ≤ n) : ∀ x, P x := by
  let X := univ.filter fun i => P (.inl i)
  let Y := univ.filter fun i => P (.inr i)
  obtain ⟨i,m⟩ := p
  have s := spans hg X Y ⟨i,mem_filter.mpr ⟨mem_univ _,m⟩⟩ (by
    intro a b h
    have u : Near r (.inl a) (.inr b) :=
      ⟨(a,b),mem_filter.mpr ⟨mem_univ _,h⟩,by simp [ends],by simp [ends],by simp⟩
    simp only [X,Y,mem_filter,mem_univ,true_and]
    exact ⟨fun v => closed _ _ v u,fun v => closed _ _ v u.rev⟩)
  have row (a) : P (.inl a) := (mem_filter.mp (show a ∈ X by rw [s]; exact mem_univ _)).2
  rintro (a|b)
  · exact row a
  obtain ⟨a,q⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (degrees hn hg i b).2)
  exact closed _ _ (row a) ⟨(a,b),mem_filter.mpr ⟨mem_univ _,(mem_filter.mp q).2⟩,
    by simp [ends],by simp [ends],by simp⟩

namespace Strip
variable {D : Finset (Edge n)} {a b : Vertex n}
variable (S : Strip r D a b b a (2*m)) (hm : 2 ≤ m) (d : Subcubic r)
  (C : ℕ → Vertex n) (deg : ∀ i, i < 2*m → (star (edges r) (C i)).card = 2)
  (sp : ∀ i, i < 2*m → ∀ z, Near r (S.P i z) (C i))

def pts (i : ℕ) : Option Bool → Vertex n
  | none => C i
  | some z => S.P i z

include S hm d deg sp

lemma pts_inj (i j) (u : i < 2*m) (v : j < 2*m) (z w)
    (eq : S.pts C i z = S.pts C j w) : i = j ∧ z = w := by
  cases z <;> cases w
  · change C i = C j at eq
    have q := (sp j v false).rev
    rw [← eq] at q
    have l := middle (deg i u) (sp i u false) (sp i u true) (S.bar i u.le).1 q
    rcases l with h|h <;> exact ⟨(S.unique hm d v u h).1.symm,rfl⟩
  · rename_i w
    change C i = S.P j w at eq
    have h := deg i u
    rw [eq] at h
    have := S.large j v w
    omega
  · rename_i z
    change S.P i z = C j at eq
    have h := S.large i u z
    rw [eq] at h
    have := deg j v
    omega
  exact ⟨(S.unique hm d u v eq).1,congrArg some (S.unique hm d u v eq).2⟩

lemma pts_all (h : Minimal g r) (x) : ∃ i < 2*m, ∃ z, x = S.pts C i z := by
  let P := fun x => ∃ i < 2*m, ∃ z, x = S.pts C i z
  have u : 0 < 2*m := by omega
  have p : ∃ i, P (.inl i) := by
    have e := (sp 0 u false).opp
    have q : P (S.P 0 false) := ⟨0,u,some false,rfl⟩
    have l : P (C 0) := ⟨0,u,none,rfl⟩
    generalize S.P 0 false = a at e q
    generalize C 0 = b at e l
    cases a <;> cases b <;> first | exact ⟨_,q⟩ | exact ⟨_,l⟩ | exact (e rfl).elim
  refine cover h.candidate.2.1 P p ?_ h.candidate.1 x
  rintro _ y ⟨i,hi,z,rfl⟩ t
  cases z with
  | none =>
    rcases middle (deg i hi) (sp i hi false) (sp i hi true) (S.bar i hi.le).1 t with l|l
    · exact ⟨i,hi,some false,l⟩
    exact ⟨i,hi,some true,l⟩
  | some z =>
    obtain ⟨e,f,_,_,p,q,ge,gf,ne,j,hj,w,m,s,k,hk,b,n,v⟩ := S.around hm i hi z
    obtain ⟨l,o,_,r⟩ := full_star d (deg i hi) (sp i hi z) p q ge gf ne
    obtain ⟨g,a,u,t,neq⟩ := t
    have mem : g ∈ star (edges _) (S.P i z) := mem_filter.mpr ⟨a,u⟩
    rw [o,mem_insert,mem_insert,mem_singleton] at mem
    rcases mem with rfl|rfl|rfl
    · exact ⟨j,hj,some w,other_end u t m neq s.symm⟩
    · exact ⟨k,hk,some b,other_end u t n neq v.symm⟩
    obtain ⟨_,_,_,_,nc⟩ := sp i hi z
    exact ⟨i,hi,none,other_end u t r neq nc⟩

omit deg sp in
theorem atlas (h : Minimal g r) : Nonempty (Atlas r m) := by
  let _ : Nonempty (Vertex n) := ⟨a⟩
  choose! C H using fun i (u : i < 2*m) => (S.bar i u.le).2
  have deg := fun i u => (H i u).1
  have sp (i) (u : i < 2*m) (z) : Near r (S.P i z) (C i) := by
    cases z
    · exact (H i u).2.1
    exact (H i u).2.2
  refine ⟨⟨S.pts C,S.pts_inj hm d C deg sp,S.pts_all hm d C deg sp h,sp,
    fun i u z => S.next i (by omega) z,?_⟩⟩
  intro z
  have l := S.next (2*m-1) (by omega) z
  rw [show 2*m-1+1 = 2*m by omega,S.wrap] at l
  exact l

end Strip
end Spine

namespace Spine
namespace Atlas
variable (A : Atlas r m)

def backwards (_hm : 2 ≤ m) : Atlas r m where
  V i z := A.V (2*m-1-i) z
  inj i j hi hj z w e := by
    obtain ⟨eq,v⟩ := A.inj _ _ (by omega) (by omega) z w e
    exact ⟨by omega,v⟩
  all x := by
    obtain ⟨i,h,z,l⟩ := A.all x
    exact ⟨2*m-1-i,by omega,z,by rw [show 2*m-1-(2*m-1-i) = i by omega,l]⟩
  rung i h z := A.rung _ (by omega) z
  link i h z := by
    have v := A.link (2*m-1-(i+1)) (by omega) z
    rw [show 2*m-1-(i+1)+1 = 2*m-1-i by omega] at v
    exact v.rev
  twist z := by
    simpa using (A.twist (!z)).rev

lemma color (i) (hi : i < 2*m) :
    tone (A.V i none) = (tone (A.V 0 none) + i) % 2 := by
  induction i with
  | zero => have := tone_lt (A.V 0 none); omega
  | succ i ih =>
    have := ih (by omega)
    have := (A.rung i (by omega) false).opp
    have := (A.rung (i+1) hi false).opp
    have := (A.link i hi false).opp
    have := tone_lt (A.V i (some false))
    have := tone_lt (A.V (i+1) (some false))
    have := tone_lt (A.V (i+1) none)
    omega

include A in
lemma orient (hm : 2 ≤ m) : ∃ B : Atlas r m, tone (B.V 0 none) = 0 := by
  by_cases h : tone (A.V 0 none) = 0
  · exact ⟨A,h⟩
  refine ⟨A.backwards hm,?_⟩
  change tone (A.V (2*m-1-0) none) = 0
  rw [A.color _ (by omega)]
  have := tone_lt (A.V 0 none)
  omega

def port (i : ℕ) : Option Bool :=
  if i % 3 = 0 then none else some (decide (i % 3 = 2))

def layer (z i : ℕ) := 2*(i/3) + (if i%3 = 0 then z else 1-z)

def label (z : ℕ) (i : Fin (3*m)) := A.V (layer z i.val) (port i.val)

lemma label_color (c : tone (A.V 0 none) = 0) (z) (hz : z < 2) (i : Fin (3*m)) :
    tone (A.label z i) = z := by
  have l : layer z i.val < 2*m := by unfold layer; split <;> omega
  have a := A.color _ l
  rw [c] at a
  unfold label port
  split
  · unfold layer at *
    split_ifs at *
    omega
  have := (A.rung _ l (decide (i.val%3 = 2))).opp
  have := tone_lt (A.V (layer z i.val) (some (decide (i.val%3 = 2))))
  unfold layer at *
  split_ifs at *
  omega

lemma label_inj (z) (hz : z < 2) : Function.Injective (A.label z) := by
  intro i j h
  obtain ⟨e,w⟩ := A.inj _ _ (show layer z i.val < 2*m by unfold layer; split <;> omega)
    (show layer z j.val < 2*m by unfold layer; split <;> omega) _ _ h
  unfold port at w
  unfold layer at e
  apply Fin.ext
  split_ifs at w e <;> simp at w <;> omega

lemma label_onto (c : tone (A.V 0 none) = 0) (x : Vertex n) :
    ∃ i, A.label (tone x) i = x := by
  obtain ⟨i,h,z,rfl⟩ := A.all x
  have a := A.color i h
  rw [c] at a
  cases z with
  | none =>
    refine ⟨⟨3*(i/2),by omega⟩,?_⟩
    unfold label
    rw [show layer (tone (A.V i none)) (3*(i/2)) = i by unfold layer; split <;> omega,
      show port (3*(i/2)) = none by unfold port; rw [if_pos (by omega : 3*(i/2)%3 = 0)]]
  | some z =>
    have := (A.rung i h z).opp
    have := tone_lt (A.V i (some z))
    let t := 3*(i/2) + (if z then 2 else 1)
    have b : t % 3 = (if z then 2 else 1) := by unfold t; split <;> omega
    refine ⟨⟨t,by unfold t; split <;> omega⟩,?_⟩
    unfold label
    rw [show layer (tone (A.V i (some z))) t = i by unfold layer t; split_ifs <;> omega,
      show port t = some z by unfold port; rw [b]; cases z <;> rfl]

lemma shore (c : tone (A.V 0 none) = 0) (z) (hz : z < 2)
    (f : Fin n → Vertex n) (inj : Function.Injective f)
    (on : ∀ x, tone x = z ↔ ∃ j, f j = x) :
    ∃ E : Fin (3*m) ≃ Fin n, ∀ i, f (E i) = A.label z i := by
  choose p h using fun i => (on _).mp (A.label_color c z hz i)
  have bi : Function.Bijective p := by
    constructor
    · intro i j e
      apply A.label_inj z hz
      rw [← h,← h,e]
    intro j
    obtain ⟨i,l⟩ := A.label_onto c (f j)
    rw [(on _).mpr ⟨j,rfl⟩] at l
    exact ⟨i,inj ((h i).trans l)⟩
  exact ⟨Equiv.ofBijective _ bi,h⟩

end Atlas
end Spine

/-- A stem on 3m vertices per side, in blocks of three. Offset zero is a
rung center. Offsets one and two lie on the rim. Between blocks the
two rails continue straight except for the twist at the end. -/
def stemGraph (m : ℕ) (i j : Fin (3*m)) : Prop :=
  (i.val%3 = 0 ∧ (j.val = i.val+1 ∨ j.val = i.val+2)) ∨
  (i.val%3 ≠ 0 ∧ (j.val = i.val-i.val%3 ∨ j = i ∨ j.val = i.val+3 ∨
    (3*m ≤ i.val+3 ∧ j.val = 3-i.val%3)))

namespace Spine
namespace Atlas
variable (A : Atlas r m)

lemma center {i : Fin (3*m)} (z) (h : i.val%3 = 0) :
    A.label z i = A.V (2*(i.val/3)+z) none := by simp [label,port,layer,h]

lemma rail {i : Fin (3*m)} (z) (h : i.val%3 ≠ 0) :
    A.label z i = A.V (2*(i.val/3)+(1-z)) (some (decide (i.val%3 = 2))) := by
  simp [label,port,layer,h]

theorem contact {i j} (e : stemGraph m i j) : Near r (A.label 0 i) (A.label 1 j) := by
  rcases e with ⟨h,x⟩|⟨h,x⟩
  · rw [A.center 0 h,A.rail 1 (show j.val%3 ≠ 0 by omega),
      show j.val/3 = i.val/3 by omega]
    exact (A.rung _ (by omega) _).rev
  rw [A.rail 0 h]
  rcases x with t|rfl|t|⟨u,t⟩
  · rw [A.center 1 (show j.val%3 = 0 by omega),show j.val/3 = i.val/3 by omega]
    exact A.rung _ (by omega) _
  · rw [A.rail 1 h]
    exact (A.link (2*(j.val/3)) (by omega) _).rev
  · rw [A.rail 1 (show j.val%3 ≠ 0 by omega),show j.val%3 = i.val%3 by omega,
      show 2*(j.val/3)+(1-1) = 2*(i.val/3)+(1-0)+1 by omega]
    exact A.link _ (by omega) _
  rw [A.rail 1 (show j.val%3 ≠ 0 by omega),
    show 2*(i.val/3)+(1-0) = 2*m-1 by omega,
    show 2*(j.val/3)+(1-1) = 0 by omega,
    show decide (j.val%3 = 2) = !decide (i.val%3 = 2) by
      by_cases b : i.val%3 = 2
      · simp [b,show j.val%3 ≠ 2 by omega]
      simp [b,show j.val%3 = 2 by omega]]
  exact A.twist _

theorem support (c : tone (A.V 0 none) = 0) :
    ∃ X Y : Fin (3*m) ≃ Fin n, ∀ i j, stemGraph m i j → r (X i) (Y j) := by
  obtain ⟨X,hx⟩ := A.shore c 0 (by decide) Sum.inl Sum.inl_injective
    (by rintro (x|x) <;> simp [tone])
  obtain ⟨Y,hy⟩ := A.shore c 1 (by decide) Sum.inr Sum.inr_injective
    (by rintro (x|x) <;> simp [tone])
  refine ⟨X,Y,fun i j e => Near.inc ?_⟩
  rw [hx,hy]
  exact A.contact e

end Atlas

/-- Concatenate the three pairs of opposite grid paths and read off
the actual stem support, preserving the host's outside matching. -/
theorem indexed (K : Grid r) (h : Minimal g r) (d : Subcubic r) (s : K.Stem)
    {M : Model g r} (st : M.Strict) : ∃ m, 2 ≤ m ∧ Extension.Copy g (stemGraph m) := by
  obtain ⟨D,a,b,m,hm,⟨S⟩⟩ := cycle K h d s
  obtain ⟨A⟩ := S.atlas hm d h
  obtain ⟨B,c⟩ := A.orient hm
  obtain ⟨X,Y,inc⟩ := B.support c
  exact ⟨m,hm,relabel_model st X Y inc⟩

end Spine

namespace Extension

variable {a i j t : Fin n}

lemma turn_inj (a : Fin n) : Function.Injective (turnRow a) := by
  intro x y h
  unfold turnRow at h
  split_ifs at h <;> simp only [Fin.ext_iff,Fin.val_succ,Fin.val_zero] at * <;> omega

lemma turn_spare (a : Fin n) (z : Fin (n+2)) :
    z ∉ Set.range (turnRow a) ↔ z = 1 ∨ z = a.succ.succ := by
  constructor
  · intro p
    cases z using Fin.cases with
    | zero => exact (p ⟨a,by simp [turnRow]⟩).elim
    | succ z =>
      cases z using Fin.cases with
      | zero => exact .inl rfl
      | succ z =>
        by_cases q : z = a
        · exact .inr (by rw [q])
        exact (p ⟨z,by simp [turnRow,q]⟩).elim
  rintro (rfl|rfl) ⟨y,h⟩ <;> unfold turnRow at h <;> split at h <;> simp only [Fin.ext_iff,Fin.val_succ,Fin.val_zero,Fin.val_one] at * <;> omega

lemma turn_layout (ia : i ≠ a) (deg : TwoArms r a) (aj : r a j) :
    Layout r (turnRow a) (turnFirst a i j) := by
  refine ⟨turn_inj a,?_,?_⟩
  · intro x y _
    unfold turnFirst
    rw [turn_spare]
    split_ifs <;> simp
  intro x y u v p q e h
  have ex (x y : Fin n) : turnFirst a i j x y = a.succ.succ ↔ x = a ∧ y ≠ j := by
    simp only [turnFirst,turnRow]
    split_ifs <;> simp only [Fin.ext_iff,Fin.val_succ,Fin.val_zero,Fin.val_one] at * <;> first | omega | simp_all
  have ey (x y : Fin n) : turnFirst a i j x y = 1 ↔ x = i ∧ y = j := by
    simp only [turnFirst,turnRow]
    split_ifs <;> simp only [Fin.ext_iff,Fin.val_succ,Fin.val_zero,Fin.val_one] at * <;> first | omega | simp_all
  by_cases hx : x = a ∧ y ≠ j
  · obtain ⟨rfl,hy⟩ := hx
    obtain ⟨rfl,hv⟩ := (ex u v).mp (e.symm.trans ((ex x y).mpr ⟨rfl,hy⟩))
    exact ⟨rfl,deg _ _ _ aj p q hy hv⟩
  by_cases hy : x = i ∧ y = j
  · have hv := (ey u v).mp (e.symm.trans ((ey x y).mpr hy))
    exact ⟨hy.1.trans hv.1.symm,hy.2.trans hv.2.symm⟩
  have hu : ¬(u = a ∧ v ≠ j) := fun z => hx ((ex _ _).mp (e.trans ((ex _ _).mpr z)))
  have hv : ¬(u = i ∧ v = j) := fun z => hy ((ey _ _).mp (e.trans ((ey _ _).mpr z)))
  simp only [turnFirst,if_neg hx,if_neg hy,if_neg hu,if_neg hv] at e h
  exact ⟨h.resolve_right (fun o => o ⟨y,rfl⟩),turn_inj a e⟩

lemma turn_image (ne : a ≠ j) :
    turnPerm a j 0 = a.succ.succ ∧ turnPerm a j 1 = 1 ∧
    turnPerm a j a.succ.succ = j.succ.succ ∧
    turnPerm a j j.succ.succ = 0 ∧
    ∀ x : Fin n, x ≠ a → x ≠ j → turnPerm a j x.succ.succ = x.succ.succ := by
  have o (x : Fin n) : (1 : Fin (n+2)) ≠ x.succ.succ := by simp [Fin.ext_iff]
  have z (x : Fin n) : (0 : Fin (n+2)) ≠ x.succ.succ := by simp [Fin.ext_iff]
  simp [turnPerm,swap_apply_def,ne,o,z]
  intro x xa xj
  simp [xa,xj]

lemma turn_first (ia : i ≠ a) (ne : a ≠ j) :
    turnPerm a j (turnFirst a i j a j) = 0 ∧
    turnPerm a j (turnFirst a i j i j) = 1 ∧
    (∀ y, y ≠ j → turnPerm a j (turnFirst a i j a y) = j.succ.succ) ∧
    ∀ x y, x ≠ a → ¬(x = i ∧ y = j) →
      turnPerm a j (turnFirst a i j x y) = if y = j then 0 else y.succ.succ := by
  obtain ⟨z,o,l,b,f⟩ := turn_image ne
  refine ⟨by simp [turnFirst,turnRow,ia.symm,ne.symm,b],by simp [turnFirst,o],
    fun y h => by simp [turnFirst,h,l],?_⟩
  intro x y xa p
  by_cases e : y = j
  · subst y
    simp [turnFirst,turnRow,xa,show x ≠ i from fun h => p ⟨h,rfl⟩,ne.symm,b]
  by_cases v : y = a
  · subst y
    simp [turnFirst,turnRow,xa,ne,z]
  simp [turnFirst,turnRow,xa,e,v,f _ v e]

end Extension

namespace Extension

/-- The repeated-column shortcut works at any bivalent departure
whose label differs from the column label, provided the column has
no neighbors besides the departure and the two attaching rows. -/
lemma turn_of_arms {a i j t : Fin n} (p : Arm r a i j) (q : Arm r a t j)
    (it : i ≠ t) (ne : a ≠ j) (deg : TwoArms r a)
    (col : ∀ x, r x j → x = a ∨ x = i ∨ x = t) : Turn r a i j t := by
  obtain ⟨z,o,l,b,f⟩ := turn_image ne
  obtain ⟨A,I,B,F⟩ := turn_first p.1 ne
  have dest (y) (v : y ≠ j) : y.succ.succ = turnPerm a j (turnRow a y) := by
    by_cases u : y = a
    · subst y
      simp [turnRow,z]
    simp [turnRow,u,f y u v]
  refine ⟨turn_layout p.1 deg p.2.1,?_,?_,?_,?_,?_,?_⟩
  · intro x h
    rcases (turn_spare a x).mp h with rfl|rfl
    · rw [o]
      exact ⟨.inl rfl,fun e => Fin.succ_ne_zero t e.1.symm⟩
    rw [l]
    exact ⟨⟨p.2.1,fun e => p.1 e.1.symm⟩,fun e => q.1 (Fin.succ_injective _ e.1).symm⟩
  · intro x y h
    by_cases xa : x = a
    · subst x
      rw [turnRow,if_pos rfl]
      by_cases yj : y = j
      · subst y
        rw [A]
        exact Or.inl rfl
      rw [B y yj]
      exact Or.inr rfl
    rw [turnRow,if_neg xa]
    by_cases e : x = i ∧ y = j
    · obtain ⟨rfl,rfl⟩ := e
      rw [I]
      exact ⟨.inl rfl,fun e => Fin.succ_ne_zero _ e.2.symm⟩
    rw [F x y xa e]
    split
    · next yj =>
        subst y
        have xt := ((col x h).resolve_left xa).resolve_left (fun v => e ⟨v,rfl⟩)
        exact Or.inl (congrArg Fin.succ xt)
    next yj =>
      exact ⟨⟨h,e⟩,fun v => yj (Fin.succ_injective _ v.2)⟩
  · intro x y h v
    unfold turnFirst at v ⊢
    split
    · next e =>
        rw [← dest y e.2]
        rw [e.1] at h
        exact ⟨⟨h,fun w => e.2 w.2⟩,fun w => e.2 (Fin.succ_injective _ w.2)⟩
    split
    · next e =>
        rw [e.2,turnRow,if_neg ne.symm,b]
        exact Or.inr rfl
    split_ifs at v
    exact (v ⟨y,rfl⟩).elim
  · exact fun y h => dest y (fun e => h (e.symm ▸ p.2.1))
  · intro x y xa h
    have yj : y ≠ j := fun e => h (e.symm ▸ p.2.1)
    simp [turnFirst,xa,yj]
  intro u v h w
  cases u using Fin.cases with
  | zero => exact False.elim w
  | succ u =>
    cases u using Fin.cases with
    | zero =>
      cases v using Fin.cases with
      | zero => exact (Fin.succ_ne_zero t (Eq.symm w)).elim
      | succ v => exact False.elim w
    | succ x =>
      cases v using Fin.cases with
      | zero =>
        obtain rfl : x = t := Fin.succ_injective _ w
        refine ⟨x,j,q.2.2,q.1,.inl rfl,by simp [turnRow,q.1],?_⟩
        rw [F _ _ q.1 (fun v => it v.1.symm),if_pos rfl]
      | succ v =>
        cases v using Fin.cases with
        | zero =>
          obtain rfl : x = i := w
          exact ⟨x,j,p.2.2,p.1,.inl rfl,by simp [turnRow,p.1],I.symm⟩
        | succ y =>
          change x ≠ a at w
          change (r x y ∧ ¬(x = i ∧ y = j)) ∧ ¬(x.succ = t.succ ∧ y.succ = j.succ) at h
          have yj : y ≠ j := by
            rintro rfl
            have xt := ((col x h.1.1).resolve_left w).resolve_left (fun z => h.1.2 ⟨z,rfl⟩)
            exact h.2 ⟨congrArg Fin.succ xt,rfl⟩
          exact ⟨x,y,h.1.1,w,.inr rfl,by simp [turnRow,w],by rw [F _ _ w h.1.2,if_neg yj]⟩

end Extension

namespace Spine
open Extension

lemma arms {a i j : Fin (3*m)} (ha : a.val = 0) (p : Arm (stemGraph m) a i j) :
    (j.val = 1 ∨ j.val = 2) ∧ (i = j ∨ i.val + j.val = 3*m) := by
  obtain ⟨ia,aj,ij⟩ := p
  unfold stemGraph at aj ij
  omega

/-- Minimize the extension from the first rung center. A second
interior split, if present, is on the opposite rail. -/
theorem short_stem (hm : 2 ≤ m) (h : Copy g (stemGraph m))
    (he : Expands g) (hc : ∀ j, (univ.filter fun i => g i j).card = 3)
    (a : Fin (3*m)) (ha : a.val = 0) : Short g (stemGraph m) a := by
  obtain ⟨M,st⟩ := h
  have row (j) : stemGraph m a j ↔ j.val = 1 ∨ j.val = 2 := by
    unfold stemGraph
    omega
  have deg : TwoArms (stemGraph m) a := by
    intro j i l x y z u v
    rw [row] at x y z
    omega
  refine short st he hc {⟨1,by omega⟩,⟨2,by omega⟩} card_le_two
    ⟨a,by simp [Fin.ext_iff,ha]⟩ (by intro j; simp [row,Fin.ext_iff]) deg ?_
  intro i j t p q ne
  obtain ⟨v,hi⟩ := arms ha p
  have ht := (arms ha q).2
  refine turn_of_arms p q ne (by omega) deg ?_
  intro x h
  by_cases e : x = a
  · exact .inl e
  have := (arms ha (i := x) (j := j) ⟨e,p.2.1,h⟩).2
  omega

end Spine

/-- Stem step of RST 4.11. A shortest extension of the
indexed stem yields Bud or a strictly smaller indexed stem. -/
def Classification := ∀ k m : ℕ, ∀ g : Fin k → Fin k → Prop,
  3 ≤ k → (∀ i, (univ.filter (g i)).card = 3) →
  (∀ j, (univ.filter fun i => g i j).card = 3) →
  Expands g → Pfaffian g → 2 ≤ m → Extension.Copy g (stemGraph m) →
  ∀ a : Fin (3*m), a.val = 0 → Extension.Short g (stemGraph m) a →
    Extension.Copy g budGraph ∨ ∃ t, 2 ≤ t ∧ t < m ∧ Extension.Copy g (stemGraph t)

namespace Spine
open Extension

instance (m) (i j : Fin (3*m)) : Decidable (stemGraph m i j) := by
  unfold stemGraph
  infer_instance

local instance {s : Fin n → Fin n → Prop} [DecidableRel s]
    (e : Edge n) (i j : Fin n) : Decidable (erase s e i j) := by
  unfold erase
  infer_instance

/- Each of the following obstructions allows one rail edge to
be absent in each interval that will be shortened. -/

lemma reject_rim (hs : Pfaffian (addEdge (erase (erase (stemGraph 2) (1,4)) (4,4)) 0 4)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 6) := swap 0 1 * swap 2 5 * swap 3 4 * swap 4 5
  let b : Perm (Fin 6) := swap 0 2 * swap 3 4
  let c : Perm (Fin 6) := swap 0 4 * swap 1 4 * swap 3 5 * swap 4 5
  let d : Perm (Fin 6) := swap 0 1 * swap 3 4
  let e : Perm (Fin 6) := swap 0 2 * swap 1 2 * swap 2 5 * swap 3 4
  let f : Perm (Fin 6) := swap 0 4 * swap 2 4 * swap 3 5
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_cross_first (hs : Pfaffian (attach (attach (erase (stemGraph 2) (1,4)) 0 1 1) 0 3 3)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 8) := swap 0 4 * swap 1 4 * swap 2 3 * swap 3 4 * swap 5 6
  let b : Perm (Fin 8) := swap 2 4 * swap 3 4 * swap 4 7 * swap 5 6
  let c : Perm (Fin 8) := swap 1 3 * swap 2 3 * swap 4 7 * swap 5 6 * swap 6 7
  let d : Perm (Fin 8) := swap 2 3 * swap 4 7 * swap 5 6 * swap 6 7
  let e : Perm (Fin 8) := swap 1 3 * swap 2 4 * swap 5 6
  let f : Perm (Fin 8) := swap 0 4 * swap 1 4 * swap 2 4 * swap 3 4 * swap 4 7 * swap 5 6
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_cross_last (hs : Pfaffian (attach (attach (erase (stemGraph 2) (1,4)) 0 1 1) 0 5 3)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 8) := swap 0 4 * swap 1 4 * swap 2 3 * swap 3 4 * swap 5 6
  let b : Perm (Fin 8) := swap 2 4 * swap 3 4 * swap 4 7 * swap 5 6
  let c : Perm (Fin 8) := swap 1 3 * swap 2 3 * swap 5 6
  let d : Perm (Fin 8) := swap 2 3 * swap 5 6
  let e : Perm (Fin 8) := swap 1 3 * swap 2 4 * swap 5 6
  let f : Perm (Fin 8) := swap 0 4 * swap 1 4 * swap 2 4 * swap 3 4 * swap 4 7 * swap 5 6
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_adj_0 (hs : Pfaffian (addEdge (attach (erase (stemGraph 2) (2,5)) 0 1 1) 0 1)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 7) := swap 0 1 * swap 1 2 * swap 4 5
  let b : Perm (Fin 7) := swap 1 3 * swap 2 5 * swap 4 6 * swap 5 6
  let c : Perm (Fin 7) := swap 0 2 * swap 1 2 * swap 4 5
  let d : Perm (Fin 7) := swap 1 2 * swap 4 5
  let e : Perm (Fin 7) := swap 0 2 * swap 1 3 * swap 4 5
  let f : Perm (Fin 7) := swap 0 1 * swap 2 5 * swap 4 6 * swap 5 6
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_adj_last (hs : Pfaffian (addEdge (attach (erase (stemGraph 2) (1,4)) 0 1 1) 0 4)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 7) := swap 1 2 * swap 4 6
  let b : Perm (Fin 7) := swap 0 4 * swap 1 2 * swap 2 4 * swap 3 4 * swap 4 5
  let c : Perm (Fin 7) := swap 1 3 * swap 2 3 * swap 3 6 * swap 4 5
  let d : Perm (Fin 7) := swap 1 2 * swap 4 5
  let e : Perm (Fin 7) := swap 1 2 * swap 3 6 * swap 4 5 * swap 5 6
  let f : Perm (Fin 7) := swap 0 4 * swap 1 3 * swap 2 4 * swap 4 6
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_inner (hs : Pfaffian (addEdge (erase (erase (stemGraph 3) (1,4)) (4,7)) 0 3)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 9) := swap 0 1 * swap 2 5 * swap 3 4 * swap 5 8 * swap 6 7 * swap 7 8
  let b : Perm (Fin 9) := swap 0 2 * swap 3 4 * swap 6 7
  let c : Perm (Fin 9) := swap 0 3 * swap 1 3 * swap 3 5 * swap 5 8 * swap 6 7
  let d : Perm (Fin 9) := swap 0 1 * swap 3 4 * swap 6 7
  let e : Perm (Fin 9) := swap 0 2 * swap 1 2 * swap 2 5 * swap 3 4 * swap 5 8 * swap 6 7
  let f : Perm (Fin 9) := swap 0 3 * swap 2 3 * swap 3 5 * swap 5 8 * swap 6 7 * swap 7 8
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma reject_split_inner (hs : Pfaffian (addEdge (attach (erase (erase (stemGraph 3) (1,4)) (7,7)) 0 1 1) 0 4)) : False := by
  obtain ⟨w,_,h⟩ := hs
  let a : Perm (Fin 10) := swap 1 2 * swap 4 6 * swap 7 8
  let b : Perm (Fin 10) := swap 1 2 * swap 3 6 * swap 4 5 * swap 6 9 * swap 7 8 * swap 8 9
  let c : Perm (Fin 10) := swap 0 4 * swap 1 2 * swap 2 4 * swap 3 4 * swap 4 5 * swap 5 8 * swap 7 9
  let d : Perm (Fin 10) := swap 1 2 * swap 4 5 * swap 7 8
  let e : Perm (Fin 10) := swap 1 2 * swap 3 6 * swap 4 5 * swap 5 8 * swap 6 8 * swap 7 9
  let f : Perm (Fin 10) := swap 0 4 * swap 1 2 * swap 2 4 * swap 3 4 * swap 4 6 * swap 6 9 * swap 7 8 * swap 8 9
  refine triple_obstruction (w := w) h a b c d e f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +revert

lemma bud_layout {s : Fin m → Fin m → Prop} (A : Fin 5 → Fin m) (D : Perm (Fin m))
    (F : Fin 5 → Fin 5 → Fin m) (l : Layout budGraph A F)
    (diag : ∀ z, z ∉ Set.range A → s z (D z))
    (front : ∀ i j, budGraph i j → s (A i) (D (F i j)))
    (back : ∀ i j, budGraph i j → F i j ∉ Set.range A → s (F i j) (D (A j)))
    (h : Copy g s) : Copy g budGraph := by
  refine l.realize (D := D) ?_ h
  rintro _ _ (⟨o,rfl⟩|⟨i,j,f,rfl,rfl⟩|⟨i,j,f,o,rfl,rfl⟩)
  · exact diag _ o
  · exact front i j f
  exact back i j f o

lemma base_direct (h : Copy g (addEdge (stemGraph 2) 0 0)) : Copy g budGraph := by
  let A : Fin 5 → Fin 6 := fun x => if x = 0 then 4 else if x = 1 then 2 else if x = 2 then 5 else if x = 3 then 1 else 3
  let D : Perm (Fin 6) := swap 1 2
  let F : Fin 5 → Fin 5 → Fin 6 := fun x y => if x = 1 ∧ y = 1 then 0 else A y
  refine bud_layout A D F ⟨?_,?_,?_⟩ ?_ ?_ ?_ h
  all_goals
    try simp only [Set.mem_range,Function.Injective]
    decide +revert

lemma base_14 (h : Copy g (attach (attach (stemGraph 2) 0 1 1) 0 2 5)) : Copy g budGraph := by
  let A : Fin 5 → Fin 8 := fun x => if x = 0 then 7 else if x = 1 then 1 else if x = 2 then 6 else if x = 3 then 4 else 5
  let D : Perm (Fin 8) := swap 1 4 * swap 2 4 * swap 3 4
  let F : Fin 5 → Fin 5 → Fin 8 := fun x y => if x = 1 ∧ y = 1 then 2 else if x = 1 ∧ y = 2 then 0 else A y
  refine bud_layout A D F ⟨?_,?_,?_⟩ ?_ ?_ ?_ h
  all_goals
    try simp only [Set.mem_range,Function.Injective]
    decide +revert

lemma base_34 (h : Copy g (attach (attach (stemGraph 2) 0 1 1) 0 4 5)) : Copy g budGraph := by
  let A : Fin 5 → Fin 8 := fun x => if x = 0 then 3 else if x = 1 then 4 else if x = 2 then 2 else if x = 3 then 0 else 6
  let D : Perm (Fin 8) := swap 0 2 * swap 1 3 * swap 2 4 * swap 3 6 * swap 5 7
  let F : Fin 5 → Fin 5 → Fin 8 := fun x y => if x = 1 ∧ y = 1 then 5 else if x = 2 ∧ y = 1 then 1 else A y
  refine bud_layout A D F ⟨?_,?_,?_⟩ ?_ ?_ ?_ h
  all_goals
    try simp only [Set.mem_range,Function.Injective]
    decide +revert

lemma base_44 (h : Copy g (attach (attach (stemGraph 2) 0 1 1) 0 5 5)) : Copy g budGraph := by
  let A : Fin 5 → Fin 8 := fun x => if x = 0 then 7 else if x = 1 then 6 else if x = 2 then 1 else if x = 3 then 3 else 0
  let D : Perm (Fin 8) := swap 0 3 * swap 1 3 * swap 2 4 * swap 3 5 * swap 5 7 * swap 6 7
  let F : Fin 5 → Fin 5 → Fin 8 := fun x y => if x = 0 ∧ y = 0 then 5 else if x = 1 ∧ y = 1 then 2 else A y
  refine bud_layout A D F ⟨?_,?_,?_⟩ ?_ ?_ ?_ h
  all_goals
    try simp only [Set.mem_range,Function.Injective]
    decide +revert

lemma base_25 (h : Copy g (attach (attach (stemGraph 2) 0 1 1) 0 3 6)) : Copy g budGraph := by
  let A : Fin 5 → Fin 8 := fun x => if x = 0 then 3 else if x = 1 then 4 else if x = 2 then 1 else if x = 3 then 7 else 0
  let D : Perm (Fin 8) := swap 0 1 * swap 2 4 * swap 3 7 * swap 4 7 * swap 5 6
  let F : Fin 5 → Fin 5 → Fin 8 := fun x y => if x = 0 ∧ y = 0 then 5 else if x = 1 ∧ y = 1 then 2 else A y
  refine bud_layout A D F ⟨?_,?_,?_⟩ ?_ ?_ ?_ h
  all_goals
    try simp only [Set.mem_range,Function.Injective]
    decide +revert

lemma base_35 (h : Copy g (attach (attach (stemGraph 2) 0 1 1) 0 4 6)) : Copy g budGraph := by
  let A : Fin 5 → Fin 8 := fun x => if x = 0 then 3 else if x = 1 then 4 else if x = 2 then 2 else if x = 3 then 5 else 6
  let D : Perm (Fin 8) := swap 0 7 * swap 1 3 * swap 2 4 * swap 3 6 * swap 4 7 * swap 5 7
  let F : Fin 5 → Fin 5 → Fin 8 := fun x y => if x = 1 ∧ y = 1 then 0 else if x = 2 ∧ y = 1 then 1 else A y
  refine bud_layout A D F ⟨?_,?_,?_⟩ ?_ ?_ ?_ h
  all_goals
    try simp only [Set.mem_range,Function.Injective]
    decide +revert

lemma base_55 (h : Copy g (attach (attach (stemGraph 2) 0 1 1) 0 6 6)) : Copy g budGraph := by
  let A : Fin 5 → Fin 8 := fun x => if x = 0 then 3 else if x = 1 then 1 else if x = 2 then 4 else if x = 3 then 6 else 5
  let D : Perm (Fin 8) := swap 1 4 * swap 2 3 * swap 3 6 * swap 4 7 * swap 5 6 * swap 6 7
  let F : Fin 5 → Fin 5 → Fin 8 := fun x y => if x = 1 ∧ y = 1 then 2 else if x = 1 ∧ y = 2 then 0 else A y
  refine bud_layout A D F ⟨?_,?_,?_⟩ ?_ ?_ ?_ h
  all_goals
    try simp only [Set.mem_range,Function.Injective]
    decide +revert

end Spine

namespace Spine
open Extension Layout

/-- Relabel both shores before extending a stem. -/
def MapsToGraph (r s : Fin n → Fin n → Prop) (X Y : Perm (Fin n)) :=
  ∀ i j, r i j ↔ s (X i) (Y j)

section
variable {s : Fin n → Fin n → Prop} {X Y : Perm (Fin n)}

lemma MapsToGraph.push (f : MapsToGraph r s X Y) (h : Copy g r) : Copy g s := by
  obtain ⟨_,u⟩ := h
  refine relabel_model u X.symm Y.symm ?_
  intro i j e
  simpa only [f _ _,apply_symm_apply] using e

lemma MapsToGraph.add (f : MapsToGraph r s X Y) (a b : Fin n) :
    MapsToGraph (addEdge r a b) (addEdge s (X a) (Y b)) X Y := by
  intro x y
  simp only [addEdge,f x y,X.injective.eq_iff,Y.injective.eq_iff]

lemma MapsToGraph.splitEdge (f : MapsToGraph r s X Y) (a i j : Fin n) :
    MapsToGraph (attach r a i j) (attach s (X a) (X i) (Y j)) (liftPerm X) (liftPerm Y) := by
  intro x y
  cases x using Fin.cases <;> cases y using Fin.cases <;>
    simp [attach,f _ _,X.injective.eq_iff,Y.injective.eq_iff,Ne.symm (Fin.succ_ne_zero _)]

lemma MapsToGraph.ending {a b : Fin n} {p : Prop} (f : MapsToGraph r s X Y)
    (h : EndAt g r a b p) : EndAt g s (X a) (Y b) p := by
  rcases h with d|⟨hp,i,e,u⟩
  · exact .inl ((f.add a b).push d)
  exact .inr ⟨hp,X i,(f i b).mp e,(f.splitEdge a i b).push u⟩

lemma MapsToGraph.trans' {t : Fin n → Fin n → Prop} {A B : Perm (Fin n)}
    (f : MapsToGraph r s X Y) (l : MapsToGraph s t A B) :
    MapsToGraph r t (X.trans A) (Y.trans B) := fun i j => (f i j).trans (l _ _)

end

def flipRail (x : Fin (3*m)) : Fin (3*m) :=
  ⟨if x.val%3 = 0 then x.val else if x.val%3 = 1 then x.val+1 else x.val-1,
   by split_ifs <;> omega⟩

def revRow (x : Fin (3*m)) : Fin (3*m) :=
  ⟨if x.val = 0 then 0 else 3*m-x.val,by split <;> omega⟩

def revCol (x : Fin (3*m)) : Fin (3*m) :=
  ⟨if x.val%3 = 0 then 3*m-3-x.val else if x.val < 3 then x.val else 3*m+3-x.val,
   by split_ifs <;> omega⟩

lemma flip_invol : Function.Involutive (@flipRail m) := by
  intro x
  apply Fin.ext
  simp only [flipRail]
  split_ifs <;> omega

lemma revR_invol : Function.Involutive (@revRow m) := by
  intro x
  apply Fin.ext
  simp only [revRow]
  split_ifs <;> omega

lemma revC_invol : Function.Involutive (@revCol m) := by
  intro x
  apply Fin.ext
  simp only [revCol]
  split_ifs <;> omega

def flipP (m) := (@flip_invol m).toPerm
def revR (m) := (@revR_invol m).toPerm
def revC (m) := (@revC_invol m).toPerm

lemma flip_edge (x y : Fin (3*m)) (e : stemGraph m x y) :
    stemGraph m (flipRail x) (flipRail y) := by
  simp only [stemGraph,Fin.ext_iff,flipRail] at *
  split_ifs <;> omega

lemma rev_edge (x y : Fin (3*m)) (e : stemGraph m x y) :
    stemGraph m (revRow x) (revCol y) := by
  simp only [stemGraph,Fin.ext_iff,revRow,revCol] at *
  split_ifs <;> omega

lemma flip_map : MapsToGraph (stemGraph m) (stemGraph m) (flipP m) (flipP m) := by
  intro i j
  refine ⟨flip_edge i j,fun h => ?_⟩
  simpa only [flip_invol i,flip_invol j] using flip_edge (flipRail i) (flipRail j) h

lemma rev_map : MapsToGraph (stemGraph m) (stemGraph m) (revR m) (revC m) := by
  intro i j
  refine ⟨rev_edge i j,fun h => ?_⟩
  simpa only [revR_invol i,revC_invol j] using rev_edge (revRow i) (revCol j) h


section
variable {a i j : Fin (3*m)}

lemma rise (ha : a.val = 0) (hi : i.val = 1) (p : Arm (stemGraph m) a j i) :
    ∃ X Y, MapsToGraph (stemGraph m) (stemGraph m) X Y ∧
      X a = a ∧ X j = i ∧ Y i = i := by
  rcases (arms ha p).2 with rfl|last
  · exact ⟨Equiv.refl _,Equiv.refl _,fun _ _ => Iff.rfl,rfl,rfl,rfl⟩
  refine ⟨_,_,rev_map,?_,?_,?_⟩
  · change revRow a = a
    exact Fin.ext (by simp [revRow,ha])
  · change revRow j = i
    exact Fin.ext (by simp only [revRow]; split <;> omega)
  change revCol i = i
  exact Fin.ext (by simp [revCol,hi])

lemma normalize_arm (ha : a.val = 0) (hi : i.val = 1)
    {x y : Fin (3*m)} (p : Arm (stemGraph m) a x y) :
    ∃ X Y, MapsToGraph (stemGraph m) (stemGraph m) X Y ∧
      X a = a ∧ X x = i ∧ Y y = i := by
  rcases (arms ha p).1 with e|e
  · obtain rfl : y = i := by omega
    exact rise ha (by omega) p
  have f := @flip_map m
  have fix : flipP m a = a := Fin.ext (by change (flipRail a).val = _; simp [flipRail,ha])
  have fi : flipP m y = i := Fin.ext (by change (flipRail y).val = _; simp [flipRail,hi,e])
  have q : Arm (stemGraph m) a (flipP m x) i := by
    unfold Arm
    rw [← fix,← fi]
    exact ⟨(flipP m).injective.ne p.1,(f a y).mp p.2.1,(f x y).mp p.2.2⟩
  obtain ⟨X,Y,l,xa,xx,yy⟩ := rise ha hi q
  exact ⟨_,_,f.trans' l,by simp [fix,xa],xx,by simp [fi,yy]⟩

/-- Reversing a split interchanges the two pieces of its old column. -/
lemma switch_split {b v w u : Fin n} (e : ∀ x, r x u ↔ x = b ∨ x = v ∨ x = w)
    (bv : b ≠ v) (bw : b ≠ w) (vw : v ≠ w) :
    MapsToGraph (attach r b v u) (attach r b w u) (Equiv.refl _) (swap 0 u.succ) := by
  intro x y
  cases y using Fin.cases with
  | zero =>
    cases x using Fin.cases <;> simp [attach,e,Ne.symm (Fin.succ_ne_zero _)]
    next x =>
      by_cases t : x = w
      · subst x; simp [bw.symm,vw.symm]
      tauto
  | succ y =>
    by_cases t : y = u
    · subst y
      cases x using Fin.cases <;> simp [attach,e,Ne.symm (Fin.succ_ne_zero _)]
      next x =>
        by_cases t : x = v
        · subst x; simp [bv.symm,vw]
        tauto
    rw [swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (by simpa using t)]
    cases x using Fin.cases <;> simp [attach,t]

lemma rev_split (hm : 2 ≤ m) (ha : a.val = 0) (hi : i.val = 1) :
    MapsToGraph (attach (stemGraph m) a i i) (attach (stemGraph m) a i i)
      (liftPerm (revR m)) ((liftPerm (revC m)).trans (swap 0 i.succ)) := by
  have xa : revR m a = a := Fin.ext (by change (revRow a).val = _; simp [revRow,ha])
  have yi : revC m i = i := Fin.ext (by change (revCol i).val = _; simp [revCol,hi])
  have xi : (revR m i).val = 3*m-1 := by change (revRow i).val = _; simp [revRow,hi]
  have f := rev_map.splitEdge a i i
  rw [xa,yi] at f
  refine f.trans' (switch_split ?_ (by omega) (by omega) (by omega))
  intro x
  unfold stemGraph
  omega

end


/-- After reflection there is a single choice of rail for the first
split and for its eventual destination. In the cases excluded by signs
we only need the signing, even if the destination was itself split. -/
def Forms (g : Fin k → Fin k → Prop) (m : ℕ) (a i : Fin (3*m)) :=
  Copy g (addEdge (stemGraph m) a a) ∨
  (∃ b : Fin (3*m), b.val%3 = 0 ∧ 0 < b.val ∧ b.val+3 < 3*m ∧
    Pfaffian (addEdge (stemGraph m) a b)) ∨
  (∃ b : Fin (3*m), b.val%3 = 1 ∧ 3 ≤ b.val ∧ Pfaffian (addEdge (stemGraph m) a b)) ∨
  (∃ b : Fin (3*m), b.val%3 = 0 ∧ Pfaffian (addEdge (attach (stemGraph m) a i i) 0 b.succ)) ∨
  (∃ t u : Fin (3*m), u.val = 2 ∧ (t = u ∨ t.val + 2 = 3*m) ∧
    Pfaffian (attach (attach (stemGraph m) a i i) 0 t.succ u.succ)) ∨
  (∃ b t : Fin (3*m), b.val%3 = 1 ∧ 3 ≤ b.val ∧ stemGraph m t b ∧
    Copy g (attach (attach (stemGraph m) a i i) 0 t.succ b.succ))

section
variable {a b i : Fin (3*m)}

lemma no_split (ha : a.val = 0) (hp : Pfaffian g)
    (miss : ¬ stemGraph m a b) (d : EndAt g (stemGraph m) a b (Heavy (stemGraph m) b)) :
    Forms g m a i := by
  unfold Forms
  have bv : b.val ≠ 1 ∧ b.val ≠ 2 := by unfold stemGraph at miss; omega
  by_cases c : b.val%3 = 0
  · have light : ¬ Heavy (stemGraph m) b := by
      intro q
      apply q
      intro j x y u v w h l
      change stemGraph m j b at u
      change stemGraph m x b at v
      change stemGraph m y b at w
      have row (z : Fin (3*m)) (h : stemGraph m z b) :
          z.val = b.val+1 ∨ z.val = b.val+2 := by unfold stemGraph at h; omega
      have := row j u
      have := row x v
      have := row y w
      omega
    by_cases z : b = a
    · subst b; exact .inl (d.direct light)
    by_cases t : b.val+3 = 3*m
    · have fix : revR m a = a := Fin.ext (by change (revRow a).val = _; simp [revRow,ha])
      have last : revC m b = a := Fin.ext (by
        change (revCol b).val = _
        simp only [revCol,if_pos c]
        omega)
      have v := (rev_map.add a b).push (d.direct light)
      rw [fix,last] at v
      exact .inl v
    exact .inr (.inl ⟨b,c,by omega,by omega,d.sign hp⟩)
  right; right; left
  by_cases h : b.val%3 = 1
  · exact ⟨b,h,by omega,d.sign hp⟩
  have fix : flipP m a = a := Fin.ext (by change (flipRail a).val = _; simp [flipRail,ha])
  have low : (flipP m b).val = b.val-1 := by
    change (flipRail b).val = _
    simp [flipRail,h,c]
  have v := flip_map.ending d
  rw [fix] at v
  exact ⟨_,by rw [low]; omega,by rw [low]; omega,v.sign hp⟩

lemma rim_end (hi : i.val = 1) (dc : Subcubic g)
    (h : b.val%3 = 1) (hb : 3 ≤ b.val) {p : Prop}
    (d : EndAt g (attach (stemGraph m) a i i) 0 b.succ p) : Forms g m a i := by
  right; right; right; right; right
  let x : Fin (3*m) := ⟨b.val-3,by omega⟩
  let y : Fin (3*m) := ⟨b.val-1,by omega⟩
  have xx : x.val = b.val-3 := rfl
  have yy : y.val = b.val-1 := rfl
  have xy : x ≠ y := by omega
  have xb : x ≠ b := by omega
  have yb : y ≠ b := by omega
  have bi : b ≠ i := by omega
  have inc (z : Fin (3*m)) (v : z = x ∨ z = y ∨ z = b) :
      addEdge (attach (stemGraph m) a i i) 0 b.succ z.succ b.succ := by
    left
    exact ⟨by change stemGraph m z b; unfold stemGraph; omega,fun e => bi e.2⟩
  obtain ⟨t,edge,u⟩ := d.split dc {x.succ,y.succ,b.succ,0}
    (by simp [xy,xb,yb,Finset.card_insert_of_notMem]) (by
      intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl|rfl|rfl
      · exact inc _ (.inl rfl)
      · exact inc _ (.inr (.inl rfl))
      · exact inc _ (.inr (.inr rfl))
      exact .inr ⟨rfl,rfl⟩)
  cases t using Fin.cases with
  | zero => simp [attach,bi] at edge
  | succ t => exact ⟨b,t,h,hb,edge.1,u⟩

lemma one_split (hm : 2 ≤ m) (ha : a.val = 0) (hi : i.val = 1) (dc : Subcubic g)
    (hp : Pfaffian g) (miss : ¬ stemGraph m a b) {p : Prop}
    (d : EndAt g (attach (stemGraph m) a i i) 0 b.succ p) : Forms g m a i := by
  by_cases c : b.val%3 = 0
  · exact .inr (.inr (.inr (.inl ⟨b,c,d.sign hp⟩)))
  have bv : 3 ≤ b.val := by unfold stemGraph at miss; omega
  by_cases h : b.val%3 = 1
  · exact rim_end hi dc h bv d
  have v := (rev_split hm ha hi).ending d
  have new : (revC m b).val = 3*m+3-b.val := by
    change (revCol b).val = _
    simp [revCol,c,not_lt.mpr bv]
  have ne : revC m b ≠ i := by omega
  simp only [perm_zero,trans_apply,perm_succ,swap_apply_of_ne_of_ne
    (Fin.succ_ne_zero (revC m b)) (show (revC m b).succ ≠ i.succ by simpa using ne)] at v
  exact rim_end hi dc (by omega) (by omega) v

theorem normalize (hm : 2 ≤ m) (ha : a.val = 0) (hi : i.val = 1) (dc : Subcubic g)
    (hp : Pfaffian g) (sh : Short g (stemGraph m) a) : Forms g m a i := by
  rcases sh with ⟨b,miss,d⟩|⟨x,y,p,b,miss,d⟩|⟨x,y,t,u,p,q,ne,h⟩
  · exact no_split ha hp miss d
  · obtain ⟨X,Y,f,xa,xx,yy⟩ := normalize_arm ha hi p
    have v := (f.splitEdge a x y).ending d
    have l := mt (f a b).mpr miss
    rw [xa] at l
    rw [xa,xx,yy,perm_zero,perm_succ] at v
    exact one_split hm ha hi dc hp l v
  obtain ⟨X,Y,f,xa,xx,yy⟩ := normalize_arm ha hi p
  have v := ((f.splitEdge a x y).splitEdge 0 t.succ u.succ).push h
  rw [xa,xx,yy,perm_zero,perm_succ,perm_succ] at v
  have q' : Arm (stemGraph m) a (X t) (Y u) := by
    unfold Arm
    rw [← xa]
    exact ⟨X.injective.ne q.1,(f a u).mp q.2.1,(f t u).mp q.2.2⟩
  have neq := Y.injective.ne ne
  obtain ⟨l,w⟩ := arms ha q'
  obtain ⟨M,_⟩ := v
  exact .inr (.inr (.inr (.inr (.inl ⟨X t,Y u,by omega,by omega,M.signing hp⟩))))

end


lemma restrict_pf {s : Fin n → Fin n → Prop} (h : Pfaffian r)
    (inc : ∀ i j, s i j → r i j) : Pfaffian s := by
  obtain ⟨w,u,l⟩ := h
  exact ⟨w,u,fun p q => l p fun i => inc _ _ (q i)⟩

section
local instance {s : Fin n → Fin n → Prop} [DecidableRel s]
    (e : Edge n) (i j : Fin n) : Decidable (erase s e i j) := by
  unfold erase
  infer_instance

theorem two_blocks (u : Forms g 2 0 1) : Copy g budGraph := by
  have z0 : (0 : Fin (3*2)).val = 0 := rfl
  have z1 : (1 : Fin (3*2)).val = 1 := rfl
  have z2 : (2 : Fin (3*2)).val = 2 := rfl
  have z3 : (3 : Fin (3*2)).val = 3 := rfl
  have z4 : (4 : Fin (3*2)).val = 4 := rfl
  rcases u with h|⟨b,c,l,r,_⟩|⟨b,c,l,h⟩|⟨b,c,h⟩|⟨t,u,e,z,h⟩|⟨b,t,c,l,q,h⟩
  · exact base_direct h
  · omega
  · obtain rfl : b = 4 := by omega
    exact (reject_rim (restrict_pf h (by decide))).elim
  · have : b = 0 ∨ b = 3 := by omega
    rcases this with rfl|rfl
    · exact (reject_adj_0 (restrict_pf h (by decide))).elim
    exact (reject_adj_last (restrict_pf h (by decide))).elim
  · obtain rfl : u = 2 := by omega
    have : t = 2 ∨ t = 4 := by omega
    rcases this with rfl|rfl
    · exact (reject_cross_first (restrict_pf h (by decide))).elim
    exact (reject_cross_last (restrict_pf h (by decide))).elim
  obtain rfl : b = 4 := by omega
  have : t = 1 ∨ t = 3 ∨ t = 4 := by unfold stemGraph at q; omega
  rcases this with rfl|rfl|rfl
  · exact base_14 h
  · exact base_34 h
  exact base_44 h

end


/-- One edge uses a spare pair. The other edges go directly between
the retained vertices, and the remaining spare pairs match off. -/
structure Bridge (r : Fin n → Fin n → Prop) (s : Fin m → Fin m → Prop)
    (X Y : Fin n → Fin m) (u v : Fin n) (z : Fin m) (D : Perm (Fin m)) : Prop where
  inj : Function.Injective X
  ends : ∀ j, D (X j) = Y j
  out : z ∉ Set.range X
  spare : ∀ t, t ∉ Set.range X → s t (D t)
  front : s (X u) (D z)
  back : s z (Y v)
  simple : ∀ i j, r i j → ¬(i = u ∧ j = v) → s (X i) (Y j)

namespace Bridge
variable {s : Fin m → Fin m → Prop} {X Y : Fin n → Fin m} {u v : Fin n}
  {z : Fin m} {D : Perm (Fin m)} (h : Bridge r s X Y u v z D)
include h

lemma copy (c : Copy g s) : Copy g r := by
  let F := fun i j => if i = u ∧ j = v then z else X j
  have diff (i) : X i ≠ z := fun e => h.out ⟨i,e⟩
  have l : Layout r X F := by
    refine ⟨h.inj,?_,?_⟩
    · intro i j _
      unfold F
      split
      · exact .inr h.out
      exact .inl rfl
    intro i j t w _ _ e p
    unfold F at e p
    split_ifs at e with a b
    · exact ⟨a.1.trans b.1.symm,a.2.trans b.2.symm⟩
    · exact (diff _ e.symm).elim
    · exact (diff _ e).elim
    rw [if_neg a] at p
    exact ⟨p.resolve_right (fun q => q ⟨_,rfl⟩),h.inj e⟩
  refine l.realize (D := D) ?_ c
  rintro _ _ (⟨p,rfl⟩|⟨i,j,e,rfl,rfl⟩|⟨i,j,e,o,rfl,rfl⟩)
  · exact h.spare _ p
  · unfold F
    split
    · next eq => rw [eq.1]; exact h.front
    next ne => rw [h.ends]; exact h.simple i j e ne
  unfold F at o ⊢
  rw [h.ends]
  split
  · next eq => rw [eq.2]; exact h.back
  next ne => rw [if_neg ne] at o; exact (o ⟨_,rfl⟩).elim

lemma signing (p : Pfaffian s) : Pfaffian r := by
  let M : Model s s := {
    e := id
    inj := Function.injective_id
    ρ := 1
    path := fun _ _ => []
    off := fun x h => (h ⟨x,rfl⟩).elim
    chain := by intro i j a; simpa using a
    simple := by simp
    inner := by simp
    separate := by simp }
  obtain ⟨N,_⟩ := h.copy (g := s) ⟨M,by simp [Model.Strict,M]⟩
  exact N.signing p

lemma injY : Function.Injective Y := by
  intro i j e
  rw [← h.ends,← h.ends] at e
  exact h.inj (D.injective e)

lemma eraseBoth (a b : Fin n) :
    Bridge (erase r (a,b)) (erase s (X a,Y b)) X Y u v z D := by
  refine ⟨h.inj,h.ends,h.out,?_,?_,?_,?_⟩
  · exact fun t p => ⟨h.spare t p,fun e => p ⟨a,(congrArg Prod.fst e).symm⟩⟩
  · refine ⟨h.front,fun e => h.out ⟨b,D.injective ?_⟩⟩
    rw [h.ends]; exact (congrArg Prod.snd e).symm
  · exact ⟨h.back,fun e => h.out ⟨a,(congrArg Prod.fst e).symm⟩⟩
  intro i j f ne
  exact ⟨h.simple i j f.1 ne,fun e => f.2 (Prod.ext (h.inj (congrArg Prod.fst e))
    (h.injY (congrArg Prod.snd e)))⟩

lemma extra (a b : Fin n) :
    Bridge (addEdge r a b) (addEdge s (X a) (Y b)) X Y u v z D := by
  refine ⟨h.inj,h.ends,h.out,fun i p => .inl (h.spare i p),.inl h.front,.inl h.back,?_⟩
  rintro i j (f|⟨rfl,rfl⟩) ne
  · exact .inl (h.simple i j f ne)
  exact .inr ⟨rfl,rfl⟩

lemma split (a i j : Fin n) :
    Bridge (attach r a i j) (attach s (X a) (X i) (Y j)) (liftMap X) (liftMap Y)
      u.succ v.succ z.succ (liftPerm D) := by
  refine ⟨lift_inj h.inj,?_,spare_succ.mpr h.out,?_,?_,?_,?_⟩
  · intro t; cases t using Fin.cases <;> simp [h.ends]
  · intro t p
    cases t using Fin.cases with
    | zero => exact (p ⟨0,rfl⟩).elim
    | succ t =>
      have q := spare_succ.mp p
      exact ⟨h.spare t q,fun e => q ⟨i,e.1.symm⟩⟩
  · refine ⟨h.front,fun e => h.out ⟨j,D.injective ?_⟩⟩
    rw [h.ends]; exact e.2.symm
  · exact ⟨h.back,fun e => h.out ⟨i,e.1.symm⟩⟩
  intro t w f ne
  rcases attach_cases f with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨c,d,rfl,rfl,f,q⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  exact ⟨h.simple c d f (fun e => ne ⟨congrArg Fin.succ e.1,congrArg Fin.succ e.2⟩),
    fun e => q ⟨h.inj e.1,h.injY e.2⟩⟩

end Bridge


def Skip (r : Fin n → Fin n → Prop) (s : Fin m → Fin m → Prop)
    (X Y : Fin n → Fin m) := ∃ u v z D, Bridge r s X Y u v z D

def hole (r : Fin n → Fin n → Prop) (x y : ℕ) (i j : Fin n) :=
  r i j ∧ ¬(i.val = x ∧ j.val = y)

namespace Skip
variable {s : Fin m → Fin m → Prop} {X Y : Fin n → Fin m} (h : Skip r s X Y)
include h

lemma copy (c : Copy g s) : Copy g r := by
  obtain ⟨_,_,_,_,b⟩ := h
  exact b.copy c

lemma sign (p : Pfaffian s) : Pfaffian r := by
  obtain ⟨_,_,_,_,b⟩ := h
  exact b.signing p

lemma extra {a b : Fin n} {x y : Fin m} (ax : X a = x) (by' : Y b = y) :
    Skip (addEdge r a b) (addEdge s x y) X Y := by
  subst x y
  obtain ⟨_,_,_,_,l⟩ := h
  exact ⟨_,_,_,_,l.extra a b⟩

lemma split {a i j : Fin n} {x t w : Fin m} (ax : X a = x) (it : X i = t) (jw : Y j = w) :
    Skip (attach r a i j) (attach s x t w) (liftMap X) (liftMap Y) := by
  subst x t w
  obtain ⟨_,_,_,_,l⟩ := h
  exact ⟨_,_,_,_,l.split a i j⟩

lemma cut {a b x y : ℕ} (ha : a < n) (hb : b < n)
    (ax : (X ⟨a,ha⟩).val = x) (by' : (Y ⟨b,hb⟩).val = y) :
    Skip (hole r a b) (hole s x y) X Y := by
  subst x y
  obtain ⟨u,v,z,D,l⟩ := h
  have e := l.eraseBoth ⟨a,ha⟩ ⟨b,hb⟩
  refine ⟨u,v,z,D,?_⟩
  have aux {k} (f : Fin k → Fin k → Prop) (i j : Fin k) :
      erase f (i,j) = hole f i.val j.val := by
    funext x y; simp only [erase,hole,ne_eq,Prod.mk.injEq,Fin.ext_iff]
  rw [aux,aux] at e
  exact e

end Skip

def jump (d : ℕ) (x : Fin (3*m)) : Fin (3*(m+1)) :=
  ⟨if x.val < d then x.val else x.val+3,by split <;> omega⟩

lemma jump_inj (d : ℕ) : Function.Injective (@jump m d) := by
  intro i j e
  simp only [jump,Fin.ext_iff] at e
  split_ifs at e <;> omega

lemma jump_out {d : ℕ} (h : d ≤ 3*m) (x : Fin (3*(m+1))) :
    x ∉ Set.range (@jump m d) ↔ d ≤ x.val ∧ x.val < d+3 := by
  constructor
  · intro p
    by_cases w : x.val < d
    · exact (p ⟨⟨x.val,by omega⟩,Fin.ext (if_pos w)⟩).elim
    by_cases t : x.val < d+3
    · exact ⟨by omega,t⟩
    refine (p ⟨⟨x.val-3,by omega⟩,Fin.ext ?_⟩).elim
    simp only [jump]
    split <;> omega
  rintro q ⟨i,rfl⟩
  simp only [jump] at q
  split_ifs at q <;> omega

/-- The first kind of gap deletes an entire block. One rail edge
is omitted, and the other traverses the omitted block. -/
def gap (m d w : ℕ) := hole (stemGraph m) (d-3+w) (d+w)

lemma jump_simple {d w : ℕ} (hd : 3 ≤ d) (lt : d+3 ≤ 3*m) (c : d%3 = 0)
    (hw : w = 1 ∨ w = 2) (i j : Fin (3*m)) (e : gap m d w i j)
    (ne : ¬(i.val = d-w ∧ j.val = d+3-w)) :
    gap (m+1) d w (jump d i) (jump d j) := by
  obtain ⟨h,p⟩ := e
  simp only [gap,hole,stemGraph,Fin.ext_iff,jump] at h ⊢
  split_ifs <;> omega

lemma block_skip {d w : ℕ} (hd : 3 ≤ d) (lt : d+3 ≤ 3*m) (c : d%3 = 0)
    (hw : w = 1 ∨ w = 2) :
    Skip (gap m d w) (gap (m+1) d w) (jump d) (jump d) := by
  let u : Fin (3*m) := ⟨d-w,by omega⟩
  let v : Fin (3*m) := ⟨d+3-w,by omega⟩
  let z : Fin (3*(m+1)) := ⟨d+3-w,by omega⟩
  let a : Fin (3*(m+1)) := ⟨d,by omega⟩
  let b : Fin (3*(m+1)) := ⟨d+w,by omega⟩
  have A : a.val = d := rfl
  have B : b.val = d+w := rfl
  have Z : z.val = d+3-w := rfl
  have U : (jump d u).val = d-w := if_pos (show d-w < d by omega)
  have V : (jump d v).val = d+3-w+3 := if_neg (show ¬d+3-w < d by omega)
  have out := jump_out (m := m) (d := d) (by omega)
  have mz : swap a b z = z := swap_apply_of_ne_of_ne (by omega) (by omega)
  refine ⟨u,v,z,swap a b,jump_inj d,?_,(out z).mpr (by omega),?_,?_,?_,?_⟩
  · intro j
    have l : jump d j ∈ Set.range (@jump m d) := ⟨j,rfl⟩
    exact swap_apply_of_ne_of_ne (fun e => (out a).mpr (by omega) (e ▸ l))
      (fun e => (out b).mpr (by omega) (e ▸ l))
  · intro t o
    have := (out t).mp o
    have cases : t = a ∨ t = b ∨ t = z := by omega
    rcases cases with rfl|rfl|rfl
    · rw [swap_apply_left]; unfold gap hole stemGraph; omega
    · rw [swap_apply_right]; unfold gap hole stemGraph; omega
    rw [mz]; unfold gap hole stemGraph; omega
  · rw [mz]; unfold gap hole stemGraph; omega
  · unfold gap hole stemGraph; omega
  intro i j e ne
  exact jump_simple hd lt c hw i j e (fun q => ne ⟨Fin.ext q.1,Fin.ext q.2⟩)


/-- For the other kind of gap we omit the row rim layer in one block
and the column rim layer in the next. -/
def tailGap (m p : ℕ) := hole (stemGraph m) (p+1) (p+1)

def tailCol (p : ℕ) (x : Fin (3*m)) : Fin (3*(m+1)) :=
  ⟨if x.val = p ∨ p+3 ≤ x.val then x.val+3 else x.val,by split <;> omega⟩

lemma tail_simple {p : ℕ} (hd : 3 ≤ p) (lt : p+3 ≤ 3*m) (c : p%3 = 0)
    (i j : Fin (3*m)) (e : tailGap m p i j)
    (ne : ¬(i.val = p+2 ∧ j.val = p+2)) :
    tailGap (m+1) p (jump (p+1) i) (tailCol p j) := by
  obtain ⟨h,q⟩ := e
  simp only [tailGap,hole,stemGraph,Fin.ext_iff,jump,tailCol] at h ⊢
  split_ifs <;> omega

lemma tail_skip {p : ℕ} (hd : 3 ≤ p) (lt : p+3 ≤ 3*m) (c : p%3 = 0) :
    Skip (tailGap m p) (tailGap (m+1) p) (jump (p+1)) (tailCol p) := by
  let u : Fin (3*m) := ⟨p+2,by omega⟩
  let a : Fin (3*(m+1)) := ⟨p,by omega⟩
  let b : Fin (3*(m+1)) := ⟨p+1,by omega⟩
  let z : Fin (3*(m+1)) := ⟨p+2,by omega⟩
  let d : Fin (3*(m+1)) := ⟨p+3,by omega⟩
  let e : Fin (3*(m+1)) := ⟨p+4,by omega⟩
  let f : Fin (3*(m+1)) := ⟨p+5,by omega⟩
  have A : a.val = p := rfl
  have B : b.val = p+1 := rfl
  have Z : z.val = p+2 := rfl
  have L : d.val = p+3 := rfl
  have E : e.val = p+4 := rfl
  have F : f.val = p+5 := rfl
  let D := swap a d * swap b e * swap z f * swap b d
  have Da : D a = d := by
    simp (disch := omega) only [D,Perm.mul_apply,swap_apply_left,swap_apply_of_ne_of_ne]
  have Db : D b = a := by
    simp (disch := omega) only [D,Perm.mul_apply,swap_apply_left,swap_apply_right,swap_apply_of_ne_of_ne]
  have Dz : D z = f := by
    simp (disch := omega) only [D,Perm.mul_apply,swap_apply_left,swap_apply_of_ne_of_ne]
  have Dd : D d = e := by
    simp (disch := omega) only [D,Perm.mul_apply,swap_apply_left,swap_apply_right,swap_apply_of_ne_of_ne]
  have De : D e = b := by
    simp (disch := omega) only [D,Perm.mul_apply,swap_apply_right,swap_apply_of_ne_of_ne]
  have Df : D f = z := by
    simp (disch := omega) only [D,Perm.mul_apply,swap_apply_right,swap_apply_of_ne_of_ne]
  have out := jump_out (m := m) (d := p+1) (by omega)
  have xy (i : Fin (3*m)) : D (jump (p+1) i) = tailCol p i := by
    let x := jump (p+1) i
    have xv : x.val = if i.val < p+1 then i.val else i.val+3 := rfl
    have yv : (tailCol p i).val = if i.val = p ∨ p+3 ≤ i.val then i.val+3 else i.val := rfl
    change D x = _
    by_cases xa : x = a
    · rw [xa,Da]; split_ifs at xv yv <;> omega
    by_cases xe : x = e
    · rw [xe,De]; split_ifs at xv yv <;> omega
    by_cases xf : x = f
    · rw [xf,Df]; split_ifs at xv yv <;> omega
    have xb : x ≠ b := by split at xv <;> omega
    have xd : x ≠ d := by split at xv <;> omega
    have xz : x ≠ z := by split at xv <;> omega
    simp only [D,Perm.mul_apply,swap_apply_of_ne_of_ne xb xd,swap_apply_of_ne_of_ne xz xf,
      swap_apply_of_ne_of_ne xb xe,swap_apply_of_ne_of_ne xa xd]
    split_ifs at xv yv <;> omega
  refine ⟨u,u,z,D,jump_inj _,xy,(out z).mpr (by omega),?_,?_,?_,?_⟩
  · intro t o
    have := (out t).mp o
    have cases : t = b ∨ t = z ∨ t = d := by omega
    rcases cases with rfl|rfl|rfl
    · rw [Db]; unfold tailGap hole stemGraph; omega
    · rw [Dz]; unfold tailGap hole stemGraph; omega
    rw [Dd]; unfold tailGap hole stemGraph; omega
  · have eq : jump (p+1) u = f := Fin.ext (if_neg (show ¬ p+2 < p+1 by omega))
    rw [eq,Dz]; unfold tailGap hole stemGraph; omega
  · have eq : tailCol p u = z := Fin.ext (if_neg (show ¬ (p+2 = p ∨ p+3 ≤ p+2) by omega))
    rw [eq]; unfold tailGap hole stemGraph; omega
  intro i j w ne
  exact tail_simple hd lt c i j w (fun q => ne ⟨Fin.ext q.1,Fin.ext q.2⟩)


section
variable {s : Fin n → Fin n → Prop}

lemma sub_add (sub : ∀ i j, r i j → s i j) (a b i j : Fin n) :
    addEdge r a b i j → addEdge s a b i j := Or.imp (sub i j) id

lemma sub_split (sub : ∀ i j, r i j → s i j) (a x y : Fin n) :
    ∀ i j, attach r a x y i j → attach s a x y i j := by
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact id
  · exact id
  · exact id
  exact And.imp (sub _ _) id

lemma erase_hole {x y : Fin n} :
    hole r x.val y.val = erase r (x,y) := by
  funext i j
  simp only [erase,hole,ne_eq,Prod.mk.injEq,Fin.ext_iff]

end

lemma low_jump {i : Fin (3*m)} {j : Fin (3*(m+1))} {d}
    (h : i.val < d) (e : i.val = j.val) : jump d i = j :=
  Fin.ext ((if_pos h).trans e)

lemma high_jump {i : Fin (3*m)} {j : Fin (3*(m+1))} {d}
    (h : d ≤ i.val) (e : i.val+3 = j.val) : jump d i = j :=
  Fin.ext ((if_neg (not_lt.mpr h)).trans e)

lemma cross_gap (hm : 2 ≤ m) {a i t u : Fin (3*m)} (ha : a.val = 0) (hi : i.val = 1)
    (hu : u.val = 2) (ht : t = u ∨ t.val+2 = 3*m)
    (p : Pfaffian (attach (attach (gap m 3 1) a i i) 0 t.succ u.succ)) : False := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases small : m = 2
    · subst m
      obtain rfl : a = 0 := Fin.ext ha
      obtain rfl : i = 1 := Fin.ext hi
      obtain rfl : u = 2 := Fin.ext hu
      rw [show gap 2 3 1 = erase (stemGraph 2) (1,4) from
        erase_hole (x := (1 : Fin (3*2))) (y := 4)] at p
      rcases ht with rfl|e
      · exact reject_cross_first p
      obtain rfl : t = 4 := Fin.ext (show t.val = 4 by omega)
      exact reject_cross_last p
    cases m with
    | zero => omega
    | succ m =>
      let a' : Fin (3*m) := ⟨0,by omega⟩
      let i' : Fin (3*m) := ⟨1,by omega⟩
      let u' : Fin (3*m) := ⟨2,by omega⟩
      let t' : Fin (3*m) := ⟨if t = u then 2 else 3*m-2,by split <;> omega⟩
      have T : t'.val = if t = u then 2 else 3*m-2 := rfl
      have J : jump 3 t' = t := by
        split at T
        · exact low_jump (by omega) (by omega)
        exact high_jump (by omega) (by omega)
      have f := block_skip (m := m) (d := 3) (w := 1) (by omega) (by omega) rfl (.inl rfl)
      have A : jump 3 a' = a := Fin.ext ha.symm
      have I : jump 3 i' = i := Fin.ext hi.symm
      have U : jump 3 u' = u := Fin.ext hu.symm
      refine ih m (by omega) (by omega) (a := a') (i := i') (t := t') (u := u') rfl rfl rfl ?_
        (((f.split A I I).split (i := t'.succ) (j := u'.succ) (lift_zero _) (congrArg Fin.succ J) (congrArg Fin.succ U)).sign p)
      have : u'.val = 2 := rfl
      split at T <;> omega

lemma adj_gap (hm : 2 ≤ m) {a i b : Fin (3*m)} (ha : a.val = 0) (hi : i.val = 1)
    {w : ℕ} (hb : (w = 2 ∧ b.val = 0) ∨ (w = 1 ∧ b.val+3 = 3*m))
    (p : Pfaffian (addEdge (attach (gap m 3 w) a i i) 0 b.succ)) : False := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases small : m = 2
    · subst m
      obtain rfl : a = 0 := Fin.ext ha
      obtain rfl : i = 1 := Fin.ext hi
      rcases hb with ⟨rfl,e⟩|⟨rfl,e⟩
      · obtain rfl : b = 0 := Fin.ext e
        rw [show gap 2 3 2 = erase (stemGraph 2) (2,5) from
          erase_hole (x := (2 : Fin (3*2))) (y := 5)] at p
        exact reject_adj_0 p
      obtain rfl : b = 3 := Fin.ext (show b.val = 3 by omega)
      rw [show gap 2 3 1 = erase (stemGraph 2) (1,4) from
        erase_hole (x := (1 : Fin (3*2))) (y := 4)] at p
      exact reject_adj_last p
    cases m with
    | zero => omega
    | succ m =>
      let a' : Fin (3*m) := ⟨0,by omega⟩
      let i' : Fin (3*m) := ⟨1,by omega⟩
      let b' : Fin (3*m) := ⟨b.val-3,by omega⟩
      have B : b'.val = b.val-3 := rfl
      have J : jump 3 b' = b := by
        rcases hb with e|e
        · exact low_jump (by omega) (by omega)
        exact high_jump (by omega) (by omega)
      have f := block_skip (m := m) (d := 3) (w := w) (by omega) (by omega) rfl (by omega)
      have A : jump 3 a' = a := Fin.ext ha.symm
      have I : jump 3 i' = i := Fin.ext hi.symm
      exact ih m (by omega) (by omega) (a := a') (i := i') (b := b') rfl rfl (by omega)
        (((f.split A I I).extra (b := b'.succ) (lift_zero _) (congrArg Fin.succ J)).sign p)


def pairGap (m x y : ℕ) := hole (gap m 3 1) x y

lemma pair_first {x y : ℕ} (hx : 3 ≤ x) (hy : 3 ≤ y) (lx : x < 3*m) (ly : y < 3*m)
    (hm : 2 ≤ m) :
    Skip (pairGap m x y) (pairGap (m+1) (x+3) (y+3)) (jump 3) (jump 3) := by
  have f := block_skip (m := m) (d := 3) (w := 1) (by omega) (by omega) rfl (.inl rfl)
  exact f.cut lx ly (if_neg (not_lt.mpr hx)) (if_neg (not_lt.mpr hy))

lemma pair_swap (m x y : ℕ) :
    pairGap m x y = hole (hole (stemGraph m) x y) 1 4 := by
  funext i j
  unfold pairGap gap hole
  apply propext
  change ((_ ∧ ¬(i.val = 1 ∧ j.val = 4)) ∧ _) ↔ _
  tauto

lemma pair_tail {d : ℕ} (hd : 3 ≤ d) (lt : d+3 ≤ 3*m) (c : d%3 = 0) :
    Skip (pairGap m (d+1) (d+1)) (pairGap (m+1) (d+1) (d+1))
      (jump (d+1)) (tailCol d) := by
  rw [pair_swap,pair_swap]
  apply (tail_skip hd lt c).cut (by omega) (by omega)
  · exact if_pos (show 1 < d+1 by omega)
  exact if_neg (show ¬(4 = d ∨ d+3 ≤ 4) by omega)

lemma pair_middle (hm : 3 ≤ m) :
    Skip (pairGap m 4 7) (pairGap (m+1) 4 7) (jump 6) (jump 6) := by
  rw [pair_swap,pair_swap]
  exact (block_skip (m := m) (d := 6) (w := 1) (by omega) (by omega) rfl (.inl rfl)).cut
    (a := 1) (b := 4) (by omega) (by omega) rfl rfl

lemma pair_erase {i j x y : Fin (3*m)} (hi : i.val = 1) (hj : j.val = 4) :
    pairGap m x.val y.val = erase (erase (stemGraph m) (i,j)) (x,y) := by
  unfold pairGap gap
  rw [erase_hole,← erase_hole (x := i) (y := j),hi,hj]

lemma rim_gap (hm : 2 ≤ m) {a b : Fin (3*m)} (ha : a.val = 0)
    (c : b.val%3 = 1) (l : 3 ≤ b.val)
    (p : Pfaffian (addEdge (pairGap m b.val b.val) a b)) : False := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases small : m = 2
    · subst m
      obtain rfl : a = 0 := Fin.ext ha
      obtain rfl : b = 4 := Fin.ext (show b.val = 4 by omega)
      rw [pair_erase (i := 1) (j := 4) rfl rfl] at p
      exact reject_rim p
    cases m with
    | zero => omega
    | succ m =>
      let a' : Fin (3*m) := ⟨0,by omega⟩
      by_cases head : b.val = 4
      · let b' : Fin (3*m) := ⟨4,by omega⟩
        have f := pair_tail (m := m) (d := 3) (by omega) (by omega) rfl
        have A : jump 4 a' = a := Fin.ext ha.symm
        have B : tailCol 3 b' = b := Fin.ext head.symm
        rw [head] at p
        exact ih m (by omega) (by omega) (a := a') (b := b') rfl (show 4%3 = 1 by decide) (show 3 ≤ 4 by decide)
          ((f.extra A B).sign p)
      let b' : Fin (3*m) := ⟨b.val-3,by omega⟩
      have bq : b'.val = b.val-3 := rfl
      have f := pair_first (m := m) (x := b'.val) (y := b'.val)
        (by omega) (by omega) b'.isLt b'.isLt (by omega)
      have A : jump 3 a' = a := Fin.ext ha.symm
      have B : jump 3 b' = b := high_jump (by omega) (by omega)
      rw [show b'.val+3 = b.val by omega] at f
      exact ih m (by omega) (by omega) (a := a') (b := b') rfl (by omega) (by omega)
        ((f.extra A B).sign p)

lemma middle_gap {a b : Fin (3*m)} (ha : a.val = 0)
    (c : b.val%3 = 0) (l : 0 < b.val) (r : b.val+3 < 3*m)
    (p : Pfaffian (addEdge (pairGap m (b.val+1) (b.val+4)) a b)) : False := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases small : m = 3
    · subst m
      obtain rfl : a = 0 := Fin.ext ha
      obtain rfl : b = 3 := Fin.ext (show b.val = 3 by omega)
      rw [show pairGap 3 ((3 : Fin (3*3)).val+1) ((3 : Fin (3*3)).val+4) =
          erase (erase (stemGraph 3) (1,4)) (4,7) from
        pair_erase (i := (1 : Fin (3*3))) (j := 4) (x := 4) (y := 7) rfl rfl] at p
      exact reject_inner p
    cases m with
    | zero => omega
    | succ m =>
      let a' : Fin (3*m) := ⟨0,by omega⟩
      by_cases head : b.val = 3
      · let b' : Fin (3*m) := ⟨3,by omega⟩
        have f := pair_middle (m := m) (by omega)
        have A : jump 6 a' = a := Fin.ext ha.symm
        have B : jump 6 b' = b := Fin.ext head.symm
        rw [head] at p
        exact ih m (by omega) (a := a') (b := b') rfl (show 3%3 = 0 by decide)
          (show 0 < 3 by decide) (show 3+3 < 3*m by omega) ((f.extra A B).sign p)
      let b' : Fin (3*m) := ⟨b.val-3,by omega⟩
      have bq : b'.val = b.val-3 := rfl
      have f := pair_first (m := m) (x := b'.val+1) (y := b'.val+4)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      have A : jump 3 a' = a := Fin.ext ha.symm
      have B : jump 3 b' = b := high_jump (by omega) (by omega)
      rw [show pairGap (m+1) (b'.val+1+3) (b'.val+4+3) = pairGap (m+1) (b.val+1) (b.val+4) by congr 1 <;> omega] at f
      exact ih m (by omega) (a := a') (b := b') rfl (by omega) (by omega) (by omega)
        ((f.extra A B).sign p)

lemma split_middle_gap {a b i : Fin (3*m)} (ha : a.val = 0) (hi : i.val = 1)
    (c : b.val%3 = 0) (l : 0 < b.val) (r : b.val+3 < 3*m)
    (p : Pfaffian (addEdge (attach (pairGap m (b.val+4) (b.val+4)) a i i) 0 b.succ)) :
    False := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases small : m = 3
    · subst m
      obtain rfl : a = 0 := Fin.ext ha
      obtain rfl : i = 1 := Fin.ext hi
      obtain rfl : b = 3 := Fin.ext (show b.val = 3 by omega)
      rw [show pairGap 3 ((3 : Fin (3*3)).val+4) ((3 : Fin (3*3)).val+4) =
          erase (erase (stemGraph 3) (1,4)) (7,7) from
        pair_erase (i := (1 : Fin (3*3))) (j := 4) (x := 7) (y := 7) rfl rfl] at p
      exact reject_split_inner p
    cases m with
    | zero => omega
    | succ m =>
      let a' : Fin (3*m) := ⟨0,by omega⟩
      let i' : Fin (3*m) := ⟨1,by omega⟩
      by_cases head : b.val = 3
      · let b' : Fin (3*m) := ⟨3,by omega⟩
        have f := pair_tail (m := m) (d := 6) (by omega) (by omega) rfl
        have A : jump 7 a' = a := Fin.ext ha.symm
        have I : jump 7 i' = i := Fin.ext hi.symm
        have J : tailCol 6 i' = i := Fin.ext hi.symm
        have B : tailCol 6 b' = b := Fin.ext head.symm
        rw [head] at p
        exact ih m (by omega) (a := a') (b := b') (i := i') rfl rfl (show 3%3 = 0 by decide)
          (show 0 < 3 by decide) (show 3+3 < 3*m by omega)
          (((f.split A I J).extra (b := b'.succ) (lift_zero _) (congrArg Fin.succ B)).sign p)
      let b' : Fin (3*m) := ⟨b.val-3,by omega⟩
      have bq : b'.val = b.val-3 := rfl
      have f := pair_first (m := m) (x := b'.val+4) (y := b'.val+4)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      have A : jump 3 a' = a := Fin.ext ha.symm
      have I : jump 3 i' = i := Fin.ext hi.symm
      have B : jump 3 b' = b := high_jump (by omega) (by omega)
      rw [show b'.val+4+3 = b.val+4 by omega] at f
      exact ih m (by omega) (a := a') (b := b') (i := i') rfl rfl (by omega) (by omega) (by omega)
        (((f.split A I I).extra (b := b'.succ) (lift_zero _) (congrArg Fin.succ B)).sign p)


/-- Only a direct center-to-center edge or a split on a positive
rim column can survive the signing tests. -/
theorem surviving (hm : 2 ≤ m) {a i : Fin (3*m)} (ha : a.val = 0) (hi : i.val = 1)
    (h : Forms g m a i) :
    Copy g (addEdge (stemGraph m) a a) ∨
    ∃ b t : Fin (3*m), b.val%3 = 1 ∧ 3 ≤ b.val ∧ stemGraph m t b ∧
      Copy g (attach (attach (stemGraph m) a i i) 0 t.succ b.succ) := by
  have sub (w : ℕ) : ∀ x y, gap m 3 w x y → stemGraph m x y := fun _ _ e => e.1
  have pair (u v : ℕ) : ∀ x y, pairGap m u v x y → stemGraph m x y :=
    fun _ _ e => e.1.1
  rcases h with h|⟨b,c,l,r,h⟩|⟨b,c,l,h⟩|⟨b,c,h⟩|⟨t,u,hu,ht,h⟩|h
  · exact .inl h
  · exact (middle_gap ha c l r (restrict_pf h (sub_add (pair _ _) _ _))).elim
  · exact (rim_gap hm ha c l (restrict_pf h (sub_add (pair _ _) _ _))).elim
  · by_cases z : b.val = 0
    · exact (adj_gap hm ha hi (.inl ⟨rfl,z⟩)
        (restrict_pf h (sub_add (sub_split (sub 2) _ _ _) _ _))).elim
    by_cases v : b.val+3 = 3*m
    · exact (adj_gap hm ha hi (.inr ⟨rfl,v⟩)
        (restrict_pf h (sub_add (sub_split (sub 1) _ _ _) _ _))).elim
    exact (split_middle_gap ha hi c (by omega) (by omega)
      (restrict_pf h (sub_add (sub_split (pair _ _) _ _ _) _ _))).elim
  · exact (cross_gap hm ha hi hu ht
      (restrict_pf h (sub_split (sub_split (sub 1) _ _ _) _ _ _))).elim
  exact .inr h

/-- Removing the old incoming rail edge at the destination leaves
at most two old neighbors. Suppress the split, moving the branch
column to the new column when the split occurred at a retained row. -/
lemma undo_split {a b t : Fin n} {s : Fin n → Fin n → Prop}
    (sub : ∀ i j, r i j → s i j)
    (full : ∃ x y, r x b ∧ r y b ∧ x ≠ y)
    (two : ∀ x y z, r x b → r y b → r z b → y ≠ x → z ≠ x → y = z)
    (c : Copy g (attach s a t b)) : Copy g (addEdge r a b) := by
  have out : (0 : Fin (n+1)) ∉ Set.range (@Fin.succ n) := by
    rintro ⟨i,e⟩; exact Fin.succ_ne_zero i e
  have only (z : Fin (n+1)) (p : z ∉ Set.range (@Fin.succ n)) : z = 0 := by
    cases z using Fin.cases
    · rfl
    exact (p ⟨_,rfl⟩).elim
  by_cases h : r t b
  · by_cases w : ∃ y, r y b ∧ y ≠ t
    · obtain ⟨y,e,ne⟩ := w
      let D := swap 0 b.succ
      have l : Bridge (addEdge r a b) (attach s a t b) Fin.succ (fun j => D j.succ)
          y b 0 D := by
        refine ⟨Fin.succ_injective _,fun _ => rfl,out,?_,?_,?_,?_⟩
        · intro z p; rw [only z p]; simp [D,attach]
        · simp [D,attach,sub _ _ e,ne]
        · simp [D,attach]
        intro i j f q
        by_cases jb : j = b
        · subst j
          simp only [D,swap_apply_right]
          rcases f with f|⟨v,_⟩
          · exact Or.inl (by by_contra it; exact q ⟨two t i y h f e it ne,rfl⟩)
          exact Or.inr v
        rw [show D j.succ = j.succ from swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (by simpa using jb)]
        exact ⟨sub i j (f.resolve_right (fun e => jb e.2)),fun e => jb e.2⟩
      exact l.copy c
    obtain ⟨x,y,ex,ey,ne⟩ := full
    by_cases eq : x = t
    · exact (w ⟨y,ey,eq ▸ ne.symm⟩).elim
    exact (w ⟨x,ex,eq⟩).elim
  have l : Bridge (addEdge r a b) (attach s a t b) Fin.succ Fin.succ a b 0 1 := by
    refine ⟨Fin.succ_injective _,fun _ => rfl,out,?_,.inr rfl,.inr rfl,?_⟩
    · intro z p; rw [only z p]; exact Or.inl rfl
    intro i j f q
    have ij := f.resolve_right q
    exact ⟨sub i j ij,by rintro ⟨rfl,rfl⟩; exact h ij⟩
  exact l.copy c


/-- Two disjoint detours of length three suffice in the smaller
stem. Each uses one of the omitted matched pairs. -/
lemma two_paths {s : Fin m → Fin m → Prop} (X : Fin n → Fin m)
    (D : Perm (Fin m)) (u v t w : Fin n) (p q : Fin m)
    (inj : Function.Injective X) (op : p ∉ Set.range X) (oq : q ∉ Set.range X)
    (pq : p ≠ q) (diag : ∀ i, i ∉ Set.range X → s i (D i))
    (fp : s (X u) (D p)) (bp : s p (D (X v))) (fq : s (X t) (D q)) (bq : s q (D (X w)))
    (direct : ∀ i j, r i j → ¬(i = u ∧ j = v) → ¬(i = t ∧ j = w) → s (X i) (D (X j)))
    (c : Copy g s) : Copy g r := by
  let F := fun i j => if i = u ∧ j = v then p else if i = t ∧ j = w then q else X j
  have P (i) : X i ≠ p := fun e => op ⟨_,e⟩
  have Q (i) : X i ≠ q := fun e => oq ⟨_,e⟩
  have l : Layout r X F := by
    refine ⟨inj,?_,?_⟩
    · intro i j _
      unfold F
      split_ifs
      · exact .inr op
      · exact .inr oq
      exact .inl rfl
    intro i j a b _ _ e h
    unfold F at e h
    split_ifs at e with x y z k
    all_goals first
      | exact (pq e).elim
      | exact (pq e.symm).elim
      | exact (P _ e).elim
      | exact (P _ e.symm).elim
      | exact (Q _ e).elim
      | exact (Q _ e.symm).elim
      | grind
  refine l.realize (D := D) ?_ c
  rintro _ _ (⟨o,rfl⟩|⟨i,j,e,rfl,rfl⟩|⟨i,j,e,o,rfl,rfl⟩)
  · exact diag _ o
  · unfold F
    split
    · next z => rw [z.1]; exact fp
    next z =>
      split
      · next h => rw [h.1]; exact fq
      next h => exact direct i j e z h
  unfold F at o ⊢
  split_ifs at o ⊢ with x y
  · rw [x.2]; exact bp
  · rw [y.2]; exact bq
  exact (o ⟨_,rfl⟩).elim

lemma shift_edge (i j : Fin (3*m)) (e : stemGraph m i j)
    (p : ¬(i.val = 3*m-1 ∧ j.val = 1)) (q : ¬(i.val = 3*m-2 ∧ j.val = 2)) :
    stemGraph (m+1) (jump 0 i) (jump 0 j) := by
  simp only [stemGraph,Fin.ext_iff,jump,not_lt_zero,if_false] at e ⊢
  have hi : i.val%3 = 0 ∨ i.val%3 = 1 ∨ i.val%3 = 2 := by omega
  rcases hi with h|h|h <;> rw [h] at e <;> omega

lemma direct_smaller (hm : 2 ≤ m) {a : Fin (3*(m+1))} (ha : a.val = 0)
    (h : Copy g (addEdge (stemGraph (m+1)) a a)) : Copy g (stemGraph m) := by
  let u : Fin (3*m) := ⟨3*m-1,by omega⟩
  let v : Fin (3*m) := ⟨1,by omega⟩
  let t : Fin (3*m) := ⟨3*m-2,by omega⟩
  let w : Fin (3*m) := ⟨2,by omega⟩
  let p : Fin (3*(m+1)) := ⟨1,by omega⟩
  let q : Fin (3*(m+1)) := ⟨2,by omega⟩
  have out := jump_out (m := m) (d := 0) (by omega)
  refine two_paths (jump 0) 1 u v t w p q (jump_inj _)
    ((out p).mpr (by simp [p])) ((out q).mpr (by simp [q])) (by simp [p,q])
    ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro i o
    have := (out i).mp o
    change stemGraph _ i i ∨ (i = a ∧ i = a)
    unfold stemGraph
    omega
  · left; simp only [stemGraph,Fin.ext_iff,Perm.one_apply,jump,u,p,not_lt_zero,if_false]; omega
  · left; exact .inr ⟨show 1%3 ≠ 0 by decide, .inr (.inr (.inl rfl))⟩
  · left; simp only [stemGraph,Fin.ext_iff,Perm.one_apply,jump,t,q,not_lt_zero,if_false]; omega
  · left; exact .inr ⟨show 2%3 ≠ 0 by decide, .inr (.inr (.inl rfl))⟩
  intro i j e ne nf
  exact .inl (shift_edge i j e (fun x => ne ⟨Fin.ext x.1,Fin.ext x.2⟩)
    (fun x => nf ⟨Fin.ext x.1,Fin.ext x.2⟩))


def chord (m : ℕ) (a i b : Fin (3*m)) :=
  addEdge (attach (pairGap m (b.val-3) b.val) a i i) 0 b.succ

lemma to_chord {a i t b : Fin (3*m)} (hi : i.val = 1) (hb : b.val%3 = 1) (l : 3 ≤ b.val)
    (h : Copy g (attach (attach (stemGraph m) a i i) 0 t.succ b.succ)) :
    Copy g (chord m a i b) := by
  let r := attach (pairGap m (b.val-3) b.val) a i i
  let x : Fin (3*m) := ⟨b.val-1,by omega⟩
  have hx : x.val = b.val-1 := rfl
  have col (y) : r y b.succ ↔ y = x.succ ∨ y = b.succ := by
    cases y using Fin.cases with
    | zero => simp [r,attach,Ne.symm (Fin.succ_ne_zero _),show b ≠ i by omega]
    | succ y =>
      change (pairGap m (b.val-3) b.val y b ∧ ¬(y = i ∧ b = i)) ↔ _
      simp only [pairGap,gap,hole,stemGraph,Fin.succ_inj,and_true]
      constructor
      · intro e; omega
      · intro e; omega
  refine undo_split (r := r) (sub_split (fun _ _ e => e.1.1) _ _ _) ?_ ?_ h
  · exact ⟨x.succ,b.succ,(col _).mpr (.inl rfl),(col _).mpr (.inr rfl),by simp only [ne_eq,Fin.succ_inj]; omega⟩
  intro u v w p q z ne nf
  rw [col] at p q z
  grind

lemma shorten_chord (hm : 3 ≤ m) {a i b : Fin (3*(m+1))}
    (ha : a.val = 0) (hi : i.val = 1) (hb : 10 ≤ b.val)
    (h : Copy g (chord (m+1) a i b)) :
    ∃ x y z : Fin (3*m), x.val = 0 ∧ y.val = 1 ∧ z.val+3 = b.val ∧ Copy g (chord m x y z) := by
  let x : Fin (3*m) := ⟨0,by omega⟩
  let y : Fin (3*m) := ⟨1,by omega⟩
  let z : Fin (3*m) := ⟨b.val-3,by omega⟩
  have Z : z.val = b.val-3 := rfl
  have f := pair_first (m := m) (x := z.val-3) (y := z.val)
    (by omega) (by omega) (by omega) z.isLt (by omega)
  rw [show pairGap (m+1) (z.val-3+3) (z.val+3) = pairGap (m+1) (b.val-3) b.val by
    congr 1 <;> omega] at f
  have A : jump 3 x = a := Fin.ext ha.symm
  have I : jump 3 y = i := Fin.ext hi.symm
  have B : jump 3 z = b := high_jump (by omega) (by omega)
  exact ⟨x,y,z,rfl,rfl,by omega,
    ((f.split A I I).extra (b := z.succ) (lift_zero _) (congrArg Fin.succ B)).copy h⟩


lemma chord_old {a i b x y : Fin (3*m)} (e : stemGraph m x y)
    (h : ¬(x.val = 1 ∧ y.val = 4)) (t : ¬(x.val = b.val-3 ∧ y = b))
    (u : ¬(x = i ∧ y = i)) : chord m a i b x.succ y.succ :=
  .inl ⟨⟨⟨e,h⟩,fun z => t ⟨z.1,Fin.ext z.2⟩⟩,u⟩

lemma near_chord (hm : 2 ≤ m) {a i b : Fin (3*(m+1))}
    (ha : a.val = 0) (hi : i.val = 1) (hb : b.val = 4)
    (h : Copy g (chord (m+1) a i b)) : Copy g (stemGraph m) := by
  let u : Fin (3*m) := ⟨3*m-1,by omega⟩
  let v : Fin (3*m) := ⟨1,by omega⟩
  let t : Fin (3*m) := ⟨3*m-2,by omega⟩
  let w : Fin (3*m) := ⟨2,by omega⟩
  let c : Fin (3*(m+1)) := ⟨2,by omega⟩
  have hc : c.val = 2 := rfl
  let X := fun j : Fin (3*m) => (jump 0 j).succ
  let D := swap 0 i.succ * swap a.succ i.succ
  have ai : a ≠ i := by omega
  have D0 : D 0 = i.succ := by simp [D,swap_apply_of_ne_of_ne (Ne.symm (Fin.succ_ne_zero a)) (Ne.symm (Fin.succ_ne_zero i))]
  have Da : D a.succ = 0 := by simp [D]
  have Di : D i.succ = a.succ := by simp [D,swap_apply_of_ne_of_ne (Fin.succ_ne_zero a)
    (show a.succ ≠ i.succ by simpa using ai)]
  have fix (j : Fin (3*(m+1))) (ja : j ≠ a) (ji : j ≠ i) : D j.succ = j.succ := by
    simp only [D,Perm.mul_apply,swap_apply_of_ne_of_ne
      (show j.succ ≠ a.succ by simpa using ja) (show j.succ ≠ i.succ by simpa using ji),
      swap_apply_of_ne_of_ne (Fin.succ_ne_zero j) (show j.succ ≠ i.succ by simpa using ji)]
  have J (j : Fin (3*m)) : (jump 0 j).val = j.val+3 := by simp [jump]
  have DX (j) : D (X j) = X j := fix _ (by have := J j; omega) (by have := J j; omega)
  have Dc := fix c (by omega) (by omega)
  refine two_paths X D u v t w 0 c.succ ((Fin.succ_injective _).comp (jump_inj 0))
    (by rintro ⟨j,e⟩; exact Fin.succ_ne_zero _ e)
    (by rintro ⟨j,e⟩; have := Fin.succ_inj.mp e; have := J j; omega)
    (Ne.symm (Fin.succ_ne_zero _)) ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro j o
    cases j using Fin.cases with
    | zero => rw [D0]; exact .inl (.inr rfl)
    | succ j =>
      have out : j ∉ Set.range (@jump m 0) := by rintro ⟨l,rfl⟩; exact o ⟨l,rfl⟩
      have := (jump_out (by omega) j).mp out
      have : j = a ∨ j = i ∨ j = c := by omega
      rcases this with rfl|rfl|rfl
      · rw [Da]; exact .inl (.inr rfl)
      · rw [Di]; apply chord_old <;> (try unfold stemGraph) <;> omega
      rw [Dc]; apply chord_old <;> (try unfold stemGraph) <;> omega
  · rw [D0]
    have U : (jump 0 u).val = 3*m-1+3 := J _
    apply chord_old <;> (try unfold stemGraph) <;> omega
  · rw [DX]
    exact .inr ⟨rfl,congrArg Fin.succ (Fin.ext (show (jump 0 v).val = b.val from hb.symm))⟩
  · rw [Dc]
    have T : (jump 0 t).val = 3*m-2+3 := J _
    apply chord_old <;> (try unfold stemGraph) <;> omega
  · rw [DX]
    have W : (jump 0 w).val = 5 := rfl
    apply chord_old <;> (try unfold stemGraph) <;> omega
  intro x y e ne nf
  rw [DX]
  have := J x
  exact chord_old (shift_edge x y e (fun z => ne ⟨Fin.ext z.1,Fin.ext z.2⟩)
    (fun z => nf ⟨Fin.ext z.1,Fin.ext z.2⟩)) (by omega) (by omega) (by omega)


lemma far_chord (hm : 2 ≤ m) {a i b : Fin (3*(m+1))}
    (_ha : a.val = 0) (hi : i.val = 1) (hb : b.val = 7)
    (h : Copy g (chord (m+1) a i b)) : Copy g (stemGraph m) := by
  let u : Fin (3*m) := ⟨1,by omega⟩
  let v : Fin (3*m) := ⟨0,by omega⟩
  let t : Fin (3*m) := ⟨2,by omega⟩
  let w : Fin (3*m) := ⟨5,by omega⟩
  let d : Fin (3*(m+1)) := ⟨3,by omega⟩
  let e : Fin (3*(m+1)) := ⟨4,by omega⟩
  let f : Fin (3*(m+1)) := ⟨5,by omega⟩
  have U : u.val = 1 := rfl
  have V : v.val = 0 := rfl
  have T : t.val = 2 := rfl
  have W : w.val = 5 := rfl
  have L : d.val = 3 := rfl
  have E : e.val = 4 := rfl
  have F : f.val = 5 := rfl
  let X := fun j : Fin (3*m) => if j = u then (0 : Fin (3*(m+1)+1)) else (jump 3 j).succ
  let D := swap 0 i.succ * swap d.succ e.succ
  have J (j : Fin (3*m)) : (jump 3 j).val = if j.val < 3 then j.val else j.val+3 := rfl
  have Xi : Function.Injective X := by
    intro x y eq
    unfold X at eq
    split_ifs at eq with r s
    · exact r.trans s.symm
    · exact (Fin.succ_ne_zero _ eq.symm).elim
    · exact (Fin.succ_ne_zero _ eq).elim
    exact jump_inj _ (Fin.succ_inj.mp eq)
  have out (z : Fin (3*(m+1))) : z.succ ∉ Set.range X ↔ z = i ∨ z = d ∨ z = e ∨ z = f := by
    constructor
    · intro q
      by_cases ze : z.val < 3
      · let l : Fin (3*m) := ⟨z.val,by omega⟩
        have ql : l.val = z.val := rfl
        by_cases h : l = u
        · omega
        exact (q ⟨l,by rw [show X l = (jump 3 l).succ from if_neg h]; exact congrArg Fin.succ (Fin.ext (if_pos ze))⟩).elim
      by_cases zh : 6 ≤ z.val
      · let l : Fin (3*m) := ⟨z.val-3,by omega⟩
        have ql : l.val = z.val-3 := rfl
        have jl : jump 3 l = z := high_jump (by omega) (by omega)
        exact (q ⟨l,by simp [X,show l ≠ u by omega,jl]⟩).elim
      omega
    rintro p ⟨x,eq⟩
    unfold X at eq
    split at eq
    · exact Fin.succ_ne_zero _ eq.symm
    have := Fin.succ_inj.mp eq
    have j := J x
    split at j <;> omega
  have dn : d.succ ≠ i.succ := by simp only [ne_eq,Fin.succ_inj]; omega
  have en : e.succ ≠ i.succ := by simp only [ne_eq,Fin.succ_inj]; omega
  have D0 : D 0 = i.succ := by
    simp [D,swap_apply_of_ne_of_ne (Ne.symm (Fin.succ_ne_zero d)) (Ne.symm (Fin.succ_ne_zero e))]
  have Di : D i.succ = 0 := by simp [D,swap_apply_of_ne_of_ne dn.symm en.symm]
  have Dd : D d.succ = e.succ := by simp [D,swap_apply_of_ne_of_ne (Fin.succ_ne_zero e) en]
  have De : D e.succ = d.succ := by simp [D,swap_apply_of_ne_of_ne (Fin.succ_ne_zero d) dn]
  have fix (z : Fin (3*(m+1))) (zi : z ≠ i) (zd : z ≠ d) (ze : z ≠ e) :
      D z.succ = z.succ := by
    simp only [D,Perm.mul_apply,swap_apply_of_ne_of_ne
      (show z.succ ≠ d.succ by simpa using zd) (show z.succ ≠ e.succ by simpa using ze),
      swap_apply_of_ne_of_ne (Fin.succ_ne_zero z) (show z.succ ≠ i.succ by simpa using zi)]
  have Df := fix f (by omega) (by omega) (by omega)
  have DX (j) : D (X j) = (jump 3 j).succ := by
    unfold X
    split
    · next h =>
      subst j
      rw [D0]; exact congrArg Fin.succ (Fin.ext hi)
    next h =>
      have jv := J j
      apply fix <;> split at jv <;> omega
  refine two_paths X D u v t w i.succ f.succ Xi ((out i).mpr (by simp)) ((out f).mpr (by simp))
    (by simp only [ne_eq,Fin.succ_inj]; omega) ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro j o
    cases j using Fin.cases with
    | zero => exact (o ⟨u,if_pos rfl⟩).elim
    | succ j =>
      rcases (out j).mp o with rfl|rfl|rfl|rfl
      · rw [Di]; exact .inl (.inl rfl)
      · rw [Dd]; apply chord_old <;> (try unfold stemGraph) <;> omega
      · rw [De]; apply chord_old <;> (try unfold stemGraph) <;> omega
      rw [Df]; apply chord_old <;> (try unfold stemGraph) <;> omega
  · rw [Di,show X u = 0 from if_pos rfl]; exact .inl (.inl rfl)
  · rw [DX]
    have jv : (jump 3 v).val = 0 := rfl
    apply chord_old <;> (try unfold stemGraph) <;> omega
  · rw [Df,show X t = (jump 3 t).succ from if_neg (by omega)]
    have jt : (jump 3 t).val = 2 := rfl
    apply chord_old <;> (try unfold stemGraph) <;> omega
  · rw [DX]
    have jw : (jump 3 w).val = 8 := rfl
    apply chord_old <;> (try unfold stemGraph) <;> omega
  intro x y axy ne nf
  rw [DX]
  unfold X
  split
  · next xu =>
    have alt : y.val = 1 ∨ y.val = 4 := by unfold stemGraph at axy; omega
    have jy := J y
    rcases alt with l|l
    · exact .inl (.inr (congrArg Fin.succ (Fin.ext (by split at jy <;> omega))))
    exact .inr ⟨rfl,congrArg Fin.succ (Fin.ext (by split at jy <;> omega))⟩
  next xu =>
    have jx := J x
    have axy' := jump_simple (d := 3) (w := 1) (by omega) (by omega) rfl (.inl rfl) x y
      ⟨axy,by omega⟩ (by omega)
    exact chord_old axy'.1 axy'.2 (by split at jx <;> omega) (by split at jx <;> omega)


theorem chord_smaller (hm : 3 ≤ m) {a i b : Fin (3*m)}
    (ha : a.val = 0) (hi : i.val = 1) (hb : b.val%3 = 1) (l : 3 ≤ b.val)
    (u : Copy g (chord m a i b)) :
    ∃ n, 2 ≤ n ∧ n < m ∧ Copy g (stemGraph n) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => omega
    | succ m =>
      by_cases x : b.val = 4
      · exact ⟨m,by omega,by omega,near_chord (by omega) ha hi x u⟩
      by_cases y : b.val = 7
      · exact ⟨m,by omega,by omega,far_chord (by omega) ha hi y u⟩
      obtain ⟨c,d,e,hc,hd,he,v⟩ := shorten_chord (by omega) ha hi (by omega) u
      obtain ⟨n,hn,lt,z⟩ := ih m (by omega) (by omega)
        (a := c) (i := d) (b := e) hc hd (by omega) (by omega) v
      exact ⟨n,hn,by omega,z⟩

/-- RST 4.11 in the subcubic signed host. The two-block cases give
Bud. In larger stems the center and chord constructions reduce the
number of blocks, so the induction need not preserve minimality. -/
theorem classify_stem : Classification := by
  intro k m g _ hr hc _ hp hm _ a ha sh
  let i : Fin (3*m) := ⟨1,by omega⟩
  have hi : i.val = 1 := rfl
  have dc : Subcubic g := ⟨fun x => (hr x).le,fun y => (hc y).le⟩
  have p := normalize hm ha hi dc hp sh
  by_cases e : m = 2
  · subst m
    obtain rfl : a = 0 := Fin.ext ha
    exact .inl (two_blocks p)
  right
  rcases surviving hm ha hi p with h|⟨b,t,hb,l,_,h⟩
  · cases m with
    | zero => omega
    | succ m => exact ⟨m,by omega,by omega,direct_smaller (by omega) ha h⟩
  exact chord_smaller (by omega) ha hi hb l (to_chord hi hb l h)

end Spine

theorem bud_of_stem (classify : Classification) (hk : 3 ≤ k)
    (hr : ∀ i, (univ.filter (g i)).card = 3)
    (hc : ∀ j, (univ.filter fun i => g i j).card = 3)
    (he : Expands g) (hp : Pfaffian g) {m} (hm : 2 ≤ m)
    (u : Extension.Copy g (stemGraph m)) : Extension.Copy g budGraph := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    let a : Fin (3*m) := ⟨0,by omega⟩
    rcases classify k m g hk hr hc he hp hm u a rfl
      (Spine.short_stem hm u he hc a rfl) with p|⟨t,ht,lt,v⟩
    · exact p
    exact ih t lt ht v

theorem structure_of_classification (classify : Classification) :
    StructureTheorem := by
  intro k g hk hr hc he hp
  by_cases h : Planar g
  · exact .inl (planarFaces hr hc h)
  have sub : Subcubic g := ⟨fun i => (hr i).le,fun j => (hc j).le⟩
  obtain ⟨n,r,m⟩ := exists_minimal (by omega : 2 ≤ k) (he.elementary hc) h
  obtain ⟨_,_,_,M,strict⟩ := m.candidate
  have d := inherited strict sub
  have bud : Extension.Copy g budGraph := by
    obtain ⟨K,⟨l,size⟩|s⟩ := m.bud_or_stem d (M.signing hp)
    · exact K.bud_model d l size strict
    obtain ⟨t,ht,u⟩ := Spine.indexed K m d s strict
    exact bud_of_stem classify hk hr hc he hp ht u
  rcases Extension.bud_outcome bud hr hc he hp with a|b
  · exact .inr (.inl a)
  exact .inr (.inr (.inl b))

end Removal
end CubicBrace

namespace CubicBrace.Realize
open Finset SimpleGraph Equiv
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {k : ℕ} {a b : Fin k ↪ V}

/-- Bipartiteness restricts every neighbor to the opposite range. -/
lemma degree (parts : G.IsBipartiteWith (Set.range a) (Set.range b))
    (reg : ∀ v, G.degree v = 3) (i : Fin k) :
    (univ.filter fun j => G.Adj (a i) (b j)).card = 3 := by
  have eq : (univ.filter fun j => G.Adj (a i) (b j)).map b = G.neighborFinset (a i) := by
    ext v
    simp only [mem_map,mem_filter,mem_univ,true_and,mem_neighborFinset]
    constructor
    · rintro ⟨j,h,rfl⟩
      exact h
    intro h
    obtain ⟨j,rfl⟩ := parts.mem_of_mem_adj (Set.mem_range_self i) h
    exact ⟨j,h,rfl⟩
  rw [← card_map (f := b),eq,card_neighborFinset_eq_degree,reg]

lemma covers (parts : G.IsBipartiteWith (Set.range a) (Set.range b))
    (reg : ∀ v, G.degree v = 3) (v : V) : v ∈ Set.range a ∨ v ∈ Set.range b := by
  obtain ⟨w,h⟩ := (G.degree_pos_iff_exists_adj v).mp (by rw [reg]; decide)
  exact (parts.mem_of_adj h).imp And.left And.left

omit [Fintype V] in
lemma glue {X Y : Type} {f : X → V} {g : Y → V}
    (hf : Function.Injective f) (hg : Function.Injective g) (hne : ∀ x y, f x ≠ g y) :
    Function.Injective (Sum.elim f g) := by
  rintro (x|x) (y|y) h
  · exact congrArg Sum.inl (hf h)
  · exact (hne x y h).elim
  · exact (hne y x h.symm).elim
  · exact congrArg Sum.inr (hg h)

def corners : Fin 4 → Bool ⊕ Bool
  | 0 => .inl false
  | 1 => .inr false
  | 2 => .inl true
  | _ => .inr true

omit [Fintype V] [DecidableRel G.Adj] in
lemma four (parts : G.IsBipartiteWith (Set.range a) (Set.range b))
    (C : Square (fun i j => G.Adj (a i) (b j))) :
    ∃ z : SimpleGraph.Copy (cycleGraph 4) G,
      ∀ v ∈ Set.range z, (∃ i, v = a (C.row i)) ∨ (∃ j, v = b (C.col j)) := by
  let f := Sum.elim (a ∘ C.row) (b ∘ C.col)
  have inj : Function.Injective f := glue (a.injective.comp C.rows) (b.injective.comp C.cols)
    (fun i j e => Set.disjoint_left.mp parts.disjoint (Set.mem_range_self (C.row i))
      ⟨C.col j,e.symm⟩)
  have ci : Function.Injective corners := by
    unfold Function.Injective
    decide
  have pairs : ∀ i j, (cycleGraph 4).Adj i j →
      ((corners i).isLeft = true ∧ (corners j).isRight = true) ∨
      ((corners i).isRight = true ∧ (corners j).isLeft = true) := by decide
  have adj : ∀ ⦃i j⦄, (cycleGraph 4).Adj i j → G.Adj (f (corners i)) (f (corners j)) := by
    intro i j h
    have d := pairs i j h
    revert d
    cases corners i <;> cases corners j <;> simp <;>
      first | exact C.full _ _ | exact (C.full _ _).symm
  refine ⟨⟨⟨f ∘ corners,@adj⟩,inj.comp ci⟩,?_⟩
  rintro _ ⟨i,rfl⟩
  change (∃ u, f (corners i) = a (C.row u)) ∨ ∃ u, f (corners i) = b (C.col u)
  cases corners i with
  | inl x => exact .inl ⟨x,rfl⟩
  | inr y => exact .inr ⟨y,rfl⟩

lemma two (parts : G.IsBipartiteWith (Set.range a) (Set.range b))
    (reg : ∀ v, G.degree v = 3)
    (C D : Square (fun i j => G.Adj (a i) (b j))) (apart : ∀ i j, D.row i ≠ C.row j) :
    ∃ x y : SimpleGraph.Copy (cycleGraph 4) G, Disjoint (Set.range x) (Set.range y) := by
  obtain ⟨x,hx⟩ := four parts C
  obtain ⟨y,hy⟩ := four parts D
  refine ⟨x,y,Set.disjoint_left.mpr fun v vx vy => ?_⟩
  rcases hx v vx with ⟨i,rfl⟩|⟨i,rfl⟩ <;> rcases hy _ vy with ⟨j,e⟩|⟨j,e⟩
  · exact apart j i (a.injective e.symm)
  · exact Set.disjoint_left.mp parts.disjoint (Set.mem_range_self _) ⟨_,e.symm⟩
  · exact Set.disjoint_left.mp parts.disjoint ⟨_,e.symm⟩ (Set.mem_range_self _)
  let f := Sum.elim D.row C.row
  have h : Function.Injective f := glue D.rows C.rows apart
  have hit (z) : G.Adj (b (C.col i)) (a (f z)) := by
    cases z with
    | inl r => rw [e]; exact (D.full r j).symm
    | inr r => exact (C.full r i).symm
  have le := card_le_card_of_injOn (s := (univ : Finset (Bool ⊕ Bool)))
    (t := G.neighborFinset (b (C.col i))) (a ∘ f)
    (fun z _ => by simpa using hit z) (a.injective.comp h).injOn
  simp [reg] at le

end CubicBrace.Realize

namespace CubicBrace.Realize
open Finset SimpleGraph Equiv
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {k : ℕ} {a b : Fin k ↪ V}

def cyclic := SimpleGraph.fromRel (fun i j : Fin 14 =>
  i.val < 7 ∧ 7 ≤ j.val ∧ (j.val - i.val) % 7 ∈ ({0, 1, 3} : Finset ℕ))

def index : Fin 7 ⊕ Fin 7 ≃ Fin 14 := finSumFinEquiv

lemma offsets : ∀ i j : Fin 7,
    (¬cyclic.Adj (index (.inl i)) (index (.inl j))) ∧
    (¬cyclic.Adj (index (.inr i)) (index (.inr j))) ∧
    (cyclic.Adj (index (.inl i)) (index (.inr j)) ↔ fano i j) := by
  simp only [cyclic,fromRel_adj]
  decide

/-- At equality all model vertices are branch vertices. There is no room
for an internal vertex, and every edge must be a Fano incidence. -/
lemma label (parts : G.IsBipartiteWith (Set.range a) (Set.range b))
    (reg : ∀ v, G.degree v = 3) (size : k = 7)
    (M : Model (fun i j => G.Adj (a i) (b j)) fano)
    (hp : Pfaffian (fun i j => G.Adj (a i) (b j))) : Nonempty (cyclic ≃g G) := by
  have sur := ((Fintype.bijective_iff_injective_and_card M.e).mpr
    ⟨M.inj,by simp [size]⟩).2
  let f := fun i => a (M.e i)
  let g := fun j => b (M.ρ (M.e j))
  have cross (i j) : G.Adj (f i) (g j) ↔ fano i j := by
    constructor
    · intro h
      have via : M.Via (fun x y => x = i ∨ y = j) (M.e i) (M.e j) :=
        ⟨[],by simp,List.isChain_pair.mpr h⟩
      exact via.incident hp
    intro h
    have nil : M.path i j = [] := List.eq_nil_iff_forall_not_mem.mpr
      (fun x hx => M.inner i j h x hx (sur x))
    have q := M.chain i j h
    rw [nil] at q
    simp only [List.nil_append,List.isChain_pair] at q
    exact q
  have inj := glue (f := f) (g := g) (a.injective.comp M.inj)
    (b.injective.comp (M.ρ.injective.comp M.inj)) (fun i j e =>
      Set.disjoint_left.mp parts.disjoint (Set.mem_range_self _) ⟨_,e.symm⟩)
  have onto : Function.Surjective (Sum.elim f g) := by
    intro v
    rcases covers parts reg v with ⟨x,rfl⟩|⟨y,rfl⟩
    · obtain ⟨i,rfl⟩ := sur x
      exact ⟨.inl i,rfl⟩
    obtain ⟨j,hj⟩ := sur (M.ρ.symm y)
    exact ⟨.inr j,congrArg b (M.ρ.eq_symm_apply.mp hj)⟩
  let e := Equiv.ofBijective (Sum.elim f g) ⟨inj,onto⟩
  refine ⟨⟨index.symm.trans e,?_⟩⟩
  intro u v
  obtain ⟨x,rfl⟩ := index.surjective u
  obtain ⟨y,rfl⟩ := index.surjective v
  simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
  rcases x with i|i <;> rcases y with j|j
  · exact iff_of_false (fun h => Set.disjoint_left.mp parts.disjoint
      (Set.mem_range_self (M.e j)) (parts.mem_of_mem_adj (Set.mem_range_self (M.e i)) h))
      (offsets i j).1
  · exact (cross i j).trans (offsets i j).2.2.symm
  · exact (G.adj_comm _ _).trans ((cross j i).trans ((offsets j i).2.2.symm.trans (cyclic.adj_comm _ _)))
  · exact iff_of_false (fun h => Set.disjoint_left.mp parts.disjoint.symm
      (Set.mem_range_self (M.ρ (M.e j)))
      (parts.symm.mem_of_mem_adj (Set.mem_range_self (M.ρ (M.e i))) h))
      (offsets i j).2.1

end CubicBrace.Realize

namespace CubicBrace.Realize
open Finset SimpleGraph Equiv
open scoped Classical

variable {K : Type} [Fintype K] [DecidableEq K] {k : ℕ}

/-- Use the column class first to keep the matching convention. -/
lemma transport (s : K → K → Prop) [DecidableRel s] (e : Fin k ≃ K)
    (slack : ∀ X : Finset K, X.Nonempty →
      (univ.filter fun j => ∃ i ∈ X, s j i) ≠ univ →
      X.card + 2 ≤ (univ.filter fun j => ∃ i ∈ X, s j i).card)
    (signed : ∃ (w : K → K → ℤˣ) (u : ℤˣ), ∀ p : Perm K, (∀ j, s (p j) j) →
      Perm.sign p * ∏ j, w (p j) j = u) :
    Expands (fun i j => s (e j) (e i)) ∧ Pfaffian (fun i j => s (e j) (e i)) := by
  constructor
  · intro X pos bound
    let Y := univ.filter fun j => ∃ i ∈ X.map e.toEmbedding, s j i
    have h : (X.map e.toEmbedding).card + 2 ≤ Y.card := by
      by_cases hY : Y = univ
      · rw [hY,card_map,card_univ,← Fintype.card_congr e,Fintype.card_fin]
        exact bound
      exact slack _ (by rw [← card_pos,card_map]; exact pos) hY
    rw [card_map] at h
    refine h.trans (card_le_card_of_injOn e.symm ?_ e.symm.injective.injOn)
    intro j hj
    obtain ⟨i,hi,a⟩ := (mem_filter.mp hj).2
    obtain ⟨l,hl,rfl⟩ := mem_map.mp hi
    simp only [mem_coe,mem_filter,mem_univ,true_and,e.apply_symm_apply]
    exact ⟨l,hl,a⟩
  obtain ⟨w,u,hw⟩ := signed
  refine ⟨fun i j => w (e j) (e i),u,?_⟩
  intro p hp
  have h := hw (e.permCongr p) (fun j => by
    simpa [Equiv.permCongr_apply] using hp (e.symm j))
  rw [Perm.sign_permCongr,← e.prod_comp (fun j => w (e.permCongr p j) j)] at h
  simpa only [Equiv.permCongr_apply,e.symm_apply_apply] using h

end CubicBrace.Realize

open scoped Classical in
theorem OMA.solution : OMA.R_Erdos151_erdos_151_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro V K _ _ _ _ G _ row col s N nonempty parts cubic _ _ _ _ revSlack signed
  let k := Fintype.card K
  let e : Fin k ≃ K := (Fintype.equivFin K).symm
  let a := e.toEmbedding.trans col
  let b := e.toEmbedding.trans row
  let g := fun i j => G.Adj (a i) (b j)
  have bip : G.IsBipartiteWith (Set.range a) (Set.range b) := by
    have ra : Set.range a = Set.range col := e.surjective.range_comp col
    have rb : Set.range b = Set.range row := e.surjective.range_comp row
    rw [ra,rb]
    exact parts.symm
  have htrans : (fun i j => s (e j) (e i)) = g :=
    funext fun i => funext fun j => propext (G.adj_comm _ _)
  have both := CubicBrace.Realize.transport s e revSlack signed
  rw [htrans] at both
  have hr (i) : (Finset.univ.filter (g i)).card = 3 :=
    CubicBrace.Realize.degree bip cubic i
  have hc (j) : (Finset.univ.filter fun i => g i j).card = 3 := by
    refine Eq.trans (congrArg Finset.card (Finset.filter_congr ?_)) (CubicBrace.Realize.degree bip.symm cubic j)
    intro i _
    exact G.adj_comm _ _
  obtain ⟨v⟩ := nonempty
  have ne : Nonempty (Fin k) := by
    rcases CubicBrace.Realize.covers bip cubic v with ⟨i,_⟩|⟨i,_⟩ <;> exact ⟨i⟩
  have hk : 3 ≤ k := by
    obtain ⟨i⟩ := ne
    simpa only [hr, Fintype.card_fin] using Finset.card_le_univ (Finset.univ.filter (g i))
  have outcome := CubicBrace.inductionStep
    (CubicBrace.Removal.structure_of_classification CubicBrace.Removal.Spine.classify_stem)
    k g hk (by intro i; convert hr i using 1; congr!)
    (by intro j; convert hc j using 1; congr!) both.1 both.2
  rcases outcome with ⟨size,⟨M⟩,_⟩|⟨⟨C⟩,away⟩
  · exact .inl (CubicBrace.Realize.label bip cubic size M both.2)
  obtain ⟨D,dis⟩ := away C
  exact .inr (.inl (CubicBrace.Realize.two bip cubic C D dis))
