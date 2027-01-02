import OMAStatements.S_mo_412219_c2
import Mathlib

namespace EGWord

open OMA.S_mo_412219_c2

section words
variable {H K : Type} [Group H] [Group K]

theorem eval_nil {n : ℕ} (a : Fin n → H) : eval a [] = 1 := by simp [eval]

theorem eval_append {n : ℕ} (a : Fin n → H) (v w : Word n) :
    eval a (v ++ w) = eval a v * eval a w := by simp [eval]

theorem eval_cons {n : ℕ} (a : Fin n → H) (p : Fin n × Bool) (w : Word n) :
    eval a (p :: w) = (if p.2 then a p.1 else (a p.1)⁻¹) * eval a w := by simp [eval]

/-- The inverse word. -/
def winv {n : ℕ} (w : Word n) : Word n := (w.map fun q => (q.1, !q.2)).reverse

theorem eval_winv {n : ℕ} (a : Fin n → H) (w : Word n) : eval a (winv w) = (eval a w)⁻¹ := by
  induction w with
  | nil => simp [winv, eval]
  | cons p w ih =>
    have : winv (p :: w) = winv w ++ [(p.1, !p.2)] := by simp [winv]
    rw [this, eval_append, ih, eval_cons a p w, mul_inv_rev, eval_cons, eval_nil, mul_one]
    rcases p with ⟨i, b⟩
    cases b <;> simp

theorem eval_hom {n : ℕ} (φ : H →* K) (a : Fin n → H) (w : Word n) :
    φ (eval a w) = eval (fun i => φ (a i)) w := by
  induction w with
  | nil => simp [eval_nil]
  | cons p w ih =>
    rw [eval_cons, eval_cons, map_mul, ih]
    split_ifs <;> simp

theorem exists_word {n : ℕ} (a : Fin n → H) (ha : Subgroup.closure (Set.range a) = ⊤) (h : H) :
    ∃ w : Word n, eval a w = h := by
  have hm : h ∈ Subgroup.closure (Set.range a) := ha ▸ Subgroup.mem_top h
  induction hm using Subgroup.closure_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact ⟨[(i, true)], by simp [eval]⟩
  | one => exact ⟨[], eval_nil a⟩
  | mul x y _ _ h1 h2 =>
    obtain ⟨v, rfl⟩ := h1; obtain ⟨w, rfl⟩ := h2; exact ⟨v ++ w, eval_append a v w⟩
  | inv x _ h1 => obtain ⟨v, rfl⟩ := h1; exact ⟨winv v, eval_winv a v⟩

/-- Replace the `i`-th letter by the `i`-th word of the list `l`. -/
def sub {k m : ℕ} (l : List (Word m)) (w : Word k) : Word m :=
  w.flatMap fun p => bif p.2 then (l[(p.1 : ℕ)]?).getD [] else winv ((l[(p.1 : ℕ)]?).getD [])

theorem eval_sub {k m : ℕ} (a : Fin m → H) (b : Fin k → H) (l : List (Word m))
    (h : ∀ i : Fin k, eval a ((l[(i : ℕ)]?).getD []) = b i) (w : Word k) :
    eval a (sub l w) = eval b w := by
  induction w with
  | nil => simp [sub, eval_nil]
  | cons p w ih =>
    have : sub l (p :: w) = (bif p.2 then (l[(p.1 : ℕ)]?).getD [] else
      winv ((l[(p.1 : ℕ)]?).getD [])) ++ sub l w := by simp [sub]
    rw [this, eval_append, ih, eval_cons]
    rcases p with ⟨i, b⟩
    cases b <;> simp [h, eval_winv]

theorem winv_primrec {n : ℕ} : Primrec (winv : Word n → Word n) := by
  refine Primrec.list_reverse.comp (Primrec.list_map Primrec.id ?_)
  exact (Primrec.pair (Primrec.fst.comp Primrec.snd)
    (Primrec.not.comp (Primrec.snd.comp Primrec.snd))).to₂

theorem sub_primrec {k m : ℕ} : Primrec₂ (sub : List (Word m) → Word k → Word m) := by
  have hget : Primrec fun q : (List (Word m) × Word k) × (Fin k × Bool) =>
      ((q.1.1[(q.2.1 : ℕ)]?).getD [] : Word m) :=
    Primrec.option_getD.comp (Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.fin_val.comp (Primrec.fst.comp Primrec.snd))) (Primrec.const [])
  refine Primrec.list_flatMap Primrec.snd ?_
  exact (Primrec.cond (Primrec.snd.comp Primrec.snd) hget (winv_primrec.comp hget)).to₂

/-- Changing the generating tuple is a computable substitution. -/
theorem change {k m : ℕ} (a : Fin m → H) (ha : Subgroup.closure (Set.range a) = ⊤) (b : Fin k → H) :
    ∃ s : Word k → Word m, Computable s ∧ ∀ w, eval a (s w) = eval b w := by
  choose f hf using fun i => exists_word a ha (b i)
  refine ⟨sub (List.ofFn f), (sub_primrec.comp (Primrec.const _) Primrec.id).to_comp,
    fun w => eval_sub a b _ (fun i => ?_) w⟩
  simp [hf]

theorem re_change {k m : ℕ} (a : Fin m → H) (ha : Subgroup.closure (Set.range a) = ⊤) (b : Fin k → H)
    (h : REPred fun w : Word m => eval a w = 1) : REPred fun w : Word k => eval b w = 1 := by
  obtain ⟨s, hs, he⟩ := change a ha b
  exact (show REPred fun w => eval a (s w) = 1 from Partrec.comp h hs).of_eq fun w => by rw [he]

end words

/-- The projection of a computable relation is recursively enumerable. -/
theorem re_exists {α β : Type} [Primcodable α] [Primcodable β] {p : α × β → Prop}
    (hp : ComputablePred p) : REPred fun a => ∃ b, p (a, b) := by
  obtain ⟨f, hf, rfl⟩ := ComputablePred.computable_iff.1 hp
  let g : α → ℕ → Option Unit := fun a n =>
    (Encodable.decode (α := β) n).bind fun b => bif f (a, b) then some () else none
  have hg : Computable₂ g := by
    refine Computable.option_bind (Computable.decode.comp Computable.snd) ?_
    exact (Computable.cond (hf.comp (Computable.pair (Computable.fst.comp Computable.fst)
      Computable.snd)) (Computable.const _) (Computable.const _)).to₂
  refine (Partrec.rfindOpt hg).dom_re.of_eq fun a => ?_
  rw [Nat.rfindOpt_dom]
  constructor
  · rintro ⟨n, u, hu⟩
    obtain ⟨b, -, hb⟩ := Option.bind_eq_some_iff.1 hu
    refine ⟨b, ?_⟩
    by_contra hc
    have hc' : f (a, b) = false := by simpa using hc
    change (bif f (a, b) then some () else none) = some u at hb
    rw [hc'] at hb
    cases hb
  · rintro ⟨b, hb⟩
    exact ⟨Encodable.encode b, (), by simp [g, hb]⟩

section EG
variable {G : Type} [Group G]

/-- The identity map and the constants `a i`, as elements of `E(G)`. -/
def gens {n : ℕ} (a : Fin n → G) : Fin (n + 1) → E G :=
  Fin.cons ⟨fun x => x, Subgroup.subset_closure (Or.inr rfl)⟩
    fun i => ⟨fun _ => a i, Subgroup.subset_closure (Or.inl ⟨a i, rfl⟩)⟩

theorem eval_gens {n : ℕ} (a : Fin n → G) (w : Word (n + 1)) (g : G) :
    ((eval (gens a) w : E G) : G → G) g = eval (Fin.cons g a : Fin (n + 1) → G) w := by
  have := eval_hom ((Pi.evalMonoidHom (fun _ : G => G) g).comp (E G).subtype) (gens a) w
  refine this.trans ?_
  congr 1
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [gens]

theorem eval_gens_one {n : ℕ} (a : Fin n → G) (w : Word (n + 1)) :
    eval (gens a) w = 1 ↔ ∀ g : G, eval (Fin.cons g a : Fin (n + 1) → G) w = 1 := by
  simp_rw [← eval_gens]
  rw [Subtype.ext_iff, funext_iff]
  rfl

theorem gens_generate {n : ℕ} (a : Fin n → G) (ha : Subgroup.closure (Set.range a) = ⊤) :
    Subgroup.closure (Set.range (gens a)) = ⊤ := by
  rw [eq_top_iff]
  have key : E G ≤ (Subgroup.closure (Set.range (gens a))).map (E G).subtype := by
    refine (Subgroup.closure_le _).2 ?_
    rintro f (⟨g, rfl⟩ | rfl)
    · obtain ⟨w, rfl⟩ := exists_word a ha g
      have h1 := eval_hom (Pi.constMonoidHom G G) a w
      have h2 : ∀ w : Word n, eval (fun i => Pi.constMonoidHom G G (a i)) w ∈
          (Subgroup.closure (Set.range (gens a))).map (E G).subtype := by
        intro w
        refine Subgroup.list_prod_mem _ fun y hy => ?_
        obtain ⟨p, -, rfl⟩ := List.mem_map.1 hy
        have h3 : Pi.constMonoidHom G G (a p.1) ∈
            (Subgroup.closure (Set.range (gens a))).map (E G).subtype :=
          ⟨gens a p.1.succ, Subgroup.subset_closure ⟨_, rfl⟩, rfl⟩
        split_ifs
        · exact h3
        · exact Subgroup.inv_mem _ h3
      have h4 := h2 w
      rw [← h1] at h4
      exact h4
    · exact ⟨gens a 0, Subgroup.subset_closure ⟨0, rfl⟩, rfl⟩
  intro x _
  obtain ⟨y, hy, hxy⟩ := key x.2
  have : y = x := Subtype.ext hxy
  exact this ▸ hy

theorem recPres_iff {n : ℕ} (a : Fin n → G) (ha : Subgroup.closure (Set.range a) = ⊤) :
    RecursivelyPresented (E G) ↔
      REPred fun w : Word (n + 1) => ∀ g : G, eval (Fin.cons g a : Fin (n + 1) → G) w = 1 := by
  constructor
  · rintro ⟨k, b, hb, h⟩
    exact (re_change b hb (gens a) h).of_eq (eval_gens_one a)
  · intro h
    exact ⟨n + 1, gens a, gens_generate a ha, h.of_eq fun w => (eval_gens_one a w).symm⟩

/-- If `G` has solvable word problem, the non-trivial words of `E(G)` can be enumerated. -/
theorem compl_re {n : ℕ} (a : Fin n → G) (ha : Subgroup.closure (Set.range a) = ⊤)
    (h : ComputablePred fun w : Word n => eval a w = 1) :
    REPred fun w : Word (n + 1) => ¬ eval (gens a) w = 1 := by
  let l : Word n → List (Word n) := fun v => v :: List.ofFn fun i : Fin n => [(i, true)]
  have hl : Primrec l := Primrec.list_cons.comp Primrec.id (Primrec.const _)
  have hs : Computable fun q : Word (n + 1) × Word n => (sub (l q.2) q.1 : Word n) :=
    (sub_primrec.comp (hl.comp Primrec.snd) Primrec.fst).to_comp
  have hq : ComputablePred fun q : Word (n + 1) × Word n => ¬ eval a (sub (l q.2) q.1) = 1 := by
    obtain ⟨f, hf, hfe⟩ := ComputablePred.computable_iff.1 h.not
    refine ComputablePred.computable_iff.2 ⟨fun q => f (sub (l q.2) q.1), hf.comp hs, ?_⟩
    funext q
    exact congrFun hfe _
  have he : ∀ (v : Word n) (w : Word (n + 1)), eval a (sub (l v) w) =
      eval (Fin.cons (eval a v) a : Fin (n + 1) → G) w := fun v w => by
    refine eval_sub a _ _ (fun i => ?_) w
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [l]
    · simp [l, eval]
  refine (re_exists hq).of_eq fun w => ?_
  rw [eval_gens_one, not_forall]
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨eval a v, by rwa [← he]⟩
  · rintro ⟨g, hg⟩
    obtain ⟨v, rfl⟩ := exists_word a ha g
    exact ⟨v, by rwa [he]⟩

end EG

end EGWord

theorem OMA.solution : type_of% @OMA.S_mo_412219_c2.main := by
  intro G _
  refine ⟨fun n a ha => EGWord.recPres_iff a ha, ?_⟩
  rintro ⟨n, a, ha, h⟩
  constructor
  · rintro ⟨k, b, hb, hr⟩
    exact ⟨n + 1, EGWord.gens a, EGWord.gens_generate a ha,
      ComputablePred.computable_iff_re_compl_re'.2
        ⟨EGWord.re_change b hb _ hr, EGWord.compl_re a ha h⟩⟩
  · rintro ⟨k, b, hb, hr⟩
    exact ⟨k, b, hb, hr.to_re⟩
