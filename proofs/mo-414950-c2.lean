import OMAStatements.S_mo_414950_c2
import Mathlib

open CategoryTheory OMA.S_mo_414950_c2

section
variable {k : Type} [Field k] {A B : Type} [Ring A] [Algebra k A] [Ring B] [Algebra k B]

/-- The map from the free algebra on `n` generators that picks the elements `v`. -/
private noncomputable def pick {n : ℕ} (v : Fin n → A) : T k n →ₐ[k] A := FreeAlgebra.lift k v

private noncomputable abbrev g {n : ℕ} (i : Fin n) : T k n := FreeAlgebra.ι k i

private lemma pick_g {n : ℕ} (v : Fin n → A) (i : Fin n) : pick (k := k) v (g i) = v i :=
  FreeAlgebra.lift_ι_apply v i

private lemma hom_eq {n : ℕ} {x y : T k n →ₐ[k] A} (h : ∀ i, x (g i) = y (g i)) : x = y :=
  FreeAlgebra.hom_ext (funext h)

private lemma full (φ : ∀ n, (T k n →ₐ[k] A) → (T k n →ₐ[k] B))
    (nat : ∀ (m n : ℕ) (u : T k m →ₐ[k] T k n) (x : T k n →ₐ[k] A),
        φ m (x.comp u) = (φ n x).comp u) :
    ∃! f : A →ₐ[k] B, ∀ n x, φ n x = f.comp x := by
  let F : A → B := fun a => φ 1 (pick fun _ => a) (g 0)
  -- evaluating a natural family on any word of a free algebra is computed by `F`
  have key : ∀ (n : ℕ) (x : T k n →ₐ[k] A) (w : T k n), φ n x w = F (x w) := by
    intro n x w
    have h := nat 1 n (pick fun _ => w) x
    have e : x.comp (pick fun _ => w) = pick (k := k) fun _ : Fin 1 => x w :=
      hom_eq fun i => by simp [pick_g]
    rw [e] at h
    have := congrArg (fun t : T k 1 →ₐ[k] B => t (g 0)) h
    simp only [AlgHom.comp_apply, pick_g] at this
    exact this.symm
  have two : ∀ (a b : A) (w : T k 2), F (pick ![a, b] w) = φ 2 (pick ![a, b]) w :=
    fun a b w => (key 2 _ w).symm
  have p0 : ∀ a b : A, pick (k := k) ![a, b] (g 0) = a := fun a b => pick_g _ 0
  have p1 : ∀ a b : A, pick (k := k) ![a, b] (g 1) = b := fun a b => pick_g _ 1
  let f : A →ₐ[k] B :=
    { toFun := F
      map_one' := by simpa using (key 1 (pick fun _ => (0 : A)) 1).symm
      map_zero' := by simpa using (key 1 (pick fun _ => (0 : A)) 0).symm
      map_mul' := fun a b => by
        have h := two a b (g 0 * g 1)
        rw [map_mul, map_mul, p0, p1, ← two, ← two, p0, p1] at h
        exact h
      map_add' := fun a b => by
        have h := two a b (g 0 + g 1)
        rw [map_add, map_add, p0, p1, ← two, ← two, p0, p1] at h
        exact h
      commutes' := fun c => by
        simpa using (key 1 (pick fun _ => (0 : A)) (algebraMap k _ c)).symm }
  refine ⟨f, fun n x => AlgHom.ext fun w => key n x w, ?_⟩
  intro f' hf'
  ext a
  change f' a = φ 1 (pick fun _ => a) (g 0)
  rw [hf' 1, AlgHom.comp_apply, pick_g]
end

theorem OMA.solution : type_of% @OMA.S_mo_414950_c2.main := by
  intro k _
  refine ⟨?_, ?_, ?_⟩
  · intro A _ _ m n x y
    have c : ∀ {p q : ℕ} (e : Fin p → Fin q) (z : T k q →ₐ[k] A) (i : Fin p),
        z.comp (onGens k e) (g i) = z (g (e i)) := by
      intro p q e z i
      rw [AlgHom.comp_apply, onGens]
      exact congrArg z (FreeAlgebra.lift_ι_apply _ i)
    refine ⟨pick (Fin.append (fun i => x (g i)) fun i => y (g i)),
      ⟨hom_eq fun i => ?_, hom_eq fun i => ?_⟩, ?_⟩
    · rw [c, pick_g, Fin.append_left]
    · rw [c, pick_g, Fin.append_right]
    · rintro z ⟨rfl, rfl⟩
      refine hom_eq fun i => ?_
      rw [pick_g]
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [Fin.append_left, c]
      · rw [Fin.append_right, c]
  · intro A B _ _ _ _ φ nat
    exact full φ nat
  · intro S S' φ nat snat
    choose f hf uf using fun d => full (φ d) (nat d)
    refine ⟨{ app := fun d => AlgCat.ofHom (f d), naturality := ?_ }, fun d n x => hf d n x, ?_⟩
    · intro d e θ
      ext a
      have h := snat d e θ 1 (pick fun _ => a)
      rw [hf, hf] at h
      have := congrArg (fun t : T k 1 →ₐ[k] S'.obj e => t (g 0)) h
      simpa [pick_g] using this
    · intro η hη
      ext d : 2
      exact uf d _ (hη d)
