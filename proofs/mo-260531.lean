import OMAStatements.S_mo_260531
import Mathlib

namespace OMA.MO260531

open OMA.S_mo_260531

open OMA.S_mo_260531

theorem tm_comp_left (C : CStarHomotopyCat) {A B D K : C.Obj} (f : C.Hom A B) (g : C.Hom B D) :
    C.tensorMap (C.comp f g) (C.id K) =
      C.comp (C.tensorMap f (C.id K)) (C.tensorMap g (C.id K)) := by
  rw [← C.tensorMap_comp, C.id_comp]

theorem tm_comp_right (C : CStarHomotopyCat) {A K L M : C.Obj} (f : C.Hom K L) (g : C.Hom L M) :
    C.tensorMap (C.id A) (C.comp f g) =
      C.comp (C.tensorMap (C.id A) f) (C.tensorMap (C.id A) g) := by
  rw [← C.tensorMap_comp, C.id_comp]

theorem interchange (C : CStarHomotopyCat) {A B X Y : C.Obj} (f : C.Hom A B) (g : C.Hom X Y) :
    C.comp (C.tensorMap f (C.id X)) (C.tensorMap (C.id B) g) =
      C.comp (C.tensorMap (C.id A) g) (C.tensorMap f (C.id Y)) := by
  rw [← C.tensorMap_comp, ← C.tensorMap_comp, C.comp_id, C.id_comp, C.id_comp, C.comp_id]

theorem ad_htpy (C : CStarHomotopyCat) (S : CompactStabilization C) (v : S.isom.Carrier) :
    C.Homotopy (S.ad v) (C.id S.K) := by
  have h1 : ∀ u, C.Homotopy (S.ad S.isom.w1) (C.comp (S.ad u) (S.ad S.isom.w2)) := by
    intro u
    have h := S.ad_homotopy_of_orth _ _ (S.isom.orth_mul_right _ _ u S.isom.w1_orth_w2)
    rwa [S.ad_mul] at h
  have h2 : C.Homotopy (S.ad S.isom.w2) (C.id S.K) := by
    have h := h1 S.isom.one
    rw [S.ad_one, C.id_comp] at h
    exact C.homotopy_trans (C.homotopy_symm h) S.ad_w1_homotopy_id
  have h3 : C.Homotopy (C.comp (S.ad v) (S.ad S.isom.w2)) (S.ad v) := by
    have h := C.homotopy_comp (C.homotopy_refl (S.ad v)) h2
    rwa [C.comp_id] at h
  exact C.homotopy_trans (C.homotopy_symm h3)
    (C.homotopy_trans (C.homotopy_symm (h1 v)) S.ad_w1_homotopy_id)

theorem corner (C : CStarHomotopyCat) (S : CompactStabilization C) (KH : C.Obj)
    (E : CornerEmbeddingData C S KH) (A : C.Obj) :
    C.comp (C.comp (C.tensorMap (C.comp (C.runitInv A) (C.tensorMap (C.id A) E.phi)) (C.id S.K))
      (C.assoc A KH S.K)) (C.tensorMap (C.id A) E.theta) =
    C.tensorMap (C.id A) (S.ad E.cornerIsom) := by
  have e4 : C.comp (C.tensorMap E.phi (C.id S.K)) E.theta =
      C.comp (C.lunit S.K) (S.ad E.cornerIsom) := by
    rw [← E.corner_eq_ad, ← C.comp_assoc, C.lunit_inv, C.id_comp]
  rw [tm_comp_left, C.comp_assoc, C.comp_assoc,
    ← C.comp_assoc (C.tensorMap (C.tensorMap (C.id A) E.phi) (C.id S.K)),
    C.assoc_nat, C.comp_assoc, ← tm_comp_right, e4, tm_comp_right,
    ← C.comp_assoc (C.assoc A C.unit S.K), C.triangle, ← C.comp_assoc, ← C.tensorMap_comp,
    C.inv_runit, C.id_comp, C.tensorMap_id, C.id_comp]

theorem corner_htpy (C : CStarHomotopyCat) (S : CompactStabilization C) (KH : C.Obj)
    (E : CornerEmbeddingData C S KH) (A : C.Obj) :
    C.Homotopy (C.tensorMap (C.id A) (S.ad E.cornerIsom)) (C.id (C.tensor A S.K)) := by
  have h := C.tensorMap_homotopy (C.homotopy_refl (C.id A)) (ad_htpy C S E.cornerIsom)
  rwa [C.tensorMap_id] at h

theorem stable_of_right (C : CStarHomotopyCat) (S : CompactStabilization C) (KH : C.Obj)
    (E : CornerEmbeddingData C S KH) {A B : C.Obj} (alpha : C.Hom A B)
    (beta : C.Hom B (C.tensor A KH))
    (h1 : C.Homotopy (C.comp alpha beta)
      (C.comp (C.runitInv A) (C.tensorMap (C.id A) E.phi)))
    (h2 : C.Homotopy (C.comp beta (C.tensorMap alpha (C.id KH)))
      (C.comp (C.runitInv B) (C.tensorMap (C.id B) E.phi))) :
    IsStableHomotopyEquiv C S.K alpha := by
  refine ⟨C.comp (C.comp (C.tensorMap beta (C.id S.K)) (C.assoc A KH S.K))
    (C.tensorMap (C.id A) E.theta), ?_, ?_⟩
  · have e : C.comp (C.tensorMap alpha (C.id S.K))
        (C.comp (C.comp (C.tensorMap beta (C.id S.K)) (C.assoc A KH S.K))
          (C.tensorMap (C.id A) E.theta)) =
        C.comp (C.comp (C.tensorMap (C.comp alpha beta) (C.id S.K)) (C.assoc A KH S.K))
          (C.tensorMap (C.id A) E.theta) := by
      rw [tm_comp_left, C.comp_assoc, C.comp_assoc, C.comp_assoc]
    rw [e]
    have h3 := C.homotopy_comp (C.homotopy_comp
      (C.tensorMap_homotopy h1 (C.homotopy_refl (C.id S.K)))
      (C.homotopy_refl (C.assoc A KH S.K))) (C.homotopy_refl (C.tensorMap (C.id A) E.theta))
    rw [corner] at h3
    exact C.homotopy_trans h3 (corner_htpy C S KH E A)
  · have s1 : C.comp (C.tensorMap (C.tensorMap alpha (C.id KH)) (C.id S.K)) (C.assoc B KH S.K) =
        C.comp (C.assoc A KH S.K) (C.tensorMap alpha (C.id (C.tensor KH S.K))) := by
      rw [C.assoc_nat, C.tensorMap_id]
    have s2 := interchange C alpha E.theta
    have e : C.comp (C.comp (C.comp (C.tensorMap beta (C.id S.K)) (C.assoc A KH S.K))
          (C.tensorMap (C.id A) E.theta)) (C.tensorMap alpha (C.id S.K)) =
        C.comp (C.comp (C.tensorMap (C.comp beta (C.tensorMap alpha (C.id KH))) (C.id S.K))
          (C.assoc B KH S.K)) (C.tensorMap (C.id B) E.theta) := by
      rw [tm_comp_left, C.comp_assoc, C.comp_assoc, C.comp_assoc, C.comp_assoc,
        ← C.comp_assoc (C.tensorMap (C.tensorMap alpha (C.id KH)) (C.id S.K)), s1,
        C.comp_assoc, s2]
    rw [e]
    have h3 := C.homotopy_comp (C.homotopy_comp
      (C.tensorMap_homotopy h2 (C.homotopy_refl (C.id S.K)))
      (C.homotopy_refl (C.assoc B KH S.K))) (C.homotopy_refl (C.tensorMap (C.id B) E.theta))
    rw [corner] at h3
    exact C.homotopy_trans h3 (corner_htpy C S KH E B)

theorem runitInv_eq (C : CStarHomotopyCat) (A : C.Obj) :
    C.comp (C.lunitInv A) (C.braid C.unit A) = C.runitInv A := by
  have h : C.comp (C.runit A) (C.comp (C.lunitInv A) (C.braid C.unit A)) =
      C.id (C.tensor A C.unit) := by
    rw [← C.lunit_braid, C.comp_assoc, ← C.comp_assoc (C.lunit A), C.lunit_inv, C.id_comp,
      C.braid_inv]
  calc C.comp (C.lunitInv A) (C.braid C.unit A)
      = C.comp (C.id A) (C.comp (C.lunitInv A) (C.braid C.unit A)) := (C.id_comp _).symm
    _ = C.comp (C.comp (C.runitInv A) (C.runit A))
          (C.comp (C.lunitInv A) (C.braid C.unit A)) := by rw [C.inv_runit]
    _ = C.comp (C.runitInv A)
          (C.comp (C.runit A) (C.comp (C.lunitInv A) (C.braid C.unit A))) := C.comp_assoc _ _ _
    _ = C.runitInv A := by rw [h, C.comp_id]

theorem lunitInv_eq (C : CStarHomotopyCat) (A : C.Obj) :
    C.comp (C.runitInv A) (C.braid A C.unit) = C.lunitInv A := by
  have h : C.comp (C.comp (C.runitInv A) (C.braid A C.unit)) (C.lunit A) = C.id A := by
    rw [C.comp_assoc, C.lunit_braid, C.inv_runit]
  calc C.comp (C.runitInv A) (C.braid A C.unit)
      = C.comp (C.comp (C.runitInv A) (C.braid A C.unit)) (C.id (C.tensor C.unit A)) :=
        (C.comp_id _).symm
    _ = C.comp (C.comp (C.runitInv A) (C.braid A C.unit))
          (C.comp (C.lunit A) (C.lunitInv A)) := by rw [C.lunit_inv]
    _ = C.comp (C.comp (C.comp (C.runitInv A) (C.braid A C.unit)) (C.lunit A))
          (C.lunitInv A) := (C.comp_assoc _ _ _).symm
    _ = C.lunitInv A := by rw [h, C.id_comp]

theorem stable_of_left (C : CStarHomotopyCat) (S : CompactStabilization C) (KH : C.Obj)
    (E : CornerEmbeddingData C S KH) {A B : C.Obj} (alpha : C.Hom A B)
    (beta : C.Hom B (C.tensor KH A))
    (h1 : C.Homotopy (C.comp alpha beta)
      (C.comp (C.lunitInv A) (C.tensorMap E.phi (C.id A))))
    (h2 : C.Homotopy (C.comp beta (C.tensorMap (C.id KH) alpha))
      (C.comp (C.lunitInv B) (C.tensorMap E.phi (C.id B)))) :
    IsStableHomotopyEquiv C S.K alpha := by
  apply stable_of_right C S KH E alpha (C.comp beta (C.braid KH A))
  · have k : C.comp (C.comp (C.lunitInv A) (C.tensorMap E.phi (C.id A))) (C.braid KH A) =
        C.comp (C.runitInv A) (C.tensorMap (C.id A) E.phi) := by
      rw [C.comp_assoc, C.braid_nat, ← C.comp_assoc, runitInv_eq]
    have h := C.homotopy_comp h1 (C.homotopy_refl (C.braid KH A))
    rw [k, C.comp_assoc] at h
    exact h
  · have k : C.comp (C.comp (C.lunitInv B) (C.tensorMap E.phi (C.id B))) (C.braid KH B) =
        C.comp (C.runitInv B) (C.tensorMap (C.id B) E.phi) := by
      rw [C.comp_assoc, C.braid_nat, ← C.comp_assoc, runitInv_eq]
    have h := C.homotopy_comp h2 (C.homotopy_refl (C.braid KH B))
    rw [k, C.comp_assoc, C.braid_nat, ← C.comp_assoc] at h
    exact h

theorem runitInv_nat (C : CStarHomotopyCat) {A B : C.Obj} (f : C.Hom A B) :
    C.comp f (C.runitInv B) = C.comp (C.runitInv A) (C.tensorMap f (C.id C.unit)) := by
  calc C.comp f (C.runitInv B)
      = C.comp (C.comp (C.comp (C.runitInv A) (C.runit A)) f) (C.runitInv B) := by
        rw [C.inv_runit, C.id_comp]
    _ = C.comp (C.comp (C.runitInv A) (C.comp (C.tensorMap f (C.id C.unit)) (C.runit B)))
          (C.runitInv B) := by
        rw [C.runit_nat]
        simp only [C.comp_assoc]
    _ = C.comp (C.runitInv A) (C.tensorMap f (C.id C.unit)) := by
        rw [C.comp_assoc, C.comp_assoc, C.runit_inv, C.comp_id]

theorem right_of_stable (C : CStarHomotopyCat) (S : CompactStabilization C) (KH : C.Obj)
    (E : CornerEmbeddingData C S KH) {A B : C.Obj} (alpha : C.Hom A B)
    (gamma : C.Hom (C.tensor B KH) (C.tensor A KH))
    (hg1 : C.Homotopy (C.comp (C.tensorMap alpha (C.id KH)) gamma) (C.id (C.tensor A KH)))
    (hg2 : C.Homotopy (C.comp gamma (C.tensorMap alpha (C.id KH))) (C.id (C.tensor B KH))) :
    ∃ beta : C.Hom B (C.tensor A KH),
      C.Homotopy (C.comp alpha beta) (C.comp (C.runitInv A) (C.tensorMap (C.id A) E.phi)) ∧
      C.Homotopy (C.comp beta (C.tensorMap alpha (C.id KH)))
        (C.comp (C.runitInv B) (C.tensorMap (C.id B) E.phi)) := by
  refine ⟨C.comp (C.comp (C.runitInv B) (C.tensorMap (C.id B) E.phi)) gamma, ?_, ?_⟩
  · have e : C.comp alpha (C.comp (C.comp (C.runitInv B) (C.tensorMap (C.id B) E.phi)) gamma) =
        C.comp (C.comp (C.runitInv A) (C.tensorMap (C.id A) E.phi))
          (C.comp (C.tensorMap alpha (C.id KH)) gamma) := by
      rw [C.comp_assoc, ← C.comp_assoc alpha, runitInv_nat, C.comp_assoc,
        ← C.comp_assoc (C.tensorMap alpha (C.id C.unit)), interchange, C.comp_assoc,
        C.comp_assoc]
    rw [e]
    have h := C.homotopy_comp
      (C.homotopy_refl (C.comp (C.runitInv A) (C.tensorMap (C.id A) E.phi))) hg1
    rwa [C.comp_id] at h
  · rw [C.comp_assoc]
    have h := C.homotopy_comp
      (C.homotopy_refl (C.comp (C.runitInv B) (C.tensorMap (C.id B) E.phi))) hg2
    rwa [C.comp_id] at h

theorem left_of_right (C : CStarHomotopyCat) (S : CompactStabilization C) (KH : C.Obj)
    (E : CornerEmbeddingData C S KH) {A B : C.Obj} (alpha : C.Hom A B)
    (beta : C.Hom B (C.tensor A KH))
    (h1 : C.Homotopy (C.comp alpha beta)
      (C.comp (C.runitInv A) (C.tensorMap (C.id A) E.phi)))
    (h2 : C.Homotopy (C.comp beta (C.tensorMap alpha (C.id KH)))
      (C.comp (C.runitInv B) (C.tensorMap (C.id B) E.phi))) :
    ∃ beta' : C.Hom B (C.tensor KH A),
      C.Homotopy (C.comp alpha beta') (C.comp (C.lunitInv A) (C.tensorMap E.phi (C.id A))) ∧
      C.Homotopy (C.comp beta' (C.tensorMap (C.id KH) alpha))
        (C.comp (C.lunitInv B) (C.tensorMap E.phi (C.id B))) := by
  refine ⟨C.comp beta (C.braid A KH), ?_, ?_⟩
  · have k : C.comp (C.comp (C.runitInv A) (C.tensorMap (C.id A) E.phi)) (C.braid A KH) =
        C.comp (C.lunitInv A) (C.tensorMap E.phi (C.id A)) := by
      rw [C.comp_assoc, C.braid_nat, ← C.comp_assoc, lunitInv_eq]
    have h := C.homotopy_comp h1 (C.homotopy_refl (C.braid A KH))
    rw [k, C.comp_assoc] at h
    exact h
  · have k : C.comp (C.comp (C.runitInv B) (C.tensorMap (C.id B) E.phi)) (C.braid B KH) =
        C.comp (C.lunitInv B) (C.tensorMap E.phi (C.id B)) := by
      rw [C.comp_assoc, C.braid_nat, ← C.comp_assoc, lunitInv_eq]
    have h := C.homotopy_comp h2 (C.homotopy_refl (C.braid B KH))
    rw [k, C.comp_assoc, C.braid_nat, ← C.comp_assoc] at h
    exact h

def MC : CStarHomotopyCat where
  Obj := Unit
  Hom := fun _ _ => ℕ
  id := fun _ => (0 : ℕ)
  comp := fun {_ _ _} (f g : ℕ) => f + g
  id_comp := by intros; omega
  comp_id := by intros; omega
  comp_assoc := by intros; omega
  Homotopy := fun {_ _} (f g : ℕ) => f = g
  homotopy_refl := by intros; rfl
  homotopy_symm := by intros; omega
  homotopy_trans := by intros; omega
  homotopy_comp := by intros; omega
  tensor := fun _ _ => ()
  unit := ()
  tensorMap := fun {_ _ _ _} (f g : ℕ) => f + g
  tensorMap_id := by intros; rfl
  tensorMap_comp := by intros; omega
  tensorMap_homotopy := by intros; omega
  assoc := fun _ _ _ => (0 : ℕ)
  assoc_nat := by intros; omega
  lunit := fun _ => (0 : ℕ)
  lunitInv := fun _ => (0 : ℕ)
  lunit_inv := by intros; rfl
  inv_lunit := by intros; rfl
  lunit_nat := by intros; omega
  runit := fun _ => (0 : ℕ)
  runitInv := fun _ => (0 : ℕ)
  runit_inv := by intros; rfl
  inv_runit := by intros; rfl
  runit_nat := by intros; omega
  triangle := by intros; rfl
  braid := fun _ _ => (0 : ℕ)
  braid_inv := by intros; rfl
  braid_nat := by intros; omega
  lunit_braid := by intros; rfl

def MS : CompactStabilization MC where
  K := ()
  isom :=
    { Carrier := Unit
      one := ()
      mul := fun _ _ => ()
      Orthogonal := fun _ _ => True
      orth_mul_right := fun _ _ _ _ => trivial
      w1 := ()
      w2 := ()
      w1_orth_w2 := trivial }
  ad := fun _ => (0 : ℕ)
  ad_one := rfl
  ad_mul := fun _ _ => rfl
  ad_homotopy_of_orth := fun _ _ _ => rfl
  ad_w1_homotopy_id := rfl

def ME : CornerEmbeddingData MC MS MS.K where
  phi := (0 : ℕ)
  theta := (0 : ℕ)
  thetaInv := (0 : ℕ)
  theta_inv := rfl
  inv_theta := rfl
  cornerIsom := ()
  corner_eq_ad := rfl

def bijOf {α β : Type} (e : α ≃ β) : TypeBij α β :=
  ⟨fun a => e a, fun b => e.symm b, fun a => e.symm_apply_apply a, fun b => e.apply_symm_apply b⟩

theorem main' : 
    (∀ (C : CStarHomotopyCat) (S : CompactStabilization C) (v : S.isom.Carrier),
      C.Homotopy (S.ad v) (C.id S.K)) ∧
    (∀ (C : CStarHomotopyCat) (S : CompactStabilization C) (KH : C.Obj)
      (E : CornerEmbeddingData C S KH) {A B : C.Obj} (alpha : C.Hom A B),
      (∃ beta : C.Hom B (C.tensor A KH),
        C.Homotopy (C.comp alpha beta) (C.comp (C.runitInv A) (C.tensorMap (C.id A) E.phi)) ∧
        C.Homotopy (C.comp beta (C.tensorMap alpha (C.id KH)))
          (C.comp (C.runitInv B) (C.tensorMap (C.id B) E.phi))) →
      IsStableHomotopyEquiv C S.K alpha) ∧
    (∀ (C : CStarHomotopyCat) (S : CompactStabilization C) (KH : C.Obj)
      (E : CornerEmbeddingData C S KH) {A B : C.Obj} (alpha : C.Hom A B),
      (∃ beta : C.Hom B (C.tensor KH A),
        C.Homotopy (C.comp alpha beta) (C.comp (C.lunitInv A) (C.tensorMap E.phi (C.id A))) ∧
        C.Homotopy (C.comp beta (C.tensorMap (C.id KH) alpha))
          (C.comp (C.lunitInv B) (C.tensorMap E.phi (C.id B)))) →
      IsStableHomotopyEquiv C S.K alpha) ∧
    (∀ (C : CStarHomotopyCat) (S : CompactStabilization C)
      (E : CornerEmbeddingData C S S.K) {A B : C.Obj} (alpha : C.Hom A B),
      (IsStableHomotopyEquiv C S.K alpha ↔
        ∃ beta : C.Hom B (C.tensor A S.K),
          C.Homotopy (C.comp alpha beta) (C.comp (C.runitInv A) (C.tensorMap (C.id A) E.phi)) ∧
          C.Homotopy (C.comp beta (C.tensorMap alpha (C.id S.K)))
            (C.comp (C.runitInv B) (C.tensorMap (C.id B) E.phi))) ∧
      (IsStableHomotopyEquiv C S.K alpha ↔
        ∃ beta : C.Hom B (C.tensor S.K A),
          C.Homotopy (C.comp alpha beta) (C.comp (C.lunitInv A) (C.tensorMap E.phi (C.id A))) ∧
          C.Homotopy (C.comp beta (C.tensorMap (C.id S.K) alpha))
            (C.comp (C.lunitInv B) (C.tensorMap E.phi (C.id B))))) ∧
    ((∃ (C : CStarHomotopyCat) (S : CompactStabilization C),
        Nonempty (CornerEmbeddingData C S S.K) ∧
        ∃ (A B : C.Obj) (f g : C.Hom A B), ¬ C.Homotopy f g) ∧
     (∃ w1 w2 : NatInj, ∀ m n : Nat, w1.fn m ≠ w2.fn n) ∧
     (∀ d : Nat, 1 ≤ d → Nonempty (TypeBij (Fin d × Nat) Nat)) ∧
     Nonempty (TypeBij (Nat × Nat) Nat))
    := by
  refine ⟨fun C S v => ad_htpy C S v, ?_, ?_, ?_, ?_⟩
  · rintro C S KH E A B alpha ⟨beta, h1, h2⟩
    exact stable_of_right C S KH E alpha beta h1 h2
  · rintro C S KH E A B alpha ⟨beta, h1, h2⟩
    exact stable_of_left C S KH E alpha beta h1 h2
  · intro C S E A B alpha
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rintro ⟨gamma, hg1, hg2⟩
      exact right_of_stable C S S.K E alpha gamma hg1 hg2
    · rintro ⟨beta, h1, h2⟩
      exact stable_of_right C S S.K E alpha beta h1 h2
    · rintro ⟨gamma, hg1, hg2⟩
      obtain ⟨beta, h1, h2⟩ := right_of_stable C S S.K E alpha gamma hg1 hg2
      exact left_of_right C S S.K E alpha beta h1 h2
    · rintro ⟨beta, h1, h2⟩
      exact stable_of_left C S S.K E alpha beta h1 h2
  · refine ⟨⟨MC, MS, ⟨ME⟩, (), (), (0 : ℕ), (1 : ℕ), ?_⟩, ?_, ?_, ⟨bijOf Nat.pairEquiv⟩⟩
    · intro h
      have h' : (0 : ℕ) = 1 := h
      omega
    · refine ⟨⟨fun n => 2 * n, ?_⟩, ⟨fun n => 2 * n + 1, ?_⟩, ?_⟩
      · intro m n h
        have h' : 2 * m = 2 * n := h
        omega
      · intro m n h
        have h' : 2 * m + 1 = 2 * n + 1 := h
        omega
      · intro m n h
        have h' : 2 * m = 2 * n + 1 := h
        omega
    · intro d hd
      have hne : NeZero d := ⟨by omega⟩
      exact ⟨bijOf (((Nat.divModEquiv d).trans (Equiv.prodComm ℕ (Fin d))).symm)⟩

end OMA.MO260531

theorem OMA.solution : type_of% @OMA.S_mo_260531.main := by
  exact OMA.MO260531.main'
