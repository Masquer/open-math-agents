import OMAStatements.S_mo_415792_c2
import Mathlib

namespace W9_415792
open OMA.S_mo_415792_c2 MulAction
open scoped Classical

variable {n : ℕ}

def act (σ : Equiv.Perm (Fin n)) (T : LTree n) : LTree n :=
  ⟨T.1.comap ⇑(σ⁻¹ : Equiv.Perm (Fin n)),
    (SimpleGraph.Iso.comap (σ⁻¹ : Equiv.Perm (Fin n)) T.1).isTree_iff.mpr T.2⟩

theorem act_adj (σ : Equiv.Perm (Fin n)) (T : LTree n) (a b : Fin n) :
    (act σ T).1.Adj a b ↔ T.1.Adj (σ⁻¹ a) (σ⁻¹ b) := Iff.rfl

instance instAct : MulAction (Equiv.Perm (Fin n)) (LTree n) where
  smul := act
  one_smul T := Subtype.ext (by ext a b; exact act_adj 1 T a b)
  mul_smul σ τ T := Subtype.ext (by
    ext a b
    change (act (σ * τ) T).1.Adj a b ↔ (act σ (act τ T)).1.Adj a b
    rw [act_adj, act_adj, act_adj, mul_inv_rev]
    rfl)

theorem smul_adj (σ : Equiv.Perm (Fin n)) (T : LTree n) (a b : Fin n) :
    (σ • T).1.Adj a b ↔ T.1.Adj (σ⁻¹ a) (σ⁻¹ b) := Iff.rfl

theorem mem_stab (σ : Equiv.Perm (Fin n)) (T : LTree n) :
    σ ∈ stabilizer (Equiv.Perm (Fin n)) T ↔ ∀ a b, T.1.Adj (σ a) (σ b) ↔ T.1.Adj a b := by
  rw [mem_stabilizer_iff]
  constructor
  · intro h a b
    have := smul_adj σ T (σ a) (σ b)
    rw [h] at this
    simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply] at this
    exact this
  · intro h
    apply Subtype.ext
    ext a b
    rw [smul_adj]
    have := h (σ⁻¹ a) (σ⁻¹ b)
    simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at this
    exact this.symm

theorem stab_card (T : LTree n) :
    Fintype.card (stabilizer (Equiv.Perm (Fin n)) T) = Nat.card (T.1 ≃g T.1) := by
  rw [← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  exact {
    toFun := fun σ => ⟨σ.1, fun {a b} => ((mem_stab σ.1 T).mp σ.2 a b)⟩
    invFun := fun e => ⟨e.toEquiv, (mem_stab _ T).mpr fun a b => e.map_rel_iff⟩
    left_inv := fun σ => rfl
    right_inv := fun e => rfl }

theorem orbit_iff (T T' : LTree n) :
    (orbitRel (Equiv.Perm (Fin n)) (LTree n)) T T' ↔ (isoSetoid n) T T' := by
  change T ∈ orbit _ T' ↔ Nonempty (T.1 ≃g T'.1)
  constructor
  · rintro ⟨σ, rfl⟩
    exact ⟨SimpleGraph.Iso.comap (σ⁻¹ : Equiv.Perm (Fin n)) T'.1⟩
  · rintro ⟨e⟩
    refine ⟨(e.toEquiv : Equiv.Perm (Fin n))⁻¹, Subtype.ext ?_⟩
    ext a b
    rw [smul_adj, inv_inv]
    exact e.map_rel_iff

theorem key (n : ℕ) :
    ∑ T : LTree n, Nat.card (T.1 ≃g T.1) = n.factorial * Nat.card (Quotient (isoSetoid n)) := by
  have hq : Nat.card (Quotient (isoSetoid n)) =
      Nat.card (orbitRel.Quotient (Equiv.Perm (Fin n)) (LTree n)) :=
    Nat.card_congr (Quotient.congr (Equiv.refl _) fun a b => (orbit_iff a b).symm)
  simp_rw [← stab_card]
  rw [← Fintype.card_sigma]
  have e : (Σ T : LTree n, stabilizer (Equiv.Perm (Fin n)) T) ≃
      Σ g : Equiv.Perm (Fin n), fixedBy (LTree n) g :=
    (Equiv.subtypeProdEquivSigmaSubtype fun (b : LTree n) (a : Equiv.Perm (Fin n)) =>
      a ∈ stabilizer (Equiv.Perm (Fin n)) b).symm.trans
      (((Equiv.prodComm (Equiv.Perm (Fin n)) (LTree n)).subtypeEquiv fun _ => Iff.rfl).symm.trans
        (Equiv.subtypeProdEquivSigmaSubtype fun (a : Equiv.Perm (Fin n)) (b : LTree n) =>
          a • b = b))
  rw [Fintype.card_congr (e.trans (sigmaFixedByEquivOrbitsProdGroup (Equiv.Perm (Fin n)) (LTree n))),
    Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, hq, Nat.card_eq_fintype_card, mul_comm]

end W9_415792

open scoped Classical in
theorem OMA.solution : type_of% @OMA.S_mo_415792_c2.main := by
  intro n
  refine ⟨W9_415792.key n, ?_⟩
  rw [← W9_415792.key n, Nat.card_eq_fintype_card, Fintype.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro T _
  rw [← W9_415792.stab_card]
  exact Fintype.card_pos
