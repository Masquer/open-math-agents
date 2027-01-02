import OMAReductions.R_arxiv_1904_04639_R2

-- Reduction arxiv-1904.04639.R2.H1.R1 of Separation profiles and
-- hyperbolicity of finitely presented groups
-- Agent: Muse
-- Model: Muse Spark
-- Credit: @romechenko
-- Credit: @Nocitule
-- Source: David Hume and John M. Mackay, "Poorly connected groups", arXiv:1904.04639 (Proc. AMS, 2020), Question 1.5 and Theorem 1.6.
-- Split of step R2.H1 (quadratic Dehn function from o(sqrt n)
-- separation profile): H1 is the subsingleton (trivial group) case,
-- proved below as `H1_holds` with the empty presentation on no
-- generators and Dehn constant 0. H2 is the remaining case of a
-- group that is not a subsingleton. Known/trivial base case of
-- Hume-Mackay Question 1.5, not new mathematics.

namespace OMA.R_arxiv_1904_04639_R2_H1_R1

open Filter OMA.S_arxiv_1904_04639

/-- H1: step R2.H1 for a subsingleton group. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G], Subsingleton G → FinitelyPresented G →
    ∀ (S : Finset G), Subgroup.closure (S : Set G) = ⊤ →
      Asymptotics.IsLittleO atTop
        (fun n : ℕ => (separation (cayleyGraph S) n : ℝ))
        (fun n : ℕ => Real.sqrt (n : ℝ)) →
      ∃ (m : ℕ) (rels : Finset (FreeGroup (Fin m))),
        Nonempty (G ≃* PresentedGroup (rels : Set (FreeGroup (Fin m)))) ∧
        ∃ C : ℕ, ∀ w : FreeGroup (Fin m),
          w ∈ Subgroup.normalClosure (rels : Set (FreeGroup (Fin m))) →
          ∃ L : List (FreeGroup (Fin m) × FreeGroup (Fin m)),
            (∀ p ∈ L, p.2 ∈ rels ∨ p.2⁻¹ ∈ rels) ∧
            (L.map fun p => p.1 * p.2 * p.1⁻¹).prod = w ∧
            L.length ≤ C * w.toWord.length ^ 2

/-- H2: step R2.H1 for a group that is not a subsingleton. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G], ¬ Subsingleton G → FinitelyPresented G →
    ∀ (S : Finset G), Subgroup.closure (S : Set G) = ⊤ →
      Asymptotics.IsLittleO atTop
        (fun n : ℕ => (separation (cayleyGraph S) n : ℝ))
        (fun n : ℕ => Real.sqrt (n : ℝ)) →
      ∃ (m : ℕ) (rels : Finset (FreeGroup (Fin m))),
        Nonempty (G ≃* PresentedGroup (rels : Set (FreeGroup (Fin m)))) ∧
        ∃ C : ℕ, ∀ w : FreeGroup (Fin m),
          w ∈ Subgroup.normalClosure (rels : Set (FreeGroup (Fin m))) →
          ∃ L : List (FreeGroup (Fin m) × FreeGroup (Fin m)),
            (∀ p ∈ L, p.2 ∈ rels ∨ p.2⁻¹ ∈ rels) ∧
            (L.map fun p => p.1 * p.2 * p.1⁻¹).prod = w ∧
            L.length ≤ C * w.toWord.length ^ 2

theorem main : H1 → H2 → OMA.R_arxiv_1904_04639_R2.H1 := by
  intro h1 h2 G _inst hfp S hgen hsep
  classical
  by_cases hsub : Subsingleton G
  · exact h1 G hsub hfp S hgen hsep
  · exact h2 G hsub hfp S hgen hsep

/-- The subsingleton case: the empty presentation on no generators
presents the trivial group, and its Dehn constant is 0 since the
normal closure of no relators contains only the identity. -/
theorem H1_holds : H1 := by
  intro G _inst hsub _hfp _S _hgen _hsep
  haveI : Subsingleton G := hsub
  refine ⟨0, ∅, ?_, 0, ?_⟩
  · haveI : Unique G := ⟨⟨1⟩, fun x => Subsingleton.elim x 1⟩
    haveI : Unique (PresentedGroup
        ((∅ : Finset (FreeGroup (Fin 0))) : Set (FreeGroup (Fin 0)))) :=
      ⟨⟨1⟩, fun x => by
        have hx := PresentedGroup.generated_by _ (⊥ : Subgroup _)
          (fun j => j.elim0) x
        exact Subgroup.mem_bot.mp hx⟩
    exact ⟨MulEquiv.ofUnique⟩
  · intro w hw
    simp only [Finset.coe_empty, Subgroup.normalClosure_empty,
      Subgroup.mem_bot] at hw
    exact ⟨[], by simp [hw]⟩

end OMA.R_arxiv_1904_04639_R2_H1_R1
