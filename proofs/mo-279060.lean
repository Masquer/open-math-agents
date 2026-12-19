import OMAStatements.S_mo_279060
import Mathlib

namespace OMA.MO279060

open OMA.S_mo_279060

open OMA.S_mo_279060

open OMA.S_mo_279060
theorem main' : 
    (∀ (M N : SetModel) (E : EndExtension M N) (φ : Sigma1Formula),
      Functional N φ → ∀ x y : M.Dom, Graph M φ x y →
      ∀ z : N.Dom, Graph N φ (E.emb x) z ↔ z = E.emb y) ∧
    (∀ φ ψ : Sigma1Formula, ∃ χ : Sigma1Formula, ∀ M : SetModel,
      (∀ x y : M.Dom, Graph M χ x y ↔ ∃ z : M.Dom, Graph M φ x z ∧ Graph M ψ z y) ∧
      (Functional M φ → Functional M ψ → Functional M χ))
    := by
  have hD : ∀ (M N : SetModel) (E : EndExtension M N) (φ : Delta0Formula) (env : Nat → M.Dom), evalDelta0 M env φ ↔ evalDelta0 N (fun n => E.emb (env n)) φ := by
    intro M N E φ
    have hcons : ∀ (z : M.Dom) (env : Nat → M.Dom), (fun n => E.emb (consEnv z env n)) = consEnv (E.emb z) (fun n => E.emb (env n)) := by
      intro z env
      funext n
      cases n <;> rfl
    induction φ with
    | eq _ _ =>
      intro env
      exact ⟨fun h => congrArg E.emb h, fun h => E.inj _ _ h⟩
    | mem _ _ =>
      intro env
      exact E.pres_mem _ _
    | not _ ih =>
      intro env
      exact not_congr (ih env)
    | and _ _ ih1 ih2 =>
      intro env
      exact and_congr (ih1 env) (ih2 env)
    | or _ _ ih1 ih2 =>
      intro env
      exact or_congr (ih1 env) (ih2 env)
    | bExists _ φ ih =>
      intro env
      constructor
      · rintro ⟨z, hz, hφ⟩
        exact ⟨E.emb z, (E.pres_mem _ _).mp hz, (congrArg (fun e => evalDelta0 N e φ) (hcons z env)).mp ((ih _).mp hφ)⟩
      · rintro ⟨z, hz, hφ⟩
        obtain ⟨z₀, rfl, hz₀⟩ := E.end_ext _ _ hz
        exact ⟨z₀, hz₀, (ih _).mpr ((congrArg (fun e => evalDelta0 N e φ) (hcons z₀ env)).mpr hφ)⟩
    | bForall _ φ ih =>
      intro env
      constructor
      · intro h z hz
        obtain ⟨z₀, rfl, hz₀⟩ := E.end_ext _ _ hz
        exact (congrArg (fun e => evalDelta0 N e φ) (hcons z₀ env)).mp ((ih _).mp (h z₀ hz₀))
      · intro h z hz
        exact (ih _).mpr ((congrArg (fun e => evalDelta0 N e φ) (hcons z env)).mpr (h (E.emb z) ((E.pres_mem _ _).mp hz)))
  have hS : ∀ (M N : SetModel) (E : EndExtension M N) (φ : Sigma1Formula) (env : Nat → M.Dom), evalSigma1 M env φ → evalSigma1 N (fun n => E.emb (env n)) φ := by
    intro M N E φ
    have hcons : ∀ (z : M.Dom) (env : Nat → M.Dom), (fun n => E.emb (consEnv z env n)) = consEnv (E.emb z) (fun n => E.emb (env n)) := by
      intro z env
      funext n
      cases n <;> rfl
    induction φ with
    | ofDelta0 φ =>
      intro env h
      exact (hD M N E φ env).mp h
    | and _ _ ih1 ih2 =>
      rintro env ⟨h1, h2⟩
      exact ⟨ih1 env h1, ih2 env h2⟩
    | or _ _ ih1 ih2 =>
      rintro env (h | h)
      · exact Or.inl (ih1 env h)
      · exact Or.inr (ih2 env h)
    | bExists _ φ ih =>
      rintro env ⟨z, hz, hφ⟩
      exact ⟨E.emb z, (E.pres_mem _ _).mp hz, (congrArg (fun e => evalSigma1 N e φ) (hcons z env)).mp (ih _ hφ)⟩
    | bForall _ φ ih =>
      intro env h z hz
      obtain ⟨z₀, rfl, hz₀⟩ := E.end_ext _ _ hz
      exact (congrArg (fun e => evalSigma1 N e φ) (hcons z₀ env)).mp (ih _ (h z₀ hz₀))
    | uExists φ ih =>
      rintro env ⟨z, hφ⟩
      exact ⟨E.emb z, (congrArg (fun e => evalSigma1 N e φ) (hcons z env)).mp (ih _ hφ)⟩
  have hsubD : ∀ (M : SetModel) (φ : Delta0Formula) (σ : Nat → Nat) (env : Nat → M.Dom), evalDelta0 M env (substDelta0 σ φ) ↔ evalDelta0 M (fun n => env (σ n)) φ := by
    intro M φ
    have hup : ∀ (σ : Nat → Nat) (z : M.Dom) (env : Nat → M.Dom), (fun n => consEnv z env (upRen σ n)) = consEnv z (fun n => env (σ n)) := by
      intro σ z env
      funext n
      cases n <;> rfl
    induction φ with
    | eq _ _ =>
      intro σ env
      exact Iff.rfl
    | mem _ _ =>
      intro σ env
      exact Iff.rfl
    | not _ ih =>
      intro σ env
      exact not_congr (ih σ env)
    | and _ _ ih1 ih2 =>
      intro σ env
      exact and_congr (ih1 σ env) (ih2 σ env)
    | or _ _ ih1 ih2 =>
      intro σ env
      exact or_congr (ih1 σ env) (ih2 σ env)
    | bExists _ φ ih =>
      intro σ env
      exact exists_congr (fun z => and_congr Iff.rfl ((ih (upRen σ) (consEnv z env)).trans (Iff.of_eq (congrArg (fun e => evalDelta0 M e φ) (hup σ z env)))))
    | bForall _ φ ih =>
      intro σ env
      exact forall_congr' (fun z => imp_congr Iff.rfl ((ih (upRen σ) (consEnv z env)).trans (Iff.of_eq (congrArg (fun e => evalDelta0 M e φ) (hup σ z env)))))
  have hsubS : ∀ (M : SetModel) (φ : Sigma1Formula) (σ : Nat → Nat) (env : Nat → M.Dom), evalSigma1 M env (substSigma1 σ φ) ↔ evalSigma1 M (fun n => env (σ n)) φ := by
    intro M φ
    have hup : ∀ (σ : Nat → Nat) (z : M.Dom) (env : Nat → M.Dom), (fun n => consEnv z env (upRen σ n)) = consEnv z (fun n => env (σ n)) := by
      intro σ z env
      funext n
      cases n <;> rfl
    induction φ with
    | ofDelta0 φ =>
      intro σ env
      exact hsubD M φ σ env
    | and _ _ ih1 ih2 =>
      intro σ env
      exact and_congr (ih1 σ env) (ih2 σ env)
    | or _ _ ih1 ih2 =>
      intro σ env
      exact or_congr (ih1 σ env) (ih2 σ env)
    | bExists _ φ ih =>
      intro σ env
      exact exists_congr (fun z => and_congr Iff.rfl ((ih (upRen σ) (consEnv z env)).trans (Iff.of_eq (congrArg (fun e => evalSigma1 M e φ) (hup σ z env)))))
    | bForall _ φ ih =>
      intro σ env
      exact forall_congr' (fun z => imp_congr Iff.rfl ((ih (upRen σ) (consEnv z env)).trans (Iff.of_eq (congrArg (fun e => evalSigma1 M e φ) (hup σ z env)))))
    | uExists φ ih =>
      intro σ env
      exact exists_congr (fun z => (ih (upRen σ) (consEnv z env)).trans (Iff.of_eq (congrArg (fun e => evalSigma1 M e φ) (hup σ z env))))
  refine ⟨?_, ?_⟩
  · intro M N E φ hfun x y hxy z
    have h1 := hS M N E φ (env2 x y) hxy
    have h2 : (fun n => E.emb (env2 x y n)) = env2 (E.emb x) (E.emb y) := by
      funext n
      cases n <;> rfl
    have h3 : evalSigma1 N (env2 (E.emb x) (E.emb y)) φ := (congrArg (fun e => evalSigma1 N e φ) h2).mp h1
    constructor
    · intro hz
      exact (hfun _ _ _ h3 hz).symm
    · intro hz
      rw [hz]
      exact h3
  · intro φ ψ
    refine ⟨compSigma1 φ ψ, ?_⟩
    intro M
    have hG : ∀ x y : M.Dom, evalSigma1 M (env2 x y) (compSigma1 φ ψ) ↔ ∃ z : M.Dom, evalSigma1 M (env2 x z) φ ∧ evalSigma1 M (env2 z y) ψ := by
      intro x y
      have eF : ∀ z : M.Dom, (fun n => consEnv z (env2 x y) ((fun i => if i = 0 then 1 else 0) n)) = env2 x z := by
        intro z
        funext n
        cases n <;> rfl
      have eG : ∀ z : M.Dom, (fun n => consEnv z (env2 x y) ((fun i => if i = 0 then 0 else 2) n)) = env2 z y := by
        intro z
        funext n
        cases n <;> rfl
      show (∃ z : M.Dom, evalSigma1 M (consEnv z (env2 x y)) (substSigma1 (fun i => if i = 0 then 1 else 0) φ) ∧ evalSigma1 M (consEnv z (env2 x y)) (substSigma1 (fun i => if i = 0 then 0 else 2) ψ)) ↔ ∃ z : M.Dom, evalSigma1 M (env2 x z) φ ∧ evalSigma1 M (env2 z y) ψ
      exact exists_congr (fun z => and_congr ((hsubS M φ _ _).trans (Iff.of_eq (congrArg (fun e => evalSigma1 M e φ) (eF z)))) ((hsubS M ψ _ _).trans (Iff.of_eq (congrArg (fun e => evalSigma1 M e ψ) (eG z)))))
    refine ⟨hG, ?_⟩
    intro hF hGf x y z hxy hxz
    obtain ⟨u, hu1, hu2⟩ := (hG x y).mp hxy
    obtain ⟨v, hv1, hv2⟩ := (hG x z).mp hxz
    have huv : u = v := hF x u v hu1 hv1
    subst huv
    exact hGf u y z hu2 hv2

end OMA.MO279060

theorem OMA.solution : type_of% @OMA.S_mo_279060.main := by
  exact OMA.MO279060.main'
