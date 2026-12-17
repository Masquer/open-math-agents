import OMAStatements.S_mo_247014
import Mathlib

namespace OMA.MO247014

open OMA.S_mo_247014

open OMA.S_mo_247014

theorem main' : 
    (∀ (p n k₁ k₂ : Nat), IsPrimeNat p → PadicVal p n k₁ → PadicVal p n k₂ → k₁ = k₂) ∧
    (∀ (p a b k₁ k₂ : Nat), IsPrimeNat p →
      PadicVal p a k₁ → PadicVal p b k₂ → PadicVal p (a * b) (k₁ + k₂)) ∧
    (∀ (p : Nat) (X : EllipticSSK3 p),
      X.mwRank + listSum X.fiberRanks = 20 ∧
      X.torsOrder * X.torsOrder * p ^ (2 * X.sigma) * X.regDen =
        listProd X.fiberDiscs * X.regNum) ∧
    (∀ (p : Nat) (_hp : IsPrimeNat p) (X : EllipticSSK3 p)
      (vT vTors vNum vDen : Nat),
      PadicVal p (listProd X.fiberDiscs) vT →
      PadicVal p X.torsOrder vTors →
      PadicVal p X.regNum vNum →
      PadicVal p X.regDen vDen →
      2 * X.sigma + 2 * vTors + vDen = vT + vNum ∧
      X.sigma = (vT + vNum - vDen - 2 * vTors) / 2) ∧
    (∀ (p : Nat) (_hp : IsPrimeNat p) (X : EllipticSSK3 p) (vT vTors : Nat),
      X.regNum = 1 → X.regDen = 1 →
      PadicVal p (listProd X.fiberDiscs) vT →
      PadicVal p X.torsOrder vTors →
      2 * X.sigma + 2 * vTors = vT) ∧
    (∃ (X₂ : EllipticSSK3 2) (X₃ : EllipticSSK3 3),
      X₂.fiberRanks = [16, 4] ∧ X₂.fiberDiscs = [4, 4] ∧ X₂.mwRank = 0 ∧ X₂.sigma = 1 ∧
      X₃.fiberRanks = [6, 6, 6] ∧ X₃.fiberDiscs = [3, 3, 3] ∧ X₃.mwRank = 2 ∧ X₃.sigma = 1)
    := by
  have one_val : ∀ p : Nat, OMA.S_mo_247014.IsPrimeNat p → ¬ p ∣ 1 := by
    intro p hp h
    have h1 := Nat.le_of_dvd Nat.one_pos h
    have h2 := hp.1
    omega
  have aux : ∀ (p n k₁ k₂ : Nat), 2 ≤ p → OMA.S_mo_247014.PadicVal p n k₁ →
      OMA.S_mo_247014.PadicVal p n k₂ → ¬ k₁ < k₂ := by
    rintro p n k₁ k₂ hp ⟨m₁, e₁, h₁⟩ ⟨m₂, e₂, _⟩ hlt
    apply h₁
    obtain ⟨d, rfl⟩ : ∃ d, k₂ = k₁ + (d + 1) := ⟨k₂ - k₁ - 1, by omega⟩
    have hp0 : 0 < p := by omega
    have e : p ^ k₁ * m₁ = p ^ k₁ * (p * (p ^ d * m₂)) := by
      rw [← e₁, e₂]
      ring
    have e' := Nat.eq_of_mul_eq_mul_left (pow_pos hp0 k₁) e
    exact Dvd.intro _ e'.symm
  have uniq : ∀ (p n k₁ k₂ : Nat), OMA.S_mo_247014.IsPrimeNat p →
      OMA.S_mo_247014.PadicVal p n k₁ → OMA.S_mo_247014.PadicVal p n k₂ → k₁ = k₂ := by
    intro p n k₁ k₂ hp h₁ h₂
    have a := aux p n k₁ k₂ hp.1 h₁ h₂
    have b := aux p n k₂ k₁ hp.1 h₂ h₁
    omega
  have mulv : ∀ (p a b k₁ k₂ : Nat), OMA.S_mo_247014.IsPrimeNat p →
      OMA.S_mo_247014.PadicVal p a k₁ → OMA.S_mo_247014.PadicVal p b k₂ →
      OMA.S_mo_247014.PadicVal p (a * b) (k₁ + k₂) := by
    rintro p a b k₁ k₂ hp ⟨m₁, e₁, h₁⟩ ⟨m₂, e₂, h₂⟩
    show ∃ m : Nat, a * b = p ^ (k₁ + k₂) * m ∧ ¬ (p ∣ m)
    refine ⟨m₁ * m₂, ?_, ?_⟩
    · rw [e₁, e₂]
      ring
    · intro h
      rcases hp.2 m₁ m₂ h with h' | h'
      · exact h₁ h'
      · exact h₂ h'
  have pp : ∀ p k : Nat, OMA.S_mo_247014.IsPrimeNat p →
      OMA.S_mo_247014.PadicVal p (p ^ k) k := by
    intro p k hp
    show ∃ m : Nat, p ^ k = p ^ k * m ∧ ¬ (p ∣ m)
    exact ⟨1, (mul_one _).symm, one_val p hp⟩
  have v1 : ∀ p : Nat, OMA.S_mo_247014.IsPrimeNat p → OMA.S_mo_247014.PadicVal p 1 0 := by
    intro p hp
    show ∃ m : Nat, 1 = p ^ 0 * m ∧ ¬ (p ∣ m)
    exact ⟨1, by norm_num, one_val p hp⟩
  have p3 : ∀ (p : Nat) (X : OMA.S_mo_247014.EllipticSSK3 p),
      X.mwRank + OMA.S_mo_247014.listSum X.fiberRanks = 20 ∧
      X.torsOrder * X.torsOrder * p ^ (2 * X.sigma) * X.regDen =
        OMA.S_mo_247014.listProd X.fiberDiscs * X.regNum := by
    intro p X
    have a := X.shioda_tate_rank
    have b := X.index_disc_formula
    have c := X.orth_height_formula
    constructor
    · omega
    · calc X.torsOrder * X.torsOrder * p ^ (2 * X.sigma) * X.regDen
          = X.torsOrder * X.torsOrder * (p ^ (2 * X.sigma) * X.regDen) := by ring
        _ = X.torsOrder * X.torsOrder * (X.detTsat * X.regNum) := by rw [c]
        _ = X.torsOrder * X.torsOrder * X.detTsat * X.regNum := by ring
        _ = OMA.S_mo_247014.listProd X.fiberDiscs * X.regNum := by rw [b]
  have p4 : ∀ (p : Nat), OMA.S_mo_247014.IsPrimeNat p → ∀ (X : OMA.S_mo_247014.EllipticSSK3 p)
      (vT vTors vNum vDen : Nat),
      OMA.S_mo_247014.PadicVal p (OMA.S_mo_247014.listProd X.fiberDiscs) vT →
      OMA.S_mo_247014.PadicVal p X.torsOrder vTors →
      OMA.S_mo_247014.PadicVal p X.regNum vNum →
      OMA.S_mo_247014.PadicVal p X.regDen vDen →
      2 * X.sigma + 2 * vTors + vDen = vT + vNum := by
    intro p hp X vT vTors vNum vDen h1 h2 h3 h4
    have l := mulv p _ _ _ _ hp
      (mulv p _ _ _ _ hp (mulv p _ _ _ _ hp h2 h2) (pp p (2 * X.sigma) hp)) h4
    have r := mulv p _ _ _ _ hp h1 h3
    rw [(p3 p X).2] at l
    have e := uniq p _ _ _ hp l r
    omega
  refine ⟨uniq, mulv, p3, ?_, ?_, ?_⟩
  · intro p hp X vT vTors vNum vDen h1 h2 h3 h4
    have e := p4 p hp X vT vTors vNum vDen h1 h2 h3 h4
    constructor
    · exact e
    · omega
  · intro p hp X vT vTors hN hD h1 h2
    have h3 : OMA.S_mo_247014.PadicVal p X.regNum 0 := by
      rw [hN]
      exact v1 p hp
    have h4 : OMA.S_mo_247014.PadicVal p X.regDen 0 := by
      rw [hD]
      exact v1 p hp
    have e := p4 p hp X vT vTors 0 0 h1 h2 h3 h4
    omega
  · refine ⟨
      { sigma := 1
        sigma_bounds := by decide
        fiberRanks := [16, 4]
        fiberDiscs := [4, 4]
        mwRank := 0
        torsOrder := 2
        detTsat := 4
        regNum := 1
        regDen := 1
        shioda_tate_rank := by decide
        index_disc_formula := by decide
        orth_height_formula := by decide },
      { sigma := 1
        sigma_bounds := by decide
        fiberRanks := [6, 6, 6]
        fiberDiscs := [3, 3, 3]
        mwRank := 2
        torsOrder := 1
        detTsat := 27
        regNum := 1
        regDen := 3
        shioda_tate_rank := by decide
        index_disc_formula := by decide
        orth_height_formula := by decide },
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end OMA.MO247014

theorem OMA.solution : type_of% @OMA.S_mo_247014.main := by
  exact OMA.MO247014.main'
