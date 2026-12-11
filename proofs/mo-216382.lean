import OMAStatements.S_mo_216382
import Mathlib

namespace OMA.MO216382

open OMA.S_mo_216382

open OMA.S_mo_216382

theorem uniq (G : AbGrp) (x y : G.Carrier) (h : G.add x y = G.zero) : y = G.neg x := by
  have t : G.add (G.add (G.neg x) x) y = G.add (G.neg x) (G.add x y) := G.add_assoc _ _ _
  rw [h, G.add_comm (G.neg x) x, G.add_neg, G.zero_add, G.add_comm, G.zero_add] at t
  exact t

theorem key (G : AbGrp) (a b : G.Carrier) : G.add (G.neg (G.add a b)) b = G.neg a := by
  apply uniq
  rw [G.add_comm (G.neg (G.add a b)) b, ← G.add_assoc, G.add_neg]

theorem partA1 (B : Blowup3FoldData) :
    B.E2 = B.A1Xtilde.add (B.A1Xtilde.neg B.sigmaStarC)
      (B.A1Xtilde.smul B.degN (B.jPush B.fE)) := by
  rw [B.E2_eq, B.sigmaStarC_eq, B.c1Q_eq, B.jPush_neg, B.jPush_add, B.jPush_smul, key]

theorem partA2 (B : Blowup3FoldData) : B.intE B.sigmaStarC = 0 := by
  rw [B.sigmaStarC_eq, B.c1Q_eq, B.jPush_add, B.jPush_smul, B.intE_add, B.intE_smul,
    B.intE_jPush_xi, B.intE_jPush_fE]
  ring

theorem partA3 (B : Blowup3FoldData) : B.intE B.E2 = -B.degN := by
  rw [B.E2_eq, B.jPush_neg, B.intE_neg, B.intE_jPush_xi]

theorem partA4 (B : Blowup3FoldData) (dC : Int) : B.intPullDiv dC B.E2 = -dC := by
  have h := B.intPullDiv_sigmaStarC dC
  rw [B.sigmaStarC_eq, B.c1Q_eq, B.jPush_add, B.jPush_smul, B.intPullDiv_add,
    B.intPullDiv_smul, B.intPullDiv_f] at h
  rw [B.E2_eq, B.jPush_neg, B.intPullDiv_neg]
  linarith

theorem partA5 (B : Blowup3FoldData) (dC : Int) :
    B.intE (B.A1Xtilde.smul dC (B.jPush B.fE)) = -dC := by
  rw [B.intE_smul, B.intE_jPush_fE]
  ring

theorem partA6 (B : Blowup3FoldData) (dC : Int) :
    B.intPullDiv dC (B.A1Xtilde.smul dC (B.jPush B.fE)) = 0 := by
  rw [B.intPullDiv_smul, B.intPullDiv_f]
  ring

theorem blext (x y : ChowBlLineP3) (h0 : x.c0 = y.c0) (h1 : x.cH = y.cH) (h2 : x.cE = y.cE)
    (h3 : x.cH2 = y.cH2) (h4 : x.cf = y.cf) (h5 : x.cpt = y.cpt) : x = y := by
  cases x
  cases y
  cases h0
  cases h1
  cases h2
  cases h3
  cases h4
  cases h5
  rfl

theorem bl_add_assoc (a b c : ChowBlLineP3) : blAdd (blAdd a b) c = blAdd a (blAdd b c) := by
  apply blext <;> simp only [blAdd] <;> ring

theorem bl_add_comm (a b : ChowBlLineP3) : blAdd a b = blAdd b a := by
  apply blext <;> simp only [blAdd] <;> ring

theorem bl_zero_add (a : ChowBlLineP3) : blAdd blZero a = a := by
  apply blext <;> simp only [blAdd, blZero] <;> ring

theorem bl_add_neg (a : ChowBlLineP3) : blAdd a (blNeg a) = blZero := by
  apply blext <;> simp only [blAdd, blNeg, blZero] <;> ring

theorem bl_mul_assoc (a b c : ChowBlLineP3) : blMul (blMul a b) c = blMul a (blMul b c) := by
  apply blext <;> simp only [blMul] <;> ring

theorem bl_mul_comm (a b : ChowBlLineP3) : blMul a b = blMul b a := by
  apply blext <;> simp only [blMul] <;> ring

theorem bl_one_mul (a : ChowBlLineP3) : blMul blOne a = a := by
  apply blext <;> simp only [blMul, blOne] <;> ring

theorem bl_distrib (a b c : ChowBlLineP3) :
    blMul a (blAdd b c) = blAdd (blMul a b) (blMul a c) := by
  apply blext <;> simp only [blMul, blAdd] <;> ring

theorem e_ne : blMul blE blH ≠ blZero := by
  intro h
  have h1 : (1 : Int) = 0 := congrArg ChowBlLineP3.cf h
  exact absurd h1 (by decide)

theorem main' : 
    (∀ B : Blowup3FoldData,
      B.E2 = B.A1Xtilde.add (B.A1Xtilde.neg B.sigmaStarC)
        (B.A1Xtilde.smul B.degN (B.jPush B.fE)) ∧
      B.intE B.sigmaStarC = 0 ∧
      B.intE B.E2 = -B.degN ∧
      (∀ dC : Int,
        B.intPullDiv dC B.E2 = -dC ∧
        B.intE (B.A1Xtilde.smul dC (B.jPush B.fE)) = -dC ∧
        B.intPullDiv dC (B.A1Xtilde.smul dC (B.jPush B.fE)) = 0)) ∧
    ((∀ a b c : ChowBlLineP3, blAdd (blAdd a b) c = blAdd a (blAdd b c)) ∧
     (∀ a b : ChowBlLineP3, blAdd a b = blAdd b a) ∧
     (∀ a : ChowBlLineP3, blAdd blZero a = a) ∧
     (∀ a : ChowBlLineP3, blAdd a (blNeg a) = blZero) ∧
     (∀ a b c : ChowBlLineP3, blMul (blMul a b) c = blMul a (blMul b c)) ∧
     (∀ a b : ChowBlLineP3, blMul a b = blMul b a) ∧
     (∀ a : ChowBlLineP3, blMul blOne a = a) ∧
     (∀ a b c : ChowBlLineP3, blMul a (blAdd b c) = blAdd (blMul a b) (blMul a c)) ∧
     blMul blE blE = blAdd (blNeg blH2) (blAdd blF blF) ∧
     blMul (blMul blE blE) blE = blNeg (blAdd blPt blPt) ∧
     blMul blE blH2 = blZero ∧
     blMul (blMul blE blE) blH = blNeg blPt ∧
     blMul blE blH = blF ∧
     blMul blE blH ≠ blZero)
    := by
  refine ⟨?_, ?_⟩
  · intro B
    exact ⟨partA1 B, partA2 B, partA3 B, fun dC => ⟨partA4 B dC, partA5 B dC, partA6 B dC⟩⟩
  · exact ⟨bl_add_assoc, bl_add_comm, bl_zero_add, bl_add_neg, bl_mul_assoc, bl_mul_comm,
      bl_one_mul, bl_distrib, rfl, rfl, rfl, rfl, rfl, e_ne⟩

end OMA.MO216382

theorem OMA.solution : type_of% @OMA.S_mo_216382.main := by
  exact OMA.MO216382.main'
