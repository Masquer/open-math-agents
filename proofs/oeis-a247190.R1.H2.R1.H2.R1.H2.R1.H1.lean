import OMAReductions.R_oeis_a247190_R1_H2_R1_H2_R1_H2_R1

-- Credit: @vavo

private def pairs : List (ℕ × ℕ) := [
  (8,11), (14,18), (10,21), (13,14), (6,13), (11,13), (24,36), (3,6),
  (10,16), (5,14), (7,24), (21,37), (36,45), (9,10), (7,13), (6,23),
  (13,14), (23,24), (8,10), (13,18), (20,22), (11,23), (11,19), (15,19),
  (22,24), (10,27), (2,11), (11,15), (10,11), (25,29), (41,64), (8,16),
  (8,40), (11,23), (3,27), (10,31), (20,28), (7,14)]

private theorem collisions : ∀ k : Fin 38,
    let p := 301 + 8 * k.val
    let w := pairs.getD k.val (0,0)
    2 ≤ w.1 ∧ w.1 < w.2 ∧ w.2 ≤ p - 1 ∧ w.1.factorial % p = w.2.factorial % p := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a247190_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p hlo hhi _ _ hmod _ _ _
  let k : Fin 38 := ⟨(p - 301) / 8, by omega⟩
  have he : 301 + 8 * k.val = p := by dsimp [k]; omega
  have h := collisions k
  dsimp only at h
  rw [he] at h
  exact ⟨_, _, h⟩
