import OMAStatements.S_mo_453148_c2

open OMA.S_mo_453148_c2

theorem OMA.solution : type_of% @OMA.S_mo_453148_c2.main := by
  intro R H G K A B C mid half third quarter i f j g hi hj hm hh ht hjm hq hf hg
  obtain ⟨u, hu, hfu⟩ := hf
  obtain ⟨v, hv, hgv⟩ := hg
  have hfne : NE A B f := by
    intro r x y hxy
    rw [hfu x, hfu y]
    exact hm r (i x) (i y) (u x) (u y) ((hi r x y).mp hxy) (hu r x y hxy)
  refine ⟨?_, ?_, ?_⟩
  · intro r x y
    exact (hi r x y).trans (hj r (i x) (i y))
  · intro r x y hxy
    change C r (g (f x)) (g (f y))
    rw [hgv (f x), hgv (f y)]
    exact hh r (j (f x)) (j (f y)) (v (f x)) (v (f y))
      ((hj r (f x) (f y)).mp (hfne r x y hxy)) (hv r (f x) (f y) (hfne r x y hxy))
  · refine ⟨fun x => third (j (u x)) (v (f x)), ?_, ?_⟩
    · intro r x y hxy
      exact ht r (j (u x)) (j (u y)) (v (f x)) (v (f y))
        ((hj r (u x) (u y)).mp (hu r x y hxy)) (hv r (f x) (f y) (hfne r x y hxy))
    · intro x
      change g (f x) = quarter (j (i x)) (third (j (u x)) (v (f x)))
      calc
        g (f x) = half (j (f x)) (v (f x)) := hgv (f x)
        _ = half (half (j (i x)) (j (u x))) (v (f x)) := by
          rw [← hjm, ← hfu x]
        _ = _ := hq _ _ _
