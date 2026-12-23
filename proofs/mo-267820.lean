import OMAStatements.S_mo_267820
import Mathlib

namespace OMA.MO267820

open OMA.S_mo_267820

open OMA.S_mo_267820

open Set

theorem mk_eq (p q : Bool × ℝ) :
    (Quot.mk Identified p : Glued) = Quot.mk Identified q ↔
      representative p = representative q := by
  constructor
  · intro h
    exact congrArg (Quot.lift representative (fun _ _ hab => hab)) h
  · intro h
    exact Quot.sound h

theorem rep_true (y : ℝ) : representative (true, y) = (true, y) := by
  simp [representative]

theorem rep_false_pos (x : ℝ) (hx : 0 < x) : representative (false, x) = (true, lift x) := by
  simp [representative, hx]

theorem rep_false_npos (x : ℝ) (hx : ¬ 0 < x) : representative (false, x) = (false, x) := by
  simp [representative, hx]

theorem sheet_ft (x y : ℝ) : sheet false x = sheet true y ↔ 0 < x ∧ y = lift x := by
  constructor
  · intro h
    have h1 : representative (false, x) = representative (true, y) := (mk_eq _ _).mp h
    rw [rep_true] at h1
    by_cases hx : 0 < x
    · rw [rep_false_pos x hx] at h1
      exact ⟨hx, (congrArg Prod.snd h1).symm⟩
    · rw [rep_false_npos x hx] at h1
      have h2 : false = true := congrArg Prod.fst h1
      exact absurd h2 (by decide)
  · rintro ⟨hx, rfl⟩
    exact (mk_eq _ _).mpr ((rep_false_pos x hx).trans (rep_true _).symm)

theorem sheet_inj (b : Bool) : Function.Injective (sheet b) := by
  intro x y h
  have h1 : representative (b, x) = representative (b, y) := (mk_eq _ _).mp h
  cases b with
  | true =>
    rw [rep_true, rep_true] at h1
    exact congrArg Prod.snd h1
  | false =>
    by_cases hx : 0 < x
    · by_cases hy : 0 < y
      · rw [rep_false_pos x hx, rep_false_pos y hy] at h1
        have h2 : x ^ 2 = y ^ 2 := congrArg Prod.snd h1
        have h3 : (x - y) * (x + y) = 0 := by
          rw [show (x - y) * (x + y) = x ^ 2 - y ^ 2 by ring]
          exact sub_eq_zero.mpr h2
        rcases mul_eq_zero.mp h3 with h4 | h4
        · exact sub_eq_zero.mp h4
        · exact absurd h4 (ne_of_gt (add_pos hx hy))
      · rw [rep_false_pos x hx, rep_false_npos y hy] at h1
        have h2 : true = false := congrArg Prod.fst h1
        exact absurd h2 (by decide)
    · by_cases hy : 0 < y
      · rw [rep_false_npos x hx, rep_false_pos y hy] at h1
        have h2 : false = true := congrArg Prod.fst h1
        exact absurd h2 (by decide)
      · rw [rep_false_npos x hx, rep_false_npos y hy] at h1
        exact congrArg Prod.snd h1

theorem lift_cont : Continuous lift := continuous_pow 2

theorem sheet_cont (b : Bool) : Continuous (sheet b) :=
  continuous_quot_mk.comp (continuous_const.prodMk continuous_id)

theorem open_of_slices (S : Set (Bool × ℝ)) (h : ∀ b : Bool, IsOpen {x : ℝ | (b, x) ∈ S}) :
    IsOpen S := by
  have e : S = ({false} ×ˢ {x : ℝ | (false, x) ∈ S}) ∪ ({true} ×ˢ {x : ℝ | (true, x) ∈ S}) := by
    ext ⟨b, x⟩
    cases b <;> simp
  rw [e]
  exact ((isOpen_discrete _).prod (h false)).union ((isOpen_discrete _).prod (h true))

theorem sheet_open (b : Bool) : IsOpenMap (sheet b) := by
  intro U hU
  refine (isQuotientMap_quot_mk (r := Identified)).isCoinducing.isOpen_preimage.mp ?_
  apply open_of_slices
  intro b'
  cases b with
  | false =>
    cases b' with
    | false =>
      have e : {x : ℝ | (false, x) ∈ Quot.mk Identified ⁻¹' (sheet false '' U)} = U := by
        ext x
        constructor
        · rintro ⟨z, hz, h⟩
          have hzx : z = x := sheet_inj false h
          rw [← hzx]
          exact hz
        · intro hx
          exact ⟨x, hx, rfl⟩
      exact Eq.mpr (congrArg IsOpen e) hU
    | true =>
      have e : {y : ℝ | (true, y) ∈ Quot.mk Identified ⁻¹' (sheet false '' U)} =
          Ioi (0 : ℝ) ∩ Real.sqrt ⁻¹' U := by
        ext y
        constructor
        · rintro ⟨z, hz, h⟩
          obtain ⟨hz0, hy⟩ := (sheet_ft z y).mp h
          show 0 < y ∧ Real.sqrt y ∈ U
          rw [hy]
          refine ⟨pow_pos hz0 2, ?_⟩
          show Real.sqrt (z ^ 2) ∈ U
          rw [Real.sqrt_sq hz0.le]
          exact hz
        · intro hy
          have hy' : 0 < y ∧ Real.sqrt y ∈ U := hy
          refine ⟨Real.sqrt y, hy'.2, (sheet_ft _ _).mpr ⟨Real.sqrt_pos.mpr hy'.1, ?_⟩⟩
          exact (Real.sq_sqrt hy'.1.le).symm
      exact Eq.mpr (congrArg IsOpen e) (isOpen_Ioi.inter (hU.preimage Real.continuous_sqrt))
  | true =>
    cases b' with
    | true =>
      have e : {x : ℝ | (true, x) ∈ Quot.mk Identified ⁻¹' (sheet true '' U)} = U := by
        ext x
        constructor
        · rintro ⟨z, hz, h⟩
          have hzx : z = x := sheet_inj true h
          rw [← hzx]
          exact hz
        · intro hx
          exact ⟨x, hx, rfl⟩
      exact Eq.mpr (congrArg IsOpen e) hU
    | false =>
      have e : {x : ℝ | (false, x) ∈ Quot.mk Identified ⁻¹' (sheet true '' U)} =
          Ioi (0 : ℝ) ∩ lift ⁻¹' U := by
        ext x
        constructor
        · rintro ⟨z, hz, h⟩
          obtain ⟨hx0, hzx⟩ := (sheet_ft x z).mp h.symm
          show 0 < x ∧ lift x ∈ U
          rw [← hzx]
          exact ⟨hx0, hz⟩
        · intro hx
          have hx' : 0 < x ∧ lift x ∈ U := hx
          exact ⟨lift x, hx'.2, ((sheet_ft x (lift x)).mpr ⟨hx'.1, rfl⟩).symm⟩
      exact Eq.mpr (congrArg IsOpen e) (isOpen_Ioi.inter (hU.preimage lift_cont))

theorem not_t2 : ¬ T2Space Glued := by
  intro hT
  have hne : sheet false 0 ≠ sheet true 0 :=
    fun h => lt_irrefl (0 : ℝ) ((sheet_ft 0 0).mp h).1
  obtain ⟨u, v, hu, hv, h0u, h0v, hd⟩ := t2_separation hne
  have hA : IsOpen (sheet false ⁻¹' u ∩ (fun x : ℝ => sheet true (lift x)) ⁻¹' v) :=
    (hu.preimage (sheet_cont false)).inter (hv.preimage ((sheet_cont true).comp lift_cont))
  have hl0 : lift 0 = 0 := by
    show (0 : ℝ) ^ 2 = 0
    norm_num
  have h0 : (0 : ℝ) ∈ sheet false ⁻¹' u ∩ (fun x : ℝ => sheet true (lift x)) ⁻¹' v := by
    refine ⟨h0u, ?_⟩
    show sheet true (lift 0) ∈ v
    rw [hl0]
    exact h0v
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hA 0 h0
  have hx : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  obtain ⟨h1, h2⟩ := hball hx
  have h1' : sheet false (ε / 2) ∈ u := h1
  have h2' : sheet true (lift (ε / 2)) ∈ v := h2
  have h3 : sheet false (ε / 2) = sheet true (lift (ε / 2)) :=
    (sheet_ft _ _).mpr ⟨half_pos hε, rfl⟩
  rw [← h3] at h2'
  exact Set.disjoint_left.mp hd h1' h2'

theorem lift_deriv (x : ℝ) : deriv lift x = 2 * x := by
  have h : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  exact h.deriv

theorem no_tensor : ¬ ∃ g : Bool → ℝ → ℝ, IsMetricTensor g := by
  rintro ⟨g, hc, hne, hlaw⟩
  have h1 : Continuous (g false) := hc false
  have h2 : Continuous (g true) := hc true
  have hcont : Continuous (fun x : ℝ => g false x - (2 * x) ^ 2 * g true (x ^ 2)) := by
    fun_prop
  have hz : ∀ x ∈ closure (Ioi (0 : ℝ)), g false x - (2 * x) ^ 2 * g true (x ^ 2) = 0 := by
    intro x hx
    refine closure_minimal (s := Ioi (0 : ℝ))
      (t := {x : ℝ | g false x - (2 * x) ^ 2 * g true (x ^ 2) = 0}) (fun y hy => ?_)
      (isClosed_eq hcont continuous_const) hx
    have h3 := hlaw y hy
    rw [lift_deriv] at h3
    show g false y - (2 * y) ^ 2 * g true (y ^ 2) = 0
    rw [h3]
    exact sub_self _
  have h0 := hz 0 (by rw [closure_Ioi]; exact Set.mem_Ici.mpr le_rfl)
  have h4 : g false 0 = 0 := by simpa using h0
  exact hne false 0 h4

theorem main' : 
    (∀ b : Bool, Topology.IsOpenEmbedding (sheet b)) ∧
      (∀ p : Glued, ∃ b x, sheet b x = p) ∧
      (∀ x y : ℝ, sheet false x = sheet true y ↔ 0 < x ∧ y = lift x) ∧
      ContDiffOn ℝ (↑(⊤ : ℕ∞)) lift (Ioi 0) ∧
      MapsTo lift (Ioi 0) (Ioi 0) ∧ MapsTo Real.sqrt (Ioi 0) (Ioi 0) ∧
      (∀ x ∈ Ioi (0 : ℝ), Real.sqrt (lift x) = x ∧ lift (Real.sqrt x) = x) ∧
      ContDiffOn ℝ (↑(⊤ : ℕ∞)) Real.sqrt (Ioi 0) ∧
      ¬ T2Space Glued ∧
      ¬ ∃ g : Bool → ℝ → ℝ, IsMetricTensor g
    := by
  refine ⟨fun b => Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap (sheet_cont b)
    (sheet_inj b) (sheet_open b), ?_, sheet_ft, ?_, fun x hx => show (0 : ℝ) < x ^ 2 from pow_pos hx 2,
    fun x hx => show (0 : ℝ) < Real.sqrt x from Real.sqrt_pos.mpr hx,
    fun x hx => ⟨Real.sqrt_sq (le_of_lt hx), Real.sq_sqrt (le_of_lt hx)⟩,
    fun x hx => (Real.contDiffAt_sqrt (ne_of_gt hx)).contDiffWithinAt, not_t2, no_tensor⟩
  · intro p
    obtain ⟨⟨b, x⟩, rfl⟩ := Quot.exists_rep p
    exact ⟨b, x, rfl⟩
  · show ContDiffOn ℝ _ (fun x : ℝ => x ^ 2) (Ioi 0)
    exact (contDiff_id.pow 2).contDiffOn

end OMA.MO267820

theorem OMA.solution : type_of% @OMA.S_mo_267820.main := by
  exact OMA.MO267820.main'
