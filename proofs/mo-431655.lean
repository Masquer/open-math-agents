import OMAStatements.S_mo_431655
import Mathlib

namespace OMA.MO431655

open OMA.S_mo_431655

open OMA.S_mo_431655

theorem ext_stage (H : CumHierarchy) (β : H.Idx) (ρ : Nat → H.Univ) (x : H.Univ)
    (hρ : EnvInStage H β ρ) (hx : H.stage β x) : EnvInStage H β (extendEnv ρ x) := by
  intro k
  cases k with
  | zero => exact hx
  | succ k => exact hρ k

theorem sig0_delta0 : ∀ φ : SetForm, (IsSigma 0 φ → IsDelta0 φ) ∧ (IsPi 0 φ → IsDelta0 φ) := by
  intro φ
  induction φ with
  | eq i j => exact ⟨fun _ => trivial, fun _ => trivial⟩
  | mem i j => exact ⟨fun _ => trivial, fun _ => trivial⟩
  | bot => exact ⟨fun _ => trivial, fun _ => trivial⟩
  | imp φ ψ ihφ ihψ =>
    constructor
    · intro h
      cases h with
      | of_delta0 hd => exact hd
      | imp hp hs =>
        show IsDelta0 φ ∧ IsDelta0 ψ
        exact ⟨ihφ.2 hp, ihψ.1 hs⟩
    · intro h
      cases h with
      | of_delta0 hd => exact hd
      | imp hs hp =>
        show IsDelta0 φ ∧ IsDelta0 ψ
        exact ⟨ihφ.1 hs, ihψ.2 hp⟩
  | bAll k φ ih =>
    constructor
    · intro h
      cases h with
      | of_delta0 hd => exact hd
      | bAll hs => exact ih.1 hs
    · intro h
      cases h with
      | of_delta0 hd => exact hd
      | bAll hp => exact ih.2 hp
  | bEx k φ ih =>
    constructor
    · intro h
      cases h with
      | of_delta0 hd => exact hd
      | bEx hs => exact ih.1 hs
    · intro h
      cases h with
      | of_delta0 hd => exact hd
      | bEx hp => exact ih.2 hp
  | all φ _ =>
    constructor
    · intro h
      cases h with
      | of_delta0 hd => exact hd
    · intro h
      cases h with
      | of_delta0 hd => exact hd
  | ex φ _ =>
    constructor
    · intro h
      cases h with
      | of_delta0 hd => exact hd
    · intro h
      cases h with
      | of_delta0 hd => exact hd

theorem delta0_abs (H : CumHierarchy) (β : H.Idx) : ∀ φ : SetForm, IsDelta0 φ →
    ∀ ρ, EnvInStage H β ρ → (SatStage H β ρ φ ↔ SatFull H ρ φ) := by
  intro φ
  induction φ with
  | eq i j => intro _ ρ _; exact Iff.rfl
  | mem i j => intro _ ρ _; exact Iff.rfl
  | bot => intro _ ρ _; exact Iff.rfl
  | imp φ ψ ihφ ihψ =>
    intro hd ρ hρ
    have hd' : IsDelta0 φ ∧ IsDelta0 ψ := hd
    show (SatStage H β ρ φ → SatStage H β ρ ψ) ↔ (SatFull H ρ φ → SatFull H ρ ψ)
    exact imp_congr (ihφ hd'.1 ρ hρ) (ihψ hd'.2 ρ hρ)
  | bAll k φ ih =>
    intro hd ρ hρ
    have hd' : IsDelta0 φ := hd
    show (∀ x : H.Univ, H.stage β x → H.mem x (ρ k) → SatStage H β (extendEnv ρ x) φ) ↔
      (∀ x : H.Univ, H.mem x (ρ k) → SatFull H (extendEnv ρ x) φ)
    constructor
    · intro h x hx
      have hxs := H.trans_stage β x (ρ k) hx (hρ k)
      exact (ih hd' _ (ext_stage H β ρ x hρ hxs)).1 (h x hxs hx)
    · intro h x hxs hx
      exact (ih hd' _ (ext_stage H β ρ x hρ hxs)).2 (h x hx)
  | bEx k φ ih =>
    intro hd ρ hρ
    have hd' : IsDelta0 φ := hd
    show (∃ x : H.Univ, H.stage β x ∧ H.mem x (ρ k) ∧ SatStage H β (extendEnv ρ x) φ) ↔
      (∃ x : H.Univ, H.mem x (ρ k) ∧ SatFull H (extendEnv ρ x) φ)
    constructor
    · rintro ⟨x, hxs, hx, h⟩
      exact ⟨x, hx, (ih hd' _ (ext_stage H β ρ x hρ hxs)).1 h⟩
    · rintro ⟨x, hx, h⟩
      have hxs := H.trans_stage β x (ρ k) hx (hρ k)
      exact ⟨x, hxs, hx, (ih hd' _ (ext_stage H β ρ x hρ hxs)).2 h⟩
  | all φ _ => intro hd; exact False.elim hd
  | ex φ _ => intro hd; exact False.elim hd

theorem sigma0_elem (H : CumHierarchy) (β : H.Idx) : SigmaElemStage 0 H β :=
  fun φ ρ hs hρ => delta0_abs H β φ ((sig0_delta0 φ).1 hs) ρ hρ

theorem pi_abs {H : CumHierarchy} {β : H.Idx} {n : Nat} (hE : SigmaElemStage n H β)
    {φ : SetForm} (hp : IsPi n φ) {ρ : Nat → H.Univ} (hρ : EnvInStage H β ρ) :
    SatStage H β ρ φ ↔ SatFull H ρ φ := by
  have h := hE (.imp φ .bot) ρ (IsSigma.imp hp (IsSigma.of_delta0 trivial)) hρ
  have h' : (¬ SatStage H β ρ φ) ↔ (¬ SatFull H ρ φ) := h
  exact not_iff_not.mp h'

theorem updown (H : CumHierarchy) (β : H.Idx) (n : Nat) (hE : SigmaElemStage n H β) :
    ∀ φ : SetForm,
      (IsSigma (n + 1) φ → ∀ ρ, EnvInStage H β ρ → SatStage H β ρ φ → SatFull H ρ φ) ∧
      (IsPi (n + 1) φ → ∀ ρ, EnvInStage H β ρ → SatFull H ρ φ → SatStage H β ρ φ) := by
  intro φ
  induction φ with
  | eq i j => exact ⟨fun _ ρ _ h => h, fun _ ρ _ h => h⟩
  | mem i j => exact ⟨fun _ ρ _ h => h, fun _ ρ _ h => h⟩
  | bot => exact ⟨fun _ ρ _ h => h, fun _ ρ _ h => h⟩
  | imp φ ψ ihφ ihψ =>
    constructor
    · intro h ρ hρ hs
      cases h with
      | of_delta0 hd => exact (delta0_abs H β _ hd ρ hρ).1 hs
      | of_pi hp => exact (pi_abs hE hp hρ).1 hs
      | imp hp hs' =>
        intro hf
        exact ihψ.1 hs' ρ hρ (hs (ihφ.2 hp ρ hρ hf))
    · intro h ρ hρ hf
      cases h with
      | of_delta0 hd => exact (delta0_abs H β _ hd ρ hρ).2 hf
      | of_sigma hs => exact (hE _ ρ hs hρ).2 hf
      | imp hs' hp =>
        intro hst
        exact ihψ.2 hp ρ hρ (hf (ihφ.1 hs' ρ hρ hst))
  | bAll k φ ih =>
    constructor
    · intro h ρ hρ hs
      cases h with
      | of_delta0 hd => exact (delta0_abs H β _ hd ρ hρ).1 hs
      | of_pi hp => exact (pi_abs hE hp hρ).1 hs
      | bAll hs' =>
        intro x hx
        have hxs := H.trans_stage β x (ρ k) hx (hρ k)
        exact ih.1 hs' _ (ext_stage H β ρ x hρ hxs) (hs x hxs hx)
    · intro h ρ hρ hf
      cases h with
      | of_delta0 hd => exact (delta0_abs H β _ hd ρ hρ).2 hf
      | of_sigma hs => exact (hE _ ρ hs hρ).2 hf
      | bAll hp =>
        intro x hxs hx
        exact ih.2 hp _ (ext_stage H β ρ x hρ hxs) (hf x hx)
  | bEx k φ ih =>
    constructor
    · intro h ρ hρ hs
      cases h with
      | of_delta0 hd => exact (delta0_abs H β _ hd ρ hρ).1 hs
      | of_pi hp => exact (pi_abs hE hp hρ).1 hs
      | bEx hs' =>
        obtain ⟨x, hxs, hx, hsx⟩ := hs
        exact ⟨x, hx, ih.1 hs' _ (ext_stage H β ρ x hρ hxs) hsx⟩
    · intro h ρ hρ hf
      cases h with
      | of_delta0 hd => exact (delta0_abs H β _ hd ρ hρ).2 hf
      | of_sigma hs => exact (hE _ ρ hs hρ).2 hf
      | bEx hp =>
        obtain ⟨x, hx, hfx⟩ := hf
        have hxs := H.trans_stage β x (ρ k) hx (hρ k)
        exact ⟨x, hxs, hx, ih.2 hp _ (ext_stage H β ρ x hρ hxs) hfx⟩
  | all φ ih =>
    constructor
    · intro h ρ hρ hs
      cases h with
      | of_delta0 hd => exact (delta0_abs H β _ hd ρ hρ).1 hs
      | of_pi hp => exact (pi_abs hE hp hρ).1 hs
    · intro h ρ hρ hf
      cases h with
      | of_delta0 hd => exact (delta0_abs H β _ hd ρ hρ).2 hf
      | of_sigma hs => exact (hE _ ρ hs hρ).2 hf
      | all hp =>
        intro x hxs
        exact ih.2 hp _ (ext_stage H β ρ x hρ hxs) (hf x)
  | ex φ ih =>
    constructor
    · intro h ρ hρ hs
      cases h with
      | of_delta0 hd => exact (delta0_abs H β _ hd ρ hρ).1 hs
      | of_pi hp => exact (pi_abs hE hp hρ).1 hs
      | ex hs' =>
        obtain ⟨x, hxs, hsx⟩ := hs
        exact ⟨x, ih.1 hs' _ (ext_stage H β ρ x hρ hxs) hsx⟩
    · intro h ρ hρ hf
      cases h with
      | of_delta0 hd => exact (delta0_abs H β _ hd ρ hρ).2 hf
      | of_sigma hs => exact (hE _ ρ hs hρ).2 hf

theorem part1c (H : CumHierarchy) (β : H.Idx) :
    SigmaElemStage 1 H β ↔
      ∀ φ ρ, IsPi 1 φ → EnvInStage H β ρ → SatStage H β ρ φ → SatFull H ρ φ := by
  constructor
  · intro hE φ ρ hp hρ
    exact (pi_abs hE hp hρ).1
  · intro hup φ ρ hs hρ
    constructor
    · exact (updown H β 0 (sigma0_elem H β) φ).1 hs ρ hρ
    · intro hf
      by_contra hns
      have h2 : SatStage H β ρ (.imp φ .bot) := hns
      have h3 : ¬ SatFull H ρ φ :=
        hup (.imp φ .bot) ρ (IsPi.imp hs (IsPi.of_delta0 trivial)) hρ h2
      exact h3 hf

def liftRen (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => f k + 1

def ren : (Nat → Nat) → SetForm → SetForm
  | f, .eq i j => .eq (f i) (f j)
  | f, .mem i j => .mem (f i) (f j)
  | _, .bot => .bot
  | f, .imp φ ψ => .imp (ren f φ) (ren f ψ)
  | f, .bAll k φ => .bAll (f k) (ren (liftRen f) φ)
  | f, .bEx k φ => .bEx (f k) (ren (liftRen f) φ)
  | f, .all φ => .all (ren (liftRen f) φ)
  | f, .ex φ => .ex (ren (liftRen f) φ)

theorem ext_lift {α : Type} (ρ : Nat → α) (x : α) (f : Nat → Nat) :
    (fun k => extendEnv ρ x (liftRen f k)) = extendEnv (fun k => ρ (f k)) x := by
  funext k
  cases k <;> rfl

theorem satFull_ren (H : CumHierarchy) : ∀ (φ : SetForm) (f : Nat → Nat) (ρ : Nat → H.Univ),
    SatFull H ρ (ren f φ) ↔ SatFull H (fun k => ρ (f k)) φ := by
  intro φ
  induction φ with
  | eq i j => intro f ρ; exact Iff.rfl
  | mem i j => intro f ρ; exact Iff.rfl
  | bot => intro f ρ; exact Iff.rfl
  | imp φ ψ ihφ ihψ => intro f ρ; exact imp_congr (ihφ f ρ) (ihψ f ρ)
  | bAll k φ ih =>
    intro f ρ
    show (∀ x : H.Univ, H.mem x (ρ (f k)) → SatFull H (extendEnv ρ x) (ren (liftRen f) φ)) ↔
      (∀ x : H.Univ, H.mem x (ρ (f k)) → SatFull H (extendEnv (fun k => ρ (f k)) x) φ)
    refine forall_congr' fun x => imp_congr Iff.rfl ?_
    rw [ih (liftRen f) (extendEnv ρ x), ext_lift]
  | bEx k φ ih =>
    intro f ρ
    show (∃ x : H.Univ, H.mem x (ρ (f k)) ∧ SatFull H (extendEnv ρ x) (ren (liftRen f) φ)) ↔
      (∃ x : H.Univ, H.mem x (ρ (f k)) ∧ SatFull H (extendEnv (fun k => ρ (f k)) x) φ)
    refine exists_congr fun x => and_congr Iff.rfl ?_
    rw [ih (liftRen f) (extendEnv ρ x), ext_lift]
  | all φ ih =>
    intro f ρ
    show (∀ x : H.Univ, SatFull H (extendEnv ρ x) (ren (liftRen f) φ)) ↔
      (∀ x : H.Univ, SatFull H (extendEnv (fun k => ρ (f k)) x) φ)
    refine forall_congr' fun x => ?_
    rw [ih (liftRen f) (extendEnv ρ x), ext_lift]
  | ex φ ih =>
    intro f ρ
    show (∃ x : H.Univ, SatFull H (extendEnv ρ x) (ren (liftRen f) φ)) ↔
      (∃ x : H.Univ, SatFull H (extendEnv (fun k => ρ (f k)) x) φ)
    refine exists_congr fun x => ?_
    rw [ih (liftRen f) (extendEnv ρ x), ext_lift]

theorem satStage_ren (H : CumHierarchy) (β : H.Idx) :
    ∀ (φ : SetForm) (f : Nat → Nat) (ρ : Nat → H.Univ),
    SatStage H β ρ (ren f φ) ↔ SatStage H β (fun k => ρ (f k)) φ := by
  intro φ
  induction φ with
  | eq i j => intro f ρ; exact Iff.rfl
  | mem i j => intro f ρ; exact Iff.rfl
  | bot => intro f ρ; exact Iff.rfl
  | imp φ ψ ihφ ihψ => intro f ρ; exact imp_congr (ihφ f ρ) (ihψ f ρ)
  | bAll k φ ih =>
    intro f ρ
    show (∀ x : H.Univ, H.stage β x → H.mem x (ρ (f k)) →
        SatStage H β (extendEnv ρ x) (ren (liftRen f) φ)) ↔
      (∀ x : H.Univ, H.stage β x → H.mem x (ρ (f k)) →
        SatStage H β (extendEnv (fun k => ρ (f k)) x) φ)
    refine forall_congr' fun x => imp_congr Iff.rfl (imp_congr Iff.rfl ?_)
    rw [ih (liftRen f) (extendEnv ρ x), ext_lift]
  | bEx k φ ih =>
    intro f ρ
    show (∃ x : H.Univ, H.stage β x ∧ H.mem x (ρ (f k)) ∧
        SatStage H β (extendEnv ρ x) (ren (liftRen f) φ)) ↔
      (∃ x : H.Univ, H.stage β x ∧ H.mem x (ρ (f k)) ∧
        SatStage H β (extendEnv (fun k => ρ (f k)) x) φ)
    refine exists_congr fun x => and_congr Iff.rfl (and_congr Iff.rfl ?_)
    rw [ih (liftRen f) (extendEnv ρ x), ext_lift]
  | all φ ih =>
    intro f ρ
    show (∀ x : H.Univ, H.stage β x → SatStage H β (extendEnv ρ x) (ren (liftRen f) φ)) ↔
      (∀ x : H.Univ, H.stage β x → SatStage H β (extendEnv (fun k => ρ (f k)) x) φ)
    refine forall_congr' fun x => imp_congr Iff.rfl ?_
    rw [ih (liftRen f) (extendEnv ρ x), ext_lift]
  | ex φ ih =>
    intro f ρ
    show (∃ x : H.Univ, H.stage β x ∧ SatStage H β (extendEnv ρ x) (ren (liftRen f) φ)) ↔
      (∃ x : H.Univ, H.stage β x ∧ SatStage H β (extendEnv (fun k => ρ (f k)) x) φ)
    refine exists_congr fun x => and_congr Iff.rfl ?_
    rw [ih (liftRen f) (extendEnv ρ x), ext_lift]

theorem isDelta0_ren : ∀ (φ : SetForm) (f : Nat → Nat), IsDelta0 φ → IsDelta0 (ren f φ) := by
  intro φ
  induction φ with
  | eq i j => intro f _; trivial
  | mem i j => intro f _; trivial
  | bot => intro f _; trivial
  | imp φ ψ ihφ ihψ =>
    intro f hd
    have hd' : IsDelta0 φ ∧ IsDelta0 ψ := hd
    show IsDelta0 (ren f φ) ∧ IsDelta0 (ren f ψ)
    exact ⟨ihφ f hd'.1, ihψ f hd'.2⟩
  | bAll k φ ih =>
    intro f hd
    have hd' : IsDelta0 φ := hd
    show IsDelta0 (ren (liftRen f) φ)
    exact ih _ hd'
  | bEx k φ ih =>
    intro f hd
    have hd' : IsDelta0 φ := hd
    show IsDelta0 (ren (liftRen f) φ)
    exact ih _ hd'
  | all φ _ => intro f hd; exact False.elim hd
  | ex φ _ => intro f hd; exact False.elim hd

mutual
theorem isSigma_ren : ∀ {n : Nat} {φ : SetForm} (f : Nat → Nat), IsSigma n φ → IsSigma n (ren f φ)
  | _, _, f, .of_delta0 hd => .of_delta0 (isDelta0_ren _ f hd)
  | _, _, f, .of_pi hp => .of_pi (isPi_ren f hp)
  | _, _, f, .imp hp hs => .imp (isPi_ren f hp) (isSigma_ren f hs)
  | _, _, f, .ex hs => .ex (isSigma_ren (liftRen f) hs)
  | _, _, f, .bAll hs => .bAll (isSigma_ren (liftRen f) hs)
  | _, _, f, .bEx hs => .bEx (isSigma_ren (liftRen f) hs)
theorem isPi_ren : ∀ {n : Nat} {φ : SetForm} (f : Nat → Nat), IsPi n φ → IsPi n (ren f φ)
  | _, _, f, .of_delta0 hd => .of_delta0 (isDelta0_ren _ f hd)
  | _, _, f, .of_sigma hs => .of_sigma (isSigma_ren f hs)
  | _, _, f, .imp hs hp => .imp (isSigma_ren f hs) (isPi_ren f hp)
  | _, _, f, .all hp => .all (isPi_ren (liftRen f) hp)
  | _, _, f, .bAll hp => .bAll (isPi_ren (liftRen f) hp)
  | _, _, f, .bEx hp => .bEx (isPi_ren (liftRen f) hp)
end

def shift2 : Nat → Nat
  | 0 => 0
  | 1 => 1
  | k + 2 => k + 3

theorem shift2_env {α : Type} (ρ : Nat → α) (a x y : α) :
    (fun k => extendEnv (extendEnv (extendEnv ρ a) x) y (shift2 k)) =
      extendEnv (extendEnv ρ x) y := by
  funext k
  match k with
  | 0 => rfl
  | 1 => rfl
  | k + 2 => rfl

theorem coll_of_refl (n : Nat) (H : CumHierarchy) (hR : SigmaElemPiReflecting n (n + 2) H) :
    SigmaCollection (n + 1) H := by
  intro φ ρ a hφ hρ hall
  have hψ : IsPi (n + 2) (.bAll 0 (.ex (ren shift2 φ))) :=
    IsPi.of_sigma (IsSigma.bAll (IsSigma.ex (isSigma_ren shift2 hφ)))
  obtain ⟨β₁, hβ₁⟩ := hρ
  obtain ⟨β₂, hβ₂⟩ := H.covering a
  obtain ⟨β₃, hβ₃⟩ := H.directed β₁ β₂
  have hb : BoundedEnv H (extendEnv ρ a) := by
    refine ⟨β₃, fun k => ?_⟩
    cases k with
    | zero => exact hβ₃ a (Or.inr hβ₂)
    | succ k => exact hβ₃ _ (Or.inl (hβ₁ k))
  have htrue : SatFull H (extendEnv ρ a) (.bAll 0 (.ex (ren shift2 φ))) := by
    show ∀ x : H.Univ, H.mem x a →
      ∃ y : H.Univ, SatFull H (extendEnv (extendEnv (extendEnv ρ a) x) y) (ren shift2 φ)
    intro x hx
    obtain ⟨y, hy⟩ := hall x hx
    refine ⟨y, ?_⟩
    rw [satFull_ren, shift2_env]
    exact hy
  obtain ⟨β, hβ, hE, hS⟩ := hR _ _ hψ hb htrue
  refine ⟨β, fun x hx => ?_⟩
  have ha : H.stage β a := hβ 0
  have hxs : H.stage β x := H.trans_stage β x a hx ha
  have hS' : ∀ x : H.Univ, H.stage β x → H.mem x a → ∃ y : H.Univ, H.stage β y ∧
      SatStage H β (extendEnv (extendEnv (extendEnv ρ a) x) y) (ren shift2 φ) := hS
  obtain ⟨y, hys, hy⟩ := hS' x hxs hx
  rw [satStage_ren, shift2_env] at hy
  have henv : EnvInStage H β (extendEnv (extendEnv ρ x) y) :=
    ext_stage H β _ y (ext_stage H β ρ x (fun k => hβ (k + 1)) hxs) hys
  exact ⟨y, hys, (updown H β n hE φ).1 hφ _ henv hy⟩

theorem adm_of_coll (n : Nat) (H : CumHierarchy) (hC : SigmaCollection n H) :
    SigmaAdmissible n H := by
  intro φ ρ a hφ hρ hfun
  obtain ⟨β, hβ⟩ := hC φ ρ a hφ hρ (fun x hx => (hfun x hx).imp fun y hy => hy.1)
  refine ⟨β, fun x y hx hy => ?_⟩
  obtain ⟨y', hy's, hy'⟩ := hβ x hx
  obtain ⟨y0, _, huniq⟩ := hfun x hx
  rw [huniq y hy, ← huniq y' hy']
  exact hy's

theorem iso_sat (H : CumHierarchy) (β : H.Idx) (π : H.Univ → H.Univ)
    (hinj : ∀ u v, π u = π v → u = v) (hmem : ∀ u v, H.mem (π u) (π v) ↔ H.mem u v)
    (himg : ∀ u, H.stage β (π u)) (hsurj : ∀ v, H.stage β v → ∃ u, π u = v) :
    ∀ (φ : SetForm) (ρ : Nat → H.Univ),
      SatFull H ρ φ ↔ SatStage H β (fun k => π (ρ k)) φ := by
  have hext : ∀ (ρ : Nat → H.Univ) (x : H.Univ),
      (fun k => π (extendEnv ρ x k)) = extendEnv (fun k => π (ρ k)) (π x) := by
    intro ρ x
    funext k
    cases k <;> rfl
  intro φ
  induction φ with
  | eq i j => intro ρ; exact ⟨fun h => congrArg π h, fun h => hinj _ _ h⟩
  | mem i j => intro ρ; exact (hmem _ _).symm
  | bot => intro ρ; exact Iff.rfl
  | imp φ ψ ihφ ihψ => intro ρ; exact imp_congr (ihφ ρ) (ihψ ρ)
  | bAll k φ ih =>
    intro ρ
    show (∀ x : H.Univ, H.mem x (ρ k) → SatFull H (extendEnv ρ x) φ) ↔
      (∀ x : H.Univ, H.stage β x → H.mem x (π (ρ k)) →
        SatStage H β (extendEnv (fun k => π (ρ k)) x) φ)
    constructor
    · intro h x' hx's hx'
      obtain ⟨x, rfl⟩ := hsurj x' hx's
      have h1 := (ih (extendEnv ρ x)).1 (h x ((hmem _ _).1 hx'))
      rw [hext] at h1
      exact h1
    · intro h x hx
      have h1 := h (π x) (himg x) ((hmem _ _).2 hx)
      rw [← hext] at h1
      exact (ih _).2 h1
  | bEx k φ ih =>
    intro ρ
    show (∃ x : H.Univ, H.mem x (ρ k) ∧ SatFull H (extendEnv ρ x) φ) ↔
      (∃ x : H.Univ, H.stage β x ∧ H.mem x (π (ρ k)) ∧
        SatStage H β (extendEnv (fun k => π (ρ k)) x) φ)
    constructor
    · rintro ⟨x, hx, h⟩
      have h1 := (ih (extendEnv ρ x)).1 h
      rw [hext] at h1
      exact ⟨π x, himg x, (hmem _ _).2 hx, h1⟩
    · rintro ⟨x', hx's, hx', h⟩
      obtain ⟨x, rfl⟩ := hsurj x' hx's
      rw [← hext] at h
      exact ⟨x, (hmem _ _).1 hx', (ih _).2 h⟩
  | all φ ih =>
    intro ρ
    show (∀ x : H.Univ, SatFull H (extendEnv ρ x) φ) ↔
      (∀ x : H.Univ, H.stage β x → SatStage H β (extendEnv (fun k => π (ρ k)) x) φ)
    constructor
    · intro h x' hx's
      obtain ⟨x, rfl⟩ := hsurj x' hx's
      have h1 := (ih (extendEnv ρ x)).1 (h x)
      rw [hext] at h1
      exact h1
    · intro h x
      have h1 := h (π x) (himg x)
      rw [← hext] at h1
      exact (ih _).2 h1
  | ex φ ih =>
    intro ρ
    show (∃ x : H.Univ, SatFull H (extendEnv ρ x) φ) ↔
      (∃ x : H.Univ, H.stage β x ∧ SatStage H β (extendEnv (fun k => π (ρ k)) x) φ)
    constructor
    · rintro ⟨x, h⟩
      have h1 := (ih (extendEnv ρ x)).1 h
      rw [hext] at h1
      exact ⟨π x, himg x, h1⟩
    · rintro ⟨x', hx's, h⟩
      obtain ⟨x, rfl⟩ := hsurj x' hx's
      rw [← hext] at h
      exact ⟨x, (ih _).2 h⟩

inductive U4 where
  | x : ℕ → U4
  | a : U4
  | a' : U4
  | b : ℕ → ℚ → U4
  | c : (i : ℕ) → (q : ℚ) → q ≠ (i : ℚ) → U4

def mem4 : U4 → U4 → Prop
  | .x _, .a => True
  | .a, .a' => True
  | .x i, .b j _ => i = j
  | .b i q, .c j r _ => i = j ∧ q = r
  | _, _ => False

def pm (N : ℕ) (q : ℚ) : ℚ := if q < N then q else N + (q - N) / (q - N + 1)

def stage4 (N : ℕ) : U4 → Prop
  | .x _ => True
  | .a => True
  | .a' => True
  | .b _ q => q < N + 1
  | .c i q _ => q < N + 1 ∧ q ≠ pm N (i : ℚ)

theorem pm_lt (N : ℕ) (q : ℚ) (h : q < N) : pm N q = q := by
  unfold pm
  rw [if_pos h]

theorem pm_ge (N : ℕ) (q : ℚ) (h : (N : ℚ) ≤ q) : pm N q = N + (q - N) / (q - N + 1) := by
  unfold pm
  rw [if_neg (not_lt.mpr h)]

theorem pm_ge_bounds (N : ℕ) (q : ℚ) (h : (N : ℚ) ≤ q) : (N : ℚ) ≤ pm N q ∧ pm N q < N + 1 := by
  rw [pm_ge N q h]
  have h1 : 0 ≤ q - N := by linarith
  have h2 : 0 < q - N + 1 := by linarith
  have h3 : 0 ≤ (q - N) / (q - N + 1) := div_nonneg h1 h2.le
  have h4 : (q - N) / (q - N + 1) < 1 := by
    rw [div_lt_one h2]
    linarith
  constructor <;> linarith

theorem pm_lt_succ (N : ℕ) (q : ℚ) : pm N q < N + 1 := by
  by_cases h : q < N
  · rw [pm_lt N q h]
    linarith
  · exact (pm_ge_bounds N q (not_lt.mp h)).2

theorem pm_inj (N : ℕ) (q q' : ℚ) (h : pm N q = pm N q') : q = q' := by
  by_cases h1 : q < N <;> by_cases h2 : q' < N
  · rw [pm_lt N q h1, pm_lt N q' h2] at h
    exact h
  · rw [pm_lt N q h1] at h
    have h3 := (pm_ge_bounds N q' (not_lt.mp h2)).1
    linarith
  · rw [pm_lt N q' h2] at h
    have h3 := (pm_ge_bounds N q (not_lt.mp h1)).1
    linarith
  · have h1' := not_lt.mp h1
    have h2' := not_lt.mp h2
    rw [pm_ge N q h1', pm_ge N q' h2'] at h
    have e : (q - N) / (q - N + 1) = (q' - N) / (q' - N + 1) := by linarith
    have p1 : q - N + 1 ≠ 0 := ne_of_gt (by linarith)
    have p2 : q' - N + 1 ≠ 0 := ne_of_gt (by linarith)
    rw [div_eq_div_iff p1 p2] at e
    linear_combination e

theorem pm_surj (N : ℕ) (r : ℚ) (h : r < N + 1) : ∃ q, pm N q = r := by
  by_cases h1 : r < N
  · exact ⟨r, pm_lt N r h1⟩
  · have h1' := not_lt.mp h1
    obtain ⟨s, hs⟩ : ∃ s : ℚ, s = r - N := ⟨_, rfl⟩
    have hs0 : 0 ≤ s := by linarith
    have hs1 : 0 < 1 - s := by linarith
    obtain ⟨t, ht⟩ : ∃ t : ℚ, t = s / (1 - s) := ⟨_, rfl⟩
    have ht0 : 0 ≤ t := by
      rw [ht]
      exact div_nonneg hs0 hs1.le
    have ht1 : t * (1 - s) = s := by
      rw [ht]
      exact div_mul_cancel₀ s (ne_of_gt hs1)
    refine ⟨N + t, ?_⟩
    rw [pm_ge N _ (by linarith)]
    have e2 : (N : ℚ) + t - N = t := by ring
    have e3 : t / (t + 1) = s := by
      rw [div_eq_iff (ne_of_gt (by linarith))]
      linear_combination ht1
    rw [e2, e3, hs]
    ring

theorem pm_nat_ne (N i : ℕ) (q : ℚ) (h : q ≠ (i : ℚ)) : pm N q ≠ (i : ℚ) := by
  intro e
  by_cases h1 : q < N
  · rw [pm_lt N q h1] at e
    exact h e
  · have h1' := not_lt.mp h1
    have hb := pm_ge_bounds N q h1'
    rw [e] at hb
    have hi : i = N := by
      have h3 : N ≤ i := by exact_mod_cast hb.1
      have h4 : i < N + 1 := by exact_mod_cast hb.2
      omega
    subst hi
    rw [pm_ge i q h1'] at e
    have h5 : (q - i) / (q - i + 1) = 0 := by linarith
    have h6 : q - (i : ℚ) + 1 ≠ 0 := ne_of_gt (by linarith)
    rcases div_eq_zero_iff.mp h5 with h7 | h7
    · exact h (by linarith)
    · exact h6 h7

theorem stage4_mono (N : ℕ) (u : U4) : stage4 N u → stage4 (N + 1) u := by
  cases u with
  | x i => intro _; trivial
  | a => intro _; trivial
  | a' => intro _; trivial
  | b i q =>
    intro h
    have h' : q < (N : ℚ) + 1 := h
    show q < ((N + 1 : ℕ) : ℚ) + 1
    push_cast
    linarith
  | c i q hq =>
    intro h
    have h' : q < (N : ℚ) + 1 ∧ q ≠ pm N (i : ℚ) := h
    show q < ((N + 1 : ℕ) : ℚ) + 1 ∧ q ≠ pm (N + 1) (i : ℚ)
    refine ⟨by push_cast; linarith [h'.1], ?_⟩
    by_cases hi : (i : ℚ) < ((N + 1 : ℕ) : ℚ)
    · rw [pm_lt _ _ hi]
      exact hq
    · have h3 := (pm_ge_bounds (N + 1) (i : ℚ) (not_lt.mp hi)).1
      push_cast at h3
      intro e
      rw [← e] at h3
      linarith [h'.1]

theorem stage4_mono_add (N k : ℕ) (u : U4) (h : stage4 N u) : stage4 (N + k) u := by
  induction k with
  | zero => exact h
  | succ k ih => exact stage4_mono (N + k) u ih

theorem trans4 (N : ℕ) (u v : U4) (h : mem4 u v) (hs : stage4 N v) : stage4 N u := by
  cases v with
  | x j => cases u <;> exact False.elim h
  | a => cases u <;> trivial
  | a' => cases u <;> trivial
  | b j r => cases u <;> trivial
  | c j r hr =>
    cases u with
    | b i q =>
      have h' : i = j ∧ q = r := h
      have hs' : r < (N : ℚ) + 1 ∧ r ≠ pm N (j : ℚ) := hs
      show q < (N : ℚ) + 1
      rw [h'.2]
      exact hs'.1
    | _ => exact False.elim h

theorem cover4 (u : U4) : ∃ N, stage4 N u := by
  cases u with
  | x i => exact ⟨0, trivial⟩
  | a => exact ⟨0, trivial⟩
  | a' => exact ⟨0, trivial⟩
  | b i q =>
    obtain ⟨N, hN⟩ := exists_nat_gt q
    exact ⟨N, show q < (N : ℚ) + 1 by linarith⟩
  | c i q hq =>
    obtain ⟨N, hN⟩ := exists_nat_gt (max q (i : ℚ))
    have h1 : q < (N : ℚ) := lt_of_le_of_lt (le_max_left q (i : ℚ)) hN
    have h2 : (i : ℚ) < (N : ℚ) := lt_of_le_of_lt (le_max_right q (i : ℚ)) hN
    refine ⟨N, show q < (N : ℚ) + 1 ∧ q ≠ pm N (i : ℚ) from ⟨by linarith, ?_⟩⟩
    rw [pm_lt N _ h2]
    exact hq

def rk4 : U4 → ℕ
  | .x _ => 0
  | .a => 1
  | .a' => 2
  | .b _ _ => 1
  | .c _ _ _ => 2

theorem wf4 : WellFounded mem4 := by
  have h : ∀ u v, mem4 u v → rk4 u < rk4 v := by
    intro u v h
    cases u <;> cases v <;>
      first | exact False.elim h | exact Nat.zero_lt_one | exact Nat.one_lt_two
  exact Subrelation.wf (fun {u v} huv => h u v huv) (InvImage.wf rk4 Nat.lt_wfRel.wf)

def pi4 (N : ℕ) : U4 → U4
  | .x i => .x i
  | .a => .a
  | .a' => .a'
  | .b i q => .b i (pm N q)
  | .c i q h => .c i (pm N q) (pm_nat_ne N i q h)

theorem c_congr (i : ℕ) (q q' : ℚ) (h : q ≠ (i : ℚ)) (h' : q' ≠ (i : ℚ)) (e : q = q') :
    U4.c i q h = U4.c i q' h' := by
  subst e
  rfl

theorem pi4_inj (N : ℕ) (u v : U4) (h : pi4 N u = pi4 N v) : u = v := by
  cases u <;> cases v <;>
    first
    | exact h
    | (injection h with h1 h2; rw [h1, pm_inj N _ _ h2])
    | (injection h with h1 h2; subst h1; exact c_congr _ _ _ _ _ (pm_inj N _ _ h2))
    | (injection h)

theorem pi4_mem (N : ℕ) (u v : U4) : mem4 (pi4 N u) (pi4 N v) ↔ mem4 u v := by
  cases u <;> cases v <;>
    first
    | exact Iff.rfl
    | exact and_congr Iff.rfl ⟨fun e => pm_inj N _ _ e, fun e => congrArg (pm N) e⟩

theorem pi4_stage (N : ℕ) (u : U4) : stage4 N (pi4 N u) := by
  cases u with
  | x i => trivial
  | a => trivial
  | a' => trivial
  | b i q => exact pm_lt_succ N q
  | c i q h => exact ⟨pm_lt_succ N q, fun e => h (pm_inj N _ _ e)⟩

theorem pi4_surj (N : ℕ) (v : U4) (h : stage4 N v) : ∃ u, pi4 N u = v := by
  cases v with
  | x i => exact ⟨.x i, rfl⟩
  | a => exact ⟨.a, rfl⟩
  | a' => exact ⟨.a', rfl⟩
  | b i r =>
    obtain ⟨q, rfl⟩ := pm_surj N r h
    exact ⟨.b i q, rfl⟩
  | c i r hr =>
    have h' : r < (N : ℚ) + 1 ∧ r ≠ pm N (i : ℚ) := h
    obtain ⟨q, hq⟩ := pm_surj N r h'.1
    subst hq
    have hqi : q ≠ (i : ℚ) := fun e => h'.2 (by rw [e])
    exact ⟨.c i q hqi, rfl⟩

theorem pi4_fix (N : ℕ) (u : U4) (h : stage4 N u) : pi4 (N + 1) u = u := by
  cases u with
  | x i => rfl
  | a => rfl
  | a' => rfl
  | b i q =>
    have hq : q < ((N + 1 : ℕ) : ℚ) := by
      push_cast
      exact h
    show U4.b i (pm (N + 1) q) = U4.b i q
    rw [pm_lt _ _ hq]
  | c i q hq0 =>
    have h' : q < (N : ℚ) + 1 ∧ q ≠ pm N (i : ℚ) := h
    have hq : q < ((N + 1 : ℕ) : ℚ) := by
      push_cast
      exact h'.1
    exact c_congr _ _ _ _ _ (pm_lt _ _ hq)

def H4 : CumHierarchy where
  Idx := ℕ
  Univ := U4
  mem := mem4
  stage := stage4
  trans_stage := trans4
  directed := fun β₁ β₂ => ⟨β₁ + β₂, fun u h => by
    rcases h with h | h
    · exact stage4_mono_add β₁ β₂ u h
    · rw [Nat.add_comm]
      exact stage4_mono_add β₂ β₁ u h⟩
  covering := cover4

theorem full4 : FullReflecting H4 := by
  intro φ ρ hb hs
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ k, stage4 N (ρ k) := hb
  have hfix : (fun k => pi4 (N + 1) (ρ k)) = ρ := funext fun k => pi4_fix N (ρ k) (hN k)
  have h := (iso_sat H4 (N + 1 : ℕ) (pi4 (N + 1)) (pi4_inj (N + 1)) (pi4_mem (N + 1))
    (pi4_stage (N + 1)) (pi4_surj (N + 1)) φ ρ).1 hs
  rw [hfix] at h
  exact ⟨(N + 1 : ℕ), fun k => stage4_mono N (ρ k) (hN k), h⟩

def phi0 : SetForm := .imp (.imp (.mem 1 0) (.ex (.mem 1 0))) .bot

theorem phi0_sigma2 : IsSigma 2 phi0 :=
  IsSigma.of_pi (IsPi.imp (IsSigma.imp (IsPi.of_delta0 trivial)
    (IsSigma.ex (IsSigma.of_delta0 trivial))) (IsPi.of_delta0 trivial))

theorem phi0_iff (H : CumHierarchy) (ρ : Nat → H.Univ) (x y : H.Univ) :
    SatFull H (extendEnv (extendEnv ρ x) y) phi0 ↔ (H.mem x y ∧ ¬ ∃ w, H.mem y w) := by
  show ((H.mem x y → ∃ w : H.Univ, H.mem y w) → False) ↔ _
  constructor
  · intro h
    exact ⟨by_contra fun hn => h fun hm => absurd hm hn, fun hw => h fun _ => hw⟩
  · rintro ⟨h1, h2⟩ h
    exact h2 (h h1)

theorem top4 (i : ℕ) (y : U4) (h1 : mem4 (.x i) y) (h2 : ¬ ∃ w, mem4 y w) :
    y = .b i (i : ℚ) := by
  cases y with
  | x j => exact False.elim h1
  | a => exact False.elim (h2 ⟨.a', trivial⟩)
  | a' => exact False.elim h1
  | b j q =>
    have hij : i = j := h1
    subst hij
    by_cases hq : q = (i : ℚ)
    · rw [hq]
    · exact False.elim (h2 ⟨.c i q hq, ⟨rfl, rfl⟩⟩)
  | c j q hq => exact False.elim h1

theorem top4' (i : ℕ) : mem4 (.x i) (.b i (i : ℚ)) ∧ ¬ ∃ w, mem4 (.b i (i : ℚ)) w := by
  refine ⟨(rfl : i = i), ?_⟩
  rintro ⟨w, hw⟩
  cases w with
  | c j r hr =>
    have hw' : i = j ∧ (i : ℚ) = r := hw
    obtain ⟨h1, h2⟩ := hw'
    subst h1
    exact hr h2.symm
  | _ => exact hw

theorem mem_a4 (u : U4) (h : mem4 u .a) : ∃ i, u = .x i := by
  cases u <;> first | exact ⟨_, rfl⟩ | exact False.elim h

theorem ncoll4 : ¬ SigmaCollection 2 H4 := by
  intro hC
  have hall : ∀ u : U4, mem4 u .a →
      ∃ y : U4, SatFull H4 (extendEnv (extendEnv (fun _ => U4.a) u) y) phi0 := by
    intro u hu
    obtain ⟨i, rfl⟩ := mem_a4 u hu
    exact ⟨.b i (i : ℚ), (phi0_iff H4 _ _ _).2 (top4' i)⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℕ, ∀ u : U4, mem4 u .a → ∃ y : U4, stage4 β y ∧
      SatFull H4 (extendEnv (extendEnv (fun _ => U4.a) u) y) phi0 :=
    hC phi0 (fun _ => U4.a) U4.a phi0_sigma2 ⟨(0 : ℕ), fun _ => trivial⟩ hall
  obtain ⟨y, hys, hy⟩ := hβ (.x (β + 1)) trivial
  have hy' := (phi0_iff H4 _ _ _).1 hy
  have e := top4 (β + 1) y hy'.1 hy'.2
  rw [e] at hys
  have h2 : ((β + 1 : ℕ) : ℚ) < (β : ℚ) + 1 := hys
  push_cast at h2
  exact lt_irrefl _ h2

theorem nadm4 : ¬ SigmaAdmissible 2 H4 := by
  intro hA
  have hfun : ∀ u : U4, mem4 u .a →
      ∃ y : U4, SatFull H4 (extendEnv (extendEnv (fun _ => U4.a) u) y) phi0 ∧
        ∀ y' : U4, SatFull H4 (extendEnv (extendEnv (fun _ => U4.a) u) y') phi0 → y' = y := by
    intro u hu
    obtain ⟨i, rfl⟩ := mem_a4 u hu
    refine ⟨.b i (i : ℚ), (phi0_iff H4 _ _ _).2 (top4' i), fun y' hy' => ?_⟩
    have h := (phi0_iff H4 _ _ _).1 hy'
    exact top4 i y' h.1 h.2
  obtain ⟨β, hβ⟩ : ∃ β : ℕ, ∀ u y : U4, mem4 u .a →
      SatFull H4 (extendEnv (extendEnv (fun _ => U4.a) u) y) phi0 → stage4 β y :=
    hA phi0 (fun _ => U4.a) U4.a phi0_sigma2 ⟨(0 : ℕ), fun _ => trivial⟩ hfun
  have h1 := hβ (.x (β + 1)) (.b (β + 1) ((β + 1 : ℕ) : ℚ)) trivial
    ((phi0_iff H4 _ _ _).2 (top4' (β + 1)))
  have h2 : ((β + 1 : ℕ) : ℚ) < (β : ℚ) + 1 := h1
  push_cast at h2
  exact lt_irrefl _ h2

theorem nelem4 (N : ℕ) : ¬ SigmaElemStage 1 H4 N := by
  intro hE
  obtain ⟨q0, hq0⟩ : ∃ q0 : ℚ, q0 = pm N ((N + 1 : ℕ) : ℚ) := ⟨_, rfl⟩
  have hq1 : q0 < (N : ℚ) + 1 := by
    rw [hq0]
    exact pm_lt_succ N _
  have hq2 : q0 ≠ ((N + 1 : ℕ) : ℚ) := by
    push_cast
    exact ne_of_lt hq1
  have hs : IsSigma 1 (.ex (.mem 1 0)) := IsSigma.ex (IsSigma.of_delta0 trivial)
  have henv : EnvInStage H4 N (fun _ => U4.b (N + 1) q0) := fun _ => hq1
  have h := hE (.ex (.mem 1 0)) (fun _ => U4.b (N + 1) q0) hs henv
  have hfull : SatFull H4 (fun _ => U4.b (N + 1) q0) (.ex (.mem 1 0)) :=
    ⟨.c (N + 1) q0 hq2, ⟨rfl, rfl⟩⟩
  obtain ⟨w, hws, hw⟩ : ∃ w : U4, stage4 N w ∧ mem4 (U4.b (N + 1) q0) w := h.2 hfull
  cases w with
  | c j r hr =>
    have hw' : N + 1 = j ∧ q0 = r := hw
    obtain ⟨h1, h2⟩ := hw'
    subst h1
    subst h2
    have hws' : q0 < (N : ℚ) + 1 ∧ q0 ≠ pm N ((N + 1 : ℕ) : ℚ) := hws
    exact hws'.2 hq0
  | _ => exact hw

theorem pi2_to_elem (H : CumHierarchy) (hP : PiReflecting 2 H) :
    SigmaElemPiReflecting 0 (0 + 2) H := by
  intro φ ρ hp hb hs
  obtain ⟨β, h1, h2⟩ := hP φ ρ hp hb hs
  exact ⟨β, h1, sigma0_elem H β, h2⟩

theorem main' : 
    (∀ (H : CumHierarchy) (β : H.Idx) (n : Nat),
      SigmaElemStage 0 H β ∧
      (SigmaElemStage n H β →
        (∀ φ ρ, IsSigma (n + 1) φ → EnvInStage H β ρ → SatStage H β ρ φ → SatFull H ρ φ) ∧
        (∀ φ ρ, IsPi (n + 1) φ → EnvInStage H β ρ → SatFull H ρ φ → SatStage H β ρ φ)) ∧
      (SigmaElemStage 1 H β ↔
        ∀ φ ρ, IsPi 1 φ → EnvInStage H β ρ → SatStage H β ρ φ → SatFull H ρ φ)) ∧
    (∀ (n : Nat) (H : CumHierarchy),
      SigmaElemPiReflecting n (n + 2) H →
      SigmaCollection (n + 1) H ∧ SigmaAdmissible (n + 1) H) ∧
    (∀ (H : CumHierarchy),
      PiReflecting 2 H → SigmaCollection 1 H ∧ SigmaAdmissible 1 H) ∧
    (∃ H : CumHierarchy,
      WellFounded H.mem ∧
      FullReflecting H ∧
      (∀ k : Nat, PiReflecting k H) ∧
      SigmaCollection 1 H ∧
      SigmaAdmissible 1 H ∧
      ¬ SigmaCollection 2 H ∧
      ¬ SigmaAdmissible 2 H ∧
      (∀ β : H.Idx, ¬ SigmaElemStage 1 H β) ∧
      ¬ SigmaElemPiReflecting 1 3 H)
    := by
  refine ⟨fun H β n => ⟨sigma0_elem H β, fun hE => ⟨fun φ ρ hs hρ => (updown H β n hE φ).1 hs ρ hρ,
    fun φ ρ hp hρ => (updown H β n hE φ).2 hp ρ hρ⟩, part1c H β⟩,
    fun n H hR => ⟨coll_of_refl n H hR, adm_of_coll _ H (coll_of_refl n H hR)⟩,
    fun H hP => ⟨coll_of_refl 0 H (pi2_to_elem H hP),
      adm_of_coll _ H (coll_of_refl 0 H (pi2_to_elem H hP))⟩,
    H4, wf4, full4, fun k φ ρ _ hb hs => full4 φ ρ hb hs, ?_, ?_, ncoll4, nadm4, nelem4, ?_⟩
  · exact coll_of_refl 0 H4 (pi2_to_elem H4 (fun φ ρ _ hb hs => full4 φ ρ hb hs))
  · exact adm_of_coll _ H4
      (coll_of_refl 0 H4 (pi2_to_elem H4 (fun φ ρ _ hb hs => full4 φ ρ hb hs)))
  · intro hR
    obtain ⟨β, _, hE, _⟩ := hR (.imp .bot .bot) (fun _ => U4.a)
      (IsPi.of_delta0 ⟨trivial, trivial⟩) ⟨(0 : ℕ), fun _ => trivial⟩ (fun h => h)
    exact nelem4 β hE

end OMA.MO431655

theorem OMA.solution : type_of% @OMA.S_mo_431655.main := by
  exact OMA.MO431655.main'
