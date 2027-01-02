import OMAStatements.S_arxiv_1904_13284_c2

open CategoryTheory CategoryTheory.Limits
open OMA.S_arxiv_1904_13284_c2

namespace FrobeniusTransfer

variable {C D : Type 1} [Category.{0} C] [Category.{0} D]
  [Abelian C] [Abelian D] [HasDerivedCategory.{1} C] [HasDerivedCategory.{1} D]

/- 投射分解给出任意模的单项复形，再对任意无界复形逐项应用闭包性质。 -/
private theorem total [EnoughProjectives C] (P : ObjectProperty (DerivedCategory C))
    (hP : Localising C P)
    (hp : ∀ M : C, Projective M → P ((DerivedCategory.singleFunctor C 0).obj M))
    (X : DerivedCategory C) : P X := by
  obtain ⟨_, hr, _, build⟩ := hP
  have allMods (M : C) : P ((DerivedCategory.singleFunctor C 0).obj M) := by
    let R := projectiveResolution M
    have hR : P (DerivedCategory.Q.obj R.cochainComplex) := by
      refine build _ (fun i => hp _ inferInstance) ?_
      intro i hi
      have hz := R.cochainComplex.isZero_of_isStrictlyLE 0 (i + 1) (by omega)
      let e := kernelIsoOfEq (hz.eq_of_tgt (R.cochainComplex.d i (i + 1)) 0)
      exact hp _ (Projective.of_iso (e ≪≫ kernelZeroIsoSource).symm inferInstance)
    exact P.prop_of_iso ((asIso (DerivedCategory.Q.map R.π')) ≪≫
      (DerivedCategory.singleFunctorIsoCompQ C 0).symm.app M) hR
  let Q := DerivedCategory.Q (C := C)
  exact P.prop_of_iso (Q.objObjPreimageIso X)
    (build _ (fun _ => allMods _) (fun _ _ => allMods _))

/- 正合且保持直和的函子在导出范畴上拉回局部化子范畴。 -/
set_option maxHeartbeats 800000 in
private theorem pull [HasColimits C] (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] [PreservesColimits F]
    (P : ObjectProperty (DerivedCategory D)) (hP : Localising D P) :
    Localising C (P.inverseImage F.mapDerivedCategory) := by
  obtain ⟨ht, hr, sums, build⟩ := hP
  let T := F.mapHomologicalComplex (ComplexShape.up ℤ)
  let S := DerivedCategory.singleFunctor D 0
  refine ⟨inferInstance, ⟨fun r h => P.prop_of_retract (r.map F.mapDerivedCategory) h⟩, ?_, ?_⟩
  · intro ι J c hc h
    refine P.prop_of_iso (F.mapDerivedCategoryFactors.symm.app c.pt)
      (sums ι (J ⋙ T) (T.mapCocone c) (isColimitOfPreserves T hc) ?_)
    intro i
    exact P.prop_of_iso (F.mapDerivedCategoryFactors.app (J.obj i)) (h i)
  · intro K terms cycles
    refine P.prop_of_iso (F.mapDerivedCategoryFactors.symm.app K) (build (T.obj K) ?_ ?_)
    · intro i
      exact P.prop_of_iso ((F.mapDerivedCategorySingleFunctor 0).app (K.X i)) (terms i)
    · intro i hi
      exact P.prop_of_iso (((F.mapDerivedCategorySingleFunctor 0).app
        (kernel (K.d i (i + 1)))) ≪≫ S.mapIso (PreservesKernel.iso F (K.d i (i + 1))))
        (cycles i hi)

/- 双向伴随保证 F 正合、保持余积和内射对象。G 忠实使余单位为满态射，
   从而每个投射对象 M 都是 F(G(M)) 的直和项。 -/
set_option maxHeartbeats 800000 in
private theorem transfer [HasColimits C] [EnoughProjectives D]
    {F : C ⥤ D} {G : D ⥤ C} [G.Faithful] (a : F ⊣ G) (b : G ⊣ F)
    (h : GeneratedByInjectives C) : GeneratedByInjectives D := by
  have := a.isLeftAdjoint
  have := a.isRightAdjoint
  have := b.isLeftAdjoint
  have := b.isRightAdjoint
  have := F.additive_of_preserves_binary_products
  intro P hP hi
  have := hP.2.1
  have image (Y : DerivedCategory C) : P (F.mapDerivedCategory.obj Y) := by
    refine h _ (pull F P hP) ?_ Y
    intro I hI
    exact P.prop_of_iso ((F.mapDerivedCategorySingleFunctor 0).symm.app I)
      (hi _ (b.map_injective I hI))
  refine total P hP ?_
  intro M hM
  let ε := a.counit.app M
  let r : Retract M (F.obj (G.obj M)) :=
    ⟨Projective.factorThru (𝟙 M) ε, ε, Projective.factorThru_comp _ _⟩
  exact P.prop_of_retract (r.map (DerivedCategory.singleFunctor D 0))
    (P.prop_of_iso ((F.mapDerivedCategorySingleFunctor 0).app (G.obj M)) (image _))

open ModuleCat

/- 平凡扩张的两组对偶基为 (1, ε) 和 (ε, 1)。先在一般的左模记号下
   用这两组展开式构造伴随，最后应用到对环。 -/
variable {R S : Type} [Ring R] [Ring S] {f : R →+* S}

structure DualBasis (f : R →+* S) where
  e : S
  t : S →+ R
  one : t 1 = 0
  eps : t e = 1
  left (r : R) (s : S) : t (f r * s) = r * t s
  right (s : S) (r : R) : t (s * f r) = t s * r
  expand (s : S) : f (t (s * e)) + f (t s) * e = s
  expand' (s : S) : f (t (e * s)) + e * f (t s) = s

namespace DualBasis
variable (d : DualBasis f)
noncomputable section

def point (M : ModuleCat R) (m : M) : (coextendScalars f).obj M :=
  (CoextendScalars.equiv f M).symm
    { toFun := fun s : S => d.t s • m
      map_add' := fun x y : S => by
        change d.t (x + y) • m = d.t x • m + d.t y • m
        rw [map_add, add_smul]
      map_smul' := fun r (s : S) => by
        change d.t (f r * s) • m = r • d.t s • m
        rw [d.left, mul_smul] }

def unitMap (M : ModuleCat R) :
    M ⟶ (restrictScalars f).obj ((coextendScalars f).obj M) :=
  ofHom (X := M) (Y := (restrictScalars f).obj ((coextendScalars f).obj M))
    { toFun := d.point M
      map_add' := fun x y => by
        apply (CoextendScalars.equiv f M).injective
        refine LinearMap.ext (fun (s : S) => ?_)
        exact smul_add (d.t s) x y
      map_smul' := fun r x => by
        apply (CoextendScalars.equiv f M).injective
        refine LinearMap.ext (fun (s : S) => ?_)
        change d.t s • r • x = d.t (s * f r) • x
        rw [d.right, mul_smul] }

theorem expandMap (M : ModuleCat R) (q : (coextendScalars f).obj M) (s : S) :
    q s = d.t (s * d.e) • q (1 : S) + d.t s • q d.e := by
  let l := CoextendScalars.equiv f M q
  have hs : (s : (restrictScalars f).obj (of S S)) =
      d.t (s * d.e) • (show (restrictScalars f).obj (of S S) from (1 : S)) +
        d.t s • (show (restrictScalars f).obj (of S S) from d.e) := by
    change s = f (d.t (s * d.e)) * 1 + f (d.t s) * d.e
    rw [mul_one, d.expand]
  exact (congrArg l hs).trans (by rw [map_add, map_smul, map_smul])

def evalMap (N : ModuleCat S) :
    (coextendScalars f).obj ((restrictScalars f).obj N) ⟶ N :=
  ofHom (X := (coextendScalars f).obj ((restrictScalars f).obj N)) (Y := N)
    { toFun := fun q => (q d.e : N) + d.e • (q (1 : S) : N)
      map_add' := fun x y => by
        change ((x d.e : N) + y d.e) + d.e • ((x (1 : S) : N) + y (1 : S)) = _
        rw [smul_add, add_add_add_comm]
        rfl
      map_smul' := fun s q => by
        let v : S → N := fun x => q x
        have hv (x : S) : v x = f (d.t (x * d.e)) • v 1 + f (d.t x) • v d.e :=
          d.expandMap _ q x
        change v (d.e * s) + d.e • v (1 * s) = s • (v d.e + d.e • v 1)
        rw [one_mul, hv (d.e * s), hv s]
        rw [smul_add, add_add_add_comm, ← mul_smul, ← mul_smul,
          ← add_smul, ← add_smul, mul_assoc, d.expand', d.expand', mul_smul,
          smul_add, add_comm] }

def adj : coextendScalars f ⊣ restrictScalars f :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := d.unitMap
          naturality := by
            intro X Y g
            ext x
            apply (CoextendScalars.equiv f Y).injective
            refine LinearMap.ext (fun (s : S) => ?_)
            exact (map_smul g.hom (d.t s) x).symm }
      counit :=
        { app := d.evalMap
          naturality := by
            intro X Y g
            apply ModuleCat.hom_ext
            refine LinearMap.ext (fun (q : (coextendScalars f).obj ((restrictScalars f).obj X)) => ?_)
            let v : S → X := fun x => q x
            change g.hom (v d.e) + d.e • g.hom (v 1) = g.hom (v d.e + d.e • v 1)
            rw [map_add, map_smul] }
      left_triangle := by
        apply NatTrans.ext
        funext M
        apply ModuleCat.hom_ext
        refine LinearMap.ext (fun (q : (coextendScalars f).obj M) => ?_)
        apply (CoextendScalars.equiv f M).injective
        refine LinearMap.ext (fun (s : S) => ?_)
        change d.t s • q d.e + d.t (s * d.e) • q (1 : S) = q s
        rw [add_comm]
        exact (d.expandMap M q s).symm
      right_triangle := by
        apply NatTrans.ext
        funext N
        apply ModuleCat.hom_ext
        refine LinearMap.ext (fun (y : N) => ?_)
        change f (d.t d.e) • (y : N) + d.e • f (d.t 1) • (y : N) = y
        rw [d.eps, d.one, map_one, map_zero, zero_smul, smul_zero, add_zero, one_smul] }

include d in
theorem faithful : (coextendScalars.{0,0,0} f).Faithful where
  map_injective {M N} g h eq := by
    ext m
    have he := congrArg (fun k : (coextendScalars f).obj M ⟶ (coextendScalars f).obj N =>
      k (d.point M m) d.e) eq
    change g (d.t d.e • m) = h (d.t d.e • m) at he
    rwa [d.eps, one_smul] at he

end
end DualBasis

open TrivSqZeroExt MulOpposite

private def trivialBasis (A : Type) [Ring A] : DualBasis (inlHom A A).op where
  e := op (inr 1)
  t :=
    { toFun := fun s => op s.unop.snd
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  one := rfl
  eps := rfl
  left r s := by
    apply unop_injective
    change (s.unop * inl r.unop).snd = s.unop.snd * r.unop
    simp
  right s r := by
    apply unop_injective
    change (inl r.unop * s.unop).snd = r.unop * s.unop.snd
    simp
  expand s := by
    apply unop_injective
    change inl (inr 1 * s.unop).snd + inr 1 * inl s.unop.snd = s.unop
    rw [inr_mul_inl]
    change inl (inr 1 * s.unop).snd + inr (1 * s.unop.snd) = s.unop
    have h : ((inr (1 : A) : TrivSqZeroExt A A) * s.unop).snd = s.unop.fst := by simp
    rw [one_mul, h]
    exact inl_fst_add_inr_snd_eq s.unop
  expand' s := by
    apply unop_injective
    change inl (s.unop * inr 1).snd + inl s.unop.snd * inr 1 = s.unop
    rw [inl_mul_inr]
    change inl (s.unop * inr 1).snd + inr (s.unop.snd * 1) = s.unop
    have h : (s.unop * (inr (1 : A) : TrivSqZeroExt A A)).snd = s.unop.fst := by simp
    rw [mul_one, h]
    exact inl_fst_add_inr_snd_eq s.unop

set_option maxHeartbeats 800000 in
private theorem extension (B A : Type) [Ring B] [Ring A] (g : B →+* A)
    (hg : Nonempty (coextendScalars.{0,0,0} g.op ⊣ restrictScalars.{0} g.op)) :
    (InjectivesGenerate B → InjectivesGenerate A) ∧
    ((coextendScalars.{0,0,0} g.op).Faithful → InjectivesGenerate A → InjectivesGenerate B) := by
  let := HasDerivedCategory.standard (RightMod B)
  let := HasDerivedCategory.standard (RightMod A)
  obtain ⟨a⟩ := hg
  have b := restrictCoextendScalarsAdj.{0,0,0} g.op
  exact ⟨transfer a b, fun _ => transfer b a⟩

end FrobeniusTransfer

open FrobeniusTransfer

theorem OMA.solution : type_of% @OMA.S_arxiv_1904_13284_c2.main := by
  refine ⟨extension, ?_⟩
  intro A _
  let d := trivialBasis A
  obtain ⟨up, down⟩ := extension A (TrivSqZeroExt A A) (TrivSqZeroExt.inlHom A A) ⟨d.adj⟩
  exact ⟨up, down d.faithful⟩
