import Q5Bounds.Q5.Lower.Frontend.CodeRowFlagCompare
import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailEncode

/-! # The five flag sites of the path scanner

The same two expression comparisons serve the root, the scan and
the three possible child positions. Passage to a later scope maps
every fixed numerical slot by the same substitution.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
open Q5Bounds.Q5.Lower Q5Bounds.Theory
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction
open MatrixEval (P)
open MatrixEval.RejectPath (flag)
open MP.Witness.Reach (Base)
open Trail (Stage Small Setup)
open Item1SchemaChallenge (sig)
open Strong (Pf pad)
variable {n m d e : Nat} {Γ : List (HF.Formula n)}
    {a l D M w L Z X r r' b i h j v x y : Fin n}
    {B : SortContext sig} {t : Stage B m} {ρ : Fin m → Fin n} {k : Nat}

open Trail (point root table origin path)
attribute [local irreducible] Stage.view Probe.bad
open Trail.Loaded (loaded after)

theorem limitOf (s : Setup Γ L Z X l D M w r r' b i h j v) : Limit Γ w D L :=
  ⟨s.bound.nl.enlarge (by decide) (by decide),s.nD.enlarge (by decide) (by decide),
   s.step.enlarge (by decide) (by decide),s.small.enlarge (by decide) (by decide)⟩

theorem valuesOf {Δ : List (HF.Formula m)} {f : Fin n → Fin m} {x : Fin m}
    (s : Setup Γ L Z X l D M w r r' b i h j v)
    (g : Force.extend f Γ Δ) (nx : Pf Δ (number x) 0) :
    Values Δ x (f l) (f w) (f D) (f M) :=
  ⟨pad nx (by decide),
    (DecoderArithmetic.Values.num g s.nl).enlarge (by decide) (by decide),
    (DecoderArithmetic.Values.num g s.nw).enlarge (by decide) (by decide),
    (DecoderArithmetic.Values.num g s.nD).enlarge (by decide) (by decide),
    (DecoderArithmetic.Values.num g s.nM).enlarge (by decide) (by decide),
    (DecoderArithmetic.Values.succMap g s.step).enlarge (by decide) (by decide)⟩

private theorem atPoint (L Z X l D M a : Fin n) :
    Registers point (Fin.cases a (Trail.table L Z X l D M)) 5 a l D M :=
  ⟨⟨.there (.there (.there .here)),rfl,rfl⟩,⟨.there (.there .here),rfl,rfl⟩,
    ⟨.there .here,rfl,rfl⟩,⟨.here,rfl,rfl⟩,by decide⟩

private theorem stepAt {u : Nat} (c : Registers t ρ k a l D M) (y : Fin n)
    (ne : k ≠ u) (hu : 4 < u) :
    Registers (t.push u) (Fin.cases y ρ) k a l D M :=
  ⟨c.len.push y (by omega), c.dividend.push y (by omega),c.factor.push y (by omega),
    c.index.push y ne,c.keep⟩

private theorem freshAt {u : Nat} (c : Registers t ρ k a l D M) (y : Fin n)
    (hu : 4 < u) (hu' : u ≠ 11) :
    Registers (t.push u) (Fin.cases y ρ) u y l D M := by
  refine ⟨c.len.push y (by omega),c.dividend.push y (by omega),c.factor.push y (by omega),
    ⟨.here,?_,rfl⟩,hu'⟩
  change MatrixEval.Limited.assign t.reg u u = _
  rw [MatrixEval.Limited.assign,if_pos rfl]
  rfl

private theorem atLoaded (L Z X l D M i h j v : Fin n) :
    Registers loaded (Probe.pack v j h i M D l L Z X) 8 v l D M :=
  freshAt (u:=8)
    (stepAt (u:=7) (stepAt (u:=6) (atPoint L Z X l D M i) h (by decide) (by decide))
      j (by decide) (by decide)) v (by decide) (by decide)

private theorem ready : Trail.Prepared point :=
  (((Trail.Prepared.start.push 2).push 3).push 4).push 5

private theorem loadedReady : Trail.Prepared loaded :=
  ((ready.push 6).push 7).push 8

private theorem atLoadedLimit (L Z X l D M i h j v : Fin n) :
    loaded.Limit (Probe.pack v j h i M D l L Z X) L :=
  ((((Trail.onPath L Z X l D M).push i 5).push h 6).push j 7).push v 8

theorem hit (ar : Arithmetic) (A : Base Γ) (s : Setup Γ L Z X l D M w r r' b i h j v) :
    Pf Γ (origin (flag 5) L Z X l D M r b) (2^239) := by
  have c := stepAt (u:=6) (atPoint L Z X l D M r) b (by decide) (by decide)
  have lim := ((Trail.onPath L Z X l D M).push r 5).push b 6
  have z : Values Γ r l w D M :=
    valuesOf (x:=r) s (Force.sameContext Γ) (s.line.root.enlarge (by decide) le_rfl)
  exact pad (report ar A c (ready.push 6) lim z (limitOf s) (pad s.marked (by decide)))
    (by decide)

theorem recoverAt (ar : Arithmetic) (A : Base Γ)
    (s : Setup Γ L Z X l D M w r r' b i h j v) : Trail.Recover Γ L Z X l D M w (2^239) := by
  intro m Δ f g y small mark
  have c := atPoint (f L) (f Z) (f X) (f l) (f D) (f M) y
  have lim := (Trail.onPath (f L) (f Z) (f X) (f l) (f D) (f M)).push y 5
  exact pad (read ar (A.map g) c ready lim (valuesOf s g small.num) mark) (by decide)

private theorem asLoaded (p : P) (L Z X l D M i h k v : Fin n) :
    Probe.bad p L Z X l D M i h k v = loaded.view (Probe.pack v k h i M D l L Z X) p := by
  unfold Probe.bad Stage.view
  rfl

theorem direct (ar : Arithmetic) (A : Base Γ)
    (s : Setup Γ L Z X l D M w r r' b i h j v)
    {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}
    (e : Force.extend g Γ Δ) (i h k v : Fin m) (nv : Pf Δ (number v) 0)
    (mark : Pf Δ (DecoderArithmetic.Path.point v (g l) (g M) (g w)) (2^55)) :
    Pf Δ (Probe.bad (flag 8) (g L) (g Z) (g X) (g l) (g D) (g M) i h k v) (2^234) := by
  rw [asLoaded]
  exact report ar (A.map e) (atLoaded (g L) (g Z) (g X) (g l) (g D) (g M) i h k v)
    loadedReady (atLoadedLimit ..) (valuesOf s e nv) ((limitOf s).map e) mark

theorem left (ar : Arithmetic) (A : Base Γ)
    (s : Setup Γ L Z X l D M w r r' b i h j v)
    {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}
    (e : Force.extend g Γ Δ) (i h k v x y : Fin m) (nx : Pf Δ (number x) 0)
    (mark : Pf Δ (DecoderArithmetic.Path.point x (g l) (g M) (g w)) (2^55)) :
    Pf Δ (after (flag 9) (g L) (g Z) (g X) (g l) (g D) (g M) i h k v x y) (2^234) := by
  have c := atLoaded (g L) (g Z) (g X) (g l) (g D) (g M) i h k v
  have lim := atLoadedLimit (g L) (g Z) (g X) (g l) (g D) (g M) i h k v
  have d := freshAt (u:=9) c x (by decide) (by decide)
  exact report ar (A.map e) (stepAt (u:=10) d y (by decide) (by decide))
    ((loadedReady.push 9).push 10) ((lim.push x 9).push y 10)
    (valuesOf s e nx) ((limitOf s).map e) mark

theorem right (ar : Arithmetic) (A : Base Γ)
    (s : Setup Γ L Z X l D M w r r' b i h j v)
    {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}
    (e : Force.extend g Γ Δ) (i h k v x y : Fin m) (ny : Pf Δ (number y) 0)
    (mark : Pf Δ (DecoderArithmetic.Path.point y (g l) (g M) (g w)) (2^55)) :
    Pf Δ (after (flag 10) (g L) (g Z) (g X) (g l) (g D) (g M) i h k v x y) (2^234) := by
  have c := atLoaded (g L) (g Z) (g X) (g l) (g D) (g M) i h k v
  have lim := atLoadedLimit (g L) (g Z) (g X) (g l) (g D) (g M) i h k v
  have d := freshAt (u:=9) c x (by decide) (by decide)
  exact report ar (A.map e) (freshAt (u:=10) d y (by decide) (by decide))
    ((loadedReady.push 9).push 10) ((lim.push x 9).push y 10)
    (valuesOf s e ny) ((limitOf s).map e) mark

end Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
end
