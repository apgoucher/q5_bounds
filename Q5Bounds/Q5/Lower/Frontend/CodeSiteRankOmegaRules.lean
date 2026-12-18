import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankTrans
import Q5Bounds.Q5.Lower.Frontend.CodeForcedUniqueDecide
import Q5Bounds.Q5.Lower.Frontend.CodeForcedUniqueSeed

import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankBoundary
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTarget
import Q5Bounds.Q5.Lower.Frontend.CodeCollectBounds
import Q5Bounds.Q5.Lower.Frontend.CodeFamilyChoose
import Q5Bounds.Q5.Lower.Frontend.CodeCheckTag

/-! # Collect the ranks of the tags of the checked numbers

For each number the tag of its check has a unique value.  We only
collect ordinal bounds on those values, so we do not choose graphs or
selectors simultaneously. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done level)
open Force (Pf K T Site named get ap pad carry comp)
open Decide
open Decide.CheckSeparation (describe takeTest useFilter carryDescription)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {W κ L b M U x y c p : Fin n} {q : HF.Formula n}
open Q5Bounds.Frontend.SetProof.Order Order.Compose
open GraphKit.Orders (inLevelF dep_in)
open CollectBounds (atPair below Collected)
open Force (checkAt)
open Decide.CheckSeparation
variable {S z β i j C : Fin n}
attribute [local irreducible] checkAt

namespace NameBound

def tags (y i : Fin n) := ex (andF (Graph.tag y.succ 0) (bounded 0 i.succ))
def test (x i : Fin n) := ex (andF (checkAt 0 x.succ) (tags 0 i.succ))
def R := test (0 : Fin 2) 1

theorem tagsMap (f : Fin n → Fin m) : rename f (tags y i) = tags (f y) (f i) := by
  simp only [tags, Line.rename_ex, Line.rename_and, Graph.tagMap, renBounded]
  rfl

theorem testMap (f : Fin n → Fin m) : rename f (test x i) = test (f x) (f i) := by
  simp only [test, Line.rename_ex, Line.rename_and, renCheck, tagsMap]
  rfl

theorem atTest (σ : Fin 0 → Fin n) : atPair (k:=0) R σ x i = test x i := by
  rw [atPair, R, testMap]
  rfl

theorem size : depth R ≤ 300 := by
  have s : depth GraphKit.Checks.formula ≤ 250 := by
    rw [GraphKit.Checks.formula,depth_rename]
    decide +kernel
  have u : depth (Graph.tag (1 : Fin 4) 0) ≤ 60 := by decide +kernel
  have v := boundedDepth (0 : Fin 4) 3
  change depth (ex (andF (checkAt 0 (1 : Fin 3))
    (ex (andF (Graph.tag 1 0) (bounded 0 3))))) ≤ 300
  rw [depth_ex,depth_and,checkAt,depth_rename,depth_ex,depth_and]
  omega

theorem put (ch : Pf Γ (checkAt y x) 24) (t : Pf Γ (Graph.tag y z) 24)
    (p : Pf Γ (bounded z i) 24) : Pf Γ (test x i) 96 := by
  have s : depth (test x i) ≤ 430 := by
    rw [← atTest Fin.elim0,atPair,depth_rename]
    exact size.trans (by decide)
  have g : Goal Γ (tags y i) 60 := by
    refine Goal.witness (d:=48) (P:=andF (Graph.tag y.succ 0) (bounded 0 i.succ)) z ?_
    rw [Line.rename_and,Graph.tagMap,renBounded]
    exact (done t).leftRight (done p)
  have r : Goal Γ (test x i) 96 := by
    refine Goal.witness (d:=84) (P:=andF (checkAt 0 x.succ) (tags 0 i.succ)) y ?_
    rw [Line.rename_and,renCheck,tagsMap]
    exact (done ch).leftRight g
  exact r s

set_option maxHeartbeats 270000 in
theorem transfer (a : Family.Laws Γ) (l : Rank.Layer Γ β)
    (ch : Pf Γ (checkAt y x) 24) (t : Pf Γ (Graph.tag y z) 24)
    (sl : Pf Γ (.mem i β) 24) {v r : Fin n}
    (c' : Pf Γ (checkAt v x) 24) (t' : Pf Γ (Graph.tag v r) 24)
    (b' : Pf Γ (bounded r i) 24) : Pf Γ (inLevelF z β) (2^244) := by
  have e := CheckUnique.useClaim (a:=x) (y:=y) (z:=v) (a.agree x) (pad ch (by decide)) (pad c' (by decide))
  have g := Graph.tagAgreement a.nums (Graph.moveTag a.nums.eq e t) t'
  have h := fromLower l.ground l.ordinal l.existsLevel (lowerOfBound sl b')
  exact pad ((CheckRank.move (x:=z) a.nums.eq h).inlineProof g) (by decide)

end NameBound

def omegaRules := CollectBounds.rules (k:=0) NameBound.R (by decide) NameBound.size
/-! # A check selected by the bound has the original tag -/

namespace NameBound

private theorem retag (a : Family.Laws Γ) (l : Rank.Layer Γ β)
    (ch : Pf Γ (checkAt y x) 24) (t : Pf Γ (Graph.tag y z) 24)
    (sl : Pf Γ (.mem i β) 24) {v : Fin n}
    (c' : Pf Γ (checkAt v x) 24) (h : Hit Γ (tags v i) 24) :
    Pf Γ (inLevelF z β) (2^244+48) := by
  let P := andF (Graph.tag v.succ 0) (bounded 0 i.succ)
  have e := added P Γ
  have u := carry e t
  rw [Graph.tagMap] at u
  unfold tags at h
  refine h.elim (e:=2^244) ?_ (small (dep_in ..))
  rw [renIn]
  exact done (transfer (a.map e) (l.map e) (carryCheck e ch) u (carry e sl)
    (carryCheck e c') h.opened.left.pf h.opened.right.pf)

private theorem recover (a : Family.Laws Γ) (l : Rank.Layer Γ β)
    (ch : Pf Γ (checkAt y x) 24) (t : Pf Γ (Graph.tag y z) 24)
    (sl : Pf Γ (.mem i β) 24) (h : Hit Γ (test x i) 24) :
    Pf Γ (inLevelF z β) (2^244+96) := by
  let P := andF (checkAt 0 x.succ) (tags 0 i.succ)
  have e := added P Γ
  have u := carry e t
  rw [Graph.tagMap] at u
  unfold test at h
  refine h.elim (e:=2^244+48) ?_ (small (dep_in ..))
  rw [renIn]
  exact done (retag (a.map e) (l.map e) (carryCheck e ch) u (carry e sl)
    h.opened.left.pf h.opened.right)

theorem realign (a : Family.Laws Γ) (l : Rank.Layer Γ β)
    (ch : Pf Γ (checkAt y x) 24) (t : Pf Γ (Graph.tag y z) 24)
    {σ : Fin 0 → Fin n} (b : Pf Γ (below (k:=0) R σ β x) (2^231)) :
    Pf Γ (inLevelF z β) (2^244+144) := by
  let P := andF (.mem 0 β.succ) (test x.succ 0)
  have e := added P Γ
  have u := carry e t
  rw [Graph.tagMap] at u
  have h := Hit.mk b ((CollectBounds.belowSize size σ β x).trans (by decide))
  rw [CollectBounds.below, atTest] at h
  refine h.elim (e:=2^244+96) ?_ (small (dep_in ..))
  rw [renIn]
  exact done (recover (a.map e) (l.map e) (carryCheck e ch) u h.opened.left.pf h.opened.right)

end NameBound
/-! # The check of the entire set of numbers lies below the target cutoff

The tags chosen in the family are in the lower level individually.
For each tag we can recover its ground number by opening the two
filters. The common bound on solutions of the two-place test then
puts every such tag in a single intermediate level. -/

namespace NameBound
variable {σ : Fin 0 → Fin n}

private theorem applyBound (a : Family.Laws Γ) (l : Rank.Layer Γ β)
    (layer : Rank.Layer Γ W) (col : Collected Γ R σ W κ β)
    (ch : Pf Γ (checkAt y x) 24) (t : Pf Γ (Graph.tag y z) 24)
    (m : Pf Γ (.mem x W) 24) (r : Pf Γ (.mem i κ) 24)
    (b : Pf Γ (bounded z i) 24) : Pf Γ (inLevelF z β) (2^244+144) := by
  have u := put ch t b
  have h := Force.addContext Γ (test x i)
  have v := layer.contains m
  have selected := col h x i (pad (Order.extra _ v) (by decide)) (Order.extra _ r)
    (by rw [atTest]; exact get List.mem_cons_self)
  exact realign a l ch t (pad (selected.inlineProof u) (by decide))

private theorem byCheck (a : Family.Laws Γ) (l : Rank.Layer Γ β)
    (layer : Rank.Layer Γ W) (col : Collected Γ R σ W κ β)
    (top : CheckRank.Frame Γ κ L) (m : Pf Γ (.mem z L) 51)
    (ch : Pf Γ (checkAt y x) 24) (t : Pf Γ (Graph.tag y z) 24)
    (u : Pf Γ (.mem x W) 24) : Pf Γ (inLevelF z β) (2^244+192) := by
  have b := (top.values.character z).left.ap m
  unfold lowerBound at b
  let e := added (andF (.mem 0 κ.succ) (bounded z.succ 0)) Γ
  have g := carry e t
  rw [Graph.tagMap] at g
  refine b.elim (e:=2^244+144) ?_ (small (dep_in ..))
  rw [renIn]
  exact done (applyBound (a.map e) (l.map e) (layer.map e) (col.map e)
    (carryCheck e ch) g (carry e u) b.opened.left.pf b.opened.right.pf)

private theorem byValue (a : Family.Laws Γ) (l : Rank.Layer Γ β)
    (layer : Rank.Layer Γ W) (col : Collected Γ R σ W κ β)
    (top : CheckRank.Frame Γ κ L) (m : Pf Γ (.mem z L) 51)
    (v : Pf Γ (describe .values L W W S) 0)
    (u : Pf Γ (.mem y S) 24) (t : Pf Γ (Graph.tag y z) 24) :
    Pf Γ (inLevelF z β) (2^244+240) := by
  let P := andF (.mem 0 W.succ) (checkAt y.succ 0)
  have b : Hit Γ (ex P) 51 := ⟨takeTest v u,(valueDepth W y).le.trans (by decide)⟩
  let e := added P Γ
  have g := carry e t
  rw [Graph.tagMap] at g
  refine b.elim (e:=2^244+192) ?_ (small (dep_in ..))
  rw [renIn]
  exact done (byCheck (a.map e) (l.map e) (layer.map e) (col.map e)
    (top.map e) (carry e m) b.opened.right.pf g b.opened.left.pf)

private theorem byTag (a : Family.Laws Γ) (l : Rank.Layer Γ β)
    (layer : Rank.Layer Γ W) (col : Collected Γ R σ W κ β)
    (top : CheckRank.Frame Γ κ L)
    (v : Pf Γ (describe .values L W W S) 0)
    (u : Pf Γ (describe .tags L S S C) 0) (m : Pf Γ (.mem z C) 0) :
    Pf Γ (inLevelF z β) (2^244+288) := by
  let P := andF (.mem 0 S.succ) (Graph.tag 0 z.succ)
  have b : Hit Γ (ex P) 51 := ⟨takeTest u m,(taggedDepth S z).le.trans (by decide)⟩
  let e := added P Γ
  refine b.elim (e:=2^244+240) ?_ (small (dep_in ..))
  rw [renIn]
  exact done (byValue (a.map e) (l.map e) (layer.map e) (col.map e)
    (top.map e) (carry e (takeBound u m)) (carryDescription e v)
    b.opened.left.pf b.opened.right.pf)

theorem bound (a : Family.Laws Γ) (laws : Order.Compose.Joint.Ordinals.Inputs Γ)
    (paid : GroundRules.Ready Γ omegaRules)
    (top : CheckRank.Frame Γ κ L) (lo : Pf Γ (.mem W κ) 24)
    (v : Pf Γ (describe .values L W W S) 0)
    (u : Pf Γ (describe .tags L S S C) 0) : Pf Γ (.mem C L) (2^245) := by
  refine pad (CollectBounds.collect (k:=0) (R:=R) (σ:=Fin.elim0)
    (d:=2^244+512) (by decide) size paid laws a.nums.eq a.pair top lo lo
    (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f e β high _ col
  have g := added (.mem 0 (f C).succ) Δ
  have h := comp e g
  have j := top.map h
  have p := byTag (z:=0) (a.map h) (j.below (carry g high)) (j.below (carry h lo))
    (col.map g) j (carryDescription h v) (carryDescription h u) (get List.mem_cons_self)
  have r := (done p).imp.all (small (boundedDepth (f C) β))
  exact pad ((top.map e).into high r) (by decide)

end NameBound
/-! # The name of omega, its check law and its lower-level bound -/
open Prepared.Bearing.HeadSite (expanded)
open Measure.Pinned (targetSite)
open Order.Compose.Joint.Ordinals (headClosed)
open private setupLaws from Q5Bounds.Q5.Lower.Frontend.CodeSetupFacts
open private Prepared.Bearing.HeadSite.Five.ordinalRule from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseFour
open Force (checkAt)
variable {α : Fin 19 → Fin n}

set_option maxHeartbeats 320000 in
theorem withOmega (paid : ∀ r ∈ omegaRules, closedAtInput r.sentence ∈ Ω)
    (e : Force.extend α (expanded (target (site Ω))) Γ)
    (u : Universe Γ α U W M) (size : price q + 64 ≤ K)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ C, Inside Δ (targetSite (f ∘ α)) (f (α 12)) C (2^245) →
        Pf Δ (checkAt C (f W)) (2^245) → Pf Δ (rename f q) d) :
    Pf Γ q (d+16384) := by
  let Λ := Prepared.Bearing.HeadSite.Five.initial (site Ω)
  have h := comp (Select.headExtension (setupTheory Λ)) e
  have k := (setupLaws Λ).map h
  have s := setupSeparation Λ
  have c := (headClosed (setupTheory Λ)).map e
  have left := Prepared.Bearing.HeadSite.Five.ordinalRule (r:=GroundRules.left) (endowed Ω) (.tail _ List.mem_cons_self)
  have right := Prepared.Bearing.HeadSite.Five.ordinalRule (r:=GroundRules.right) (endowed Ω) (.tail _ (.tail _ List.mem_cons_self))
  have laws : Order.Compose.Joint.Ordinals.Inputs Γ :=
    ⟨u.data.low.ground,c _ (setupExt _),c _ (setupKept left),c _ (setupKept right)⟩
  have reg : GroundRules.Ready Γ omegaRules :=
    fun r i => c _ (setupKept (Prepared.Bearing.HeadSite.Five.keptInitial (Lookup.retained (.tail _ (.tail _ (paid _ i))))))
  refine pad (useFilter (e:=d+128) (s.valuesAt c (α 12) W) size ?_) (by omega)
  intro _ i values
  have sz : price (rename Fin.succ q) + 64 ≤ K := by rw [price,depth_rename]; exact size
  refine pad (useFilter (e:=d+64) (s.graphAt (c.map i) M.succ W.succ (α 12).succ) sz ?_) (by omega)
  intro _ j graph
  have sk : price (rename Fin.succ (rename Fin.succ q)) + 64 ≤ K := by
    rw [price,depth_rename]; exact sz
  refine pad (useFilter (e:=d) (s.tagsAt (c.map (comp i j)) (α 12).succ.succ 1) sk ?_) (by omega)
  intro _ l tags
  rw [Line.rename_comp,Line.rename_comp]
  have m := comp (comp i j) l
  have A := u.data.map m
  have K' := k.map m
  have v := carryDescription (comp j l) values
  have tab := carryDescription l graph
  have cov := Family.coverage K' A.low A.nums s (c.map m)
  have bound : FamilyGraph.PairBound _ M.succ.succ.succ W.succ.succ.succ (α 12).succ.succ.succ :=
    CheckRank.atFamily A
  have good := FamilyGraph.build K'.nums.eq K'.pair bound tab (pad A.nums (by decide)) cov
  have ck := Family.check K' A.low A.nums cov v tags good bound tab
  have live := Family.live K' A cov v tags
  have low := NameBound.bound K' (laws.map m) (reg.map m) A.low A.small v tags
  exact body m 0 ⟨low,pad live (by decide)⟩ (pad ck (by decide))
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end

/-! # The checked family forces only numerical members

Below a putative counterexample decide the member by an actual check.
Its ground index supplies numericity, and forced equality transfers it
to the original name in the very same condition. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done level)
open Force (Pf K T Site named get ap pad carry comp)
open Decide
open Decide.CheckSeparation (describe takeTest useFilter carryDescription)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {W κ L b M U x y c p : Fin n} {q : HF.Formula n}

open Force
open Atoms.EqLogic (memAt eqAt)
attribute [local irreducible] Force.tr Force.checkAt
variable {C a : Fin n}
namespace FamilyName

private theorem decoded (r : FamilyRules Γ w C W) : Decoder Γ w C := by
  intro m Δ f i t y v act
  have u := r.map i
  exact openLabel u.checks.live u.nums
    (pad (Graph.decode u.ground.eq (pad u.check (by decide)) act) (by decide))

private theorem numberSmall : depth (number (0 : Fin 1)) ≤ 1000 := by decide +kernel

private theorem nameNumber (k : Numericity.Facts Γ w) (v : Pf Γ (Force.valid w p) T)
    (na : Pf Γ (number a) T) (ch : Pf Γ (checkAt y a) T) (ly : Pf Γ (named w y) T) :
    Pf Γ (Decide.numeric w p y) (2^250+100) := by
  let D := Force.valid w p :: Γ
  have r : Numericity.Facts D w := k.map (addContext Γ _)
  have u := Numericity.run (p:=p) r.data r.closed r.cases (get List.mem_cons_self) r.law
  have s := Numericity.claimDepth (w.map Fin.succ) p.succ 0
  have h := (u.allE a).enlarge (max_le le_rfl (Numericity.room (by rw [depth]; omega))) le_rfl
  rw [Numericity.renClaim] at h
  change Pf D (Numericity.claim w p a) (2^250+17+2) at h
  have b := Numericity.atDepth (w.map Fin.succ) p.succ a.succ 0
  have i := ((ap h (Order.extra _ na)).allE y).enlarge
    (max_le le_rfl (Numericity.room (by rw [depth]; omega))) le_rfl
  rw [Numericity.renAt] at i
  have z := ap (ap i (Order.extra _ ch)) (Order.extra _ ly)
  change Pf D (Decide.numeric w p y) _ at z
  apply (v.cut z).enlarge _ (by decide)
  have a := numericDepth w p y
  simp only [price,depth,Force.valid,K]; omega

private theorem moveNumber (k : Numericity.Facts Γ w) (v : Pf Γ (Force.valid w p) T)
    (lx : Pf Γ (named w x) T) (ly : Pf Γ (named w y) T) (e : Pf Γ (eqAt w p x y) T)
    (u : Pf Γ (Decide.numeric w p y) (2^250+100)) :
    Pf Γ (Decide.numeric w p x) (2^250+101) := by
  have h := pad v (Nat.le_add_right T 64)
  have eqs : Congruence Γ w := k.data.congruence
  have a := Congruence.relate (σ:=fun _ : Fin 1 => x) (τ:=fun _ => y) eqs h
    (fun _ => pad lx (by decide)) (fun _ => pad ly (by decide)) (fun _ => pad e (by decide))
  have t := a.flip.transfer k.data.order eqs le_rfl h (numberSmall.trans (by decide))
  exact pad (ap t u) (by have := numberSmall; omega)

theorem fromFamily (k : Numericity.Facts Γ w) (r : FamilyRules Γ w C W)
    (v : Pf Γ (Force.valid w p) 512) (lx : Pf Γ (named w x) 512) (h : Pf Γ (memAt w p x C) 512) :
    Pf Γ (Decide.numeric w p x) (2^250+90000) := by
  refine pad (smallStable (σ:=fun _ : Fin 1 => x) (d:=2^250+1024) k.data.order v numberSmall ?_)
    (by decide)
  refine pad (belowI (a:=N (number 0)) (b:=.bot) (d:=2^250+500)
    (by simp only [depth]; have := numberSmall; unfold B; omega) ?_) (by decide)
  intro m Δ f i q vq l no
  have s := k.map i
  have u := down (a:=.mem 0 1) (σ:=two (f x) (f C)) s.data.order (by decide)
    (pad (carryValid i v) (by decide)) (pad vq (by decide)) (pad l (by decide))
    (Foundation.carryMem i h)
  have pick := Decide.fromMember s.data.order (decoded (r.map i)) vq (pad u (by decide))
  unfold tr
  refine pad (openDecision (goal:=.bot) (d:=2^250+110) (of_decide_eq_true rfl) pick ?_) (by decide)
  intro l' Θ g j a y t vt edge na ck ly eq
  have F := s.map j
  have z := nameNumber F vt na ck ly
  have t' := moveNumber F vt (pad (carry (comp i j) lx) (by decide)) ly eq z
  have sm : depth (N (number (0 : Fin 1))) ≤ B+4 := by
    simp only [depth]; have := numberSmall; unfold B; omega
  have bad := Force.mp sm (carryTr j no) (pad vt (by decide)) (pad edge (by decide)) t'
  unfold tr at bad
  exact pad bad (by decide)

open private LaverWA0.VonNeumannArithmetic.inductiveSet from Q5Bounds.Theory.VonNeumannArithmetic
open private Line.omegaF from Q5Bounds.Q5.Lower.Frontend.CodeRegion
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof
open private Line.rename_number from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
variable {α : Fin 19 → Fin n}

open private atomicAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankTrans

def allMembers : HF.Formula 2 := .all (Superhuge.both (.mem 0 1) (number 0))
def spec : HF.Formula 2 := andF (.mem 0 1) (andF ind allMembers)

private theorem numAt (σ : Fin 3 → Fin n) (w : Site n) (p : Fin n) :
    tr w p σ (number 0) = Decide.numeric w p (σ 0) := by
  have e := Force.trRename (σ:=σ) (w:=w) (p:=p)
    (fun _ : Fin 1 => (0 : Fin 3)) (number 0)
  rw [Line.rename_number] at e
  exact e

private theorem members (k : Numericity.Facts Γ w) (r : FamilyRules Γ w C W)
    (live : Pf Γ (named w C) (2^245)) (v : Pf Γ (Force.valid w p) 512)
    (U : Fin n) : Pf Γ (tr w p (env C U) allMembers) (2^250+120000) := by
  have family : InductiveAt Γ w C := forceInd successorLaw r.checks.data r.zero r.step
  unfold allMembers
  refine pad (Decide.forallI (d:=2^250+110000) (by decide +kernel) ?_) (by decide)
  intro m Δ f i x l
  have L : Force.Laws Δ (w.map f) := (k.map i).data.order
  unfold Superhuge.both
  refine pad (Decide.both (d:=2^250+91000) L (carryValid i v)
    (by decide +kernel) (by decide +kernel) ?_ ?_) (by decide)
  · refine pad (belowI (d:=2^250+90000) (by decide +kernel) ?_) (by decide)
    intro j Θ g a q vq _ h
    rw [numAt]
    rw [atomicAt] at h
    exact fromFamily (k.map (comp i a)) (r.map (comp i a)) vq (carry a l) h
  · refine pad (belowI (d:=2^247+16) (by decide +kernel) ?_) (by decide)
    intro j Θ g a q vq _ h
    rw [numAt] at h
    rw [atomicAt]
    exact atFamily (k.map (comp i a)).data.order vq h
      (pad (carry (comp i a) live) (by decide)) (family (comp i a) q (g x) vq)

private theorem issue (e : Force.extend α (expanded (target (site Ω))) Γ)
    (u : Universe Γ α U W M)
    (r : FamilyRules Γ (targetSite α) C W)
    (k : Numericity.Facts Γ (targetSite α))
    (live : Inside Γ (targetSite α) (α 12) C (2^245))
    (p : Fin n) (v : Pf Γ (Force.valid (targetSite α) p) 512) :
    Pf Γ (tr (targetSite α) p (env C U) spec) (2^250+150000) := by
  have all := members k r live.live v U
  have indProof := forceInd successorLaw r.checks.data r.zero r.step (sameContext Γ) p U v
  have mid := Decide.both (d:=2^250+120000) (a:=ind) (b:=allMembers) (σ:=env C U) k.data.order v
    (by decide +kernel) (by decide +kernel) (pad indProof (by decide)) all
  unfold spec
  refine pad (Decide.both (d:=2^250+135000) k.data.order v
    (by decide +kernel) (by decide +kernel) ?_ (pad mid (by decide))) (by decide)
  rw [atomicAt]
  exact pad (u.force e live v) (by decide)

theorem conclude (e : Force.extend α (expanded (target (site Ω))) Γ)
    (u : Universe Γ α U W M)
    (live : Inside Γ (targetSite α) (α 12) C (2^245))
    (ck : Pf Γ (checkAt C W) (2^245)) :
    Pf Γ (tr (targetSite α) (α 13) (fun _ => U) Line.omegaF) (2^250+2^249) := by
  let Ξ := full (Joint.augment (baseList (site Ω)))
  let Λ := withCollection (Operation.base Ξ)
  have j := Force.addContext Γ (checkAt C W)
  have b := comp e j
  have h := comp (Select.headExtension (setupTheory Λ)) b
  have r₀ := setupChecks (collectionInputs (Operation.base Ξ)) (setupFamily Λ)
  have r : FamilyRules (checkAt C W :: Γ) (targetSite α) C W :=
    ⟨(setupGround Λ).map h,r₀.map h,Order.extra _ u.data.nums,get List.mem_cons_self⟩
  have k : Numericity.Facts (checkAt C W :: Γ) (targetSite α) := (setupNumbers r₀).map h
  change Pf Γ (tr _ _ _ (ex spec)) _
  refine pad (Deriv.inlineProof (v:=checkAt C W) (d:=2^250+160000) ?_ ck) (by decide)
  refine pad (belowI (a:=.all (N spec)) (b:=.bot) (d:=2^250+151000)
    (by decide +kernel) ?_) (by decide)
  intro m Δ f i t vt _ no
  have L : Force.Laws Δ ((targetSite α).map f) := (k.map i).data.order
  have l := live.map (comp j i)
  have y := issue (Ω:=Ω) (comp b i) ((u.map j).map i) (r.map i) (k.map i) l t vt
  have test := Force.allE (x:=f C) (u:=N spec) (by decide +kernel) no l.live
  have bad := Force.mp (a:=spec) (b:=.bot) (e:=2^250+150000) (by decide +kernel)
    test (pad vt (by decide)) (pad (Force.self L (pad vt (by decide))) (by decide)) y
  unfold tr at bad ⊢
  exact pad bad (by decide)

end FamilyName

open private Line.omegaF from Q5Bounds.Q5.Lower.Frontend.CodeRegion
open Measure.Pinned (targetSite)

theorem omega (paid : ∀ r ∈ omegaRules, closedAtInput r.sentence ∈ Ω) :
    Component Ω Line.omegaF := by
  intro n Γ α e U W M u
  have s := lowTr (a:=Line.omegaF) (targetSite α) (α 13) (fun _ => U) (by decide +kernel)
  refine pad (withOmega (d:=2^250+2^249) paid e u (by unfold price K; omega) ?_) (by decide)
  intro m Δ f i C l ck
  rw [tr, Line.Ground.renameTranslate]
  have b := FamilyName.conclude (comp e i) (u.map i) l ck
  unfold tr at b
  exact b

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
