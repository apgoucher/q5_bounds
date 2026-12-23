import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseTriggerEntry
import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseSecondMatch
import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseTriggerTest

/-! # Recovering selected cuts along the walk

The same promise is used at every step. Restrict both ends of the
interval and apply the promise at the earlier stage to recover the
selected cuts, including when the ambient test stage is a limit. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit
open Force (Pf get carry pad ap)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin 19 → Fin n} {b x c L : Fin n}

open GraphKit.Orders (stepF cutF dep_cut)
open Q5Bounds.Frontend.SetProof.Decide
variable {M V H B D η e w τ i p y a T g t U : Fin n} {Q : HF.Formula n}

variable {h u q : Fin n}

open PinBuild

/-! ## The promise and its transport -/

section
open GraphKit.Orders (dep_step)
variable {r l z : Fin n}

open GraphKit.Orders (limitStage)
variable {s A : Fin n} {π : Fin 19 → Fin n}

def promiseF (B D e g s q : Fin n) : HF.Formula n :=
  .all (.all (.all
    (.imp (.mem 2 B.succ.succ.succ) <|
     .imp (.mem 1 D.succ.succ.succ) <|
     .imp (entry e.succ.succ.succ 2 1) <|
     .imp (stepF g.succ.succ.succ s.succ.succ.succ 0 q.succ.succ.succ) <|
     .imp (stepF g.succ.succ.succ s.succ.succ.succ 0 2)
       (stepF g.succ.succ.succ s.succ.succ.succ 0 1))))

theorem promiseSize (B D e g s q : Fin n) : depth (promiseF B D e g s q) ≤ 430 := by
  have x : depth (entry e.succ.succ.succ 2 1) = 24 := rfl
  have a := dep_step g.succ.succ.succ s.succ.succ.succ 0 q.succ.succ.succ
  have b := dep_step g.succ.succ.succ s.succ.succ.succ 0 2
  have c := dep_step g.succ.succ.succ s.succ.succ.succ 0 1
  simp only [promiseF,depth]
  omega

theorem promiseMap (f : Fin n → Fin m) (B D e g s q : Fin n) :
    rename f (promiseF B D e g s q) =
    promiseF (f B) (f D) (f e) (f g) (f s) (f q) := by
  simp only [promiseF,rename,Order.renameEntry,renameStep]
  rfl

theorem promiseClose (body : ∀ {m} {Δ : List (HF.Formula m)} {j : Fin n → Fin m},
    Force.extend j Γ Δ → ∀ p y t, Pf Δ (.mem p (j B)) 0 → Pf Δ (.mem y (j D)) 0 →
    Pf Δ (entry (j e) p y) 0 → Pf Δ (stepF (j g) (j s) t (j q)) 0 →
    Pf Δ (stepF (j g) (j s) t p) 0 → Pf Δ (stepF (j g) (j s) t y) d) :
    Pf Γ (promiseF B D e g s q) (d+22) := by
  suffices v : Goal Γ (promiseF B D e g s q) (d+22) from v (promiseSize ..)
  unfold promiseF
  apply Goal.all
  apply Goal.all
  apply Goal.all
  apply Goal.imp
  apply Goal.imp
  apply Goal.imp
  apply Goal.imp
  apply Goal.imp
  apply done
  apply body (j:=Fin.succ ∘ Fin.succ ∘ Fin.succ) _ 2 1 0
  · exact get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
  · exact get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  · exact get (.tail _ (.tail _ List.mem_cons_self))
  · exact get (.tail _ List.mem_cons_self)
  · exact get List.mem_cons_self
  · intro p r
    rw [←Line.rename_comp,←Line.rename_comp]
    exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_map_of_mem
      (List.mem_map_of_mem (List.mem_map_of_mem r)))))))

theorem promiseApply (pr : Pf Γ (promiseF B D e g s q) 0)
    (hp : Pf Γ (.mem p B) 0) (hy : Pf Γ (.mem y D) 0)
    (edge : Pf Γ (entry e p y) 0) (main : Pf Γ (stepF g s t q) 0)
    (sel : Pf Γ (stepF g s t p) 0) : Pf Γ (stepF g s t y) 11 := by
  have a := (Hit.mk pr (promiseSize ..))
  unfold promiseF at a
  have b := a.atSlot p
  simp only [rename,Order.renameEntry,renameStep] at b
  have c := b.atSlot y
  simp only [rename,Order.renameEntry,renameStep] at c
  have r := c.atSlot t
  simp only [rename,Order.renameEntry,renameStep] at r
  exact (((((r.ap hp).ap hy).ap edge).ap main).ap sel).pf

/-- The local labelling π has the old stencil for just one square.
Its addresses are independent of the ambient graph positions in f. -/
structure Interval (Γ : List (HF.Formula n)) (π : Fin 19 → Fin n) (e : Fin n) : Prop where
  source : CutData Γ (π 8) (π 4) (π 12) (π 14)
  target : CutData Γ (π 2) (π 0) (π 15) (π 16)
  src : Five.Table Γ (π 4) (π 5) (π 14)
  dst : Five.Table Γ (π 0) (π 1) (π 16)
  low : Pf Γ (entry e (π 12) (π 15)) 512
  sourceCuts : Pin.Cuts Γ (π 12)
  targetCuts : Pin.Cuts Γ (π 15)
  high : Pf Γ (entry e (π 14) (π 16)) 512
  gap : Pf Γ (.mem (π 14) (π 15)) 566
  less : Pf Γ (.mem (π 12) (π 15)) 566
  limit : Pf Γ (rename (fun _ => π 15) limitStage) 512

private theorem carriedCut {j : Fin n → Fin m} {l : Fin n} (a : Pin.Cuts Γ l)
    (i : Force.extend j Γ Δ) : Pin.Cuts Δ (j l) := by
  intro k Ξ p h x
  exact a (Force.comp i h) x

private theorem carriedLevel {j : Fin n → Fin m} {l : Fin n} {P : HF.Formula 1}
    (a : Pf Γ (rename (fun _ => l) P) 512) (i : Force.extend j Γ Δ) :
    Pf Δ (rename (fun _ => j l) P) 512 := by
  have y := carry i a
  rw [Line.rename_comp] at y
  exact y

private theorem carriedEdge {j : Fin n → Fin m} {l r : Fin n} (a : Pf Γ (entry e l r) 512)
    (i : Force.extend j Γ Δ) : Pf Δ (entry (j e) (j l) (j r)) 512 := by
  have lo := carry i a
  rw [Order.renameEntry] at lo
  exact lo

set_option maxHeartbeats 250000 in
theorem Interval.map {j : Fin n → Fin m} (z : Interval Γ π e)
    (i : Force.extend j Γ Δ) : Interval Δ (j ∘ π) (j e) := by
  have l := carriedLevel (P:=limitStage) (l:=π 15) z.limit i
  have a := moveTable i z.src
  have b := moveTable i z.dst
  have lo := carriedEdge z.low i
  have hi := carriedEdge z.high i
  have u := z.source.map i
  have v := z.target.map i
  have si : Pin.Cuts Δ (j (π 12)) := carriedCut (l:=π 12) z.sourceCuts i
  have ti : Pin.Cuts Δ (j (π 15)) := carriedCut (l:=π 15) z.targetCuts i
  have ga := carry i z.gap
  have le := carry i z.less
  constructor
  · exact u
  · exact v
  · exact a
  · exact b
  · exact lo
  · exact si
  · exact ti
  · exact hi
  · exact ga
  · exact le
  · exact l

structure PairStage (Γ : List (HF.Formula n)) (π : Fin 19 → Fin n) (g U V : Fin n) : Prop where
  middle : Stage Γ g (π 15) U
  top : Stage Γ g (π 16) V
  last : Pf Γ (.mem (π 15) (π 16)) 0

theorem PairStage.map {j : Fin n → Fin m} (z : PairStage Γ π g U V)
    (i : Force.extend j Γ Δ) : PairStage Δ (j ∘ π) (j g) (j U) (j V) :=
  ⟨z.middle.map i,z.top.map i,carry i z.last⟩

structure Walk (Γ : List (HF.Formula n)) (π : Fin 19 → Fin n) (e g U V u q : Fin n) : Prop where
  data : Interval Γ π e
  chain : PairStage Γ π g U V
  valid : Pf Γ (.mem u (π 2)) 0
  old : Pf Γ (promiseF (π 8) (π 2) e g (π 15) u) 0
  next : Pf Γ (Mixing.spec q V u (π 4) (π 0) (π 15) e) 0
  last : Pf Γ (cutF q (π 15) u) 0

theorem Walk.map {j : Fin n → Fin m} (z : Walk Γ π e g U V u q)
    (i : Force.extend j Γ Δ) :
    Walk Δ (j ∘ π) (j e) (j g) (j U) (j V) (j u) (j q) := by
  have a := carry i z.old
  have b := carry i z.next
  have c := carry i z.last
  rw [promiseMap] at a
  rw [specMap] at b
  rw [renCut] at c
  exact ⟨z.data.map i,z.chain.map i,carry i z.valid,a,b,c⟩

end

/-! ## Restriction of both ends of an interval -/

section
open private Five.arrows Five.Arrows Five.Arrows.gr Five.Arrows.down
  Five.eqs Five.carrierImages
  from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseGraph
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
variable {l z : Fin n}

variable {π : Fin 19 → Fin n}

private theorem arrowAt {j : Fin 8 → Fin n} (r : Five.Arrows Γ j)
    (t u : Fin n) (arrow : Pf Γ (entry (j 0) t u) 512)
    (eqs : Measure.Pinned.Equality Γ)
    (src : Pf Γ (Pin.carrier B t) 48) (dst : Pf Γ (Pin.carrier D u) 48)
    (hp : Pf Γ (.mem p B) 0) (linked : Pf Γ (entry (j 0) l z) 0)
    (left : Pf Γ (cutF l t p) 0) (right : Pf Γ (cutF z u y) 0) :
    Pf Γ (entry (j 0) p y) (2^105+48) := by
  have H := Five.Arrows.gr r
  have im := H.maps eqs Measure.Pinned.carrierDef (h:=1024) (by decide)
    (u:=t) (v:=u) (z:=B) (j:=D)
    (pad arrow (by decide)) (pad src (by decide)) (pad dst (by decide))
  have self : Force.extend id Γ Γ := fun p h => by rw [renameId]; exact h
  have has := Five.carrierImages (u:=B) (v:=D) (e:=j 0)
    (Five.Arrows.down r) im self p (pad hp (by decide))
  exact Five.commutePoint (e:=j 0) (t:=t) (u:=u) (p:=l) (y:=z)
    (a:=p) (b:=y) H eqs arrow has linked left right

attribute [local irreducible] anchor matrix Pin.carrier cutF
private theorem Interval.lowerEdge (Z : Interval Γ π (f 10))
    (ext : Force.extend f (context (setupTheory Ω)) Γ)
    (hp : Pf Γ (.mem p (π 8)) 0) (linked : Pf Γ (entry (f 10) l z) 0)
    (left : Pf Γ (cutF l (π 12) p) 0) (right : Pf Γ (cutF z (π 15) y) 0) :
    Pf Γ (entry (f 10) p y) (2^105+48) := by
  have r := Five.arrows (j:=graphMap f) (graphFacts ext).2
  exact arrowAt (j:=graphMap f) (B:=π 8) (D:=π 2) (p:=p) (l:=l) (z:=z) (y:=y)
    r (π 12) (π 15) Z.low (Five.eqs ext) Z.source.left Z.target.left hp linked left right

theorem Interval.bothCuts (Z : Interval Γ π (f 10))
    (ext : Force.extend f (context (setupTheory Ω)) Γ)
    (lv : Pf Γ (.mem l (π 4)) 0) (zv : Pf Γ (.mem z (π 0)) 0)
    (lz : Pf Γ (entry (f 10) l z) 0) (sz : depth Q ≤ 430)
    (use : ∀ {m} {Δ : List (HF.Formula m)} {j : Fin n → Fin m}, Force.extend j Γ Δ →
      ∀ p y, Pf Δ (.mem p (j (π 8))) 0 → Pf Δ (.mem y (j (π 2))) 0 →
      Pf Δ (entry (j (f 10)) p y) 0 →
      Pf Δ (cutF (j l) (j (π 12)) p) 0 → Pf Δ (cutF (j z) (j (π 15)) y) 0 →
      Pf Δ (rename j Q) d) : Pf Γ Q (d+2^223) := by
  have k := (groundAt Ω).map ext
  have self : Force.extend id Γ Γ := fun p h => by rw [renameId]; exact h
  apply pad (d:=2^100+2311+(2^100+2311+(2^105+48+d))+2^221+2^221) _ (by omega)
  refine withCutAt (s:=π 12) (Z.sourceCuts self l) sz ?_
  intro m Δ j v p left
  have smaller : depth (rename j Q) ≤ 430 := by rw [depth_rename]; exact sz
  refine withCutAt (s:=j (π 15)) (Z.targetCuts v (j z)) smaller ?_
  intro m' Δ' j' v' y right
  have w := Force.comp v v'
  have a := carry v' left
  rw [renCut] at a
  have b := (Z.source.map w).point (carry w lv) a
  have c := (Z.target.map w).point (carry w zv) right
  let P := HF.Formula.mem (j' p) (j' (j (π 8)))
  let Y := HF.Formula.mem y (j' (j (π 2)))
  let E := entry (j' (j (f 10))) (j' p) y
  have i := Joint.push Δ' P
  have q : Pf (P :: Δ') P 0 := get List.mem_cons_self
  have r := (Z.map (Force.comp w i)).lowerEdge (l:=j' (j l)) (z:=j' (j z)) (p:=j' p) (y:=y)
    (Force.comp ext (Force.comp w i)) q (extra P (carry w lz)) (extra P a) (extra P right)
  have ix := Force.comp i (Force.comp (Joint.push _ Y) (Joint.push _ E))
  have out := use (Force.comp w ix) (j' p) y (extra E (extra Y q))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
    (extra E (extra Y (extra P a))) (extra E (extra Y (extra P right)))
  rw [Line.rename_comp]
  exact ((out.inlineProof (extra Y r)).inlineProof (extra P c)).inlineProof b

open private Five.inRank Five.fixedLow from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseRight
open GraphKit.Orders (regularF)
variable {s r : Fin n}

theorem earlierAt (k : Ground Γ)
    (reg : Pf Γ (regularF η) 512) (low : Pf Γ (.mem s η) 566)
    (st : Pf Γ (.mem η τ) 0) (co : Pf Γ (regularF τ) 24)
    (src : Pf Γ (Pin.carrier B s) 48) (p0 : Pf Γ (.mem p B) 0)
    (u : Pf Γ (stepF g τ t p) 0) (v : Pf Γ (cutF t η r) 0) :
    Pf Γ (stepF g η r p) (2^158) := by
  let P := cutF p η p
  have lev := levelExists (unpack u).left.pf st
  have rank := Order.Compose.mono k (ordinal reg) lev low (Five.inRank src p0)
  have fixed := Five.fixedLow k (ordinal reg) rank
  have a := orderedStep (g:=g) (t:=η) (s:=τ) (x:=t) (y:=p) (a:=r) (b:=p)
    (k.push P) (extra P reg) (pad (extra P co) (by decide))
    (extra P st) (extra P u) ((rawOfMember src p0).under P)
    ⟨pad (extra P v) (by decide),Order.Compose.small (dep_cut ..)⟩
    ⟨get List.mem_cons_self,Order.Compose.small (dep_cut ..)⟩
  exact pad (a.inlineProof fixed) (by decide)
theorem lowerAt (k : Ground Γ) (reg : Pf Γ (regularF s) 512)
    (st : Pf Γ (.mem s τ) 0) (co : Pf Γ (regularF τ) 24)
    (src : Pf Γ (Pin.carrier B s) 48) (p0 : Pf Γ (.mem p B) 0)
    (u : Pf Γ (stepF g τ t p) 0) (v : Pf Γ (cutF t s r) 0) :
    Pf Γ (stepF g s r p) (2^157+2^101+123) := by
  let P := cutF p s p
  have low := Five.fixedLow k (ordinal reg) (pad (Five.inRank src p0) (by decide))
  have a := orderedStep (g:=g) (t:=s) (s:=τ) (x:=t) (y:=p) (a:=r) (b:=p)
    (k.push P) (extra P reg) (pad (extra P co) (by decide))
    (extra P st) (extra P u) ((rawOfMember src p0).under P)
    ⟨pad (extra P v) (by decide),Order.Compose.small (dep_cut ..)⟩
    ⟨get List.mem_cons_self,Order.Compose.small (dep_cut ..)⟩
  exact pad (a.inlineProof low) (by decide)

open private guardRank from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseOriginStep
theorem belowAtRegular (k : Ground Γ) (co : Pf Γ (regularF τ) 24)
    (u : Pf Γ (stepF g τ t p) 0) (v : Pf Γ (cutF p s l) 0) :
    Pf Γ (stepF g τ t l) (2^120+86) := by
  have q : Hit Γ (cutF p s l) 0 := ⟨v,Order.Compose.small (dep_cut ..)⟩
  unfold cutF at q
  have inc : Pf Γ (Order.Compose.sub l p) 57 :=
    pad ((done q.fresh.left.start.left.pf).imp.all (of_decide_eq_true rfl)) (by decide)
  have rank := guardRank k (pad (ordOfReg co) (by decide))
    (pad (unpack u).right.left.pf (by decide)) inc
  exact Joint.shrink (pad u (by decide)) (pad inc (by decide)) rank

end

/-! ## Recovery from the previous promise -/

section
set_option maxHeartbeats 280000
open private Five.atHistory from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseUp
open GraphKit.Orders (dep_step)
variable {r l z : Fin n}

open GraphKit.Orders (regularF limitStage)
variable {π : Fin 19 → Fin n}
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
attribute [local irreducible] anchor matrix Pin.carrier cutF

private theorem Walk.lift (Z : Walk Γ π (f 10) g U V u q)
    (scope : Force.extend f (context (setupTheory Ω)) Γ)
    (laws : Joint.Ordinals.Inputs Γ)
    (hist : Pf Γ (Order.history g τ) 573) (co : Pf Γ (regularF τ) 24)
    (later : Pf Γ (.mem (π 15) τ) 0)
    (hy : Pf Γ (.mem y (π 2)) 0) (main : Pf Γ (stepF g τ t u) 0)
    (cut : Pf Γ (cutF t (π 15) r) 0)
    (low : Pf Γ (stepF g (π 15) r y) (2^233)) :
    Pf Γ (stepF g τ t y) (2^234) := by
  let H := Order.history g τ
  let T := stepF g τ t t
  let Y := stepF g (π 15) y y
  let L := stepF g (π 15) r y
  have hi := stepSelf main
  have base := ap (readCarrier Z.data.target.left y).1 hy
  let B := GraphKit.Orders.relationF (π 15) y y
  have j₀ := Joint.push Γ B
  have yy := Five.atHistory (Force.comp scope j₀)
    (pad (extra B Z.chain.middle.regular) (by decide))
    (pad (extra B Z.chain.middle.history) (by decide)) (x:=y) (y:=y) (get List.mem_cons_self)
  have j := Force.comp (Joint.push Γ H) (Force.comp (Joint.push _ T)
    (Force.comp (Joint.push _ Y) (Joint.push _ L)))
  have A := laws.map j
  have R := (Z.map j).chain.middle.frame.reg
  have out := Joint.stepUp (x:=t) (y:=y) (c:=r) (g:=g) A.ground
    (A.reverse (pad (ordOfReg R) (by decide))) R
    (extra L (extra Y (extra T (extra H co)))) (carry j later)
    (get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    ⟨pad (extra L (extra Y (extra T (extra H cut)))) (by decide),Order.Compose.small (dep_cut ..)⟩
    (get List.mem_cons_self)
  have v := out.inlineProof (extra Y (extra T (extra H low)))
  have w := v.inlineProof (extra T (extra H (yy.inlineProof base)))
  exact pad ((w.inlineProof (extra H hi)).inlineProof hist) (by decide)

private theorem Walk.projected (Z : Walk Γ π e g U V u q)
    (co : Pf Γ (regularF τ) 24) (later : Pf Γ (.mem (π 15) τ) 0)
    (hp : Pf Γ (.mem p (π 8)) 0) (hy : Pf Γ (.mem y (π 2)) 0)
    (edge : Pf Γ (entry e p y) 0)
    (main : Pf Γ (stepF g τ t u) 0) (sel : Pf Γ (stepF g τ t p) 0)
    (cut : Pf Γ (cutF t (π 15) r) 0) :
    Pf Γ (stepF g (π 15) r y) (2^233) := by
  have k := Z.chain.middle.ground
  have reg := Z.data.target.reg
  have o := lowerAt k reg later co Z.data.target.left Z.valid main cut
  have s := earlierAt k reg Z.data.less later co Z.data.source.left hp sel cut
  let O := stepF g (π 15) r u
  let S := stepF g (π 15) r p
  have j := Force.comp (Joint.push Γ O) (Joint.push _ S)
  have w := promiseApply (t:=r) (p:=p) (y:=y) (Z.map j).old (carry j hp) (carry j hy)
    (carry j edge) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact pad ((w.inlineProof (extra O s)).inlineProof o) (by decide)

theorem Walk.recover (Z : Walk Γ π (f 10) g U V u q)
    (scope : Force.extend f (context (setupTheory Ω)) Γ)
    (laws : Joint.Ordinals.Inputs Γ)
    (hist : Pf Γ (Order.history g τ) 573) (co : Pf Γ (regularF τ) 24)
    (later : Pf Γ (.mem (π 15) τ) 0)
    (hp : Pf Γ (.mem p (π 8)) 0) (hy : Pf Γ (.mem y (π 2)) 0)
    (edge : Pf Γ (entry (f 10) p y) 0) (main : Pf Γ (stepF g τ t u) 0)
    (sel : Pf Γ (stepF g τ t p) 0) :
    Pf Γ (stepF g τ t y) (2^235) := by
  have self : Force.extend id Γ Γ := fun p h => by rw [renameId]; exact h
  have c := Z.data.targetCuts self t
  apply pad (d:=2^234+2^221) _ (by decide)
  refine withCutAt (s:=π 15) c (Order.Compose.small (dep_step ..)) ?_
  intro m Δ j v r cut
  have coord := carry v co
  have h := carry v hist
  rw [renReg] at coord
  rw [renameHistory] at h
  rw [renameStep]
  have out := (Z.map v).projected coord (carry v later) (carry v hp) (carry v hy)
    (carry v edge) (stepCarry v main) (stepCarry v sel) cut
  exact Walk.lift (π:=j ∘ π) (f:=j ∘ f) (Z.map v) (Force.comp scope v) (laws.map v) h coord (carry v later)
    (carry v hy) (stepCarry v main) cut out

theorem Walk.prompt (z : Walk Γ π e g U V u q)
    (laws : Joint.Ordinals.Inputs Γ) (hp : Pf Γ (.mem p (π 4)) 0)
    (hy : Pf Γ (.mem y (π 0)) 0) (edge : Pf Γ (entry e p y) 0)
    (cut : Pf Γ (cutF y (π 15) r) 0) :
    Prompt Γ g (π 14) (π 4) (π 0) (π 15) (π 16) U V q u e p y r :=
  ⟨⟨laws,z.data.src.carrier,z.data.dst.carrier,.inl z.data.gap⟩,
    z.chain.middle,z.chain.top,z.data.limit,z.next,hp,hy,edge,cut⟩

theorem Walk.fireAt (Z : Walk Γ π (f 10) g U V u q)
    (scope : Force.extend f (context (setupTheory Ω)) Γ) (laws : Joint.Ordinals.Inputs Γ)
    (hp : Pf Γ (.mem p (π 4)) 0) (hy : Pf Γ (.mem y (π 0)) 0)
    (edge : Pf Γ (entry (f 10) p y) 0) (main : Pf Γ (stepF g (π 16) t q) 0)
    (sel : Pf Γ (stepF g (π 16) t p) 0) : Pf Γ (stepF g (π 16) t y) (2^238) := by
  apply pad (d:=2^120+86+(2^120+86+(2^235+2^232))+2^223) _ (by decide)
  refine Z.data.bothCuts scope hp hy edge (Order.Compose.small (dep_step ..)) ?_
  intro m Δ j v p' a hp' ha pa left right
  rw [renameStep]
  let M := stepF (j g) (j (π 16)) (j t) (j u)
  let S := stepF (j g) (j (π 16)) (j t) p'
  let W := stepF (j g) (j (π 16)) (j t) a
  have top := (Z.map v).chain.top
  have hm := stepCarry v main
  have hs := stepCarry v sel
  have a₀ := belowAtRegular top.ground top.frame.reg hm (Z.map v).last
  have a₁ := belowAtRegular top.ground top.frame.reg hs left
  have h := Force.comp (Joint.push Δ M) (Joint.push (M :: Δ) S)
  have k := Force.comp v h
  have Y := Z.map k
  have step := Walk.recover (π:=j ∘ π) (f:=j ∘ f) Y (Force.comp scope k) (laws.map k)
    (pad Y.chain.top.history (by decide)) Y.chain.top.frame.reg Y.chain.last
    (carry h hp') (carry h ha) (carry h pa)
    (t:=j t) (p:=p') (y:=a) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have w := Force.comp k (Joint.push _ W)
  have z := (Z.map w).prompt (laws.map w) (carry w hp) (carry w hy) (carry w edge)
    (extra W (extra S (extra M right)))
  have out := z.triggerStep (Force.comp scope w) (stepCarry w main) (stepCarry w sel)
    (get List.mem_cons_self)
  exact ((out.inlineProof step).inlineProof (extra M a₁)).inlineProof a₀

theorem Walk.fresh (Z : Walk Γ π (f 10) g U V u q)
    (scope : Force.extend f (context (setupTheory Ω)) Γ) (laws : Joint.Ordinals.Inputs Γ) :
    Pf Γ (promiseF (π 4) (π 0) (f 10) g (π 16) q) (2^238+22) := by
  refine promiseClose (d:=2^238) ?_
  intro m Δ j v p y t hp hy edge main sel
  have a := Walk.fireAt (f:=j ∘ f) (π:=j ∘ π) (Z.map v) (Force.comp scope v) (laws.map v) hp hy edge main sel
  exact a

end

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
