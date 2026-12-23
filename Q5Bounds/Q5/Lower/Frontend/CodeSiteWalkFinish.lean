import Q5Bounds.Q5.Lower.Frontend.CodeSiteWalkBase

/-! # Four mixing steps on a common history

The four auxiliary carrier and order pairs are local witnesses.
Advance the promise along the four intervals, retaining the last
two conditions to supply the two pins at the selected site. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit
open Force (Pf get carry pad ap)
open private Line.rename_comp Line.rename_and Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin 19 → Fin n} {b x c L N : Fin n}

open GraphKit.Orders (cutF)
open Q5Bounds.Frontend.SetProof.Decide
variable {M V H B D e w i p y a T g t U C : Fin n} {Q : HF.Formula n}

open GroundRules (Ready)
variable {X h u q : Fin n}

open PinBuild

/-! ## Auxiliary orders -/

section
set_option maxHeartbeats 350000
variable {r l z : Fin n}

open Source.Forcing Source.Forcing.Realize
open GraphKit.Orders (limitStage)
open private Given Given.mk Given.left Given.right Given.pf Given.split
  from Q5Bounds.Q5.Lower.Frontend.CodeOrderRegular
open private Five.table from Q5Bounds.Q5.Lower.Frontend.ForcingRetainedTables
open private HeadSite.bounds from Q5Bounds.Q5.Lower.Frontend.ForcingHeadSiteDC
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
variable {s : Fin n}

def orderAtF (s : Fin n) := ex (ex (rename (three 0 1 s.succ.succ) orderBody))

private theorem stagePieces (h : Pf Γ (stageAt s) 192) :
    Pf Γ (rename (fun _ => s) limitStage) 512 ∧ Pf Γ (orderAtF s) 512 := by
  let f : Fin 1 → Fin n := fun _ => s
  have v : Given Γ (rename f dcStage) 192 := Given.mk h
    ((depth_rename ..).le.trans (Critical.stageDepth.trans (by decide)))
  have g := Given.left (Given.split (Given.right (Given.split v)))
  change Given Γ (rename f (andF limitStage (ex (ex orderBody)))) _ at g
  have p := Given.pf (Given.left (Given.split g))
  have q := Given.pf (Given.right (Given.split g))
  rw [Line.rename_ex,Line.rename_ex] at q
  have eq : Fin.cases (0 : Fin (n+2)) (Fin.succ ∘ Fin.cases 0 (Fin.succ ∘ f)) =
      three 0 1 s.succ.succ := by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))) i
  rw [eq] at q
  exact ⟨pad p (by decide),pad q (by decide)⟩

private theorem withOrder (t : Pf Γ (orderAtF s) 512) (sz : depth Q ≤ 430)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {j : Fin n → Fin m}, Force.extend j Γ Δ →
      ∀ A R, Five.Table Δ A R (j s) → Pf Δ (rename j Q) d) :
    Pf Γ Q (d+1024) := by
  let u := rename (three 0 1 s.succ.succ) orderBody
  have sm : depth (telescope n 2 u) ≤ 556 := by
    rw [telescopeDepth,show depth u = depth orderBody from depth_rename _ _]
    exact Nat.add_le_add_right HeadSite.bounds.1 _
  have idExt : Force.extend id (Five.add Γ s) (Five.add Γ s) := by
    intro p i
    rw [renameId]
    exact i
  have a := body (Five.into Γ s) 0 1 (Five.table (Δ:=Γ) s idExt)
  exact pad (openBlock (n:=n) (m:=2) (u:=u) (v:=Q) t a
    (by rw [price]; unfold Force.K; omega) (by rw [price]; unfold Force.K; omega)) (by omega)

theorem withAux (i : Force.extend f (context (setupTheory Ω)) Γ)
    (sz : depth Q ≤ 430)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {j : Fin n → Fin m}, Force.extend j Γ Δ →
      ∀ l z y, Saddle Δ (graphMap (j ∘ f)) l z y → Pf Δ (rename j Q) d) :
    Pf Γ Q (d+2048) := by
  let P := Force.N Q
  have j := Joint.push Γ P
  have t := (graphFacts (Force.comp i j)).2
  have no : Pf (P :: Γ) .bot (max d 0 + 1 + 1024) := by
    refine withSaddle (j:=graphMap f) (d:=max d 0 + 1) (pad t (by decide)) ?_
    intro m Δ k w l z y h
    have v := body (Force.comp j w) l z y h
    have q := carry w (get (u:=P) (d:=0) List.mem_cons_self)
    change Pf Δ ((rename k Q).imp .bot) 0 at q
    exact pad (ap q v) (by omega)
  apply no.impI.classical.enlarge _ (by omega)
  simp only [price,Force.K,P,depth]
  omega

def extSlots (l z y A R B S C T D W : Fin n) (k : Fin 11) : Fin n :=
  match k.val with
  | 0 => l | 1 => z | 2 => y | 3 => A | 4 => R | 5 => B | 6 => S
  | 7 => C | 8 => T | 9 => D | _ => W

structure Aux (Γ : List (HF.Formula n)) (f : Fin 19 → Fin n) (a : Fin 11 → Fin n) : Prop where
  saddle : Saddle Γ (graphMap f) (a 0) (a 1) (a 2)
  bottom : Five.Table Γ (a 3) (a 4) (f 11)
  next : Five.Table Γ (a 5) (a 6) (a 1)
  lambda : Five.Table Γ (a 7) (a 8) (a 0)
  image : Five.Table Γ (a 9) (a 10) (a 2)

variable {a₀ : Fin 11 → Fin n}

theorem Aux.map {j : Fin n → Fin m} (z : Aux Γ f a₀)
    (i : Force.extend j Γ Δ) : Aux Δ (j ∘ f) (j ∘ a₀) :=
  ⟨z.saddle.map i,moveTable (j:=j) i z.bottom,moveTable (j:=j) i z.next,moveTable (j:=j) i z.lambda,
    moveTable (j:=j) i z.image⟩

theorem withAuxTables (i : Force.extend f (context (setupTheory Ω)) Γ)
    (sz : depth Q ≤ 430)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {j : Fin n → Fin m}, Force.extend j Γ Δ →
      ∀ a₀, Aux Δ (j ∘ f) a₀ → Pf Δ (rename j Q) d) :
    Pf Γ Q (d+6144) := by
  refine withAux (d:=d+4096) i sz ?_
  intro m Δ j v l z y s
  have t := orderAt (a:=graphMap (j ∘ f)) (graphFacts (Force.comp i v)).2 1 (by decide) (by decide)
  have tiny : depth (rename j Q) ≤ 430 := (depth_rename ..).le.trans sz
  refine withOrder (d:=d+3072) (s:=j (f 11)) (pad t (by decide)) tiny ?_
  intro m₁ Δ₁ j₁ v₁ A R k
  refine withOrder (d:=d+2048) (stagePieces (s.map v₁).zs).2
    ((depth_rename ..).le.trans tiny) ?_
  intro m₂ Δ₂ j₂ v₂ B S b
  have vv := Force.comp v₁ v₂
  refine withOrder (d:=d+1024) (stagePieces (s.map vv).ls).2
    ((depth_rename ..).le.trans ((depth_rename ..).le.trans tiny)) ?_
  intro m₃ Δ₃ j₃ v₃ C T c
  have vs := Force.comp vv v₃
  refine withOrder (d:=d) (stagePieces (s.map vs).ys).2 ?_ ?_
  · rw [depth_rename,depth_rename,depth_rename]; exact tiny
  intro m₄ Δ₄ j₄ v₄ D W d'
  have u := Force.comp v₃ v₄
  have w := Force.comp v₂ u
  have e := Force.comp v₁ w
  simp only [Line.rename_comp]
  have ext := Force.comp v e
  have b₁ := moveTable w k
  have b₂ := moveTable u b
  have b₃ := moveTable v₄ c
  exact body ext
    (extSlots (j₄ (j₃ (j₂ (j₁ l)))) (j₄ (j₃ (j₂ (j₁ z)))) (j₄ (j₃ (j₂ (j₁ y))))
      (j₄ (j₃ (j₂ A))) (j₄ (j₃ (j₂ R))) (j₄ (j₃ B)) (j₄ (j₃ S)) (j₄ C) (j₄ T) D W)
    ⟨s.map e,b₁,b₂,b₃,d'⟩

end

/-! ## The four intervals -/

section
set_option maxHeartbeats 350000
open private Five.gaps from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseRight
variable {r l z : Fin n}

open GraphKit.Orders (limitStage)
variable {a₀ : Fin 11 → Fin n} {r₀ : Fin 6 → Fin n}
open private limits from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseTriggerPrompt
open private Five.arrows Five.Arrows Five.Arrows.second from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseGraph
open private lastArrow from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseSecondMatch

def segment (A B R C D S lo hi m t : Fin n) (k : Fin 19) : Fin n :=
  match k.val with
  | 0 => D | 1 => S | 2 => C | 4 => B | 5 => R | 8 => A
  | 12 => lo | 14 => hi | 15 => m | _ => t

def leg₁ (f : Fin 19 → Fin n) (a : Fin 11 → Fin n) :=
  segment (a 3) (a 5) (a 6) (a 7) (a 9) (a 10) (f 11) (a 1) (a 0) (a 2)

def leg₂ (f : Fin 19 → Fin n) (a : Fin 11 → Fin n) :=
  segment (a 5) (a 7) (a 8) (a 9) (f 6) (f 7) (a 1) (a 0) (a 2) (f 13)

def leg₃ (f : Fin 19 → Fin n) (a : Fin 11 → Fin n) :=
  segment (a 7) (f 8) (f 9) (f 6) (f 2) (f 3) (a 0) (f 12) (f 13) (f 15)

def leg₄ (f : Fin 19 → Fin n) :=
  segment (f 8) (f 4) (f 5) (f 2) (f 0) (f 1) (f 12) (f 14) (f 15) (f 16)

structure Path (Γ : List (HF.Formula n)) (f : Fin 19 → Fin n) (a : Fin 11 → Fin n)
    (r : Fin 6 → Fin n) : Prop where
  aux : Aux Γ f a
  high : Chain Γ f (r 0) (r 3) (r 4) (r 5)
  l : Stage Γ (r 0) (a 0) (r 1)
  y : Stage Γ (r 0) (a 2) (r 2)
  ly : Pf Γ (.mem (a 0) (a 2)) 0
  yt : Pf Γ (.mem (a 2) (f 13)) 0

theorem Path.map {j : Fin n → Fin m} (z : Path Γ f a₀ r₀)
    (v : Force.extend j Γ Δ) : Path Δ (j ∘ f) (j ∘ a₀) (j ∘ r₀) :=
  ⟨z.aux.map v,z.high.map v,z.l.map v,z.y.map v,carry v z.ly,carry v z.yt⟩

def rankSlots (g A B C D E : Fin n) : Fin 6 → Fin n :=
  Fin.cases g (Fin.cases A (Fin.cases B (three C D E)))

theorem withPath (i : Force.extend f (context (setupTheory Ω)) Γ)
    (r : Ready Γ rules) (sz : depth Q ≤ 430)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {j : Fin n → Fin m}, Force.extend j Γ Δ →
      ∀ a₀ r₀, Path Δ (j ∘ f) a₀ r₀ → Pf Δ (rename j Q) d) :
    Pf Γ Q (d+2^229) := by
  apply pad (d:=d+4000+4000+2^228+6144) _ (by omega)
  refine withAuxTables (d:=d+4000+4000+2^228) i sz ?_
  intro m Δ j v a₀ p
  have tiny : depth (rename j Q) ≤ 430 := (depth_rename ..).le.trans sz
  refine withChain (d:=d+4000+4000) (Force.comp i v) (r.map v) tiny ?_
  intro l Θ k w g X U V H
  have c := p.map w
  refine H.head.lower (d:=d+4000) (stageRegular c.saddle.ys)
    (pad c.saddle.yt (by decide)) ((depth_rename ..).le.trans tiny) ?_
  intro y Ξ h z Y pos yt
  have b := c.map z
  refine pos.lower (d:=d) (stageRegular b.saddle.ls)
    (pad b.saddle.ly (by decide)) ((depth_rename ..).le.trans ((depth_rename ..).le.trans tiny)) ?_
  intro t Λ q u L ls ly
  have e := Force.comp z u
  simp only [Line.rename_comp]
  have ext := Force.comp v (Force.comp w e)
  exact body ext (q ∘ h ∘ k ∘ a₀)
    (rankSlots (q (h g)) L (q Y) (q (h X)) (q (h U)) (q (h V)))
    ⟨b.map u,H.map e,ls,pos.map u,ly,carry u yt⟩

theorem Path.first (z : Path Γ f a₀ r₀)
    (i : Force.extend f (context (setupTheory Ω)) Γ) :
    Interval Γ (leg₁ f a₀) (f 10) ∧ PairStage Γ (leg₁ f a₀) (r₀ 0) (r₀ 1) (r₀ 2) := by
  have k := z.l.ground
  have t := z.aux
  have b := t.saddle
  have h := (graphFacts i).1
  have r := PinBuild.firstData (j:=graphMap f) h
  have s := stageRegular b.zs
  have u := stageRegular b.ls
  have v := stageRegular b.ys
  have a := Order.Compose.trans (ordOfReg z.l.frame.reg) b.zl b.kz
  have l : Pin.Cuts Γ (a₀ 0) := Pin.ofRegular k u v (pad b.ly (by decide))
  exact ⟨⟨⟨k,r.1,s,pad b.kz (by decide),t.bottom.carrier,t.next.carrier⟩,
    ⟨k,u,v,pad z.ly (by decide),t.lambda.carrier,t.image.carrier⟩,
    t.next,t.image,pad b.low (by decide),(Pin.four (a:=graphMap f) k h).1,l,
    pad b.center (by decide),pad b.zl (by decide),pad a (by decide),(stagePieces b.ls).1⟩,
    z.l,z.y,z.ly⟩

theorem Path.second (z : Path Γ f a₀ r₀)
    (i : Force.extend f (context (setupTheory Ω)) Γ) :
    Interval Γ (leg₂ f a₀) (f 10) ∧ PairStage Γ (leg₂ f a₀) (r₀ 0) (r₀ 2) (r₀ 3) := by
  have k := z.l.ground
  have t := z.aux
  have b := t.saddle
  have m := (tables i).middle
  have s := stageRegular b.zs
  have u := stageRegular b.ls
  have v := stageRegular b.ys
  have a := Order.Compose.trans (ordOfReg z.y.frame.reg) b.ly b.zl
  have hi := pad z.high.head.regular (show 0 ≤ 512 by decide)
  have l : Pin.Cuts Γ (a₀ 1) := Pin.ofRegular k s u (pad b.zl (by decide))
  have w : Pin.Cuts Γ (a₀ 2) := Pin.ofRegular k v hi (pad b.yt (by decide))
  exact ⟨⟨⟨k,s,u,pad b.zl (by decide),t.next.carrier,t.lambda.carrier⟩,
    ⟨k,v,hi,pad z.yt (by decide),t.image.carrier,m.carrier⟩,t.lambda,m,
    pad b.center (by decide),l,w,pad b.high (by decide),pad b.ly (by decide),
    pad a (by decide),(stagePieces b.ys).1⟩,z.y,z.high.head,z.yt⟩

attribute [local irreducible] GraphKit.Orders.limitStage anchor matrix Pin.carrier

theorem Path.third (z : Path Γ f a₀ r₀)
    (i : Force.extend f (context (setupTheory Ω)) Γ) :
    Interval Γ (leg₃ f a₀) (f 10) ∧ PairStage Γ (leg₃ f a₀) (r₀ 0) (r₀ 3) (r₀ 4) := by
  have k := z.l.ground
  have b := z.aux.saddle
  have t := tables i
  have h := (graphFacts i).1
  have g := (graphFacts i).2
  have c := PinBuild.threeCuts (j:=f) k h t
  have u := stageRegular b.ls
  have a := Order.Compose.trans (ordOfReg z.high.head.frame.reg) z.yt z.ly
  have l : Pin.Cuts Γ (a₀ 0) := Pin.ofRegular k u c.1.reg (pad b.lu (by decide))
  have w : Pin.Cuts Γ (f 13) := (Pin.four (a:=graphMap f) k h).2.2.1
  have M := (limits (j:=graphMap f) h).1
  have K := Five.Arrows.second (Five.arrows (j:=graphMap f) g)
  have x := (Five.gaps (j:=graphMap f) h).1
  refine ⟨?_,⟨z.high.head,z.high.middle,z.high.first⟩⟩
  constructor
  · exact ⟨k,u,c.1.reg,pad b.lu (by decide),z.aux.lambda.carrier,t.u.carrier⟩
  · exact c.2.1
  · exact t.u
  · exact t.v
  · exact pad b.high (by decide)
  · exact l
  · exact w
  · exact K
  · exact pad x (by decide)
  · exact pad a (by decide)
  · exact M

theorem Path.fourth (z : Path Γ f a₀ r₀)
    (i : Force.extend f (context (setupTheory Ω)) Γ) :
    Interval Γ (leg₄ f) (f 10) ∧ PairStage Γ (leg₄ f) (r₀ 0) (r₀ 4) (r₀ 5) := by
  have k := z.l.ground
  have t := tables i
  have h := (graphFacts i).1
  have g := (graphFacts i).2
  have c := PinBuild.threeCuts (j:=f) k h t
  have a := Order.Compose.trans (ordOfReg z.high.middle.frame.reg) z.high.first
    (Five.gaps (j:=graphMap f) h).1
  have toks := Pin.four (a:=graphMap f) k h
  have sc : Pin.Cuts Γ (f 12) := toks.2.1
  have tc : Pin.Cuts Γ (f 15) := toks.2.2.2
  have M := (limits (j:=graphMap f) h).2
  have K := Five.Arrows.second (Five.arrows (j:=graphMap f) g)
  have x := (Five.gaps (j:=graphMap f) h).2
  refine ⟨?_,⟨z.high.middle,z.high.top,z.high.last⟩⟩
  constructor
  · exact c.1
  · exact c.2.2
  · exact t.a
  · exact t.b
  · exact K
  · exact sc
  · exact tc
  · exact lastArrow i
  · exact pad x (by decide)
  · exact pad a (by decide)
  · exact M

end

/-! ## Advancing the promise -/

section
set_option maxHeartbeats 350000
variable {r l z : Fin n}

open private Five.inRank from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseRight
variable {a₀ : Fin 11 → Fin n} {r₀ : Fin 6 → Fin n} {π : Fin 19 → Fin n}

theorem advance (i : Force.extend f (context (setupTheory Ω)) Γ)
    (k : Joint.Ordinals.Inputs Γ) (a : Ready Γ rules) (c : Ready Γ Collect.rules)
    (z : Interval Γ π (f 10) ∧ PairStage Γ π g U V)
    (live : Pf Γ (.mem u (π 2)) 0)
    (pr : Pf Γ (promiseF (π 8) (π 2) (f 10) g (π 15) u) 0)
    (sz : depth Q ≤ 430)
    (use : ∀ {m} {Δ : List (HF.Formula m)} {j : Fin n → Fin m}, Force.extend j Γ Δ →
      ∀ q, Pf Δ (.mem q (j (π 0))) 0 →
      Pf Δ (promiseF (j (π 4)) (j (π 0)) (j (f 10)) (j g) (j (π 16)) q) 0 →
      Pf Δ (cutF q (j (π 15)) (j u)) 0 → Pf Δ (rename j Q) d) :
    Pf Γ Q (d+2^250) := by
  have r := Five.inRank z.1.target.left live
  apply pad (d:=2^249+37+(2^238+22+d)+2^158) _ (by omega)
  refine z.2.middle.mix (d:=2^249+37+(2^238+22+d)) z.2.top k a z.2.last (pad r (by decide))
    (π 4) (π 0) (f 10) sz ?_
  intro m Δ j v q spec cut
  have old := carry v pr
  rw [promiseMap] at old
  have w : Walk Δ (j ∘ π) (j (f 10)) (j g) (j U) (j V) (j u) q :=
    ⟨z.1.map v,z.2.map v,carry v live,old,spec,cut⟩
  let A := HF.Formula.mem q (j (π 0))
  let B := promiseF (j (π 4)) (j (π 0)) (j (f 10)) (j g) (j (π 16)) q
  have e := Force.comp i v
  have active := Walk.live (π:=j ∘ π) (f:=j ∘ f) w e (k.map v) (c.map v)
  have fresh := Walk.fresh (π:=j ∘ π) (f:=j ∘ f) w e (k.map v)
  have s := Force.comp (Joint.push Δ A) (Joint.push _ B)
  have h := use (Force.comp v s) q (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self) (extra B (extra A cut))
  exact (h.inlineProof (extra A fresh)).inlineProof active

theorem firstMaster (i : Force.extend f (context (setupTheory Ω)) Γ)
    (a : Ready Γ rules) (z : Path Γ f a₀ r₀) (sz : depth Q ≤ 430)
    (use : ∀ {m} {Δ : List (HF.Formula m)} {j : Fin n → Fin m}, Force.extend j Γ Δ →
      ∀ u, Pf Δ (.mem u (j (a₀ 7))) 0 →
      Pf Δ (promiseF (j (a₀ 3)) (j (a₀ 7)) (j (f 10)) (j (r₀ 0)) (j (a₀ 0)) u) 0 →
      Pf Δ (rename j Q) d) :
    Pf Γ Q (d+2^250) := by
  let P := empty (0 : Fin (n+1))
  let l := added P Γ
  have v : Hit Γ (ex P) 0 := ⟨vacant a,of_decide_eq_true rfl⟩
  let Δ := P :: Γ.map (rename Fin.succ)
  have q := z.map l
  have c := vacantValid q.l q.aux.lambda.carrier (H:=0) v.opened.pf
  have p := bottomPromise (Force.comp i l) q.aux.bottom.carrier
    (a₀ 7).succ (r₀ 0).succ (a₀ 0).succ 0
  let A := HF.Formula.mem 0 (a₀ 7).succ
  let B := promiseF (a₀ 3).succ (a₀ 7).succ (f 10).succ (r₀ 0).succ (a₀ 0).succ 0
  have s := Force.comp (Joint.push Δ A) (Joint.push _ B)
  have h := use (Force.comp l s) 0 (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have t := (h.inlineProof (extra A p)).inlineProof c
  exact pad (v.elim (p:=Q) (done t) sz) (by omega)

theorem concludeAt (i : Force.extend f (context (setupTheory Ω)) Γ)
    (z : Path Γ f a₀ r₀)
    (old : Pf Γ (promiseF (f 8) (f 2) (f 10) (r₀ 0) (f 15) u) 0)
    (live : Pf Γ (.mem q (f 0)) 0)
    (pr : Pf Γ (promiseF (f 4) (f 0) (f 10) (r₀ 0) (f 16) q) 0)
    (cut : Pf Γ (cutF q (f 15) u) 0) : Pf Γ (target f) (2^239) := by
  have a := tables i
  have w := (z.fourth i).1
  have l := exposePromise i z.high.middle a.u a.v w.low old
  have r := exposePromise i z.high.top a.a a.b w.high pr
  have p : Pf Γ (rename (slots f u q) Four) (2^235+94) := by
    have sm : depth (rename (slots f u q) Four) ≤ 430 :=
      (depth_rename ..).le.trans (fourDepth.trans (by decide))
    suffices t : Goal Γ (rename (slots f u q) Four) (2^235+94) from t sm
    simp only [Four,Pin.test,Line.rename_and,rename,renCut,Line.rename_comp,Q5Bounds.Choice.SetForcing.Atomic.mapFive]
    have t := (done live).leftRight ((done cut).leftRight ((done l).leftRight (done r)))
    exact t
  have j := closeBlock (r:=19) (m:=2) (u:=Four) (f:=slots f u q)
    p (fits (by rw [telescopeDepth]; have h := fourDepth; omega))
  have e : slots f u q ∘ shiftSlots 19 2 = f := funext fun _ => rfl
  rw [e] at j
  exact pad j (by decide)

end

/-! ## The two pins and the chosen site -/

section
set_option maxHeartbeats 350000
variable {r l z : Fin n}

variable {a₀ : Fin 11 → Fin n} {r₀ : Fin 6 → Fin n}
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock

private theorem phase4 (i : Force.extend f (context (setupTheory Ω)) Γ)
    (k : Joint.Ordinals.Inputs Γ) (a : Ready Γ rules) (c : Ready Γ Collect.rules)
    (z : Path Γ f a₀ r₀) (live : Pf Γ (.mem u (f 2)) 0)
    (pr : Pf Γ (promiseF (f 8) (f 2) (f 10) (r₀ 0) (f 15) u) 0) :
    Pf Γ (target f) (2^239+1*2^250) := by
  refine advance (d:=2^239) i k a c (z.fourth i) live pr (targetDepth f) ?_
  intro m Δ j v q good promise cut
  rw [target,Line.rename_comp]

  have prev := carry v pr
  rw [promiseMap] at prev
  exact concludeAt (Force.comp i v) (z.map v) prev good promise cut

private theorem phase3 (i : Force.extend f (context (setupTheory Ω)) Γ)
    (k : Joint.Ordinals.Inputs Γ) (a : Ready Γ rules) (c : Ready Γ Collect.rules)
    (z : Path Γ f a₀ r₀) (live : Pf Γ (.mem u (f 6)) 0)
    (pr : Pf Γ (promiseF (a₀ 7) (f 6) (f 10) (r₀ 0) (f 13) u) 0) :
    Pf Γ (target f) (2^239+2*2^250) := by
  refine advance (d:=2^239+1*2^250) i k a c (z.third i) live pr (targetDepth f) ?_
  intro m Δ j v q good promise cut
  rw [target,Line.rename_comp]
  exact phase4 (Force.comp i v) (k.map v) (a.map v) (c.map v) (z.map v) good promise

private theorem phase2 (i : Force.extend f (context (setupTheory Ω)) Γ)
    (k : Joint.Ordinals.Inputs Γ) (a : Ready Γ rules) (c : Ready Γ Collect.rules)
    (z : Path Γ f a₀ r₀) (live : Pf Γ (.mem u (a₀ 9)) 0)
    (pr : Pf Γ (promiseF (a₀ 5) (a₀ 9) (f 10) (r₀ 0) (a₀ 2) u) 0) :
    Pf Γ (target f) (2^239+3*2^250) := by
  refine advance (d:=2^239+2*2^250) i k a c (z.second i) live pr (targetDepth f) ?_
  intro m Δ j v q good promise cut
  rw [target,Line.rename_comp]
  exact phase3 (Force.comp i v) (k.map v) (a.map v) (c.map v) (z.map v) good promise

private theorem phase1 (i : Force.extend f (context (setupTheory Ω)) Γ)
    (k : Joint.Ordinals.Inputs Γ) (a : Ready Γ rules) (c : Ready Γ Collect.rules)
    (z : Path Γ f a₀ r₀) (live : Pf Γ (.mem u (a₀ 7)) 0)
    (pr : Pf Γ (promiseF (a₀ 3) (a₀ 7) (f 10) (r₀ 0) (a₀ 0) u) 0) :
    Pf Γ (target f) (2^239+4*2^250) := by
  refine advance (d:=2^239+3*2^250) i k a c (z.first i) live pr (targetDepth f) ?_
  intro m Δ j v q good promise cut
  rw [target,Line.rename_comp]
  exact phase2 (Force.comp i v) (k.map v) (a.map v) (c.map v) (z.map v) good promise

theorem buildAll (i : Force.extend f (context (setupTheory Ω)) Γ)
    (k : Joint.Ordinals.Inputs Γ) (a : Ready Γ rules) (c : Ready Γ Collect.rules) :
    Pf Γ (target f) (2^253-3307) := by
  apply pad (d:=2^239+4*2^250+2^250+2^229) _ (by decide)
  refine withPath (d:=2^239+4*2^250+2^250) i a (targetDepth f) ?_
  intro m Δ j v a₀ r₀ z
  rw [target,Line.rename_comp]
  refine firstMaster (d:=2^239+4*2^250) (Force.comp i v) (a.map v) z
    (targetDepth (j ∘ f)) ?_
  intro m' Δ' j' v' u live pr
  rw [Line.rename_comp]
  have l := Force.comp v v'
  have ext := Force.comp i l
  exact phase1 ext (k.map l) (a.map l) (c.map l) (z.map v') live pr

open Search.Reflection.Operation.Forward.Joint
open private registeredClosed ordinalRule from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseFour

private theorem retained {p : HF.Formula 1} (h : p ∈ Ω) :
    p ∈ Five.initial (Lookup.seedSelected [] Ω) := by
  apply keptInitial
  exact List.mem_append_right _ (List.mem_append_right _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ h)))))))

attribute [local irreducible] context setupTheory Four

/-- In the actual selected site, the local obligations for the four
concrete mixtures suffice. No condition or history is given externally. -/
theorem assemble (paid : ∀ r ∈ rules ++ Collect.rules, closedAtInput r.sentence ∈ Ω) :
    Pf (context (Lookup.target (Lookup.seedSelected [] Ω))) (telescope 19 2 Four)
      (2^253-3307) := by
  let Ξ := Five.initial (Lookup.seedSelected [] Ω)
  let Δ := context (setupTheory Ξ)
  have i : Force.extend id Δ Δ := fun p h => by rw [renameId]; exact h
  have left := ordinalRule (r:=GroundRules.left) Ω (.tail _ List.mem_cons_self)
  have right := ordinalRule (r:=GroundRules.right) Ω (.tail _ (.tail _ List.mem_cons_self))
  have k : Order.Compose.Joint.Ordinals.Inputs Δ :=
    ⟨groundAt Ξ,registeredClosed i (setupExt _),
     registeredClosed i (setupKept left),registeredClosed i (setupKept right)⟩
  have a : Ready Δ rules :=
    fun r hr => registeredClosed i (setupKept (retained (paid r (List.mem_append_left _ hr))))
  have c : Ready Δ Collect.rules :=
    fun r hr => registeredClosed i (setupKept (retained (paid r (List.mem_append_right _ hr))))
  have h := buildAll (Ω:=Ξ) i k a c
  rw [target,renameId] at h
  exact pad h (by decide)

end

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
