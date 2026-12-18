import Q5Bounds.Q5.Lower.Frontend.CodePermutationOrderCut
import Q5Bounds.Q5.Lower.Frontend.CodePermutationCarrierLevels

/-! # Comparison transport inside one history

Fix the complete history at b. Induct on the coordinate in that
history with the graph and b fixed. At an earlier coordinate α the
history equation converts a comparison into the explicit step.
Restrict the history to α and rebuild the step with the mapped
endpoints. Rank and rawness come from the action data. Each smaller
test uses the induction hypothesis at its own coordinate. Convert
the resulting step back through the same equation. Generalise over
histories and cut this universal assertion once before constructing
the action at b.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Carrier
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get pad ap carry comp T)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (stepF coordinateF dep_step dep_fire dep_con dep_triple)
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)
open Order.Compose (Hit Goal done test depthTest renTest renCons renFire small up)
open Q5Bounds.Choice.SetForcing.Term (consistentF hasF rowF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
open private Line.rename_and Line.rename_comp Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {b F M S g x x' y y' t r r' i j u a a' : Fin n}
    {Q : HF.Formula n}

open GraphKit.Orders (dep_coord inLevelF)
open Order.Compose (renTriple renCoord renRows renEquation renIn renCons)
open Decide.Graph (entryEq)
open Line.Ground (inductionF progressiveF beforeF)
variable {α : Fin n}

namespace MoveAt

def onFour (F g t x x' y y' : Fin n) :=
  (entry F x x').imp ((entry F y y').imp ((tripleF g t x y).imp (tripleF g t x' y')))

def atCoord (F g t : Fin n) :=
  HF.Formula.all (.all (.all (.all (onFour (up4 F) (up4 g) (up4 t) 3 2 1 0))))

def claim (F g b t : Fin n) := (HF.Formula.mem t b).imp ((coordinateF t).imp (atCoord F g t))

def prior (F g b α : Fin n) := HF.Formula.all ((HF.Formula.mem 0 α.succ).imp
    (claim F.succ g.succ b.succ 0))

def statement (F g b : Fin n) := HF.Formula.all (claim F.succ g.succ b.succ 0)

def global (F b : Fin n) := HF.Formula.all ((Order.history 0 b.succ).imp
  (statement F.succ 0 b.succ))

theorem renFour (f : Fin n → Fin m) : rename f (onFour F g t x x' y y') =
    onFour (f F) (f g) (f t) (f x) (f x') (f y) (f y') := by
  simp only [onFour,rename,renTriple,entryEq]

theorem renCoordAt (f : Fin n → Fin m) : rename f (atCoord F g t) =
    atCoord (f F) (f g) (f t) := by
  simp only [atCoord,rename,renFour]
  rfl

theorem renClaim (f : Fin n → Fin m) : rename f (claim F g b t) =
    claim (f F) (f g) (f b) (f t) := by
  simp only [claim,rename,renCoord,renCoordAt]

theorem renPrior (f : Fin n → Fin m) : rename f (prior F g b α) =
    prior (f F) (f g) (f b) (f α) := by
  simp only [prior,rename,renClaim]
  rfl

theorem renSt (f : Fin n → Fin m) : rename f (statement F g b) =
    statement (f F) (f g) (f b) := by
  simp only [statement,rename,renClaim]
  rfl

theorem coordSize (F g t : Fin n) : depth (atCoord F g t) ≤ 50 := by
  simp only [atCoord,depth,onFour,entryDepth,Switch.tripleDepth]; decide

theorem claimSize (F g b t : Fin n) : depth (claim F g b t) ≤ 350 := by
  have a := coordSize F g t
  have z := dep_coord t
  simp only [claim,depth]; omega

theorem priorSize (F g b α : Fin n) : depth (prior F g b α) ≤ 352 := by
  have z := claimSize F.succ g.succ b.succ 0
  simp only [prior,depth]; omega

theorem stSize (F g b : Fin n) : depth (statement F g b) ≤ 351 := by
  have z := claimSize F.succ g.succ b.succ 0
  simp only [statement,depth]; omega

theorem globalSize (F b : Fin n) : depth (global F b) ≤ 353 := by
  have z := stSize F.succ 0 b.succ
  have u := Order.Compose.histDepth 0 b.succ
  simp only [global,depth]; omega

def predicate : HF.Formula 4 := claim 1 2 3 0

theorem specialize (h : Hit Γ (atCoord F g t) d) (s : d ≤ 1000) :
    Earlier Γ F g t := by
  intro m Δ f i p q r u l k e
  have z := h.map i
  rw [renCoordAt] at z
  have h₁ := z.atSlot p
  simp only [rename,renFour] at h₁
  have h₂ := h₁.atSlot q
  simp only [rename,renFour] at h₂
  have h₃ := h₂.atSlot r
  simp only [rename,renFour] at h₃
  have h₄ := h₃.atSlot u
  rw [renFour] at h₄
  exact pad (((h₄.ap l).ap k).ap e).pf (by unfold T; omega)

end MoveAt

def comparisonRule : GroundRules.Rule :=
  GroundRules.Rule.induct MoveAt.predicate (by decide) ((MoveAt.claimSize ..).trans (by decide))

namespace MoveAt

theorem close (law : Order.closed n comparisonRule.sentence ∈ Γ)
    (h : Pf Γ (.all ((prior F.succ g.succ b.succ 0).imp
      (claim F.succ g.succ b.succ 0))) d) : Pf Γ (statement F g b) (max 6 d+1) := by
  have r := Foundation.reopenAt (p:=inductionF predicate) (SetArithmetic.three F g b)
    (by rw [Line.Ground.depth_induction]; have z : depth predicate ≤ 350 := claimSize ..; omega) law
  simp only [inductionF,progressiveF,beforeF,predicate,rename,renClaim] at r
  exact ap r h

theorem smaller (p : Pf Γ (prior F g b α) 0) (m : Pf Γ (.mem t α) 0)
    (tb : Pf Γ (.mem t b) 24) (ct : Pf Γ (coordinateF t) 0) : Earlier Γ F g t := by
  have z := (Hit.mk p ((priorSize ..).trans (by decide))).atSlot t
  rw [rename,renClaim] at z
  intro m' Δ f i
  exact specialize (((z.ap m).ap tb).ap ct) (by decide) i

theorem instantiate (p : Pf Γ (global F b) 0)
    (hist : Pf Γ (Order.history g b) 24) (m : Pf Γ (.mem t b) 0)
    (ct : Pf Γ (coordinateF t) 0) : Earlier Γ F g t := by
  have z := (Hit.mk p ((globalSize ..).trans (by decide))).atSlot g
  rw [rename,Order.renameHistory,renSt] at z
  have x := (z.ap hist).atSlot t
  rw [renClaim] at x
  intro m' Δ f i
  exact specialize ((x.ap m).ap ct) (by decide) i

theorem mapBounds (a : Bounds Γ F) (j : Force.extend f Γ Δ) : Bounds Δ (f F) :=
  ⟨fun k => a.ranksAt (comp j k),fun k => a.indicesAt (comp j k)⟩

structure Stage (Γ : List (HF.Formula n)) (F S b M g α : Fin n) : Prop where
  root : Data Γ b M F S
  bounds : Bounds Γ F
  hist : Pf Γ (Order.history g b) 24
  prev : Pf Γ (prior F g b α) 0
  mem : Pf Γ (.mem α b) 0
  coord : Pf Γ (coordinateF α) 0

theorem Stage.map (s : Stage Γ F S b M g α) (j : Force.extend f Γ Δ) :
    Stage Δ (f F) (f S) (f b) (f M) (f g) (f α) := by
  have h := carry j s.hist
  have u := carry j s.prev
  have c := carry j s.coord
  rw [Order.renameHistory] at h
  rw [renPrior] at u
  rw [renCoord] at c
  exact ⟨s.root.map j,mapBounds s.bounds j,h,u,carry j s.mem,c⟩

theorem Stage.lower (s : Stage Γ F S b M g α) :
    Pf Γ (Order.history g α) 140 := by
  let P := HF.Formula.mem 0 α.succ
  have z : Hit Γ (.all (.imp (.mem 0 b.succ) (Order.Compose.rows g.succ 0))) 24 :=
    ⟨s.hist,(Order.Compose.histDepth g b).trans (by decide)⟩
  have j := Order.added P Γ
  have step := s.map j
  have w : Pf (P :: Γ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have t := Order.Compose.trans (Order.Compose.ordOfReg step.root.high.reg) step.mem w
  have u := (z.fresh.under P).ap t
  exact pad ((done u.pf).imp.all ((Order.Compose.histDepth g α).trans (by decide))) (by decide)

theorem Stage.atTest (s : Stage Γ F S b M g α)
    (orig : Pf Γ (Order.record g α x y) 0)
    (l : Pf Γ (entry F x x') 0) (k : Pf Γ (entry F y y') 0)
    (m : Pf Γ (.mem t α) 0) (ct : Pf Γ (coordinateF t) 0)
    (r0 : Pf Γ (test g x' t r') 0) : Pf Γ (consistentF g x' y' t r') (30*T+3) := by
  have v := Order.Compose.trans (Order.Compose.ordOfReg s.root.high.reg) s.mem m
  let P := HF.Formula.mem t b
  have j := plusHyp Γ P
  have e : Pf (P :: Γ) P 24 := get List.mem_cons_self
  have a := s.root.map j
  refine cite (Q:=consistentF g x' y' t r') (e:=30*T) v (of_decide_eq_true rfl)
    ((dep_con ..).trans (by decide)) ?_
  exact consistentBelow a.high a.ext a.pairs a.sw a.fn a.rev a.desc a.levels
    (smaller (extra P s.prev) (extra P m) e (extra P ct))
    (extra P orig) (extra P l) (extra P k) (extra P m) (extra P ct) (extra P r0) e

theorem Stage.transform (s : Stage Γ F S b M g α)
    (orig : Pf Γ (Order.record g α x y) 0)
    (l : Pf Γ (entry F x x') 0) (k : Pf Γ (entry F y y') 0) :
    Pf Γ (stepF g α x' y') (30*T+90) := by
  have u := Order.Compose.unpack (orderRecord orig).right.pf
  have a := s.root
  have e := selfExtension Γ
  have c := pad s.coord (show 0 ≤ 48 by decide)
  have left := a.keeps e x x' α l c (pad u.left.pf (by decide))
  have right := a.keeps e y y' α k c (pad u.right.left.pf (by decide))
  let P := Order.Compose.raw x
  have raw := rawAt a.keeps a.sw a.desc s.bounds (plusHyp Γ P)
    x x' (extra P l) (get List.mem_cons_self)
  have w := cite u.right.right.left.pf ((Order.Compose.depthRaw ..).trans (by decide))
    ((Order.Compose.depthRaw ..).trans (by decide)) raw
  refine Order.Compose.build (d:=30*T+4) (pad left (by decide)) (pad right (by decide))
    (pad w (by decide)) ?_
  intro m Δ f j t r i ct test₀
  have o := carry j orig
  rw [Order.renameRecord] at o
  exact pad ((s.map j).atTest o (x':=f x') (y':=f y') (carry j l) (carry j k) i ct test₀)
    (by decide)

theorem Stage.turn (s : Stage Γ F S b M g α)
    (l : Pf Γ (entry F x x') 0) (k : Pf Γ (entry F y y') 0)
    (e : Pf Γ (tripleF g α x y) 0) : Pf Γ (tripleF g α x' y') (30*T+94) := by
  have step := ((rowAt s.hist s.mem x y).left.ap e).pf
  have h := Order.Compose.histDepth g α
  have u := dep_step g α x y
  let P := Order.record g α x y
  have sz : depth P ≤ 430 := by unfold P; rw [Order.record,depth_and]; omega
  have rec0 : Pf Γ P 164 := (done s.lower).leftRight (done step) sz
  have w := (s.map (plusHyp Γ P)).transform (x:=x) (y:=y) (get List.mem_cons_self)
    (extra P l) (extra P k)
  have z := cite rec0 (sz.trans (by decide)) ((dep_step ..).trans (by decide)) w
  exact ((rowAt s.hist s.mem x' y').right.ap z).pf

theorem Stage.atAll (s : Stage Γ F S b M g α) :
    Pf Γ (atCoord F g α) (30*T+116) := by
  let v := up4 (n:=n)
  have i := comp (comp (up Γ) (up _)) (comp (up _) (up _))
  have l := comp i (Force.addContext _ (entry (v F) 3 2))
  have r := comp l (Force.addContext _ (entry (v F) 1 0))
  have z := comp r (Force.addContext _ (tripleF (v g) (v α) 3 1))
  have h := (s.map z).turn (x:=3) (x':=2) (y:=1) (y':=0)
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)
  exact (done h).imp.imp.imp.all.all.all.all ((coordSize ..).trans (by decide))

theorem fixed (a : Data Γ b M F S) (bounds : Bounds Γ F)
    (law : Order.closed n comparisonRule.sentence ∈ Γ)
    (h : Pf Γ (Order.history g b) 24) : Pf Γ (statement F g b) (30*T+127) := by
  let P := prior F.succ g.succ b.succ 0
  let R := HF.Formula.mem 0 b.succ
  let C := coordinateF (0 : Fin (n+1))
  have i := comp (Order.added P Γ) (Force.addContext _ R)
  have z := comp i (Force.addContext _ C)
  have hs := carry z h
  rw [Order.renameHistory] at hs
  have s : Stage (C :: R :: P :: Γ.map (rename Fin.succ)) F.succ S.succ b.succ M.succ g.succ 0 :=
    ⟨a.map z,mapBounds bounds z,hs,get (.tail _ (.tail _ List.mem_cons_self)),
      get (.tail _ List.mem_cons_self),get List.mem_cons_self⟩
  refine close (d:=30*T+126) law ?_
  have u := priorSize F.succ g.succ b.succ 0
  have v := claimSize F.succ g.succ b.succ 0
  exact (done s.atAll).imp.imp.imp.all (by
    change depth (.all ((prior F.succ g.succ b.succ 0).imp (claim F.succ g.succ b.succ 0))) ≤ 430
    simp only [depth]; omega)

private theorem mapClosed {u : HF.Formula 0} (i : Force.extend f Γ Δ)
    (h : Order.closed n u ∈ Γ) : Order.closed m u ∈ Δ := by
  have a := i _ h
  rw [Order.closed,Line.rename_comp,show f ∘ Fin.elim0 = Fin.elim0 from
    funext fun j => j.elim0] at a
  exact a

theorem prove (a : Data Γ b M F S) (bounds : Bounds Γ F)
    (law : Order.closed n comparisonRule.sentence ∈ Γ) : Pf Γ (global F b) (30*T+133) := by
  have i := Order.added (Order.history 0 b.succ) Γ
  have p := fixed (a.map i) (mapBounds bounds i) (mapClosed i law) (g:=0) (get List.mem_cons_self)
  exact (done p).imp.all ((globalSize ..).trans (by decide))

theorem action (a : Data Γ b M F S) (bounds : Bounds Γ F)
    (h : Pf Γ (global F b) 0) : Action Γ b F := by
  refine ⟨rawAt a.keeps a.sw a.desc bounds,?_⟩
  intro m Δ f i g x x' y y' t r p l k tb ct o
  have u := a.map i
  have z := carry i h
  simp only [global,rename,Order.renameHistory,renSt] at z
  exact consistentAt u.high u.ext u.pairs u.sw u.fn u.rev u.desc u.levels
    (instantiate z (orderRecord p).left.pf tb ct) p l k tb ct o

end MoveAt

theorem Data.useAction (a : Data Γ b M F S)
    (law : Order.closed n comparisonRule.sentence ∈ Γ) (bounds : Bounds Γ F)
    (size : depth Q ≤ 1000) (body : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
      Action Δ b F → Pf Δ Q (35*T+307)) : Pf Γ Q (35*T+310) := by
  let P := MoveAt.global F b
  have i := plusHyp Γ P
  exact cite (Q:=Q) (e:=35*T+307) (MoveAt.prove a bounds law) ((MoveAt.globalSize ..).trans (by decide)) size
    (body i (MoveAt.action (a.map i) (MoveAt.mapBounds bounds i) (get List.mem_cons_self)))

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Carrier
end
