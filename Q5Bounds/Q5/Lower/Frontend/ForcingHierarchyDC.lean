import Q5Bounds.Q5.Lower.Frontend.CodeGroundInduct
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphCollectOpen
import Q5Bounds.Q5.Lower.Frontend.CodePreparedPack
import Q5Bounds.Q5.Lower.Frontend.GenericZFDCCost

/-! # Ordinary induction with the two order tables and their height -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Hierarchy.FirstHead
open Q5Bounds.Q5 Q5Bounds.Q5.Lower GraphKit
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing Source.Forcing.Realize

open SetArithmetic (rename two three)
open Line.Ground (beforeF inductionF progressiveF)
open Force (K Pf get pad ap)
open Q5Bounds.Frontend.SetProof.Order (extra)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Critical.allOrder Critical.sets Critical.lim
  from Q5Bounds.Q5.Lower.Frontend.GenericZFDCDepth

variable {n d e : Nat} {Γ : List (HF.Formula n)}

def test : HF.Formula 5 := rename (three 0 1 1) Checks.formula

def success : HF.Formula 5 := rename (three 2 3 0) allForceDC

/-- Slots are the length, carrier, relation and height. -/
def predicate : HF.Formula 4 :=
  .imp (.mem 0 3) (.all (.imp test success))

def law := Foundation.close (inductionF predicate)

def checks : HF.Formula 3 :=
  .all (.imp (.mem 0 3) (.imp (Orders.coordinateF 0) (ex test)))

def bad (κ : Fin n) := rename (fun _ => κ) (ex Critical.container)

def localBad (w κ : Fin n) := rename (two w κ) (boundedBy Critical.container)

/-- For every smaller length with the full induction hypothesis, a failed
    instance at a check gives a container at this same height. -/
def locate : HF.Formula 3 :=
  .all (.imp (beforeF predicate) (.imp (.mem 0 3)
    (.all (.imp test ((success.imp .bot).imp (bad 4))))))

theorem room {p : HF.Formula n} (h : depth p ≤ 700) : price p + 64 ≤ K := by
  unfold price K
  omega

theorem fits {p : HF.Formula n} (h : depth p ≤ 700) : price p ≤ K :=
  (Nat.le_add_right _ 64).trans (room h)

theorem testDepth : depth test ≤ 430 := (depth_rename _ _).le.trans Checks.small
theorem successDepth : depth success ≤ 500 := (depth_rename _ _).le.trans Critical.allOrder

private theorem predSmall {P Q : HF.Formula 5}
    (u : depth P ≤ 430) (v : depth Q ≤ 500) :
    depth (.imp (.mem 0 3) (.all (.imp P Q))) ≤ 503 := by
  simp only [depth]
  omega

theorem predicateDepth : depth predicate ≤ 503 := predSmall testDepth successDepth

private theorem renamedDepth {u : HF.Formula 2} (κ : Fin n) (h : depth u ≤ 620) :
    depth (rename (fun _ => κ) (ex u)) ≤ 623 := by
  rw [depth_rename,depth_ex]
  exact Nat.add_le_add_right h 3

theorem badDepth (κ : Fin n) : depth (bad κ) ≤ 623 :=
  renamedDepth κ Critical.containerDepth

private theorem raisedBad (u : HF.Formula 1) :
    rename Fin.succ (rename Fin.succ (rename (fun _ => (2 : Fin 3)) u)) =
      rename (fun _ => (4 : Fin 5)) u := by
  rw [Line.rename_comp,Line.rename_comp]
  rfl

private theorem locateSmall {P Q B : HF.Formula 5} {H : HF.Formula 4}
    (u : depth P ≤ 430) (v : depth Q ≤ 500) (p : depth H ≤ 503) (b : depth B ≤ 623) :
    depth (.all (.imp (beforeF H) (.imp (.mem 0 3)
      (.all (.imp P ((Q.imp .bot).imp B)))))) ≤ 632 := by
  simp only [beforeF,depth,depth_rename]
  omega

theorem locateDepth : depth locate ≤ 632 :=
  locateSmall testDepth successDepth predicateDepth (badDepth 4)

theorem checksDepth : depth checks ≤ 436 := by
  have u := testDepth
  have v := Orders.dep_coord (0 : Fin 4)
  simp only [checks,depth,depth_ex]
  omega

private theorem lawSmall (P : HF.Formula 4) (h : depth P ≤ 503) :
    depth (Foundation.close (inductionF P)) ≤ 511 := by
  change depth (.all (.all (.all (inductionF P)))) ≤ 511
  rw [depth,depth,depth,Line.Ground.depth_induction]
  omega

theorem lawDepth : depth law ≤ 511 := lawSmall _ predicateDepth

open Source (Deduction)
open Source.Forcing.Realize.Critical (context)

theorem closeAtSetup (p : HF.Formula 4) (hp : depth p ≤ 503) :
    Deduction context (ambient (Foundation.close (inductionF p)) Fin.elim0)
      (2^255) (2^253 + 4642) :=
  GroundRules.inductionAt p (by decide) (hp.trans (by decide))

theorem inductionAtSetup :
    Deduction context (ambient law Fin.elim0) (2^255) (2^253 + 4642) :=
  closeAtSetup predicate predicateDepth

theorem reopen {Γ : List (HF.Formula 3)} (h : Order.closed 3 law ∈ Γ) :
    Pf Γ (inductionF predicate) 128 := by
  apply Foundation.reopen _ (by decide) h
  rw [Line.Ground.depth_induction]
  have p := predicateDepth
  omega

theorem refute {w κ l a : Fin n}
    (up : Pf Γ ((bad κ).imp (bad l)) d)
    (reflect : Pf Γ ((bad l).imp (localBad a l)) d)
    (back : Pf Γ ((localBad a l).imp (localBad w κ)) d)
    (exclude : Pf Γ ((localBad w κ).imp .bot) d) :
    Pf Γ ((bad κ).imp .bot) (d+6) := by
  have b : Pf (bad κ :: Γ) (bad κ) 0 := get List.mem_cons_self
  have f := ap (extra _ exclude) (ap (extra _ back) (ap (extra _ reflect) (ap (extra _ up) b)))
  apply f.impI.enlarge (max_le le_rfl (fits ?_)) (by omega)
  have u := badDepth κ
  rw [depth,depth]
  omega

private theorem step {Δ : List (HF.Formula 5)} {P Q B : HF.Formula 5}
    (p : depth P ≤ 430) (q : depth Q ≤ 500)
    (h : Pf Δ (P.imp ((Q.imp .bot).imp B)) d)
    (ban : Pf Δ (B.imp .bot) d) :
    Pf Δ (P.imp Q) (d+15) := by
  let r := Q.imp .bot
  have s : Pf (r :: P :: Δ) r 0 := get List.mem_cons_self
  have t : Pf (r :: P :: Δ) P 0 := get (.tail _ List.mem_cons_self)
  have b := ap (ap (extra r (extra P h)) t) s
  have u := ap (extra r (extra P ban)) b
  apply u.impI.classical.impI.enlarge _ (by omega)
  simp only [price,K,r,depth]
  omega

private theorem progress {Δ : List (HF.Formula 3)} {P Q : HF.Formula 5}
    {H : HF.Formula 4} {B : HF.Formula 3}
    (p : depth P ≤ 430) (q : depth Q ≤ 500)
    (m : depth H ≤ 505) (b : depth B ≤ 623)
    (h : Pf Δ (.all (.imp H (.imp (.mem 0 3)
      (.all (.imp P ((Q.imp .bot).imp (rename Fin.succ (rename Fin.succ B)))))))) d)
    (ban : Pf Δ (B.imp .bot) d) :
    Pf Δ (.all (.imp H (.imp (.mem 0 3) (.all (P.imp Q))))) (d+34) := by
  let a := HF.Formula.mem (0 : Fin 4) 3
  let Θ := a :: H :: Δ.map (rename Fin.succ)
  have ih : Pf Θ H 0 := get (.tail _ List.mem_cons_self)
  have hi : Pf Θ a 0 := get List.mem_cons_self
  have t := h.fresh.enlarge
    (max_le le_rfl (fits (by simp only [depth,depth_rename]; omega))) le_rfl
  have u := ap (ap (extra a (extra H t)) ih) hi
  have v : Pf Θ ((rename Fin.succ B).imp .bot) d :=
    extra _ (extra _ (ban.subst Fin.succ))
  have j := u.fresh.enlarge
    (max_le le_rfl (fits (by simp only [depth,depth_rename]; omega))) le_rfl
  have k := step p q j (pad (v.subst Fin.succ) (by omega))
  apply k.allI.impI.impI.allI.enlarge _ (by omega)
  simp only [price,K,a,depth]
  omega

private theorem keep {Δ : List (HF.Formula 4)} {P Q : HF.Formula 5}
    (p : depth P ≤ 430) (q : depth Q ≤ 500)
    (h : Pf Δ (.all (P.imp Q)) d) (a : Pf Δ (ex P) d) :
    Pf Δ (ex (andF P Q)) (d+87) := by
  have t : Pf (P :: Δ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have k := h.fresh.enlarge (max_le le_rfl (fits (by simp only [depth]; omega))) le_rfl
  have b := ap (extra _ k) t
  have u : depth (andF P Q) ≤ 510 := by rw [depth_and]; omega
  have v : depth (ex (andF P Q)) ≤ 513 := by rw [depth_ex]; omega
  have yes := (t.andI b (fits (u.trans (by decide)))).exFresh (fits (v.trans (by decide)))
  apply pad (a.exE yes (room (by rw [depth_ex]; omega)) (room (v.trans (by decide))))
  omega

private theorem coordinate {Δ : List (HF.Formula 3)} {P Q : HF.Formula 5} {q : HF.Formula 4}
    (r : depth P ≤ 430) (s : depth Q ≤ 500) (b : depth q ≤ 200)
    (all : Pf Δ (.all (.imp (.mem 0 3) (.all (P.imp Q)))) d)
    (c : Pf Δ (.all (.imp (.mem 0 3) (.imp q (ex P)))) d) :
    Pf Δ (.all (.imp (.mem 0 3) (.imp q (ex (andF P Q))))) (d+99) := by
  let p := HF.Formula.mem (0 : Fin 4) 3
  let Θ := q :: p :: Δ.map (rename Fin.succ)
  have i : Pf Θ p 0 := get (.tail _ List.mem_cons_self)
  have j : Pf Θ q 0 := get List.mem_cons_self
  have h := all.fresh.enlarge (max_le le_rfl (fits (by simp only [depth]; omega))) le_rfl
  have k := c.fresh.enlarge (max_le le_rfl (fits (by simp only [depth,depth_ex]; omega))) le_rfl
  have t := ap (extra q (extra p h)) i
  have u := ap (ap (extra q (extra p k)) i) j
  have v := keep r s (pad t (show _ ≤ d+4 by omega)) u
  apply v.impI.impI.allI.enlarge _ (by omega)
  simp only [price,K,p,depth,depth_ex,depth_and]
  omega

private theorem beforeDepth {H : HF.Formula 4} (u : depth H ≤ 503) :
    depth (beforeF H) ≤ 505 := by
  rw [beforeF,depth,depth,depth,depth_rename]
  omega

private theorem progressAt {Δ : List (HF.Formula 3)} {P Q B' : HF.Formula 5}
    {H : HF.Formula 4} {B : HF.Formula 3}
    (p : depth P ≤ 430) (q : depth Q ≤ 500)
    (m : depth H ≤ 505) (b : depth B ≤ 623)
    (e : rename Fin.succ (rename Fin.succ B) = B')
    (h : Pf Δ (.all (.imp H (.imp (.mem 0 3)
      (.all (.imp P ((Q.imp .bot).imp B')))))) d)
    (ban : Pf Δ (B.imp .bot) d) :
    Pf Δ (.all (.imp H (.imp (.mem 0 3) (.all (P.imp Q))))) (d+34) := by
  subst B'
  exact progress p q m b h ban

theorem first {Δ : List (HF.Formula 3)}
    (failure : Pf Δ locate d) (ban : Pf Δ ((bad 2).imp .bot) d) :
    Pf Δ (progressiveF predicate) (d+34) :=
  progressAt (B':=bad 4) testDepth successDepth (beforeDepth predicateDepth)
    (badDepth 2) (raisedBad (ex Critical.container)) failure ban

theorem order {Δ : List (HF.Formula 3)}
    (lawIn : Order.closed 3 law ∈ Δ) (c : Pf Δ checks d)
    (failure : Pf Δ locate d) (ban : Pf Δ ((bad 2).imp .bot) d) :
    Pf Δ dcOrder (d+228) := by
  have h := ap (reopen lawIn) (first failure ban)
  exact pad (coordinate testDepth successDepth (Orders.dep_coord 0) h (pad c (by omega))) (by omega)

open Prepared (telescope shiftSlots closeBlock telescopeDepth)
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock

def carrier : HF.Formula 3 := rename (two 0 2) (Orders.setF Orders.carrierF)
def relation : HF.Formula 3 := rename (two 1 2) (Orders.setF Orders.edgeF)
def limit : HF.Formula 3 := rename (fun _ => 2) Orders.limitStage

private theorem assemble {Δ : List (HF.Formula 3)} {P Q R : HF.Formula 3} {L : HF.Formula 1}
    (l : Pf Δ (rename (fun _ => 2) L) d)
    (p : Pf Δ P d) (q : Pf Δ Q d) (r : Pf Δ R d)
    (b : depth (andF L (ex (ex (andF P (andF Q R))))) ≤ 550) :
    Pf Δ (rename (fun _ => 2) (andF L (ex (ex (andF P (andF Q R)))))) (d+96) := by
  have cap := fits ((depth_rename (fun _ => (2 : Fin 3)) _).le.trans (b.trans (by decide)))
  rw [Line.rename_and] at cap ⊢
  simp only [depth_and,depth_ex] at b
  have h := q.andI r (fits (by rw [depth_and]; omega))
  let u := andF P (andF Q R)
  have s : Pf Δ (rename id u) (d+48) := by
    rw [renameId]
    exact pad (p.andI h (fits (by simp only [depth_and]; omega))) (by omega)
  have t := closeBlock (r:=1) (m:=2) (f:=id) (u:=u) s
    (fits (by rw [telescopeDepth]; simp only [u,depth_and]; omega))
  have eq : id ∘ shiftSlots 1 2 = fun _ => (2 : Fin 3) :=
    funext (Fin.cases rfl fun i => i.elim0)
  rw [eq] at t
  exact pad (l.andI t cap) (by omega)

def inputs : List (HF.Formula 3) :=
  [Order.closed 3 law,limit,carrier,relation,checks,locate,(bad 2).imp .bot]

theorem head : Pf inputs (rename (fun _ => 2) goodHead) 324 := by
  have u : Pf inputs checks 0 := get (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have v : Pf inputs locate 0 := get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  have w : Pf inputs ((bad 2).imp .bot) 0 :=
    get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
  exact assemble (L:=Orders.limitStage) (P:=carrier) (Q:=relation) (R:=dcOrder)
    (get (.tail _ (.head _))) (get (.tail _ (.tail _ (.head _))))
    (get (.tail _ (.tail _ (.tail _ (.head _))))) (order (.head _) u v w) Critical.goodHeadDepth

open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open GraphCollect (opened)
open ForcedFinish.Link.Accept.Natural (shift)

private theorem fresh {F : Ctx} {Δ : Assumptions F} {p : Form (.raw :: F)}
    (i : Deduction Δ (ambient law Fin.elim0) (2^255) d) :
    Deduction (p :: liftHyps .raw Δ) (ambient law Fin.elim0) (2^255) (d+2) := by
  have t := i.lift .raw
  rw [shift] at t
  have z : (fun j : Fin 0 => (Fin.elim0 j : Raw F).weakenFree Kind.raw) =
      Fin.elim0 := funext fun i => i.elim0
  rw [z] at t
  exact t.weaken _

theorem inductionOpened :
    Deduction opened (ambient law Fin.elim0) (2^255) (2^253+4646) :=
  fresh (fresh inductionAtSetup)

theorem readHead {F : Ctx} {Δ : Assumptions F} {σ : Fin 3 → Raw F}
    (live : ∀ i, Deduction Δ (_root_.LaverWA0.RawAccessibleNames.guard (σ i)) K d)
    (ind : Deduction Δ (ambient law Fin.elim0) K d)
    (l : Deduction Δ (ambient limit σ) K d)
    (c : Deduction Δ (ambient carrier σ) K d)
    (r : Deduction Δ (ambient relation σ) K d)
    (a : Deduction Δ (ambient checks σ) K d)
    (f : Deduction Δ (ambient locate σ) K d)
    (b : Deduction Δ (ambient ((bad 2).imp .bot) σ) K d) :
    Deduction Δ (ambient goodHead (fun _ => σ 2)) K (d+324) := by
  have s : Supply Δ σ inputs K d := by
    refine ⟨live,?_⟩
    intro u hu
    simp only [inputs,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [Order.closed,Line.read_rename,Line.read_ambient,
        show σ ∘ (Fin.elim0 : Fin 0 → Fin 3) = Fin.elim0 from funext fun i => i.elim0]
      exact ind
    all_goals rw [Line.read_ambient]
    · exact l
    · exact c
    · exact r
    · exact a
    · exact f
    · exact b
  have t := head.transport le_rfl s
  rw [Line.read_rename,Line.read_ambient] at t
  exact t

end Q5Bounds.Frontend.SetProof.Hierarchy.FirstHead
end
