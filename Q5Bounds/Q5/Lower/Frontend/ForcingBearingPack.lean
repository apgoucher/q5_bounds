import Q5Bounds.Q5.Lower.Frontend.ForcingBearingStep

/-! # Closing the bounded site witnesses after the two pin steps -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.Pin
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing Source.Forcing.Realize
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (cutF dep_cut)
open Force (Pf K get ap pad carry)
open Order.Compose (Hit Goal done)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {A B C D S W e c q p t y : Fin n}

open GraphKit
open Q5Bounds.Frontend.SetProof.Order
open private Given Given.mk Given.pf Given.left Given.right Given.split
  from Q5Bounds.Q5.Lower.Frontend.CodeOrderRegular
open private anchorDepth from Q5Bounds.Q5.Lower.Frontend.ForcingBearing
open private Part both one from Q5Bounds.Q5.Lower.Frontend.CodePreparedPack
open private Link.height_depth from Q5Bounds.Q5.Lower.Frontend.CodeLinkData
open private Search.orderDepth from Q5Bounds.Q5.Lower.Frontend.CodeSetSearchDepth
open private bearingSize from Q5Bounds.Q5.Lower.Frontend.CodePreparedForce

variable {a : Fin 8 → Fin n} {g : Fin 19 → Fin n}

private theorem wrap {r m h : Nat} {u : HF.Formula (r+m)} {j : Fin (r+m) → Fin n}
    (x : Part Γ (rename j u) d h) (l : depth (telescope r m u) ≤ 2^254-64) :
    Pf Γ (rename (j ∘ shiftSlots r m) (telescope r m u)) (d+h+m*12) := by
  rw [telescopeDepth] at l
  have b : price (rename j u) ≤ K := by
    rw [price,depth_rename]
    unfold K
    omega
  refine closeBlock (f:=j) (u:=u) (r:=r) (m:=m) (x b) ?_
  rw [price,telescopeDepth]
  unfold K
  omega

private def lastBody : HF.Formula 9 := andF (.eq 6 8)
  (rename Fin.castSucc (Premise.data Orders.both (Clause.laws tests.clauses)))

private def copyHeight (a : Fin 8 → Fin n) (i : Fin 9) : Fin n :=
  if h : i.val < 8 then a ⟨i.val,h⟩ else a 6

private theorem stages (eq : EqEnv Γ) (h : Pf Γ (rename a anchor) 0) :
    Pf Γ (rename (fun _ => a 6) Link.lastHeight) 144 ∧
    Pf Γ (rename (fun _ => a 6) cofinalHeads) 144 := by
  have i := Given.mk h ((depth_rename a anchor).le.trans (anchorDepth.trans (by decide)))
  have w := Given.right (Given.split i)
  have z := Given.right (Given.split (Given.right (Given.split (Given.right (Given.split w)))))
  rw [Premise.atIndex,Line.rename_comp] at z
  have v : Part Γ (rename (copyHeight a) lastBody) 24 24 := by
    rw [lastBody,Line.rename_and,Line.rename_comp]
    have e : copyHeight a ∘ Fin.castSucc = a := by
      funext j
      simp only [Function.comp_apply,copyHeight,Fin.val_castSucc,dif_pos j.isLt]
    rw [e]
    exact both (one (pad (eq.refl (a 6)) (by decide))) (one (Given.pf (Given.left (Given.split i))))
  have top : telescope 1 8 lastBody = Link.lastHeight := rfl
  have depthH : depth (telescope 1 8 lastBody) ≤ 2^254-64 := by
    rw [top]
    exact Link.height_depth.trans (by decide)
  have r := wrap (r:=1) (m:=8) v depthH
  have e : copyHeight a ∘ shiftSlots 1 8 = fun _ => a 6 := by
    funext j
    exact Fin.cases rfl (fun k => k.elim0) j
  rw [e,top] at r
  exact ⟨r,pad (Given.pf z) (by decide)⟩

private def lastOrder : HF.Formula 4 :=
  andF (Premise.atIndex Link.lastHeight 0) <| andF (Premise.atIndex cofinalHeads 0) <|
  andF (rename (two 1 0) (Orders.setF Orders.carrierF)) <|
  andF (rename (two 2 0) (Orders.setF Orders.edgeF))
    (rename (two 3 0) NameTests.nameSet)

def fields (g : Fin 19 → Fin n) : Fin 14 → Fin n := g ∘ shiftSlots 14 5
def args (g : Fin 19 → Fin n) : Fin 6 → Fin n := fields g ∘ shiftSlots 6 8

private theorem site (z : Steps Γ g C S c) (last : Pf Γ (rename (fields g) terminal) P) :
    Pf Γ (rename (args g) (siteAt location)) (P+60) := by
  let j : Fin 4 → Fin n := Fin.cases (g 11) (three (g 14) (g 15) (g 16))
  obtain ⟨h,u⟩ := stages z.ground.equality z.graph
  have m : Part Γ (rename j lastOrder) P 48 := by
    simp only [lastOrder,Premise.atIndex,Line.rename_and,Line.rename_comp,SetArithmetic.two_map]
    simp only [terminal,Line.rename_and,Line.rename_comp,SetArithmetic.two_map] at last
    exact both (one (pad h (by decide))) (both (one (pad u (by decide))) (one last))
  have e : telescope 3 1 lastOrder = Link.orderF := rfl
  have l : depth (telescope 3 1 lastOrder) ≤ 2^254-64 := by
    rw [e]
    exact Search.orderDepth.trans (by decide)
  have v := wrap (r:=3) (m:=1) m l
  have p : j ∘ shiftSlots 3 1 = three (g 14) (g 15) (g 16) := by
    funext i
    rfl
  rw [e,p] at v
  rw [siteAt,Line.rename_comp,SetArithmetic.three_map]
  exact v

open Q5Bounds.Frontend.SetProof.Order.Compose (Ground intersection Q levelsOf)
open private fivePrice from Q5Bounds.Q5.Lower.Frontend.CodePrepared
variable {Ω : List (HF.Formula 1)}

private theorem source {u : HF.Formula 0} (h : closedAtInput u ∈ Ω) :
    closed 9 u ∈ withGraph Ω := by
  have p : rename (shiftSlots 1 8) (closedAtInput u) ∈
      (Line.acceptable :: Ω).map (rename (shiftSlots 1 8)) :=
    List.mem_map_of_mem (.tail _ h)
  rw [closedAtInput,Line.rename_comp,
    show shiftSlots 1 8 ∘ (Fin.elim0 : Fin 0 → Fin 1) = Fin.elim0
      from funext fun i => i.elim0] at p
  exact .tail _ p

/-- The background for the four cut existence proofs is available
from the ordinary order inputs, independently of step composition. -/
theorem ground (eq : Equality Ω) (meet : closedAtInput intersection ∈ Ω)
    (lev : closedAtInput (Foundation.close (Line.Ground.inductionF Q)) ∈ Ω) :
    Ground (withGraph Ω) :=
  ⟨⟨source eq.refl,source eq.symm,source eq.trans,source eq.mem⟩,
   source meet,levelsOf (source lev)⟩

def scope (Ω : List (HF.Formula 1)) {k : Nat} (u : HF.Formula (9+k)) :=
  u :: (withGraph Ω).map (rename (shiftSlots 9 k))

/-- The remaining witnesses may include additional data used to prove
validity or the two conditional trigger inequalities. -/
structure Witnesses (Γ : List (HF.Formula n)) (g : Fin 19 → Fin n) (C S c : Fin n) : Prop
    extends Steps Γ g C S c, Tables Γ g where
  lastSets : Pf Γ (rename (fields g) terminal) P
  check : Pf Γ (inputAt (g 17) (g 18)) P
  live : Pf Γ (.mem (g 17) (g 16)) P

private theorem chosenPrice {w : HF.Formula 6} (sm : depth w ≤ 2^252) :
    price (chosen w) + 64 ≤ K := by
  rw [chosen]
  exact fivePrice (bearingSize sm)

private theorem useAllocation {u : HF.Formula (9+k)} {v : HF.Formula 1} {z : Fin (9+k)}
    (allocation : Pf (withGraph Ω) (telescope 9 k u) d)
    (size : price (telescope 9 k u) + 64 ≤ K)
    (height : max d (P+926+k*48)+3 ≤ 2^253-2800)
    (input : z = shiftSlots 9 k 8)
    (body : Pf (scope Ω u) (rename (fun _ => z) v) (P+926))
    (cap : price v + 64 ≤ K) : Pf (withGraph Ω) (rename (shiftSlots 1 8) v) (2^253-2800) := by
  have goal : Pf (scope Ω u)
      (rename (shiftSlots 9 k) (rename (shiftSlots 1 8) v)) (P+926) := by
    rw [Line.rename_comp]
    have f : shiftSlots 9 k ∘ shiftSlots 1 8 = fun _ => z := by
      rw [input]
      funext j
      exact Fin.cases rfl (fun x => x.elim0) j
    rw [f]
    exact body
  have sm : price (rename (shiftSlots 1 8) v) + 64 ≤ K := by
    rw [price,depth_rename]
    exact cap
  exact pad (openBlock (n:=9) (m:=k) (u:=u)
    (v:=rename (shiftSlots 1 8) v) allocation goal size sm) height

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.Pin
end
