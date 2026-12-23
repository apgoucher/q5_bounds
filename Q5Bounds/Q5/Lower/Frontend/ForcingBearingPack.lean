import Q5Bounds.Q5.Lower.Frontend.ForcingBearingStep

/-! # Closing the site witnesses using the supplied pins -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.Pin
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing Source.Forcing.Realize
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename)
open Force (Pf K pad)
open private Line.rename_comp Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n d : Nat} {Γ : List (HF.Formula n)}

open GraphKit
open Q5Bounds.Frontend.SetProof.Order
open private Given Given.mk Given.pf Given.left Given.right Given.split
  from Q5Bounds.Q5.Lower.Frontend.CodeOrderRegular
open private anchorDepth from Q5Bounds.Q5.Lower.Frontend.ForcingBearing
open private Prepared.Part Prepared.both Prepared.one from Q5Bounds.Q5.Lower.Frontend.CodePreparedPack
open private Link.height_depth from Q5Bounds.Q5.Lower.Frontend.CodeLinkData
open private Search.orderDepth from Q5Bounds.Q5.Lower.Frontend.CodeSetSearchDepth

variable {a : Fin 8 → Fin n} {g : Fin 19 → Fin n}

private theorem wrap {r m h : Nat} {u : HF.Formula (r+m)} {j : Fin (r+m) → Fin n}
    (x : Prepared.Part Γ (rename j u) d h) (l : depth (telescope r m u) ≤ 2^254-64) :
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
  have v : Prepared.Part Γ (rename (copyHeight a) lastBody) 24 24 := by
    rw [lastBody,Line.rename_and,Line.rename_comp]
    have e : copyHeight a ∘ Fin.castSucc = a := by
      funext j
      simp only [Function.comp_apply,copyHeight,Fin.val_castSucc,dif_pos j.isLt]
    rw [e]
    exact Prepared.both (Prepared.one (pad (eq.refl (a 6)) (by decide))) (Prepared.one (Given.pf (Given.left (Given.split i))))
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

private theorem site (z : Steps Γ g) (last : Pf Γ (rename (fields g) terminal) P) :
    Pf Γ (rename (args g) (siteAt location)) (P+60) := by
  let j : Fin 4 → Fin n := Fin.cases (g 11) (three (g 14) (g 15) (g 16))
  obtain ⟨h,u⟩ := stages z.ground.equality z.graph
  have m : Prepared.Part Γ (rename j lastOrder) P 48 := by
    simp only [lastOrder,Premise.atIndex,Line.rename_and,Line.rename_comp,SetArithmetic.two_map]
    simp only [terminal,Line.rename_and,Line.rename_comp,SetArithmetic.two_map] at last
    exact Prepared.both (Prepared.one (pad h (by decide))) (Prepared.both (Prepared.one (pad u (by decide))) (Prepared.one last))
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

/-- The pin and order data together with the name and check witnesses. -/
structure Witnesses (Γ : List (HF.Formula n)) (g : Fin 19 → Fin n) : Prop
    extends Steps Γ g, Tables Γ g where
  lastSets : Pf Γ (rename (fields g) terminal) P
  check : Pf Γ (inputAt (g 17) (g 18)) P
  live : Pf Γ (.mem (g 17) (g 16)) P

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.Pin
end
