import Q5Bounds.Q5.Lower.Frontend.ForcingMeasurePinBackward
import Q5Bounds.Q5.Lower.Frontend.ForcingHeadSite
import Q5Bounds.Q5.Lower.Frontend.CodeSetupFacts

/-! # The last pin and the graph domain in the actual nineteen slots

Only an image of the early carrier is needed to supply an image of every
early condition. The common graph's downward clause survives the scope
extensions introducing the cut, a refinement and the linked names.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Pinned
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open GraphKit (depth depth_ex depth_and depth_rename)
open SetArithmetic (rename)
open Prepared.Bearing
open Force (Site Laws Pf K T B tr N valid edge named extend carry carryTr carryValid carryEdge)

variable {n m r h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {E F : Site n} {e p q c d t y : Fin n}
  {a : HF.Formula r} {σ τ : Fin r → Fin n}

open Order.Compose (Hit)
open private Prepared.atLocation Prepared.bearingSize
  from Q5Bounds.Q5.Lower.Frontend.CodePreparedForce
open private Prepared.fiveFields from Q5Bounds.Q5.Lower.Frontend.CodePrepared
open private Prepared.Bearing.matrixDepth
  from Q5Bounds.Q5.Lower.Frontend.ForcingBearingGraph
open private Order.Given Order.Given.mk Order.Given.split Order.Given.pf
  Order.Given.left Order.Given.right from Q5Bounds.Q5.Lower.Frontend.CodeOrderRegular

variable {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n} {R S : Fin n}

def sourceSite (α : Fin 19 → Fin n) (R S : Fin n) : Site n := ⟨α 3,R,S⟩
def targetSite (α : Fin 19 → Fin n) : Site n := ⟨α 14,α 15,α 16⟩

def downward (e : Fin n) : HF.Formula n :=
  .all (.all (.imp (entry e.succ.succ 1 0)
    (.all (.imp (.mem 0 2) (image e.succ.succ.succ 0)))))

theorem totalOfCarrier {k : Nat} (down : Pf Γ (downward e) T)
    (im : Pf Γ (entry e E.carrier y) k) (cost : k+8 ≤ h) (large : 2*T ≤ h) :
    Total Γ E e h := by
  intro m Δ f i d vd
  have u : Pf Δ (downward (f e)) T := carry i down
  have v : Pf Δ (entry (f e) (f E.carrier) (f y)) k := carry i im
  have g := Hit.mk u (show depth (downward (f e)) ≤ 430 from of_decide_eq_true rfl)
  have b : Hit Δ ((entry (f e) (f E.carrier) (f y)).imp
      (.all (.imp (.mem 0 (f E.carrier).succ) (image (f e).succ 0)))) (T+4) :=
    (g.atSlot (f E.carrier)).atSlot (f y)
  have x : Hit Δ ((valid (E.map f) d).imp (image (f e) d)) (max (T+4) k+3) :=
    (b.ap v).atSlot d
  exact Force.pad (x.ap vd).pf (by unfold T at *; omega)

theorem downwardAt (Ω : List (HF.Formula 1)) :
    Pf (HeadSite.expanded Ω) (downward 5) 192 := by
  have a := Order.Given.mk (HeadSite.full Ω)
    ((depth_rename _ matrix).le.trans (Prepared.Bearing.matrixDepth.trans (by decide)))
  have b := Order.Given.right (Order.Given.split a)
  have c := Order.Given.right (Order.Given.split b)
  have d := Order.Given.right (Order.Given.split c)
  have e := Order.Given.right (Order.Given.split d)
  have f := Order.Given.right (Order.Given.split e)
  have g := Order.Given.right (Order.Given.split f)
  exact Order.Given.pf (Order.Given.left (Order.Given.split g))

theorem siteAt (i : Force.extend α (HeadSite.expanded Ω) Γ) (info : SiteInfo Ω) :
    Foundation.Data Γ (targetSite α) :=
  ((Prepared.atLocation (R:=HeadSite.R) info.data).map (HeadSite.localExtension Ω)).map i

theorem validAt (i : Force.extend α (HeadSite.expanded Ω) Γ) :
    Pf Γ (valid (targetSite α) (α 13)) T := by
  have t := Prepared.fiveFields (Γ:=Prepared.localAt Ω HeadSite.R)
    (Prepared.bearingSize HeadSite.small) (.tail _ List.mem_cons_self)
  exact carryValid i (carryValid (HeadSite.localExtension Ω) t.2.2.1)

/-- The pin is projected from the original matrix at precisely the slots
used by HeadSite.atHead. The earlier order and name set may be fresh. -/
theorem headAt (i : Force.extend α (HeadSite.expanded Ω) Γ) (info : SiteInfo Ω)
    (R S : Fin n) (vq : Pf Γ (valid (targetSite α) q) T)
    (qp : Pf Γ (edge (targetSite α) q (α 13)) T) :
    At Γ (sourceSite α R S) (targetSite α) (α 5) (α 13) q := by
  have pin : Pf (HeadSite.expanded Ω) (Pin.test 3 14 15 5 13) T := (HeadSite.facts Ω).last
  exact ⟨Pin.move pin i,(siteAt i info).order,validAt i,vq,qp⟩

theorem backwardAt {k : Nat} (i : Force.extend α (HeadSite.expanded Ω) Γ)
    (info : SiteInfo Ω) (R S : Fin n) (early : Laws Γ (sourceSite α R S))
    (vq : Pf Γ (valid (targetSite α) q) T)
    (qp : Pf Γ (edge (targetSite α) q (α 13)) T)
    (vc : Pf Γ (valid (sourceSite α R S) c) T)
    (im : Pf Γ (entry (α 5) (α 3) y) k) (cost : k+8 ≤ h)
    (meet : Refine Γ (sourceSite α R S) (targetSite α) q c h)
    (M : Moves Γ (sourceSite α R S) (targetSite α) (α 5) σ τ (N a) h)
    (sm : depth a ≤ 2^220) (large : 2*T ≤ h)
    (yes : Pf Γ (tr (targetSite α) q τ a) h) :
    Pf Γ (tr (sourceSite α R S) c σ a) (h+119) := by
  have down : Pf Γ (downward (α 5)) T :=
    Force.pad (carry i (downwardAt Ω)) (by decide)
  have all : Total Γ (sourceSite α R S) (α 5) h :=
    totalOfCarrier (E:=sourceSite α R S) down im cost large
  exact (headAt i info R S vq qp).backward early vc meet all M sm large yes

end Q5Bounds.Frontend.SetProof.Measure.Pinned
end
