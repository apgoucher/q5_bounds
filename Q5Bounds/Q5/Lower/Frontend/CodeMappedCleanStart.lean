import Q5Bounds.Q5.Lower.Frontend.CodePermutationCarrier
import Q5Bounds.Q5.Lower.Frontend.CodeMappedPair
import Q5Bounds.Q5.Lower.Frontend.CodeChainInduction

/-! # Carrier preservation at the cost needed for clean rows

First prove one universal implication for the condition graph. Later
we cut it into the induction so that each label uses it at height zero.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mapped
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K T get pad ap carry comp Site named)
open SetArithmetic (rename two)
open GraphKit (depth depth_rename)
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)
open Order.Compose (Hit Goal done)
open Search.Reflection.Operation.Forward.Joint
open Search.Reflection.Operation.Forward.Joint.Symmetry.Image (Keeps)
open Reverse (symmetric reverseAt reverseUse)
open Decide
open Foundation.Chain (box eval evalDepth carryEval)
open Line.Ground (inductionF beforeF progressiveF)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {F G M N C D x y z c a b p q S W κ L : Fin n}

open private Carrier.spec from Q5Bounds.Q5.Lower.Frontend.CodePermutationCarrier
open private Foundation.Chain.fromEntry from Q5Bounds.Q5.Lower.Frontend.CodeChainActive

def back (F C : Fin n) : HF.Formula n :=
  .all (.all ((entry F.succ.succ 1 0).imp
    ((HF.Formula.mem 0 C.succ.succ).imp (.mem 1 C.succ.succ))))

private theorem conditionBack (h : CheckRank.Frame Γ b M) (a : Carrier.Action Γ b F)
    (g : Pf Γ (graph .condition F M S) 0) (o : Order.Frame Γ b C D)
    (s : Pf Γ (symmetric F) 0) (r : Pf Γ (entry F x y) 0) (v : Pf Γ (.mem y C) 0) :
    Pf Γ (.mem x C) (30*T+504) := by
  have u : Pf Γ (reverseAt F x) 2 := (s.allE x).enlarge (of_decide_eq_true rfl) le_rfl
  have t := reverseUse u r
  let i := plusHyp Γ (entry F y x)
  have w : Pf (entry F y x :: Γ) (entry F y x) 0 := get List.mem_cons_self
  have l := Carrier.relation (a.map i) (h.map i) (carryGraph i g) w w
    (ap (Carrier.spec (o.map i) y).1 (extra _ v))
  have j := ap (Carrier.spec (o.map i) x).2 l
  exact cite t (of_decide_eq_true rfl) (of_decide_eq_true rfl) j

theorem backLaw (h : CheckRank.Frame Γ b M) (a : Carrier.Action Γ b F)
    (g : Pf Γ (graph .condition F M S) 0) (o : Order.Frame Γ b C D)
    (s : Pf Γ (symmetric F) 0) : Pf Γ (back F C) (30*T+516) := by
  suffices q : Goal Γ (back F C) (30*T+516) from q (of_decide_eq_true rfl)
  unfold back
  apply Goal.all
  apply Goal.all
  apply Goal.imp
  apply Goal.imp
  let r := entry F.succ.succ 1 0
  let i := comp (Order.Compose.up Γ) (Order.added r _)
  let j := comp i (plusHyp _ (.mem 0 C.succ.succ))
  exact done (conditionBack (x:=1) (y:=0) (h.map j) (a.map j)
    (carryGraph j g) (o.map j) (carry j s)
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self))

/-- The induction variable is the endpoint whose entries are being checked.
The two parameters are the name graph and the domain of names. -/
def cleanAt (G N z : Fin n) : HF.Formula n :=
  .all ((entry G.succ z.succ 0).imp ((HF.Formula.mem 0 N.succ).imp (.mem z.succ N.succ)))

def cleanTest : HF.Formula 3 := cleanAt 1 2 0
def cleanInd : HF.Formula 3 := box (box cleanTest)
def cleanAx : HF.Formula 0 := Foundation.close (inductionF cleanInd)
def previous (G N z : Fin n) := eval (beforeF cleanInd) (two G N) z

theorem registerClean {Ω : List (HF.Formula 1)} (h : Background Ω) :
    Background (closedAtInput cleanAx :: Ω) :=
  h.consClosed (Foundation.ordinary cleanInd (by decide) (of_decide_eq_true rfl)) le_rfl le_rfl

theorem lowerClean (E : EqEnv Γ) (ih : Pf Γ (previous G N z) 0) (r : Pf Γ (entry z x c) 0) :
    Pf Γ (cleanAt G N x) 307 := by
  change Pf Γ (eval cleanTest (two G N) x) 307
  refine Foundation.Chain.fromEntry (e:=160) E (of_decide_eq_true rfl) ?_ (pad r (by decide))
  intro m Δ f i l t ml lt tz
  rw [Foundation.Chain.mapEval]
  exact Foundation.Chain.atThree (of_decide_eq_true rfl) (carryEval i ih) ml lt tz

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mapped
end
