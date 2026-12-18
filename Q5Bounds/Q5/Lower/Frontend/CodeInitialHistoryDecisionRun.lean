import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryDecision
import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerRun
import Q5Bounds.Q5.Lower.Frontend.CodeInitialListingGraphSingle

/-! # Reading the full history of the initial-site run

The sequence satisfies the inductive invariant by the very same test
that was used for the dependent choice table. This also handles the
empty history, without an exceptional final step. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth)
open GraphKit.Orders (cutF)
open Force (Site Pf K get ap pad comp carry carryValid carryEdge checkAt edge)
open GroundRules (Ready Rule)
open HeadForcing.Dependent (History Link Run)
open HeadForcing.Dependent.Transition
open Q5Bounds.Theory (ordinalFormula)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {w v : Site n} {α : Fin 7 → Fin n}
  {p t η r x C B T C' B' r' x' q h z i j k a b c I J Y U A X F R κ l s y : Fin n}

open HeadForcing.Dependent.Transition.Short (Rules)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing.BoundedName (Table)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
open SetArithmetic (three)
open Decide (carryCheck)
open DC.First (chainJoin)

def decisionRules : List Rule :=
  [goodRunRule, HeadForcing.Normal.rows.rule, HeadForcing.Dependent.Transition.test.rule,
   Short.Cone.rule, Short.Origin.rule, Short.Projected.test.rule, Short.Comparison.test.rule, sameRule]

theorem decisionSame (C : Rules Γ w) (h : Ready Γ PathName.rules) (paid : Ready Γ decisionRules) :
    Pf Γ (Search.Reflection.Same.allChecks w) (2^246+31) :=
  Search.Reflection.Same.runOf (w:=w)
    ⟨C.E,C.A,Decide.realise _ C.E C.pair C.zero C.uniq⟩
    (h extRule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (paid sameRule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))

theorem decisionRun (C : Rules Γ w) (ready : Ready Γ decisionRules)
    (vp : Pf Γ (Force.valid w p) 512) (ord : Pf Γ (ordinalFormula I) 24)
    (ci : Pf Γ (checkAt J I) 512)
    (vq : Pf Γ (Force.valid w q) 0) (qp : Pf Γ (edge w q p) 0)
    (tbl : Search.Reflection.Operation.Forward.Joint.Lookup.Listing.BoundedName.Table Γ HeadForcing.Dependent.Transition.test (HeadForcing.Dependent.Transition.params w J X X B T t) h R)
    (run : Pf Γ (Run w q J X R y) 0)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ u, Pf Δ (Force.valid (w.map f) u) 512 → Pf Δ (edge (w.map f) u (f p)) (2^239+18) →
      Pf Δ (History (w.map f) u (f J) (f X) (f y)) (2^247) →
      Pf Δ (GoodAt (w.map f) u (f J) (f y) (f X) (f B) (f T) (f t)) (2^247) →
      Pf Δ .bot d) :
    Pf Γ .bot (max d (2^239)+25) := by
  refine pad (HeadForcing.Dependent.parts (κ:=J) (X:=X) (R:=R) (u:=y)
    (e:=d) C.O (pad vq (by decide)) run ?_) (by omega)
  intro m Δ f j v vv vq' seq law
  have vc := pad vv (by decide : 0 ≤ 512)
  have b := C.map j
  have vp' := chainJoin b.O (carryValid j vp) (carryValid j (pad vq (by decide : 0 ≤ 512)))
    vc vq' (carryEdge j qp)
  rw [show (f ∘ Fin.cases y (three R X J)) =
      Fin.cases (f y) (three (f R) (f X) (f J)) from
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun k => k.elim0))))] at law
  have table := mapTable (w:=w) (κ:=J) (X:=X) (U:=X) (B:=B) (T:=T) (t:=t) tbl j
  have o := carry j ord
  rw [Order.Compose.renOrd] at o
  have paid : Ready Γ [goodRunRule] := ready.restrict (fun _ i => by
    rw [List.mem_singleton] at i
    rw [i]
    exact List.mem_cons_self)
  have yes := RunProof.solution b vc (paid.map j) o (carryCheck j ci) table seq law
  exact go j v vc (pad vp' (by decide)) (pad seq (by decide)) yes

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end
