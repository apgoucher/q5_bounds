import Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionMoves
import Q5Bounds.Q5.Lower.Frontend.CodeCheckUnique

/-! # Ground laws for constructing the checked path name -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CutoffCompactness ScopeCalculus MoveLive
open CodeInduction
open CodeInduction.Quot
open GraphKit (depth depth_rename)
open Force (Pf K)
open Hierarchy.FirstHead (powerLaw)
open GroundRules (Ready Rule)
open Source.Forcing.Realize.Critical
open Source.Forcing.Realize.Critical.Local.Vacant (emptySet groundEmpty)
open private Stored.grow from Q5Bounds.Q5.Lower.Frontend.ForcingGraphEdgeBackRow
open private depthClose from Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionFixed

def emptyRule : Rule :=
  ⟨0,emptySet,by decide,by decide,5961,145,groundEmpty,by decide,by decide⟩

def powerRule : Rule :=
  ⟨0,powerLaw,by decide,by decide,32768,14147,Hierarchy.Power.ground,by decide,by decide⟩

def unionRule : Rule :=
  ⟨0,PureZFCore.sentence .union,by decide,by decide,32768,14249,RawUnion.ground,by decide,by decide⟩

def extRule : Rule :=
  ⟨0,PureZFCore.sentence .extensionality,by decide,by decide,
     16000,14017,Hierarchy.extensionality,by decide,by decide⟩

def checkRule : Rule :=
  Rule.induct Decide.CheckUnique.predicate (by decide)
    ((Decide.CheckUnique.claimDepth 0).trans (by decide))

def rules : List Rule := [test.rule, emptyRule, powerRule, unionRule, extRule, checkRule]

def theory : List (HF.Formula 7) := rules.map (fun r => Order.closed 7 r.sentence)

theorem paid : Shared theory := by
  refine ⟨liveSeven,?_⟩
  intro p hp
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hp
  rw [Line.read_ambient,Order.closed,Local.ambientRename,
    show (nm ∘ seven) ∘ (Fin.elim0 : Fin 0 → Fin 7) = Fin.elim0 from funext fun i => i.elim0]
  exact Stored.grow (atRanks (GroundRules.atInput rules z hz))

theorem cost (p : HF.Formula 7) (hp : p ∈ theory) : price p ≤ K := by
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hp
  have h := z.safe
  rw [price,Order.closed,depth_rename,GroundRules.Rule.sentence,depthClose]
  unfold K
  omega

theorem len : theory.length = 6 := rfl

variable {n : Nat} {Γ : List (HF.Formula n)}

theorem vacant (h : Ready Γ rules) : Pf Γ (ex (empty 0)) 512 :=
  Force.get (h emptyRule (.tail _ (.head _)))

theorem pwr (h : Ready Γ rules) : Order.closed n powerLaw ∈ Γ :=
  h powerRule (.tail _ (.tail _ (.head _)))

theorem unions (h : Ready Γ rules) : Atoms.Equation.Unions Γ :=
  h unionRule (.tail _ (.tail _ (.tail _ (.head _))))

theorem unique (h : Ready Γ rules) (E : Order.EqEnv Γ) : Decide.CheckUnique.Small Γ :=
  Decide.CheckUnique.derive E (h extRule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (h checkRule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end
