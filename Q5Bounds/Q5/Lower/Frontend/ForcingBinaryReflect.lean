import Q5Bounds.Q5.Lower.Frontend.ForcingBinaryMembers
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexScope

/-! # Binary reflection for the actual test of failure of regularity -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Binary
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx)
open Graph (C up litRank)
open Compose (atRaw rConj rIff rImp)
open GraphKit (ambient depth)
open ForcedFinish.Link.Accept.Natural (ambientCost)
open ForcedFinish.Link (both quantified)
open VonNeumannArithmetic (entry)
open Force (K)
variable {F : Ctx} {Γ : Assumptions F} {G : Ctx} {k d e n : Nat}
  {x y z u v w t p a b : Idx F} {g : C F}

open RawCollect (guardRank)
open private fwd from Q5Bounds.Q5.Lower.Frontend.CodeCoordOrder

open private Stored.grow Stored.rawParts from Q5Bounds.Q5.Lower.Frontend.ForcingGraphEdgeBackRow

open RawUnion (lower)
open private Q5Bounds.Frontend.Sets.rename_exists from Q5Bounds.Frontend.Sets

open Stored
open private Stored.sectionRule from Q5Bounds.Q5.Lower.Frontend.ForcingGraphDownBase
open SetArithmetic (two three)
open Source.Forcing.Realize (tests)
variable {P : HF.Formula 3} {r : Idx F}

open GraphKit (Clause failureTest standard)
open Uniform (inputScope)

open Reflect (right lowerRank)
variable {s : Idx F}

open VonNeumannArithmetic (ex)
open SetArithmetic (rename)
open private Stored.readExists Stored.readMember from Q5Bounds.Q5.Lower.Frontend.ForcingGraphDown
open private Stored.guardedForall Stored.fresh Stored.readAll Stored.readImp
  from Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunction

/-- Reflect an existential into a section while keeping both parameters fixed. -/
def law (P : HF.Formula 3) : HF.Formula 1 :=
  .all (.all (.imp (.mem 0 2) (.imp (.mem 1 2)
     (.imp (ex (rename (three 0 1 2) P)) (ticket P)))))

private theorem readLaw (P : HF.Formula 3) (a : Idx F) :
    atGraph a (law P) = Stored.guardedForall (Stored.guardedForall
      ((mem .here (up (up a))).imp ((mem (up .here) (up (up a))).imp
        ((ask P .here (up .here)).imp (answer P (up (up a)) .here (up .here)))))) := by
  have k : Stored.fresh (Stored.fresh (fun _ : Fin 1 => a)) =
      three .here (up .here) (up (up a)) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => i.elim0)))
  rw [atGraph,show (fun _ : Fin 1 => nm a) = nm ∘ (fun _ : Fin 1 => a) from rfl]
  rw [law,Stored.readAll,Stored.readAll,k,Stored.readImp,Stored.readImp,Stored.readImp,
    Stored.readMember,Stored.readMember,readTicket,Stored.readExists,Local.ambientRename]
  apply congrArg Stored.guardedForall
  apply congrArg Stored.guardedForall
  refine congrArg₂ Formula.imp rfl (congrArg₂ Formula.imp rfl (congrArg₂ Formula.imp ?_ rfl))
  exact congrArg quantified (congrArg (ambient P)
    (funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => i.elim0)))))

theorem Context.conclude (c : Context Γ P a r 0) :
    D Γ (atGraph a (law P)) 50600 := by
  let m := mem .here (up (up a))
  let n := mem (up .here) (up (up a))
  let q := ask P (.here : Idx (.raw::.raw::F)) (up .here)
  let Δ := guard (top : Raw (.raw::F)) :: liftHyps .raw Γ
  have g₁ : H Δ .here 0 := (Deduction.hyp .here).enlarge (by decide) le_rfl
  have g₂ := ((((g₁.lift .raw).weaken (guard top)).weaken m).weaken n).weaken q
  have ctx := ((((c.lift.weaken (guard top)).lift.weaken (guard top)).weaken m).weaken n).weaken q
  have v := ctx.ofMembers (x:=.here) (y:=up .here) (by decide)
    ((Deduction.hyp (.there (.there (.there .here)))).enlarge (by decide) (by decide))
    (Stored.grow g₂)
    ((Deduction.hyp (.there (.there .here))).enlarge (by decide) (by decide))
    ((Deduction.hyp (.there .here)).enlarge (by decide) (by decide))
    ((Deduction.hyp .here).enlarge (by decide) (by decide))
  rw [readLaw]
  apply v.intro.intro.intro.intro.allI.intro.allI.enlarge _ (by decide)
  have im : formulaRank m ≤ 18 := memRank ..
  have in' : formulaRank n ≤ 18 := memRank ..
  have iq : formulaRank q ≤ 2500 := askRank c.size ..
  have ia := answerRank c.size (up (up a)) .here (up .here)
  simp only [formulaRank,formulaRank_all,guardRank,K]
  omega

open private Gap.Early.Index.keepGraph from Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexScope
open Gap.Early
open GraphKit

/-- Both representatives can change. Only their quotient classes matter
    to the existential, whose witness need not be the one first supplied. -/
theorem regularityTest :
    D Gap.Early.Index.scope (atGraph (Gap.Early.Index.arrive Gap.Early.R) (law Orders.badF)) 60000 := by
  have i := (fromDomain (P:=Orders.badF) (by decide +kernel) Local.Owner.Binary.registered).conclude
  have g := Gap.Early.Index.keepGraph (P:=roster classKey .here) i
  have l := Gap.Early.Index.keepGraph (P:=Gap.Early.first) g
  have w := Gap.Early.Index.keepGraph (P:=Gap.Early.second) l
  have y := Gap.Early.Index.keepGraph (P:=Third.law) w
  have k := Gap.Early.Index.keepGraph (P:=Index.ranked (up Gap.Early.L)) y
  exact Stored.grow (Gap.Early.Index.keepGraph (P:=Index.ranked (up Third.Y)) k)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Binary
end
