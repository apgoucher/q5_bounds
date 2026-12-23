import Q5Bounds.Q5.Lower.Frontend.ForcingGraphEarlyThird
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphEarlyPack
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphEarlyFirst

/-! # Bind the two ordinal ranks at the chosen level names
The third owner supplies the image of the first level. Neither rank
is assumed to be one of the raw path nodes. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx lower)
open Uniform (inputScope)
open Graph (C up)
open GraphKit (ambient depth Clause levelFormula stageAbove boundedStage)
open ForcedFinish.Link.Accept.Natural (ambientCost)
open ForcedFinish.Link (both)
open VonNeumannArithmetic (entry andF)
open Force (K)
open Stored (H D J imageOf six)
open GraphKit.Premise (aboveOmega)
open RawCollect (guardRank)
open Source.Forcing.Realize (dcStage)
variable {F : Ctx} {Γ : Assumptions F} {d h k n : Nat}
  {a c t : Idx F}

namespace Index
open GraphKit (rankFormula)
open SetArithmetic (two)
open private Stored.guardedForall from Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunction
open private Stored.grow from Q5Bounds.Q5.Lower.Frontend.ForcingGraphEdgeBackRow
variable {G : Ctx} {x y u v e b : Idx F}

open private Q5Bounds.Frontend.Sets.rename_exists from Q5Bounds.Frontend.Sets

abbrev value (x y : Idx F) := ambient rankFormula (two (nm x) (nm y))
def ranked (a : Idx F) : Form (.raw :: F) := (guard top).conj (value .here (up a))
def existsRank (a : Idx F) : Form F := (ranked a).existsFreeTop Kind.raw

abbrev leftCtx := ranked (up L) :: liftHyps .raw Third.scope
abbrev scope := ranked (up Third.Y) :: liftHyps .raw leftCtx
abbrev frame := Kind.raw :: Kind.raw :: Kind.raw :: env
abbrev arrive (x : Idx env) : Idx frame := up (up (up x))
abbrev kappa : Idx frame := up .here
abbrev lambda : Idx frame := .here
abbrev target : Idx frame := up (up Third.Y)
abbrev ceiling : Nat := 2^253 + 2^249
abbrev receipt := description (arrive E) (arrive W) (arrive R) kappa lambda (arrive L)

theorem binaryMap (f : VariableRenaming F G) (P : HF.Formula 2) (x y : Idx F) :
    (ambient P (two (nm x) (nm y))).renameFree f =
      ambient P (two (nm (f x)) (nm (f y))) := by
  refine Eq.trans (Formula.substituteMapped_of_renaming f _).symm ?_
  change inst (ambient P _) (VariableSubstitution.of_renaming f) = _
  rw [Local.substAmbient]
  apply congrArg (ambient P)
  exact funext (Fin.cases rfl (Fin.cases rfl fun j => j.elim0))

theorem rBound (f : VariableRenaming F G) (x y : Idx F) :
    (boundLaw x y).renameFree f = boundLaw (f x) (f y) := by
  rw [boundLaw,Stored.guardedForall,rename_forall,Compose.rImp,Compose.rImp,
    Compose.rImp,RawCollect.rMem,RawCollect.rMem,renameAtGraph]
  rfl

private theorem pairRename (f : VariableRenaming F G) {p q : Form F} {u v : Form G}
    (a : p.renameFree f = u) (b : q.renameFree f = v) :
    (p.conj q).renameFree f = u.conj v := by
  rw [Compose.rConj,a,b]

private theorem guardRename (f : VariableRenaming F G) (x : Idx F) :
    (guard (nm x)).renameFree f = guard (nm (f x)) := rfl

theorem rDescription (f : VariableRenaming F G) (e x y u v a : Idx F) :
    (description e x y u v a).renameFree f =
      description (f e) (f x) (f y) (f u) (f v) (f a) := by
  exact pairRename f
    (pairRename f (guardRename f x) (pairRename f (guardRename f u)
      (pairRename f (guardRename f v) (guardRename f a))))
    (pairRename f
      (pairRename f (rBound f x v) (pairRename f (Stored.rJ f e x y)
        (pairRename f (RawCollect.rMem f u x) (RawCollect.rMem f v y))))
      (pairRename f (Stored.rStep f e u v) (pairRename f (renameAtGraph f u dcStage)
        (pairRename f (binaryMap f levelFormula a u)
          (pairRename f (rFixed f e a) (renameAtGraph f u aboveOmega))))))

theorem rNames (f : VariableRenaming F G) (e x y a : Idx F) :
    (twoNames e x y a).renameFree f = twoNames (f e) (f x) (f y) (f a) := by
  rw [twoNames,Q5Bounds.Frontend.Sets.rename_exists,lastName,
    Q5Bounds.Frontend.Sets.rename_exists,rDescription]
  rfl

private theorem openRank {P Q : Form (.raw :: F)}
    (e : D Γ (P.existsFreeTop Kind.raw) h)
    (rk : formulaRank P ≤ 4000) (rq : formulaRank Q ≤ 4000)
    (s : D (P :: liftHyps .raw Γ) Q d) :
    D Γ (Q.existsFreeTop Kind.raw) (max h d + 5) := by
  obtain ⟨u,ru,hu⟩ := e
  obtain ⟨v,rv,hv⟩ := s
  refine ⟨u.exE v.exIHere,?_,?_⟩
  · erw [rank_exE,rank_exIHere,formulaRank_ex]
    simp only [sortRank,K] at *
    omega
  · erw [height_exE,height_exIHere]
    omega

theorem priceValue (x y : Idx F) : formulaRank (value x y) ≤ 3000 :=
  (ambientCost rankFormula _).trans (by decide +kernel)

theorem priceRanked (x : Idx F) : formulaRank (ranked x) ≤ 4000 := by
  exact max_le ((guardRank _).le.trans (by decide)) ((priceValue ..).trans (by decide))

structure Existence : Prop where
  left : D Third.scope (existsRank (up L)) ceiling
  right : D Third.scope (existsRank Third.Y) ceiling

theorem close (r : Existence) (f : D scope receipt (ceiling+50000)) : Ranks := by
  apply Third.close
  rw [Compose.weaken,rNames]
  have m := r.right.lift .raw
  rw [Compose.weaken,existsRank,Q5Bounds.Frontend.Sets.rename_exists,
    ranked,Compose.rConj,value,binaryMap] at m
  have right : D leftCtx (existsRank (up Third.Y)) (ceiling+2) := m.weaken _
  have t : formulaRank receipt ≤ 4000 := priceDescription ..
  have pair := openRank (P:=ranked (up Third.Y)) right (priceRanked _) t f
  have t' : formulaRank (receipt.existsFreeTop Kind.raw) ≤ 4000 := by
    rw [formulaRank_ex]; exact max_le (by decide) t
  exact (openRank (P:=ranked (up L)) r.left (priceRanked _) t' pair).enlarge le_rfl (by decide)

end Index
end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early
end
