import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureThreeRows
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphAtomic

/-! # Transferring a formula on three graph rows

Forced equality moves the three original arguments to literal old
representatives before the signed computation is applied.
-/
set_option pp.maxSteps 1300
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open Measure.Pinned (targetSite)
open Force (Pf T Site tr named edge pad carry comp carryValid carryEdge carryTr)
open Atoms.EqLogic (memAt eqAt carryEq carryActive)
open private Listing.basis from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {ps : List (HF.Formula 5)} {α : Fin 19 → Fin n}
  {S W M L H p q r s a g x y b u j J : Fin n} {t : Fin 6 → Fin n} {ρ : Fin 7 → Fin n}
attribute [local irreducible] Force.tr memAt eqAt

open Collection.Cross (Run ReadyRooms Down)
open GraphKit (depth)
open private Collection.Cross.atThree Collection.Cross.atLinks
  from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionCross

theorem TraceFrame.sendThree {P : HF.Formula 3} {i z x' y' z' : Fin n}
    (c : TraceFrame ps Γ α W M L H t ρ j S u)
    (run : Run) (rooms : ReadyRooms (Funded.inputs ps)) (paid : Collection.Payment (Funded.inputs ps))
    (vs : Pf Γ (Force.valid (targetSite α) s) 512)
    (pin : Pf Γ (edge (targetSite α) s (α 13)) (4*T))
    (na : Pf Γ (named (targetSite α) a) 512)
    (ng : Pf Γ (named (targetSite α) g) 512)
    (ni : Pf Γ (named (targetSite α) i) 512)
    (left : RowAt Γ α S (ρ 5) s a x x') (middle : RowAt Γ α S (ρ 5) s g y y')
    (right : RowAt Γ α S (ρ 5) s i z z')
    (small : depth P ≤ 99) (down : Down P d) (cost : d ≤ 240*T)
    (yes : Pf Γ (tr (targetSite α) s (three a g i) P) (70*T)) :
    Pf Γ (tr (targetSite α) s (three x' y' z') P) (270*T) := by
  have A := Listing.basis c.frame.head.origin
  have rel : Force.Related Γ (targetSite α) s (three a g i) (three x y z) (2^249) := by
    refine Force.Congruence.relate A.congruence (pad vs (by decide)) ?_ ?_ ?_
    · exact Fin.cases (pad na (by decide)) (Fin.cases (pad ng (by decide))
        (Fin.cases (pad ni (by decide)) fun i => i.elim0))
    · exact Fin.cases (pad left.live (by decide)) (Fin.cases (pad middle.live (by decide))
        (Fin.cases (pad right.live (by decide)) fun i => i.elim0))
    · exact Fin.cases (pad left.same (by decide)) (Fin.cases (pad middle.same (by decide))
        (Fin.cases (pad right.same (by decide)) fun i => i.elim0))
  have moved := Collection.changeSlots A vs rel (small.trans (by decide)) yes
  have live := Collection.Cross.atThree (Q:=fun v => Pf Γ (.mem v S) T)
    (x:=x) (y:=y) (z:=z) left.old middle.old right.old
  have links := Collection.Cross.atLinks (x:=x) (y:=y) (z:=z) (x':=x') (y':=y') (z':=z')
    left.link middle.link right.link
  exact run.send (σ:=three x y z) (τ:=three x' y' z') rooms paid c.frame.head.origin c.dom
    (pad vs (by decide)) pin live links small down cost (pad moved (by decide))

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
