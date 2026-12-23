import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackMap
import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveProofWrite

/-! # Reading a term row from the comparison set

The witness obtained here must work for every later stack that
tracks the same free variables. No choice of an emitted formula
or dummy stack slots is needed when we open the child.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Strong (Pf K fit pad carry ap get extra)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Fits done)
open Row.Rejection.Probe.Logic.Special.Alignment (index indexMap indexSize Address)
open Row.Rejection.Term (tripleMap)
open private Line.rename_number Line.rename_comp Line.rename_and Line.rename_pair
  Line.rename_ex Line.rename_plus Line.rename_num
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {good : HF.Formula 1}
  {T σ N r a b i j u x y z p h w o : Fin n}

open Row.MP (sat satMap)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
variable {G : HF.Formula 1} {π : Fin 6 → Fin n} {ν H S : Fin n}

open Source.Forcing.Decoder (four four_map)
open HistoryAgreement.Graph (Ground)

namespace Proof.Scan.Truth
variable {U D A : Fin n} {R : HF.Formula 5}

open private Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth.next from Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericAnswer
open private live from Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericPairGraph
open Least (someIn)

theorem applyTerm (sg : depth good ≤ 1000) (gr : Ground Γ U)
    (ev : Pf Γ (Strong.test (term good) (four H U T D) i) 75)
    (nN : AddSeed.Pf Γ (number N) 0) (nw : AddSeed.Pf Γ (number w) 0)
    (nx : AddSeed.Pf Γ (number x) 0)
    (ls : Pf Γ (.mem σ U) 0) (na : AddSeed.Pf Γ (number a) 0) :
    Pf Γ (termClause good i H U T D N w x σ a) 2100 := by
  have h := termSize sg
  unfold Strong.test term at ev
  unfold term at h
  have p := Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth.next ev N (live gr (AddSeed.pad nN (by decide))) (h.trans (by decide))
  rw [eachDepth] at h
  have p := Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth.next p w (live gr (AddSeed.pad nw (by decide))) (by omega)
  rw [eachDepth] at h
  have p := Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth.next p x (live gr (AddSeed.pad nx (by decide))) (by omega)
  rw [eachDepth] at h
  have p := Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth.next p σ ls (by omega)
  rw [eachDepth] at h
  have p := Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth.next p a (live gr (AddSeed.pad na (by decide))) (by omega)
  rw [termClauseMap] at p
  exact pad p (by decide)

theorem childTerm (sg : depth good ≤ 1000) (gr : Ground Γ U)
    (law : Pf Γ (Strong.law (test good (term good)) A S (four H U T D)) 0)
    (nN : Pf Γ (number N) 0) (nw : Pf Γ (number w) 0)
    (nx : Pf Γ (number x) 0) (na : Pf Γ (number a) 0)
    (grammar : Pf Γ (entryF 0 S N w x) 0)
    (ls : Pf Γ (.mem σ U) 0) (va : Pf Γ (Assigned good T σ N w a) 0) :
    Pf Γ (someIn U (output good H.succ U.succ T.succ D.succ σ.succ N.succ w.succ x.succ 0)) 5200 := by
  have sm := outputSize sg H.succ U.succ T.succ D.succ σ.succ N.succ w.succ x.succ 0
  refine withEntry (d:=2200) (k:=0) (by decide) grammar (by rw [someDepth];omega) ?_
  intro m Δ f j i r v t _ hit addr
  have l := carry j law
  rw [Strong.renameLaw,four_map] at l
  have z := carry j va
  rw [assignedMap] at z
  have p := applyTerm sg (gr.map j) (read sg (termSize sg) l hit).2
    (carry j nN).arithmetic (carry j nw).arithmetic (carry j nx).arithmetic (carry j ls)
    (carry j na).arithmetic
  have q := ap (ap (ap p (addr.read (by decide))) (carry j nN)) (carry j nw)
  simp only [someIn,Line.rename_ex,Line.rename_and,outputMap,rename]
  exact pad (ap (ap (ap q (carry j nx)) (carry j na)) z) (by decide)

end Proof.Scan.Truth
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
end
