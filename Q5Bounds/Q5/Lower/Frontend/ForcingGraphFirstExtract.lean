import Q5Bounds.Q5.Lower.Frontend.ForcingGraphFirstRespond

/-! # Bringing the three challenges back to the actual first-stage tables -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing Source.Forcing.Realize
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two three)
open Force (K Pf get pad ap carry comp)
open GraphKit (depth depth_rename depth_and depth_ex)
open Hierarchy.FirstHead (renameAtomic fits room)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Line.Ground.renameEntry from Q5Bounds.Q5.Lower.Frontend.CodeForceMP

variable {n m r d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {C D p q u : Fin n} {a b : HF.Formula r} {σ : Fin r → Fin n}

open Hierarchy.FirstHead (failureF recordF failureDepth forced renameForced withCheck
  success successDepth locate)
open Prepared (telescope shiftSlots closeBlock telescopeDepth)
open private Prepared.Part Prepared.both Prepared.one
  from Q5Bounds.Q5.Lower.Frontend.CodePreparedPack
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock

private theorem blocks {f : Fin 5 → Fin n} (p R X : Fin n)
    (ok : Pf Γ (.mem p (f 2)) 0)
    (bad : Pf Γ (forced p (f 2) (f 3) R X (f 0)) (cost+8000)) :
    Pf Γ (rename f failureF) (cost+8060) := by
  let g : Fin 8 → Fin n := Fin.cases p (Fin.cases R (Fin.cases X f))
  have join : Prepared.Part Γ (rename g recordF) (cost+8000) 24 := by
    rw [recordF,Line.rename_and,rename,renameForced]
    exact Prepared.both (Prepared.one (pad ok (Nat.zero_le _))) (Prepared.one bad)
  have sm := failureDepth
  rw [failureF,telescopeDepth] at sm
  have t := join (Hierarchy.FirstHead.fits (by rw [depth_rename]; omega))
  have v := closeBlock (r:=5) (m:=3) (u:=recordF) (f:=g) t
    (Hierarchy.FirstHead.fits (failureDepth.trans (by decide)))
  have back : g ∘ shiftSlots 5 3 = f := by
    funext x
    rfl
  rw [back] at v
  exact v

private theorem blockNo {Γ : List (HF.Formula 5)} (h : Pf Γ (.imp failureF .bot) 0) :
    NoFailure Γ 2 3 0 := by
  intro m Δ f i p R X ok bad
  exact pad (ap (carry i h) (blocks p R X ok bad)) (by decide)

private theorem against {P Q : HF.Formula n} (sm : depth P ≤ 700)
    (no : Pf Γ (.imp Q .bot) 0) (yes : Pf (.imp P .bot :: Γ) Q (cost+9038+6)) :
    Pf Γ P (2^246) := by
  have v := ap (Order.extra _ no) yes
  apply v.impI.classical.enlarge _ (by decide)
  simp only [price,K,depth]
  omega

/-- In a context where forcing at the current length failed, reflexivity,
transitivity and the forced assertion on shorter lengths suffice to
obtain the failure record. In particular no generic filter is chosen. -/
theorem extract {Δ : List (HF.Formula 5)}
    (order : Chain Δ 2 3) (early : Earlier Δ 2 3 0)
    (deny : Pf Δ (.imp success .bot) 0) :
    Pf Δ failureF (2^246) := by
  let Θ := HF.Formula.imp failureF .bot :: Δ
  have i : Force.extend id Δ Θ := by
    intro p hp
    rw [renameId]
    exact .tail _ hp
  have no : NoFailure Θ 2 3 0 := blockNo (get (.head _))
  have u : Pf Θ success (cost+9038+6) := decided (order.map i) (Earlier.map i early) no
  exact against (failureDepth.trans (by decide)) deny u

theorem locateOfEarlier {Ω : List (HF.Formula 0)} (o : FundedOrder) (paid : Grounded Ω)
    (order : Force.Preorder (withCheck (failureFrame Ω)) ⟨2,3,0⟩)
    (early : Earlier (withCheck (failureFrame Ω)) 2 3 0) :
    Stored.D tables (GraphKit.ambient locate positioned) ceiling :=
  locateAt o paid (extract (ofOrder order) early (get (.head _)))

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.First
end

