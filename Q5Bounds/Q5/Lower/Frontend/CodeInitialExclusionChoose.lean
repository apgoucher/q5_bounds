import Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionPick

/-! # A prefix and its first available successor witness the row predicate -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three)
open Force (Site Pf edge checkAt pad ap)
open GraphKit (depth)
open DC.First
open HeadForcing.Dependent.Transition (forceBoth forceEx)
open Q5Bounds.Choice.SetForcing
open private Paths.pathF Paths.pickF from Q5Bounds.Choice.LongPaths

def legal : HF.Formula 6 := Paths.pathF 2 3 5 4 0 1

def pick : HF.Formula 6 := Paths.pickF 2 3 5 4 0 1

private theorem joined :
    nextF = ex (andF (rename (slots 0 1 3 4 5 6) legal)
        (rename (slots 0 2 3 4 5 6) pick)) := by rfl

variable {n d : Nat} {Γ : List (HF.Formula n)}
  {w : Site n} {p s i b Y B F S : Fin n}

def legalAt (w : Site n) (p s i Y B F S : Fin n) :=
  tr p w.carrier w.order (slots s i Y B F S) legal

def pickAt (w : Site n) (p s b Y B F S : Fin n) :=
  tr p w.carrier w.order (slots s b Y B F S) pick

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

theorem choose (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (v : Pf Γ (Force.valid w p) 512)
    (history : Pf Γ (legalAt w p s i Y B F S) d)
    (step : Pf Γ (pickAt w p s b Y B F S) d) :
    Pf Γ (nextAt w p i b Y B F S) (max d (2^244)+3100) := by
  unfold nextAt
  rw [joined]
  let P := rename (slots (n:=7) 0 1 3 4 5 6) legal
  let Q := rename (slots (n:=7) 0 2 3 4 5 6) pick
  have sm : depth (ex (andF P Q)) ≤ 140 := by unfold P Q; rw [← joined]; exact nextDepth.trans (by decide)
  have sz : depth (andF P Q) ≤ 140 := by rw [GraphKit.depth_ex] at sm; omega
  refine pad (forceEx (φ:=andF P Q) (i:=s) (d:=max d (2^244)+1600)
    O v .arrow sm ?_) (by omega)
  refine pad (forceBoth (P:=P) (S:=Q) (d:=d) (e:=d) A O v (.inl .arrow) .arrow sz ?_ ?_) (by omega)
  · unfold P
    rw [reindex,slotsMap]
    exact history
  · unfold Q
    rw [reindex,slotsMap]
    exact step

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end
