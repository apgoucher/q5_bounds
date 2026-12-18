import Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexNewUnion

/-! # Collecting well-formed child graphs from the induction hypothesis -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Hierarchy.Compute
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_rename depth_and depth_ex computation)
open Force (Pf K pad get ap carry comp)
open SetArithmetic (rename two three)
open Order.Compose (Hit Goal done sub small iffF)
open Decide.Graph (orderedEq entryEq ordDepth entDepth entryMono carrySub entryIntro
  adjoin mapAdjoin atAdjoin subsetOfAdjoin changePair casesOr adjoinExists adjoinEntry)
open Atoms.Equation (join joinIntro Unions openOne forEach allIn)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e j : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {S C U B g h p x a b t y z v u : Fin n}
    {k : Operation}

def collectP (k : Operation) : HF.Formula 2 := child k 0 1
def goodP (k : Operation) : HF.Formula 1 := good k 0

def produced (k : Operation) (y : Fin n) := ex (child k 0 y.succ)
def ready (k : Operation) (x : Fin n) := allIn x (available k 0)
def foundGraphs (k : Operation) (x : Fin n) := allIn x (produced k 0)

theorem renChild (f : Fin n → Fin m) (g y : Fin n) :
    rename f (child k g y) = child k (f g) (f y) := by
  simp only [child,Line.rename_and,Line.rename_ex,goodMap,entryEq]
  rfl

theorem renProduced (f : Fin n → Fin m) (y : Fin n) :
    rename f (produced k y) = produced k (f y) := by
  rw [produced,Line.rename_ex,renChild]
  rfl

theorem producedDepth (k : Operation) (y : Fin n) : depth (produced k y) ≤ 49 := by
  rw [produced,depth_ex]
  exact Nat.add_le_add_right (childDepth ..) _

theorem exposeGraph (a : Hit Γ (available k y) 3) : Pf Γ (produced k y) 168 := by
  have t := a.opened
  unfold result at t
  have h := t.opened
  refine a.elim (e:=120) ?_ (small (producedDepth ..))
  rw [renProduced]
  refine t.elim (e:=72) ?_
  rw [renProduced]
  refine Goal.witness 0 ?_
  rw [renChild]
  unfold child
  refine Goal.leftRight (e:=36) (done h.left.pf) ?_
  refine Goal.witness 1 ?_
  rw [entryEq]
  exact done h.right.pf

theorem foundOf (a : Pf Γ (ready k x) 0) : Pf Γ (foundGraphs k x) 174 := by
  have t := Hit.mk a (by
    have := availableDepth k (0 : Fin (n+1))
    simp only [ready,allIn,depth]
    omega)
  exact (done (exposeGraph t.fresh.start)).imp.all (by
    have := producedDepth k (0 : Fin (n+1))
    simp only [depth]
    omega)

theorem collectAt (h : Order.closed n (Hierarchy.collectF (collectP k)) ∈ Γ) (x : Fin n) :
    Pf Γ ((foundGraphs k x).imp (ex (collected k x.succ 0))) 8 := by
  let P : HF.Formula 6 := rename (two 0 1) (collectP k)
  have hx : depth P ≤ 90 := (depth_rename ..).le.trans
    ((childDepth k (0 : Fin 2) 1).trans (by decide))
  have u := Foundation.reopenAt (p:=RawCollect.sentenceAt 0 P)
    (fun _ : Fin 4 => x) (by have := RawCollect.sentenceDepth hx (0 : Fin 4); omega) h
  simp only [RawCollect.sentenceAt,forEach,allIn,P,Line.rename_ex,Line.rename_and,
    rename,collectP,renChild] at u
  exact u

theorem filterAt (law : Order.closed n (PathSeparate.sepF (goodP k)) ∈ Γ) (C : Fin n) :
    Pf Γ (ex (filter k C.succ 0)) 2 := by
  have t := PathSeparate.reopen (goodP k) (by decide) ((goodDepth k (0 : Fin 1)).trans (by decide))
    C Fin.elim0 law
  simp only [PathSeparate.schema,Line.rename_ex,Line.rename_and,rename,
    goodP,goodMap] at t
  exact t

end Q5Bounds.Frontend.SetProof.Hierarchy.Compute
end
