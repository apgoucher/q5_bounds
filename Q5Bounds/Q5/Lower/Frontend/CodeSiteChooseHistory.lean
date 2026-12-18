import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseTableStep
import Q5Bounds.Q5.Lower.Frontend.CodeGroundList

/-! # Existence of a full comparison history below a regular stage

Ordinary membership induction over τ proves the row law for all τ∈b
at once. No assumption that the stage's order already has a condition
is required. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.HistoryTable
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit
open Force
open private Line.rename_comp Line.rename_and Line.rename_ex Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open Q5Bounds.Theory (ordinalFormula)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin 19 → Fin n} {b x c L N : Fin n}

open Q5Bounds.Choice.SetForcing.Term (rowF hasF unionF)
open GraphKit.Orders (regularF cutF inLevelF dep_in dep_cut)
variable {M V H B D η e w τ i p y a : Fin n}
open GraphKit.Orders (relationF stepF dep_relation dep_step dep_triple)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Decide
variable {k t s g h l r q u v : Fin n}

open GroundRules (Rule Ready)
open Line.Ground (inductionF beforeF progressiveF)
open Greatest.Permutation.Mixed (carryLaw)

def condition : HF.Formula 3 := .imp (.mem 0 2) (rows 1 0)

def previous (g b τ : Fin n) :=
  HF.Formula.all (.imp (.mem 0 τ.succ) (.imp (.mem 0 b.succ) (rows g.succ 0)))

def progress (g b : Fin n) :=
  HF.Formula.all (.imp (previous g.succ b.succ 0) (.imp (.mem 0 b.succ) (rows g.succ 0)))

theorem rowsSize (g τ : Fin n) : depth (rows g τ) ≤ 346 := by
  have z := dep_triple g.succ.succ τ.succ.succ 1 0
  have u := dep_step g.succ.succ τ.succ.succ 1 0
  simp only [Order.Compose.rows,equation,iffF,depth_and,depth]; omega

theorem previousSize (g b τ : Fin n) : depth (previous g b τ) ≤ 350 := by
  have a := rowsSize g.succ 0
  simp only [previous,depth]; omega

theorem progressSize (g b : Fin n) : depth (progress g b) ≤ 355 := by
  have a := previousSize g.succ b.succ 0
  have c := rowsSize g.succ 0
  simp only [progress,depth]; omega

theorem conditionSize : depth condition ≤ 347 := by
  have r := rowsSize (1 : Fin 3) 0
  simp only [condition,depth]; omega

def byInduction := Rule.induct condition (by decide) (conditionSize.trans (by decide))

def filtered := Rule.separate test (by decide)
    ((chosenSize (0 : Fin 1)).trans (by decide))

def agreement := Rule.induct Order.Change.condition (by decide)
    (Order.Change.conditionDepth.trans (by decide))

def rules : List Rule := [filtered,byInduction,agreement]

private theorem earlier (top : CheckRank.Frame Γ b V)
    (p : Pf Γ (previous g b τ) 0) (lt : Pf Γ (.mem τ b) 0) :
    Pf Γ (Order.history g τ) 512 := by
  let P := HF.Formula.mem 0 τ.succ
  let i := added P Γ
  have o := carry i (ordOfReg top.reg)
  rw [renOrd] at o
  have k : Pf (P :: Γ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have z := Order.Compose.trans o (carry i lt) k
  have q := Hit.mk p (Order.Compose.small (previousSize ..))
  unfold previous at q
  have u := ap (ap (Order.extra P q.fresh.pf) k) z
  have r : Goal Γ (Order.history g τ) 512 := (done u).imp.all.raise (by decide)
  exact r (Order.Compose.small (histDepth ..))

private theorem advance (pair : pairLaw n ∈ Γ) (top : CheckRank.Frame Γ b V)
    (a : Order.closed n Order.Change.law ∈ Γ) (tab : Pf Γ (spec g V) 0) :
    Pf Γ (progress g b) (2^225+94) := by
  let P := previous g.succ b.succ 0
  let Q := HF.Formula.mem 0 b.succ
  let i := Force.comp (added P Γ) (Joint.push _ Q)
  have z := carry i tab
  rw [specMap] at z
  have j := top.map i
  have lt : Pf (Q :: P :: Γ.map (rename Fin.succ)) Q 0 := get List.mem_cons_self
  have h := earlier (g:=g.succ) j (get (.tail _ List.mem_cons_self)) lt
  have u := stage (i _ pair) j (carryLaw i a) z lt h
  exact u.imp.imp.all (Order.Compose.small (progressSize ..))

theorem derive (pair : pairLaw n ∈ Γ) (top : CheckRank.Frame Γ b V)
    (a : Ready Γ rules) (tab : Pf Γ (spec g V) 0) :
    Pf Γ (Order.history g b) (2^225+95) := by
  have rule : byInduction ∈ rules := .tail _ List.mem_cons_self
  have pre : Order.closed n Order.Change.law ∈ Γ :=
    a agreement (.tail _ (.tail _ List.mem_cons_self))
  have ind := a.induct (P:=condition) (s:=conditionSize.trans (by decide))
    (a:=by decide) rule (two g b)
  simp only [inductionF,progressiveF,beforeF,condition,rename,renRows] at ind
  have z : Pf Γ ((progress g b).imp (Order.history g b)) 4 := ind
  exact ap z (advance pair top pre tab)

theorem existsHistory (pair : pairLaw n ∈ Γ) (top : CheckRank.Frame Γ b V)
    (a : Ready Γ rules) : Pf Γ (ex (Order.history 0 b.succ)) (2^226) := by
  let P := spec 0 V.succ
  let i := added P Γ
  have h : Hit Γ (ex P) 2 := ⟨separate (a filtered List.mem_cons_self) V, by
    have r := chosenSize (0 : Fin (n+2))
    simp only [P,spec,iffF,depth_ex,depth_and,depth]; omega⟩
  have d := derive (i _ pair) (top.map i) (a.map i) h.opened.pf
  have z : Goal (P :: Γ.map (rename Fin.succ)) (rename Fin.succ (ex (Order.history 0 b.succ)))
      (2^225+107) := by
    rw [Line.rename_ex,renameHistory]
    refine Goal.witness 0 ?_
    rw [renameHistory]
    exact done d
  have c := histDepth (0 : Fin (n+1)) b.succ
  exact pad (h.elim z (by rw [depth_ex]; omega)) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.HistoryTable
end
