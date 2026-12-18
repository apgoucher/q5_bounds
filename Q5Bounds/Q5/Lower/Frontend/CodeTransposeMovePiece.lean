import Q5Bounds.Q5.Lower.Frontend.CodeTransposeMoveEarlier
import Q5Bounds.Q5.Lower.Frontend.CodeTransposeMoveCopy

/-! # Checking the recursion equation one ordered pair at a time -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K N get ap pad carry comp)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (coordinateF dep_coord)
open SetArithmetic (rename)
open Q5Bounds.Frontend.SetProof.Order (extra EqEnv)
open Order.Compose (Hit Goal done iffF renCoord)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Decide
open private Line.rename_and Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {M S b c p t τ β G i j : Fin n}

variable {E D a x u y : Fin n}
open Table (admissible value renAdm equalAx noSelf depGraph depEntry)
open Order.Compose (up)
open SetArithmetic (two)

def piece (G τ β i j : Fin n) :=
  andF (.mem i τ) (andF (.mem j τ) (andF (Table.initial G i) (value G β i j)))

theorem sizePiece (G τ β i j : Fin n) : depth (piece G τ β i j) ≤ 100 := by
  simp only [piece,depth_and,Table.initial,depth_ex,depEntry,value,iffF,Table.earlier,Switch.orDepth,depth]
  decide

theorem renPiece (f : Fin n → Fin m) : rename f (piece G τ β i j) =
    piece (f G) (f τ) (f β) (f i) (f j) := by
  simp only [piece,Line.rename_and,rename]
  rfl

theorem readPiece (g : Pf Γ (admissible G τ β) 0) (a : Pf Γ (entry G i j) 0) :
    Hit Γ (piece G τ β i j) 5 := by
  have h := Hit.mk g ((depGraph ..).le.trans (by decide))
  exact ((h.atSlot i).atSlot j).ap a

theorem buildGraph (step : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Δ → ∀ i j, Pf Δ (entry (f G) i j) 0 →
    Pf Δ (piece (f G) (f τ) (f β) i j) d) : Pf Γ (admissible G τ β) (d+10) := by
  let j := comp (up Γ) (Order.added (entry G.succ.succ 1 0) _)
  have p := step j 1 0 (get List.mem_cons_self)
  have step : Goal Γ (admissible G τ β) (d+10) := (done p).imp.all.all
  exact step ((depGraph ..).le.trans (by decide))

/-- The entry of any admissible graph agrees with the value in any
other admissible graph covering that argument. -/
theorem recoverEntry (e : EqEnv Γ) (ext : Ext Γ) (law : Order.closed n equalAx ∈ Γ)
    (g : Pf Γ (admissible G τ β) 0) (h : Pf Γ (admissible E τ β) 0)
    (a : Pf Γ (entry E i j) 0) (has : Pf Γ (ex (entry G.succ i.succ 0)) 256) :
    Pf Γ (entry G i j) 26000 := by
  refine pad (openAt (Q:=entry G i j) has (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) (e:=24727) ?_) (by decide)
  intro Δ f v
  have l := carry f g
  have r := carry f h
  rw [renAdm] at l r
  have w : Pf Δ (entry E.succ i.succ j.succ) 0 := carry f a
  have eq := Table.fixedAgreement (e.map f) (ext.map f) (f _ law) l r v w
  exact changeFirst (e.map f) (entry (1 : Fin 3) 2 0) (of_decide_eq_true rfl)
    (two G.succ i.succ) eq v

theorem carryPiece (l : BelowEntries Γ G E i) (r : BelowEntries Γ E G i)
    (v : Pf Γ (piece G τ β i j) (2^140)) : Pf Γ (piece E τ β i j) (2^192) := by
  have a := Hit.mk v ((sizePiece ..).trans (by decide))
  have s := initialOfEntries l (pad a.right.right.left.pf (by decide))
  have t := valueOfEntries (β:=β) (j:=j) l r (pad a.right.right.right.pf (by decide))
  have u : Goal Γ (piece E τ β i j) (2^192) :=
    ((done a.left.pf).leftRight ((done a.right.left.pf).leftRight
      ((done s).leftRight (done t)))).raise (by decide)
  exact u ((sizePiece ..).trans (by decide))

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
end

