import Q5Bounds.Q5.Lower.Frontend.CodeTransposeSingle

/-! # Equal output forbids membership between the two input keys -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K N get ap pad carry comp)
open SetArithmetic (rename two three)
open Q5Bounds.Frontend.SetProof.Order (extra)
open Order.Compose (Hit iffF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {S τ i j k : Fin n} {A B X : HF.Formula n}

namespace Table
variable {G H β γ q t u v l : Fin n}

open Order.Compose (Goal done)
variable {z : Fin n}

private theorem earlierDepth (G i x : Fin n) : depth (earlier G i x) ≤ 430 := by
  simp only [earlier,depth_ex,depth_and,Switch.orDepth,depth,depEntry]
  decide

private theorem earlierIntro (l : Pf Γ (.mem j k) 0) (r : Pf Γ (entry H j z) 0)
    (e : Pf Γ (.eq i z) 13527) : Pf Γ (earlier H k i) 13601 := by
  have s := Switch.right (A:=.mem i z) e (of_decide_eq_true rfl)
  have p := (done l).leftRight ((done r).leftRight (done s))
  have y : Goal Γ (ex (andF (.mem j.succ k.succ)
      (andF (entry H.succ j.succ 0) (orF (.mem i.succ 0) (.eq i.succ 0))))) 13589 :=
    Goal.witness z p
  have w : Goal Γ (earlier H k i) 13601 := Goal.witness j y
  exact w (earlierDepth ..)

theorem activeRow (p : Hit Γ (data q t τ j i β G) 0) :
    Hit Γ (andF (.mem j τ) (andF (.mem i τ)
      (andF (initial G j) (value G β j i)))) 77 := by
  have g := p.right.right.left
  have e := p.right.right.right
  exact ((g.atSlot j).atSlot i).ap e.pf

private theorem earlierFrom (E : Order.EqEnv Γ) (ext : Ext Γ)
    (law : Order.closed n equalAx ∈ Γ)
    (a : Hit Γ (data q t τ j i β G) 0) (b : Hit Γ (data q t τ k i γ H) 0)
    (l : Pf Γ (.mem j k) 0) : Pf Γ (earlier H k i) 13649 := by
  have init := (activeRow b).right.right.left
  have x : Hit Γ (ex (entry H.succ j.succ 0)) 152 := (init.atSlot j).ap l
  refine openAt (Q:=earlier H k i) (e:=13601) x.pf
    ((depEntry ..).le.trans (by decide)) ((earlierDepth ..).trans (by decide)) ?_
  intro Δ f r
  have p := a.map f
  have s := b.map f
  rw [renData] at p s
  have e := compareEntries (E.map f) (ext.map f) (f _ law)
    p.left s.left p.right.right.left.pf s.right.right.left.pf p.right.right.right.pf
    (k:=0) (pad r (by decide))
  exact earlierIntro (k:=k.succ) (carry f l) r e

theorem notEarlierKey (E : Order.EqEnv Γ) (ext : Ext Γ)
    (irr : Order.closed n noSelf ∈ Γ) (law : Order.closed n equalAx ∈ Γ)
    (a : Hit Γ (data q t τ j i β G) 0) (b : Hit Γ (data q t τ k i γ H) 0) :
    Pf Γ (N (.mem j k)) 13655 := by
  let X := HF.Formula.mem j k
  have y := earlierFrom (E.push X) (show Ext (X :: Γ) from .tail _ ext)
    (.tail _ law) (a.under X) (b.under X) (get List.mem_cons_self)
  have w := (activeRow b).right.right.right
  have e : Hit Γ (iffF (.mem i i) (orF (.mem i γ) (earlier H k i))) 151 := w.atSlot i
  have v := Switch.right (A:=.mem i γ) y e.right.assume.size
  have m := (e.right.under X).ap v
  have n : Hit Γ (.all (N (.mem 0 0))) 0 := ⟨get irr,of_decide_eq_true rfl⟩
  exact (ap (extra X (n.atSlot i).pf) m.pf).impI.enlarge (of_decide_eq_true rfl) le_rfl

end Table

end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
