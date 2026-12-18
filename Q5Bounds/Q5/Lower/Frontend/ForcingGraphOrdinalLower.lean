import Q5Bounds.Q5.Lower.Frontend.ForcingGraphOrdinalBase
import Q5Bounds.Q5.Lower.Frontend.GenericZFDCDepth

/-! # A regular ordinal strictly below the critical point

The limit-stage hypothesis makes the critical point regular and hence
inhabited. Apply its cofinality clause to any one of these inhabitants. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Simple
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K pad)
open SetArithmetic (rename)
open private Line.rename_and Line.rename_ex Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open GraphKit.Orders (limitStage regularF regular)
open Q5Bounds.Theory (ordinalFormula)
variable {n : Nat} {Γ : List (HF.Formula n)} {x : Fin n}

private theorem limit (o : Pf Γ (rename (fun _ => x) GraphKit.Orders.both) 0) :
    Hit Γ (rename (fun _ => x) limitStage) 24 := by
  have h := Source.Forcing.Realize.Critical.stageTight
  rw [Source.Forcing.Realize.dcStage,depth_and,depth_and,GraphKit.Orders.both,depth_and] at h
  rw [GraphKit.Orders.both,Line.rename_and] at o
  refine ⟨o.right ?_,?_⟩
  · simp only [price,depth_and,depth_rename,K]
    omega
  · have s := Order.regularDepth
    simp only [depth_rename,limitStage,GraphKit.Orders.above,depth_and,depth,depth_ex]
    omega

theorem isOrdinal (o : Pf Γ (rename (fun _ => x) GraphKit.Orders.both) 0) :
    Pf Γ (ordinalFormula x) 512 := by
  have h := limit o
  rw [limitStage,Line.rename_and] at h
  have s := h.left
  rw [regular,Line.rename_and] at s
  exact pad s.left.pf (by decide)

private def offer (x i y : Fin n) :=
  andF (.mem i y) (andF (.mem y x) (regularF y))

private theorem dropWitness {i : Fin n}
    (h : Hit Γ (ex (offer x.succ i.succ 0)) 51) :
    Pf Γ (ex (andF (.mem 0 x.succ) (regularF 0))) 99 := by
  have q := h.opened
  unfold offer at q
  refine h.elim (e:=36) ?_ ((show depth (ex (andF (.mem 0 x.succ) (regularF 0))) ≤ 430 by
    have a := regDepth (0 : Fin (n+1))
    rw [depth_ex,depth_and,depth]; omega))
  rw [Line.rename_ex]
  refine Goal.witness (d:=24) 0 ?_
  simp only [Line.rename_and,rename,renReg]
  exact done q.right.pf

theorem lowerReg (o : Pf Γ (rename (fun _ => x) GraphKit.Orders.both) 0) :
    Pf Γ (ex (andF (.mem 0 x.succ) (regularF 0))) 500 := by
  have h := limit o
  rw [limitStage,Line.rename_and] at h
  have s := h.left
  rw [regular,Line.rename_and] at s
  have t := s.right
  rw [Line.rename_and] at t
  have f := t.left
  rw [Line.rename_ex,rename] at f
  have p : Hit Γ (ex (.mem 0 x.succ)) 96 := f
  have b := h.right.push (.mem 0 x.succ)
  rw [Line.rename_comp] at b
  simp only [GraphKit.Orders.above,rename,Line.rename_ex,Line.rename_and,Line.rename_comp] at b
  have c := b.atSlot 0
  simp only [rename,Line.rename_ex,Line.rename_and,Line.rename_comp] at c
  have a : Hit (HF.Formula.mem 0 x.succ :: Γ.map (rename Fin.succ))
      ((HF.Formula.mem 0 x.succ).imp (ex (offer x.succ.succ 1 0))) 50 := c
  have r := dropWitness (x:=x.succ) (i:=0) (a.ap p.opened.pf)
  have sz : depth (ex (andF (.mem 0 x.succ) (regularF 0))) ≤ 430 := by
    have y := regDepth (0 : Fin (n+1))
    rw [depth_ex,depth_and,depth]; omega
  refine pad (p.elim (e:=99) ?_ sz) (by decide)
  simp only [Line.rename_ex,Line.rename_and,rename,renReg]
  exact done r

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Simple
end
