import Q5Bounds.Q5.Lower.Frontend.CodeComposeRankOrdInduct
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphOrdinalFrame
import Q5Bounds.Q5.Lower.Frontend.CodeSetSupply

/-! Every stage in W has a rank in λ because W is included in Y.
The rank computation of such an ordinal returns the ordinal itself. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad carry)
open SetArithmetic (rename)
open Order.Compose
open GraphKit (depth depth_and depth_rename depth_ex)
open GraphKit.Premise (atIndex)
open Source.Forcing.Realize (dcStage)
open Source.Forcing.Realize.Critical (stageDepth)
open Q5Bounds.Theory (ordinalFormula)
open private Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n : Nat} {Γ : List (HF.Formula n)} {x y z w : Fin n}

private theorem ordinalAt (st : Pf Γ (atIndex dcStage z) 0) :
    Pf Γ (ordinalFormula z) 72 := by
  have sz : depth (atIndex dcStage z) ≤ 580 := (depth_rename ..).le.trans stageDepth
  simp only [atIndex,dcStage,GraphKit.Orders.both,GraphKit.stage,Line.rename_and] at st sz
  have a := st.left (capGap (sz.trans (by decide)))
  rw [depth_and] at sz
  have b := a.left (capGap (by omega))
  rw [depth_and] at sz
  exact b.left (capGap (by omega))

private theorem recover (e : Order.EqEnv Γ)
    (h : Pf Γ (.all (Rho.F 0)) 1500) (o : Pf Γ (ordinalFormula x) 72)
    (g : Pf Γ (Rho.gain x z) 259) : Pf Γ (.mem x z) 1600 := by
  have all := Hit.mk h (by have := Rho.fSize (0 : Fin (n+1)); rw [depth]; omega)
  have u := all.atSlot x
  rw [Rho.renF] at u
  let P := andF (Rho.rank x.succ 0) (.mem 0 z.succ)
  have sz : depth (Rho.gain x z) ≤ 430 := by
    have := Rho.rankSize x.succ 0
    simp only [Rho.gain,depth_ex,depth_and,depth]; omega
  have c := Hit.mk g sz
  have q := ((u.ap o).fresh.under P).ap c.opened.left.pf
  have r := ap ((e.next P).mem q.pf ((e.next P).refl z.succ)) c.opened.right.pf
  exact pad (c.elim (p:=.mem x z) (done r) (of_decide_eq_true rfl)) (by decide)

private theorem boundAt (e : Order.EqEnv Γ)
    (h : Pf Γ (.all (Rho.F 0)) 1500)
    (a : Pf Γ (sub w y) 0) (b : Pf Γ (Rho.rank y z) 0) :
    Pf Γ (bound w z) 3000 := by
  let P := HF.Formula.mem 0 w.succ
  let Q := atIndex dcStage (0 : Fin (n+1))
  let T := P :: Γ.map (rename Fin.succ)
  let r := HF.Formula.mem (0 : Fin (n+1)) y.succ
  have i : Force.extend Fin.succ Γ (Q :: T) := fun _ p => .tail _ (.tail _ (List.mem_map_of_mem p))
  have E := e.map i
  have j := carry i h
  rw [rename,Rho.renF] at j
  have k := carry i b
  rw [Rho.renRank] at k
  have l : Pf (Q :: T) r 3 :=
    Order.extra _ (((Hit.mk a (of_decide_eq_true rfl)).fresh.start).pf)
  have t := Rho.lower (s:=y.succ) (u:=z.succ) (t:=0) (E.push r) (Order.extra r k)
    (get List.mem_cons_self)
  have v := recover (x:=0) (z:=z.succ) E j (ordinalAt (get List.mem_cons_self)) (t.inlineProof l)
  have m : depth Q ≤ 580 := (depth_rename ..).le.trans stageDepth
  apply v.impI.impI.allI.enlarge _ (by decide)
  simp only [price,depth,P,K]; omega

theorem cutOf (a : Rho.FixedPoint) (b : Rho.Contained) : Pf cutFrame (bound 0 2) 3000 := by
  have e : Order.EqEnv cutFrame := ((((Stored.env 3).push _).push _).push _).push _
  have h := Rho.fixed a b e (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.head _)))
  exact boundAt (y:=1) e h (get (.head _)) (get (.tail _ (.head _)))

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC
end
