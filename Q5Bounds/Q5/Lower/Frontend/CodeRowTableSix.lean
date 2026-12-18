import Q5Bounds.Q5.Lower.Frontend.CodeRowTableBase

/-! # Keeping the output table and radius through a six-variable scan

The scanner introduces the row position in register 15. The following five
registers do not shadow it or the radius. The output table needs only the
limit and the values in registers 2, 3, and 4.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction
open Trail (Stage)
open Calc (Tree)
open HistoryAgreement.Graph (Ground)

variable {B : SortContext sig} {n m : Nat} {Γ : List (HF.Formula n)}
  {t : Stage B m} {f : Fin m → Fin n} {L R l M c v U T D : Fin n}

private theorem pushOutput (out : Output Γ t f L R l M c v)
    (x : Fin n) (j : Nat) (hj : 4 < j) :
    Output Γ (t.push j) (Fin.cases x f) L R l M c v :=
  ⟨out.A, out.lim.push x j, out.len.push x (by omega), out.val.push x (by omega),
    out.factor.push x (by omega), out.nlen, out.nfactor, out.nval, out.nlim,
    out.small, out.succ, out.capacity⟩

theorem Output.six (out : Output Γ t f L R l M c v) (z a b x y k : Fin n) :
    Output Γ t.six (Stage.args6 f z a b x y k) L R l M c v := by
  have o := pushOutput out z 15 (by decide)
  have o := pushOutput o a 16 (by decide)
  have o := pushOutput o b 17 (by decide)
  have o := pushOutput o x 18 (by decide)
  have o := pushOutput o y 19 (by decide)
  exact pushOutput o k 20 (by decide)

theorem atSix (out : Output Γ t f L R l M c v)
    (radius : Tree Γ t.slots f t.reg (.var 14) R 3)
    (C : MP.Context Γ U) (G : Ground Γ U) (src : Contents Γ U T D l M v)
    (z a b x y k : Fin n) (hz : Trail.Small Γ L z 0) :
    Surface Γ t.six (Stage.args6 f z a b x y k) L R z := by
  have p : Tree Γ (t.push 15).slots (Fin.cases z f) (t.push 15).reg (.var 15) z 3 :=
    .reg ⟨.here,rfl,rfl⟩ hz.num.arithmetic
  refine ⟨?_,?_,l,M,c,v,U,T,D,?_,C,G,src⟩
  · exact p.install (j:=16) a (by rw [Calc.avoids]; decide) |>.install (j:=17) b (by rw [Calc.avoids]; decide)
      |>.install (j:=18) x (by rw [Calc.avoids]; decide) |>.install (j:=19) y (by rw [Calc.avoids]; decide)
      |>.install (j:=20) k (by rw [Calc.avoids]; decide)
  · exact radius.install (j:=15) z (by rw [Calc.avoids]; decide) |>.install (j:=16) a (by rw [Calc.avoids]; decide)
      |>.install (j:=17) b (by rw [Calc.avoids]; decide) |>.install (j:=18) x (by rw [Calc.avoids]; decide)
      |>.install (j:=19) y (by rw [Calc.avoids]; decide) |>.install (j:=20) k (by rw [Calc.avoids]; decide)
  · exact out.six z a b x y k

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
