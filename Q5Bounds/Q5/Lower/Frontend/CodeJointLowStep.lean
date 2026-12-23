import Q5Bounds.Q5.Lower.Frontend.CodeJointLowCut
import Q5Bounds.Q5.Lower.Frontend.CodeForceAtoms

/-! # Both comparisons at the same term-order history -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.LowTag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (regularF inLevelF cutF stepF coordinateF relationF dep_in dep_step dep_cut
  dep_coord dep_relation dep_con dep_fire)
open Force (Pf get ap pad carry comp)
open Q5Bounds.Frontend.SetProof.Order
open Q5Bounds.Frontend.SetProof.Order.Compose
open SetArithmetic (rename two three)
open Q5Bounds.Theory (ordinalFormula)
open private Line.rename_and Line.rename_ex Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {s t g r q c b x y z i u v a : Fin n}
    {Ω : List (HF.Formula 1)}
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Q5Bounds.Choice.SetForcing.Term (consistentF hasF rowF)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
variable {L M : Fin n}

open private Decide.NameChild.existsLevel from Q5Bounds.Q5.Lower.Frontend.CodeNameChildLevel
namespace Cut

private theorem liftCut (a : Cut Γ q c L r) (ct : Pf Γ (coordinateF t) 0)
    (l : Pf Γ (inLevelF t c) (2^102)) (k : Hit Γ (cutF r t x) 24) :
    Pf Γ (cutF q t x) (2^103) := by
  let p := HF.Formula.mem 0 x.succ
  let P := Compose.belongs 0 q.succ t.succ
  have j := k.fresh.left.start
  have u := (a.desc.shiftCut (added p Γ)).was j.left.pf
  have left := (done u.left.pf).leftRight (done j.right.pf)
  have h : Hit (P :: Γ.map (rename Fin.succ)) P 0 := by
    have v := dep_in 0 t.succ
    exact ⟨get List.mem_cons_self,by simp only [P,Compose.belongs,depth_and,depth]; omega⟩
  have f := added P Γ
  have z := a.map f
  have e := carry f ct
  rw [renCoord] at e
  have y := includeLevel z.incl (ordOfReg z.low.reg) (ordOfReg (regularAt e))
    (Rank.carryIn f l) h.right.pf
  have m := z.desc.put (pad h.left.pf (by decide)) y
  have b := (k.shiftCut f).put m (pad h.right.pf (by decide))
  exact pad ((left.imp.leftRight (done b).imp).all (small (dep_cut q t x))) (by decide)

theorem trigger (a : Cut Γ q c L r) (ct : Pf Γ (coordinateF t) 0)
    (l : Pf Γ (inLevelF t c) (2^102)) (k : Pf Γ (Order.Compose.test g r t s) 0) :
    Pf Γ (Order.Compose.test g q t s) (2^103+84) := by
  let P := andF (cutF r.succ t.succ 0) (tripleF g.succ t.succ s.succ 0)
  have h := Hit.mk k (small (depthTest ..))
  have j := added P Γ
  have z := carry j ct
  rw [renCoord] at z
  have v := (a.map j).liftCut z (Rank.carryIn j l) h.opened.left
  refine h.elim (e:=2^103+36) ?_ (small (depthTest g q t s))
  rw [Order.Compose.renTest]
  apply Goal.witness (P:=andF (cutF q.succ.succ t.succ.succ 0)
    (tripleF g.succ.succ t.succ.succ s.succ.succ 0)) 0
  rw [Line.rename_and,renCut,renTriple]
  exact ((done v).leftRight (done h.opened.right.pf)).raise (by decide)

private theorem agrees (a : Cut Γ q c L r) (h : Pf Γ (stepF g b q q) 0)
    (m : Pf Γ (.mem t b) 0) (ct : Pf Γ (coordinateF t) 0)
    (k : Pf Γ (Order.Compose.test g r t s) 0) (i y : Fin n) :
    Goal Γ ((fires g r t s i y).imp
      (.all ((fires g.succ r.succ t.succ s.succ i.succ 0).imp (.eq y.succ 0)))) (2^104) := by
  let P := fires g r t s i y
  let Q := fires g.succ r.succ t.succ s.succ i.succ 0
  have f := Force.addContext Γ P
  have l := (a.map f).fireLow (g:=g) (t:=t) (s:=s) (i:=i) (y:=y) (get List.mem_cons_self)
  have v := (a.map f).trigger (Order.extra P ct) l (Order.extra P k)
  have eq := evalAt (Order.extra P h) (Order.extra P m) (Order.extra P ct) v
  have z := (Hit.mk eq (small (dep_con ..))).atSlot i
  rw [rename] at z
  have w := z.atSlot y
  simp only [Line.rename_and,rename,renFire] at w
  have one := includedFire (g:=g) (c:=t) (r:=s) (j:=i) (y:=y)
    (a.desc.under P) (get List.mem_cons_self)
  have two := includedFire (g:=g.succ) (c:=t.succ) (r:=s.succ) (j:=i.succ) (y:=0)
    ((a.desc.under P).shiftCut (added Q _)) (get List.mem_cons_self)
  have u := (((w.left.ap one).fresh.under Q).ap two)
  exact (done u.pf).imp.all.imp.raise (by decide)

private theorem consistent (a : Cut Γ q c L r) (h : Pf Γ (stepF g b q q) 0)
    (m : Pf Γ (.mem t b) 0) (ct : Pf Γ (coordinateF t) 0)
    (k : Pf Γ (Order.Compose.test g r t s) 0) :
    Pf Γ (consistentF g r r t s) (2^104+32) := by
  have f := comp (up Γ) (up _)
  have v := carry f ct
  have w := carry f k
  rw [renCoord] at v
  rw [Order.Compose.renTest] at w
  have left := (a.map f).agrees (stepCarry f h) (carry f m) v w 1 0
  let P := fires g.succ.succ r.succ.succ t.succ.succ s.succ.succ 1 0
  have right : Goal ((Γ.map (rename Fin.succ)).map (rename Fin.succ)) (P.imp P) 2 :=
    (done (get (d:=0) List.mem_cons_self)).imp
  exact ((left.leftRight right).all.all) (small (dep_con g r r t s))

private theorem covers (a : Cut Γ q c L r) (h : Pf Γ (consistentF g q q t s) 80) :
    Pf Γ (consistentF g q r t s) 304 := by
  have f := comp (up Γ) (up _)
  have l := (Hit.mk h (small (dep_con ..))).fresh.fresh
  let P := fires g.succ.succ r.succ.succ t.succ.succ s.succ.succ 1 0
  have v := includedFire (g:=g.succ.succ) (c:=t.succ.succ) (r:=s.succ.succ) (j:=1) (y:=0)
    ((a.desc.shiftCut f).under P) (get List.mem_cons_self)
  exact ((done l.left.pf).leftRight (done v).imp).all.all (small (dep_con g q r t s))

theorem both (a : Cut Γ q c L r) (hi : Decide.CheckRank.Frame Γ b M)
    (lt : Pf Γ (.mem c b) 24) (h : Pf Γ (stepF g b q q) 0) :
    Pf Γ (stepF g b q r) (2^105+86) ∧ Pf Γ (stepF g b r r) (2^105+86) := by
  have l := (unpack h).left.pf
  have v := (unpack h).right.right.left
  have z := inOfMem a.low.lev (a.inside v)
  have ix : Pf Γ (inLevelF r b) (2^105) :=
    pad (mono hi.ground (ordOfReg hi.reg) (Decide.NameChild.existsLevel l) lt z) (by decide)
  constructor
  · refine build (d:=2^105) (pad l (by decide)) ix (pad v.pf (by decide)) ?_
    intro m Δ f j t s i ct k
    exact pad ((a.map j).covers (evalAt (stepCarry j h) i ct k)) (by decide)
  · refine build (d:=2^105) ix ix (pad (rawCut a.desc v) (by decide)) ?_
    intro m Δ f j t s i ct k
    exact pad ((a.map j).consistent (stepCarry j h) i ct k) (by decide)

end Cut

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.LowTag
end
