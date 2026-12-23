import Q5Bounds.Q5.Lower.Frontend.CodeSetSupply
import Q5Bounds.Q5.Lower.Frontend.CodeJointLowLevel
import Q5Bounds.Q5.Lower.Frontend.CodeCheckRankLevels

/-! # Restricting a term condition at an arbitrary regular height
The computation uses regularity directly, including for limit stages.
A firing row witnesses its coordinate inside the restricting level.
-/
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
open private Decide.NameChild.first from Q5Bounds.Q5.Lower.Frontend.CodeNameChildLevel

theorem makeCut (a : Decide.CheckRank.Frame Γ c L) (q : Fin n) :
    Hit Γ (ex (cutF q.succ c.succ 0)) (2^101) := by
  have m := a.ground.intersect q L
  let P := Compose.meet q.succ L.succ 0
  have h := a.map (added P Γ)
  have low : Pf (P :: Γ.map (rename Fin.succ)) (cutF q.succ c.succ 0) (2^100+224) := by
    have i := m.opened.fresh.left.start
    have j := m.opened.fresh.right
    let p := HF.Formula.mem 0 (Fin.succ (0 : Fin (n+1)))
    let z := Compose.belongs 0 q.succ.succ c.succ.succ
    have u := h.map (added p _)
    have y := inOfMem u.lev i.right.pf
    have w : Hit (z :: (P :: Γ.map (rename Fin.succ)).map (rename Fin.succ)) z 0 := by
      have e := dep_in 0 c.succ.succ
      exact ⟨get List.mem_cons_self,by simp only [z,Compose.belongs,depth_and,depth]; omega⟩
    have k := h.map (added z _)
    have l := memOfIn (k.ground.uniformAt (ordOfReg k.reg)) k.lev w.right.pf
    have e := ap (Order.extra z j.pf) (((done w.left.pf).leftRight (done l)) j.assume.size)
    have f := (((done i.left.pf).leftRight (done y)).imp.leftRight (done e).imp).all
    exact pad (f (small (dep_cut ..))) (by decide)
  have s : depth (ex (cutF q.succ c.succ 0)) ≤ 430 := by
    have z := dep_cut q.succ c.succ 0
    rw [depth_ex]
    omega
  refine ⟨pad (d:=max 4 (2^100+236)+48) (m.elim (e:=2^100+236) ?_ s) (by decide),s⟩
  exact done (low.exFresh (fits s))

structure Cut (Γ : List (HF.Formula n)) (q c L r : Fin n) : Prop where
  low : Decide.CheckRank.Frame Γ c L
  desc : Hit Γ (cutF q c r) 24
  incl : Pf Γ (.all (claim 0)) (2^101)

namespace Cut

theorem map (a : Cut Γ q c L r) (j : Force.extend f Γ Δ) :
    Cut Δ (f q) (f c) (f L) (f r) := by
  have k := carry j a.incl
  rw [rename,renClaim] at k
  exact ⟨a.low.map j,a.desc.shiftCut j,k⟩

private theorem bound (a : Cut Γ q c L r) (l : Hit Γ (rank q c b) 24) :
    Pf Γ (bounded r b) 83 := by
  let p := HF.Formula.mem 0 r.succ
  have u := (a.desc.shiftCut (added p Γ)).was (w:=0) (get (u:=p) (d:=0) List.mem_cons_self)
  have f := ((l.fresh.under p).ap u.left.pf).ap u.right.pf
  exact (done f.pf).imp.all (small (boundedDepth ..))

theorem inside (a : Cut Γ q c L r) (rawQ : Hit Γ (Order.Compose.raw q) 72) :
    Pf Γ (.mem r L) (2^100+176) := by
  let P := andF (.mem 0 c.succ) (rank q.succ c.succ 0)
  have l := rawQ.ranksAt a.low.reg
  have j := a.map (added P Γ)
  have h := j.low.into l.opened.left.pf (j.bound l.opened.right)
  exact l.elim (p:=.mem r L) (e:=2^100+128) (done (pad h (by decide))) (of_decide_eq_true rfl)

private theorem rowLow (a : Cut Γ q c L r) (m : Pf Γ (.mem x r) 24)
    (h : Hit Γ (rowF x t i y z) 24) : Pf Γ (inLevelF t c) (2^100+5200) := by
  let P := andF (VonNeumannArithmetic.ordered t.succ.succ i.succ.succ 1)
    (andF (VonNeumannArithmetic.ordered y.succ.succ z.succ.succ 0) (VonNeumannArithmetic.ordered 1 0 x.succ.succ))
  have hit : Hit Γ (ex (ex P)) 24 := h
  have f := comp (added (ex P) Γ) (added P _)
  have k := (a.map f).low
  have l := Rank.carryIn f (a.desc.was m).right.pf
  have w := hit.opened.opened
  let R := VonNeumannArithmetic.ordered (1 : Fin (n+2)) 0 x.succ.succ
  have first := Decide.NameChild.first (k.ground.push R) (Order.extra R (ordOfReg k.reg))
    (Order.extra R l) (y:=1) (a:=0) ⟨get List.mem_cons_self,w.right.right.size⟩
  have left := first.inlineProof w.right.right.pf
  have u := Decide.NameChild.first k.ground (ordOfReg k.reg) left w.left
  apply pad (d:=max 24 (2^100+5148)+48) _ (by decide)
  refine hit.elim (e:=2^100+5148) ?_ (small (dep_in ..))
  rw [renIn]
  refine Goal.raise (d:=max 0 (2^100+5048)+48) ?_ (by decide)
  refine hit.opened.elim (e:=2^100+5048) ?_
  rw [renIn]
  exact done (pad u (by decide))

private theorem hasLow (a : Cut Γ q c L r) (h : Hit Γ (hasF r t i y z) 24) :
    Pf Γ (inLevelF t c) (2^100+5248) := by
  let P := andF (.mem 0 r.succ) (rowF 0 t.succ i.succ y.succ z.succ)
  have l := (a.map (added P Γ)).rowLow h.opened.left.pf h.opened.right
  refine h.elim (e:=2^100+5200) ?_ (small (dep_in ..))
  rw [renIn]
  exact done l

theorem fireLow (a : Cut Γ q c L r) (h : Pf Γ (fires g r t s i y) 0) :
    Pf Γ (inLevelF t c) (2^102) := by
  let P := andF (hasF r.succ t.succ i.succ y.succ 0) (tripleF g.succ t.succ s.succ 0)
  have hit := Hit.mk h (small (dep_fire ..))
  have u := (a.map (added P Γ)).hasLow hit.opened.left
  apply pad (d:=max 0 (2^100+5248)+48) _ (by decide)
  refine hit.elim (e:=2^100+5248) ?_ (small (dep_in ..))
  rw [renIn]
  exact done u

end Cut

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.LowTag
end
