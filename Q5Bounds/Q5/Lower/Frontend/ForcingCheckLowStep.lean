import Q5Bounds.Q5.Lower.Frontend.ForcingCheckLowTable
import Q5Bounds.Q5.Lower.Frontend.ForcingCheckLowLeast

/-! # One bound for all tags in the check of the current ordinal -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Hierarchy.FirstHead.CheckLow
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (regularF inLevelF dep_in)
open Force (Pf K T N checkAt pad get ap carry comp)
open SetArithmetic (rename two three)
open Order.Compose Order.Compose.Joint
open Decide
open Line.Ground (inductionF progressiveF beforeF depth_induction)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {κ L b s u v z d j t x y A C R h g k U : Fin n}

open Q5Bounds.Frontend.SetProof.Order (added extra)
open Foundation (close)
open DecoderArithmetic.Values (closedMap)

def previous (d κ L : Fin n) :=
  HF.Formula.all ((HF.Formula.mem 0 d.succ).imp (claim 0 κ.succ L.succ))

theorem previousDepth (d κ L : Fin n) : depth (previous d κ L) ≤ 54 := by
  have a := claimDepth 0 κ.succ L.succ
  simp only [previous,depth]
  omega

theorem renPrevious (f : Fin n → Fin m) (d κ L : Fin n) :
    rename f (previous d κ L) = previous (f d) (f κ) (f L) := by
  simp only [previous,rename,renClaim]
  rfl

structure Stage (Γ : List (HF.Formula n)) (d κ L : Fin n) : Prop where
  frame : CheckRank.Frame Γ κ L
  pair : Order.pairLaw n ∈ Γ
  law : Order.closed n (close (inductionF leastP)) ∈ Γ
  dk : Pf Γ (.mem d κ) 24
  old : Pf Γ (previous d κ L) 0

theorem Stage.map (a : Stage Γ d κ L) (i : Force.extend f Γ Δ) :
    Stage Δ (f d) (f κ) (f L) := by
  have t := carry i a.old
  rw [renPrevious] at t
  exact ⟨a.frame.map i,Graph.carryPair i a.pair,closedMap i a.law,carry i a.dk,t⟩

theorem Stage.child (a : Stage Γ d κ L) (jd : Pf Γ (.mem j d) 24)
    (ck : Pf Γ (checkAt u j) 512) :
    Hit Γ (found u κ) (2^100+108) := by
  have k := trans (ordOfReg a.frame.reg) a.dk jd
  have l := (Hit.mk a.old (small (previousDepth ..))).atSlot j
  rw [rename,renClaim] at l
  have p := (((l.ap jd).ap k).atSlot u)
  rw [rename,renCheck] at p
  have m : Pf Γ (.mem u L) 513 := (p.ap ck).pf
  have i := Force.addContext Γ (HF.Formula.mem u L)
  have r := least (a.frame.map i) u (closedMap i a.law) (get List.mem_cons_self)
  have size := foundDepth u κ
  refine ⟨(m.cut r.pf).enlarge ?_ (by decide),small size⟩
  simp only [price,depth,K,id_eq]
  omega

structure Band (Γ : List (HF.Formula n)) (d κ L R C A h s k U : Fin n) : Prop where
  step : Stage Γ d κ L
  table : Table Γ R C A d κ
  lev : Pf Γ (level d U) 24
  rule : Hit Γ (Search.Reflection.Operation.Forward.Joint.Live.clause R U κ h) 24
  hk : Pf Γ (.mem h κ) 24
  sk : Pf Γ (.mem s κ) 24
  kk : Pf Γ (.mem k κ) 24
  hs : Pf Γ (.mem h s) 24
  up : Pf Γ (.mem s k) 24

theorem Band.map (a : Band Γ d κ L R C A h s k U) (i : Force.extend f Γ Δ) :
    Band Δ (f d) (f κ) (f L) (f R) (f C) (f A) (f h) (f s) (f k) (f U) := by
  have m := carry i a.lev
  rw [renLevel] at m
  exact ⟨a.step.map i,a.table.map i,m,a.rule.map i,carry i a.hk,carry i a.sk,
    carry i a.kk,carry i a.hs,carry i a.up⟩

theorem Band.atBound (a : Band Γ d κ L R C A h s k U) (jd : Pf Γ (.mem j d) 24)
    (ck : Pf Γ (checkAt u j) 512) (bk : Pf Γ (.mem b κ) 24)
    (mi : Pf Γ (minimal u b) 24) : Pf Γ (.mem b h) (2^100+36) := by
  have q := a.step
  have r := a.table.enter q.frame q.pair q.dk jd ck bk mi
  have jU := (((q.frame.below q.dk).unif.values a.lev).left.atSlot j).ap jd
  exact (((((a.rule.atSlot j).atSlot b).ap jU.pf).ap bk).ap r).pf

private theorem Band.useTag (a : Band Γ d κ L R C A h s k U) (jd : Pf Γ (.mem j d) 24)
    (ck : Pf Γ (checkAt u j) 512) (bk : Pf Γ (.mem b κ) 24)
    (mi : Pf Γ (minimal u b) 24) (tag : Pf Γ (Graph.tag u z) 24) :
    Pf Γ (inLevelF z k) (2^100+1710) := by
  let B := HF.Formula.mem b h
  let M := Order.Compose.bounded u b
  have q := a.atBound jd ck bk mi
  have m : Pf Γ M 48 := (Hit.mk mi (small (minDepth ..))).left.pf
  have i : Force.extend id Γ (M :: B :: Γ) := Atoms.EqLogic.keep fun _ r => .tail _ (.tail _ r)
  have r := a.map i
  have c := r.step.frame
  have y : Pf (M :: B :: Γ) (inLevelF z k) (2^100+1704) :=
    (CheckRank.tagAt (b:=b) (y:=u) (t:=z) (c.below r.hk) (c.below r.sk) (c.below r.kk)
      (get (.tail _ List.mem_cons_self)) r.hs r.up (get List.mem_cons_self)
      (extra M (extra B tag))).2
  have l := dep_in z k
  have w := boundedDepth u b
  apply (q.cut ((extra B m).cut y)).enlarge _ (by decide)
  simp only [price,K,depth,M]
  omega

theorem Band.tag (a : Band Γ d κ L R C A h s k U) (jd : Pf Γ (.mem j d) 24)
    (ck : Pf Γ (checkAt u j) 512) (tag : Pf Γ (Graph.tag u z) 24) :
    Pf Γ (inLevelF z k) (2^100+1758) := by
  let P := andF (.mem 0 κ.succ) (minimal u.succ 0)
  have i := added P Γ
  have r := a.step.child jd ck
  have m := carry i ck
  rw [renCheck] at m
  have y := (a.map i).useTag (j:=j.succ) (z:=z.succ) (b:=0)
    (carry i jd) m r.opened.left.pf r.opened.right.pf (carry i tag)
  refine r.elim (e:=2^100+1710) ?_ (small (dep_in ..))
  rw [renIn]
  exact done y

theorem Band.member (a : Band Γ d κ L R C A h s k U) (good : Pf Γ (Graph.good g) 24)
    (row : Pf Γ (entry g d t) 24) (mem : Pf Γ (.mem z t) 0) :
    Pf Γ (inLevelF z k) (2^100+1854) := by
  let P := andF (.mem 0 d.succ) (Graph.value g.succ 0 z.succ)
  let Q := andF (entry g.succ.succ 1 0) (Graph.tag 0 z.succ.succ)
  have i := added P Γ
  have o := added Q (P :: Γ.map (rename Fin.succ))
  have h := comp i o
  have t' := Graph.justify (pad good (by decide)) (pad row (by decide)) (pad mem (by decide))
  have smallR : depth (Graph.reason g d z) ≤ 430 := of_decide_eq_true rfl
  have l := Hit.mk t' smallR
  have r := l.opened.right
  have y := r.opened
  have ck := Graph.childCheck (b:=1) (u:=0) (g:=g.succ.succ) (carry h good) y.left.pf
  have w := (a.map h).tag (j:=1) (z:=z.succ.succ) (carry o l.opened.left.pf) ck y.right.pf
  refine l.elim (e:=2^100+1806) ?_ (small (dep_in ..))
  rw [renIn]
  refine r.elim (e:=2^100+1758) ?_
  rw [renIn]
  exact done w

theorem Band.low (a : Band Γ d κ L R C A h s k U) (ck : Pf Γ (checkAt t d) 0) :
    Pf Γ (.mem t L) (2^100+2036) := by
  let P := andF (Graph.good 0) (entry 0 d.succ t.succ)
  let Q := HF.Formula.mem 0 t.succ.succ
  have i := added P Γ
  have o := added Q (P :: Γ.map (rename Fin.succ))
  have m := Hit.mk ck (small (checkDepth ..))
  rw [Graph.checkEq] at m
  have r := (a.map (comp i o)).member (t:=t.succ.succ) (g:=1) (z:=0)
    (carry o m.opened.left.pf) (carry o m.opened.right.pf) (get List.mem_cons_self)
  have b : Pf (P :: Γ.map (rename Fin.succ)) (Order.Compose.bounded t.succ k.succ)
      (2^100+1860) := (done r).imp.all (small (boundedDepth ..))
  have y := (a.map i).step.frame.into (carry i a.kk) b
  refine m.elim (p:=.mem t L) (e:=2^100+1988) ?_ (of_decide_eq_true rfl)
  rw [rename]
  exact (done y).raise (by decide)

end Q5Bounds.Frontend.SetProof.Hierarchy.FirstHead.CheckLow
end
