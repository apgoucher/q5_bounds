import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionImage
import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseRight
import Q5Bounds.Q5.Lower.Frontend.ForcingSignedTags

/-! # An old name in the final domain is a name at the cut

Use the intersection of the final name domain with the ground level
as a single clean family. Each tag condition in the family lies in
that level and is therefore its own cut. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open GraphKit.Orders (regularF cutF carrierF)
open Order.Compose (done Hit Goal ordOfReg meet)
open Force (Pf T Site named get pad ap carry comp carryValid carryEdge tr edge)
open Decide
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
open Prepared.Bearing.HeadSite.PinBuild (CutData)
open Greatest.Permutation.Diagonal (down components)
open private Line.rename_and Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Prepared.Bearing.HeadSite.Five.fixedLow
  from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseRight
open private Union.opening from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionStageCutoff
open private NameChild.clean NameChild.family NameChild.carrier NameChild.certified
    NameChild.renFamily NameChild.renCarrier NameChild.atName
  from Q5Bounds.Q5.Lower.Frontend.CodeNameChild

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {w : Site n} {W a L b M C S N x y z c p : Fin n}

namespace Early

private theorem tag (data : FamilySite.Data Γ w W a L b M)
    (src : Pf Γ (Order.describes carrierF C a) 0)
    (lo : Pf Γ (.mem p L) (2^110)) (valid : Pf Γ (.mem p w.carrier) (2^110)) :
    Pf Γ (.mem p C) (2^112) := by
  have k : CutData Γ C w.carrier a b := ⟨data.low.ground,
    pad data.low.reg (by decide),pad data.high.reg (by decide),pad data.rise (by decide),
    pad src (by decide),pad data.carrier (by decide)⟩
  let P := cutF p a p
  let Q := HF.Formula.mem p w.carrier
  have i : Force.extend id Γ (P :: Q :: Γ) :=
    Atoms.EqLogic.keep fun _ h => .tail _ (.tail _ h)
  have h : Pf (P :: Q :: Γ) (.mem p C) (2^100+2311) :=
    (k.map i).point (p:=p) (a:=p) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have cut : Pf Γ P (2^110+2^101) := by
    let q := HF.Formula.mem p L
    have j := Force.addContext Γ q
    have t := data.low.map j
    have low : Pf (q :: Γ) (.mem p L) 0 := get List.mem_cons_self
    have r := Prepared.Bearing.HeadSite.Five.fixedLow t.ground
      (pad (ordOfReg t.reg) (by decide))
      (pad (Order.Compose.inOfMem t.lev low) (by decide))
    exact r.inlineProof lo
  exact pad ((h.inlineProof (Order.extra Q cut)).inlineProof valid) (by decide)

private theorem descend (data : CheckRank.Frame Γ a L)
    (lo : Pf Γ (.mem x L) 512) (e : Pf Γ (entry x y c) 0) :
    Pf Γ (.mem y L) (2^106) ∧ Pf Γ (.mem c L) (2^106) := by
  have h := Hit.mk e (Order.Compose.small (Graph.entDepth ..))
  have i := Union.opening h
  have l := down (data.map i) (carry i lo) h.opened.right.pf
  have r := components (data.map i) l h.opened.left.pf
  exact ⟨pad (h.elim (p:=.mem y L) (done r.1) (of_decide_eq_true rfl)) (by decide),
    pad (h.elim (p:=.mem c L) (done r.2) (of_decide_eq_true rfl)) (by decide)⟩

private theorem label (data : FamilySite.Data Γ w W a L b M)
    (src : Pf Γ (Order.describes carrierF C a) 0)
    (lo : Pf Γ (.mem c L) (2^106)) (ok : Pf Γ (Live.label w.carrier c) (2^103)) :
    Pf Γ (Live.label C c) (2^112+6) := by
  let P := doubleton 0 0 c.succ
  have i := Order.added P Γ
  have k := data.map i
  have h : Pf (P :: Γ.map (rename Fin.succ)) P 48 := get List.mem_cons_self
  have v : Pf (P :: Γ.map (rename Fin.succ)) (.mem 0 w.carrier.succ) (2^103+3) :=
    ap (Order.extra P (ok.fresh.enlarge (of_decide_eq_true rfl) le_rfl))
      (get (d:=0) List.mem_cons_self)
  have m := down k.low (carry i lo) (k.low.ground.equality.leftMem h)
  have u := carry i src
  rw [Order.describes,Line.rename_comp,SetArithmetic.two_map] at u
  have t := tag k u (pad m (by decide)) (pad v (by decide))
  exact t.impI.allI.enlarge (of_decide_eq_true rfl) (by decide)

private theorem atMeet (law : Pf Γ (meet L w.names N) 0) (y : Fin n) :
    Hit Γ (Order.Compose.iffF (.mem y N) (andF (.mem y L) (.mem y w.names))) 2 := by
  have h := Hit.mk law (show depth (meet L w.names N) ≤ 430 from of_decide_eq_true rfl)
  exact h.atSlot y

private theorem oldEntry (data : FamilySite.Data Γ w W a L b M)
    (src : Pf Γ (Order.describes carrierF C a) 0)
    (law : Pf Γ (meet L w.names N) 0) (m : Pf Γ (.mem x N) 0)
    (e : Pf Γ (entry x y c) 0) : Pf Γ (Family.entryClauses C N y c) (2^113) := by
  have h := (atMeet (w:=w) law x).left.ap m
  obtain ⟨hy,hc⟩ := descend data.low (pad h.left.pf (by decide)) e
  have l := Live.oldRow (x:=x) (y:=y) (c:=c) data (pad h.right.pf (by decide)) e
  have u := Hit.mk l (show depth (Family.entryClauses w.carrier w.names y c) ≤ 430 from of_decide_eq_true rfl)
  have l' := label (c:=c) data src hc (pad u.right.pf (by decide))
  have r := (atMeet (w:=w) law y).right
  have v := ap r.pf (((done hy).leftRight (done u.left.pf)) r.assume.size)
  exact pad (v.andI l' (of_decide_eq_true rfl)) (by decide)

private theorem cleanAt (data : FamilySite.Data Γ w W a L b M)
    (src : Pf Γ (Order.describes carrierF C a) 0)
    (law : Pf Γ (meet L w.names N) 0) :
    Pf Γ (NameChild.clean C N) (2^113+16) := by
  let P := HF.Formula.mem 0 N.succ
  let Δ := P :: Γ.map (rename Fin.succ)
  let Θ := Δ.map (rename Fin.succ)
  let Ξ := entry (2 : Fin (n+3)) 1 0 :: Θ.map (rename Fin.succ)
  have i := Order.added P Γ
  have j : Force.extend Fin.succ Δ Θ := fun _ h => List.mem_map_of_mem h
  have k : Force.extend Fin.succ Θ Ξ := fun _ h => .tail _ (List.mem_map_of_mem h)
  have f := comp i (comp j k)
  have m : Pf Ξ (.mem 2 N.succ.succ.succ) 0 :=
    carry (comp j k) (get (u:=P) List.mem_cons_self)
  have u := carry f src
  rw [Order.describes,Line.rename_comp,SetArithmetic.two_map] at u
  have p := oldEntry (N:=N.succ.succ.succ) (x:=2) (y:=1) (c:=0)
    (data.map f) u (carry f law) m (get List.mem_cons_self)
  have goal : Goal Γ (NameChild.clean C N) (2^113+16) :=
    (done p).imp.all.all.imp.all
  exact goal (of_decide_eq_true rfl)

private theorem withFamily (data : FamilySite.Data Γ w W a L b M)
    (src : Pf Γ (Order.describes carrierF C a) 0)
    (sn : Pf Γ (rename (two S a) GraphKit.NameTests.nameSet) 0)
    (law : Pf Γ (meet L w.names N) 0) (l : Inside Γ w L x 0) :
    Pf Γ (.mem x S) (2^114) := by
  have h := (NameChild.atName sn x).right
  have mem := (atMeet (w:=w) law x).right
  have inN := ap mem.pf (((done l.low).leftRight (done l.live)) mem.assume.size)
  have cl := cleanAt data src law
  have fam : Goal Γ (NameChild.family x C) (2^113+52) := by
    refine Goal.witness (P:=andF (.mem x.succ 0) (NameChild.clean C.succ 0)) N ?_
    rw [Line.rename_and]
    exact (done inN).leftRight (done cl)
  have witness : Goal Γ (NameChild.certified x a) (2^113+88) := by
    refine Goal.witness (P:=andF (NameChild.carrier 0 a.succ) (NameChild.family x.succ 0))
      C ?_
    rw [Line.rename_and,NameChild.renCarrier,NameChild.renFamily]
    exact (done src).leftRight fam
  have yes := ((done (Order.Compose.inOfMem data.low.lev l.low)).leftRight witness) h.assume.size
  exact pad (ap h.pf yes) (by decide)

theorem restrictName (data : FamilySite.Data Γ w W a L b M)
    (src : Pf Γ (Order.describes carrierF C a) 0)
    (sn : Pf Γ (rename (two S a) GraphKit.NameTests.nameSet) 0)
    (l : Inside Γ w L x d) : Pf Γ (.mem x S) (d+d+2^115) := by
  let P := HF.Formula.mem x L
  let Q := named w x
  let Ξ := Q :: P :: Γ
  have i : Force.extend id Γ Ξ :=
    Atoms.EqLogic.keep fun _ h => .tail _ (.tail _ h)
  have m := (data.low.ground.map i).intersect L w.names
  have j := Union.opening m
  have k := comp i j
  have c := carry k src
  rw [Order.describes,Line.rename_comp,SetArithmetic.two_map] at c
  have nms := carry k sn
  rw [Line.rename_comp,SetArithmetic.two_map] at nms
  have old : Inside Ξ w L x 0 :=
    ⟨get (.tail _ List.mem_cons_self),get List.mem_cons_self⟩
  have z := withFamily (N:=0) (data.map k) c nms m.opened.pf (old.map j)
  have r := m.elim (p:=.mem x S) (done z) (of_decide_eq_true rfl)
  exact pad ((r.inlineProof (Order.extra P l.live)).inlineProof l.low) (by omega)

end Early

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
end
