import Q5Bounds.Q5.Lower.Frontend.ForcingSignedLookup
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionListedNames

/-! # A definition of the listing absolute between closed boxes

The third variable is the empty condition. The forward implication
bounds any listed pair by the listing. The converse bounds the pair
by the two coordinates and closure under ordered pairing. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two)
open GraphKit (depth)
open Order.Compose (done Hit Goal ordOfReg memOfIn inOfMem)
open Force (Pf T named get pad ap carry comp)
open Decide
open Measure.Pinned (targetSite validAt)
open Prepared.Bearing.HeadSite (expanded)
open private Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {W L M S x y z : Fin n}

namespace Cross.Listed
open SetArithmetic (three)
open Q5Bounds.Choice.Relativize (rel)
open Measure.Pinned.Signed (Reading)
open Measure.Pinned.Signed.Absolute (Box ordRead)
open private Measure.Pinned.Signed.Absolute.convertAt Measure.Pinned.Signed.Absolute.relBody
  from Q5Bounds.Q5.Lower.Frontend.ForcingSignedLookup
open Order.Compose (iffF)
open private Union.opening from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionStageCutoff

variable {B N U t : Fin n}

def labels (N z t : Fin n) :=
  ex (andF (.mem 0 N.succ) (VonNeumannArithmetic.ordered 0 z.succ t.succ))
def describes (U N z : Fin n) :=
  HF.Formula.all (iffF (.mem 0 U.succ) (labels N.succ z.succ 0))
def clause : HF.Formula 3 := describes 0 1 2

private theorem labelsRead (b : Box Γ B (14*T)) (mn : Pf Γ (.mem N B) (14*T))
    (mz : Pf Γ (.mem z B) (14*T)) (mt : Pf Γ (.mem t B) (14*T)) :
    Reading Γ (labels N z t) (rel (labels N z t) B id) 96 (15*T) := by
  let M := HF.Formula.mem 0 N.succ
  let P := VonNeumannArithmetic.ordered 0 z.succ t.succ
  let Q := rel P B.succ id
  unfold labels
  rw [Measure.Pinned.Signed.Absolute.relBody]
  refine (Measure.Pinned.Signed.Absolute.convertAt (Γ:=Γ) (A:=andF M P) (B:=andF M Q)
    (h:=14*T+500) B (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_ ?_).grow
    le_rfl (by decide)
  · intro Δ i a
    have k := b.map i
    have m : Pf Δ M 24 := a.left (of_decide_eq_true rfl)
    have o : Pf Δ P 24 := a.right (of_decide_eq_true rfl)
    have v := k.below (x:=N.succ) (y:=0) (carry i mn) (pad m (by decide))
    have r := ordRead (x:=0) (y:=z.succ) (z:=t.succ) (h:=14*T+30) (k.grow (by decide))
      v (pad (carry i mz) (by decide)) (pad (carry i mt) (by decide))
    exact ⟨pad v (by decide),pad (m.andI (ap r.read o) (of_decide_eq_true rfl)) (by decide)⟩
  · intro Δ i v a
    have m : Pf Δ M 24 := a.left (of_decide_eq_true rfl)
    have o : Pf Δ Q 24 := a.right (of_decide_eq_true rfl)
    have r := ordRead (x:=0) (y:=z.succ) (z:=t.succ) (b.map i)
      (pad v (by decide)) (carry i mz) (carry i mt)
    exact pad (m.andI (ap r.write o) (of_decide_eq_true rfl)) (by decide)

private theorem pairHere (b : Box Γ B (13*T)) (mn : Pf Γ (.mem N B) (13*T))
    (mz : Pf Γ (.mem z B) (13*T)) (u : Pf Γ (labels N z t) 0) :
    Pf Γ (.mem t B) (14*T) := by
  have h : Hit Γ (labels N z t) 0 := ⟨u,of_decide_eq_true rfl⟩
  have i := Union.opening h
  have k := b.map i
  have l := k.below (x:=N.succ) (y:=0) (carry i mn) (pad h.opened.left.pf (by decide))
  have p := (k.grow (d:=13*T+30) (by decide)).pair (x:=0) (y:=z.succ) (z:=t.succ)
    l (pad (carry i mz) (by decide)) h.opened.right.pf
  exact pad (h.elim (p:=.mem t B) (done p) (of_decide_eq_true rfl)) (by decide)

private def viewed (B U N z : Fin n) :=
  HF.Formula.all (.imp (.mem 0 B.succ) (iffF (.mem 0 U.succ)
    (rel (labels N.succ z.succ 0) B.succ id)))

private theorem writeAt (b : Box Γ B (13*T)) (mu : Pf Γ (.mem U B) (13*T))
    (mn : Pf Γ (.mem N B) (13*T)) (mz : Pf Γ (.mem z B) (13*T))
    (h : Hit Γ ((HF.Formula.mem t B).imp
      (iffF (.mem t U) (rel (labels N z t) B id))) 2) :
    Goal Γ (iffF (.mem t U) (labels N z t)) (16*T) := by
  let P := HF.Formula.mem t U
  let Q := labels N z t
  have w := b.grow (d:=14*T) (by decide)
  have r (v : HF.Formula n) (m : Pf (v :: Γ) (.mem t B) (14*T)) :=
    labelsRead (N:=N) (z:=z) (t:=t) (w.push v)
      (pad (Order.extra v mn) (by decide)) (pad (Order.extra v mz) (by decide)) m
  have l : Pf (P :: Γ) P 0 := get List.mem_cons_self
  have k := (b.push P).below (x:=U) (y:=t) (Order.extra P mu) (pad l (by decide))
  have p := ap (r P (pad k (by decide))).write (((h.under P).ap k).left.ap l).pf
  have g : Pf (Q :: Γ) Q 0 := get List.mem_cons_self
  have v := pairHere (N:=N) (z:=z) (t:=t) (b.push Q)
    (Order.extra Q mn) (Order.extra Q mz) g
  have q := ((h.under Q).ap v).right.ap (ap (r Q v).read g)
  exact ((done p).imp.leftRight (done q.pf).imp).raise (by decide)

set_option maxHeartbeats 800000 in
theorem absolute (b : Box Γ B (13*T)) (mu : Pf Γ (.mem U B) (13*T))
    (mn : Pf Γ (.mem N B) (13*T)) (mz : Pf Γ (.mem z B) (13*T)) :
    Reading Γ (describes U N z) (rel clause B (three U N z)) 120 (17*T) := by
  let P := describes U N z
  let Q := viewed B U N z
  change Reading Γ P Q 120 (17*T)
  have p0 : depth P ≤ 120 := of_decide_eq_true rfl
  have q0 : depth Q ≤ 120 := (Measure.relDepth clause B (three U N z)).trans (by decide)
  refine ⟨p0,q0,?_,?_⟩
  · let G := HF.Formula.mem 0 B.succ
    have i : Force.extend Fin.succ Γ (G :: (P :: Γ).map (rename Fin.succ)) :=
      fun _ m => .tail _ (.tail _ (List.mem_map_of_mem m))
    have k : Hit (P :: Γ) P 0 := ⟨get List.mem_cons_self,p0.trans (by decide)⟩
    have h := k.fresh.under G
    have r := labelsRead (N:=N.succ) (z:=z.succ) (t:=0)
      ((b.map i).grow (by decide)) (pad (carry i mn) (by decide)) (pad (carry i mz) (by decide))
      (get List.mem_cons_self)
    have l := ap (Order.extra _ r.read) h.left.start.pf
    let R := rel (labels N.succ z.succ 0) B.succ id
    have v := ap (Order.extra R h.right.pf)
      (ap (Order.extra R r.write) (get (d:=0) List.mem_cons_self))
    have out : Goal Γ (P.imp Q) (17*T) :=
      (((done l).imp.leftRight (done v).imp).imp.all.imp).raise (by decide)
    exact out (by rw [depth]; omega)
  · have i : Force.extend Fin.succ Γ ((Q :: Γ).map (rename Fin.succ)) :=
      fun _ m => .tail _ (List.mem_map_of_mem m)
    have k : Hit (Q :: Γ) Q 0 := ⟨get List.mem_cons_self,q0.trans (by decide)⟩
    have r := writeAt (U:=U.succ) (N:=N.succ) (z:=z.succ) (t:=0) (b.map i)
      (carry i mu) (carry i mn) (carry i mz) k.fresh
    have out : Goal Γ (Q.imp P) (17*T) := r.all.imp.raise (by decide)
    exact out (by rw [depth]; omega)

end Cross.Listed
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
end
