import Q5Bounds.Q5.Lower.Frontend.CodeJointLowRows
import Q5Bounds.Q5.Lower.Frontend.CodeJointActivity
import Q5Bounds.Q5.Lower.Frontend.CodeOrderDecode

/-! # Restricting the condition preserves every comparison to a low label

Unpack the stored order graph with pair injectivity. The original
history serves for the projected comparison, and the diagonal needed
to write the order graph comes from the validity of the label.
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
open Force (Site)
open GraphKit.Orders (carrierF)
open private Order.spec from Q5Bounds.Q5.Lower.Frontend.CodeSetOrderRead
variable {L M : Fin n} {w : Site n}

namespace Cut

private theorem decode (e : EqEnv Γ)
    (h : Pf Γ (VonNeumannArithmetic.ordered q s z) 24)
    (a : Pf Γ (VonNeumannArithmetic.ordered x y z) 24)
    (r : Pf Γ (relationF b x y) 48) : Pf Γ (relationF b q s) 5174 := by
  let P := VonNeumannArithmetic.ordered q s z
  let Q := VonNeumannArithmetic.ordered x y z
  have k := ((e.push P).push Q).decode (w:=z) (x:=q) (y:=s) (u:=x) (v:=y) b
    (.tail _ List.mem_cons_self) List.mem_cons_self
  exact ap ((k.inlineProof (Order.extra P a)).inlineProof h) r

private theorem readEdge (e : EqEnv Γ) (o : Frame Γ b w.carrier w.order)
    (h : Pf Γ (Force.edge w q s) 512) :
    Pf Γ (relationF b q s) 5318 := by
  let P := andF (VonNeumannArithmetic.ordered q.succ s.succ 0) (.mem 0 w.order.succ)
  let Q := Order.body b.succ 0
  have hit : Hit Γ (ex P) 512 := ⟨h,of_decide_eq_true rfl⟩
  have r : Hit (P :: Γ.map (rename Fin.succ)) (ex (ex Q)) 155 :=
    ⟨ap ((o.openedAt P).fromEdges 0) hit.opened.right.pf,(bodyDepth ..).trans (by decide)⟩
  have f := comp (added (ex Q) (P :: Γ.map (rename Fin.succ))) (added Q _)
  have ord := carry f hit.opened.left.pf
  rw [renameOrdered] at ord
  have l := r.opened.opened
  have u := decode ((e.next P).map f) (b:=b.succ.succ.succ)
    ord l.left.pf l.right.left.pf
  refine hit.elim (e:=5270) ?_ (small (dep_relation ..))
  rw [renameRelation]
  refine r.elim (e:=5222) ?_
  rw [renameRelation]
  refine r.opened.elim (e:=5174) ?_
  rw [renameRelation]
  exact done u

private theorem restrictRelation (a : Cut Γ q c L r) (hi : Decide.CheckRank.Frame Γ b M)
    (lt : Pf Γ (.mem c b) 24) (sm : Pf Γ (.mem s L) 512) (h : Pf Γ (relationF b q s) 5318) :
    Pf Γ (relationF b r s) (2^132+108) := by
  let P := Order.record 0 b.succ q.succ s.succ
  let Q := stepF 0 b.succ q.succ s.succ
  have f := added P Γ
  have j := Force.addContext (P :: Γ.map (rename Fin.succ)) Q
  have z : Hit Γ (ex P) 5318 := ⟨h,small (dep_relation b q s)⟩
  have k := (a.map (comp f j)).restrictStep (hi.map (comp f j)) (carry (comp f j) lt)
    (s:=s.succ) (carry (comp f j) sm) (g:=0) (get List.mem_cons_self)
  have u : Goal (P :: Γ.map (rename Fin.succ)) (Order.record 0 b.succ r.succ s.succ)
      (2^132+48) := (done z.opened.left.pf).leftRight (done (k.inlineProof z.opened.right.pf))
  have b₀ := histDepth 0 b.succ
  have b₁ := dep_step 0 b.succ r.succ s.succ
  have out := Order.introduce (u (by rw [Order.record,depth_and]; omega))
  refine z.elim (e:=2^132+60) ?_ (small (dep_relation ..))
  rw [renameRelation]
  exact done out

theorem compare (a : Cut Γ q c L r) (hi : Decide.CheckRank.Frame Γ b M)
    (lt : Pf Γ (.mem c b) 24) (o : Frame Γ b w.carrier w.order)
    (pair : pairLaw n ∈ Γ) : Activity.Compare Γ w L q r := by
  intro m Δ f j s v sm h
  have o' : Frame Δ (f b) (w.map f).carrier (w.map f).order := o.map j
  have low := a.map j
  have k := readEdge (w:=w.map f) low.low.ground.equality o' h
  have l := low.restrictRelation (hi.map j) (carry j lt) sm k
  have t : depth carrierF ≤ 420 := (dep_relation 1 0 0).trans (by decide)
  have diag := (Order.spec o'.carrier s t).1
  rw [renameCarrier] at diag
  exact pad (o'.write (j _ pair) l (pad (ap diag v) (by decide))) (by decide)

end Cut
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.LowTag
end
