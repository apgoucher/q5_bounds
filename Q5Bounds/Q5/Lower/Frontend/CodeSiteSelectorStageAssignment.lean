import Q5Bounds.Q5.Lower.Frontend.CodeSiteSelectorStageSetup
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionPreorder
import Q5Bounds.Q5.Lower.Frontend.CodePermutationCarrier

/-! # Compress the assignment witnessing a hit

The successful condition h may lie above the rank bound on the
selector. If h refines a head u with an unconditional assignment,
its cut r refines the cut of u. The new head still contains that
literal assignment, including its original empty guard. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Transversal
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (inLevelF)
open Order.Compose (Hit Goal done level raw depthRaw small inOfMem renHas)
open Force (Pf Site get ap pad carry comp edge carryEdge carryValid)
open Decide
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private LowTag.Cut.fromHas from Q5Bounds.Q5.Lower.Frontend.CodeJointLowRows
open private Union.single from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionFilterRead
open Measure.Pinned (targetSite)
open Source.Forcing.Realize.Selector (hitF possibleF)
open Q5Bounds.Choice.SetForcing.Term (hasF)
open Atoms.EqLogic (memAt)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {B U W M δ K σ c J S : Fin n} {f : Fin n → Fin m} {w : Site n}
    {h u v r i y z X : Fin n} {α : Fin 19 → Fin n}

def assigned (w : Site n) (σ h i y : Fin n) :=
  ex (andF (.mem 0 w.carrier.succ) (andF (entry w.order.succ h.succ 0)
    (ex (andF (empty 0) (hasF 1 σ.succ.succ i.succ.succ y.succ.succ 0)))))

theorem assignedSize (w : Site n) (σ h i y : Fin n) : depth (assigned w σ h i y) ≤ 96 :=
  of_decide_eq_true rfl

theorem assignedMap (f : Fin n → Fin m) :
    rename f (assigned w σ h i y) = assigned (w.map f) (f σ) (f h) (f i) (f y) := rfl

theorem assignedIntro (vu : Pf Γ (Force.valid w u) 512) (hu : Pf Γ (edge w h u) d)
    (emptyZ : Pf Γ (empty z) 512) (row : Pf Γ (hasF u σ i y z) d) :
    Pf Γ (assigned w σ h i y) (max d 512 + 96) := by
  have b : Goal Γ (assigned w σ h i y) (max d 512 + 96) := by
    unfold assigned
    refine Goal.witness (d:=max d 512 + 84) u ?_
    rw [Line.rename_and,Line.rename_and,Line.rename_ex]
    refine Goal.raise (d:=max 512 (max d (max 512 d + 36) + 24) + 24) ?_ (by omega)
    refine (done vu).leftRight ((done hu).leftRight ?_)
    exact Goal.witness (d:=max 512 d + 24) z ((done emptyZ).leftRight (done row))
  exact b (small (assignedSize ..))

theorem Window.coordinateLow (a : Window Γ α B δ K σ c J S) :
    Pf Γ (inLevelF σ c) (2^102) := by
  have j : Pf Γ (.mem σ J) (2^100+33) :=
    ap (a.stage.low.values.left.atSlot σ).pf a.upper
  exact pad (inOfMem a.stage.low.lev j) (by decide)

theorem Window.retain (a : Window Γ α B δ K σ c J S)
    (cut : LowTag.Cut Γ u c J v) (vu : Pf Γ (Force.valid (targetSite α) u) 512)
    (src : Pf Γ (hasF u σ i y z) 512) :
    Pf Γ (hasF v σ i y z) (2^126) := by
  let P := Force.valid (targetSite α) u
  have k := Force.addContext Γ P
  have b := Greatest.Permutation.Carrier.rawOfValid (a.stage.order.map k)
    (x:=u) (get List.mem_cons_self)
  let Q := Order.Compose.raw u
  let R := hasF u σ i y z
  let Θ := R :: Q :: Γ
  have t : Force.extend id Γ Θ := Atoms.EqLogic.keep fun _ h => .tail _ (.tail _ h)
  have l : Hit Θ Q 72 := ⟨get (.tail _ List.mem_cons_self),small (depthRaw ..)⟩
  have r : Hit Θ R 24 := ⟨get List.mem_cons_self,of_decide_eq_true rfl⟩
  have e := LowTag.Cut.fromHas (j:=i) (y:=y) (a:=z) (cut.map t) l (a.map t).coordinateLow r
  exact pad ((e.inlineProof (Order.extra Q src)).inlineProof (b.inlineProof vu)) (by decide)

private theorem compressOne (a : Window Γ α B δ K σ c J S)
    (hi : CheckRank.Frame Γ (α 11) M) (o : Force.Preorder Γ (targetSite α))
    (cut : LowTag.Cut Γ h c J r) (vh : Pf Γ (Force.valid (targetSite α) h) 512)
    (vu : Pf Γ (Force.valid (targetSite α) u) 512) (hu : Pf Γ (edge (targetSite α) h u) 512)
    (emptyZ : Pf Γ (empty z) 512) (src : Pf Γ (hasF u σ i y z) 512) :
    Pf Γ (assigned (targetSite α) σ r i y) (2^241) := by
  have s := a.stage
  refine pad (LowTag.withProjection (d:=2^240+2^111) (X:=assigned (targetSite α) σ r i y)
    (w:=targetSite α) s.low hi s.below s.order s.pair s.law vu (small (assignedSize ..)) ?_)
    (by decide)
  intro m Δ f e v cutU low vv uv
  have b := a.map e
  let w := targetSite (f ∘ α)
  have source : Pf Δ (hasF (f u) (f σ) (f i) (f y) (f z)) 512 := carry e src
  have saved := b.retain cutU (carryValid e vu) source
  have hv : Pf Δ (edge w (f h) v) (2^239+1) :=
    ap (ap (ap (ap (ap ((o.map e).trans v (f u) (f h)) vv)
      (carryValid e vu)) (carryValid e vh)) (carryEdge e hu)) uv
  have rel : Activity.Compare Δ w (f J) (f h) (f r) :=
    (cut.map e).compare (w:=w) (hi.map e) b.stage.below b.stage.order b.stage.pair
  let P := edge w (f h) v
  let Q := HF.Formula.mem v (f J)
  let Θ := P :: Q :: Δ
  have t : Force.extend id Δ Θ := Atoms.EqLogic.keep fun _ h => .tail _ (.tail _ h)
  have rv := rel t v (carryValid t vv) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have link : Pf Δ (edge w (f r) v) (2^240+2^110) :=
    pad ((rv.inlineProof (Order.extra Q hv)).inlineProof low) (by decide)
  rw [assignedMap]
  exact pad (assignedIntro (w:=w) (σ:=f σ) (y:=f y) (i:=f i) (z:=f z)
    vv link (carry e emptyZ) (pad saved (by decide))) (by decide)

theorem Window.compressAssignment (a : Window Γ α B δ K σ c J S)
    (hi : CheckRank.Frame Γ (α 11) M) (o : Force.Preorder Γ (targetSite α))
    (cut : LowTag.Cut Γ h c J r) (vh : Pf Γ (Force.valid (targetSite α) h) 512)
    (post : Pf Γ (assigned (targetSite α) σ h i y) 512) :
    Pf Γ (assigned (targetSite α) σ r i y) (2^242) := by
  have t := Hit.mk post (small (assignedSize ..))
  unfold assigned at t
  refine pad (Union.single (Q:=assigned (targetSite α) σ r i y) (d:=2^241+96) t
    (Order.room (small (assignedSize ..))) ?_) (by decide)
  intro Θ e1 u sz
  refine pad (Union.single (d:=2^241) u.right.right sz ?_) (by decide)
  intro Ξ e2 v _
  have e := comp e1 e2
  simp only [assignedMap]
  exact compressOne (h:=h.succ.succ) (r:=r.succ.succ) (u:=1) (z:=0)
    (i:=i.succ.succ) (y:=y.succ.succ) (a.map e) (hi.map e) (o.map e)
    (cut.map e) (carryValid e vh) (pad (carry e2 u.left.pf) (by decide))
    (pad (carry e2 u.right.left.pf) (by decide)) (pad v.left.pf (by decide))
    (pad v.right.pf (by decide))

theorem hitParts (h : Hit Γ (hitF w.carrier w.order σ u i y X) 72) :
    Pf Γ (memAt w u y X) 96 ∧ Pf Γ (assigned w σ u i y) 96 :=
  ⟨h.left.pf,h.right.pf⟩

theorem Window.compressHit (a : Window Γ α B δ K σ c J S)
    (hi : CheckRank.Frame Γ (α 11) M) (o : Force.Preorder Γ (targetSite α))
    (cut : LowTag.Cut Γ h c J r) (vh : Pf Γ (Force.valid (targetSite α) h) 512)
    (post : Pf Γ (assigned (targetSite α) σ h i y) 512)
    (mem : Pf Γ (memAt (targetSite α) r y X) (2^245)) :
    Pf Γ (hitF (α 14) (α 15) σ r i y X) (2^245+24) := by
  have p := a.compressAssignment hi o cut vh post
  have t : Goal Γ (hitF (α 14) (α 15) σ r i y X) (2^245+24) :=
    (done mem).leftRight (done p)
  have bound : depth (memAt (targetSite α) r y X) ≤ 86 :=
    Atoms.Mem.memDepth (targetSite α) r y X
  have s := assignedSize (targetSite α) σ r i y
  apply t
  change depth (andF (memAt (targetSite α) r y X) (assigned (targetSite α) σ r i y)) ≤ 430
  rw [depth_and]
  omega

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Transversal
end
