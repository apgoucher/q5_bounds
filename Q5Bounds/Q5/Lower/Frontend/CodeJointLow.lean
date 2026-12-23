import Q5Bounds.Q5.Lower.Frontend.CodeJointLowStep

/-! # Project a valid full condition to any smaller regular level

The order and the carrier are read from the actual order frame.
Use one history of q at height b to verify both q ≤ r and r ≤ r.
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

private def projected (q r b L : Fin n) :=
  andF (.mem r L) (andF (relationF b q r) (relationF b r r))

private theorem projectedSize (q r b L : Fin n) : depth (projected q r b L) ≤ 430 := by
  have u := dep_relation b q r
  have v := dep_relation b r r
  simp only [projected,depth_and,depth]
  omega

private theorem relation (l : Pf Γ (Order.history g b) 24)
    (h : Pf Γ (stepF g b q r) (2^105+86)) :
    Pf Γ (relationF b q r) (2^105+122) := by
  have u : Goal Γ (Order.record g b q r) (2^105+110) :=
    ((done l).leftRight (done h)).raise (by decide)
  have b₀ := histDepth g b
  have b₁ := dep_step g b q r
  exact Order.introduce (u (by rw [Order.record,depth_and]; omega))

namespace Cut

private theorem fromSteps (a : Cut Γ q c L r) (hi : Decide.CheckRank.Frame Γ b M)
    (lt : Pf Γ (.mem c b) 24) (l : Pf Γ (Order.history g b) 24)
    (h : Pf Γ (stepF g b q q) 0) : Pf Γ (projected q r b L) (2^106) := by
  obtain ⟨qr,rr⟩ := a.both hi lt h
  have x := relation l qr
  have y := relation l rr
  have low := a.inside (unpack h).right.right.left
  have out : Goal Γ (projected q r b L) (2^106) :=
    ((done low).leftRight ((done x).leftRight (done y))).raise (by decide)
  exact out (projectedSize ..)

private theorem ofDiagonal (a : Cut Γ q c L r) (hi : Decide.CheckRank.Frame Γ b M)
    (lt : Pf Γ (.mem c b) 24) (h : Pf Γ (relationF b q q) 513) :
    Hit Γ (projected q r b L) (2^106+72) := by
  let P := Order.record 0 b.succ q.succ q.succ
  let Q := stepF 0 b.succ q.succ q.succ
  have f := added P Γ
  have j := Force.addContext (P :: Γ.map (rename Fin.succ)) Q
  have z : Hit Γ (ex P) 513 := ⟨h,small (dep_relation b q q)⟩
  have k := (a.map (comp f j)).fromSteps (hi.map (comp f j)) (carry (comp f j) lt)
    (g:=0) (Order.extra Q z.opened.left.pf) (get List.mem_cons_self)
  have w := k.inlineProof z.opened.right.pf
  have size := projectedSize q r b L
  refine ⟨z.elim (e:=24+2^106) ?_ size,size⟩
  simp only [projected,Line.rename_and,renameRelation,rename]
  exact done w

theorem projects (a : Cut Γ q c L r) (hi : Decide.CheckRank.Frame Γ b M)
    (lt : Pf Γ (.mem c b) 24) (o : Frame Γ b w.carrier w.order) (pair : pairLaw n ∈ Γ)
    (v : Pf Γ (Force.valid w q) 512) :
    Pf Γ (.mem r L) (2^108) ∧ Pf Γ (Force.valid w r) (2^108) ∧
    Pf Γ (Force.edge w q r) (2^108) := by
  have s : depth carrierF ≤ 420 := (dep_relation 1 0 0).trans (by decide)
  have x := (Order.spec o.carrier q s).1
  have y := (Order.spec o.carrier r s).2
  rw [renameCarrier] at x y
  have z := a.ofDiagonal hi lt (ap x v)
  have u := z.right
  exact ⟨pad z.left.pf (by decide),pad (ap y u.right.pf) (by decide),
    pad (o.write pair u.left.pf u.right.pf) (by decide)⟩

end Cut

/-- Open the projected condition while keeping the actual cut receipt.
The validity proof is inlined so the continuation can use it at 512. -/
theorem withProjection (a : Decide.CheckRank.Frame Γ c L) (hi : Decide.CheckRank.Frame Γ b M)
    (lt : Pf Γ (.mem c b) 24) (o : Frame Γ b w.carrier w.order) (pair : pairLaw n ∈ Γ)
    (j : closed n law ∈ Γ) (v : Pf Γ (Force.valid w q) 512)
    {X : HF.Formula n} (x : depth X ≤ 430)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ r, Cut Δ (f q) (f c) (f L) r → Pf Δ (.mem r (f L)) (2^108) →
      Pf Δ (Force.valid (w.map f) r) 512 → Pf Δ (Force.edge (w.map f) (f q) r) (2^239) →
      Pf Δ (rename f X) d) :
    Pf Γ X (2^108+d+48) := by
  let P := cutF q.succ c.succ 0
  let B := Force.valid (w.map Fin.succ) 0
  have u := makeCut a q
  have i := added P Γ
  have k := Force.addContext (P :: Γ.map (rename Fin.succ)) B
  have l := carry i (proveAll a.ground j)
  rw [rename,renClaim] at l
  have z : Cut (P :: Γ.map (rename Fin.succ)) q.succ c.succ L.succ 0 :=
    ⟨a.map i,u.opened.pad (by decide),l⟩
  obtain ⟨inL,valid,edge⟩ := z.projects (w:=w.map Fin.succ) (hi.map i)
    (carry i lt) (o.map i) (i _ pair) (Force.carryValid i v)
  have g := go (f:=Fin.succ) (comp i k) 0 (z.map k) (Order.extra _ inL)
    (get List.mem_cons_self) (pad (Order.extra _ edge) (by decide))
  exact pad (u.elim (e:=2^108+d) (done (g.inlineProof valid)) x) (by omega)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.LowTag
end
