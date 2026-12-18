import Q5Bounds.Q5.Lower.Frontend.CodeJointGraphDomain
import Q5Bounds.Q5.Lower.Frontend.CodeComposeStep

/-! # Transporting the diagonal and the comparison in a common history

The carrier is defined by the diagonal of the recursive relation. Keep
the original history and rebuild one step for the mapped endpoints.
Their ranks follow from the endpoint reports of the two graph entries.
Only rawness of the left endpoint and the consistency test at a single
coordinate remain. In particular the diagonal proof has no premise
asserting validity of the image.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Carrier
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get pad ap carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (inLevelF dep_in relationF dep_relation stepF coordinateF)
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)
open Order.Compose (Hit Goal done raw renRaw depthRaw)
open Q5Bounds.Choice.SetForcing.Term (consistentF rowF)
open Decide
open private Line.rename_and Line.rename_comp Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {b C D F G M S g x x' y y' : Fin n}

open Search.Reflection.Operation.Forward.Joint.Symmetry.Image (Keeps)
open private Order.spec from Q5Bounds.Q5.Lower.Frontend.CodeSetOrderRead

private theorem spec (ord : Order.Frame Γ b C D) (x : Fin n) :
    Pf Γ ((HF.Formula.mem x C).imp (relationF b x x)) 154 ∧
    Pf Γ ((relationF b x x).imp (.mem x C)) 154 := by
  have s : depth GraphKit.Orders.carrierF ≤ 420 := (dep_relation 1 0 0).trans (by decide)
  have a := Order.spec ord.carrier x s
  rw [Order.renameCarrier] at a
  exact a

theorem rawOfValid (ord : Order.Frame Γ b C D) (h : Pf Γ (.mem x C) 0) :
    Pf Γ (raw x) 256 := by
  have u : Hit Γ (ex (Order.witness b x x)) 155 :=
    ⟨ap (spec ord x).1 h,(dep_relation ..).trans (by decide)⟩
  refine pad (u.elim (p:=raw x) (e:=96) ?_ ((depthRaw ..).trans (by decide))) (by decide)
  rw [renRaw]
  exact done u.opened.right.right.right.left.pf

structure Action (Γ : List (HF.Formula n)) (b F : Fin n) : Prop where
  raw : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ x x', Pf Δ (entry (f F) x x') 0 → Pf Δ (Order.Compose.raw x) 72 →
      Pf Δ (Order.Compose.raw x') (30*Force.T)
  consistent : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ g x x' y y' t r, Pf Δ (Order.record g (f b) x y) 0 →
      Pf Δ (entry (f F) x x') 0 → Pf Δ (entry (f F) y y') 0 →
      Pf Δ (.mem t (f b)) 0 → Pf Δ (coordinateF t) 0 →
      Pf Δ (Order.Compose.test g x' t r) 0 → Pf Δ (consistentF g x' y' t r) (30*Force.T)

theorem Action.map (a : Action Γ b F) (i : Force.extend f Γ Δ) : Action Δ (f b) (f F) :=
  ⟨fun j => a.raw (comp i j),fun j => a.consistent (comp i j)⟩

private theorem rank (h : CheckRank.Frame Γ b M) (a : Pf Γ (graph .condition F M S) 0)
    (l : Pf Γ (entry F x x') 0) : Pf Γ (inLevelF x' b) (30*Force.T+3) := by
  have t := Hit.mk (readEntry h.ground.equality a (pad l (by decide)))
    ((reportSmall ..).trans (by decide))
  exact pad (Order.Compose.inOfMem h.lev t.right.left.pf) (by decide)

theorem step (k : Action Γ b F) (h : CheckRank.Frame Γ b M)
    (a : Pf Γ (graph .condition F M S) 0) (l : Pf Γ (entry F x x') 0)
    (r : Pf Γ (entry F y y') 0) (u : Pf Γ (Order.record g b x y) 0) :
    Pf Γ (stepF g b x' y') (30*Force.T+89) := by
  have t := u.right (show price (Order.record g b x y) ≤ K from by
    have v := dep_relation b x y
    change depth (ex (Order.witness b x y)) ≤ 380 at v
    rw [depth_ex] at v
    have e : rename (atSlot g) (Order.witness b x y) = Order.record g b x y :=
      Order.renameRecord (atSlot g) 0 b.succ x.succ y.succ
    apply Order.fits
    rw [← e,depth_rename]
    omega)
  have w := (Order.Compose.unpack t).right.right.left
  have z := k.raw (Force.addContext Γ (raw x)) x x' (extra _ l) (get List.mem_cons_self)
  have q := cite w.pf ((depthRaw ..).trans (by decide)) ((depthRaw ..).trans (by decide)) z
  refine Order.Compose.build (rank h a l) (rank h a r) q ?_
  intro m Δ f i τ s e c v
  have o := carry i u
  rw [Order.renameRecord] at o
  exact pad (k.consistent i (f g) (f x) (f x') (f y) (f y') τ s o
    (carry i l) (carry i r) e c v) (by decide)

theorem relation (k : Action Γ b F) (h : CheckRank.Frame Γ b M)
    (a : Pf Γ (graph .condition F M S) 0) (l : Pf Γ (entry F x x') 0)
    (r : Pf Γ (entry F y y') 0) (u : Pf Γ (relationF b x y) d) :
    Pf Γ (relationF b x' y') (max d (30*Force.T)+500) := by
  have z : Hit Γ (ex (Order.witness b x y)) d := ⟨u,(dep_relation ..).trans (by decide)⟩
  have i := Order.added (Order.witness b x y) Γ
  have v := step (x:=x.succ) (y:=y.succ) (x':=x'.succ) (y':=y'.succ) (g:=0)
    (k.map i) (h.map i) (carryGraph i a) (carry i l) (carry i r) z.opened.pf
  have sm := dep_relation b x' y'
  change depth (ex (Order.witness b x' y')) ≤ 380 at sm
  rw [depth_ex] at sm
  have j := Order.introduce (g:=0) (s:=b.succ) (x:=x'.succ) (y:=y'.succ)
    (z.opened.left.pf.andI v (Order.fits (by
      change depth (Order.witness b x' y') ≤ 430
      omega)))
  refine pad (z.elim (p:=relationF b x' y') (e:=30*Force.T+125) ?_
    ((dep_relation ..).trans (by decide))) (by omega)
  rw [Order.renameRelation]
  exact done j

theorem conditions (k : Action Γ b F) (h : CheckRank.Frame Γ b M)
    (a : Pf Γ (graph .condition F M S) 0) (ord : Order.Frame Γ b C D) :
    Keeps Γ F C := by
  intro m Δ f i x y entry mem
  have w := ord.map i
  have t := relation (k.map i) (h.map i) (carryGraph i a) entry entry (ap (spec w x).1 mem)
  exact pad (ap (spec w y).2 t) (by decide)

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Carrier
end
