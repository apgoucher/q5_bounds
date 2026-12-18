import Q5Bounds.Q5.Lower.Frontend.CodeJointInsertRows
import Q5Bounds.Q5.Lower.Frontend.CodeSearchPairAdjoin

/-! # Exact forced membership for the empty-tag adjunction

Membership gives an equal active witness densely below each condition.
The distinction between the old and the added rows is made at that
witness. In the reverse direction use membership regularity twice.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Atoms.EqLogic (memAt eqAt carryActive carryEq)
open Decide Force
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {g p c t A q x z b r s : Fin n} {f : Fin n → Fin m}

namespace InsertRows

private def fromEither (w : Site n) (q b g p : Fin n) :=
  tr w q (three b g p) (orF (.mem 0 1) (.eq 0 2))

private theorem excludeOld (D : Foundation.Data Γ w) (vs : Pf Γ (Force.valid w s) 512)
    (sq : Pf Γ (edge w s q) H) (bx : Pf Γ (eqAt w s b x) 512)
    (no : Pf Γ (notMem w q b g) 512) :
    Pf Γ (N (child w s x g)) (H+800) := by
  have i := addContext Γ (child w s x g)
  have a : Pf (child w s x g :: Γ) (child w s x g) H := get List.mem_cons_self
  have v := carryValid i vs
  have m := assignChild (D.map i) v a (carryEq i bx)
  have bad := denyMem v (carryEdge i sq) (carryNotMem i no) m
  apply bad.impI.enlarge _ (by decide)
  have h := Atoms.EqLogic.activeDepth w s x g
  simp only [price,child,depth,K]; omega

private theorem impossible (a : InsertRows Γ g p c t A) (D : Foundation.Data Γ w)
    (vs : Pf Γ (Force.valid w s) 512) (sq : Pf Γ (edge w s q) H) (sr : Pf Γ (edge w s r) 512)
    (act : Pf Γ (child w s x A) 512) (bx : Pf Γ (eqAt w s b x) 512)
    (no : Pf Γ (notMem w q b g) 512) (ne : Pf Γ (notEq w r b p) 512) :
    Pf Γ .bot (H+900) := by
  have xp := ap (a.split D vs act) (excludeOld D vs sq bx no)
  have bp := ap (ap (ap (D.here.trans s b x p) vs) bx) xp
  exact pad (denyEq vs sr ne bp) (by decide)

private theorem forward (a : InsertRows Γ g p c t A) (D : Foundation.Data Γ w)
    (vz : Pf Γ (Force.valid w z) 512) (m : Pf Γ (memAt w z b A) 512) :
    Pf Γ (fromEither w z b g p) (H+2000) := by
  apply pad (belowI (σ:=three b g p) (a:=N (.mem 0 1)) (b:=.eq 0 2)
    (d:=H+1900) (by decide) ?_) (by decide)
  intro l Λ f i q vq qz no
  have n : Pf Λ (notMem (w.map f) q (f b) (f g)) 512 := no
  apply pad (regular (σ:=two (f b) (f p)) (d:=H+1800) (D.map i) vq (.eq 0 1)
    (by decide) ?_) (by decide)
  intro j Θ h k r vr rq ne
  rw [SetArithmetic.two_map] at ne
  have d := (D.map i).map k
  have v := carryValid k vq
  have zz := carryValid (comp i k) vz
  have rz := Foundation.chain d (pad zz (by decide))
    (pad v (by decide)) (pad vr (by decide)) rq (carryEdge k qz)
  have m' := Foundation.carryMem (comp i k) m
  apply pad (Foundation.witness (k:=H+900) m' (pad vr (by decide)) rz ?_) (by decide)
  intro u Ξ f' i' s x vs sr act bx
  have l := d.map i'
  have sq := Foundation.chain l (pad (carryValid i' v) (by decide))
    (pad (carryValid i' vr) (by decide)) (pad vs (by decide)) sr (carryEdge i' rq)
  have e : Pf Θ (notEq ((w.map f).map h) r (h (f b)) (h (f p))) 512 := ne
  have nm := carryNotMem (comp k i') n
  have ne' := carryNotEq i' e
  exact (a.map (comp (comp i k) i')).impossible l vs (pad sq (by decide)) sr act bx nm ne'

private theorem avoid (a : InsertRows Γ g p c t A) (D : Foundation.Data Γ w)
    (vq : Pf Γ (Force.valid w q) 512) (no : Pf Γ (notMem w q b A) 512) :
    Pf Γ (notMem w q b g) (H+1100) := by
  apply pad (belowI (σ:=two b g) (a:=.mem 0 1) (b:=.bot)
    (d:=H+1000) (by decide) ?_) (by decide)
  intro m Δ f i r vr rq mem
  have d := D.map i
  have h : Pf Δ (memAt (w.map f) r (f b) (f g)) 512 := mem
  have l := Force.self d.order (pad vr (by decide))
  apply pad (Foundation.witness (k:=H+800) h (pad vr (by decide)) l ?_) (by decide)
  intro u Λ h j s x vs sr act bx
  have e := d.map j
  have vv := carryValid (comp i j) vq
  have sq := Foundation.chain e (pad vv (by decide))
    (pad (carryValid j vr) (by decide)) (pad vs (by decide)) sr (carryEdge j rq)
  have own := (a.map (comp i j)).incl act
  have bz := assignChild e vs own bx
  have n := carryNotMem (comp i j) no
  exact pad (denyMem vs sq n bz) (by decide)

private theorem backward (a : InsertRows Γ g p c t A) (D : Foundation.Data Γ w)
    (vz : Pf Γ (Force.valid w z) 512) (u : Pf Γ (fromEither w z b g p) 512) :
    Pf Γ (memAt w z b A) (H+2100) := by
  apply pad (regular (σ:=two b A) (d:=H+2000) D vz (.mem 0 1) (by decide) ?_) (by decide)
  intro m Δ f i q vq qz no
  rw [SetArithmetic.two_map] at no
  have n : Pf Δ (notMem (w.map f) q (f b) (f A)) 512 := no
  have d := D.map i
  have k := (a.map i).avoid d vq n
  have h := carryTr i u
  rw [SetArithmetic.three_map] at h
  have bp := Force.mp (σ:=three (f b) (f g) (f p)) (a:=N (.mem 0 1)) (b:=.eq 0 2)
    (e:=H+1100) (by decide) h (pad vq (by decide)) (pad qz (by decide)) k
  have bz := assignChild d vq ((a.map i).own (w.map f) q) bp
  have qq := Force.self d.order (pad vq (by decide))
  exact pad (denyMem vq qq n bz) (by decide)

private def left : HF.Formula 4 := .mem 0 1
private def right : HF.Formula 4 := orF (.mem 0 3) (.eq 0 2)

private theorem atName (σ : Fin 4 → Fin n)
    (a : InsertRows Γ (σ 3) (σ 2) c t (σ 1)) (D : Foundation.Data Γ w)
    (vq : Pf Γ (Force.valid w q) 512) :
    Pf Γ (tr w q σ (andF (left.imp right) (right.imp left))) (H+13000) := by
  have h : Pf Γ (tr w q σ (left.imp right)) (H+2200) := by
    apply pad (belowI (d:=H+2000) (by decide +kernel) ?_) (by decide)
    intro m Δ f i r vr _ mem
    have l : Pf Δ (memAt (w.map f) r (f (σ 0)) (f (σ 1))) 512 := mem
    exact (a.map i).forward (D.map i) vr l
  have k : Pf Γ (tr w q σ (right.imp left)) (H+2200) := by
    apply pad (belowI (d:=H+2100) (by decide +kernel) ?_) (by decide)
    intro m Δ f i r vr _ u
    have l : Pf Δ (fromEither (w.map f) r (f (σ 0)) (f (σ 3)) (f (σ 2))) 512 := u
    exact (a.map i).backward (D.map i) vr l
  exact pad (both D.order vq (by decide +kernel) (by decide +kernel) h k) (by decide)

private theorem insertEq : insertAt (2 : Fin 3) 1 0 =
    .all (andF (left.imp right) (right.imp left)) := rfl

set_option maxHeartbeats 650000 in
theorem forceAt (σ : Fin 3 → Fin n) (a : InsertRows Γ (σ 2) (σ 1) c t (σ 0))
    (D : Foundation.Data Γ w) (vq : Pf Γ (Force.valid w q) 512) :
    Pf Γ (tr w q σ (insertAt 2 1 0)) (H+13006) := by
  rw [insertEq]
  apply forallI (d:=H+13000) (u:=andF (left.imp right) (right.imp left)) (by decide +kernel)
  intro m Δ f i b _
  let τ : Fin 4 → Fin m := Fin.cases b (f ∘ σ)
  have k : InsertRows Δ (τ 3) (τ 2) (f c) (f t) (τ 1) := a.map i
  exact atName τ k (D.map i) (carryValid i vq)

end InsertRows

theorem forceInsert (D : Foundation.Data Γ w) (E : Order.EqEnv Γ)
    (vq : Pf Γ (Force.valid w q) 512) (e : Pf Γ (empty c) 0)
    (o : Pf Γ (VonNeumannArithmetic.ordered p c t) 0) (a : Pf Γ (Graph.adjoin g t A) 0) :
    Pf Γ (tr w q (three A p g) (insertAt 2 1 0)) (16*T) :=
  pad (InsertRows.forceAt (three A p g) ⟨E,e,o,a⟩ D vq) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint
end
