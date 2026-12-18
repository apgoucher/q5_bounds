import Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryDirect
import Q5Bounds.Q5.Lower.Frontend.CodePreparedPack
import Q5Bounds.Q5.Lower.Frontend.CodeGroundActions

/-! # Closing the actual graph and condition witnesses at a refinement -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force Decide
open GraphKit (depth depth_rename depth_and depth_ex)
open SetArithmetic (rename)
open Order.Compose (Hit Goal done)
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p q t z b c L M F H S : Fin n}

private theorem de (x y z : Fin n) : depth (entry x y z) = 24 := rfl

def common (w : Site n) (q t : Fin n) : HF.Formula n :=
  ex (andF (Force.valid (w.map Fin.succ) 0) (andF (edge (w.map Fin.succ) 0 q.succ)
    (edge (w.map Fin.succ) 0 t.succ)))

private theorem closeFour (a : Pf Γ (jointFacts w M L p t F H q z) d) :
    Pf Γ (witnesses w M L p t) (d+48) := by
  let v := Prepared.shiftSlots n 4
  let u := jointFacts (w.map v) (v M) (v L) (v p) (v t) 3 2 1 0
  let σ : Fin (n+4) → Fin n := Fin.cases z (Fin.cases q (Fin.cases H (Fin.cases F id)))
  have sub : Pf Γ (rename σ u) d := a
  have fin := Prepared.closeBlock (r:=n) (m:=4) (f:=σ) (u:=u) sub
    ((Nat.le_add_right _ 64).trans (witnessesPrice w M L p t))
  rw [show σ ∘ v = id from funext (fun i => rfl), renameId] at fin
  exact fin

private theorem packet (cp : Pf Γ (entry F p q) 0)
    (vq : Pf Γ (Force.valid w q) 0)
    (eq : Pf Γ (fixes H L) 0) (act : Pf Γ (rules w M F H) 0)
    (s : Pf Γ (common w q t) (35*T)) :
    Pf Γ (witnesses w M L p t) (35*T+250) := by
  let A := andF (Force.valid (w.map Fin.succ) 0)
    (andF (edge (w.map Fin.succ) 0 q.succ) (edge (w.map Fin.succ) 0 t.succ))
  have i := Order.added A Γ
  have h : Hit (A :: Γ.map (rename Fin.succ)) A 0 :=
    ⟨get List.mem_cons_self,by simp only [A,Force.valid,edge,de,depth_and,depth]; decide⟩
  have a := done (carry i eq) |>.leftRight (done (carry i act))
  have z := (done h.left.pf).leftRight
    ((done h.right.left.pf).leftRight ((done h.right.right.pf).leftRight a))
  have k := (done (carry i cp)).leftRight ((done (carryValid i vq)).leftRight z)
  have v := closeFour (w:=w.map Fin.succ) (M:=M.succ) (L:=L.succ)
    (F:=F.succ) (H:=H.succ) (p:=p.succ) (q:=q.succ) (z:=0) (t:=t.succ)
    (k (factsSize (w.map Fin.succ) M.succ L.succ p.succ t.succ F.succ H.succ q.succ 0))
  have size : price (common w q t) + 64 ≤ K := by
    simp only [price,K,common,Force.valid,edge,de,depth_ex,depth_and,depth]; decide
  exact pad (s.exE (q:=witnesses w M L p t) v size (witnessesPrice ..)) (by decide)

/-- Compatibility is required only for the actual image of p. -/
def MeetImage (Γ : List (HF.Formula n)) (w : Site n) (F p t : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ q, Pf Δ (entry (f F) (f p) q) 0 → Pf Δ (Force.valid (w.map f) q) 0 →
      Pf Δ (common (w.map f) q (f t)) (35*T)

private theorem ruleDepth (w : Site n) (M F H : Fin n) : depth (rules w M F H) ≤ 430 := by
  have h := factsSize w M M F F F H F F
  simp only [jointFacts,depth_and] at h
  omega

private theorem getImage (vp : Pf Γ (Force.valid w p) 512)
    (eq : Pf Γ (fixes H L) 0) (act : Pf Γ (rules w M F H) 0)
    (meet : MeetImage Γ w F p t) :
    Pf Γ (witnesses w M L p t) (35*T+301) := by
  have laws : Laws Γ w M F H := allRules (w:=w) (M:=M) (F:=F) (H:=H)
    ⟨pad act (by decide),ruleDepth ..⟩
  have found := Lift.cond laws vp
  let A := entry F.succ p.succ 0
  let Δ := A :: Γ.map (rename Fin.succ)
  have i := Order.added A Γ
  have cp : Pf Δ A 0 := get List.mem_cons_self
  have v := (laws i).valid (q:=0) (pad cp (by decide)) (carryValid i vp)
  have j := addContext Δ (Force.valid (w.map Fin.succ) 0)
  have e := comp i j
  have m := meet e 0 (Order.extra _ cp) (get List.mem_cons_self)
  have both := packet (w:=w.map Fin.succ) (M:=M.succ) (H:=H.succ) (L:=L.succ)
    (p:=p.succ) (t:=t.succ) (F:=F.succ) (q:=0) (Order.extra _ cp) (get List.mem_cons_self)
    (carry e eq) (carry e act) m
  have out : Pf Δ (witnesses (w.map Fin.succ) M.succ L.succ p.succ t.succ) (35*T+253) := by
    have cap := witnessesPrice (w.map Fin.succ) M.succ L.succ p.succ t.succ
    apply (v.cut both).enlarge _ (by decide)
    simp only [price,K,depth,Force.valid] at cap ⊢
    omega
  exact found.exE (q:=witnesses w M L p t) out (by rw [price,depth_ex,de]; decide)
    (witnessesPrice ..)

/-- Three local deductions about the actual graphs chosen in the
refinement. No existential choice of an image is required here. -/
structure GraphFacts (Γ : List (HF.Formula n)) (w : Site n)
    (M L p t F H : Fin n) : Prop where
  action : Pf Γ (rules w M F H) (35*T)
  low : Pf Γ (fixes H L) (35*T)
  meet : MeetImage Γ w F p t

theorem GraphFacts.finish (a : GraphFacts Γ w M L p t F H)
    (vp : Pf Γ (Force.valid w p) 512) :
    Pf Γ (witnesses w M L p t) (35*T+307) := by
  have i := comp (addContext Γ (rules w M F H)) (addContext _ (fixes H L))
  have join : MeetImage (fixes H L :: rules w M F H :: Γ) w F p t := by
    intro m Δ f j
    exact a.meet (comp i j)
  have h := getImage (w:=w) (L:=L) (M:=M) (F:=F) (H:=H) (t:=t) (p:=p)
    (Order.extra _ (Order.extra _ vp)) (get List.mem_cons_self)
    (get (.tail _ List.mem_cons_self)) join
  have act := ruleDepth w M F H
  have cap := witnessesPrice w M L p t
  apply (a.action.cut ((Order.extra _ a.low).cut h)).enlarge _ (by decide)
  simp only [price,K,fixes,depth,de] at cap ⊢
  omega

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
end
