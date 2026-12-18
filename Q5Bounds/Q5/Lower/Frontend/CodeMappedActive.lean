import Q5Bounds.Q5.Lower.Frontend.CodeMappedTag

/-! # Activity is a consequence of condition preservation and the name equation -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mapped
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad carry comp N)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {G F M x y z v w u a b p q t c : Fin n}
    {P Q R : HF.Formula n}

open Search.Reflection.Operation.Forward.Joint.Symmetry.Image
open Force (Site T)
variable {A : Site n} {s : Fin n}

private theorem Step.finishRow (a : Step Γ A F p q) (h : Determines Γ .name G)
    (g : Pf Γ (entry G x u) 0) (old : Pf Γ (tag A p c) 24)
    (l : Pf Γ (links G F z x c v b) 0) : Pf Γ (Atoms.EqLogic.active A q u z) (34*T+302) := by
  have k := Hit.mk l ((linksDepth ..).trans (by decide))
  have eq := h (selfExtension Γ) (p:=x) (j:=v) (k:=u)
    (pad k.right.left.pf (by decide)) (pad g (by decide))
  have j := entryChange a.eq (T:=z) (y:=b) eq (pad k.left.pf (by decide))
  have t := a.transport (c:=c) (b:=b) (pad k.right.right.pf (by decide)) old
  have d : Goal Γ (Atoms.EqLogic.active A q u z) (34*T+302) := by
    apply Goal.witness (P:=andF (entry z.succ u.succ 0) (tag (A.map Fin.succ) q.succ 0)) b
    exact (done j).leftRight (done t)
  exact d (of_decide_eq_true rfl)

theorem Step.atActive (a : Step Γ A F p q) (h : Determines Γ .name G)
    (graphH : Pf Γ (graph .name G M F) 0)
    (g : Pf Γ (entry G x u) 0) (m : Pf Γ (entry G y z) 0)
    (r : Pf Γ (Atoms.EqLogic.active A p x y) 0) : Pf Γ (Atoms.EqLogic.active A q u z) (34*T+446) := by
  refine openAt (A:=andF (entry y.succ x.succ 0) (tag (A.map Fin.succ) p.succ 0)) (Q:=Atoms.EqLogic.active A q u z) r (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (e:=34*T+398) ?_
  intro Θ i k
  have l := Hit.mk k (of_decide_eq_true rfl)
  have d := atRow (G:=G.succ) (F:=F.succ) (M:=M.succ) (x:=x.succ) (c:=0) (y:=y.succ) (z:=z.succ) (a.eq.map i)
    (carryGraph i graphH) (pad (carry i m) (by decide)) (pad l.left.pf (by decide))
  refine openPair (Q:=Atoms.EqLogic.active (A.map Fin.succ) q.succ u.succ z.succ) d ((linksDepth ..).trans (by decide)) (of_decide_eq_true rfl)
    (e:=34*T+302) ?_
  intro Ξ j u'
  have km := comp i j
  exact (a.map km).finishRow (z:=z.succ.succ.succ) (x:=x.succ.succ.succ)
    (u:=u.succ.succ.succ) (c:=2) (v:=1) (b:=0)
    (h.map km) (carry km g) (carry j l.right.pf) u'

theorem preserves (E : EqEnv Γ) (a : Keeps Γ F A.carrier)
    (o : Pf Γ (preservesOrder A F) (34*T)) (h : Pf Γ (functional G) 0)
    (g : Pf Γ (graph .name G M F) 0) : Pf Γ (preservesActive A F G) (34*T+482) := by
  have s : depth (preservesActive A F G) ≤ 430 := by
    let U := A.map (Prepared.shiftSlots n 6)
    have j := Atoms.EqLogic.activeDepth U 5 3 1
    have k := Atoms.EqLogic.activeDepth U 4 2 0
    unfold U at j k
    simp only [preservesActive,Force.valid,entryDepth,depth]
    omega
  suffices t : Goal Γ (preservesActive A F G) (34*T+482) from t s
  unfold preservesActive
  apply Goal.all
  apply Goal.all
  apply Goal.all
  apply Goal.all
  apply Goal.all
  apply Goal.all
  apply Goal.imp
  apply Goal.imp
  apply Goal.imp
  apply Goal.imp
  apply Goal.imp
  apply Goal.imp
  let f := Prepared.shiftSlots n 6
  let W := A.map f
  have i := comp (comp (comp (Order.Compose.up Γ) (Order.Compose.up _))
    (comp (Order.Compose.up _) (Order.Compose.up _))) (comp (Order.Compose.up _) (Order.Compose.up _))
  have j := comp i (plusHyp _ (entry (f F) 5 4))
  have k := comp j (plusHyp _ (entry (f G) 3 2))
  have l := comp k (plusHyp _ (entry (f G) 1 0))
  have u := comp l (plusHyp _ (Force.valid W 5))
  have v := comp u (plusHyp _ (Force.valid W 4))
  have m := comp v (plusHyp _ (Atoms.EqLogic.active W 5 3 1))
  have step := Step.mk (A:=W) (F:=f F) (p:=5) (q:=4) (E.map m)
    (fun z => a (comp m z)) (carry m o)
    (get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
  exact done (step.atActive (G:=f G) (M:=f M) (x:=3) (u:=2) (y:=1) (z:=0)
    (Determines.ofFunctional (T:=f G) (carry m h)) (carryGraph m g)
    (get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
    (get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (get List.mem_cons_self))

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mapped
end
