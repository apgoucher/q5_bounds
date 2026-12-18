import Q5Bounds.Q5.Lower.Frontend.CodeFoundationTrans

/-! # Forced transitivity by induction on the middle operand -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Foundation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two)
open GraphKit (depth depth_rename depth_and)
open Force (Pf K T B Site valid named edge tr N Laws ap pad get carry carryTr carryValid carryEdge comp)
open Atoms.EqLogic (eqAt memAt renEq renMem carryEq carryActive Expansion)
open Line.Ground (beforeF progressiveF inductionF invariantF)
variable {r n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {σ : Fin r → Fin n} {φ : HF.Formula (r+1)}
  {x y p q z b s : Fin n}

namespace AtomicInduction
open Atoms.EqLogic (included introLower introChild liftLower lower selectChild liftChild
  carryIncl eqDepth atLower inclDepth keep)
open Atoms.Mem (link linkDepth cap bind found introMem moveFound)
variable {j u t v : Fin n}

/-- Cut both sides into the equality equation. This lets the proof
of either inclusion use a full instance of atomic persistence. -/
theorem mergeTrans (e : Expansion Γ w) (v : Pf Γ (valid w p) 512)
    (l : Pf Γ (included w p x z) (2^242+490))
    (r : Pf Γ (included w p z x) (2^242+490)) :
    Pf Γ (eqAt w p x z) (2^242+500) := by
  let Δ := included w p z x :: included w p x z :: Γ
  have i : Force.extend id Γ Δ := keep (fun _ h => .tail _ (.tail _ h))
  have e' : Expansion Δ w := e.map i
  have h := Atoms.EqLogic.merge (p:=p) (x:=x) (y:=z) e' (v.weaken (fun _ t => .tail _ (.tail _ t)))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have r' : Pf (included w p x z :: Γ) (included w p z x) (2^242+490) :=
    r.weaken (fun _ t => .tail _ t)
  have a := inclDepth w p x z
  have b := inclDepth w p z x
  have c := eqDepth w p x z
  apply (l.cut (r'.cut h)).enlarge _ (by decide)
  simp only [price,depth,K]
  omega

theorem transitiveBody (o : Force.Preorder Γ w) (e : Expansion Γ w)
    (ih : Pf Γ (childIH transitiveTest w y) 512)
    (vp : Pf Γ (valid w p) 512) (xy : Pf Γ (eqAt w p x y) 512)
    (yz : Pf Γ (eqAt w p y z) 512) :
    Pf Γ (eqAt w p x z) (2^242+500) := by
  obtain ⟨l,r⟩ := Atoms.EqLogic.split e vp xy
  obtain ⟨a,b⟩ := Atoms.EqLogic.split e vp yz
  exact mergeTrans e vp (transInclusion o e ih vp l a) (transInclusion o e ih vp b r)

theorem transitiveOpen (o : Force.Preorder Γ w) (e : Expansion Γ w)
    (ih : Pf Γ (childIH transitiveTest w y) 512) (p x z : Fin n) :
    Pf Γ (transitiveAt w p x y z) (2^242+506) := by
  let Δ := eqAt w p y z :: eqAt w p x y :: valid w p :: Γ
  have i : Force.extend id Γ Δ := keep (fun _ h => .tail _ (.tail _ (.tail _ h)))
  have o' : Force.Preorder Δ w := o.map i
  have e' : Expansion Δ w := e.map i
  have h := transitiveBody (p:=p) (x:=x) (y:=y) (z:=z) o' e' (ih.weaken (fun _ t => .tail _ (.tail _ (.tail _ t))))
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)
  have d := transitiveDepth w p x y z
  apply h.impI.impI.impI.enlarge _ le_rfl
  simp only [transitiveAt,price,depth,K] at d ⊢
  omega

theorem transitiveStep (o : Force.Preorder Γ w) (e : Expansion Γ w)
    (ih : Pf Γ (childIH transitiveTest w y) 512) :
    Pf Γ (transitiveTest.test w y) (2^243) := by
  let Δ := Γ.map (rename Fin.succ)
  let Λ := Δ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ Δ := fun _ u => List.mem_map_of_mem u
  have j : Force.extend Fin.succ Δ Λ := fun _ u => List.mem_map_of_mem u
  have k : Force.extend Fin.succ Λ (Λ.map (rename Fin.succ)) := fun _ u => List.mem_map_of_mem u
  have t := comp (comp i j) k
  have h := transitiveOpen (o.map t) (e.map t) (carryIH t ih) 2 1 0
  have b := transitiveDepth (w.map (Fin.succ ∘ Fin.succ ∘ Fin.succ))
    2 1 y.succ.succ.succ 0
  apply h.allI.allI.allI.enlarge _ (by decide)
  simp only [price,depth,K,Function.comp_def] at b ⊢
  omega

theorem transitivity (o : Force.Preorder Γ w) (e : Expansion Γ w)
    (ground : Pf Γ (instanceFor transitiveTest w) (2^243)) (p x y z : Fin n) :
    Pf Γ (transitiveAt w p x y z) T := by
  have h := useSchema ground (fun i _ ih => transitiveStep (o.map i) (e.map i) ih) y
  exact pad (specializeTrans h p x z) (by decide)

end AtomicInduction

end Q5Bounds.Frontend.SetProof.Foundation
end
