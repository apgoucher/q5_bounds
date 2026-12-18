import Q5Bounds.Q5.Lower.Frontend.CodeFoundationSchema

/-! # Forced reflexivity by induction on active children -/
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
open Atoms.EqLogic (included introLower introChild liftLower lower selectChild liftChild)
open Atoms.Mem (link linkDepth cap bind found introMem)

def reflexiveAt (w : Site n) (x : Fin n) :=
  HF.Formula.all ((valid (w.map Fin.succ) 0).imp
    (eqAt (w.map Fin.succ) 0 x.succ x.succ))

def reflexiveTest : Predicate where
  test := reflexiveAt
  move f w x := by rw [reflexiveAt,rename,rename,renEq]; rfl
  small w x := by
    have d := Atoms.EqLogic.eqDepth (w.map Fin.succ) 0 x.succ x.succ
    simp only [reflexiveAt,valid,depth]
    omega

theorem specializeRefl (h : Pf Γ (reflexiveTest.test w x) d) (p : Fin n) :
    Pf Γ ((valid w p).imp (eqAt w p x x)) (d+2) := by
  have b := (h.allE p).enlarge
    (max_le le_rfl (cap (reflexiveTest.small w x) (by decide))) le_rfl
  rw [rename,renEq] at b
  exact b

theorem reflexiveMember (o : Force.Preorder Γ w)
    (vq : Pf Γ (valid w q) 512) (act : Pf Γ (Atoms.EqLogic.active w q z x) 512)
    (refl : Pf Γ (reflexiveTest.test w z) 517) :
    Pf Γ (memAt w q z x) (2^240+78) := by
  let w' := w.map Fin.succ
  let Δ := link w' 0 q.succ :: Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ Δ := bind
  have l : Pf Δ (link w' 0 q.succ) 0 := get List.mem_cons_self
  have b := cap (linkDepth w' 0 q.succ) (by decide)
  have vs : Pf Δ (valid w' 0) 512 := pad (l.left b) (by decide)
  have sq : Pf Δ (edge w' 0 q.succ) (2^239) := pad (l.right b) (by decide)
  have active' := Force.active_down (o.map i) (carryValid i vq) vs sq (carryActive i act)
  have sr := carry i refl
  rw [reflexiveTest.move] at sr
  have eq := ap (specializeRefl sr 0) vs
  have self := ap ((o.map i).refl 0) vs
  have hit := putHit active' eq
  exact introMem (putFound vs self hit)

theorem reflexiveInclusion (o : Force.Preorder Γ w)
    (ih : Pf Γ (childIH reflexiveTest w x) 512) (p : Fin n) :
    Pf Γ (included w p x x) (2^241) := by
  let w' := w.map Fin.succ
  let Δ := lower Γ w p
  have i := liftLower Γ w p
  have j := liftChild Δ w' 0 x.succ
  have k := comp i j
  have vq : Pf Δ (valid w' 0) 512 := get (.tail _ List.mem_cons_self)
  have act : Pf (selectChild Δ w' 0 x.succ)
      (Atoms.EqLogic.active (w'.map Fin.succ) (Fin.succ 0) 0 x.succ.succ) 512 :=
    get List.mem_cons_self
  have hi := carryIH k ih
  have refl := atChild hi act
  have mb := reflexiveMember ((o.map i).map j) (carryValid j vq) act refl
  have body := introChild (Γ:=Δ) (w:=w') (q:=0) (x:=x.succ) (y:=x.succ) mb
  exact pad (introLower (Γ:=Γ) (w:=w) (p:=p) (x:=x) (y:=x) body) (by decide)

theorem reflexiveStep (o : Force.Preorder Γ w) (e : Expansion Γ w)
    (ih : Pf Γ (childIH reflexiveTest w x) 512) :
    Pf Γ (reflexiveTest.test w x) (2^243) := by
  have i := bind (Γ:=Γ) (a:=valid (w.map Fin.succ) 0)
  have inc := reflexiveInclusion (o.map i) (carryIH i ih) 0
  have eq := Atoms.EqLogic.merge (e.map i) (get List.mem_cons_self) inc inc
  have d := Atoms.EqLogic.eqDepth (w.map Fin.succ) 0 x.succ x.succ
  apply eq.impI.allI.enlarge _ (by decide)
  simp only [price,depth,valid,K]
  omega

theorem reflexivity (o : Force.Preorder Γ w) (e : Expansion Γ w)
    (ground : Pf Γ (instanceFor reflexiveTest w) (2^243)) (p x : Fin n) :
    Pf Γ ((valid w p).imp (eqAt w p x x)) T := by
  have refl := useSchema ground (fun i _ ih => reflexiveStep (o.map i) (e.map i) ih) x
  exact pad (specializeRefl refl p) (by decide)

end AtomicInduction

end Q5Bounds.Frontend.SetProof.Foundation
end
