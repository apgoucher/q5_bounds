import Q5Bounds.Q5.Lower.Frontend.ForcingCrossLower

/-! # Both orientations of inclusion recover equality at a cut -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals.Literal

open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and)
open GraphKit.Orders (cutF edgeF carrierF dep_edge dep_relation dep_set)
open Force (Pf K get ap pad carry comp T Site)
open SetArithmetic (rename two)
open private Line.rename_and Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private shortCut from Q5Bounds.Q5.Lower.Frontend.ForcingJointUnion
open Atoms.EqLogic (eqAt memAt included)
open Measure.Pinned (sourceSite targetSite)
open GraphKit.NameTests (nameSet)
open Foundation.Chain (eval box)
open Line.Ground (beforeF inductionF progressiveF)
attribute [local irreducible] Force.tr

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {x y z u p a b c : Fin n} {f : Fin n → Fin m} {A : Site n}
  {α : Fin 19 → Fin n} {Ω : List (HF.Formula 1)} {R S : Fin n}

/-- Expose both inclusions at the small height accepted by the equality equation. -/
private theorem merged (s : Scope Γ Ω α R S x) (v : Pf Γ (Force.valid A p) 0)
    (l : Pf Γ (included A p x y) (2*T+999))
    (r : Pf Γ (included A p y x) (2*T+999)) : Pf Γ (eqAt A p x y) (2*T+1005) := by
  let L := included A p x y
  let U := included A p y x
  let Ξ := U :: L :: Γ
  have i : Force.extend id Γ Ξ := comp (push Γ L) (push _ U)
  have law : Atoms.EqLogic.Expansion Ξ A := expansion (s.map i) A
  have e := Atoms.EqLogic.merge (p:=p) (x:=x) (y:=y) law
    (pad (extra U (extra L v)) (by decide)) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)
  have h := shortCut (extra L r) (pad e (show 2^241+30 ≤ 2*T+999 by decide))
    (small (Atoms.EqLogic.inclDepth ..)) (small (Atoms.EqLogic.eqDepth ..)) le_rfl
  exact shortCut l h (small (Atoms.EqLogic.inclDepth ..))
    (small (Atoms.EqLogic.eqDepth ..)) (by decide)

private theorem eqDown (s : Scope Γ Ω α R S x) (t : Scope Γ Ω α R S y)
    (ih : Pf Γ (priorAt α R S x) 0) (pt : Point Γ α p c)
    (vp : Pf Γ (.mem p (α 14)) 0) (vc : Pf Γ (.mem c (α 3)) 0)
    (h : Pf Γ (eqAt (targetSite α) p x y) 512) :
    Pf Γ (eqAt (sourceSite α R S) c x y) (2*T+1005) := by
  have w := Atoms.EqLogic.split (p:=p) (expansion s (targetSite α)) (pad vp (by decide)) h
  have l := inclDown (y:=y) s t ih (.inl ⟨rfl,rfl⟩) pt vc w.1
  have r := inclDown (y:=y) t s ih (.inr ⟨rfl,rfl⟩) pt vc w.2
  exact merged (A:=sourceSite α R S) (p:=c) s vc (pad l (by decide)) (pad r (by decide))

private theorem eqUp (s : Scope Γ Ω α R S x) (t : Scope Γ Ω α R S y)
    (ih : Pf Γ (priorAt α R S x) 0) (pt : Point Γ α p c)
    (vp : Pf Γ (.mem p (α 14)) 0) (vc : Pf Γ (.mem c (α 3)) 0)
    (h : Pf Γ (eqAt (sourceSite α R S) c x y) 512) :
    Pf Γ (eqAt (targetSite α) p x y) (2*T+1005) := by
  have w := Atoms.EqLogic.split (p:=c) (expansion s (sourceSite α R S)) (pad vc (by decide)) h
  have l := inclUp (y:=y) s t ih (.inl ⟨rfl,rfl⟩) pt w.1
  have r := inclUp (y:=y) t s ih (.inr ⟨rfl,rfl⟩) pt w.2
  exact merged (A:=targetSite α) (p:=p) s vp l r

theorem compareEq (s : Scope Γ Ω α R S x) (t : Scope Γ Ω α R S y)
    (ih : Pf Γ (priorAt α R S x) 0) (pt : Point Γ α p c)
    (vp : Pf Γ (.mem p (α 14)) 0) (vc : Pf Γ (.mem c (α 3)) 0) :
    Goal Γ (iffF (eqAt (targetSite α) p x y) (eqAt (sourceSite α R S) c x y)) (2*T+1031) := by
  let F := eqAt (targetSite α) p x y
  let E := eqAt (sourceSite α R S) c x y
  have i := push Γ F
  have j := push Γ E
  have l := eqDown (s.map i) (t.map i) (priorMap i ih) (pt.map i) (extra F vp) (extra F vc)
    (get List.mem_cons_self)
  have r := eqUp (s.map j) (t.map j) (priorMap j ih) (pt.map j) (extra E vp) (extra E vc)
    (get List.mem_cons_self)
  exact (done l).imp.leftRight (done r).imp

theorem proveCut (s : Scope Γ Ω α R S x) (t : Scope Γ Ω α R S y)
    (ih : Pf Γ (priorAt α R S x) 0) (vp : Pf Γ (.mem p (α 14)) 0) (c : Fin n) :
    Goal Γ (atCut (targetSite α) (sourceSite α R S) (α 9) x y p c) (2*T+1035) := by
  let C := cutF p (α 9) c
  let V := HF.Formula.mem c (α 3)
  let Ξ := V :: C :: Γ
  have i : Force.extend id Γ Ξ := comp (push Γ C) (push _ V)
  have v := extra V (extra C vp)
  have pt : Point Ξ α p c := ⟨pad v (by decide),get (.tail _ List.mem_cons_self)⟩
  have k := compareEq (s.map i) (t.map i) (priorMap i ih) pt v (get List.mem_cons_self)
  exact k.imp.imp

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals.Literal
end
