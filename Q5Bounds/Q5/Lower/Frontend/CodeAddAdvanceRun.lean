import Q5Bounds.Q5.Lower.Frontend.CodeAddAdvanceRecord

/-! # Replacing the terminal index in an addition witness

Only the graph witness changes. At the innermost scope, apply the
single-key update to the original graph. Existential elimination then
discharges the update, base, empty index and original graph.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.AddAdvance
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open GroundMatrix.Terms.Addition (cap Fact advanceF)
variable {n d e : Nat} {Γ : List (HF.Formula n)} {x y z u v w : Fin n} {p q : HF.Formula n}
open AddSeed
variable {a b c g h i j t : Fin n} {r : HF.Formula n}

variable {o : Fin n}

theorem Basis.atState (k : Basis Γ) (s : Pf Γ (successor y v) 256)
    (t : Pf Γ (successor c w) 256) (r : Record Γ g x y c o b) :
    Pf Γ (run x v w) 1008 := by
  let p := patched g.succ v.succ w.succ 0
  let Δ := p :: Γ.map (rename Fin.succ)
  have data : Pf Δ p 0 := get List.mem_cons_self
  have su : Pf Δ (successor y.succ v.succ) 256 := AddSeed.raise p s
  have tu : Pf Δ (successor c.succ w.succ) 256 := AddSeed.raise p t
  have u := (k.next p).parts su data
  have a := put ((r.next p).update su tu u)
  exact Deriv.exE (p:=p) (q:=run x v w) (k.make r.func v w) a
    (by rw [price,depth_ex]; unfold p; rw [patchedDepth]; decide)
    (by rw [price,runDepth]; decide)

theorem Basis.atBase (k : Basis Γ) (s : Pf Γ (successor y v) 256)
    (t : Pf Γ (successor c w) 256) (r : Pf Γ (AddAdvance.atBase g x y c o) 0) :
    Pf Γ (run x v w) 1056 := by
  let p := state g.succ x.succ y.succ c.succ o.succ 0
  have u : Pf (p :: Γ.map (rename Fin.succ)) p 0 := get List.mem_cons_self
  have a := (k.next p).atState (x:=x.succ) (y:=y.succ) (c:=c.succ) (v:=v.succ) (w:=w.succ)
    (AddSeed.raise p s) (AddSeed.raise p t) (unpack u)
  exact Deriv.exE (p:=p) (q:=run x v w) r a
    (by rw [price,depth_ex]; unfold p; rw [stateDepth]; decide)
    (by rw [price,runDepth]; decide)

theorem Basis.atZero (k : Basis Γ) (s : Pf Γ (successor y v) 256)
    (t : Pf Γ (successor c w) 256) (r : Pf Γ (fromZero g x y c) 0) :
    Pf Γ (run x v w) 1104 := by
  let p := AddAdvance.atBase g.succ x.succ y.succ c.succ 0
  have u : Pf (p :: Γ.map (rename Fin.succ)) p 0 := get List.mem_cons_self
  have a := (k.next p).atBase (x:=x.succ) (y:=y.succ) (c:=c.succ) (v:=v.succ) (w:=w.succ)
    (AddSeed.raise p s) (AddSeed.raise p t) u
  exact Deriv.exE (p:=p) (q:=run x v w) r a
    (by rw [price,depth_ex]; unfold p; rw [baseDepth]; decide)
    (by rw [price,runDepth]; decide)

theorem Basis.advance (k : Basis Γ) (s : Pf Γ (successor y v) 256)
    (t : Pf Γ (successor c w) 256) (r : Pf Γ (run x y c) 72) :
    Pf Γ (run x v w) 1152 := by
  let p := fromZero 0 x.succ y.succ c.succ
  have u : Pf (p :: Γ.map (rename Fin.succ)) p 0 := get List.mem_cons_self
  have a := (k.next p).atZero (x:=x.succ) (y:=y.succ) (c:=c.succ) (v:=v.succ) (w:=w.succ)
    (AddSeed.raise p s) (AddSeed.raise p t) u
  exact Deriv.exE (p:=p) (q:=run x v w) r a
    (by rw [price,depth_ex]; unfold p; rw [zeroDepth]; decide)
    (by rw [price,runDepth]; decide)

end Q5Bounds.Frontend.SetProof.AddAdvance
end
