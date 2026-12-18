import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankTrans

/-! # A grandchild refutes the denial of a witness

At a refinement with both literal activities we can use the intermediate
name as the actual witness. Lower the representative equality first.
The universe guard is forced at this same refinement. The denier is
specialized in the original condition and applied at the refinement.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Union
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename three)
open Force (Pf T Site tr ap pad carry comp)
open Decide
open Atoms.EqLogic (memAt eqAt active)
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
open private atomicAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankTrans
open private basis from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown

variable {n d : Nat} {Γ : List (HF.Formula n)} {Ω : List (HF.Formula 1)}
  {α : Fin 19 → Fin n} {p t W M U x y z a v : Fin n}

private theorem botAt {l : Nat} (w : Site n) (p : Fin n) (σ : Fin l → Fin n) :
    tr w p σ .bot = .bot := rfl

attribute [local irreducible] tr memAt eqAt

private theorem opposite (A : Foundation.Data Γ (targetSite α))
    (vt : Pf Γ (Force.valid (targetSite α) t) 512)
    (xa : Pf Γ (eqAt (targetSite α) t x a) (2^246)) :
    Pf Γ (eqAt (targetSite α) t a x) (2^246+T) := by
  have i := Force.addContext Γ (eqAt (targetSite α) t x a)
  have h := (A.map i).symmetry (x:=x) (y:=a) (Force.carryValid i vt) (Force.get List.mem_cons_self)
  exact h.inlineProof xa

theorem denyWitness (e : Force.extend α (expanded (target (site Ω))) Γ)
    (u : Universe Γ α U W M) (low : Inside Γ (targetSite α) (α 12) a d) (hd : d ≤ 2^243)
    (vt : Pf Γ (Force.valid (targetSite α) t) 512)
    (tp : Pf Γ (Force.edge (targetSite α) t p) 512)
    (xa : Pf Γ (eqAt (targetSite α) t x a) (2^246))
    (yz : Pf Γ (eqAt (targetSite α) t y z) 512)
    (left : Pf Γ (Atoms.EqLogic.active (targetSite α) t v a) 512)
    (right : Pf Γ (Atoms.EqLogic.active (targetSite α) t z v) 512)
    (no : Pf Γ (tr (targetSite α) p (three y x U)
      (.all (.imp (.mem 0 3) (.imp (andF (.mem 0 2) (.mem 1 0)) .bot)))) 512) :
    Pf Γ .bot (2^247) := by
  have A := basis e
  have va := childMember A vt left
  have vx := Decide.transport A vt (ap (A.here.refl t v) vt) (opposite A vt xa) va
  have yv := assignChild A vt (pad right (by decide)) yz
  let ρ : Fin 4 → Fin n := Fin.cases v (three y x U)
  have both := Decide.both (a:=.mem 0 2) (b:=.mem 1 0) (σ:=ρ) (d:=2^246+T+720)
    A.order vt (by decide) (by decide) (by rw [atomicAt]; exact pad vx (by decide))
    (by rw [atomicAt]; exact pad yv (by decide))
  have live := low.child u.data left
  have member := u.force e live vt
  have test := Force.allE (of_decide_eq_true rfl) no live.live
  have guard : Pf Γ (tr (targetSite α) t ρ (.mem 0 3)) (2^246+2^245) := by
    rw [atomicAt]
    exact pad member (by omega)
  have rejected := Force.mp (of_decide_eq_true rfl) test (pad vt (by decide))
    (pad tp (by decide)) guard
  have step := Force.self A.order (pad vt (by decide))
  have bad := Force.mp (of_decide_eq_true rfl) rejected (pad vt (by decide))
    (pad step (by decide)) both
  rw [botAt] at bad
  exact pad bad (by unfold T; omega)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Union
end
