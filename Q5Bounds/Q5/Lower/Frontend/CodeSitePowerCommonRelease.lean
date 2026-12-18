import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonIndex

/-! # Decode a single simulated index

The head assigned the desired label at i. Compare it with the label
returned by readiness after descending to one common extension. No
downward closure of the original dense predicate is required.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done bounded)
open Force (Pf K Site get ap pad carry comp edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Foundation (carryMem)
open Decide
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {U W M x y c p j q a l H s t r v u θ β : Fin n} {α : Fin 19 → Fin n}
local notation "op" => VonNeumannArithmetic.ordered

open Order.Compose (small)
open Transversal (assigned assignedMap assignedSize)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Union.opening from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionStageCutoff
variable {b g z h i σ j' : Fin n}

/-- Two assignments at the same valid condition and index agree. -/
def Agreement (Γ : List (HF.Formula n)) (w : Site n) (σ : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ {r i j k}, Pf Δ (Force.valid (w.map f) r) 512 → Pf Δ (.mem i (f σ)) 48 →
    Pf Δ (assigned (w.map f) (f σ) r i j) (2^245+512) →
    Pf Δ (assigned (w.map f) (f σ) r i k) (2^245+512) → Pf Δ (.eq j k) (2^246)

theorem Agreement.map (a : Agreement Γ w σ) (k : Force.extend f Γ Δ) :
    Agreement Δ (w.map f) (f σ) := fun l => a (comp k l)

/-- Descending keeps the very same row and empty guard. -/
theorem downIndex (O : Force.Preorder Γ w)
    (vs : Pf Γ (Force.valid w s) 512) (vr : Pf Γ (Force.valid w r) 512)
    (rs : Pf Γ (edge w r s) (2^245+8)) (a : Pf Γ (assigned w σ s i j) 512) :
    Pf Γ (assigned w σ r i j) (2^245+512) := by
  have h := Hit.mk a (small (assignedSize ..))
  have size := small (assignedSize w σ r i j)
  unfold assigned at h size ⊢
  have k := Union.opening h
  have v := h.opened
  have b := ap (ap (ap (ap (ap ((O.map k).trans 0 s.succ r.succ)
    v.left.pf) (carryValid k vs)) (carryValid k vr)) (carryEdge k rs)) v.right.left.pf
  unfold edge at b
  have m := (done v.left.pf).leftRight ((done b).leftRight (done v.right.right.pf))
  have z := m (by rw [depth_ex] at size; exact (Nat.le_add_right _ 3).trans size)
  have z' := z.exFresh (Order.fits size)
  exact pad (h.elim (p:=assigned w σ r i j) (e:=2^245+200) (done (pad z' (by decide))) size)
    (by decide)

private theorem changeLabel (E : Order.EqEnv Γ) (a : Pf Γ (.eq j' j) (2^246))
    (h : Pf Γ (settled w j' y s) 72) :
    Pf Γ (settled w j y s) (2^246+2048) := by
  let P := settled (w.map Fin.succ) 0 y.succ s.succ
  let ρ : Fin (n+1) → Fin n := Fin.cases j' id
  let τ : Fin (n+1) → Fin n := Fin.cases j id
  have sz : depth P ≤ 100 := settledSize ..
  have k : ∀ i, Pf Γ (.eq (ρ i) (τ i)) (2^246) := Fin.cases a fun p => pad (E.refl p) (by decide)
  have t := E.substitute P (sz.trans (by decide)) ρ τ k
  simp only [P,settledMap] at t
  have c : Pf Γ ((settled w j' y s).imp (settled w j y s)) (2^246+69+12*depth P) := t
  exact pad (ap c h) (by omega)

private theorem identify (E : Order.EqEnv Γ) (O : Force.Preorder Γ w)
    (A : Agreement Γ w σ) (ii : Pf Γ (.mem i σ) 48)
    (vs : Pf Γ (Force.valid w s) 512) (vr : Pf Γ (Force.valid w r) 512)
    (rs : Pf Γ (edge w r s) (2^245+8))
    (actual : Pf Γ (assigned w σ r i j) (2^245+512))
    (h : Hit Γ (success w u σ y i s) (2^246+62)) :
    Pf Γ (settled w j y s) (2^246+2096) := by
  unfold success at h
  have k := Union.opening h
  have v := h.opened
  have saved := downIndex (w:=w.map Fin.succ) (σ:=σ.succ) (j:=0) (i:=i.succ)
    (O.map k) (carryValid k vs) (carryValid k vr) (carryEdge k rs)
    (pad v.right.left.pf (by decide))
  have eq := A k (i:=i.succ) (j:=0) (k:=j.succ) (carryValid k vr)
    (carry k ii) saved (carry k actual)
  refine h.elim (p:=settled w j y s) (e:=2^246+2048) ?_ (small (settledSize ..))
  rw [settledMap]
  exact done (changeLabel (E.map k) eq (pad v.right.right.pf (by decide)))

private theorem atCommon (E : Order.EqEnv Γ) (O : Force.Preorder Γ w)
    (A : Agreement Γ w σ) (ii : Pf Γ (.mem i σ) 48) (ju : Pf Γ (.mem j u) 48)
    (vh : Pf Γ (Force.valid w h) 512) (mark : Pf Γ (assigned w σ h i j) 512)
    (vs : Pf Γ (Force.valid w s) 512) (ok : Pf Γ (ready w u σ y i s) 512)
    (vr : Pf Γ (Force.valid w r) 512) (rh : Pf Γ (edge w r h) (2^245+8))
    (rs : Pf Γ (edge w r s) (2^245+8)) (yes : Pf Γ (settled w j y r) 2068) :
    Pf Γ (settled w j y s) (2^246+2096) := by
  have a := downIndex O vh vr rh mark
  have b := successAt ju a yes
  have z := succeeds ok vr rs b
  exact identify E O A ii vs vr rs a (z.pad (by decide))

attribute [local irreducible] ready assigned settled success

theorem release (E : Order.EqEnv Γ) (O : Force.Preorder Γ w)
    (A : Agreement Γ w σ) (D : Dense Γ w y)
    (ii : Pf Γ (.mem i σ) 48) (ju : Pf Γ (.mem j u) 48)
    (vh : Pf Γ (Force.valid w h) 512) (mark : Pf Γ (assigned w σ h i j) 512)
    (vs : Pf Γ (Force.valid w s) 512) (ok : Pf Γ (ready w u σ y i s) 512)
    (vv : Pf Γ (Force.valid w v) 512) (vh' : Pf Γ (edge w v h) (2^245))
    (vs' : Pf Γ (edge w v s) (2^245+4)) :
    Pf Γ (settled w j y s) (2^247) := by
  let P := settled w j y s
  have e := Force.addContext Γ (P.imp .bot)
  have z := D (d:=2^246+2097) e (carryValid e vv) j (by
    intro m Δ f l r vr rv yes
    have k : Force.extend f Γ Δ := comp e l
    have base := O.map k
    have rh := ap (ap (ap (ap (ap (base.trans (f h) (f v) r) (carryValid k vh))
      (carryValid k vv)) vr) rv) (carryEdge k vh')
    have rs := ap (ap (ap (ap (ap (base.trans (f s) (f v) r) (carryValid k vs))
      (carryValid k vv)) vr) rv) (carryEdge k vs')
    have mk := carry k mark
    have test := carry k ok
    rw [assignedMap] at mk
    rw [readyMap] at test
    have read := atCommon (w:=w.map f) (σ:=f σ) (u:=f u) (j:=f j) (i:=f i)
      (h:=f h) (r:=r) (y:=f y) (s:=f s)
      (E.map k) base (Agreement.map A k) (carry k ii) (carry k ju)
      (carryValid k vh) mk (carryValid k vs) test vr
      (pad rh (by decide)) (pad rs (by decide)) yes
    have neg : Pf Δ (rename f (P.imp .bot)) 0 := get (l _ List.mem_cons_self)
    simp only [P,rename,settledMap] at neg
    exact ap neg read)
  apply z.impI.classical.enlarge _ (by decide)
  have := settledSize w j y s
  simp only [P,price,depth,K]
  omega

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
