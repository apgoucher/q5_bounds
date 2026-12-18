import Q5Bounds.Q5.Lower.Frontend.CodeHeadBoundsCloseDeny
import Q5Bounds.Q5.Lower.Frontend.CodeHeadBoundsCloseRun

/-! # Reduction to the good-history extension

A denial of every move at a refinement rules out every further
refinement satisfying the prefix test. This forces the negated test
at the denying condition itself, so the default point is a legal
move there. The good case needs only one live response after refining. -/
set_option pp.maxSteps 2500
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf K Site get pad ap carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Foundation (carryMem)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Theory (ordinalFormula)
open Q5Bounds.Choice (seqFormula)
open Decide (carryCheck)
open Decide.Graph (carryPair)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing.BoundedName (Table)
open private lower from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
namespace Dependent.Transition
variable {n m d h e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {p q z s i κ I X Y R B V H L U J T t b y a : Fin n}

variable {v : Fin n}

/-- The remaining geometric obligation. Given a forced good prefix, find
a stronger condition and one admissible output. The caller need not make
the prefix test decidable, choose a name for a selector, or register a
transition relation. -/
def GoodMoves (Γ : List (HF.Formula n)) (w : Site n) (p κ X U B T t : Fin n)
    (d : Nat) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ i s v, Pf Δ (Force.valid (w.map f) v) 0 →
      Pf Δ (edge (w.map f) v (f p)) (2^239+12) →
      Pf Δ (memAt (w.map f) v i (f κ)) (2^246) →
      Pf Δ (History (w.map f) v i (f X) s) (2^246) →
      Pf Δ (GoodAt (w.map f) v i s (f U) (f B) (f T) (f t)) 0 →
      ∀ {e : Nat},
      (∀ {l} {Ξ : List (HF.Formula l)} {g : Fin m → Fin l}, Force.extend g Δ Ξ →
        ∀ q y, Pf Ξ (Force.valid (w.map (g ∘ f)) q) 512 →
          Pf Ξ (edge (w.map (g ∘ f)) q (g v)) (2^239) →
          Pf Ξ (memAt (w.map (g ∘ f)) q y (g (f X))) d →
          Pf Ξ (StepAt (w.map (g ∘ f)) q (g i) (g s) y
            (g (f U)) (g (f B)) (g (f T)) (g (f t))) d → Pf Ξ .bot e) →
      Pf Δ .bot (max d e + 2^246)

theorem GoodMoves.map (u : GoodMoves Γ w p κ X U B T t d) (j : Force.extend f Γ Δ) :
    GoodMoves Δ (w.map f) (f p) (f κ) (f X) (f U) (f B) (f T) (f t) d := by
  intro m Ξ g k
  exact u (comp j k)

private theorem GoodMoves.cancel (u : GoodMoves Γ w p κ X U B T t d)
    (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vv : Pf Γ (Force.valid w v) 0)
    (vp : Pf Γ (edge w v p) (2^239+12))
    (idx : Pf Γ (memAt w v i κ) (2^246))
    (hist : Pf Γ (History w v i X s) (2^246))
    (ok : Pf Γ (GoodAt w v i s U B T t) 0)
    (no : Pf Γ (DenyAt w v i s κ X U B T t) (2^246)) :
    Pf Γ .bot (max d (2^246)+2^246+10000) := by
  have vv' := pad vv (by decide : 0 ≤ 512)
  refine pad (u (e:=max d (2^246)+10000) (Force.sameContext Γ) i s v vv vp idx hist ok ?_)
    (by omega)
  intro m Δ f j q y vq qv mem step
  have o := O.map j
  have a := A.map j
  have localV := carryValid j vv'
  have negative := lowerDenial o localV vq qv (carryDenial j no)
  have valid := refinePrefix o localV vq qv (carryPrefix j ok)
  have sq := refineHistory o localV vq qv (carryHistory j hist)
  have yes := offerSuccess (d:=max d (2^246)+1500) (f κ) a o vq
    (pad sq (by omega)) (pad mem (by omega)) (pad valid (by omega)) (pad step (by omega))
  exact pad (reject o vq negative yes) (by omega)

private theorem GoodMoves.response (u : GoodMoves Γ w p κ X U B T t d)
    (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (first : Pf Γ (memAt w p t X) h)
    (vq : Pf Γ (Force.valid w q) 0)
    (qp : Pf Γ (edge w q p) (2^239+6))
    (idx : Pf Γ (memAt w q i κ) (2^245+4))
    (hist : Pf Γ (History w q i X s) (2^245+1500))
    (no : Pf Γ (DenyAt w q i s κ X U B T t) 0) :
    Pf Γ .bot (max (max d h) (2^246) + 2^246 + 18000) := by
  have vq' := pad vq (by decide : 0 ≤ 512)
  have bad : Pf Γ (tr q w.carrier w.order (prefixArgs i s U B T t)
      (validPrefix.imp .bot)) (max d (2^246)+2^246+10000+10) := by
    apply introAt _ (by decide +kernel)
    intro m Δ f j v vv vq₁ ok
    rw [prefixMap] at ok
    have o := O.map j
    have b := A.map j
    have fvp := carryValid j vp
    have fvq := carryValid j vq'
    have vv' := pad vv (by decide : 0 ≤ 512)
    have pv := chainJoin o fvp fvq vv' vq₁ (carryEdge j qp)
    have vq₂ := pad vq₁ (by decide : 0 ≤ 2^239)
    have den := lowerDenial o fvq vv' vq₂ (carryDenial j no)
    have len := lower b fvq vv' vq₂ (carryMem j idx)
    have sq := refineHistory o fvq vv' vq₂ (carryHistory j hist)
    exact GoodMoves.cancel (u.map j) b o vv (pad pv (by decide)) (pad len (by decide))
      (pad sq (by decide)) ok (pad den (by decide))
  have start := lower A vp vq' qp first
  have yes := offerFallback (d:=max (max d h) (2^246) + 2^246+10010) κ A O vq'
    (pad hist (by omega)) (pad start (by unfold Force.T; omega)) (pad bad (by omega))
  exact pad (reject O vq' no yes) (by omega)

/-- Eliminate the fallback branch and recover totality on *all* histories. -/
theorem GoodMoves.total (u : GoodMoves Γ w p κ X U B T t d)
    (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (first : Pf Γ (memAt w p t X) h) :
    LocalMoves Γ w p κ X U B T t (max (max d h) (2^246) + 2^246+18000+10) := by
  intro m Δ f j i s v vv vp₁ idx hist
  change Pf Δ (tr v (f w.carrier) (f w.order) (arguments s i s (f κ) (f X) (f U) (f B) (f T) (f t)) (denyAll.imp .bot)) _
  refine pad (introAt (d:=max (max d h) (2^246) + 2^246 + 18000) (a:=denyAll) (b:=.bot)
    (σ:=arguments s i s (f κ) (f X) (f U) (f B) (f T) (f t))
    (C:=f w.carrier) (D:=f w.order) v proposalDepth ?_) le_rfl
  intro l Ξ g k q vq qv no
  rw [argumentsMap] at no
  have jk := comp j k
  have o := O.map jk
  have a := A.map jk
  have fvp := carryValid jk vp
  have fvv := pad (carryValid k vv) (by decide : 0 ≤ 512)
  have vq' := pad vq (by decide : 0 ≤ 512)
  have qp := chainJoin o fvp fvv vq' qv (carryEdge k vp₁)
  have qv' := pad qv (by decide : 0 ≤ 2^239)
  have lev := carryMem k idx
  have prev := carryHistory k hist
  have len := lower (x:=g i) (y:=g (f κ)) ((A.map j).map k) fvv vq' qv' lev
  have sq := refineHistory (i:=g i) (X:=g (f X)) (s:=g s) ((O.map j).map k) fvv vq' qv' prev
  have one := carryMem jk first
  exact GoodMoves.response (i:=g i) (s:=g s) (q:=q) (u.map jk) a o fvp one vq (pad qp (by decide)) (pad len (by decide))
    (pad sq (by decide)) no

end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end

