import Q5Bounds.Q5.Lower.Frontend.CodeHeadBoundsClosePoint

/-! # Persistence for a rejected move and the actual history -/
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

open private swapOut from Q5Bounds.Q5.Lower.Frontend.CodeHeadBoundsCloseProposal

def denyAll : HF.Formula 9 := .all ((rename swapOut allowed).imp .bot)
abbrev DenyAt (w : Site n) (p i s κ X U B T t : Fin n) :=
  tr p w.carrier w.order (arguments s i s κ X U B T t) denyAll

theorem argumentsMap (f : Fin n → Fin m) :
    f ∘ arguments s i s κ X U B T t =
    arguments (f s) (f i) (f s) (f κ) (f X) (f U) (f B) (f T) (f t) :=
  funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (fun i => i.elim0))))))))))

theorem lowerDenial (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (vq : Pf Γ (Force.valid w q) 512)
    (qp : Pf Γ (edge w q p) (2^239))
    (no : Pf Γ (DenyAt w p i s κ X U B T t) d) :
    Pf Γ (DenyAt w q i s κ X U B T t) (max d (2^239)+1500) := by
  have sm : depth denyAll ≤ 140 := by
    have v : depth (denyAll.imp .bot) ≤ 140 := proposalDepth
    simp only [depth] at v; omega
  exact pad (descend (a:=denyAll) O (.every .arrow) sm vp vq qp no) (by omega)

theorem carryDenial (j : Force.extend f Γ Δ)
    (no : Pf Γ (DenyAt w p i s κ X U B T t) d) :
    Pf Δ (DenyAt (w.map f) (f p) (f i) (f s) (f κ) (f X) (f U) (f B) (f T) (f t)) d := by
  have u := carryAt j no
  rw [argumentsMap] at u
  exact u

theorem reject (O : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (no : Pf Γ (DenyAt w p i s κ X U B T t) d)
    (yes : Pf Γ (offer w p i s κ X U B T t) e) :
    Pf Γ .bot (max (max d e) (2^239)+5) := by
  have pp : Pf Γ (edge w p p) (2^239) := pad (ap (O.refl p) vp) (by decide)
  exact pad (applyAt (a:=denyAll) (b:=.bot) proposalDepth yes vp pp no) (by omega)

theorem refineHistory (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (vq : Pf Γ (Force.valid w q) 512)
    (qp : Pf Γ (edge w q p) (2^239))
    (hist : Pf Γ (History w p i X s) d) :
    Pf Γ (History w q i X s) (max d (2^239)+1500) := by
  have sm : depth (seqFormula (0:Fin 3) 1 2) ≤ 140 := by decide +kernel
  exact pad (descend (a:=seqFormula (0:Fin 3) 1 2) O .arrow sm vp vq qp hist) (by omega)

theorem carryHistory (j : Force.extend f Γ Δ)
    (hist : Pf Γ (History w p i X s) d) :
    Pf Δ (History (w.map f) (f p) (f i) (f X) (f s)) d := by
  have r := carryAt (a:=seqFormula (0:Fin 3) 1 2) (σ:=three s i X) j hist
  rw [SetArithmetic.three_map] at r
  exact r

theorem refinePrefix (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (vq : Pf Γ (Force.valid w q) 512)
    (qp : Pf Γ (edge w q p) (2^239))
    (yes : Pf Γ (GoodAt w p i s U B T t) d) :
    Pf Γ (GoodAt w q i s U B T t) (max d (2^239)+1500) := by
  have sm : depth validPrefix ≤ 140 := by decide +kernel
  exact pad (descend (a:=validPrefix) O (.every .arrow) sm vp vq qp yes) (by omega)

theorem carryPrefix (j : Force.extend f Γ Δ)
    (yes : Pf Γ (GoodAt w p i s U B T t) d) :
    Pf Δ (GoodAt (w.map f) (f p) (f i) (f s) (f U) (f B) (f T) (f t)) d := by
  have r := carryAt (a:=validPrefix) (σ:=prefixArgs i s U B T t) j yes
  rw [prefixMap] at r
  exact r

end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end

