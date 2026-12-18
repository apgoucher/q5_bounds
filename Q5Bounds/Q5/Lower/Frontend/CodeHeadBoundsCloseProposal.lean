import Q5Bounds.Q5.Lower.Frontend.CodeHeadTransitionTransport
import Q5Bounds.Q5.Lower.Frontend.CodeHeadBoundsSubset

/-! # The unbounded existential used before assembling the transition table

The placeholder for the eventual ordered pair is ignored by the move
formula, so the local choice argument uses only the actual history. -/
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

private def swapOut (j : Fin 10) : Fin 10 :=
  if j = 0 then 2 else if j = 2 then 0 else j

def proposal : HF.Formula 9 := ex (rename swapOut allowed)

theorem proposalDepth : depth proposal ≤ 140 := by
  rw [proposal,GraphKit.depth_ex,GraphKit.depth_rename]
  decide +kernel

def offer (w : Site n) (p i s κ X U B T t : Fin n) : HF.Formula n :=
  tr p w.carrier w.order (arguments s i s κ X U B T t) proposal

private theorem indexOffer (f : Fin n → Fin m) (y : Fin m) :
    Fin.cases y (f ∘ arguments s i s κ X U B T t) ∘ swapOut =
    Fin.cases (f i) (arguments (f s) y (f s) (f κ) (f X) (f U) (f B) (f T) (f t)) := by
  exact funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))))))))))

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

theorem propose (O : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (law : Pf Γ (moveAt w p i s y b κ X U B T t) d) :
    Pf Γ (offer w p i s κ X U B T t) (max d (2^239)+1500) := by
  refine forceEx (φ:=rename swapOut allowed) (σ:=arguments s i s κ X U B T t) (i:=y)
    O vp .arrow proposalDepth ?_
  have eq := indexOffer (s:=s) (i:=i) (κ:=κ) (X:=X) (U:=U) (B:=B) (T:=T) (t:=t) id y
  rw [reindex]
  rw [Function.id_comp] at eq
  rw [eq]
  exact changePair s law

theorem openOffer (O : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (law : Pf Γ (offer w p i s κ X U B T t) d)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q y, Pf Δ (Force.valid (w.map f) q) 0 → Pf Δ (edge (w.map f) q (f p)) 0 →
        Pf Δ (moveAt (w.map f) q (f i) (f s) y (f s) (f κ) (f X)
          (f U) (f B) (f T) (f t)) 0 →
        Pf Δ .bot e) : Pf Γ .bot (max (max d (2^239)) e + 19) := by
  refine openEx (a:=rename swapOut allowed) (σ:=arguments s i s κ X U B T t)
    O vp proposalDepth law ?_
  intro m Δ f j q y vq qp a
  rw [reindex,indexOffer] at a
  exact go j q y vq qp a

/-- Totality of the legal move on actual histories. There is no bound,
chosen representative or relation name in this hypothesis. -/
def LocalMoves (Γ : List (HF.Formula n)) (w : Site n) (p κ X U B T t : Fin n)
    (d : Nat) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ i s v, Pf Δ (Force.valid (w.map f) v) 0 → Pf Δ (edge (w.map f) v (f p)) (2^239) →
      Pf Δ (memAt (w.map f) v i (f κ)) (2^245) →
      Pf Δ (History (w.map f) v i (f X) s) (2^245) →
      Pf Δ (offer (w.map f) v i s (f κ) (f X) (f U) (f B) (f T) (f t)) d

theorem LocalMoves.map (u : LocalMoves Γ w p κ X U B T t d) (j : Force.extend f Γ Δ) :
    LocalMoves Δ (w.map f) (f p) (f κ) (f X) (f U) (f B) (f T) (f t) d := by
  intro m Ξ g k
  exact u (comp j k)

end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end

