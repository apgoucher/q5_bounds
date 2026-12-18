import Q5Bounds.Q5.Lower.Frontend.CodeHeadBoundsCloseProposal

/-! # Forcing an admissible move in each prefix case

For a good prefix the new step supplies all the positive requirements.
When the prefix test is forced false we can instead use the starting point.
Neither implication requires deciding a forcing assertion in the ground. -/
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

namespace Cases
variable {σ : Fin 10 → Fin n}
def admissible : HF.Formula 10 := good 0 1 6 7 8 9
def fresh : HF.Formula 10 := next 0 1 2 6 7 8 9
def left : HF.Formula 10 := admissible.imp fresh
def right : HF.Formula 10 := (admissible.imp .bot).imp (.eq 2 9)
def sequence : HF.Formula 10 := seqFormula 1 0 5

private theorem explode {k : Nat} {σ : Fin k → Fin n} {u : HF.Formula k}
    (p C D : Fin n) (sm : depth u ≤ 140) (no : Pf Γ .bot d) :
    Pf Γ (tr p C D σ u) (d+10) := by
  have up : Pf ((tr p C D σ u).imp .bot :: Γ) .bot d :=
    no.weaken (fun _ h => List.Mem.tail _ h)
  apply up.impI.classical.enlarge _ le_rfl
  have sz : depth (tr p C D σ u) ≤ 86 + 4 * depth u :=
    Source.Forcing.Realize.Critical.forceDepth u p C D σ
  simp only [price,depth,K]
  omega

private theorem assemble (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (sq : Pf Γ (tr p w.carrier w.order σ sequence) d)
    (value : Pf Γ (memAt w p (σ 2) (σ 5)) d)
    (positive : Pf Γ (tr p w.carrier w.order σ left) e)
    (negative : Pf Γ (tr p w.carrier w.order σ right) e) :
    Pf Γ (tr p w.carrier w.order σ allowed) (max (max d e) (2^244) + 4800) := by
  have l := forceBoth (P:=left) (S:=right) A O vp
    (.inl .arrow) .arrow (by decide +kernel) positive negative
  have mem : Pf Γ (tr p w.carrier w.order σ (.mem 2 5)) d := value
  have r := forceBoth (P:=.mem (2:Fin 10) 5) (S:=andF left right) A O vp
    (.inr ⟨2,5,rfl⟩) .arrow (by decide +kernel) mem l
  exact pad (forceBoth (P:=sequence) (S:=andF (.mem 2 5) (andF left right)) A O vp
    (.inl .arrow) .arrow (by decide +kernel) sq r) (by omega)

theorem success (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (sq : Pf Γ (tr p w.carrier w.order σ sequence) d)
    (value : Pf Γ (memAt w p (σ 2) (σ 5)) d)
    (ok : Pf Γ (tr p w.carrier w.order σ admissible) d)
    (step : Pf Γ (tr p w.carrier w.order σ fresh) d) :
    Pf Γ (tr p w.carrier w.order σ allowed) (max d (2^244) + 6400) := by
  refine pad (assemble (e:=max d (2^239)+1600) A O vp sq value ?_ ?_) (by omega)
  · have sm : depth fresh ≤ 140 := by decide +kernel
    refine pad (introAt (σ:=σ) (C:=w.carrier) (D:=w.order) (a:=admissible) (b:=fresh) (d:=max d (2^239)+1590) p
      (by decide +kernel) ?_) le_rfl
    intro m Δ f j q vq qp _
    exact pad (descend (O.map j) .arrow sm (carryValid j vp) (pad vq (by decide))
      (pad qp (by decide)) (carryAt j step)) (by omega)
  · have sm : depth admissible ≤ 140 := by decide +kernel
    refine pad (introAt (σ:=σ) (C:=w.carrier) (D:=w.order) (a:=admissible.imp .bot) (b:=.eq 2 9) (d:=max d (2^239)+1590) p
      (by decide +kernel) ?_) le_rfl
    intro m Δ f j q vq qp no
    have down := descend (a:=admissible) (O.map j) (.every .arrow) sm (carryValid j vp) (pad vq (by decide))
      (pad qp (by decide)) (carryAt j ok)
    have bad := applyAt (a:=admissible) (b:=.bot) (by decide +kernel) no vq
      (ap ((O.map j).refl _) vq) down
    exact pad (explode (σ:=f ∘ σ) (u:=.eq (2:Fin 10) 9) q (f w.carrier) (f w.order) (by decide) bad) (by omega)

theorem fallback (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (sq : Pf Γ (tr p w.carrier w.order σ sequence) d)
    (value : Pf Γ (memAt w p (σ 2) (σ 5)) d)
    (same : σ 2 = σ 9)
    (no : Pf Γ (tr p w.carrier w.order σ (admissible.imp .bot)) d) :
    Pf Γ (tr p w.carrier w.order σ allowed) (max d (2^244) + 6400) := by
  refine pad (assemble (e:=max d (2^244)+1600) A O vp sq value ?_ ?_) (by omega)
  · refine pad (introAt (σ:=σ) (C:=w.carrier) (D:=w.order) (a:=admissible) (b:=fresh) (d:=max d (2^244)+1590) p
      (by decide +kernel) ?_) le_rfl
    intro m Δ f j q vq qp ok
    have bad := applyAt (a:=admissible) (b:=.bot) (by decide +kernel) (carryAt j no) vq qp ok
    exact pad (explode (σ:=f ∘ σ) (u:=fresh) q (f w.carrier) (f w.order) (by decide +kernel) bad) (by omega)
  · refine pad (introAt (σ:=σ) (C:=w.carrier) (D:=w.order) (a:=admissible.imp .bot) (b:=.eq 2 9) (d:=max d (2^244)+1590) p
      (by decide +kernel) ?_) le_rfl
    intro m Δ f j q vq qp no
    have r : Pf Δ (eqAt (w.map f) q (f (σ 2)) (f (σ 9))) (Force.T+1) := by
      rw [same]
      exact pad (ap ((A.map j).here.refl q _) vq) (by decide)
    exact pad r (by unfold Force.T; omega)
end Cases

end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end

