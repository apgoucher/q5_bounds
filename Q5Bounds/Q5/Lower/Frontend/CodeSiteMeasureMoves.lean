import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureMovesRows
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionDomain
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureCardBound
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureCardOrdinal

/-! Force the graph bound from the three actual power laws at the pin.
The target graph and argument can be chosen after the head and the
chain of powers have been fixed. -/
set_option pp.maxSteps 1700
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Checked.Card
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf T Site named get ap pad carry comp carryValid carryEdge carryTr tr edge checkAt)
open Atoms.EqLogic (memAt eqAt carryEq)
open Foundation (carryMem)
open Measure.Pinned (targetSite validAt)
open Prepared.Bearing.HeadSite (expanded)
open private Listing.basis Listing.lower from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open private Listing.atomicAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankTrans
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {ps : List (HF.Formula 5)} {α : Fin 19 → Fin n} {w : Site n}
  {U W M L H p q r x y z a b R J k l : Fin n}

attribute [local irreducible] Force.tr memAt eqAt Force.checkAt

open Order.Compose (ordOfReg ordinalDown)
open Prepared.Bearing (anchor)
open Prepared.Bearing.HeadSite (graphSlots)
open private Upper.positions from Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureUpperStages
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {t : Fin 6 → Fin n}

/-- The only extra action besides Collection is the forward bijection
test. Both the graph and the checked cardinal are in this very domain.
The chosen check of λ can be any representative. -/
def Bijection (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n},
    Force.extend α (expanded (target (site Ω))) Γ →
    ∀ {W M A S}, Collection.Domain Γ α W M A S → ∀ {p R x J k l},
    Pf Γ (Force.valid (targetSite α) p) 512 →
    Pf Γ (edge (targetSite α) p (α 13)) (4*T) →
    Pf Γ (.mem R S) T → Pf Γ (.mem x S) T → Pf Γ (.mem k S) T →
    Pf Γ (entry (α 5) R J) T → Pf Γ (entry (α 5) x x) T →
    Pf Γ (named (targetSite α) k) 512 → Pf Γ (checkAt k (α 6)) 512 →
    Pf Γ (named (targetSite α) l) 512 → Pf Γ (checkAt l (α 8)) 512 →
    Pf Γ (tr (targetSite α) p (three R x k) bij) (34*T) →
    Pf Γ (tr (targetSite α) p (three J x l) bij) (280*T)

private theorem checkIn {S : Fin n}
    (e : Force.extend α (expanded (target (site (Funded.inputs ps)))) Γ)
    (a : Collection.Domain Γ α W M L S)
    (nk : Pf Γ (named (targetSite α) k) 512) (ck : Pf Γ (checkAt k (α 6)) 512) :
    Pf Γ (.mem k S) (5*T) := by
  have ready : GroundRules.Ready Γ laws := fun r h =>
    BoundedName.receipt e (Funded.checkLowPaid r h) r List.mem_cons_self
  have low := Hierarchy.FirstHead.CheckLow.lowAt ready a.data.low.reg a.data.low.lev
  have b := (Order.Compose.Hit.mk low
    (Order.Compose.small (Hierarchy.FirstHead.CheckLow.lowDepth ..))).atSlot (α 6)
  rw [Hierarchy.FirstHead.CheckLow.renClaim] at b
  have t := (b.ap a.rise).atSlot k
  rw [rename,Decide.renCheck] at t
  have ok : Inside Γ (targetSite α) L k (2*T) :=
    ⟨pad (t.ap ck).pf (by decide),pad nk (by decide)⟩
  exact pad (a.old ok) (by decide)

theorem ofAction (act : Collection.Action (Funded.inputs ps))
    (bj : Bijection (Funded.inputs ps)) : Lift (Funded.inputs ps) := by
  intro n Γ α e U W M u L H hi p R x k l vp pin old low nk ck nl cl yes go
  refine pad (Collection.withDomain (d:=307*T) e u hi ?_) (by decide)
  intro m Δ f i S a
  have e' := comp e i
  refine pad (a.withImage (d:=299*T) e' (old.map i) ?_) (by decide)
  intro j Θ g o J mem link live
  have z := comp i o
  have e'' := comp e z
  have u' := u.map z
  have a' := a.map o
  have sm := low.map z
  let P := HF.Formula.mem (g (f k)) (g S)
  have small := checkIn e'' a' (carry z nk) (Decide.carryCheck (f:=g ∘ f) z ck)
  have d := Force.addContext Θ P
  have y := comp z d
  refine pad ((go y J (pad (Order.extra P live) (by decide))
    (act.rows (comp e y) (u.map y) (a'.map d) (carryValid y vp)
      (carryEdge y pin) (Order.extra P mem) (Order.extra P link)) ?_).inlineProof small) (by decide)
  have h := carryTr y yes
  rw [SetArithmetic.three_map] at h
  exact bj (comp e y) (a'.map d) (carryValid y vp) (pad (carryEdge y pin) (by decide))
    (pad (Order.extra P mem) (by decide)) (Order.extra P (a'.small u' sm))
    (get List.mem_cons_self) (pad (Order.extra P link) (by decide)) (Order.extra P (Collection.fixed e'' sm))
    (carry y nk) (Decide.carryCheck (f:=id ∘ g ∘ f) y ck)
    (carry y nl) (Decide.carryCheck (f:=id ∘ g ∘ f) y cl) h

theorem mapChain (c : Upper.Chain Γ α L t) (e : Force.extend f Γ Δ) :
    Upper.Chain Δ (f ∘ α) (f L) (f ∘ t) := by
  refine ⟨fun j => (c.inside j).map e,?_⟩
  intro i
  obtain ⟨J,tab,rows⟩ := c.link i
  exact ⟨f J,tab.map e,rows.map e⟩

private theorem above (e : Force.extend α (expanded (target (site (Funded.inputs ps)))) Γ)
    (un : Universe Γ α U W M) : Pf Γ (.mem (α 8) (α 9)) 1000 := by
  have a := carry e (Prepared.Bearing.HeadSite.asAnchor (Prepared.Bearing.HeadSite.full _))
  rw [Line.rename_comp] at a
  let P := rename (α ∘ graphSlots) anchor
  have h : Pf (P :: Γ) P 0 := get List.mem_cons_self
  have lt := (Upper.positions (j:=α ∘ graphSlots) h (Order.extra P un.data.small)).2.2.2
  exact pad (lt.inlineProof a) (by decide)

private def stack (t : Fin 6 → Fin n) (x k R : Fin n) : Fin 7 → Fin n :=
  Fin.cases x (Fin.cases k (Fin.cases (t 0) (Fin.cases R (three (t 1) (t 2) (t 3)))))

theorem inThird
    (e : Force.extend α (expanded (target (site (Funded.inputs ps)))) Γ)
    (u : Universe Γ α U W M) (hi : Universe Γ (Upper.index α L) H W M)
    (c : Upper.Chain Γ α L t)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (pin : Pf Γ (edge (targetSite α) p (α 13)) (T+5))
    (nr : Pf Γ (named (targetSite α) R) 512) (nx : Pf Γ (named (targetSite α) x) 512)
    (nk : Pf Γ (named (targetSite α) k) 512) (ck : Pf Γ (checkAt k (α 6)) 512)
    (nl : Pf Γ (named (targetSite α) (t 0)) 512) (cl : Pf Γ (checkAt (t 0) (α 8)) 512)
    (mem : Pf Γ (memAt (targetSite α) p x k) (2*T))
    (h : Pf Γ (tr (targetSite α) p (three R x k) bij) 512) :
    Pf Γ (memAt (targetSite α) p R (t 3)) (311*T) := by
  let σ := stack t x k R
  have ren : ∀ j, Pf Γ (named (targetSite α) (σ j)) T := by
    have live : ∀ i, Pf Γ (named (targetSite α) (t i)) T := fun i =>
      pad (c.inside i).live (by decide)
    exact Fin.cases (pad nx (by decide)) (Fin.cases (pad nk (by decide))
      (Fin.cases (live 0) (Fin.cases (pad nr (by decide)) (Fin.cases (live 1)
        (Fin.cases (live 2) (Fin.cases (live 3) fun j => j.elim0))))))
  have ord : Pf Γ (Q5Bounds.Theory.ordinalFormula (α 9)) 48 := ordOfReg hi.data.low.reg
  let B := HF.Formula.mem (α 8) (α 9)
  have tl : Pf Γ (tr (targetSite α) p σ (Q5Bounds.Theory.transitiveFormula 2))
      (51*T+2000) := by
    have i := Force.addContext Γ B
    have short : Pf (B :: Γ) B 0 := get List.mem_cons_self
    have ol := ordinalDown (Order.extra B ord) short
    have a := transitiveAt (p:=p) σ 2 (comp e i) (u.map i)
      (Order.extra B nl) (Order.extra B cl) (pad ol (by decide))
    exact pad (a.inlineProof (above e u)) (by decide)
  have tk := transitiveAt (p:=p) σ 1 e u nk ck (pad (ordOfReg u.data.low.reg) (by decide))
  have col := collectionInputs (Operation.base (full (Joint.augment (baseList (site (Funded.inputs ps))))))
  have kl := Measure.Seed.Support.cardEdgeAtHead σ e col (pad vp (by decide)) ck cl
  have D := Listing.basis e
  have pw (j : Fin 5) := Force.down D.order (by decide) (validAt e) (pad vp (by decide))
    pin (c.powerAt e j x)
  have goal : Pf Γ (tr (targetSite α) p σ (.mem 3 6)) (311*T) := by
    refine boundAt D u.closure (pad vp (by decide)) ren (pad tl (by decide))
      (pad tk (by decide)) (pad kl (by decide)) ?_ ?_ ?_ ?_ ?_
    · rw [Listing.atomicAt]
      exact pad mem (by decide)
    · rw [bijAt]
      exact pad h (by decide)
    · rw [Force.trRename,SetArithmetic.three_map]
      exact pad (pw 0) (by decide)
    · rw [Force.trRename,SetArithmetic.three_map]
      exact pad (pw 1) (by decide)
    · rw [Force.trRename,SetArithmetic.three_map]
      exact pad (pw 2) (by decide)
  rw [Listing.atomicAt] at goal
  exact goal

/-- On any extension the earlier argument and the later graph come with
the requisite representatives. Only then is the signed action on the
graph used. No graph law for unbounded names is assumed. -/
theorem movesAt {ρ : Fin 7 → Fin n} (jump : Lift (Funded.inputs ps))
    (e : Force.extend α (expanded (target (site (Funded.inputs ps)))) Γ)
    (un : Universe Γ α (ρ 0) W M)
    (high : Universe Γ (Upper.index α L) H W M)
    (check : Pf Γ (checkAt (t 0) (α 8)) 0)
    (chain : Upper.Chain Γ α L t) (slot : t 0 = ρ 2)
    (names : ∀ j, Pf Γ (named (targetSite α) (ρ j)) 512)
    (ck : Pf Γ (checkAt (ρ 1) (α 6)) 512) :
    Pf Γ (tr (targetSite α) (α 13) ρ (moves 1 2)) (318*T) := by
  unfold moves
  refine pad (Decide.forallI (d:=313*T+26) (by decide +kernel) ?_) (by decide)
  intro m Δ f i x nx
  refine Decide.belowI (d:=313*T+16) (by decide +kernel) ?_
  intro m₂ Δ₂ f₂ j q vq qp mem
  rw [Listing.atomicAt] at mem
  have ij := comp i j
  have old := smallMember (comp e ij) (un.map ij) (Decide.carryCheck (f:=f₂ ∘ f) ij ck) (carry ij (names 1)) vq mem
  refine Decide.forallI (d:=313*T+10) (by decide +kernel) ?_
  intro m₃ Δ₃ f₃ j₃ R nr
  refine Decide.belowI (d:=313*T) (by decide +kernel) ?_
  intro m₄ Δ₄ f₄ j₄ r vr rq law
  rw [bijAt] at law
  rw [outAt]
  have j' := comp j₃ j₄
  have i' := comp ij j'
  have origin := comp e i'
  have v := carryValid j' vq
  have D := Listing.basis origin
  have prior := Listing.lower D v vr rq (carryMem j' mem)
  have init := Listing.lower D v vr rq (carryMem j' old)
  have pin := Force.join D.order (validAt origin) (pad v (by decide)) (pad vr (by decide))
    (pad rq (by decide)) (pad (carryEdge j' qp) (by decide))
  have a := un.map i'
  have b := Upper.move high i'
  have c := mapChain chain i'
  have ns : Pf Γ (named (targetSite α) (t 0)) 512 := slot.symm ▸ names 2
  have total := inThird origin a b c vr pin (carry j₄ nr) (carry (comp j j') nx)
    (carry i' (names 1)) (Decide.carryCheck (f:=(f₄ ∘ f₃) ∘ f₂ ∘ f) i' ck) (carry i' ns)
    (pad (Decide.carryCheck (f:=(f₄ ∘ f₃) ∘ f₂ ∘ f) i' check) (by decide)) (pad prior (by decide)) law
  rw [slot] at check
  exact onMembers jump origin a b (c.inside 3) vr (pad pin (by decide))
    (carry j₄ nr) (carry (comp j j') nx) (carry i' (names 1)) (Decide.carryCheck (f:=(f₄ ∘ f₃) ∘ f₂ ∘ f) i' ck)
    (carry i' (names 2)) (pad (Decide.carryCheck (f:=(f₄ ∘ f₃) ∘ f₂ ∘ f) i' check) (by decide)) total
    (pad init (by decide)) law

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Checked.Card
end
