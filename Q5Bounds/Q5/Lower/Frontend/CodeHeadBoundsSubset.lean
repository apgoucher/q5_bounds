import Q5Bounds.Q5.Lower.Frontend.CodeHeadBoundsGround

/-! # The forced subset bound for arbitrary histories

At a possible denial of membership, inspect just the one entry in
question. A refinement gives the two ground coordinates and a proof
that this entry belongs to the checked bound, refuting the denial.
Regularity gives membership at the original condition of the entry.
The ground bound is independent of the requested history.
-/
set_option pp.maxSteps 2500
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing.Normal
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three two)
open GraphKit (depth)
open Force (Pf K Site get pad carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt)
open Order.Compose (sub)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Decide (carryCheck notMem carryNotMem denyMem)
open Decide.Graph (carryPair)
open Foundation (carryMem)
open Dependent (History)
open Q5Bounds.Theory (ordinalFormula)
open Q5Bounds.Choice (seqFormula)
open private lower from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {p q z s i j J Y I X B V H L : Fin n}

namespace Bounds
private theorem impossible (h : Bounds Γ w I X B V H L)
    (E : Order.EqEnv Γ) (O : Force.Preorder Γ w) (A : Foundation.Data Γ w)
    (pair : Order.pairLaw n ∈ Γ) (zero : Pf Γ (ex (empty 0)) 512)
    (uniq : Decide.CheckUnique.Small Γ)
    (no : Pf Γ (notMem w p z V) 512) : AtCoordinates Γ w p I X z (2^248+1393) := by
  intro m Δ f k q i x a b u v vq qp hi hx ca cb ua vb name
  have yes := (h.map k).pairMem (A.map k) (E.map k) (O.map k)
    (carryPair k pair) (carry k zero) (uniq.map k) vq hi hx ca cb ua vb name
  exact denyMem vq qp (carryNotMem k no) yes

private theorem toMember {σ : Fin 3 → Fin n}
    (h : Pf Γ (tr p w.carrier w.order σ (.mem 0 1)) d) :
    Pf Γ (memAt w p (σ 0) (σ 1)) d := h

private theorem fromMember {σ : Fin 3 → Fin n}
    (h : Pf Γ (memAt w p (σ 0) (σ 2)) d) :
    Pf Γ (tr p w.carrier w.order σ (.mem 0 2)) d := h

private theorem memSize : depth (memAt w p j J) ≤ 100 :=
  (Source.Forcing.Realize.Critical.forceDepth (.mem (0:Fin 2) 1)
    p w.carrier w.order (two j J)).trans (by decide)

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate eqAt memAt checkAt

private theorem noDenial (h : Bounds Γ w I X B V H L)
    (E : Order.EqEnv Γ) (O : Force.Preorder Γ w) (A : Foundation.Data Γ w)
    (pair : Order.pairLaw n ∈ Γ) (zero : Pf Γ (ex (empty 0)) 512)
    (uniq : Decide.CheckUnique.Small Γ) (vp : Pf Γ (Force.valid w p) 512)
    (ord : Pf Γ (ordinalFormula I) 24)
    (cj : Pf Γ (checkAt J I) 512) (cy : Pf Γ (checkAt Y X) 512)
    (hj : Pf Γ (memAt w p j J) (2^245+1428))
    (hist : Pf Γ (History w p j Y s) (2^245+1428))
    (hz : Pf Γ (memAt w p z s) (2^245)) (no : Pf Γ (notMem w p z V) 512) :
    Pf Γ .bot (2^248+2^245+6000) := by
  let Θ := History w p j Y s :: memAt w p j J :: Γ
  have inc : ∀ a ∈ Γ, a ∈ Θ := fun _ t => .tail _ (.tail _ t)
  have k : Force.extend id Γ Θ := Atoms.EqLogic.keep inc
  have bad : AtCoordinates Θ w p I X z (2^248+1393) :=
    (h.map k).impossible (E.map k) (O.map k) (A.map k)
      (carryPair k pair) (zero.weaken inc) (uniq.map k) (no.weaken inc)
  have done := readCoordinates (w:=w) (j:=j) (E.map k) (A.map k) (O.map k) (vp.weaken inc)
    (ord.weaken inc) (cj.weaken inc) (cy.weaken inc)
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self) (hz.weaken inc) bad
  -- Histories may occur repeatedly. Ordinary cuts share the hypotheses
  -- and pay the maximum of the branch heights at each use.
  apply (hj.cut ((Order.extra _ hist).cut done)).enlarge _ (by decide)
  have dm : depth (memAt w p j J) ≤ 100 := memSize
  have ds : depth (History w p j Y s) ≤ 640 :=
    (Source.Forcing.Realize.Critical.forceDepth (seqFormula (0:Fin 3) 1 2)
      p w.carrier w.order (three s j Y)).trans (by decide +kernel)
  simp only [price,depth,K]
  omega

private theorem intoAt (h : Bounds Γ w I X B V H L)
    (E : Order.EqEnv Γ) (O : Force.Preorder Γ w) (A : Foundation.Data Γ w)
    (pair : Order.pairLaw n ∈ Γ) (zero : Pf Γ (ex (empty 0)) 512)
    (uniq : Decide.CheckUnique.Small Γ) (vp : Pf Γ (Force.valid w p) 512)
    (ord : Pf Γ (ordinalFormula I) 24)
    (cj : Pf Γ (checkAt J I) 512) (cy : Pf Γ (checkAt Y X) 512)
    (hj : Pf Γ (memAt w p j J) (2^245))
    (hist : Pf Γ (History w p j Y s) (2^245))
    (vq : Pf Γ (Force.valid w q) 512) (qp : Pf Γ (edge w q p) 512)
    (hz : Pf Γ (memAt w q z s) 0) :
    Pf Γ (memAt w q z V) (2^248+2^245+6016) := by
  unfold memAt
  refine pad (Decide.regular (d:=2^248+2^245+6000) (σ:=two z V)
    A vq (.mem 0 1) (by decide) ?_) (by decide)
  intro m Δ f k r vr rq no
  rw [SetArithmetic.two_map] at no
  have B := A.map k
  have v := carryValid k vp
  have u := carryValid k vq
  have rp := chainJoin (O.map k) v u vr rq (carryEdge k qp)
  have len := lower B v vr rp (carryMem k hj)
  have seq := carryAt (σ:=three s j Y) (a:=seqFormula (0:Fin 3) 1 2) k hist
  rw [SetArithmetic.three_map] at seq
  have seq' := descend (a:=seqFormula (0:Fin 3) 1 2) (O.map k) .arrow (by decide +kernel)
    v vr (pad rp (by decide)) seq
  have hz' := lower B u vr rq (carryMem k hz)
  have ord' := carry k ord
  rw [Order.Compose.renOrd] at ord'
  exact (h.map k).noDenial (E.map k) (O.map k) B (carryPair k pair)
    (carry k zero) (uniq.map k) vr ord' (carryCheck k cj) (carryCheck k cy)
    (pad len (by decide)) (pad seq' (by decide +kernel)) (pad hz' (by decide)) no

/-- The universal ranges over arbitrary names for entries, including names
created after the ground bound. -/
theorem historySubsetTight (h : Bounds Γ w I X B V H L)
    (E : Order.EqEnv Γ) (O : Force.Preorder Γ w) (A : Foundation.Data Γ w)
    (pair : Order.pairLaw n ∈ Γ) (zero : Pf Γ (ex (empty 0)) 512)
    (uniq : Decide.CheckUnique.Small Γ) (vp : Pf Γ (Force.valid w p) 512)
    (ord : Pf Γ (ordinalFormula I) 24)
    (cj : Pf Γ (checkAt J I) 512) (cy : Pf Γ (checkAt Y X) 512)
    (hj : Pf Γ (memAt w p j J) (2^245))
    (hist : Pf Γ (History w p j Y s) (2^245)) :
    Pf Γ (tr p w.carrier w.order (two s V) (sub 0 1)) (2^248+2^245+7000) := by
  unfold sub
  refine pad (d:=2^248+2^245+6016+10+4) ?_ (by decide)
  apply introEvery (by decide +kernel)
  intro m Δ f k z
  apply introAt _ (by decide +kernel)
  intro l Θ g t q vq qp hit
  have kt := comp k t
  have ord' := carry kt ord
  rw [Order.Compose.renOrd] at ord'
  have seq := carryAt (σ:=three s j Y) (a:=seqFormula (0:Fin 3) 1 2) kt hist
  rw [SetArithmetic.three_map] at seq
  have hz := toMember (w:=w.map (g ∘ f)) hit
  have m := (h.map kt).intoAt (E.map kt) (O.map kt) (A.map kt) (carryPair kt pair)
    (carry kt zero) (uniq.map kt) (carryValid kt vp) ord' (carryCheck kt cj) (carryCheck kt cy)
    (carryMem kt hj) seq (pad vq (by decide)) (pad qp (by decide)) hz
  exact fromMember (w:=w.map (g ∘ f)) (σ:=g ∘ Fin.cases z (f ∘ two s V)) m

theorem historySubset (h : Bounds Γ w I X B V H L)
    (E : Order.EqEnv Γ) (O : Force.Preorder Γ w) (A : Foundation.Data Γ w)
    (pair : Order.pairLaw n ∈ Γ) (zero : Pf Γ (ex (empty 0)) 512)
    (uniq : Decide.CheckUnique.Small Γ) (vp : Pf Γ (Force.valid w p) 512)
    (ord : Pf Γ (ordinalFormula I) 24)
    (cj : Pf Γ (checkAt J I) 512) (cy : Pf Γ (checkAt Y X) 512)
    (hj : Pf Γ (memAt w p j J) (2^245))
    (hist : Pf Γ (History w p j Y s) (2^245)) :
    Pf Γ (tr p w.carrier w.order (two s V) (sub 0 1)) (2^249) := by
  exact pad (h.historySubsetTight E O A pair zero uniq vp ord cj cy hj hist) (by decide)

/-- The normal form, membership in its ground bound, and forced equality
are obtained at once, with the input head unchanged. -/
theorem normalizeHistoryTight (h : Bounds Γ w I X B V H L)
    {rules : List GroundRules.Rule} (ready : GroundRules.Ready Γ rules)
    (paid : rows.rule ∈ rules)
    (E : Order.EqEnv Γ) (O : Force.Preorder Γ w) (A : Foundation.Data Γ w)
    (pair : Order.pairLaw n ∈ Γ) (zero : Pf Γ (ex (empty 0)) 512)
    (uniq : Decide.CheckUnique.Small Γ) (vp : Pf Γ (Force.valid w p) 512)
    (ord : Pf Γ (ordinalFormula I) 24)
    (cj : Pf Γ (checkAt J I) 512) (cy : Pf Γ (checkAt Y X) 512)
    (hj : Pf Γ (memAt w p j J) (2^245))
    (hist : Pf Γ (History w p j Y s) (2^245))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ z, Sheet Δ (w.map f) (f p) (f s) (f V) (f H) z →
        Pf Δ (.mem z (f L)) 513 →
        Pf Δ (eqAt (w.map f) (f p) (f s) z) (2^248+2^245+7027) →
        Pf Δ .bot e) : Pf Γ .bot (e+96) :=
  h.normalize ready paid E O A pair vp
    (h.historySubsetTight E O A pair zero uniq vp ord cj cy hj hist) go

theorem normalizeHistory (h : Bounds Γ w I X B V H L)
    {rules : List GroundRules.Rule} (ready : GroundRules.Ready Γ rules)
    (paid : rows.rule ∈ rules)
    (E : Order.EqEnv Γ) (O : Force.Preorder Γ w) (A : Foundation.Data Γ w)
    (pair : Order.pairLaw n ∈ Γ) (zero : Pf Γ (ex (empty 0)) 512)
    (uniq : Decide.CheckUnique.Small Γ) (vp : Pf Γ (Force.valid w p) 512)
    (ord : Pf Γ (ordinalFormula I) 24)
    (cj : Pf Γ (checkAt J I) 512) (cy : Pf Γ (checkAt Y X) 512)
    (hj : Pf Γ (memAt w p j J) (2^245))
    (hist : Pf Γ (History w p j Y s) (2^245))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ z, Sheet Δ (w.map f) (f p) (f s) (f V) (f H) z →
        Pf Δ (.mem z (f L)) 513 →
        Pf Δ (eqAt (w.map f) (f p) (f s) z) (2^249+27) →
        Pf Δ .bot e) : Pf Γ .bot (e+96) :=
  h.normalize ready paid E O A pair vp
    (h.historySubset E O A pair zero uniq vp ord cj cy hj hist) go

end Bounds
end Q5Bounds.Frontend.SetProof.HeadForcing.Normal
end
