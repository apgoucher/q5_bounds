import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureMoves
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionCross
import Q5Bounds.Q5.Lower.Frontend.ForcingSignedTests

/-! # Moving the checked cardinal and the graph in one comparison

The check test identifies the graph image of a specified check of κ with
the chosen check of λ. This supplies the third entry of the bijection tuple.
The other two entries are the actual image of the function graph and a
fixed name from the critical level. -/
set_option pp.maxSteps 1700
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf T Site named get ap pad carry comp carryValid carryEdge carryTr tr edge checkAt)
open Atoms.EqLogic (memAt eqAt carryEq)
open Foundation (carryMem)
open Measure.Pinned (targetSite validAt)
open Prepared.Bearing.HeadSite (expanded)

open GraphKit.Orders (edgeF)
open Order.Compose.Joint.Ordinals
open Measure.Pinned (sourceSite)
open Measure.Pinned.Signed (Tags payload belowImage)
open Source.Forcing.Realize (checkTest)
open Prepared.Bearing.HeadSite (graphSlots)
open Checked.Card (bij)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Prepared.Bearing.HeadSite.Five.Arrows Prepared.Bearing.HeadSite.Five.arrows
    Prepared.Bearing.HeadSite.Five.Arrows.first
  from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseGraph
open private runAt atThree atLinks
  from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionCross
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {W M L S H x y k l z R J p : Fin n}

def Boxes (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n},
    Force.extend α (expanded (target (site Ω))) Γ →
    ∀ {W M L S}, Domain Γ α W M L S → ∀ {d : Nat},
    (∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ H, Tags Δ (f (α 5)) H (10*T) → Pf Δ (.mem (f S) H) (10*T) → Pf Δ .bot d) →
    Pf Γ .bot (max d (18*T)+2*T)

private theorem checkExact (k x : Fin n) :
    payload checkTest k x x x = checkAt k x := by
  rw [payload,checkTest,Line.rename_comp,SetArithmetic.three_map]
  rfl

attribute [local irreducible] Force.tr Force.checkAt

private theorem firstArrow (e : Force.extend α (expanded (target (site Ω))) Γ) :
    Pf Γ (entry (α 5) (α 6) (α 8)) (10*T+30) := by
  have h := carry e (Prepared.Bearing.HeadSite.full _)
  rw [Line.rename_comp] at h
  let P := rename (α ∘ graphSlots) Prepared.Bearing.matrix
  have a := Prepared.Bearing.HeadSite.Five.arrows (j:=α ∘ graphSlots)
    (get (Γ:=P :: Γ) List.mem_cons_self)
  exact pad ((Prepared.Bearing.HeadSite.Five.Arrows.first a).inlineProof h) (by decide)

private theorem checkUnique {Λ : List (HF.Formula 1)}
    (e : Force.extend α (expanded (setupTheory Λ)) Γ) (E : Order.EqEnv Γ) :
    Decide.CheckUnique.Small Γ := by
  have c := (headClosed (setupTheory Λ)).map e
  have ax : closedAtInput Decide.CheckUnique.ax ∈ setupTheory Λ :=
    inductionKept (.tail _ (numbersKept List.mem_cons_self))
  exact fun {_ _ _} j => Decide.CheckUnique.derive E (c _ (setupExt Λ)) (c _ ax) j

private theorem agree (E : Order.EqEnv Γ) (uq : Decide.CheckUnique.Small Γ)
    (j : Pf Γ (entry x k y) 0)
    (a : Pf Γ (checkAt y z) (10*T+30+(122+2*2^16)))
    (b : Pf Γ (checkAt l z) 512) : Pf Γ (entry x k l) (12*T) := by
  let P := checkAt y z
  have i := Force.addContext Γ P
  have eq := uq i z y l (get List.mem_cons_self) (Order.extra P b)
  have c := (E.push P).substitute (m:=3) (entry 0 1 2) (by decide)
    (three x k y) (three x k l) (d:=2^244)
    (Fin.cases (pad ((E.push P).refl x) (by decide))
      (Fin.cases (pad ((E.push P).refl k) (by decide)) (Fin.cases eq fun i => i.elim0)))
  have out : Pf (P :: Γ) (entry x k l) (T+600) :=
    pad (ap c (Order.extra P j)) (by decide)
  exact pad (out.inlineProof a) (by decide)

private theorem checkAtBox (e : Force.extend α (expanded (target (site Ω))) Γ)
    (t : Tags Γ (α 5) H (10*T)) (ls : Pf Γ (.mem S H) (10*T))
    (m : Pf Γ (.mem k S) T)
    (ck : Pf Γ (checkAt k (α 6)) 512) (cl : Pf Γ (checkAt l (α 8)) 512) :
    Pf Γ (entry (α 5) k l) (13*T) := by
  have mk := t.box.below ls (pad m (by decide))
  obtain ⟨Y,im⟩ := t.witness
  have img := belowImage (pad t.down (by decide)) (pad im (by decide)) mk
  let B := entry (α 5).succ k.succ 0
  have i := Order.added B Γ
  have j : Pf (B :: Γ.map (rename Fin.succ)) B 0 := get List.mem_cons_self
  have first' := carry i (firstArrow e)
  have start : Pf Γ (payload checkTest k (α 6) (α 6) (α 6)) 512 := by
    rw [checkExact]; exact ck
  have inp := carry i start
  rw [Measure.Pinned.Signed.renPayload] at inp
  have yes := t.tableTests.2.2.2 i (d:=10*T+30) (x:=k.succ) (x':=0)
    (y:=(α 6).succ) (z:=(α 6).succ) (w:=(α 6).succ)
    (y':=(α 8).succ) (z':=(α 8).succ) (w':=(α 8).succ)
    (by decide) (carry i mk) (pad j (by decide)) first' first' first' (pad inp (by decide))
  rw [checkExact] at yes
  have E := t.box.eqs.map i
  have uq : Decide.CheckUnique.Small (B :: Γ.map (rename Fin.succ)) := fun {_ _ _} j => checkUnique (comp e i) E j
  have right := agree E (fun {_ _ _} j => uq j) j yes (Decide.carryCheck i cl)
  exact pad (img.exE (q:=entry (α 5) k l) right (of_decide_eq_true rfl)
    (of_decide_eq_true rfl)) (by decide)

theorem Boxes.checkEdge (b : Boxes Ω)
    (e : Force.extend α (expanded (target (site Ω))) Γ)
    (a : Domain Γ α W M L S) (m : Pf Γ (.mem k S) T)
    (ck : Pf Γ (checkAt k (α 6)) 512) (cl : Pf Γ (checkAt l (α 8)) 512) :
    Pf Γ (entry (α 5) k l) (21*T) := by
  let P := (entry (α 5) k l).imp .bot
  have i := Force.addContext Γ P
  have bad : Pf (P :: Γ) .bot (max (13*T+1) (18*T)+2*T) := by
    refine b (comp e i) (a.map i) ?_
    intro m₁ Δ f j H t ls
    have h := comp i j
    have eq := checkAtBox (comp e h) t ls (carry h m)
      (Decide.carryCheck (f:=f ∘ id) h ck) (Decide.carryCheck (f:=f ∘ id) h cl)
    exact ap (carry j (get (u:=P) (d:=0) List.mem_cons_self)) eq
  exact bad.impI.classical.enlarge (of_decide_eq_true rfl) (by decide)

def Images (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n},
    Force.extend α (expanded (target (site Ω))) Γ →
    ∀ {W M A S}, Domain Γ α W M A S → ∀ {D},
      Pf Γ (Order.describes edgeF D (α 9)) 0 →
      ∀ (σ τ : Fin 3 → Fin n) (u : HF.Formula 3), (u = row ∨ u = Force.N bound ∨ u = bij) →
      (∀ i, Pf Γ (.mem (σ i) S) T) → (∀ i, Pf Γ (entry (α 5) (σ i) (τ i)) T) →
      Pf (Measure.Pinned.linked Γ (sourceSite α D S) (α 5))
        (Measure.Pinned.atImages (sourceSite α D S) (targetSite α) (α 5) σ τ u) (220*T)

def DownBij (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n},
    Force.extend α (expanded (target (site Ω))) Γ →
    ∀ {W M A S}, Domain Γ α W M A S → ∀ {D p c},
      Pf Γ (Order.describes edgeF D (α 9)) 0 → Literal.Point Γ α p c →
      ∀ σ : Fin 3 → Fin n, (∀ i, Pf Γ (.mem (σ i) S) T) →
      Pf Γ (tr (targetSite α) p σ bij) (34*T) →
      Pf Γ (tr (sourceSite α D S) c σ bij) (242*T)

theorem Images.collection (h : Images Ω) (e : Force.extend α (expanded (target (site Ω))) Γ)
    (a : Domain Γ α W M L S) {D} (desc : Pf Γ (Order.describes edgeF D (α 9)) 0)
    (σ τ : Fin 3 → Fin n) (u : HF.Formula 3) (ok : u = row ∨ u = Force.N bound)
    (live : ∀ i, Pf Γ (.mem (σ i) S) T) (links : ∀ i, Pf Γ (entry (α 5) (σ i) (τ i)) T) :
    Pf (Measure.Pinned.linked Γ (sourceSite α D S) (α 5))
      (Measure.Pinned.atImages (sourceSite α D S) (targetSite α) (α 5) σ τ u) (220*T) :=
  h e a desc σ τ u (ok.imp_right Or.inl) live links

private theorem forwardBij (paid : Payment Ω) (images : Images Ω) (down : DownBij Ω)
    (e : Force.extend α (expanded (target (site Ω))) Γ) (a : Domain Γ α W M L S)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (pin : Pf Γ (edge (targetSite α) p (α 13)) (4*T))
    (nr : Pf Γ (.mem R S) T) (nx : Pf Γ (.mem x S) T) (nk : Pf Γ (.mem k S) T)
    (jr : Pf Γ (entry (α 5) R J) T) (jx : Pf Γ (entry (α 5) x x) T)
    (jk : Pf Γ (entry (α 5) k l) T)
    (yes : Pf Γ (tr (targetSite α) p (three R x k) bij) (34*T)) :
    Pf Γ (tr (targetSite α) p (three J x l) bij) (250*T) := by
  refine pad (runAt (d:=242*T+74) e paid a vp pin (by decide +kernel) ?_) (by decide)
  intro m Δ f i D c desc q link
  have e' := comp e i
  have a' := a.map i
  have h := Force.carryTr i yes
  rw [SetArithmetic.three_map] at h ⊢
  have live : ∀ v, Pf Δ (.mem (three (f R) (f x) (f k) v) (f S)) T :=
    atThree (x:=f R) (y:=f x) (z:=f k) (Q:=fun t => Pf Δ (.mem t (f S)) T)
      (carry i nr) (carry i nx) (carry i nk)
  have links : ∀ v, Pf Δ (entry (f (α 5)) (three (f R) (f x) (f k) v)
      (three (f J) (f x) (f l) v)) T :=
    atLinks (x:=f R) (y:=f x) (z:=f k) (x':=f J) (y':=f x) (z':=f l)
      (carry i jr) (carry i jx) (carry i jk)
  have old := down e' a' desc q _ live h
  have sets := images e' a' desc _ _ bij (Or.inr (Or.inr rfl)) live links
  exact forwardOfImages (a:=bij) (R:=D) (S:=f S) (x:=f p) (c:=c)
    (σ:=three (f R) (f x) (f k)) (τ:=three (f J) (f x) (f l))
    (k:=220*T) (h:=242*T) (oldHead e') (paidCollection Ω) (pad desc (by decide))
    q.live link q.cut sets (by decide +kernel) (by decide) (by decide) (by decide) old

theorem Images.bijection (images : Images Ω) (paid : Payment Ω) (boxes : Boxes Ω)
    (down : DownBij Ω) : Checked.Card.Bijection Ω := by
  intro n Γ α e W M A S a p R x J k l vp pin r s t j fx _ ck _ cl yes
  have arrow := boxes.checkEdge e a t ck cl
  let P := entry (α 5) k l
  have i := Force.addContext Γ P
  have b := forwardBij (R:=R) (x:=x) (k:=k) (J:=J) (l:=l) (p:=p)
    paid images down (comp e i) (a.map i) (Order.extra P vp) (Order.extra P pin)
    (Order.extra P r) (Order.extra P s) (Order.extra P t) (Order.extra P j)
    (Order.extra P fx) (get List.mem_cons_self) (Order.extra P yes)
  exact pad (b.inlineProof arrow) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross
end
