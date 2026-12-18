import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericCases
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeSep
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericBinderTail

/-! # Answering a bounded formula on the pushed stack

The sign is fixed before opening a child. A single witness gives one
entry. If every index gives that sign, use internal prefix induction to
put all the entries in one finite table, including at bound zero.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open GraphKit (depth)
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open Strong (Pf pad carry get K ap fit extra)
open Row.Rejection.Trail (Fits done)
open SetArithmetic (rename)
open private Line.rename_number Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Row.MP (sat numMap)
open Row.MP.Tag (mapPair mapLit)
open Prefix (packet)

namespace Truth
variable {n d j : Nat} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n}
    {Λ : List (HF.Formula 0)} {G : HF.Formula 1} {H N z y A S i a b p r u σ τ : Fin n}
    {value : Bool}
attribute [local irreducible] combined Rest.rest
local notation "sign" => Row.Propositional.signed

structure BodyRow (Γ : List (HF.Formula n)) (S H N z y p b : Fin n) (value : Bool) : Prop where
  nN : Pf Γ (number N) 0
  nz : Pf Γ (number z) 0
  zero : Pf Γ (numeralF z 0) 0
  ny : Pf Γ (number y) 0
  np : Pf Γ (number p) 0
  nb : Pf Γ (number b) 0
  label : Pf Γ (numeralF b (truthTag value)) 0
  source : Pf Γ (entryF 1 S N z y) 0
  target : Pf Γ (entryF 1 H z y p) 0

theorem BodyRow.map {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    (h : BodyRow Γ S H N z y p b value) (e : Force.extend f Γ Δ) :
    BodyRow Δ (f S) (f H) (f N) (f z) (f y) (f p) (f b) value :=
  ⟨numMap e h.nN,numMap e h.nz,mapLit e h.zero,numMap e h.ny,numMap e h.np,
    numMap e h.nb,mapLit e h.label,by simpa only [entryMap] using carry e h.source,
    by simpa only [entryMap] using carry e h.target⟩

variable (site : GrammarSite Γ G s Λ A H S) (body : BodyRow Γ S H N z y p b value)
include site body

theorem BodyRow.answer (nr : Pf Γ (number r) 0) (live : Pf Γ (.mem τ (s 2)) 0)
    (asn : Pf Γ (Assigned (combined Rest.rest) (s 4) τ N z r) d)
    (status : Pf Γ (sign value (sat (s 2) (s 3) p τ)) j) :
    Pf Γ (CanHit (combined Rest.rest) 1 y r b) (max d j + 8300) := by
  let P := Assigned (combined Rest.rest) (s 4) τ N z r
  have e := Force.addContext Γ P
  have g := Prefix.sizeGood.trans (show 330 ≤ 1000 by decide)
  have t := childSigns (termSize g) (site.book.ground.map e) (extra P site.law)
    (extra P body.nN) (extra P body.nz) (extra P body.zero) (extra P body.ny)
    (extra P body.np) (extra P nr) (extra P body.nb) (extra P body.source)
    (extra P body.target) (extra P live) (get List.mem_cons_self)
  have sm := signedSize g (s 2) (s 3) y p τ r b
  have h : Pf Γ (signed (combined Rest.rest) (s 2) (s 3) y p τ r b) (max d 8202+1) := by
    have a := assignedSize g (s 4) τ N z r
    apply (asn.cut t).enlarge _ (by omega)
    simp only [price,K,depth,id_eq]; omega
  have ok := fit (sm.trans (by decide))
  have bit := body.label
  cases value
  · exact pad (ap (ap (h.right ok) status) bit) (by omega)
  · exact pad (ap (ap (h.left ok) status) bit) (by omega)

/-- Only the body of the formula sees the new live assignment. Its
numerical code r stays unchanged when the live pair is constructed. -/
theorem BodyRow.atHead (live : Pf Γ (.mem σ (s 2)) 0) (ni : Pf Γ (number i) 0)
    (nr : Pf Γ (number r) 0)
    (step : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ τ, Pf Δ (.mem (f i) (f (s 2))) 0 → Pf Δ (.mem τ (f (s 2))) 0 →
        Pf Δ (ordered (f i) (f σ) τ) 0 →
        Pf Δ (Assigned (combined Rest.rest) (f (s 4)) τ (f N) (f z) (f r)) d ∧
        Pf Δ (sign value (sat (f (s 2)) (f (s 3)) (f p) τ)) j) :
    Pf Γ (CanHit (combined Rest.rest) 1 y r b) (max d j + 20000) := by
  let P := HF.Formula.mem i (s 2)
  have e := Force.addContext Γ P
  have l : Pf Γ P 513 := Row.Rejection.Term.inRegion site.book.ground (pad ni (by decide))
  have sm := canHitSize (Prefix.sizeGood.trans (by decide)) (k:=1) (by decide) y r b
  suffices v : Pf (P::Γ) (CanHit (combined Rest.rest) 1 y r b)
      (max (max d j + 8300) 10000 + 128) from pad (v.inlineProof l) (by omega)
  have li : Pf (P::Γ) P 0 := get List.mem_cons_self
  refine Tag.Scheme.withLivePair (d:=max d j + 8300) (site.book.ground.map e)
    li (extra P live) (sm.trans (by decide)) ?_
  intro m Δ f k τ lτ ord
  have K := Force.comp e k
  obtain ⟨asn,st⟩ := step K τ (carry k li) lτ ord
  rw [canHitMap]
  exact BodyRow.answer (site.map K) (body.map K) (numMap K nr) lτ asn st

/-- The two all-children cases of a bounded quantifier. The prefix
induction chooses one table after the sign has been fixed. -/
theorem BodyRow.every (live : Pf Γ (.mem σ (s 2)) 0)
    (na : AddSeed.Pf Γ (number a) 0) (nu : Pf Γ (number u) 0)
    (step : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ i r τ, Pf Δ (number i) 0 → Pf Δ (.mem i (f u)) 0 →
        Pf Δ (number r) 0 → Pf Δ (pairF i (f a) r) 0 →
        Pf Δ (.mem i (f (s 2))) 0 → Pf Δ (.mem τ (f (s 2))) 0 →
        Pf Δ (ordered i (f σ) τ) 0 →
        Pf Δ (Assigned (combined Rest.rest) (f (s 4)) τ (f N) (f z) r) d ∧
        Pf Δ (sign value (sat (f (s 2)) (f (s 3)) (f p) τ)) j) :
    Pf Γ (packet true y a u b) (max (max d j + 20000) (2^235)+20000) := by
  refine Prefix.withHits (d:=max d j + 20000) site.book site.reg.union site.reg.prefixes
    (AddSeed.pad na (by decide)) (pad nu (by decide)) ?_
  intro m Δ f k i r ni hi nr pr
  refine BodyRow.atHead (d:=d) (j:=j) (site.map k) (body.map k) (carry k live)
    (raise0 ni) (raise0 nr) ?_
  intro o Θ g l τ li lτ ord
  exact step (Force.comp k l) (g i) (g r) τ (numMap l (raise0 ni)) (carry l (raise0 hi))
    (numMap l (raise0 nr)) (mapPair l (raise0 pr)) li lτ ord

variable {Q : HF.Formula n} {e : Nat}

/-- One selected index settles a true existential or a false universal.
Open its table and supply the existential child law in the same scope. -/
theorem BodyRow.one (live : Pf Γ (.mem σ (s 2)) 0) (ni : Pf Γ (number i) 0)
    (nr : Pf Γ (number r) 0)
    (step : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ τ, Pf Δ (.mem (f i) (f (s 2))) 0 → Pf Δ (.mem τ (f (s 2))) 0 →
        Pf Δ (ordered (f i) (f σ) τ) 0 →
        Pf Δ (Assigned (combined Rest.rest) (f (s 4)) τ (f N) (f z) (f r)) d ∧
        Pf Δ (sign value (sat (f (s 2)) (f (s 3)) (f p) τ)) j)
    (hi : Pf Γ (.mem i u) 0) (pair : Pf Γ (pairF i a r) 0) (sq : depth Q ≤ 4000)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ W, Pf Δ (finite W) 0 → Pf Δ (accepts (combined Rest.rest) W) 0 →
      Pf Δ (Rest.children false W (f y) (f a) (f u) (f b)) 72 → Pf Δ (rename f Q) e) :
    Pf Γ Q (max (max d j + 21000) e + 300) := by
  have hit := BodyRow.atHead site body live ni nr step
  refine Prefix.unpack (e:=e) (Prefix.canChild pair hit) sq ?_
  intro m Δ f k W ft ok row
  suffices out : Fits Δ (Rest.children false W (f y) (f a) (f u) (f b)) 72 from
    go k W ft ok (out ((Rest.childrenSize ..).trans (by decide)))
  simp only [Rest.children, Bool.false_eq_true, ↓reduceIte]
  refine Fits.some (d:=60) (f i) ?_
  rw [Line.rename_and,Line.rename_number,Line.rename_and,rename,Rest.childMap]
  change Pf Δ (Rest.child W (f y) (f a) (f i) (f b)) 0 at row
  exact ((done (numMap k ni)).and ((done (carry k hi)).and (done row))).pad (by decide)

end Truth
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
