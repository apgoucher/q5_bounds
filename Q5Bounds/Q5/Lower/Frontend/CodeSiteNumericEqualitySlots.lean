import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEqualityMeaning
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEmitRequests
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEmitInitial

/-! # Reading both terms after introducing the same witness -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename three)
open Strong (Pf K pad carry ap get extra fit room)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open GraphKit (depth depth_rename depth_and depth_ex)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Row.MP.Witness.Reach (Base)
open Row.MP (sat satDepth satMap)
open Row.Rejection.Trail (Fits done)
open HistoryAgreement.Graph (Ground)
open private Line.rename_number Line.rename_num Line.rename_pair
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {N H U D a b u v w t i j x y z o p q σ : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
attribute [local irreducible] combined Rest.rest

open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Source.Forcing.Arithmetic.Test (tagged)
open GuardRewrite (Bi)
open Row.MP.Tag (mapPair mapTag mapLit)
open Row.Rejection.Term (tripleMap)
open Least (someIn)
variable {τ T h c l r R Y Z : Fin n}

open MatrixEval (E)
open Index.Emit (Value)
open Q5Bounds.Choice.Relativize (rel)
open private MatrixEval.RejectRoot.Numeric.Emit.pure
  MatrixEval.RejectRoot.Numeric.Emit.shift
  from Q5Bounds.Q5.Lower.RootMatch
variable {η : Nat → Fin n} {ρ : Fin k → E} {μ : Fin k → Fin n}
  {α β : E} {e : Nat}

open private MatrixEval.RejectRoot.Numeric.Emit.ex MatrixEval.RejectRoot.Numeric.Emit.conj
  from Q5Bounds.Q5.Lower.RootMatch
open private Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {w' x' h' o' z' r' u' τ' : Fin n}

open Index.Emit (AtOne)
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock

theorem trackOne (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem σ (s 2)) 0) (arg : Pf Γ (.mem a (s 2)) 0)
    (ord : Pf Γ (ordered a σ τ) 0) (fresh : Pf Γ (.mem τ (s 2)) 0)
    (zero : Pf Γ (numeralF w 0) 0) (one : Pf Γ (numeralF o 1) 0)
    (assigned : Pf Γ (Assigned (combined Rest.rest) (s 4) σ N w y) 0) :
    Pf Γ (Tracks (s 2) (s 4) σ τ N w o) (2^235+10100) := by
  rw [numeralF,numeralF] at one
  refine pad (Row.Unary.Alignment.takeBoth (d:=2^235+10000) one (of_decide_eq_true rfl)
    ((tracksSize ..).trans (by decide)) ?_) (by decide)
  intro Δ e nil step
  have ord' := carry e ord
  have asn := carry e assigned
  rw [Order.renameOrdered] at ord'
  rw [assignedMap] at asn
  have z : Pf Δ (numeralF 0 0) 0 := by rw [numeralF];exact nil
  have init := initialTracks (B.map e) (mapLit e zero) z asn
  let R := Tracks (s 2).succ (s 4).succ σ.succ σ.succ N.succ w.succ 0
  let C := B.map (Force.comp e (Force.addContext Δ R))
  have t := pushTracks C add (extra R (carry e live)) (extra R (carry e arg)) (extra R ord')
    (extra R (carry e fresh)) (σ:=σ.succ) (N:=N.succ) (w:=w.succ)
    (get List.mem_cons_self) (extra R step)
  rw [tracksMap]
  exact pad (t.inlineProof init) (by decide)

theorem oneSlot (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem σ (s 2)) 0) (arg : Pf Γ (.mem a (s 2)) 0)
    (ord : Pf Γ (ordered a σ τ) 0) (fresh : Pf Γ (.mem τ (s 2)) 0)
    (zero : Pf Γ (numeralF w 0) 0)
    (assigned : Pf Γ (Assigned (combined Rest.rest) (s 4) σ N w y) 0)
    (child : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w x u) 0)
    (row : AtOne Γ H x (η k) o z h) :
    Meaning Γ (s 2) (s 3) τ η (.var k) (.eq a u) (2^236) := by
  have tr := trackOne B add live arg ord fresh zero row.one assigned
  have val := headValue B add live arg ord fresh row.nz row.zero
  exact (slotAnswer (η:=η) (k:=k) B child fresh row.no' row.nz row.np row.nh row.pr row.row tr val).raise
    (by decide)

theorem equalStatus (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem σ (s 2)) 0) (lu : Pf Γ (.mem u (s 2)) 0)
    (zw : Pf Γ (numeralF w 0) 0) (zw' : Pf Γ (numeralF w' 0) 0)
    (asn : Pf Γ (Assigned (combined Rest.rest) (s 4) σ N w y) 0)
    (asn' : Pf Γ (Assigned (combined Rest.rest) (s 4) σ N w' y) 0)
    (child : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w x u) 0)
    (child' : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w' x' v) 0)
    (l : AtOne Γ H x (η 18) o z h) (r : AtOne Γ H x' (η 19) o' z' h')
    (val : Value Γ (s 2) η Index.Emit.equalCode p) (eq : Pf Γ (.eq p b) (2^228)) :
    Bi Γ (sat (s 2) (s 3) b σ) (.eq u v) K (2^236+20000) := by
  have both := equalMeaning (η:=η) (α:=.var 18) (β:=.var 19) (d:=2^236)
      (v:=v) B live lu (by
    intro m Δ f e a τ arg ord fresh
    have va := carry e asn
    have va' := carry e asn'
    have t := carry e child
    have t' := carry e child'
    rw [assignedMap] at va va'
    rw [emissionMap] at t t'
    exact ⟨oneSlot (η:=f ∘ η) (k:=18) (B.map e) add (carry e live) arg ord fresh
        (mapLit e zw) va t (l.map e),
      oneSlot (η:=f ∘ η) (k:=19) (B.map e) add (carry e live) arg ord fresh
        (mapLit e zw') va' t' (r.map e)⟩)
  have a := both.read (Force.sameContext Γ) val (of_decide_eq_true rfl)
  rw [renameId] at a
  have h := satCong (D:=s 3) (U:=s 2) (σ:=σ) B.basis (pad eq (by decide))
  exact (Tag.bridge h.symm a (by rw [satDepth];decide)
    (by rw [satDepth];decide) (of_decide_eq_true rfl)).pad (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
