import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEqualitySlots
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackZeroLive

/-! # Initial tracking from the actual lookup table

An arbitrary live stack need not itself denote a numerical stack. The
term table nevertheless gives every numerical index a live value, which
can occupy both sides of the tracking relation.
-/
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

open private initialSum from Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEmitInitial
open private Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

private theorem atZero (B : Tag.Supplied Γ G s Λ)
    (zero : Pf Γ (numeralF w 0) 0) (zero' : Pf Γ (numeralF z 0) 0)
    (li : Pf Γ (.mem i (s 2)) 0) (ni : Pf Γ (number i) 0)
    (lv : Pf Γ (.mem v (s 2)) 0) (val : Pf Γ (variableValue (s 2) (s 4) σ i v) 0) :
    Pf Γ (trackEntry (s 2) (s 4) σ σ i w z) 9000 := by
  have l := initialSum B.basis (pad ni (by decide)) zero
  have r := initialSum B.basis (pad ni (by decide)) zero'
  have out : Fits Γ (trackEntry (s 2) (s 4) σ σ i w z) 9000 := by
    unfold trackEntry Least.someIn
    apply Fits.pad (d:=_)
    · apply Fits.some i
      simp only [Line.rename_and,Line.rename_ex,trackAtMap,rename]
      apply Fits.and (done li)
      apply Fits.some i
      simp only [Line.rename_and,Line.rename_ex,trackAtMap,rename]
      apply Fits.and (done li)
      apply Fits.some v
      simp only [Line.rename_and,trackAtMap,rename]
      exact (done lv).and ((done ni).and ((done ni).and ((done l).and
        ((done r).and ((done val).and (done val))))))
    · decide
  exact out ((trackEntrySize ..).trans (by decide))

theorem startTracks (B : Tag.Supplied Γ G s Λ) (paid : Row.Rejection.Term.law ∈ Λ)
    (live : Pf Γ (.mem σ (s 2)) 0) (nN : Pf Γ (number N) 0)
    (zero : Pf Γ (numeralF w 0) 0) (zero' : Pf Γ (numeralF z 0) 0) :
    Pf Γ (Tracks (s 2) (s 4) σ σ N w z) (2^233) := by
  let L := HF.Formula.mem (0 : Fin (n+1)) (s 2).succ
  let M := HF.Formula.mem (0 : Fin (n+1)) N.succ
  let f := Force.comp (Strong.bind Γ L) (Force.addContext (L :: Γ.map (rename Fin.succ)) M)
  let Δ := M :: L :: Γ.map (rename Fin.succ)
  let R := trackEntry (s 2).succ (s 4).succ σ.succ σ.succ 0 w.succ z.succ
  have q : Pf Δ M 0 := get List.mem_cons_self
  have ni := (B.map f).ground.childNumber (pad (Row.MP.numMap f nN) (by decide))
    (pad q (by decide))
  let P := number (0 : Fin (n+1))
  let h := Force.comp f (Force.addContext Δ P)
  have nx : Pf (P::Δ) P 0 := get List.mem_cons_self
  have l : Pf (P::Δ) L 0 := get (.tail _ (.tail _ List.mem_cons_self))
  have t : Pf (P::Δ) R (max 9000 (2^232)+2^230+20000) := by
    apply withVariable (B.map h) paid (carry h live) nx ((trackEntrySize ..).trans (by decide))
    intro m Θ g e v lv val
    rw [trackEntryMap]
    let r := Force.comp h e
    have lz := mapLit r zero
    have rz := mapLit r zero'
    exact atZero (B.map r) lz rz (carry e l)
      (Row.MP.numMap e nx) lv val
  exact pad ((done (t.inlineProof ni)).imp.imp.all ((tracksSize ..).trans (by decide))) (by decide)

open Index.Emit (AtOne)
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock

theorem trackOneAt (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ) (paid : Row.Rejection.Term.law ∈ Λ)
    (live : Pf Γ (.mem σ (s 2)) 0) (arg : Pf Γ (.mem a (s 2)) 0)
    (ord : Pf Γ (ordered a σ τ) 0) (fresh : Pf Γ (.mem τ (s 2)) 0)
    (zero : Pf Γ (numeralF w 0) 0) (one : Pf Γ (numeralF o 1) 0)
    (nN : Pf Γ (number N) 0) :
    Pf Γ (Tracks (s 2) (s 4) σ τ N w o) (2^235+2^233+100) := by
  rw [numeralF,numeralF] at one
  refine pad (Row.Unary.Alignment.takeBoth (d:=2^235+2^233) one (of_decide_eq_true rfl)
    ((tracksSize ..).trans (by decide)) ?_) (by decide)
  intro Δ e nil step
  have ord' := carry e ord
  rw [Order.renameOrdered] at ord'
  have z : Pf Δ (numeralF 0 0) 0 := by rw [numeralF];exact nil
  have init := startTracks (B.map e) paid (carry e live) (Row.MP.numMap e nN) (mapLit e zero) z
  let R := Tracks (s 2).succ (s 4).succ σ.succ σ.succ N.succ w.succ 0
  let C := B.map (Force.comp e (Force.addContext Δ R))
  have t := pushTracks C add (extra R (carry e live)) (extra R (carry e arg)) (extra R ord')
    (extra R (carry e fresh)) (σ:=σ.succ) (N:=N.succ) (w:=w.succ)
    (get List.mem_cons_self) (extra R step)
  rw [tracksMap]
  exact pad (t.inlineProof init) (by decide)

theorem oneSlotAt (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ) (paid : Row.Rejection.Term.law ∈ Λ)
    (live : Pf Γ (.mem σ (s 2)) 0) (arg : Pf Γ (.mem a (s 2)) 0)
    (ord : Pf Γ (ordered a σ τ) 0) (fresh : Pf Γ (.mem τ (s 2)) 0)
    (zero : Pf Γ (numeralF w 0) 0)
    (nN : Pf Γ (number N) 0)
    (child : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w x u) 0)
    (row : AtOne Γ H x (η k) o z h) :
    Meaning Γ (s 2) (s 3) τ η (.var k) (.eq a u) (2^236) := by
  have tr := trackOneAt B add paid live arg ord fresh zero row.one nN
  have val := headValue B add live arg ord fresh row.nz row.zero
  exact (slotAnswer (η:=η) (k:=k) B child fresh row.no' row.nz row.np row.nh row.pr row.row tr val).raise
    (by decide)

theorem equalStatusAt (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ) (paid : Row.Rejection.Term.law ∈ Λ)
    (live : Pf Γ (.mem σ (s 2)) 0) (lu : Pf Γ (.mem u (s 2)) 0)
    (zw : Pf Γ (numeralF w 0) 0) (zw' : Pf Γ (numeralF w' 0) 0)
    (nN : Pf Γ (number N) 0)
    (child : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w x u) 0)
    (child' : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w' x' v) 0)
    (l : AtOne Γ H x (η 18) o z h) (r : AtOne Γ H x' (η 19) o' z' h')
    (val : Value Γ (s 2) η Index.Emit.equalCode p) (eq : Pf Γ (.eq p b) (2^228)) :
    Bi Γ (sat (s 2) (s 3) b σ) (.eq u v) K (2^236+20000) := by
  have both := equalMeaning (η:=η) (α:=.var 18) (β:=.var 19) (d:=2^236)
      (v:=v) B live lu (by
    intro m Δ f e a τ arg ord fresh
    have nn := Row.MP.numMap e nN
    have t := carry e child
    have t' := carry e child'
    rw [emissionMap] at t t'
    exact ⟨oneSlotAt (η:=f ∘ η) (k:=18) (B.map e) add paid (carry e live) arg ord fresh
        (mapLit e zw) nn t (l.map e),
      oneSlotAt (η:=f ∘ η) (k:=19) (B.map e) add paid (carry e live) arg ord fresh
        (mapLit e zw') nn t' (r.map e)⟩)
  have a := both.read (Force.sameContext Γ) val (of_decide_eq_true rfl)
  rw [renameId] at a
  have h := satCong (D:=s 3) (U:=s 2) (σ:=σ) B.basis (pad eq (by decide))
  exact (Tag.bridge h.symm a (by rw [satDepth];decide)
    (by rw [satDepth];decide) (of_decide_eq_true rfl)).pad (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
