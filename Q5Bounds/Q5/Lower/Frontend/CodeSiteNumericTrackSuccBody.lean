import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackSuccSlot
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEmitPush
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEmitVariables
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericPure

/-! # Successor elimination under a fresh existential binder -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename three)
open Strong (Pf K pad carry ap get extra)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open GraphKit (depth depth_rename)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Row.Rejection.Trail (Fits done)
open private Line.rename_plus Line.rename_number Line.rename_num Line.rename_pair Line.rename_ex Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {a u v w t i j x y z o r W N H D A R U T p b c σ τ τ' h j' r' z' u' : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
attribute [local irreducible] combined Rest.rest
open Least (someIn)
open Row.MP (sat satMap satDepth)
open Row.MP.Witness.Reach (Base)
open Row.MP.Tag (mapPair mapLit)
open GraphKit (depth_and depth_ex)
open GuardRewrite (Bi)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {Q : HF.Formula n}

open MatrixEval (E)
open Q5Bounds.Choice.Relativize (rel)
open SetArithmetic (two)
open private MatrixEval.RejectRoot.Numeric.Emit.pure
  MatrixEval.RejectRoot.Numeric.Emit.neg MatrixEval.RejectRoot.Numeric.Emit.ex
  MatrixEval.RejectRoot.Numeric.Emit.conj from Q5Bounds.Q5.Lower.RootMatch
variable {η : Nat → Fin n} {α β : E} {P : HF.Formula n} {p' h' : Fin n}

theorem shiftTracks (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem τ (s 2)) 0) (arg : Pf Γ (.mem a (s 2)) 0)
    (ord : Pf Γ (ordered a τ τ') 0) (fresh : Pf Γ (.mem τ' (s 2)) 0)
    (tr : Pf Γ (Tracks (s 2) (s 4) σ τ N w r) 0)
    (one : Pf Γ (numeralF o 1) 0) (sum : Pf Γ (plus r o r') 0) :
    Pf Γ (Tracks (s 2) (s 4) σ τ' N w r') (2^235+2^226) := by
  have step := Row.Rejection.Probe.Calc.readSucc B.basis sum (pad one (by decide))
  let P := successor r r'
  have h := pushTracks (B.map (Force.addContext Γ P)) add (extra P live) (extra P arg)
    (extra P ord) (extra P fresh) (extra P tr) (r':=r') (get List.mem_cons_self)
  exact pad (h.inlineProof step) (by decide)

theorem meaningAnd (B : Tag.Supplied Γ G s Λ) (live : Pf Γ (.mem τ (s 2)) 0)
    (l : Meaning Γ (s 2) (s 3) τ η α P d) (r : Meaning Γ (s 2) (s 3) τ η β Q e) :
    Meaning Γ (s 2) (s 3) τ η (MatrixEval.RejectRoot.Numeric.Emit.conj α β)
      (andF P Q) (max (2^233) (max d e) + 4000) := by
  have bot := Meaning.bottom (D:=s 3) (η:=η) B.basis B.ground live
  have app {α β P Q d e} (a : Meaning Γ (s 2) (s 3) τ η α P d)
      (b : Meaning Γ (s 2) (s 3) τ η β Q e) := Meaning.arrow B.basis B.ground live a b
  exact (app (app l (app r bot)) bot).raise (by omega)

def succBody := MatrixEval.RejectRoot.Numeric.Emit.conj (.var 18)
  (MatrixEval.RejectRoot.Numeric.Emit.pure (two (.lit 0)
    (MatrixEval.Table.plus (.var 20) (.lit 1))) (successor 0 1))

theorem successorBody (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem τ (s 2)) 0) (arg : Pf Γ (.mem a (s 2)) 0)
    (ord : Pf Γ (ordered a τ τ') 0) (fresh : Pf Γ (.mem τ' (s 2)) 0)
    (tr : Pf Γ (Tracks (s 2) (s 4) σ τ N w r) 0)
    (child : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w x u) 0)
    (v : Pf Γ (variableValue (s 2) (s 4) τ z y) 0)
    (a₀ : Index.Emit.SuccFields Γ (s 2) H η r x z p r' z' o h' p') :
    Meaning Γ (s 2) (s 3) τ' η succBody (andF (.eq a u)
      (rel (successor 0 1) (s 2) (two a y))) (2^236+4000) := by
  have h := headValue B add live arg ord fresh a₀.nw a₀.zero
  have t := shiftTracks B add live arg ord fresh tr a₀.one a₀.sum
  have l := slotAnswer (η:=η) (k:=18) B child fresh a₀.nr a₀.nw a₀.child a₀.nh a₀.key a₀.row t h
  exact meaningAnd B fresh l (readPure B add fresh (successor 0 1)
    (alignedChild (η:=η) B add live arg ord fresh a₀.target v))
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
