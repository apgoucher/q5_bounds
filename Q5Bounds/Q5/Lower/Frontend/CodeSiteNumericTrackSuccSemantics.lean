import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackSuccBody
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericMeaningAll
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGateSuccessor

/-! # Decoding the existential in a successor row -/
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

theorem meaningSome (B : Tag.Supplied Γ G s Λ) (live : Pf Γ (.mem τ (s 2)) 0)
    (q : HF.Formula (n+1))
    (child : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ x σ, Pf Δ (.mem x (f (s 2))) 0 → Pf Δ (ordered x (f τ) σ) 0 →
        Pf Δ (.mem σ (f (s 2))) 0 →
        Meaning Δ (f (s 2)) (f (s 3)) σ (f ∘ η) α (rename (Fin.cases x f) q) d) :
    Meaning Γ (s 2) (s 3) τ η (MatrixEval.RejectRoot.Numeric.Emit.ex α)
      (Least.refuteAll (s 2) q) (max (2^233) d+14000) := by
  have b := Meaning.bottom (D:=s 3) (η:=η) B.basis B.ground live
  refine (Meaning.arrow B.basis B.ground live
    (meaningAll (d:=max (2^233) d+2000) (α:=MatrixEval.RejectRoot.Numeric.Emit.neg α)
      B live (q.imp .bot) ?_) b).raise (by omega)
  intro m Δ f e x σ l o a
  have C := B.map e
  exact (Meaning.arrow C.basis C.ground a (child e x σ l o a)
    (Meaning.bottom C.basis C.ground a)).raise (by omega)

def succTest (U u y : Fin n) : HF.Formula (n+1) :=
  andF (.eq 0 u.succ) (rel (successor 0 1) U.succ (two 0 y.succ))

open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock

theorem successorMeaning (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem τ (s 2)) 0)
    (tr : Pf Γ (Tracks (s 2) (s 4) σ τ N w r) 0)
    (child : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w x u) 0)
    (v : Pf Γ (variableValue (s 2) (s 4) τ z y) 0)
    (a₀ : Index.Emit.SuccFields Γ (s 2) H η r x z p r' z' o h' p') :
    Meaning Γ (s 2) (s 3) τ η Index.Emit.succCode
      (Least.refuteAll (s 2) (succTest (s 2) u y)) (2^236+18000) := by
  refine meaningSome (η:=η) (α:=succBody) (d:=2^236+4000) B live (succTest (s 2) u y) ?_
  intro m Δ f e a σ' arg ord fresh
  have t := carry e tr
  have c := carry e child
  have j := carry e v
  rw [tracksMap] at t
  rw [emissionMap] at c
  rw [valueMap] at j
  rw [succTest,Line.rename_and,Tag.renameRel,SetArithmetic.two_map]
  exact successorBody (B.map e) add (carry e live) arg ord fresh t c j (a₀.map e)

theorem successorLaw (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem τ (s 2)) 0)
    (tr : Pf Γ (Tracks (s 2) (s 4) σ τ N w r) 0)
    (child : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w x u) 0)
    (lu : Pf Γ (.mem u (s 2)) 0) (suc : Pf Γ (successor u v) 0)
    (ly : Pf Γ (.mem y (s 2)) 0)
    (val : Pf Γ (variableValue (s 2) (s 4) τ z y) 0)
    (a₀ : Index.Emit.SuccFields Γ (s 2) H η r x z p r' z' o h' p') :
    Pf Γ (agreement (s 2) (s 4) (s 3) p τ z v) (2^236+20000) := by
  have sm : depth (Least.refuteAll (s 2) (succTest (s 2) u y)) ≤ 1000 := of_decide_eq_true rfl
  have sem := (successorMeaning B add live tr child val a₀).read (Force.sameContext Γ) a₀.out sm
  rw [renameId] at sem
  have link := satCong (D:=s 3) (U:=s 2) (σ:=τ) B.basis (pad a₀.eq (by decide))
  have m := Tag.bridge link.symm sem (by rw [satDepth];decide)
    (by rw [satDepth];decide) (sm.trans (by decide))
  have k := Tag.bridge m (withHead B lu ly suc)
    (by rw [satDepth];decide) (sm.trans (by decide)) (by rw [depth];decide)
  have j := Tag.bridge k (eqValue (v:=v) B live (pad val (by decide)))
    (by rw [satDepth];decide) (by rw [depth];decide) (by rw [valueSize];decide)
  exact pad (Tag.fromBi j (by rw [satDepth];decide) (by rw [valueSize];decide)) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
