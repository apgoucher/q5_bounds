import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackSuccRead
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackSuccAlign
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGateMeaning

/-! # Reading a child term as equality at a selected slot -/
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

variable {η : Nat → Fin n}

theorem headValue (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem τ (s 2)) 0) (arg : Pf Γ (.mem a (s 2)) 0)
    (ord : Pf Γ (ordered a τ τ') 0) (fresh : Pf Γ (.mem τ' (s 2)) 0)
    (nz : Pf Γ (number z) 0) (zero : Pf Γ (numeralF z 0) 0) :
    Pf Γ (variableValue (s 2) (s 4) τ' z a) (2^234+13200) := by
  refine Row.Unary.Alignment.withTagZero B.basis (pad nz (by decide)) (by rw [valueSize];decide) ?_
  intro m Δ f e c nc tag
  have o := carry e ord
  rw [Order.renameOrdered] at o
  have t := newestValue (B.map e) add (carry e live) (carry e arg) o
    (carry e fresh) (mapLit e zero) tag
  rw [valueMap]
  exact valueOfTriple (B.map e) nc tag t

theorem slotAnswer (B : Tag.Supplied Γ G s Λ)
    (h₀ : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w x u) 0)
    (lt : Pf Γ (.mem τ (s 2)) 0) (nr : Pf Γ (number r) 0)
    (nz : Pf Γ (number z) 0) (np : Pf Γ (number (η k)) 0) (nh : Pf Γ (number h) 0)
    (pr : Pf Γ (pairF r z h) 0) (entry : Pf Γ (entryF 0 H h x (η k)) 0)
    (tr : Pf Γ (Tracks (s 2) (s 4) σ τ N w r) d)
    (val : Pf Γ (variableValue (s 2) (s 4) τ z a) e) :
    Meaning Γ (s 2) (s 3) τ η (.var k) (.eq a u) (max (d+7000) (e+2^232+500)) := by
  have l := useEmission B h₀ lt nr nz np nh pr entry tr
  let P := variableValue (s 2) (s 4) τ z a
  have q := eqValue (v:=u) (B.map (Force.addContext Γ P))
    (extra P lt) (z:=z) (y:=a) (get List.mem_cons_self)
  have t := (Tag.fromBi q.symm (by rw [valueSize];decide) (by rw [depth];decide)).inlineProof val
  have h := Tag.bridge l (Tag.toBi t (by rw [valueSize];decide) (by rw [depth];decide))
    (by rw [satDepth];decide) (by rw [valueSize];decide) (by rw [depth];decide)
  constructor
  intro m Δ f j p v _
  have hp := carry j (Tag.fromBi h (by rw [satDepth];decide) (by rw [depth];decide))
  simp only [Row.Propositional.law,Line.rename_and,rename,satMap] at hp
  have rel := Tag.toBi (p:=sat (f (s 2)) (f (s 3)) (f (η k)) (f τ)) (q:=.eq (f a) (f u)) hp
    (by rw [satDepth];decide) (by rw [depth];decide)
  have eq : Pf Δ (.eq (f (η k)) p) 0 := v.val
  exact (Tag.bridge (satCong (B.map j).basis (pad eq (by decide))).symm rel
    (by rw [satDepth];decide) (by rw [satDepth];decide) (by rw [depth];decide)).pad (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
