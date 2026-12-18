import Q5Bounds.Q5.Lower.Frontend.CodeSetFields
import Q5Bounds.Q5.Lower.Frontend.CodeSetNumeral

/-! # Reuse one set theory at all three stages of reflection

The setup proof uses one slot for the numerical input. The two later
proofs use this same slot after the eleven fields. Each supplied
theorem is lifted once along a branch. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open RawAccessibleNames (guard)
open CodeInduction CodeInduction.ForcedFinish
open CodeInduction.Line (read)
open SetArithmetic (rename two two_map)
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open Line.Ground (progressiveF invariantF positive)
open Source.Forcing.Realize.Critical
open Q5Bounds.Theory

variable {Ω : List (HF.Formula 1)}

/-- All background facts must have raw proofs in the original context. -/
def Background (Ω : List (HF.Formula 1)) :=
  ∀ u ∈ Ω, Deduction start (read u Link.input) (2^256) (2^254)

def raised (Ω : List (HF.Formula 1)) :=
  Ω.map (rename (fun _ => Fin.last 11))

def progressF : HF.Formula 12 :=
  rename (Link.fixedFields Fin.castSucc)
    (Restricted.test atomic (progressiveF (invariantF Line.acceptable)))

def forcedF : HF.Formula 12 :=
  rename (Link.rowFields Fin.castSucc) (Restricted.test atomic positive)

def last (p : HF.Formula 1) : HF.Formula 12 :=
  rename (fun _ => Fin.last 11) p

def outputF := last (Line.searchF MatrixEval.check)

def returning := forcedF :: last (VonNeumannArithmetic.number 0) :: common

private theorem last_eq (p : HF.Formula 1) :
    read (last p) atFields = read p (fun _ => name z) := by
  rw [last,Line.read_rename]
  apply congrArg (read p)
  exact funext fun _ => Fin.snoc_last (α := fun _ => Raw Env) (name z) field

private theorem field_eq : atFields ∘ Link.fixedFields Fin.castSucc = fixed :=
  funext fun j => Fin.snoc_castSucc (α := fun _ => Raw Env) (name z) field ⟨j.val,by omega⟩

private theorem row_eq : atFields ∘ Link.rowFields Fin.castSucc = η := by
  funext j
  repeat' first | rfl | exact Fin.elim0 j |
    refine Fin.cases ?_ ?_ j <;> clear j <;> try intro j

private theorem atPositive : Deduction (returned Link.kept) (read forcedF atFields) (2^256) 0 := by
  rw [forcedF,Line.read_rename,row_eq]
  exact (Deduction.hyp .here).enlarge (Nat.zero_le _) le_rfl

private theorem Background.after (b : Background Ω) :
    ∀ u ∈ raised Ω, Deduction afterSetup (read u atFields) (2^256) (2^255) := by
  intro u hu
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hu
  change Deduction afterSetup (read (last p) atFields) _ _
  rw [last_eq]
  have t := liftInput fields Link.Accept.input (p := p) (b p hp)
  exact ((((t.weaken _).weaken _).weaken _).weaken _).enlarge le_rfl (by decide)

private theorem Background.atReturn (b : Background Ω) :
    ∀ u ∈ raised Ω, Deduction (returned Link.kept) (read u atFields) (2^256) (2^255+2) :=
  fun u hu => ((b.after u hu).weaken _).weaken _

theorem atProgress (b : Background Ω) :
    Supply afterSetup atFields (common ++ raised Ω) (2^256) (2^255) := by
  refine ⟨fun i => (atSetup.live i).enlarge le_rfl (by decide), ?_⟩
  intro u hu
  rcases List.mem_append.mp hu with h | h
  · exact (atSetup.facts u h).enlarge le_rfl (by decide)
  · exact b.after u h

theorem atOutput (b : Background Ω)
    (transfer : Deduction start (read Link.Accept.transferF Fin.elim0) 16384 16384) :
    Supply (returned Link.kept) atFields (returning ++ raised Ω) (2^256) (2^255+2) := by
  refine ⟨fun i => (atReadout.live i).enlarge le_rfl (by decide), ?_⟩
  intro u hu
  rcases List.mem_append.mp hu with h | h
  · rcases List.mem_cons.mp h with rfl | h
    · exact atPositive.enlarge le_rfl (by decide)
    rcases List.mem_cons.mp h with rfl | h
    · rw [last_eq]
      exact (returnNumber transfer).enlarge le_rfl (by decide)
    exact (atReadout.facts u h).enlarge le_rfl (by decide)
  exact b.atReturn u h

end Q5Bounds.Frontend.SetProof
end
