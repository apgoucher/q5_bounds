import Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionChoose
import Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionInsert

/-! # Returning the original value after inserting an active representative

The candidate proof is about a possibly new name. Membership in Y
supplies a refinement where the name agrees with a literal child.
Only that child goes into the bounded pair constructor. Two equality
transfers then justify the row for the candidate itself.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three)
open Force (Site Pf edge checkAt pad ap carry comp carryValid carryEdge)
open GraphKit (depth)
open DC.First
open HeadForcing.Dependent (Link History)
open Atoms.EqLogic (eqAt memAt)
open Q5Bounds.Choice (seqFormula)

variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {p q i a b η Y B F S X T t s z y : Fin n}

structure Candidate (Γ : List (HF.Formula n)) (w : Site n) (p i T X Y B F S s b : Fin n) : Prop where
  legal : Pf Γ (legalAt w p s i Y B F S) (2^248)
  selected : Pf Γ (pickAt w p s b Y B F S) (2^248)
  member : Pf Γ (memAt w p b Y) (2^248)
  hist : Pf Γ (History w p i X s) (2^248)
  common : Pf Γ (tr p w.carrier w.order (three T s i) agrees) (2^248)
  rule : Pf Γ (Link w p B s b) (2^248)

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate memAt eqAt

theorem Candidate.map {f : Fin n → Fin m}
    (h : Candidate Γ w p i T X Y B F S s b) (j : Force.extend f Γ Δ) :
    Candidate Δ (w.map f) (f p) (f i) (f T) (f X) (f Y) (f B) (f F) (f S) (f s) (f b) := by
  have l := carryAt j h.legal
  have r := carryAt j h.selected
  have m := carryAt j h.hist
  have c := carryAt j h.common
  have u := carryAt j h.rule
  rw [slotsMap] at l r
  rw [SetArithmetic.three_map] at m c u
  exact ⟨l,r,Foundation.carryMem j h.member,m,c,u⟩

private theorem accompany (A : Foundation.Data Γ w) (vz : Pf Γ (Force.valid w z) 512)
    (same : Pf Γ (eqAt w z b y) 512) (i Y B F S T : Fin n) :
    EqualAt Γ w z (slots i b Y B F S) (slots i y Y B F S) (2^245) ∧
    EqualAt Γ w z (three T i y) (three T i b) (2^245) := by
  have self (v : Fin n) : Pf Γ (eqAt w z v v) (2^245) :=
    pad (ap (A.here.refl z v) vz) (by decide)
  have f := pad same (by decide : 512 ≤ 2^245)
  have g := pad (A.symmetry vz same) (by decide : Force.T ≤ 2^245)
  exact ⟨⟨Fin.cases (self i) (Fin.cases f (fun j => self (tail B F S Y j))),
           Fin.cases (self i) (Fin.cases g (fun j => self (tail B F S Y j)))⟩,
         ⟨Fin.cases (self T) (Fin.cases (self i) (fun _ => g)),
           Fin.cases (self T) (Fin.cases (self i) (fun _ => f))⟩⟩

theorem Candidate.realize (h : Candidate Γ w p i T X Y B F S s b)
    (tab : Allocated Γ w t η q Y B F S T)
    (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (E : Order.EqEnv Γ) (pair : Order.pairLaw n ∈ Γ)
    (zero : Pf Γ (ex (empty 0)) 512) (unq : Decide.CheckUnique.Small Γ)
    (vp : Pf Γ (Force.valid w p) 512) (vz : Pf Γ (Force.valid w z) 512)
    (zp : Pf Γ (edge w z p) (2^239)) (low : Pf Γ (edge w z q) (2^246))
    (parent : Pf Γ (checkAt t η) 512) (lt : Pf Γ (.mem a η) 512) (ck : Pf Γ (checkAt i a) 512)
    (act : Pf Γ (Atoms.EqLogic.active w z y Y) 512) (eq : Pf Γ (eqAt w z b y) 512) :
    RowAt Γ w z B X T i s b := by
  have sm := nextDepth.trans (by decide : 76 ≤ 140)
  have bound : depth (entry (0:Fin 3) 1 2) ≤ 140 := by decide +kernel
  have h₁ : depth (seqFormula (0:Fin 3) 1 2) ≤ 140 := by decide +kernel
  have h₂ : depth agrees ≤ 140 := by decide +kernel
  have r := choose A O vp h.legal h.selected
  have moved := descend (a:=nextF) O .arrow sm vp vz zp r
  obtain ⟨toChild,back⟩ := accompany A vz eq i Y B F S T
  have next := ap (toChild.transfer A vz (by decide) sm) moved
  have link := tab.insert A O E pair zero unq vz low parent lt ck act next
  have give := ap (back.transfer A vz (by decide) bound) link
  exact ⟨pad (descend (a:=seqFormula (0:Fin 3) 1 2) O .arrow h₁ vp vz zp h.hist) (by omega),
    pad (descend (a:=agrees) O (.every .arrow) h₂ vp vz zp h.common) (by omega),
    pad give (by omega),
    pad (descend (a:=entry (0:Fin 3) 1 2) O .arrow bound vp vz zp h.rule) (by omega)⟩

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end
