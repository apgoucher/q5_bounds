import Q5Bounds.Q5.Lower.Frontend.CodeGroundEquality
import Q5Bounds.Q5.Lower.Frontend.CodeSetTheory

/-! # The raw predicate for ordinary membership induction -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Foundation
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.ForcedFinish
open Line (read read_rank)
open Line.Ground (old beforeF progressiveF inductionF)
open CodeInduction.Quot (nm lit ep mem memOpen pick epRank pickRank)
open GraphKit (depth depth_rename)
open SetArithmetic (rename)
open RawAccessibleNames (guard)
open RawEventualHeredity (nameEquality)
open RawMemberRepresentative (quotientMember)
open Proof
open private Line.read_imp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Line.Ground.readAll from Q5Bounds.Q5.Lower.Frontend.CodeForceImpIntro
open private Line.Ground.shiftRead from Q5Bounds.Q5.Lower.Frontend.CodeSearchOrder
open private Line.Gen.wkGuard from Q5Bounds.Q5.Lower.Frontend.CodeLineGen
variable {F G : Ctx} {Γ : Assumptions F} {n k d e : Nat}
  {φ : HF.Formula (n+1)}

namespace RawInduction
abbrev Id (F : Ctx) := Variable F Kind.raw
abbrev A := 2^253 + 4096
abbrev bound := 2^251
variable {σ : Fin n → Id F} {x y z : Id F}

abbrev inc (x : Id F) : Id (.raw :: F) := .there x
abbrev next (σ : Fin n → Id F) := inc ∘ σ
abbrev vec (σ : Fin n → Id F) : Fin n → Raw F := nm ∘ σ
abbrev cons (x : Id F) (σ : Fin n → Id F) : Fin (n+1) → Raw F := Fin.cases (nm x) (vec σ)

def strengthened (φ : HF.Formula (n+1)) : HF.Formula (n+1) :=
  .all (.imp (.eq 0 1) (rename (Fin.cases 0 (fun i => i.succ.succ)) φ))

def value (φ : HF.Formula (n+1)) (x : Id F) (σ : Fin n → Id F) :=
  read φ (cons x σ)

def testAt (φ : HF.Formula (n+1)) (x : Id F) (σ : Fin n → Id F) :=
  value (strengthened φ) x σ

def ihAt (φ : HF.Formula (n+1)) (x : Id F) (σ : Fin n → Id F) : Form F :=
  Formula.forallFreeTop (σ:=language) Kind.raw ((lit .here (inc x)).imp
    ((guard top).conj (testAt φ .here (next σ))))

theorem strengthDepth (φ : HF.Formula (n+1)) :
    depth (strengthened φ) = depth φ + 2 := by
  simp only [strengthened,depth,depth_rename]
  omega

theorem valueRank (h : depth φ ≤ bound) (x : Id F) (σ : Fin n → Id F) :
    formulaRank (value φ x σ) ≤ 2^253+18 := by
  apply (Line.read_rank ..).trans
  unfold bound at h
  omega

theorem testRank (h : depth φ ≤ bound) (x : Id F) (σ : Fin n → Id F) :
    formulaRank (testAt φ x σ) ≤ 2^253+26 := by
  apply (Line.read_rank (strengthened φ) (cons x σ)).trans
  rw [strengthDepth]
  unfold bound at h
  omega

theorem shiftCons (x : Id F) (σ : Fin n → Id F) :
    old ∘ cons x σ = cons (inc x) (next σ) :=
  funext (Fin.cases rfl fun _ => rfl)

theorem moveValue (ρ : VariableRenaming F G) (φ : HF.Formula (n+1))
    (x : Id F) (σ : Fin n → Id F) :
    (value φ x σ).renameFree ρ = value φ (ρ x) (ρ ∘ σ) := by
  rw [value,value,Line.read_ambient,Line.read_ambient]
  rw [show (GraphKit.ambient φ (cons x σ)).renameFree ρ =
    inst (GraphKit.ambient φ (cons x σ)) (VariableSubstitution.of_renaming ρ) from
      (Formula.substituteMapped_of_renaming _ _).symm,Local.substAmbient]
  exact congrArg (GraphKit.ambient φ) (funext (Fin.cases rfl fun _ => rfl))

theorem shiftValue (φ : HF.Formula (n+1)) (x : Id F) (σ : Fin n → Id F) :
    (value φ x σ).weakenFree Kind.raw = value φ (inc x) (next σ) := by
  rw [value,Line.Ground.shiftRead,shiftCons]
  rfl

theorem childrenEq (φ : HF.Formula (n+1)) (σ : Fin n → Id F) :
    children (node (testAt φ .here (next σ))) = ihAt φ .here (next σ) := by
  let ρ : VariableRenaming (.raw :: F) (.raw :: .raw :: F) :=
    VariableRenaming.lift (VariableRenaming.weaken Kind.raw)
  change Formula.forallFreeTop (σ:=language) Kind.raw ((lit .here (inc .here)).imp
    ((guard top).conj ((value (strengthened φ) .here (next σ)).renameFree ρ))) = _
  rw [moveValue]
  rfl

theorem shiftIH (φ : HF.Formula (n+1)) (x : Id F) (σ : Fin n → Id F) :
    (ihAt φ x σ).weakenFree Kind.raw = ihAt φ (inc x) (next σ) := by
  let ρ : VariableRenaming F (.raw :: F) := VariableRenaming.weaken Kind.raw
  change (ihAt φ x σ).renameFree ρ = _
  rw [ihAt,rename_forall]
  change Formula.forallFreeTop (σ:=language) Kind.raw ((lit .here (inc (inc x))).imp
    ((guard top).conj ((value (strengthened φ) .here (next σ)).renameFree
      (VariableRenaming.lift ρ)))) = _
  rw [moveValue]
  rfl

theorem skip (y x : Id F) (σ : Fin n → Id F) :
    Fin.cases (nm y) (cons x σ) ∘ (Fin.cases 0 fun i : Fin n => i.succ.succ) = cons y σ :=
  funext (Fin.cases rfl fun _ => rfl)

theorem testEq (φ : HF.Formula (n+1)) (x : Id F) (σ : Fin n → Id F) :
    testAt φ x σ = ((guard top).imp ((nameEquality top (nm (inc x))).imp
      (value φ .here (next σ)))).forallFreeTop Kind.raw := by
  rw [testAt,value,strengthened,Line.Ground.readAll,shiftCons,Line.read_imp,Line.read_rename]
  rw [skip (y:=.here),Line.read_ambient (.eq _ _)]
  rfl

theorem beforeEq (φ : HF.Formula (n+1)) (x : Id F) (σ : Fin n → Id F) :
    value (beforeF φ) x σ = ((guard top).imp ((mem .here (inc x)).imp
      (value φ .here (next σ)))).forallFreeTop Kind.raw := by
  rw [value,beforeF,Line.Ground.readAll,shiftCons,Line.read_imp,Line.read_rename]
  rw [skip (y:=.here),Line.read_ambient (.mem _ _)]
  rfl

theorem specialize (hh : depth φ ≤ bound)
    (h : Deduction Γ (testAt φ x σ) A d)
    (hy : Deduction Γ (guard (nm y)) A e) :
    Deduction Γ ((nameEquality (nm y) (nm x)).imp (value φ y σ)) A (max d e+2) := by
  have b : 34+4*depth (strengthened φ) ≤ A := by
    rw [strengthDepth,A]
    unfold bound at hh
    omega
  have r := Line.CheckChild.applyAll (ρ:=cons x σ) b h hy
  rw [Line.read_imp,Line.read_rename,skip,Line.read_ambient (.eq _ _)] at r
  exact r
open GroundMatrix.Equality (Laws)
open CodeInduction.Quot.Move (eqAt)
open private CodeInduction.Quot.moveEp from Q5Bounds.Q5.Lower.Frontend.CodeQuotient

theorem openIH (hh : depth φ ≤ bound) (h : Deduction Γ (ihAt φ x σ) A 200) :
    Deduction (liftHyps .raw Γ) ((lit .here (inc x)).imp
      ((guard top).conj (testAt φ .here (next σ)))) A 202 := by
  apply (Local.Owner.opened h).enlarge _ le_rfl
  have r := testRank hh .here (next σ)
  have m : formulaRank (lit .here (inc x)) = 0 := rfl
  simp only [formulaRank,rank_guard,m,A]
  omega

theorem useWitness (hh : depth φ ≤ bound)
    (h : Deduction Γ (ihAt φ x σ) A 200)
    (g : Deduction Γ (guard (nm z)) 16000 15000) :
    Deduction (pick z x :: liftHyps .raw Γ) ((value φ z σ).weakenFree Kind.raw) A 15006 := by
  have t : Deduction (pick z x :: liftHyps .raw Γ)
      ((lit .here (inc x)).conj (ep (inc z) .here)) 0 0 := .hyp .here
  have a := epRank (inc z) .here
  have l : formulaRank (lit .here (inc x)) = 0 := rfl
  have u : Deduction (pick z x :: liftHyps .raw Γ) (testAt φ .here (next σ)) A 205 := by
    apply (((openIH hh h).weaken _).mp t.left).right.enlarge _ le_rfl
    have r := testRank hh .here (next σ)
    simp only [formulaRank,l,rank_guard,A]
    omega
  have e : Deduction (pick z x :: liftHyps .raw Γ)
      (nameEquality (nm (inc z)) (nm .here)) A 1 := by
    rw [eqAt]
    apply t.right.enlarge _ le_rfl
    simp only [formulaRank,l,A]
    omega
  have g' : Deduction (pick z x :: liftHyps .raw Γ) (guard (nm (inc z))) A 15002 := by
    have q := g.lift .raw
    rw [Line.Gen.wkGuard] at q
    exact (q.weaken _).enlarge (by decide) le_rfl
  rw [shiftValue]
  exact ((specialize hh u g').mp e).enlarge (by decide) (by decide)

theorem viaMember (hh : depth φ ≤ bound) (h : Deduction Γ (ihAt φ x σ) A 200)
    (g : Deduction Γ (guard (nm z)) 16000 15000)
    (m : Deduction Γ (mem z x) 16000 15012) :
    Deduction Γ (value φ z σ) A 15014 := by
  rw [memOpen] at m
  apply (m.exE (b:=pick z x) (q:=value φ z σ) (useWitness hh h g)).enlarge _ (by decide)
  have u := valueRank hh z σ
  have v := pickRank z x
  unfold A
  omega

theorem descend (hh : depth φ ≤ bound) (a : Laws Γ 16000 15000)
    (h : Deduction Γ (ihAt φ x σ) A 200)
    (gx : Deduction Γ (guard (nm x)) 16000 15000)
    (gy : Deduction Γ (guard (nm y)) 16000 15000)
    (gz : Deduction Γ (guard (nm z)) 16000 15000)
    (eq : Deduction Γ (nameEquality (nm y) (nm x)) 16000 15000)
    (m : Deduction Γ (mem z y) 16000 15000) :
    Deduction Γ (value φ z σ) A 15014 := by
  have mb := ((a.changeMember gz gz gy gx).mp (a.identity gz)).mp eq
  exact viaMember hh h gz ((mb.mp m).enlarge (by decide) (by decide))

theorem earlier (hh : depth φ ≤ bound) (a : Laws Γ 16000 14900)
    (h : Deduction Γ (ihAt φ x σ) A 100)
    (gx : Deduction Γ (guard (nm x)) 16000 100)
    (gy : Deduction Γ (guard (nm y)) 16000 100)
    (eq : Deduction Γ (nameEquality (nm y) (nm x)) 16000 100) :
    Deduction Γ (value (beforeF φ) y σ) A 15017 := by
  let Δ := mem .here (inc y) :: guard top :: liftHyps .raw Γ
  have a' : Laws Δ 16000 15000 :=
    (((a.lift .raw).weaken _).weaken _).enlarge le_rfl (by decide)
  have hx := gx.lift .raw
  have hy := gy.lift .raw
  have hi := h.lift .raw
  rw [Line.Gen.wkGuard] at hx hy
  rw [shiftIH] at hi
  rw [eqAt] at eq
  have he := eq.lift .raw
  rw [CodeInduction.Quot.moveEp,←eqAt] at he
  have yes := descend (x:=inc x) (y:=inc y) (z:=.here) (σ:=next σ) hh a'
    (((hi.weaken _).weaken _).enlarge le_rfl (by decide))
    (((hx.weaken _).weaken _).enlarge le_rfl (by decide))
    (((hy.weaken _).weaken _).enlarge le_rfl (by decide))
    ((Deduction.hyp (.there .here)).enlarge (by decide) (by decide))
    (((he.weaken _).weaken _).enlarge le_rfl (by decide))
    ((Deduction.hyp .here).enlarge (by decide) (by decide))
  rw [beforeEq]
  apply yes.intro.intro.allI.enlarge _ le_rfl
  have b := valueRank hh .here (next σ)
  have c := CodeInduction.Quot.memRank (F:=.raw::F) .here (inc y)
  simp only [formulaRank,rank_guard,A]
  omega

end RawInduction

end Q5Bounds.Frontend.SetProof.Foundation
end
