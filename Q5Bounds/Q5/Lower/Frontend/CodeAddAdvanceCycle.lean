import Q5Bounds.Q5.Lower.Frontend.CodeAddAdvance

/-! # Asymmetry of quotient membership

Induct on X with the unguarded predicate that no Y forms a membership
cycle with X. If Y belongs to X, take its representing literal child Z.
Membership of X in Y transfers to membership of X in Z. The induction
hypothesis at Z with parameter X contradicts the literal edge.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.AddAdvance.Cycle
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing.Realize.Critical
open RawAccessibleNames (guard)
open RawMemberRepresentative (quotientMember)
open CodeInduction.Quot
open Proof
open private CodeInduction.Quot.moveMem from Q5Bounds.Q5.Lower.Frontend.CodeQuotient
variable {F G : Ctx} {Γ : Assumptions F}

private abbrev U := Kind.raw :: base
private abbrev V := Kind.raw :: U
private abbrev W := Kind.raw :: V
private abbrev X : CodeInduction.Quot.R V := .there .here
private abbrev Y : CodeInduction.Quot.R V := .here
private abbrev A : CodeInduction.Quot.R W := .there X
private abbrev B : CodeInduction.Quot.R W := .there Y
private abbrev Z : CodeInduction.Quot.R W := .here

private def free (x y : CodeInduction.Quot.R F) :=
  (mem x y).imp ((mem y x).imp .falsum)
private def safe (F : Ctx) : Form (.raw :: F) :=
  (free (.there .here) .here).forallFreeTop Kind.raw

private abbrev setup := children (safe base) :: liftHyps .raw start
private abbrev inside := mem Y X :: mem X Y :: liftHyps .raw setup
private abbrev branch := pick Y X :: liftHyps .raw inside

private theorem shift (ρ : VariableRenaming F G) (x y : CodeInduction.Quot.R F) :
    (mem x y).renameFree ρ = mem (ρ x) (ρ y) := by
  let σ : Actual F G := fun i => .fvar (ρ i)
  unfold mem
  rw [show (quotientMember (nm x) (nm y)).renameFree ρ =
    inst (quotientMember (nm x) (nm y)) σ from (@Formula.substituteMapped_of_renaming language [] F G (@ρ)
      (quotientMember (nm x) (nm y))).symm,subst_quotientMember]
  rfl

private theorem safeRename (ρ : VariableRenaming (.raw :: F) (.raw :: G))
    (e : ρ (.here : CodeInduction.Quot.R _) = .here) :
    (safe F).renameFree ρ = safe G := by
  unfold safe
  rw [rename_forall]
  apply congrArg (Formula.forallFreeTop (σ:=language) Kind.raw)
  let τ : VariableRenaming (.raw :: .raw :: F) (.raw :: .raw :: G) := VariableRenaming.lift ρ
  change ((mem (.there .here) .here).renameFree τ).imp
    (((mem .here (.there .here)).renameFree τ).imp .falsum) = _
  rw [shift,shift,show τ (.there (.here : CodeInduction.Quot.R _)) = .there .here from
    congrArg Variable.there e]
  rfl

private theorem freeRank (x y : CodeInduction.Quot.R F) : formulaRank (free x y) ≤ 32 := by
  have a := memRank x y
  have b := memRank y x
  simp only [free,formulaRank]
  omega

private theorem safeRank (F : Ctx) : formulaRank (safe F) ≤ 36 := by
  rw [safe,formulaRank_all]
  have a := freeRank (F:=.raw :: .raw :: F) (.there .here) .here
  omega

private theorem descend : Deduction (liftHyps .raw (liftHyps .raw setup))
    ((lit Z A).imp (safe V)) 16000 3 := by
  have t : Deduction setup (children (safe base)) 0 0 := .hyp .here
  unfold children underParam at t
  rw [safeRename _ rfl] at t
  have l := t.lift .raw
  rw [weaken_forall] at l
  change Deduction _ (((lit Z A).imp ((safe U).renameFree
    (VariableRenaming.lift (VariableRenaming.weaken Kind.raw)))).forallFreeTop Kind.raw) 0 1 at l
  rw [safeRename _ rfl] at l
  apply (Local.Owner.opened l).enlarge _ le_rfl
  have r := safeRank (.raw :: U)
  have q : formulaRank (lit Z A) = 0 := rfl
  rw [formulaRank,q]
  omega

private theorem applySafe (p : Deduction branch (safe V) 16000 7) :
    Deduction branch (free Z A) 16000 8 := by
  let σ : Actual (.raw :: W) W := VariableSubstitution.instantiateFreeTop (nm A)
  have h := p.allE (nm A)
  have r := freeRank (F:=.raw :: W) (.there .here) .here
  have q : (free (F:=.raw :: W) (.there .here) .here).instantiateFreeTop (nm A) =
      free Z A :=
    congrArg₂ Formula.imp (subst_quotientMember (nm (.there Z)) top σ)
      (congrArg₂ Formula.imp (subst_quotientMember top (nm (.there Z)) σ) rfl)
  rw [q] at h
  exact h.enlarge (by omega) le_rfl

private theorem pairs : Compose.Pairs branch 129 := by
  have p : Compose.Pairs start 118 := Local.Vacant.inSetup Quot.Input.pairsAtContext
  have t := Compose.liftPairs .raw ((Compose.liftPairs .raw p).weaken (children (safe base)))
  have u := (t.weaken (mem X Y)).weaken (mem Y X)
  exact ((Compose.liftPairs .raw u).weaken _).enlarge le_rfl (by decide)

private theorem moved (e : Deduction branch (ep B Z) 16000 1) :
    Deduction branch (mem A Z) 16000 14102 := by
  let Δ := ep B Z :: branch
  have q : Ref Δ (mem A B) := by
    rw [← CodeInduction.Quot.moveMem X Y]
    exact .there (.there (.there .here))
  have f := Move.container (Γ:=Δ) (x:=B) (y:=Z) (u:=A) (pairs.weaken _)
    (by decide) (by decide +kernel) .here q
  apply (e.cut f).enlarge _ le_rfl
  have r := memRank A Z
  have s := epRank B Z
  rw [formulaRank]
  omega

private theorem contradictionAtChild : Deduction branch .falsum 16000 14110 := by
  have t : Deduction branch ((lit Z A).conj (ep B Z)) 0 0 := .hyp .here
  have h : Deduction branch (lit Z A) 16000 1 := by
    apply t.left.enlarge _ le_rfl
    have r : formulaRank (lit Z A) = 0 := rfl
    have s := epRank B Z
    simp only [formulaRank,r]
    omega
  have g : Deduction branch (ep B Z) 16000 1 := by
    apply t.right.enlarge _ le_rfl
    have r : formulaRank (lit Z A) = 0 := rfl
    have s := epRank B Z
    simp only [formulaRank,r]
    omega
  have d := Diagonal.reflexive Z (by decide) (by decide +kernel)
    (pairs.enlarge le_rfl (by decide))
  have z := CodeInduction.Quot.put (h.enlarge le_rfl (show 1 ≤ 14000 by decide)) d
  have a := applySafe ((((descend.weaken _).weaken _).weaken (pick Y X)).mp h)
  exact ((a.mp z).mp (moved g)).enlarge (by decide) (by decide)

private theorem progressiveSafe : Deduction start (progressive (safe base)) 16000 14124 := by
  have m : Deduction inside (mem Y X) 0 0 := .hyp .here
  rw [memOpen] at m
  have n : Deduction inside .falsum 16000 14114 := by
    apply (Deduction.exE (b:=pick Y X) (q:=.falsum) m contradictionAtChild).enlarge _ le_rfl
    have r := pickRank Y X
    rw [formulaRank]
    omega
  unfold inside at n
  have z : Deduction setup (safe base) 16000 14117 := by
    apply n.intro.intro.allI.enlarge _ le_rfl
    have a := memRank X Y
    have b := memRank Y X
    simp only [formulaRank]
    omega
  unfold setup at z
  apply z.intro.allI.enlarge _ (by decide)
  have r := safeRank base
  simp only [formulaRank,rank_children]
  omega

private theorem safeAtStart : Deduction start (hereditary (safe base)) 16000 14125 := by
  have law : Deduction start ((progressive (safe base)).imp (hereditary (safe base))) 16000 62 := by
    refine ⟨Proof.hereditaryInduction _,?_,?_⟩
    · apply (rank_hereditaryInduction _).trans
      have r := safeRank base
      have l : base.length ≤ 32 := by decide +kernel
      omega
    · rw [height_hereditaryInduction]
      decide +kernel
  exact law.mp progressiveSafe

theorem asymmetry : Deduction start (Line.read noCycle Fin.elim0) 16000 14200 := by
  rw [Line.read_ambient]
  have t := safeAtStart
  unfold hereditary at t
  have a := Local.Owner.opened t
  have g : Deduction (guard top :: liftHyps .raw start) (guard top) 0 0 := .hyp .here
  have u : Deduction (guard top :: liftHyps .raw start) (safe base) 16000 14130 := by
    apply ((a.weaken _).mp g).enlarge _ (by decide)
    exact of_decide_eq_true rfl
  have b := Local.Owner.opened (D:=free X Y) u
  apply (b.weaken (guard (nm Y))).intro.allI.intro.allI.enlarge _ (by decide)
  exact of_decide_eq_true rfl

open GroundMatrix.Terms.Addition (cap Fact advanceF)

theorem byPatch (p : Fact start patchF (cap - 1250)) : Fact start advanceF cap :=
  advance (asymmetry.enlarge (by decide) (by decide)) p

end Q5Bounds.Frontend.SetProof.AddAdvance.Cycle
end
