import Q5Bounds.Q5.Lower.Frontend.CodePositive

/-! # Using the same numeral representation law for either search -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Positive
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction CodeInduction.ForcedFinish
open Line (read)
open Line.Ground (old)
open RawAccessibleNames (guard)
open RawEventualHeredity (nameEquality)
open GraphKit (depth)
open Proof
open private renameExists tokenRank from Q5Bounds.Q5.Lower.Frontend.CodePositiveNames
open private Line.Gen.wk from Q5Bounds.Q5.Lower.Frontend.CodeLineGen
open Source.Forcing.Realize.Critical.Local (substAmbient)

variable {F G : Ctx} {Γ : Assumptions F} {d n : Nat}

def natural (x : Raw F) := read (VonNeumannArithmetic.number 0) (fun _ : Fin 1 => x)
def coverBody (F : Ctx) : Form (.raw :: F) :=
  (guard top).imp ((natural top).imp (represents .here))

/-- A single representation assertion on the original verifier context.
It does not mention any of the arithmetic programs. -/
def coverage (F : Ctx) : Form F := (coverBody F).forallFreeTop Kind.raw

private theorem renameRep (ρ : VariableRenaming F G) (u : Variable F Kind.raw) :
    (represents u).renameFree ρ = represents (ρ u) := by
  rw [represents,renameExists]
  apply congrArg (Formula.existsFreeTop (σ:=language) Kind.num)
  let σ : Actual (.num :: F) (.num :: G) := VariableSubstitution.of_renaming (VariableRenaming.lift ρ)
  rw [show (token u).renameFree (VariableRenaming.lift ρ) = inst (token u) σ
    from (Formula.substituteMapped_of_renaming _ _).symm]
  exact congrArg₂ Formula.conj (subst_guard (name .here) σ)
    (subst_nameEquality (.fvar (.there u)) (name .here) σ)

private theorem shiftCover : (coverage F).weakenFree Kind.raw = coverage (.raw :: F) := by
  rw [coverage,weaken_forall]
  apply congrArg (Formula.forallFreeTop (σ:=language) Kind.raw)
  let ρ : VariableRenaming (.raw :: F) (.raw :: .raw :: F) :=
    VariableRenaming.lift (VariableRenaming.weaken Kind.raw)
  let σ : Actual (.raw :: F) (.raw :: .raw :: F) := VariableSubstitution.of_renaming ρ
  have g : (guard (top : Raw (.raw :: F))).renameFree ρ = guard top := by
    rw [show (guard (top : Raw (.raw :: F))).renameFree ρ = inst (guard top) σ from
      (Formula.substituteMapped_of_renaming _ _).symm,subst_guard]
    rfl
  have a : (natural (top : Raw (.raw :: F))).renameFree ρ = natural top := by
    rw [show (natural (top : Raw (.raw :: F))).renameFree ρ = inst (natural top) σ from
      (Formula.substituteMapped_of_renaming _ _).symm,natural,natural,Line.read_ambient,
      Line.read_ambient,substAmbient]
    rfl
  exact congrArg₂ Formula.imp g (congrArg₂ Formula.imp a (renameRep ρ .here))

private theorem rankBody (F : Ctx) : formulaRank (coverBody F) ≤ 16384 := by
  have h : formulaRank (natural (top : Raw (.raw :: F))) ≤ 16000 :=
    (Line.read_rank (VonNeumannArithmetic.number (0 : Fin 1)) _).trans (by decide +kernel)
  have a := tokenRank (F:=.raw :: F) .here
  simp only [coverBody,represents,formulaRank,formulaRank_ex,rank_guard,
    show sortRank Kind.num = 0 by decide]
  omega

private theorem rawNumber (v : Fin n → Raw F) :
    read (VonNeumannArithmetic.number 0) (Link.Accept.push v) = natural top := by
  have eq : VonNeumannArithmetic.number (0 : Fin (n+1)) =
      SetArithmetic.rename (fun _ => 0) (VonNeumannArithmetic.number (0 : Fin 1)) := rfl
  rw [eq,Line.read_rename]
  rfl

theorem atFresh (v : Fin n → Raw F) (h : Deduction Γ (coverage F) (2^253) d) :
    Deduction (Link.Accept.step Γ v) (represents .here) (2^253) (d+6) := by
  obtain ⟨t,r,w⟩ := h.lift .raw
  have a : Deduction (liftHyps .raw Γ) (coverBody F) (2^253) (d+2) := by
    refine ⟨Proof.allEHere (p:=coverBody F) t,?_,?_⟩
    · erw [rank_allEHere]; exact max_le r ((Nat.add_le_add_right (rankBody F) 3).trans (by decide))
    · erw [height_allEHere]; exact Nat.succ_le_succ w
  let y := read (VonNeumannArithmetic.number 0) (Link.Accept.push v)
  have b : Deduction (Link.Accept.step Γ v) y 0 0 := .hyp .here
  unfold y at b
  rw [rawNumber] at b
  exact ((((a.weaken (guard top)).mp (.hyp .here)).weaken y).mp b).enlarge
    (by omega) (by omega)

theorem atBoth (v : Fin 1 → Raw F) (m : HF.Formula 3)
    (h : Deduction Γ (coverage F) (2^253) d) :
    Deduction (Link.Accept.two Γ v m) (represents (.there .here)) (2^253) (d+10) ∧
    Deduction (Link.Accept.two Γ v m) (represents .here) (2^253) (d+10) := by
  have a := (atFresh v h).lift .raw
  rw [show (represents (F:=.raw :: F) .here).weakenFree Kind.raw =
    represents (.there .here) from renameRep (VariableRenaming.weaken Kind.raw) .here] at a
  have b := h.lift .raw
  rw [shiftCover] at b
  have t : Deduction (Link.Accept.step Γ v) (coverage _) (2^253) (d+3) :=
    (b.weaken _).weaken _
  exact ⟨((a.weaken _).weaken _).weaken _,(atFresh (Link.Accept.push v) t).weaken _⟩

theorem rejectLimit (h : Deduction start (coverage base) (2^253) (2^253)) :
    Deduction Link.Accept.branch (represents .here) (2^254) (2^254-10) :=
  (atBoth Link.Accept.v Link.Accept.matrix h).2.enlarge (by decide) (by decide)

private theorem extend (n : Nat) (h : Deduction Γ (coverage F) (2^253) d) :
    Deduction (Telescope.extend Γ (ScopeTransfer.slots n)) (coverage _) (2^253) (d+n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    have l := ih.lift .raw
    rw [shiftCover] at l
    exact l

theorem ofCoverage (h : Deduction start (coverage base) (2^253) (2^253))
    (check : Deduction matched (ReturnCheck.test request) (2^256) (2^255)) : Conversion := by
  have g := extend 11 h
  have t : Deduction (returned Link.kept) (coverage Env) (2^253) (2^253+17) :=
    (((((g.weaken _).weaken _).weaken _).weaken _).weaken _).weaken _
  obtain ⟨a,b⟩ := atBoth input matrix t
  exact ⟨a.enlarge (by decide) (by decide),b.enlarge (by decide) (by decide),check⟩

end Q5Bounds.Frontend.SetProof.Positive
end
