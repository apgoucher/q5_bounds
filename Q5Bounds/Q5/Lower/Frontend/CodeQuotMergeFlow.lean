import Q5Bounds.Q5.Lower.Frontend.CodeQuotMergeClass

/-! # Matching a literal member along either direction of a bisimulation -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.Quot
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Proof
open Graph
namespace Merge
variable {F : Ctx} {Γ : Assumptions F} {k d : Nat}
variable {c l : C F} {x y u v a b z : R F}

open Compose (rImp rConj rEdge rSound rForth rBack rightRank leftRank atRaw)
open Source.Forcing.Realize.Critical.Local.Owner (opened)
open private Q5Bounds.Frontend.Sets.rename_exists from Q5Bounds.Frontend.Sets

def witness (u y v : R F) : Form F := (lit v y).conj (either u v)
def track (u y : R F) : Form F := (witness (up u) (up y) .here).existsFreeTop Kind.raw
def flow (x y : R F) : Form F :=
  ((lit .here (up x)).imp (track .here (up y))).forallFreeTop Kind.raw
def matchBoth (x y : R F) := (flow x y).conj (flow y x)

theorem witRank (u y v : R F) : formulaRank (witness u y v) = 18 := by
  rw [witness,formulaRank,litRank,eitherRank]; rfl

theorem trackRank (u y : R F) : formulaRank (track u y) = 18 := by
  rw [track,formulaRank_ex,witRank]; rfl

theorem flowRank (x y : R F) : formulaRank (flow x y) = 22 := by
  rw [flow,formulaRank_all,formulaRank,litRank,trackRank]; rfl

theorem bothRank (x y : R F) : formulaRank (matchBoth x y) = 22 := by
  rw [matchBoth,formulaRank,flowRank,flowRank]; rfl

variable {G : Ctx}

theorem rTrack (ρ : VariableRenaming F G) (u y : R F) :
    (track u y).renameFree ρ = track (ρ u) (ρ y) := by
  simp only [track,Q5Bounds.Frontend.Sets.rename_exists,witness,rConj,rEither]; rfl

theorem rFlow (ρ : VariableRenaming F G) (x y : R F) :
    (flow x y).renameFree ρ = flow (ρ x) (ρ y) := by
  simp only [flow,rename_forall,rImp,rTrack]; rfl

theorem rBoth (ρ : VariableRenaming F G) (x y : R F) :
    (matchBoth x y).renameFree ρ = matchBoth (ρ x) (ρ y) := by
  simp only [matchBoth,rConj,rFlow]

theorem orL {p q : Form F} (h : Deduction Γ p k d) :
    Deduction Γ (p.disj q) (max k (formulaRank (p.imp (p.disj q)))) (d+1) := by
  obtain ⟨a,r,t⟩ := h
  exact ⟨a.orL,max_le_max r le_rfl,Nat.succ_le_succ (max_le t (Nat.zero_le _))⟩

theorem orR {p q : Form F} (h : Deduction Γ q k d) :
    Deduction Γ (p.disj q) (max k (formulaRank (q.imp (p.disj q)))) (d+1) := by
  obtain ⟨a,r,t⟩ := h
  exact ⟨a.orR,max_le_max r le_rfl,Nat.succ_le_succ (max_le t (Nat.zero_le _))⟩

private def replaceClass (c : C F) : VariableRenaming (.cls :: F) F := fun {_} i =>
  match i with
  | .here => c
  | .there j => j

private theorem instPacket (c : C F) (x y : R F) :
    (packet .here (liftC x) (liftC y)).instantiateFreeTop (.fvar c) = packet c x y := by
  let p := packet .here (liftC x) (liftC y)
  have t : p.instantiateFreeTop (.fvar c) = p.renameFree (replaceClass c) := by
    rw [show p.renameFree (replaceClass c) =
        inst p (VariableSubstitution.of_renaming (replaceClass c))
        from (Formula.substituteMapped_of_renaming _ _).symm]
    simp only [inst,Formula.substituteFree,Substitution.free_map,Formula.instantiateFreeTop,
      Substitution.instantiateFreeTop,Formula.substitute]
    congr 1
    funext s i
    cases i <;> rfl
  change p.instantiateFreeTop (.fvar c) = _
  rw [t]
  simp only [p,packet,rConj,rSound,rEdge]; rfl

private theorem record (s : Deduction Γ (sound c) 64 6)
    (e : Deduction Γ (edge c u v) 64 6) :
    Deduction Γ (ready u v) 64 10 := by
  let b := packet .here (liftC u) (liftC v)
  have t : Deduction Γ (b.instantiateFreeTop (.fvar c)) 64 8 := by
    rw [instPacket]
    apply (s.andI e).enlarge _ le_rfl
    simp only [formulaRank,soundRank,edgeRank]; decide
  obtain ⟨w,r,h⟩ := t
  refine ⟨w.exI b (.fvar c),?_,?_⟩
  · erw [rank_exI,packetRank]; exact max_le r (by decide)
  · erw [height_exI]; omega

private theorem finishTrack
    (m : Deduction Γ (lit v y) 64 4) (a : Deduction Γ (either u v) 64 12) :
    Deduction Γ (track u y) 64 16 := by
  have e : Deduction Γ ((witness (up u) (up y) .here).instantiateFreeTop (nm v)) 64 13 := by
    rw [Compose.atRaw,witness,rConj,rEither]
    apply (m.andI a).enlarge _ le_rfl
    simp only [formulaRank,litRank,eitherRank]; decide
  apply (Compose.ex v e).enlarge
  · rw [witRank]; decide
  · decide

theorem viaForth (s : Deduction Γ (sound c) 64 4)
    (h : Deduction Γ (rightMatch c u y) 64 12) :
    Deduction Γ (track u y) 64 24 := by
  let b := (lit .here (up y)).conj (edge (up c) (up u) .here)
  let Δ := b :: liftHyps .raw Γ
  have r : Deduction Δ b 0 0 := .hyp .here
  have t := (s.lift .raw).weaken b
  rw [Compose.weaken,rSound] at t
  have a : Deduction Δ (either (up u) .here) 64 12 := by
    apply (orL (record (u:=up u) (v:=.here) t
      (r.right.enlarge (by simp only [formulaRank,litRank,edgeRank]; decide) (by decide)))).enlarge
    · simp only [formulaRank,readyRank]; decide
    · decide
  have p : Deduction Δ ((track u y).weakenFree Kind.raw) 64 16 := by
    rw [Compose.weaken,rTrack]
    exact finishTrack (r.left.enlarge (by simp only [formulaRank,litRank,edgeRank]; decide)
      (by decide)) a
  apply (h.exE (b:=b) (q:=track u y) p).enlarge
  · simp only [b,formulaRank,litRank,edgeRank,trackRank]; decide
  · decide

theorem viaBack (s : Deduction Γ (sound c) 64 4)
    (h : Deduction Γ (leftMatch c y u) 64 12) :
    Deduction Γ (track u y) 64 24 := by
  let b := (lit .here (up y)).conj (edge (up c) .here (up u))
  let Δ := b :: liftHyps .raw Γ
  have r : Deduction Δ b 0 0 := .hyp .here
  have t := (s.lift .raw).weaken b
  rw [Compose.weaken,rSound] at t
  have a : Deduction Δ (either (up u) .here) 64 12 := by
    apply (orR (record (u:=.here) (v:=up u) t
      (r.right.enlarge (by simp only [formulaRank,litRank,edgeRank]; decide) (by decide)))).enlarge
    · simp only [formulaRank,readyRank]; decide
    · decide
  have p : Deduction Δ ((track u y).weakenFree Kind.raw) 64 16 := by
    rw [Compose.weaken,rTrack]
    exact finishTrack (r.left.enlarge (by simp only [formulaRank,litRank,edgeRank]; decide)
      (by decide)) a
  apply (h.exE (b:=b) (q:=track u y) p).enlarge
  · simp only [b,formulaRank,litRank,edgeRank,trackRank]; decide
  · decide

end Merge
end Q5Bounds.Frontend.CodeInduction.Quot
end
