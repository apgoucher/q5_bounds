import Q5Bounds.Q5.Lower.Frontend.ForcingGraphAssemble
import Q5Bounds.Q5.Lower.Frontend.ForcingAmbientScope

/-! # Moving formulas with several graph parameters -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx)
open Graph (C up)
open GraphKit (ambient depth Clause)
open ForcedFinish.Link.Accept.Natural (ambientCost)
open ForcedFinish.Link (both)
open VonNeumannArithmetic (entry andF)
open Force (K)
open Stored (H D Moves J law)
open RawCollect (guardRank)
open GraphSetup (names)
open private Clause.keep Clause.slot Clause.block Clause.depth_block Clause.each
  from Q5Bounds.Q5.Lower.GraphClauses
variable {F : Ctx} {Γ : Assumptions F} {d h k n : Nat}
  {ι : VariableRenaming names F} {a b : Idx F}

/-! ## The graph and its scope below the move clause's binders -/

/-- Two blocks of six quantifiers cost 24 scope extensions.
Opening the tuple of edges consumes one more. -/
def MoveBody (P : HF.Formula n) : Prop :=
  ∀ {F : Ctx} {Γ : Assumptions F} {ι : VariableRenaming names F} {a b : Idx F} {d : Nat},
    Moves Γ (ι .here) a d → d ≤ 30 → TestScope Γ ι (112+d) →
    D Γ (Stored.law (ι .here) a b) 50100 → ∀ x y : Fin n → Idx F,
    (∀ i, H Γ (x i) 1000) → (∀ i, H Γ (y i) 1000) → (∀ i, D Γ (J b (x i) (y i)) 1000) →
    D Γ ((ambient P (nm ∘ x)).imp (ambient P (nm ∘ y))) (2^253) ∧
    D Γ ((ambient P (nm ∘ y)).imp (ambient P (nm ∘ x))) (2^253)

structure World (Γ : Assumptions F) (ι : VariableRenaming names F) (a b : Idx F) (d : Nat) :
    Prop where
  moves : Moves Γ (ι .here) a d
  scope : TestScope Γ ι (112+d)
  record : D Γ (Stored.law (ι .here) a b) (50010+d)

theorem World.weaken (w : World Γ ι a b d) (q : Form F) :
    World (q::Γ) ι a b (d+1) :=
  ⟨w.moves.weaken q,w.scope.weaken q,w.record.weaken q⟩

theorem World.lift (w : World Γ ι a b d) :
    World (liftHyps .raw Γ) (fun i => .there (ι i)) (up a) (up b) (d+1) :=
  ⟨w.moves.lift,w.scope.lift .raw,Stored.liftLaw w.record⟩

abbrev initial : VariableRenaming names (.raw :: .raw :: Uniform.inputScope) :=
  fun i => .there (.there (.there i))

theorem World.start : World opened initial (up .here) .here 0 :=
  ⟨Stored.movesOpened,(((TestScope.start.lift .raw).weaken Local.GraphDomain.packet).lift .raw).weaken
    (roster classKey .here),Stored.entryLaw⟩

/-! ## Closing a tuple of guarded variables

The graph index survives the whole tuple. Every variable in the
resulting environment, old or new, is still accompanied by its guard.
-/

section
open private Stored.guardedForall Stored.readAll Stored.fresh
  from Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunction

private theorem moreLive (σ : Fin k → Idx F)
    (live : ∀ i, H Γ (σ i) (100+d)) :
    ∀ i, H (guard top :: liftHyps .raw Γ) (Stored.fresh σ i) (100+(d+2)) := by
  intro i
  induction i using Fin.cases with
  | zero => exact (Deduction.hyp .here).enlarge (Nat.zero_le _) (Nat.zero_le _)
  | succ j => exact (((live j).lift .raw).weaken _).enlarge le_rfl (by omega)

private theorem guarded (P : HF.Formula (k+1)) (σ : Fin k → Idx F)
    (size : depth P ≤ 690)
    (r : D (guard top :: liftHyps .raw Γ) (ambient P (nm ∘ Stored.fresh σ)) h) :
    D Γ (ambient (.all P) (nm ∘ σ)) (h+2) := by
  rw [Stored.readAll]
  apply r.intro.allI.enlarge _ le_rfl
  have s := ambientCost P (nm ∘ Stored.fresh σ)
  simp only [formulaRank,guardRank,K]
  omega

theorem World.blocks (w : World Γ ι a b d)
    (σ : Fin k → Idx F) (r : Fin k) (graph : σ r = b)
    (live : ∀ i, H Γ (σ i) (100+d)) (P : HF.Formula (k+n)) (size : depth P + n ≤ 690)
    (body : ∀ {G : Ctx} {Δ : Assumptions G} {ι' : VariableRenaming names G}
        {a' b' : Idx G} {e : Nat}, World Δ ι' a' b' e → e = d+2*n →
        ∀ τ : Fin (k+n) → Idx G, τ (Clause.keep n r) = b' →
          (∀ i, H Δ (τ i) (100+e)) → D Δ (ambient P (nm ∘ τ)) h) :
    D Γ (ambient (Clause.block n P) (nm ∘ σ)) (h+2*n) := by
  induction n generalizing h with
  | zero => exact body w rfl σ graph live
  | succ n ih =>
    rw [Clause.block]
    refine (ih (h:=h+2) (.all P) (by rw [depth];omega) ?_).enlarge le_rfl (by omega)
    intro G Δ ι' a' b' e t eq τ atGraph guards
    refine guarded P τ (by omega) (body (t.lift.weaken (guard top)) (by omega)
      (Stored.fresh τ) ?_ (moreLive τ guards))
    exact congrArg up atGraph
end

/-! ## Decomposing a tuple of entries in the stored graph -/

section
open private ForcedFinish.Link.Convert.get from Q5Bounds.Q5.Lower.Frontend.CodeLinkLogic
open GraphKit (depth_and depth_rename)

private theorem splitTuple (P : Fin n → HF.Formula k) (σ : Fin k → Idx F)
    (sz : depth (Clause.each P) ≤ 690)
    (t : D Γ (ambient (Clause.each P) (nm ∘ σ)) d) :
    ∀ i, D Γ (ambient (P i) (nm ∘ σ)) (d+8*n) := by
  induction n generalizing d with
  | zero => exact fun i => i.elim0
  | succ n ih =>
    have rank := ambientCost (Clause.each P) (nm ∘ σ)
    have room : formulaRank (ambient (Clause.each P) (nm ∘ σ)) + 16 ≤ K := by
      unfold K; omega
    rw [Clause.each] at t sz room
    obtain ⟨l,r⟩ := ForcedFinish.Link.Convert.get
      (p:=ambient (P 0) (nm ∘ σ)) (q:=ambient (Clause.each (P ∘ Fin.succ)) (nm ∘ σ)) room t
    intro i
    induction i using Fin.cases with
    | zero => exact l.enlarge le_rfl (by omega)
    | succ i =>
      exact (ih (P ∘ Fin.succ) (by rw [depth_and] at sz; omega) r i).enlarge le_rfl (by omega)

private theorem joinPair {p q : Form F}
    (left : D Γ p d) (right : D Γ q d) (rank : formulaRank (both p q) ≤ 3000) :
    D Γ (both p q) (d+4) := by
  let N := p.imp (q.imp .falsum)
  have t : D (N::Γ) N 0 := (Deduction.hyp .here).enlarge (Nat.zero_le _) le_rfl
  apply ((t.mp (left.weaken N)).mp (right.weaken N)).intro.enlarge _ (by omega)
  simp only [both,N,formulaRank,K] at rank ⊢
  omega

def pairedMove (P : HF.Formula n) (r : Fin k) (x y : Fin n → Fin k) : HF.Formula k :=
  let L := SetArithmetic.rename x P
  let R := SetArithmetic.rename y P
  .imp (Clause.each (fun i => entry r (x i) (y i))) (andF (.imp L R) (.imp R L))

private theorem readAnd (P Q : HF.Formula k) (σ : Fin k → Idx F) :
    ambient (andF P Q) (nm ∘ σ) = both (ambient P (nm ∘ σ)) (ambient Q (nm ∘ σ)) := rfl

open private Stored.readImp from Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunction

theorem World.paired (w : World Γ ι a b d) (hd : d ≤ 29)
    (σ : Fin k → Idx F) (r : Fin k) (graph : σ r = b)
    (live : ∀ i, H Γ (σ i) (100+d)) (P : HF.Formula n)
    (x y : Fin n → Fin k) (small : n ≤ 6) (size : depth (pairedMove P r x y) ≤ 690)
    (body : MoveBody P) :
    D Γ (ambient (pairedMove P r x y) (nm ∘ σ)) (2^253+5) := by
  let links := fun i => entry r (x i) (y i)
  let N := ambient (Clause.each links) (nm ∘ σ)
  let L := SetArithmetic.rename x P
  let R := SetArithmetic.rename y P
  let Q := andF (.imp L R) (.imp R L)
  change depth ((Clause.each links).imp Q) ≤ _ at size
  rw [depth] at size
  have old : D (N::Γ) N 0 := (Deduction.hyp .here).enlarge (Nat.zero_le _) le_rfl
  have exactEntry (i : Fin n) : D (N::Γ) (J b (σ (x i)) (σ (y i))) 1000 := by
    have t := splitTuple links σ (by omega) old i
    unfold links at t
    rw [Stored.readEntry,graph] at t
    exact t.enlarge le_rfl (by omega)
  have new := w.weaken N
  obtain ⟨fwd,rev⟩ := body new.moves (by omega) new.scope (new.record.enlarge le_rfl (by omega))
    (σ ∘ x) (σ ∘ y) (fun i => ((live (x i)).weaken N).enlarge le_rfl (by omega))
    (fun i => ((live (y i)).weaken N).enlarge le_rfl (by omega)) exactEntry
  have q := ambientCost Q (nm ∘ σ)
  have nr := ambientCost (Clause.each links) (nm ∘ σ)
  have answer : D (N::Γ) (ambient Q (nm ∘ σ)) (2^253+4) := by
    have sr : formulaRank (ambient Q (nm ∘ σ)) ≤ 3000 := by omega
    unfold Q L R at sr ⊢
    rw [readAnd,Stored.readImp,Stored.readImp,Local.ambientRename,Local.ambientRename] at sr ⊢
    exact joinPair fwd rev sr
  change D Γ (N.imp (ambient Q (nm ∘ σ))) _
  apply answer.intro.enlarge _ le_rfl
  simp only [formulaRank,N,K]
  omega
end

/-! ## Closing the move law over the stored graph
The two tuples of quantified objects share the same retained graph.
The conjunction of their edges is opened only inside both blocks.
-/

private theorem graphLive : H opened .here 100 := by
  have v : Deduction opened (roster classKey .here) 0 0 := .hyp .here
  apply v.left.enlarge _ (by decide)
  have r := rosterRank classKey .here
  change max 0 (formulaRank ((roster classKey .here).imp (guard top))) ≤ K
  rw [formulaRank,RawCollect.guardRank]
  unfold K
  omega

theorem moveLaw (P : HF.Formula n) (arity : n ≤ 6) (hp : depth P ≤ 580)
    (body : MoveBody P) : D opened (atGraph .here (Clause.move P).law) (2^253+100) := by
  let r := Clause.keep (k:=1) n 0
  let e := Clause.keep (k:=1+n) n r
  let x := Clause.keep (k:=1+n) n ∘ Clause.slot (k:=1) n
  let y := Clause.slot (k:=1+n) n
  let B := pairedMove P e x y
  let inner := Clause.block (k:=1+n) n B
  have sz : depth ((Clause.move P).law) ≤ depth P + 5*n + 40 := Clause.depth_law _
  change depth (Clause.block (k:=1) n inner) ≤ _ at sz
  rw [Clause.depth_block] at sz
  have sz' : depth inner ≤ 690 := by omega
  unfold inner at sz'
  rw [Clause.depth_block] at sz'
  refine (World.start.blocks (n:=n) (h:=2^253+5+2*n) (fun _ : Fin 1 => .here) 0 rfl
     (fun _ => graphLive) inner (by omega) ?_).enlarge le_rfl (by omega)
  intro F Γ ι a b d w dw σ marked live
  refine w.blocks (n:=n) (h:=2^253+5) σ r marked live B sz' ?_
  intro G Δ j a' b' d' w' dw' τ marked' live'
  exact w'.paired (by omega) τ e marked' live' P x y arity (by show depth B ≤ 690; omega) body

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble
end
