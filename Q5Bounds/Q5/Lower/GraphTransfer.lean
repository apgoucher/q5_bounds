import Q5Bounds.Q5.Lower.GraphGuards

/-! # Transfer in the public language

The only hypotheses of a formula transfer are the actual graph atoms.
Each is discharged by an implication from a receipt.
-/
namespace Q5Bounds.Q5.Lower.GraphKit
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive MoveLive.Source
open MoveEntryOwner (Tuple Obj Value Within rename)
open MovePullFunding (Base)
open MoveLiveNest (IsSmallAt guardAt small_iff)
open MoveGraphRadiusKey (key)
open ScopeSupportFibres (Position)
open GraphEntry (bare)
variable {F U : Ctx} {i : Kind} {m V d e rank : Nat} {j : Fin (V+1)}

variable {C : Scope F V} {p : Form F}

def guardList : List (Gate F) → Form F → Form F
  | [], a => a
  | g :: gs, a => g.test.imp (guardList gs a)

theorem guardList_intro (gs : List (Gate F)) (bound : formulaRank (guardList gs p) ≤ V)
    (body : ∀ B : Scope F V,
      (∀ m x s, (B m).holds x s → (C m).holds x s ∧ ∀ g ∈ gs, Gate.holds x V g) →
        Claim B p d) :
    Claim C (guardList gs p) (d + 3 * gs.length) := by
  induction gs generalizing C with
  | nil => exact body C fun m x s h => ⟨h,by simp⟩
  | cons g gs ih =>
    have sub : formulaRank (guardList gs p) ≤ V := by
      rw [guardList,formulaRank] at bound
      omega
    refine Claim.raise (Claim.guard (g := g) (ih (C := assumeGate C g) sub ?_) bound) ?_
    · intro B ok
      apply body
      intro m x s h
      obtain ⟨⟨base,here⟩,rest⟩ := ok m x s h
      exact ⟨base,fun a ha => by
        rcases List.mem_cons.mp ha with rfl | mem
        · exact here
        · exact rest _ mem⟩
    · simp [cutCost]; omega

def indices : (U : Ctx) → List (Variable U Kind.raw)
  | [] => []
  | .raw :: U => .here :: (indices U).map Variable.there
  | .num :: U => (indices U).map Variable.there
  | .cls :: U => (indices U).map Variable.there

theorem covers {U : Ctx} (i : Variable U Kind.raw) : i ∈ indices U := by
  induction U with
  | nil => cases i
  | cons j U ih =>
    cases j <;> cases i <;> simp [indices,ih]

def links (g : Cls F) (ρ η : Actual U F) :=
  (indices U).map fun i => Gate.link g (ρ i) (η i)

def transfer (P : Form U) (g : Cls F) (ρ η : Actual U F) : Form F :=
  guardList (links g ρ η) ((inst P ρ).iff (inst P η))

def HasKey (C : Scope F V) (j : Fin (V+1)) (g : Cls F) :=
  ∀ m x s, (C m).holds x s → ∃ r D J G,
    Dual tables s j r D J G ∧ cls x g = .graph (key D J)

private def sendCode : Op := lambda 0 (.declare (.call 0 [1]))

private theorem relayPair {B : Scope F V} (P : Form U) (ρ η : Actual U F)
    (reach : formulaRank P + 1 < j.val)
    (wide : formulaRank ((inst P ρ).iff (inst P η)) + 1 ≤ V)
    (ok : ∀ m x s, (B m).holds x s → ∃ r D J G, Dual tables s j r D J G ∧
      Follows (key D J) (arguments ρ x) (arguments η x)) :
    Claim B ((inst P ρ).iff (inst P η)) 9 := by
  refine ⟨twoCuts 0 sendCode sendCode (.shuffle [1,0] 2 (.join (.call 1 [0]))),fun m => ?_⟩
  refine andI (S := atForm m ((inst P ρ).imp (inst P η)))
    (T := atForm m ((inst P η).imp (inst P ρ))) (L := 3) (R := 3)
    (p := sendCode) (d := sendCode) wide ?_ ?_
  · have le : formulaRank ((inst P ρ).imp (inst P η)) ≤ V := by
      simp only [formulaRank] at wide ⊢; omega
    refine arrowContext (Γ := []) (L := 0) le ?_
    intro x s E xs keep _ _ ctx frame
    obtain ⟨k,_,rfl,caller,next⟩ := frame.uncons
    obtain ⟨u,_,rfl,value,_⟩ := next.uncons
    obtain ⟨_,_,_,_,rel,same⟩ := ok m x s ctx
    exact rel.forward P reach same keep
      (keep.convert value (read_inst P ρ (fun _ => valueTerm_all _) x))
      (keep.convert caller (.kont (read_inst P η (fun _ => valueTerm_all _) x)))
  · have le : formulaRank ((inst P η).imp (inst P ρ)) ≤ V := by
      simp only [formulaRank] at wide ⊢; omega
    refine arrowContext (Γ := []) (L := 0) le ?_
    intro x s E xs keep _ _ ctx frame
    obtain ⟨k,_,rfl,caller,next⟩ := frame.uncons
    obtain ⟨u,_,rfl,value,_⟩ := next.uncons
    obtain ⟨_,_,_,_,rel,same⟩ := ok m x s ctx
    exact rel.backward P reach same keep
      (keep.convert value (read_inst P η (fun _ => valueTerm_all _) x))
      (keep.convert caller (.kont (read_inst P ρ (fun _ => valueTerm_all _) x)))

theorem transfer_intro {g : Cls F} (P : Form U) (ρ η : Actual U F)
    (graph : HasKey C j g) (reach : formulaRank P + 1 < j.val)
    (wide : formulaRank (transfer P g ρ η) ≤ V)
    (pair : formulaRank ((inst P ρ).iff (inst P η)) + 1 ≤ V)
    (same : ∀ i : Variable U .num, ρ i = η i)
    (closed : ∀ _ : Variable U .cls, False) :
    Claim C (transfer P g ρ η) (9 + 3 * (indices U).length) := by
  have n : (links g ρ η).length = (indices U).length := List.length_map _
  rw [← n]
  apply guardList_intro _ wide
  intro B ok
  refine relayPair P ρ η reach pair ?_
  intro m x s h
  obtain ⟨base,all⟩ := ok m x s h
  obtain ⟨r,D,J,G,rel,hit⟩ := graph m x s base
  refine ⟨r,D,J,G,rel,?_,?_,closed⟩
  · intro i
    have fact : Graph (cls x g) (raw x (ρ i)) (raw x (η i)) :=
      all (.link g (ρ i) (η i))
        (List.mem_map_of_mem (f := fun a => Gate.link g (ρ a) (η a)) (covers i))
    obtain ⟨k,eq,valid⟩ := fact
    have e : k = key D J := Value.graph.inj (eq.symm.trans hit)
    subst k
    exact valid
  · intro i
    change (ρ i).eval _ = (η i).eval _
    rw [same i]

end Q5Bounds.Q5.Lower.GraphKit
