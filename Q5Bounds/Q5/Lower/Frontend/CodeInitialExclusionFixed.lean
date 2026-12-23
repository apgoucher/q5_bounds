import Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionFixedAt

/-! # Eliminating the two fixed-point premises of the solution request

The caller only needs to present a positive solution at a stronger
condition in the larger order. The condition and the checked ordinal
have been fixed before that condition is chosen.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CutoffCompactness ScopeCalculus MoveLive
open CodeInduction
open CodeInduction.Quot
open SetArithmetic (three)
open GraphKit (depth depth_rename)
open GraphKit.Premise (atIndex)
open Force (Pf K)
open Hierarchy.FirstHead
open GroundRules (Ready)
open Q5Bounds.Choice (solution)
open Source.Forcing.Realize.Critical
open private Stored.grow from Q5Bounds.Q5.Lower.Frontend.ForcingGraphEdgeBackRow

variable {n : Nat} {Γ : List (HF.Formula n)} {E q t C B r x : Fin n}

def fixedTheory : List (HF.Formula 7) :=
  CheckLow.rules.map (fun r => Order.closed 7 r.sentence)

theorem fixedPaid : Shared fixedTheory := by
  refine ⟨liveSeven,?_⟩
  intro p hp
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hp
  rw [Line.read_ambient,Order.closed,Local.ambientRename,
    show (nm ∘ seven) ∘ (Fin.elim0 : Fin 0 → Fin 7) = Fin.elim0 from funext fun i => i.elim0]
  exact Stored.grow (atRanks (CheckLow.paidAtInput z hz))

private theorem depthClose {m} (p : HF.Formula m) :
    depth (Foundation.close p) = depth p + m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Foundation.close,ih,depth]; omega

theorem fixedCost (p : HF.Formula 7) (hp : p ∈ fixedTheory) : price p ≤ K := by
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hp
  have h := z.safe
  rw [price,Order.closed,depth_rename,GroundRules.Rule.sentence,depthClose]
  unfold K
  omega

theorem fixedLength : fixedTheory.length = 15 := rfl

def Reply (Γ : List (HF.Formula n)) (q t C B r x : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ v, Pf Δ (.mem v (f C)) (2^250) → Pf Δ (entry (f B) v (f q)) (2^250) →
    Pf Δ (First.tr v (f C) (f B) (three (f r) (f x) (f t)) solution) (2^250) →
    Pf Δ .bot (2^250+5)

theorem Deliver.reply (a : Deliver Γ E q t C B r x)
    (eq : Pf Γ (entry E q q) (2^248)) (et : Pf Γ (entry E t t) (2^248)) :
    Reply Γ q t C B r x := by
  intro m Δ f i
  have q' := Force.carry i eq
  have t' := Force.carry i et
  rw [Decide.Graph.entryEq] at q' t'
  exact a i q' t'

def Positive (Φ : List (HF.Formula 7)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {f : Fin 7 → Fin n}, Force.extend f Φ Γ →
    Initial.Context Γ (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) →
    Pf Γ (atIndex GraphKit.Orders.both (f 5)) (2^241) →
    ∀ p t η r x C B T C' B' r' x' q,
    LocalFailure Γ (f 1) (f 5) p t η r x C B T →
    Images Γ (f 0) C B r x (f 6) C' B' r' x' →
    SiteAt Γ C B (f 5) → SiteAt Γ C' B' (f 6) →
    Pf Γ (.mem q C) 0 → Pf Γ (entry B q p) (2^239+32) →
    Pieces Γ q C B r x t → Reply Γ q t C' B' r' x' →
    Pf Γ .bot (2^250+2^249)

theorem Positive.solve {Φ : List (HF.Formula 7)} (a : Positive Φ) :
    Solve (fixedTheory ++ Φ) := by
  intro n Γ f i c o p t η r x C B T C' B' r' x' q z images low high v qp parts deliver
  have paid : Ready (fixedTheory ++ Φ) CheckLow.rules := GroundRules.ready _ _
  have j : Force.extend f Φ Γ := fun _ h => i _ (List.mem_append_right _ h)
  exact a j c o p t η r x C B T C' B' r' x' q z images low high v qp parts
    (deliver.reply (conditionFixed c.toCore low v)
      (checkFixed c.toCore low (paid.map i) z.shorter z.check))

theorem ofPositive {Φ : List (HF.Formula 7)}
    (s : Shared Φ) (cost : ∀ p ∈ Φ, price p ≤ K) (len : Φ.length ≤ 2^237)
    (stable : Stable Φ) (a : Positive Φ) : Exclusion := by
  refine ofSolution (Shared.append fixedPaid s) ?_ ?_
    (by have z : Stable fixedTheory := Stable.closedMap CheckLow.rules _; exact fun {_} f g e => Stable.append z stable f g e) a.solve
  · intro p h
    exact (List.mem_append.mp h).elim (fixedCost p) (cost p)
  · rw [List.length_append,fixedLength]; omega

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
end
