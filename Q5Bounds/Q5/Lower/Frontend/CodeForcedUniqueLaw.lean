import Q5Bounds.Q5.Lower.Frontend.CodeForcedUniqueDecide

/-! # A closed forced comparison principle for iteration graphs

For arbitrary names for the endpoint and the two graphs, the initial
and successor clauses imply agreement at every numerical index. This
uses one ordinary ground induction and no forced Separation instance.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.ForcedUnique.Indices
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename three)
open GraphKit (depth depth_rename)
open Force Decide
open Decide.Numericity (Cases)
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof
attribute [local irreducible] Force.tr checkAt

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p a b x y : Fin n} {σ : Fin 3 → Fin n}

def indices : HF.Formula 3 := .all (.imp (number 0) test)
def clauses := base.imp (advance.imp indices)
def law : HF.Formula 0 := .all (.all (.all clauses))

theorem depthIndices : depth indices ≤ 1002 := by
  have h : depth (number (0 : Fin 4)) ≤ 1000 := of_decide_eq_true rfl
  simp only [indices,depth,depthTest]
  omega

theorem depthClauses : depth clauses ≤ 1004 := by
  have a := depthBase
  have b := depthAdvance
  have c := depthIndices
  simp only [clauses,depth]
  omega

theorem depthLaw : depth law ≤ 1007 := by
  have h := depthClauses
  simp only [law,depth]
  omega

theorem allIndices (s : Facts Γ w) (r : Rows Γ w p σ 600) :
    Pf Γ (tr w p σ indices) (2^250+212) := by
  have sm : depth ((number (0 : Fin 4)).imp test) ≤ B+4 := by
    have h := depthIndices
    rw [indices,depth] at h
    unfold B; omega
  refine forallI (u:=.imp (number 0) test) (d:=2^250+206)
    (depthIndices.trans (by decide)) ?_
  intro m Δ f i x live
  refine belowI (a:=number 0) (b:=test) (d:=2^250+196) sm ?_
  intro k Θ g j q v l num
  have a := (s.map i).map j
  have b := ((r.map i).map j).lower a.data.order (pad v (by decide)) (pad l (by decide))
  rw [show g ∘ Fin.cases x (f ∘ σ) = Fin.cases (g x) (g ∘ f ∘ σ) from
    funext (Fin.cases rfl fun _ => rfl)] at num ⊢
  exact atName (x:=g x) a b (by decide) (pad (carry j live) (by decide)) num

theorem forceClauses (s : Facts Γ w) (p : Fin n) (σ : Fin 3 → Fin n)
    (live : ∀ j, Pf Γ (named w (σ j)) 512) :
    Pf Γ (tr w p σ clauses) (2^250+232) := by
  have sm : depth (advance.imp indices) ≤ B+4 := by
    have h := depthClauses
    rw [clauses,depth] at h
    unfold B; omega
  refine belowI (a:=base) (b:=advance.imp indices) (d:=2^250+222)
    (depthClauses.trans (by decide)) ?_
  intro m Δ f i q v _ init
  refine belowI (a:=advance) (b:=indices) (d:=2^250+212) sm ?_
  intro k Θ g j t vt l step
  have S := (s.map i).map j
  have z := Force.down S.data.order (depthBase.trans (by decide))
    (pad (carryValid j v) (by decide)) (pad vt (by decide)) (pad l (by decide)) (carryTr j init)
  refine allIndices S ⟨pad vt (by decide),?_,?_,pad step (by decide)⟩
  · intro a
    exact pad (carry (Force.comp i j) (live a)) (by decide)
  · exact pad z (by have h := depthBase; unfold T; omega)

theorem forceLaw (s : Facts Γ w) (p : Fin n) :
    Pf Γ (tr w p Fin.elim0 law) (2^250+250) := by
  have h := depthClauses
  refine forallI (u:=.all (.all clauses)) (d:=2^250+244) (depthLaw.trans (by decide)) ?_
  intro m Δ f i z lz
  refine forallI (u:=.all clauses) (d:=2^250+238) (by simp only [depth,B]; omega) ?_
  intro k Θ g j y ly
  refine forallI (u:=clauses) (d:=2^250+232) (by rw [depth]; unfold B; omega) ?_
  intro r Λ u t x lx
  apply forceClauses (((s.map i).map j).map t)
  exact Fin.cases lx (Fin.cases (carry t ly)
    (Fin.cases (carry (Force.comp j t) lz) fun a => a.elim0))

variable {Ω : List (HF.Formula 1)}

theorem setupFacts (i : Atoms.Equation.Instances Ω) (h : closedAtInput ax ∈ Ω) :
    Facts (atSite (setupTheory Ω)) progressSite := by
  have F := setupFamily Ω
  have k := setupChecks i F
  have a := setupSite i
  exact ⟨a.data,(setupNumbers k).cases,DecisionInput.expand (setupDecision a F k),
    .tail _ (Order.Compose.source (k:=11) (setupKept h))⟩

theorem setup {g : Fin 12 → Fin n} (i : Atoms.Equation.Instances Ω)
    (h : closedAtInput ax ∈ Ω) (e : Force.extend g (atSite (setupTheory Ω)) Γ) (p : Fin n) :
    Pf Γ (tr (progressSite.map g) p Fin.elim0 law) (2^250+250) :=
  forceLaw ((setupFacts i h).map e) p

theorem built {g : Fin 12 → Fin n}
    (e : Force.extend g (atSite (setupTheory (withCollection (augment Ω)))) Γ) (p : Fin n) :
    Pf Γ (tr (progressSite.map g) p Fin.elim0 law) (2^250+250) :=
  setup (collectionInputs _) (collectionKept List.mem_cons_self) e p

end Q5Bounds.Frontend.SetProof.Search.Reflection.ForcedUnique.Indices
end
