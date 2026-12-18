import Q5Bounds.Q5.Lower.Frontend.CodeUnionCollect

/-! # Four and five parameter closures of Collection -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.RawCollect
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx lower)
open Graph (C up coded edgeRank codedRank)
open Compose (atRaw rCoord rEdge rConj rIff rImp)
open Merge (liftC)
open Force (K Pf)
open GraphKit (ambient depth)
open ForcedFinish.Link (quantified both)
open ForcedFinish.Link.Accept.Natural (ambientCost shift)
variable {F : Ctx} {Γ : Assumptions F} {G : Ctx} {k d n : Nat}
  {x y z a b t w u v : Idx F} {c l : C F}
  {P : HF.Formula (n+2)} {σ : Fin n → Idx F}

open Atoms.Equation (allIn forEach closeFour closeFive)
open VonNeumannArithmetic (ex)
open SetArithmetic (rename)

def sentenceAt (i : Fin n) (P : HF.Formula (n+2)) : HF.Formula n :=
  (allIn i (ex P)).imp (ex (forEach i.succ 0 (rename (omitBound n) P)))

theorem interpret (i : Fin n) (P : HF.Formula (n+2)) (σ : Fin n → Idx F) :
    ambient (sentenceAt i P) (nm ∘ σ) = collection P σ (σ i) := by
  let v := nm ∘ σ
  let consequent : Form (.raw :: .raw :: .raw :: F) → Form F := fun q =>
    quantified (((guard top).imp ((mem .here (up (up (σ i)))).imp
      (quantified (both (mem .here (up (up .here))) q)))).forallFreeTop Kind.raw)
  let antecedent : Form (.raw :: .raw :: F) → Form F := fun q =>
    ((guard top).imp ((mem .here (up (σ i))).imp (quantified q))).forallFreeTop Kind.raw
  change (antecedent (ambient P (extend (extend v)))).imp
    (consequent (ambient (rename (omitBound n) P) (extend (extend (extend v))))) = _
  rw [Local.ambientRename]
  have g : extend (extend v) = Fin.cases (nm .here) (Fin.cases (nm (up .here))
      (nm ∘ up ∘ up ∘ σ)) := funext (Fin.cases rfl (Fin.cases rfl fun _ => rfl))
  have h : extend (extend (extend v)) ∘ omitBound n =
      Fin.cases (nm .here) (Fin.cases (nm (up .here)) (nm ∘ up ∘ up ∘ up ∘ σ)) :=
    funext (Fin.cases rfl (Fin.cases rfl fun _ => rfl))
  rw [h,g]
  rfl

def more (σ : Fin n → Idx F) : Fin (n+1) → Idx (.raw :: F) :=
  Fin.cases .here (up ∘ σ)

def moreGuards (l : Guards Γ σ) : Guards (Quot.Input.add Γ) (more σ) := by
  refine Fin.cases ?_ ?_
  · exact .here
  · intro j
    have h := l j
    have r : Ref (liftHyps .raw Γ) ((guard (nm (σ j))).weakenFree Kind.raw) := by
      clear l
      generalize guard (nm (σ j)) = u at h ⊢
      induction h with
      | here => exact .here
      | there _ ih => exact .there ih
    exact .there r

def none : Fin 0 → Idx Uniform.inputScope := Fin.elim0

def noneGuards : Guards context none := fun i => i.elim0

private theorem push {q : HF.Formula (n+1)}
    (r : depth q ≤ 115)
    (a : Deduction (Quot.Input.add Γ) (ambient q (nm ∘ more σ)) K d) :
    Deduction Γ (ambient (.all q) (nm ∘ σ)) K (d+2) := by
  change Deduction Γ (((guard top).imp (ambient q (extend (nm ∘ σ)))).forallFreeTop Kind.raw) _ _
  rw [show extend (nm ∘ σ) = nm ∘ more σ from funext (Fin.cases rfl fun _ => rfl)]
  apply a.intro.allI.enlarge _ le_rfl
  have q := ambientCost q (nm ∘ more σ)
  simp only [K,formulaRank,guardRank]; omega

theorem sentenceDepth (p : depth P ≤ 90) (i : Fin n) : depth (sentenceAt i P) ≤ 105 := by
  simp only [sentenceAt,Atoms.Equation.forEachDepth,allIn,depth,GraphKit.depth_rename,
    GraphKit.depth_ex]; omega

theorem atFour {P : HF.Formula 6} (p : depth P ≤ 90) :
    Deduction context (ambient (closeFour (sentenceAt 0 P)) Fin.elim0) K 16301 := by
  let i : Fin 4 := 0
  let v := more (more (more (more none)))
  have h := inputs.add.add.add.add
  have g := moreGuards (moreGuards (moreGuards (moreGuards noneGuards)))
  have j := collect p h (by decide) (by decide) (by decide) (g i) g
  rw [← interpret i P v] at j
  have u := sentenceDepth p i
  have a := push (σ:=more (more (more none))) (u.trans (by decide)) j
  have b := push (σ:=more (more none)) (by rw [depth]; omega) a
  have c := push (σ:=more none) (by simp only [depth]; omega) b
  have d := push (σ:=none) (by simp only [depth]; omega) c
  rw [show nm ∘ none = Fin.elim0 from funext (fun i => i.elim0)] at d
  exact d

theorem atFive {P : HF.Formula 7} (p : depth P ≤ 90) :
    Deduction context (ambient (closeFive (sentenceAt 0 P)) Fin.elim0) K 16303 := by
  let i : Fin 5 := 0
  let v := more (more (more (more (more none))))
  have h := inputs.add.add.add.add.add
  have g := moreGuards (moreGuards (moreGuards (moreGuards (moreGuards noneGuards))))
  have j := collect p h (by decide) (by decide) (by decide) (g i) g
  rw [← interpret i P v] at j
  have u := sentenceDepth p i
  have a := push (σ:=more (more (more (more none)))) (u.trans (by decide)) j
  have b := push (σ:=more (more (more none))) (by rw [depth]; omega) a
  have c := push (σ:=more (more none)) (by simp only [depth]; omega) b
  have d := push (σ:=more none) (by simp only [depth]; omega) c
  have e := push (σ:=none) (by simp only [depth]; omega) d
  rw [show nm ∘ none = Fin.elim0 from funext (fun i => i.elim0)] at e
  exact e

end Q5Bounds.Frontend.SetProof.RawCollect
end
