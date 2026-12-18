import Q5Bounds.Q5.Lower.Frontend.CodeUnionLiteral

/-! # Guarded interpretation of a bounded collection argument -/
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

open private Q5Bounds.Frontend.Sets.rename_exists from Q5Bounds.Frontend.Sets
open private ForcedFinish.Link.price from Q5Bounds.Q5.Lower.Frontend.CodeLinkBind
open VonNeumannArithmetic (ex andF)
open GraphKit (depth_ex depth_and depth_rename)
open SetArithmetic (rename)

def need (P : HF.Formula (n+2)) (σ : Fin n → Idx F) (x : Idx F) : Form F :=
  quantified (readAt P (up ∘ σ) (up x) .here)

def answer (P : HF.Formula (n+2)) (σ : Fin n → Idx F) (x b : Idx F) : Form F :=
  quantified (both (mem .here (up b)) (readAt P (up ∘ σ) (up x) .here))

def total (P : HF.Formula (n+2)) (σ : Fin n → Idx F) (a : Idx F) : Form F :=
  ((guard top).imp ((mem .here (up a)).imp (need P (up ∘ σ) .here))).forallFreeTop Kind.raw

def bounded (P : HF.Formula (n+2)) (σ : Fin n → Idx F) (a b : Idx F) : Form F :=
  ((guard top).imp ((mem .here (up a)).imp (answer P (up ∘ σ) .here (up b)))).forallFreeTop Kind.raw

def collection (P : HF.Formula (n+2)) (σ : Fin n → Idx F) (a : Idx F) : Form F :=
  (total P σ a).imp (quantified (bounded P (up ∘ σ) (up a) .here))

theorem needRank (p : depth P ≤ 90) (σ : Fin n → Idx F) (x : Idx F) :
    formulaRank (need P σ x) ≤ 390 := by
  have h := readRank p (up ∘ σ) (up x) .here
  simp only [need,quantified,formulaRank,formulaRank_all,guardRank]; omega

theorem answerRank (p : depth P ≤ 90) (σ : Fin n → Idx F) (x b : Idx F) :
    formulaRank (answer P σ x b) ≤ 400 := by
  have h := readRank p (up ∘ σ) (up x) .here
  have u := memRank .here (up b)
  simp only [answer,quantified,both,formulaRank,formulaRank_all,guardRank]; omega

theorem totalRank (p : depth P ≤ 90) (σ : Fin n → Idx F) (a : Idx F) :
    formulaRank (total P σ a) ≤ 400 := by
  have h := needRank p (up ∘ σ) .here
  have u := memRank .here (up a)
  simp only [total,formulaRank,formulaRank_all,guardRank]; omega

theorem boundedRank (p : depth P ≤ 90) (σ : Fin n → Idx F) (a b : Idx F) :
    formulaRank (bounded P σ a b) ≤ 410 := by
  have h := answerRank p (up ∘ σ) .here (up b)
  have u := memRank .here (up a)
  simp only [bounded,formulaRank,formulaRank_all,guardRank]; omega

theorem collectionRank (p : depth P ≤ 90) (σ : Fin n → Idx F) (a : Idx F) :
    formulaRank (collection P σ a) ≤ 425 := by
  have h := totalRank p σ a
  have u := boundedRank p (up ∘ σ) (up a) .here
  simp only [collection,quantified,formulaRank,formulaRank_all,guardRank]; omega

theorem rMem (ρ : VariableRenaming F G) (x y : Idx F) :
    (mem x y).renameFree ρ = mem (ρ x) (ρ y) := by
  rw [memOpen,Q5Bounds.Frontend.Sets.rename_exists,rConj,Compose.rEp,memOpen]; rfl

theorem rNeed (ρ : VariableRenaming F G) (P : HF.Formula (n+2))
    (σ : Fin n → Idx F) (x : Idx F) :
    (need P σ x).renameFree ρ = need P (fun i => ρ (σ i)) (ρ x) := by
  simp only [need,quantified,rImp,rename_forall,rRead]; rfl

theorem rAnswer (ρ : VariableRenaming F G) (P : HF.Formula (n+2))
    (σ : Fin n → Idx F) (x b : Idx F) :
    (answer P σ x b).renameFree ρ = answer P (fun i => ρ (σ i)) (ρ x) (ρ b) := by
  simp only [answer,quantified,both,rImp,rename_forall,rRead,rMem]; rfl

theorem rTotal (ρ : VariableRenaming F G) (P : HF.Formula (n+2))
    (σ : Fin n → Idx F) (a : Idx F) :
    (total P σ a).renameFree ρ = total P (fun i => ρ (σ i)) (ρ a) := by
  simp only [total,rImp,rename_forall,rNeed,rMem]; rfl

/-- Keep the output and input, skipping the extra slot for the collecting set. -/
def omitBound (n : Nat) : Fin (n+2) → Fin (n+3) :=
  Fin.cases 0 (Fin.cases 1 (fun i => i.succ.succ.succ))

def boundedEx (P : HF.Formula (n+2)) : HF.Formula (n+2) :=
  ex (andF (.mem 0 2) (rename (omitBound n) P))

theorem exDepth (p : depth P ≤ 90) : depth (boundedEx P) ≤ 100 := by
  simp only [boundedEx,depth_ex,depth_and,depth,depth_rename]; omega

def extend {m : Nat} (v : Fin m → Raw F) : Fin (m+1) → Raw (.raw :: F) :=
  Fin.cases top (fun i => (v i).weakenFree Kind.raw)

theorem answerEq (P : HF.Formula (n+2)) (σ : Fin n → Idx F) (x b : Idx F) :
    RawSeparate.atArg (boundedEx P) (Fin.cases b σ) x = answer P σ x b := by
  let v : Fin (n+2) → Raw F := Fin.cases (nm x) (nm ∘ Fin.cases b σ)
  change quantified (both (mem .here (up b))
    (ambient (rename (omitBound n) P) (extend v))) = _
  rw [Local.ambientRename,answer,readAt]
  apply congrArg quantified
  apply congrArg (both (mem .here (up b)))
  exact congrArg (ambient P) (funext (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))

theorem unpack (p : depth P ≤ 90) (σ : Fin n → Idx F) (x : Idx F) :
    Deduction Γ ((need P σ x).imp (found P σ x)) K 27 := by
  let q := readAt P (up ∘ σ) (up x) .here
  let Δ := q :: guard top :: liftHyps .raw Γ
  have k : formulaRank q ≤ 378 := readRank p ..
  have r : Deduction Δ ((guard top).conj q) K 2 := by
    have a : Deduction Δ (guard top) 0 0 := .hyp (.there .here)
    have b : Deduction Δ q 0 0 := .hyp .here
    apply (a.andI b).enlarge _ le_rfl
    simp only [K,formulaRank,guardRank]; omega
  obtain ⟨u,ur,uh⟩ := r
  have h : Deduction (need P σ x :: Γ) (found P σ x) K 26 :=
    ForcedFinish.Link.price (p:=q) (q:=(guard top).conj q) (by unfold K; omega)
      (by simp only [K,formulaRank,guardRank]; omega) (by decide) u ur uh rfl
  apply h.intro.enlarge _ le_rfl
  have t := needRank p σ x
  have y := foundRank p σ x
  simp only [K,formulaRank]; omega

end Q5Bounds.Frontend.SetProof.RawCollect
end
