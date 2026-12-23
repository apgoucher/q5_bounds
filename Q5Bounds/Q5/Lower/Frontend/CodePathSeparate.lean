import Q5Bounds.Q5.Lower.Frontend.CodePathSeparateWide

noncomputable section
namespace Q5Bounds.Frontend.SetProof.PathSeparate
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx lower)
open Graph (C up litRank)
open Compose (atRaw rConj rIff)
open Merge (liftC)
open GraphKit (ambient depth)
open ForcedFinish.Link (quantified both)
open ForcedFinish.Link.Accept.Natural (ambientCost shift)
open RawSeparate (atArg argShift)
open RawCollect (Inputs guardRank)
open private fwd iffIntro raiseRef from Q5Bounds.Q5.Lower.Frontend.CodeCoordOrder
variable {δ : Nat} {F G : Ctx} {Γ : Assumptions F} {k n d : Nat}
  {x y a b t : Idx F} {l : C F} {P : HF.Formula (n+1)} {σ : Fin n → Idx F}

open private Q5Bounds.Frontend.Sets.rename_exists from Q5Bounds.Frontend.Sets
open RawCollect (packet memberAt lowerRank)

/-! ## Closing the schema -/

open VonNeumannArithmetic (andF ex)
open GraphKit (depth_rename depth_and depth_ex)
open SetArithmetic (rename)

def describe (P : HF.Formula (n+1)) (σ : Fin n → Idx F) (a : Idx F) : Form (.raw :: F) :=
  let z := (.here : Idx (.raw :: .raw :: F))
  let m := mem z (up .here)
  let t := target P (up ∘ up ∘ σ) (up (up a)) z
  ((guard top).imp (both (m.imp t) (t.imp m))).forallFreeTop Kind.raw

theorem descRank (p : depth P ≤ (1000+δ)) (σ : Fin n → Idx F) (a : Idx F) :
    formulaRank (describe P σ a) ≤ (4070+4*δ) := by
  have t := targetRank p (up ∘ up ∘ σ) (up (up a)) .here
  have m := memRank (.here : Idx (.raw :: .raw :: F)) (up .here)
  simp only [describe,both,formulaRank_all,formulaRank,guardRank]
  omega

theorem specified (h : Inputs Γ d) (ed : d ≤ 30) (f : F.length ≤ 18) (g : Γ.length ≤ 15)
    (p : depth P ≤ (1000+δ)) (ga : Live Γ a) (s : ∀ i, Live Γ (σ i)) :
    Deduction (result P σ a :: liftHyps .raw Γ) (describe P σ a) (32768+4*δ) (27095+12*δ) := by
  let r := result P σ a
  let Δ := r :: liftHyps .raw Γ
  let Ξ := Quot.Input.add Δ
  have v : Ref Δ (owner P (up ∘ σ) (up a) .here) := .here
  have j : Ref Ξ (owner P (up ∘ up ∘ σ) (up (up a)) (up .here)) := .there (raiseOwner v)
  have l := (h.push .raw r).add.laws
  have le : 14140 + (d+2+2) + 3 ≤ 15000 := by omega
  have small : (.raw :: .raw :: F).length + 1 ≤ 21 := by simp; omega
  have short : Ξ.length + 2 ≤ 20 := by
    simp only [Ξ,Δ,Quot.Input.add,List.length_cons,liftHyps,List.length_map]; omega
  have x : Live Ξ .here := ⟨.here⟩
  have live : ∀ i, Live Ξ ((up ∘ up ∘ σ) i) :=
    fun i => ((s i).push r).push _
  have u := outgoingWide p l le small short ((ga.push r).push _) x live j
  have w := incomingWide p l le small short ((ga.push r).push _) x live j
  have t := targetRank p (up ∘ up ∘ σ) (up (up a)) .here
  have m := memRank (.here : Idx (.raw :: .raw :: F)) (up .here)
  have k := bothAt (δ:=δ) (p:=(mem .here (up .here)).imp
      (target P (up ∘ up ∘ σ) (up (up a)) .here))
    (by rw [formulaRank]; omega) (by rw [formulaRank]; omega) u w
  apply k.intro.allI.enlarge _ (by omega)
  simp only [both,formulaRank,guardRank]; omega

private theorem fresh {p : Form (.raw :: F)} {Ξ : Assumptions (.raw :: F)}
    (r : formulaRank p ≤ (4100+4*δ)) (a : Deduction Ξ (guard top) (32768+4*δ) d)
    (b : Deduction Ξ p (32768+4*δ) d) :
    Deduction Ξ ((quantified p).weakenFree Kind.raw) (32768+4*δ) (d+4) := by
  let test := (guard (top : Raw (.raw :: F))).imp (p.imp .falsum)
  let no := Formula.weakenFree (σ:=language) Kind.raw (test.forallFreeTop Kind.raw)
  have t : Deduction (no :: Ξ) test (32768+4*δ) 1 := by
    let q : Proof (no :: Ξ) no := .hyp .here
    refine ⟨Proof.allEHere (p:=test) q,?_,?_⟩
    · have z : q.rank = 0 := rfl
      rw [rank_allEHere,z]
      simp only [test,formulaRank,guardRank]; omega
    · rw [height_allEHere]; exact le_rfl
  apply ((t.mp (a.weaken _)).mp (b.weaken _)).intro.enlarge
  · simp only [no,test,formulaRank_weaken,formulaRank_all,formulaRank,guardRank]; omega
  · omega

theorem existsAt (h : Inputs Γ d) (ed : d ≤ 30) (f : F.length ≤ 18) (g : Γ.length ≤ 15)
    (p : depth P ≤ (1000+δ)) (ga : Live Γ a) (s : ∀ i, Live Γ (σ i)) :
    Deduction Γ (quantified (describe P σ a)) (32768+4*δ) (27103+12*δ) := by
  have v := guardOwner (Ξ:=result P σ a :: liftHyps .raw Γ) (σ:=up ∘ σ) p
    (by omega) (by simp only [List.length_cons,liftHyps,List.length_map]; omega)
    .here (ga.push _)
  have u := descRank p σ a
  have b := fresh (δ:=δ) (u.trans (by omega))
    (v.enlarge (by omega) (by omega)) (specified h ed f g p ga s)
  have r := restrict h (by omega) (by omega) (by omega) p σ a
  apply (r.exE (q:=quantified (describe P σ a)) b).enlarge _ (by omega)
  have t : formulaRank (result P σ a) ≤ (4032+4*δ) := ownerRank p _ _ _
  simp only [quantified,formulaRank_all,formulaRank,guardRank]; omega

def indices (n : Nat) : Fin (n+1) → Fin (n+3) := Fin.cases 0 (fun i => i.succ.succ.succ)

def schema (P : HF.Formula (n+1)) : HF.Formula (n+1) :=
  let q := andF (.mem 0 2) (rename (indices n) P)
  ex (.all (andF ((HF.Formula.mem 0 1).imp q) (q.imp (.mem 0 1))))

def sepF (P : HF.Formula (n+1)) := Foundation.close (schema P)

theorem schemaDepth (P : HF.Formula (n+1)) : depth (schema P) = depth P + 11 := by
  simp only [schema,depth_ex,depth_and,depth_rename,depth]; omega

private def extend (v : Fin n → Raw F) : Fin (n+1) → Raw (.raw :: F) :=
  Fin.cases top (fun i => (v i).weakenFree Kind.raw)

private def wrap (a : Idx F) (p : Form (.raw :: .raw :: F)) : Form F :=
  let t := both (mem .here (up (up a))) p
  let m := mem (.here : Idx (.raw :: .raw :: F)) (up .here)
  quantified (((guard top).imp (both (m.imp t) (t.imp m))).forallFreeTop Kind.raw)

theorem readSchema (P : HF.Formula (n+1)) (σ : Fin n → Idx F) (a : Idx F) :
    ambient (schema P) (nm ∘ Fin.cases a σ) = quantified (describe P σ a) := by
  let v := extend (extend (nm ∘ Fin.cases a σ))
  change wrap a (ambient (rename (indices n) P) v) = _
  have t : ambient (rename (indices n) P) v =
      atArg P (up ∘ up ∘ σ) .here := by
    rw [Local.ambientRename,atArg]
    exact congrArg (ambient P) (funext (Fin.cases rfl (fun _ => rfl)))
  rw [t]
  rfl

def available (δ : Nat) (p : HF.Formula n) (d : Nat) : Prop :=
  ∀ {F : Ctx} {Γ : Assumptions F},
    Inputs Γ (2*n) → F.length ≤ 8+n → Γ.length ≤ 5+n →
    ∀ σ : Fin n → Idx F, (∀ i, Live Γ (σ i)) →
      Deduction Γ (ambient p (nm ∘ σ)) (32768+4*δ) d

theorem bindOne {p : HF.Formula (n+1)} (sm : depth p ≤ (1030+δ))
    (u : available δ p d) : available δ (.all p) (d+2) := by
  intro F Γ h f g σ live
  let Δ := Quot.Input.add Γ
  let τ : Fin (n+1) → Idx (.raw :: F) := Fin.cases .here (up ∘ σ)
  have a : Inputs Δ (2*(n+1)) := by rw [Nat.mul_add]; exact h.add
  have s : ∀ i, Live Δ (τ i) :=
    Fin.cases ⟨.here⟩ (fun i => (live i).push _)
  have t := u a (by rw [List.length_cons]; omega)
    (by simp only [Δ,Quot.Input.add,liftHyps,List.length_cons,List.length_map]; omega) τ s
  have c : nm ∘ τ = extend (nm ∘ σ) := funext (Fin.cases rfl fun _ => rfl)
  rw [c] at t
  apply t.intro.allI.enlarge _ le_rfl
  have r := ambientCost p (extend (nm ∘ σ))
  simp only [formulaRank,guardRank]; omega

theorem closeAvailable {p : HF.Formula n} (sm : depth p + n ≤ (1030+δ))
    (u : available δ p d) :
    Deduction context (ambient (Foundation.close p) Fin.elim0) (32768+4*δ) (d+2*n) := by
  induction n generalizing d with
  | zero =>
    have h := u RawCollect.inputs (by decide) (by decide +kernel) Fin.elim0
      (fun i => i.elim0)
    have t : nm ∘ (Fin.elim0 : Fin 0 → Idx Uniform.inputScope) = Fin.elim0 :=
      funext fun i => i.elim0
    rw [t] at h
    exact h
  | succ n ih =>
    have b := ih (p:=.all p) (by rw [depth]; omega) (bindOne (by omega) u)
    exact b.enlarge le_rfl (by omega)

/-- Ground Separation, allowing all nine parameters of the path name.
The predicate may use fewer parameters without padding. -/
theorem sepGroundAt (P : HF.Formula (n+1)) (arity : n ≤ 9) (p : depth P ≤ (1000+δ)) :
    Deduction context (ambient (sepF P) Fin.elim0) (32768+4*δ) (27123+12*δ) := by
  have u : available δ (schema P) (27103+12*δ) := by
    intro F Γ h f g σ live
    have e : σ = Fin.cases (σ 0) (σ ∘ Fin.succ) :=
      funext (Fin.cases rfl fun _ => rfl)
    rw [e,readSchema]
    exact existsAt h (by omega) (by omega) (by omega) p (live 0) (fun i => live i.succ)
  have b : depth (schema P) + (n+1) ≤ (1030+δ) := by rw [schemaDepth]; omega
  exact (closeAvailable b u).enlarge le_rfl (by omega)

theorem sepGround (P : HF.Formula (n+1)) (arity : n ≤ 9) (p : depth P ≤ 1000) :
    Deduction context (ambient (sepF P) Fin.elim0) RawSeparate.sepK 27123 :=
  sepGroundAt (δ:=0) P arity p

theorem deepSetup (P : HF.Formula (n+1)) (arity : n ≤ 9) (p : depth P ≤ 37000) :
    Deduction ForcedFinish.start (Line.read (sepF P) Fin.elim0) (2^20) 500000 :=
  (Local.Vacant.closedAtSetup (p:=sepF P)
    (sepGroundAt (δ:=36000) P arity p)).enlarge (by decide) (by decide)

theorem sepAtSetup (P : HF.Formula (n+1)) (arity : n ≤ 9) (p : depth P ≤ 1000) :
    Deduction ForcedFinish.start (Line.read (sepF P) Fin.elim0) RawSeparate.sepK 27133 :=
  Local.Vacant.closedAtSetup (p:=sepF P) (sepGround P arity p)

/-- Instantiate the closed scheme in a pure set proof. The bounding
set is independent of the parameters used to test membership. -/
theorem reopen {m : Nat} {Δ : List (HF.Formula m)}
    (P : HF.Formula (n+1)) (arity : n ≤ 9) (p : depth P ≤ 1000)
    (a : Fin m) (σ : Fin n → Fin m) (h : Order.closed m (sepF P) ∈ Δ) :
    Force.Pf Δ (rename (Fin.cases a σ) (schema P)) (2*(n+1)) :=
  Foundation.reopenAt (p:=schema P) (Fin.cases a σ) (by rw [schemaDepth]; omega) h

end Q5Bounds.Frontend.SetProof.PathSeparate
end
