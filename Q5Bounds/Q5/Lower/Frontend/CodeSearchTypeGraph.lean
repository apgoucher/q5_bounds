import Q5Bounds.Q5.Lower.Frontend.CodeNumericCoverage
import Q5Bounds.Q5.Lower.Frontend.CodeSearchFixed
import Q5Bounds.Q5.Lower.Frontend.CodeSetupFacts
import Q5Bounds.Q5.Lower.Frontend.CodeSearchTypeReplay
import Q5Bounds.Q5.Lower.Frontend.CodeSearchTypeBinary

/-! # All values of a numerical term are numbers in both interpretations -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.NumberLaws
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Force
variable {n : Nat} {Γ : List (HF.Formula n)} {w : Site n} {p : Fin n}
open CodeInduction
open GraphKit (depth depth_rename depth_and depth_ex)
open SetArithmetic (rename two three)
open private Line.rename_comp Line.rename_and Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {m r d : Nat} {Δ : List (HF.Formula m)}

open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open MatrixEval (Arg)
open SetArithmetic (Slots)
open Q5Bounds.Theory
open private LaverWA0.SetArithmetic.Slots.up from Q5Bounds.Theory.Arithmetic
open private move reindex from Q5Bounds.Q5.Lower.Frontend.CodeSearchTermRename
open private LaverWA0.VonNeumannArithmetic.iterate from Q5Bounds.Theory.VonNeumannArithmetic
attribute [local irreducible] Force.tr

variable {σ τ : Fin r → Fin n} {B₀ : SortContext sig}

def budget (G : HF.Formula (r+1)) := 83*T+5*(depth G+1)

def Types (Γ : List (HF.Formula n)) (w : Site n) (σ τ : Fin r → Fin n)
    (G : HF.Formula (r+1)) : Prop :=
  depth G ≤ T → Both Γ w σ τ (returns G) (budget G)

section
variable (s : State Γ w σ τ)
include s

theorem variableType (i : Fin r) : Types Γ w σ τ (.eq 0 i.succ) := by
  intro _
  have l := replay s (of_decide_eq_true rfl) s.plain.eqn (fun p h => (s.translated p h).eqn)
    (param i)
  have k : Both Γ w σ τ (number i) (80*T) :=
    ⟨s.num i,fun p h => s.checked p h i⟩
  exact (applyAt s l k (of_decide_eq_true rfl) (by decide)).pad
    (by rw [budget]; omega)

theorem simpleType {G : HF.Formula (r+1)}
    (u : depth G ≤ T → Step r zero (returns G)) : Types Γ w σ τ G := by
  intro small
  exact (replay s (of_decide_eq_true rfl) s.plain.base
    (fun p h => (s.translated p h).base) (u small)).pad (Nat.le_add_right _ _)

theorem unaryType {G : HF.Formula (r+1)}
    (ih : Types Γ w σ τ G) : Types Γ w σ τ (unary G) := by
  intro h
  have d : depth G < depth (unary G) := by rw [unary,depth_ex,depth_and,depth_rename]; omega
  have a : depth G ≤ T := d.le.trans h
  have c := replay s (of_decide_eq_true rfl) s.plain.step
    (fun p h => (s.translated p h).step) (unaryStep h)
  have bound : depth ((returns G).imp (returns (unary G))) ≤ Force.B+4 := by
    have := retSize h
    have t := retSize a
    rw [depth]
    unfold T at *
    unfold Force.B
    omega
  exact (applyAt s c (ih a) bound (by unfold budget T; omega)).pad (by unfold budget; omega)

omit s in
private theorem skip (t : Slots B₀ [] r) (a : Arg B₀) :
    valueAt t.up.up 0 a =
      rename (Fin.cases 0 (Fin.succ ∘ Fin.succ)) (valueAt t.up 0 a) := by
  rw [move]
  rfl

open private Line.rename_number from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

private theorem bothArgs (p q : HF.Formula (r+3)) (u : HF.Formula 3) :
    Types Γ w σ τ (ex (ex (andF p (andF q
      (rename (three 1 0 2) (andF (number 0) (andF (number 1) (andF (number 2) u)))))))) := by
  rw [Line.rename_and,Line.rename_and,Line.rename_and,
    Line.rename_number,Line.rename_number,Line.rename_number]
  exact simpleType (G:=bundle p q (rename (three 1 0 2) u)) s binaryStep

theorem graphType (t : Slots B₀ [] r) :
    (a : Arg B₀) → Types Γ w σ τ (valueAt t.up 0 a)
  | .bvar i => by
    rw [valueAt,SetArithmetic.graph]
    exact variableType s (t.bound i)
  | .fvar i => nomatch i
  | .app Item1SchemaChallenge.Func.zero .nil => by
    rw [valueAt,SetArithmetic.graph]
    exact simpleType (G:=empty 0) s (fun _ => base r)
  | .app Item1SchemaChallenge.Func.succ (.cons a .nil) => by
    rw [valueAt,SetArithmetic.graph]
    change Types Γ w σ τ (ex (andF (valueAt t.up.up 0 a) (successor 0 1)))
    rw [skip]
    exact unaryType s (graphType t a)
  | .app Item1SchemaChallenge.Func.add (.cons a (.cons b .nil)) => by
    rw [valueAt,SetArithmetic.graph]
    let z : HF.Formula 3 := LaverWA0.VonNeumannArithmetic.iterate (.eq 0 1) (successor 1 2) 0 1 2
    exact bothArgs s (valueAt t.up.up.up 1 a) (valueAt t.up.up.up 0 b) z
  | .app Item1SchemaChallenge.Func.mul (.cons a (.cons b .nil)) => by
    rw [valueAt,SetArithmetic.graph]
    let z : HF.Formula 3 := LaverWA0.VonNeumannArithmetic.iterate (empty 1) (plus 1 0 2) 0 1 2
    exact bothArgs s (valueAt t.up.up.up 1 a) (valueAt t.up.up.up 0 b) z
termination_by a => a.size
decreasing_by all_goals simp only [FirstOrder.Term.size, Arguments.size]; omega

end

open Decide Decide.Numericity
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof

theorem readCheck {a x : Fin n} (h : Facts Γ w)
    (v : Pf Γ (Force.valid w p) T) (na : Pf Γ (number a) T)
    (chk : Pf Γ (checkAt x a) T) (l : Pf Γ (named w x) T) :
    Pf Γ (Decide.numeric w p x) (80*T) := by
  let D := Force.valid w p :: Γ
  have i : Force.extend id Γ D := Atoms.EqLogic.keep fun _ h => .tail _ h
  have z : Facts D w := h.map i
  have u := Decide.Numericity.run (p:=p) z.data z.closed z.cases (get List.mem_cons_self) z.law
  have s := claimDepth (w.map Fin.succ) p.succ 0
  have q := (u.allE a).enlarge (max_le le_rfl (Decide.Numericity.room (by rw [depth]; omega))) le_rfl
  rw [renClaim] at q
  change Pf D (claim w p a) (2^250+17+2) at q
  have b := atDepth (w.map Fin.succ) p.succ a.succ 0
  have j := ((ap q (na.weaken (fun _ j => .tail _ j))).allE x).enlarge
    (max_le le_rfl (Decide.Numericity.room (by rw [depth]; omega))) le_rfl
  rw [renAt] at j
  have t := ap (ap j (chk.weaken (fun _ j => .tail _ j))) (l.weaken (fun _ j => .tail _ j))
  have b₀ : Pf D (Decide.numeric w p x) _ := t
  apply (v.cut b₀).enlarge _ (by decide)
  have u := numericDepth w p x
  simp only [price,depth,Force.valid,K]; omega

theorem state
    (eqs : Order.EqEnv Γ) (ext : Order.closed n GroundMatrix.Equality.extF ∈ Γ)
    (h : Facts Γ w) (args : Args Γ w σ τ) : State Γ w σ τ := by
  refine ⟨ground eqs ext, fun _ => forced h.data h.closed, h.data.order, args.live,
    fun i => pad (args.num i) (by decide), ?_⟩
  intro p v i
  have r := readCheck h v (args.num i) (args.check i) (args.live i)
  have t : tr w p τ (number i) = Decide.numeric w p (τ i) := by
    change tr w p τ (rename (fun _ : Fin 1 => i) (number 0)) = _
    rw [Force.trRename]
    rfl
  rw [t]
  exact r

theorem typedTerms (eqs : Order.EqEnv Γ) (ext : Order.closed n GroundMatrix.Equality.extF ∈ Γ)
    (h : Facts Γ w) : TypedTerms Γ w := by
  intro B₀ r t a small m Δ f i σ τ args
  have s := state (eqs.map i) (i _ ext) (h.map i) args
  have g := graphType s t a small
  let G := valueAt t.up 0 a
  have k : depth (returns G) ≤ T+2 := retSize small
  have z : budget (valueAt t.up 0 a) ≤ 88*T+5 := by
    unfold budget
    omega
  constructor
  · intro x v
    have b := g.plain.specialise x (by
      change price (returns G) ≤ K
      rw [price]
      unfold T at k
      unfold K; omega)
    exact pad (ap b v) (by unfold T at *; omega)
  · intro p x vp name v
    have size : depth (returns G) ≤ Force.B+4 := k.trans (by decide)
    have c := Force.allE (u:=G.imp (number 0)) size (g.translated p vp) name
    have d : depth (G.imp (number 0)) ≤ Force.B+4 := by
      rw [returns,depth] at size
      omega
    exact pad (Force.mp (e:=T+1) d c (pad vp (by omega)) (Force.self s.site vp)
      (pad v (by omega))) (by unfold T at *; omega)

/-- All the intermediate output typing obligations in arithmetic
    reflection follow from the common input theory. -/
theorem atSetup {Ω : List (HF.Formula 1)}
    (symbols : SymbolTests (atSite (setupTheory (withCollection Ω))) progressSite) :
    Equations (atSite (setupTheory (withCollection Ω))) progressSite := by
  let Λ := withCollection Ω
  have i : Force.extend (fun _ : Fin 1 => Fin.last 11)
      (setupTheory Λ) (atSite (setupTheory Λ)) :=
    fun _ t => .tail _ (List.mem_map_of_mem t)
  have e : Order.Equality (setupTheory Λ) := inputEquality _
  have eqs : Order.EqEnv (setupTheory Λ) := ⟨e.refl,e.symm,e.trans,e.mem⟩
  have a := setupChecks (collectionInputs Ω) (setupFamily Λ)
  have t : TypedTerms (atSite (setupTheory Λ)) progressSite := typedTerms (eqs.map i) (i _ (setupExt Λ)) (setupNumbers a)
  intro B₀ r s x y
  exact setupEquations (Ω:=Ω) t symbols s x y

end Q5Bounds.Frontend.SetProof.Search.Reflection.NumberLaws
end
