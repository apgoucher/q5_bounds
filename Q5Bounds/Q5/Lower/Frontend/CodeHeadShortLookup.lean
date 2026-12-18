import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortDensity

/-! # Reading a tagged row recovers the original ground fact

The projection is picked at insertion. A later activation may be
strictly below it, but must still lie below that very projection. -/
set_option pp.maxSteps 2500
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf K Site get pad ap carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Foundation (carryMem)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Theory (ordinalFormula)
open Q5Bounds.Choice (seqFormula)
open Decide (carryCheck)
open Decide.Graph (carryPair)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing.BoundedName (Table)
open private lower from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
namespace Dependent.Transition
variable {n m d h e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {p q z s i κ I X Y R B V H L U J T t b y a : Fin n}

namespace Short
open GraphKit.Orders (cutF)
open GraphKit (depth_rename)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {W : Site n} {v u r x c l F : Fin n}

namespace Projected
open Search.Reflection.Operation.Forward.Joint
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open GraphKit (depth_and depth_ex)
open Order.Compose (Hit Goal done)
open private Line.rename_and Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {j k u' v' g a' b' : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

def Lookup (Γ : List (HF.Formula n)) (w : Site n) (I F R κ T : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ q c, Pf Δ (Atoms.EqLogic.active (w.map f) q c (f T)) 512 →
    ∀ {e : Nat}, (∀ {l} {Ξ : List (HF.Formula l)} {g : Fin m → Fin l}, Force.extend g Δ Ξ →
      ∀ p x y r, Pf Ξ (op x y r) 24 → Pf Ξ (checkAt (g c) r) 512 →
        Pf Ξ (edge (w.map (g ∘ f)) (g q) p) 20000 →
        Fact Ξ (w.map (g ∘ f)) (g (f I)) (g (f F)) (g (f R)) (g (f κ)) p x y →
        Pf Ξ .bot e) → Pf Δ .bot (e+16000)

open private Union.single from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionFilterRead

private theorem unpack (a : Hit Γ (clause w I F R κ r) 51)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ c l p s x y, Hit Δ (fields (w.map f) (f I) (f F) (f R) (f κ) (f r) c l p s x y) 0 →
      Pf Δ .bot e) : Pf Γ .bot (e+400) := by
  unfold clause at a
  refine pad (Union.single (d:=e+240) (Q:=.bot) a (of_decide_eq_true rfl) ?_) (by omega)
  intro _ k h₂ s₂
  refine pad (Union.single (d:=e+192) h₂ s₂ ?_) (by omega)
  intro _ l h₃ s₃
  refine pad (Union.single (d:=e+144) h₃ s₃ ?_) (by omega)
  intro _ m h₄ s₄
  refine pad (Union.single (d:=e+96) h₄ s₄ ?_) (by omega)
  intro _ o h₅ s₅
  refine pad (Union.single (d:=e+48) h₅ s₅ ?_) (by omega)
  intro _ p h₆ s₆
  refine pad (Union.single (d:=e) h₆ s₆ ?_) (by omega)
  intro Ξ z d _
  exact go (comp k (comp l (comp m (comp o (comp p z))))) 5 4 3 2 1 0 d

theorem read (C : Rules Γ w)
    (tbl : Table Γ test (args w I F R κ) H T) : Lookup Γ w I F R κ T := by
  intro m Δ f j p b obs e go
  refine pad ((tbl.map j).readAt (d:=e+15000) (q:=.bot) obs (of_decide_eq_true rfl) ?_) (by omega)
  intro l Ξ g k t r pair mark _ h
  have jk := comp j k
  rw [←Function.comp_assoc,params,atRow] at h
  refine pad (unpack (e:=e+14000) h ?_) (by omega)
  intro o Θ α z c d q s x y row
  have all := comp jk z
  have kz := comp k z
  have pair' : Pf Θ (op (α (g b)) (α t) (α r)) 24 := carry z pair
  have mark' : Pf Θ (Filter.mark (w.map (α ∘ g ∘ f)) (α (g p)) (α t)) 24 := carry z mark
  unfold fields at row
  obtain ⟨link,ck⟩ := Comparison.identify (C.E.map all)
    row.right.left.left.pf row.right.left.right.pf row.right.right.left.right.pf pair' mark'
  have h := row.right.right.right
  have fact : Fact Θ (w.map (α ∘ g ∘ f)) (α (g (f I))) (α (g (f F))) (α (g (f R)))
      (α (g (f κ))) q x y :=
    ⟨pad row.right.right.left.left.pf (by decide),pad h.left.left.pf (by decide),
      pad h.left.right.pf (by decide),pad h.right.left.pf (by decide),pad h.right.right.pf (by decide)⟩
  let P := checkAt (α (g b)) s
  have ext := Force.addContext Θ P
  have yes := go (comp kz ext) q x y s (Order.extra P row.left.pf) (get List.mem_cons_self)
    (Order.extra P link) (fact.map ext)
  exact pad (yes.inlineProof ck) (by omega)

theorem withName {rules : List GroundRules.Rule} (ready : GroundRules.Ready Γ rules)
    (paid : test.rule ∈ rules) (C : Rules Γ w)
    (un : Atoms.Equation.Unions Γ) (pwr : Order.closed n Hierarchy.FirstHead.powerLaw ∈ Γ)
    (rows : Dense Γ W I F R) (proj : Projects Γ w W F κ)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ → ∀ T,
      Lookup Δ (w.map f) (f I) (f F) (f R) (f κ) T →
      Density Δ (w.map f) (W.map f) (f I) (f F) T (f κ) → Pf Δ .bot d) :
    Pf Γ .bot (max 626 d + 672) := by
  refine pad (Normal.withBounds (d:=d+96) w I F C.E C.pair un pwr C.checks ?_) (by omega)
  intro m Δ f j J V H L b
  refine BoundedName.withTable (P:=test) (ready.map j) paid (args (w.map f) (f I) (f F) (f R) (f κ)) H ?_
  intro l Ξ g k T tbl
  rw [params] at tbl
  have jk := comp j k
  exact go jk T (read (C.map jk) tbl)
    (density (W:=W.map (g ∘ f)) (b.map k) (C.map jk) tbl (fun i => rows (comp jk i)) (fun i => proj (comp jk i)))
end Projected
end Short
end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end

