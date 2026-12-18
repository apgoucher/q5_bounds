import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortFields
import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortStore

/-! # Separation supplies the comparison name and both of its operations -/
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

namespace Comparison
open Search.Reflection.Operation.Forward.Joint
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open GraphKit (depth_and depth_ex)
open Order.Compose (Hit Goal done)
open private Line.rename_and Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {j k u' v' g a' b' : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

open private Union.single from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionFilterRead

private theorem unpack (a : Hit Γ (clause w W F κ r) 51)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ c l p s x y u v, Hit Δ (fields (w.map f) (W.map f) (f F) (f κ) (f r) c l p s x y u v) 0 →
      Pf Δ .bot e) : Pf Γ .bot (e+500) := by
  unfold clause at a
  refine pad (Union.single (d:=e+336) (Q:=.bot) a (of_decide_eq_true rfl) ?_) (by omega)
  intro _ i h s
  refine pad (Union.single (d:=e+288) h s ?_) (by omega)
  intro _ j h₁ s₁
  refine pad (Union.single (d:=e+240) h₁ s₁ ?_) (by omega)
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
  exact go (comp i (comp j (comp k (comp l (comp m (comp o (comp p z))))))) 7 6 5 4 3 2 1 0 d

theorem read (C : Rules Γ w) (route : Preserves Γ w W)
    (tbl : Table Γ test (args w W F κ) H B) : Read Γ w W F κ B := by
  intro m Δ f j p b vp obs e go
  refine pad ((tbl.map j).readAt (d:=e+15000) (q:=.bot) obs (of_decide_eq_true rfl) ?_) (by omega)
  intro l Ξ g k t r pair mark _ h
  have jk := comp j k
  rw [←Function.comp_assoc,params,atRow] at h
  refine pad (unpack (e:=e+14000) h ?_) (by omega)
  intro o Θ α z c d q s x y u v row
  have all := comp jk z
  have kz := comp k z
  have pair' : Pf Θ (op (α (g b)) (α t) (α r)) 24 := carry z pair
  have mark' : Pf Θ (Filter.mark (w.map (α ∘ g ∘ f)) (α (g p)) (α t)) 24 := carry z mark
  have vp' := carryValid kz vp
  obtain ⟨ck,arc⟩ := present (C.map all) (route.map all) vp' pair' mark' row
  let P := checkAt (α (g b)) s
  have ext := Force.addContext Θ P
  unfold fields at row
  have yes := go (comp kz ext) x y s (Order.extra P row.left.pf) (get List.mem_cons_self)
    (arc.map ext)
  exact pad (yes.inlineProof ck) (by omega)

theorem withName {rules : List GroundRules.Rule} (ready : GroundRules.Ready Γ rules)
    (paid : test.rule ∈ rules) (F κ : Fin n) (C : Rules Γ w)
    (un : Atoms.Equation.Unions Γ) (pwr : Order.closed n Hierarchy.FirstHead.powerLaw ∈ Γ)
    (route : Preserves Γ w W)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ → ∀ B,
      Read Δ (w.map f) (W.map f) (f F) (f κ) B → Write Δ (w.map f) (W.map f) (f F) (f κ) B →
      Pf Δ .bot d) : Pf Γ .bot (max 626 d + 672) := by
  refine pad (Normal.withBounds (d:=d+96) w F F C.E C.pair un pwr C.checks ?_) (by omega)
  intro m Δ f j I V H L b
  refine BoundedName.withTable (P:=test) (ready.map j) paid (args (w.map f) (W.map f) (f F) (f κ)) H ?_
  intro l Ξ g k B tbl
  rw [params] at tbl
  have jk := comp j k
  exact go jk B (read (C.map jk) (route.map jk) tbl) (write (b.map k) (C.map jk) tbl)
end Comparison
end Short
end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end

