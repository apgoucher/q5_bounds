import Q5Bounds.Q5.Lower.Frontend.CodeHeadEquality
import Q5Bounds.Q5.Lower.Frontend.ForcingHierarchyTableEdge

/-! # One ground set of potential tags for all names of subsets -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K Site get pad ap carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (active eqAt memAt carryActive carryEq)
open Foundation (carryMem)
open Order.Compose (Hit Goal done)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {C D p q r t B s y x h a v b U J H z : Fin n} {Q : HF.Formula n}
open Search.Reflection.Operation.Forward.Joint
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Power.Recode (positive positiveMap positiveSize consequence consequenceMap consequenceSize)
open Decide
open Atoms.EqLogic (activeDepth included carryIncl)
open Order.Compose (sub)
variable {u c q0 : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

namespace Normal
open Atoms.Equation (bounded bounds domainDepth boundedDepth Unions join joinIntro openOne)
open Hierarchy.FirstHead (pow powerLaw)
open private Hierarchy.FirstHead.makePower Hierarchy.FirstHead.doubleMem
  Hierarchy.FirstHead.pairMem from Q5Bounds.Q5.Lower.Frontend.ForcingHierarchyTableEdge
open DecoderArithmetic.Values (closedMap)

variable {T M L A : Fin n}

private theorem child (t : Pf Γ (bounded w B u) 24)
    (act : Pf Γ (Atoms.EqLogic.active w s x u) 512) : Pf Γ (.mem x B) 513 := by
  have a := boundedDepth w B u
  have h : Pf Γ ((Atoms.EqLogic.active w s x u).imp (.mem x B)) 28 := by
    apply ((t.allE s).allE x).enlarge _ le_rfl
    simp only [Atoms.Equation.bounded,K,price,depth,depth_rename,rename] at a ⊢
    omega
  exact pad (ap h act) (by decide)

private theorem build (E : Order.EqEnv Γ)
    (bd : Pf Γ (bounded w B u) 24) (pt : Pf Γ (pow w.carrier T) 0)
    (mix : Pf Γ (doubleton B T M) 0) (l : Pf Γ (join M L) 0)
    (pa : Pf Γ (pow L A) 0) (ph : Pf Γ (pow A H) 0) : Space Γ w u H := by
  intro m Δ f i x s c r vs act tag ord
  have E' := E.map i
  have xB := child (B:=f B) (carry i bd) act
  have ct := Hierarchy.FirstHead.doubleMem (A:=f w.carrier) (B:=f T) E'
    (carry i pt) (pad tag (by decide)) vs vs
  have t : Pf Δ (doubleton (f B) (f T) (f M)) 48 := pad (carry i mix) (by decide)
  have xL := joinIntro (T:=f L) (carry i l) (E'.leftMem t) xB
  have cL := joinIntro (T:=f L) (carry i l) (E'.rightMem t) ct
  exact pad (Hierarchy.FirstHead.pairMem (L:=f L) (A:=f A) (B:=f H) E'
    (carry i pa) (carry i ph) ⟨pad ord (by decide),of_decide_eq_true rfl⟩
    (pad xL (by decide : _ ≤ 600)) (pad cL (by decide))) (by decide)

/-- First bound the activated children, then take two powers of the union
of this bound and the power set of the forcing carrier. -/
theorem withSpace (w : Site n) (u : Fin n) (E : Order.EqEnv Γ)
    (pair : Order.pairLaw n ∈ Γ) (un : Unions Γ) (pwr : Order.closed n powerLaw ∈ Γ)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ H, Space Δ (w.map f) (f u) H → Pf Δ .bot d) :
    Pf Γ .bot (max 626 d+288) := by
  refine pad (openOne (e:=max 2 d+240) (Atoms.Equation.allBounded E pair un w u u)
    ((domainDepth ..).trans (by decide)) (of_decide_eq_true rfl) ?_) (by omega)
  intro Δ i both
  have bd := both.left (Atoms.Mem.cap (Atoms.Equation.boundsDepth ..) (by decide))
  refine pad (openOne (q:=.bot) (e:=max 2 d+192)
    (Hierarchy.FirstHead.makePower (closedMap i pwr) w.carrier.succ)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by omega)
  intro Ξ j pt
  have ij := comp i j
  refine pad (openOne (q:=.bot) (e:=max 2 d+144)
    (Atoms.Equation.makeSet (Graph.carryPair ij pair) 1 0)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by omega)
  intro Θ k mix
  have ijk := comp ij k
  refine pad (openOne (q:=.bot) (e:=max 2 d+96) ((un.map ijk).give 0)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by omega)
  intro Λ a l
  have g := comp ijk a
  refine pad (openOne (q:=.bot) (e:=max 2 d+48) (Hierarchy.FirstHead.makePower (closedMap g pwr) 0)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by omega)
  intro Φ b pa
  refine pad (openOne (q:=.bot) (e:=d) (Hierarchy.FirstHead.makePower (closedMap (comp g b) pwr) 0)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by omega)
  intro Ψ c ph
  have bc := comp b c
  have abc := comp a bc
  have kabc := comp k abc
  have full := comp (comp g b) c
  exact go full 0 (build (w:=w.map (Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ)) (u:=u.succ.succ.succ.succ.succ.succ) (H:=0) (B:=5) (T:=4) (M:=3) (L:=2) (A:=1) (E.map full)
    (carry (comp j kabc) bd) (carry kabc pt) (carry abc mix) (carry bc l) (carry c pa) ph)

end Normal

end Q5Bounds.Frontend.SetProof.HeadForcing
end
