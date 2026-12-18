import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonReduction
import Q5Bounds.Q5.Lower.Frontend.ForcingHeadSiteDC

/-! The forcing order at a given good head and the DC instance at
one coordinate. Both witnesses of the order remain in scope while
opening the check name for that index. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done bounded)
open Force (Pf K Site get ap pad carry comp edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Foundation (carryMem)
open Decide
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {U W M x y c p j q a l H s t r v u θ β : Fin n} {α : Fin 19 → Fin n}
local notation "op" => VonNeumannArithmetic.ordered

open Order.Compose (small)
open Transversal (assigned assignedMap assignedSize)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Union.opening from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionStageCutoff
variable {b g z h i σ j' : Fin n}
open Source.Forcing.Realize (goodHead dcOrder allForceDC)
open GraphKit.Orders (carrierF edgeF coordinateF regularF)
open Prepared.Bearing.HeadSite (orderBody atCoordinate)
open private Order.Given Order.Given.mk Order.Given.pf Order.Given.size Order.Given.left
  Order.Given.right Order.Given.split Order.space from Q5Bounds.Q5.Lower.Frontend.CodeOrderRegular
variable {C R κ : Fin n}
open private Source.Forcing.Realize.Critical.allOrder
  from Q5Bounds.Q5.Lower.Frontend.GenericZFDCDepth
open private Prepared.Bearing.HeadSite.bounds
  from Q5Bounds.Q5.Lower.Frontend.ForcingHeadSiteDC

structure ChoiceAt (Γ : List (HF.Formula n)) (θ σ C R κ : Fin n) : Prop where
  carrier : Pf Γ (Order.describes carrierF C θ) 24
  edges : Pf Γ (Order.describes edgeF R θ) 48
  input : Pf Γ (Force.checkAt κ σ) 24
  law : Pf Γ (rename (three C R κ) allForceDC) 24

theorem ChoiceAt.map (p : ChoiceAt Γ θ σ C R κ) (k : Force.extend f Γ Δ) :
    ChoiceAt Δ (f θ) (f σ) (f C) (f R) (f κ) := by
  have a := carry k p.carrier
  have b := carry k p.edges
  have c := carry k p.input
  have d := carry k p.law
  rw [Order.describes,Line.rename_comp,SetArithmetic.two_map] at a b
  rw [Force.checkAt,Line.rename_comp,SetArithmetic.three_map] at c
  rw [Line.rename_comp,SetArithmetic.three_map] at d
  exact ⟨a,b,c,d⟩

private theorem inside {P : HF.Formula (n+1)} (h : Pf Γ (ex P) d)
    (size : depth (ex P) ≤ 710)
    (go : ∀ {Ξ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Ξ →
      Pf Ξ P 0 → Pf Ξ .bot e) : Pf Γ .bot (max d e + 64) := by
  have k := go (Order.added P Γ) (get List.mem_cons_self)
  exact pad (h.exE (q:=.bot) k (Order.space size) (of_decide_eq_true rfl)) (by omega)

private theorem withName (ob : Pf Γ (rename (three C R θ) orderBody) 0)
    (lo : Pf Γ (.mem σ θ) 0) (co : Pf Γ (coordinateF σ) 0)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ κ, ChoiceAt Δ (f θ) (f σ) (f C) (f R) κ → Pf Δ .bot d) :
    Pf Γ .bot (d+256) := by
  have size : depth (rename (three C R θ) orderBody) ≤ 710 :=
    (depth_rename _ _).le.trans (Prepared.Bearing.HeadSite.bounds.1.trans (by decide))
  have data : Order.Given Γ (rename (three C R θ) orderBody) 0 := Order.Given.mk ob size
  unfold orderBody at data
  have outer := Order.Given.split data
  have inner := Order.Given.split (Order.Given.right outer)
  have car := Order.Given.pf (Order.Given.left outer)
  have ed := Order.Given.pf (Order.Given.left inner)
  have dc := Order.Given.pf (Order.Given.right inner)
  rw [Line.rename_comp,SetArithmetic.two_map] at car ed
  have inst := atCoordinate dc lo co
  have sz : depth (ex (andF (Prepared.inputAt 0 σ.succ)
      (rename (three C.succ R.succ 0) allForceDC))) ≤ 710 := by
    rw [depth_ex,depth_and,Prepared.inputAt,depth_rename,depth_rename]
    have := GraphKit.Checks.small
    have := Source.Forcing.Realize.Critical.allOrder
    omega
  refine pad (inside (e:=d) inst sz ?_) (by omega)
  intro Ξ k h
  have un : Order.Given Ξ (andF (Prepared.inputAt 0 σ.succ)
      (rename (three C.succ R.succ 0) allForceDC)) 0 := by
    rw [depth_ex] at sz
    exact Order.Given.mk h ((Nat.le_add_right _ 3).trans sz)
  have a := carry k car
  have b := carry k ed
  rw [Line.rename_comp,SetArithmetic.two_map] at a b
  exact go k 0 ⟨a,b,Order.Given.pf (Order.Given.left un),Order.Given.pf (Order.Given.right un)⟩

theorem readGood (gh : Pf Γ (good θ) 48) :
    Pf Γ (Head.limitAt θ) 72 ∧
    Pf Γ (ex (ex (rename (three 0 1 θ.succ.succ) orderBody))) 72 := by
  let f := fun _ : Fin 1 => θ
  have sm := (depth_rename f goodHead).le.trans Source.Forcing.Realize.Critical.goodHeadDepth
  have h : Order.Given Γ (rename f (andF GraphKit.Orders.limitStage
      (ex (ex orderBody)))) 48 := Order.Given.mk gh (sm.trans (by decide))
  have k := Order.Given.pf (Order.Given.right (Order.Given.split h))
  rw [Line.rename_ex,Line.rename_ex] at k
  have eq : Fin.cases (0 : Fin (n+2)) (Fin.succ ∘ Fin.cases 0 (Fin.succ ∘ f)) =
      three 0 1 θ.succ.succ := by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun x => x.elim0))) i
  rw [eq] at k
  exact ⟨Order.Given.pf (Order.Given.left (Order.Given.split h)),k⟩

theorem withOrder (gh : Pf Γ (good θ) 48) (lo : Pf Γ (.mem σ θ) 0)
    (co : Pf Γ (coordinateF σ) 0)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ C R κ, ChoiceAt Δ (f θ) (f σ) C R κ → Pf Δ .bot d) :
    Pf Γ .bot (d+1024) := by
  have sz : depth (ex (ex (rename (three 0 1 θ.succ.succ) orderBody))) ≤ 710 := by
    rw [depth_ex,depth_ex,depth_rename]
    have := Prepared.Bearing.HeadSite.bounds.1
    omega
  refine pad (inside (e:=d+512) (readGood gh).2 sz ?_) (by omega)
  intro Ξ i t
  rw [depth_ex] at sz
  refine pad (inside (e:=d+256) t ((Nat.le_add_right _ 3).trans sz) ?_) (by omega)
  intro Φ j ob
  have k := comp i j
  have a := carry k co
  rw [Order.Compose.renCoord] at a
  refine withName ob (carry k lo) a ?_
  intro m Δ f l κ name
  exact go (comp k l) (f 0) (f 1) κ name

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
