import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonTables

/-! An active quotient row recovers its ground datum and the actual
label under which the filter tested it. -/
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
open Order.Compose (renReg ordOfReg)
open GraphKit.Orders (cutF relationF)
open Prepared.Bearing.HeadSite.PinBuild (readCarrier diagonalCut)
open Force (checkAt)
open HeadForcing (Checks withCheck)
open Hierarchy.FirstHead
open Greatest.Permutation.Mixed (carryLaw)
variable {N X D : Fin n}
open HeadForcing.Dependent (Run atHead)
open HeadForcing.Dependent.Transition (params)
open HeadForcing.Dependent.Transition.Short (CheckedMoves)
open BoundedName (Table)
open Q5Bounds.Theory (ordinalFormula)
local notation "transition" => HeadForcing.Dependent.Transition.test
variable {B T : Fin n}
namespace QuotientRows
variable {L J E : Fin n} {Q : HF.Formula n}
open HeadForcing.Normal (Space Bounds withBounds withSpace)
variable {A : Args n} {k : Kind} {I : Fin n}

open private Union.single from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionFilterRead

private theorem read (row : Hit Γ ((test k).atRow A.slots r) 51)
    (sz : price Q+64 ≤ K)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ E c p z, Pf Δ (op E c (f r)) 24 → Pf Δ (doubleton p p c) 24 →
      Pf Δ (.mem p (f A.C)) 48 → Pf Δ (checkAt E z) 72 →
      Pf Δ (payload k (A.map f) p z) 72 →
      Pf Δ (rename f Q) d) : Pf Γ Q (d+480) := by
  rw [eval] at row
  unfold clause at row
  refine pad (Union.single (d:=d+360) row sz ?_) (by omega)
  intro _ i h₁ s₁
  refine pad (Union.single (d:=d+288) h₁ s₁ ?_) (by omega)
  intro _ j h₂ s₂
  refine pad (Union.single (d:=d+216) h₂ s₂ ?_) (by omega)
  intro _ l h₃ s₃
  refine pad (Union.single (d:=d+144) h₃ s₃ ?_) (by omega)
  intro Ξ u h _
  unfold fields at h
  have split {P S Z : HF.Formula (n+4)} (a : Hit Ξ (andF P (andF S Z)) 0)
      (body : ∀ {Λ : List (HF.Formula (n+4))}, Force.extend id Ξ Λ →
        Pf Λ P 24 → Pf Λ S 24 → Hit Λ Z 24 → Pf Λ (rename
          (Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ) Q) d) :
      Pf Ξ (rename (Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ) Q)
        (d+144) := by
    let Λ := andF S Z :: Ξ
    have m : Force.extend id Ξ Λ := Atoms.EqLogic.keep (fun _ h => .tail _ h)
    have s : Hit Λ (andF S Z) 0 := ⟨get List.mem_cons_self,a.right.size⟩
    exact pad ((body m (Order.extra _ a.left.pf) s.left.pf s.right).inlineProof a.right.pf)
      (by omega)
  rw [Line.rename_comp,Line.rename_comp,Line.rename_comp]
  refine split h ?_
  intro Λ g o tag rest
  have ext := comp i (comp j (comp l (comp u g)))
  exact go ext 3 2 1 0 o tag rest.left.pf rest.right.left.pf rest.right.right.pf

private theorem moveCheck (e : Order.EqEnv Γ)
    (same : Pf Γ (.eq E x) 600) (c : Pf Γ (checkAt E z) 72) :
    Pf Γ (checkAt x z) 2000 := by
  let s : Fin 2 → Fin n := two E z
  let t : Fin 2 → Fin n := two x z
  have b : ∀ j, Pf Γ (.eq (s j) (t j)) 600 := Fin.cases same
    (Fin.cases (pad (e.refl z) (by decide)) (fun j => j.elim0))
  have size := CheckSeparation.checkHeight (0 : Fin 2) 1
  have h := e.substitute (checkAt 0 1) (size.le.trans (by decide)) s t b
  rw [renCheck,renCheck,size] at h
  exact pad (ap h c) (by decide)

theorem decode (h : Table Γ (test k) A.slots J U)
    (env : Order.EqEnv Γ) (act : Pf Γ (Atoms.EqLogic.active A.head q x U) e)
    (sz : depth Q ≤ 430)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ p z, Pf Δ (.mem p (f A.C)) 48 → Pf Δ (edge (A.head.map f) (f q) p) 4096 →
      Pf Δ (checkAt (f x) z) 2000 → Pf Δ (payload k (A.map f) p z) 72 →
      Pf Δ (rename f Q) d) :
    Pf Γ Q (max (max e 24) d + 600) := by
  refine pad (h.readAt (d:=d+480) act sz ?_) (by omega)
  intro m Δ f i tag r o mark _ row
  rw [slotsMap] at row
  have room := Order.room ((depth_rename f Q).le.trans sz)
  refine read (d:=d) row room ?_
  intro l Ξ g j E c p z ord label v ck law
  have u := comp i j
  obtain ⟨l,r'⟩ := Union.Read.matchRow (env.map u) ord (carry j o)
  have down := Union.Read.below (w:=A.head.map (g ∘ f)) (t:=g (f q)) (env.map u)
    (carry j mark) label r'
  rw [Line.rename_comp]
  exact body u p z v down (moveCheck (env.map u) l ck) law

end QuotientRows

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end

