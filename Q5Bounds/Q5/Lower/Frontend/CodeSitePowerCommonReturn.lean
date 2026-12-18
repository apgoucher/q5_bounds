import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonIssue

/-! # The two local obligations at the return from head forcing

The first supplies a label assignment at a small extension. The second
uses the index in that assignment to request a hit in the table of
ordinal-indexed requirements. The second extension stays below the head
chosen by the first, so the packet can be delivered immediately.
-/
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

open Greatest.Permutation.Mixed (carryLaw)
open GraphKit.Orders (cutF)

/-- Each row has an assignment below every small condition. -/
def Roster (Γ : List (HF.Formula n)) (w : Site n) (u H σ : Fin n) : Prop :=
  ∀ {m d} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ j p, Pf Δ (.mem j (f u)) 48 → Pf Δ (.mem p (f H)) (2^108) →
    Pf Δ (Force.valid (w.map f) p) 512 →
    (∀ {k} {Ξ : List (HF.Formula k)} {g : Fin m → Fin k}, Force.extend g Δ Ξ →
      ∀ h i, Pf Ξ (.mem i (g (f σ))) 48 → Pf Ξ (.mem h (g (f H))) 48 →
      Pf Ξ (Force.valid (w.map (g ∘ f)) h) 512 → Pf Ξ (edge (w.map (g ∘ f)) h (g p)) 512 →
      Pf Ξ (assigned (w.map (g ∘ f)) (g (f σ)) h i (g j)) 512 → Pf Ξ .bot d) →
    Pf Δ .bot (max d (2^246)+2^241)

/-- Below the chosen head z, the ordinal-indexed dense sets are
predense over q. The index is supplied after the head has been chosen. -/
def Indexed (Γ : List (HF.Formula n)) (w : Site n) (u H σ y q z : Fin n) : Prop :=
  ∀ {m d} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ h i, Pf Δ (.mem i (f σ)) 48 → Pf Δ (.mem h (f H)) 48 →
    Pf Δ (Force.valid (w.map f) h) 512 → Pf Δ (edge (w.map f) h (f z)) (2^241+1) →
    (∀ {k} {Ξ : List (HF.Formula k)} {g : Fin m → Fin k}, Force.extend g Δ Ξ →
      ∀ a s, Pf Ξ (.mem a (g (f H))) 48 → Pf Ξ (Force.valid (w.map (g ∘ f)) a) 512 →
      Pf Ξ (edge (w.map (g ∘ f)) a (g h)) 512 → Pf Ξ (Force.valid (w.map (g ∘ f)) s) 512 →
      Pf Ξ (ready (w.map (g ∘ f)) (g (f u)) (g (f σ)) (g (f y)) (g i) s) 512 →
      Pf Ξ (covers (w.map (g ∘ f)) (g (f q)) a s) 512 → Pf Ξ .bot d) →
    Pf Δ .bot (max d (2^248-2^244)+2^243+2^241)

structure Result (Γ : List (HF.Formula n)) (w : Site n) (u H σ y q z : Fin n) : Prop where
  vq : Pf Γ (Force.valid w q) 512
  vz : Pf Γ (Force.valid w z) 512
  low : Pf Γ (.mem z H) 512
  link : Pf Γ (edge w q z) 512
  agree : Agreement Γ w σ
  pick : Roster Γ w u H σ
  meet : Indexed Γ w u H σ y q z

theorem Result.map (R : Result Γ w u H σ y q z) (k : Force.extend f Γ Δ) :
    Result Δ (w.map f) (f u) (f H) (f σ) (f y) (f q) (f z) :=
  ⟨carryValid k R.vq,carryValid k R.vz,carry k R.low,carryEdge k R.link,
   Agreement.map R.agree k,fun l => R.pick (comp k l),fun l => R.meet (comp k l)⟩

attribute [local irreducible] ready covers assigned settled choose cutF

private theorem fromIndex
    (Z : Region Γ w θ H b M) (law : Order.closed n Order.Change.law ∈ Γ)
    (O : Force.Preorder Γ w) (D : Dense Γ w y) (R : Result Γ w u H σ y q z)
    (vr : Pf Γ (Force.valid w r) 512) (rq : Pf Γ (edge w r q) 512)
    (ju : Pf Γ (.mem j u) 48) (cut : Hit Γ (cutF r θ p) 24)
    (vp : Pf Γ (Force.valid w p) 512) (pz : Pf Γ (edge w p z) (2^241))
    (ii : Pf Γ (.mem i σ) 48) (hh : Pf Γ (.mem h H) 48)
    (vh : Pf Γ (Force.valid w h) 512) (hp : Pf Γ (edge w h p) 512)
    (mk : Pf Γ (assigned w σ h i j) 512)
    (no : Pf Γ ((choose w q y H j p).imp .bot) 0) :
    Pf Γ .bot (2^248-3*2^241) := by
  have hz := ap (ap (ap (ap (ap (O.trans z p h) R.vz) vp) vh) hp) pz
  refine pad (R.meet (d:=2^247+2^239+1) (Force.sameContext Γ)
    h i ii hh vh (pad hz (by decide)) ?_) (by decide)
  intro m Δ f k a s aa va ah vs ok cv
  have neg := carry k no
  have m₀ := carry k mk
  simp only [rename,chooseMap] at neg
  rw [assignedMap] at m₀
  have ans := issue (Z.map k) (carryLaw k law) (O.map k)
    (Agreement.map R.agree k) (Dense.map D k) (carry k ii) (carry k ju)
    (carryValid k R.vq) (carryValid k vr) (carryEdge k rq) (cut.shiftCut k)
    (carryValid k vp) (carryValid k vh) (carryEdge k hp) m₀ aa va ah vs ok cv
  exact ap neg ans

theorem atSmall
    (Z : Region Γ w θ H b M) (law : Order.closed n Order.Change.law ∈ Γ)
    (O : Force.Preorder Γ w) (D : Dense Γ w y) (R : Result Γ w u H σ y q z)
    (vr : Pf Γ (Force.valid w r) 512) (rq : Pf Γ (edge w r q) 512)
    (ju : Pf Γ (.mem j u) 48) (cut : Hit Γ (cutF r θ p) 24)
    (low : Pf Γ (.mem p H) (2^108)) (vp : Pf Γ (Force.valid w p) 512)
    (pz : Pf Γ (edge w p z) (2^241)) :
    Pf Γ (choose w q y H j p) (2^248-2^241) := by
  let P := choose w q y H j p
  have k := Force.addContext Γ (P.imp .bot)
  have t := R.pick (d:=2^248-3*2^241) k j p (carry k ju) (carry k low) (carryValid k vp) (by
    intro m Δ f i h ii lowI lowH vh hp mk
    have l : Force.extend f Γ Δ := comp k i
    have no : Pf Δ (rename f (P.imp .bot)) 0 := get (i _ List.mem_cons_self)
    simp only [P,rename,chooseMap] at no
    exact fromIndex (Z.map l) (carryLaw l law) (O.map l) (Dense.map D l) (R.map l)
      (carryValid l vr) (carryEdge l rq) (carry l ju) (cut.shiftCut l)
      (carryValid l vp) (carryEdge l pz) lowI lowH vh hp mk no)
  apply t.impI.classical.enlarge _ (by decide)
  have := chooseSize w q y H j p
  simp only [P,price,K,depth]
  omega

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
