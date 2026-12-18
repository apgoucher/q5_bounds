import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureMovesGraph
import Q5Bounds.Q5.Lower.Frontend.ForcingSignedScope

/-! # Reading a signed test at the linked pair of conditions

The first six entries are the condition, carrier, order, name domain,
equality table and membership table. The last three are the arguments of
the particular test. All nine entries are live and have graph images
before asking the evaluator to compute either truth set. -/
set_option pp.maxSteps 1700
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf T Site named get ap pad carry comp carryValid carryEdge carryTr tr edge checkAt)
open Atoms.EqLogic (memAt eqAt carryEq)
open Foundation (carryMem)
open Measure.Pinned (targetSite validAt)
open Prepared.Bearing.HeadSite (expanded)

open GraphKit.Orders (edgeF)
open Order.Compose.Joint.Ordinals
open Measure.Pinned (sourceSite)
open Measure.Pinned.Signed (Tags payload belowImage)
open Source.Forcing.Realize (checkTest)
open Prepared.Bearing.HeadSite (graphSlots)
open Checked.Card (bij)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

open private Line.rename_ex Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private twoMore from Q5Bounds.Q5.Lower.Frontend.ForcingMeasurePinTests
open Measure.Pinned (evaluated readings truthAt readingsDepth atImages linked)
open Measure.Pinned.Signed (Room Scope computation args evaluatedFrom)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {E F : Site n} {H U V X Y Z W e p q : Fin n}
  {σ τ : Fin 3 → Fin n} {a : HF.Formula 3}

def Run : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {H U V e : Fin n},
    Scope Γ e H U V (10*T) →
    ∀ (E F : Site n) (X Y Z W p q : Fin n) (σ τ : Fin 3 → Fin n)
      (a : HF.Formula 3), depth a ≤ 100 →
    (∀ j, Pf Γ (.mem (args E X Y p σ j) U) (12*T)) →
    (∀ j, Pf Γ (entry e (args E X Y p σ j) (args F Z W q τ j)) (12*T)) →
    Pf Γ (computation E F U X Y V Z W e p q σ τ a) (14*T)

theorem evaluationMap (f : Fin n → Fin m) (E F : Site n) (e p q : Fin n)
    (σ τ : Fin 3 → Fin n) (a : HF.Formula 3) :
    rename f (evaluated E F e p q σ τ a) =
      evaluated (E.map f) (F.map f) (f e) (f p) (f q) (f ∘ σ) (f ∘ τ) a := by
  simp only [evaluated,Line.rename_ex,readings,Line.rename_and,truthAt,rename,
    tr,Line.Ground.renameTranslate,Decide.Graph.entryEq]
  rfl

theorem evaluationDepth (E F : Site n) (e p q : Fin n) (σ τ : Fin 3 → Fin n)
    (sa : depth a ≤ 100) : depth (evaluated E F e p q σ τ a) ≤ 520 := by
  rw [evaluated,GraphKit.depth_ex,GraphKit.depth_ex]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right
    (readingsDepth ..) _) _) (by omega)

abbrev linkedHeight := 11*T+30+(122+2*2^16)+747

theorem Run.evaluate (run : Run) (scope : Scope Γ e H U V (10*T))
    (sa : depth a ≤ 100)
    (vp : Pf Γ (Force.valid E p) (T+709)) (vq : Pf Γ (Force.valid F q) (T+709))
    (xy : Pf Γ (entry e p q) (T+709))
    (ns : ∀ i, Pf Γ (named E (σ i)) (T+709))
    (nt : ∀ i, Pf Γ (named F (τ i)) (T+709))
    (rel : ∀ i, Pf Γ (entry e (σ i) (τ i)) T)
    (old : Room Γ E U X Y linkedHeight)
    (new : Room Γ F V Z W linkedHeight)
    (hc : Pf Γ (.mem E.carrier U) (11*T))
    (ho : Pf Γ (.mem E.order U) (11*T))
    (hn : Pf Γ (.mem E.names U) (11*T))
    (hx : Pf Γ (.mem X U) (11*T))
    (hy : Pf Γ (.mem Y U) (11*T))
    (jc : Pf Γ (entry e E.carrier F.carrier) (11*T))
    (jo : Pf Γ (entry e E.order F.order) (11*T))
    (jn : Pf Γ (entry e E.names F.names) (11*T))
    (jx : Pf Γ (entry e X Z) (11*T))
    (jy : Pf Γ (entry e Y W) (11*T)) :
    Pf Γ (evaluated E F e p q σ τ a) (15*T) := by
  have box := scope.left.grow (show 10*T ≤ 11*T by decide)
  have live : ∀ i, Pf Γ (.mem (args E X Y p σ i) U) (12*T) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_
      (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => ?_)))))
    · exact pad (box.below hc (pad vp (by decide))) (by decide)
    · exact pad hc (by decide)
    · exact pad ho (by decide)
    · exact pad hn (by decide)
    · exact pad hx (by decide)
    · exact pad hy (by decide)
    · exact pad (box.below hn (pad (ns i) (by decide))) (by decide)
  have links : ∀ i, Pf Γ (entry e (args E X Y p σ i) (args F Z W q τ i)) (12*T) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_
      (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => ?_)))))
    · exact pad xy (by decide)
    · exact pad jc (by decide)
    · exact pad jo (by decide)
    · exact pad jn (by decide)
    · exact pad jx (by decide)
    · exact pad jy (by decide)
    · exact pad (rel i) (by decide)
  have eval := run scope E F X Y Z W p q σ τ a sa live links
  exact pad (evaluatedFrom (sa.trans (by decide)) (by decide) old new vp vq ns nt eval)
    (by unfold linkedHeight T; omega)

/-- Output of the common scope and the two table allocations. -/
def ReadyRooms (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n},
    Force.extend α (expanded (target (site Ω))) Γ → ∀ {W M L S},
    Domain Γ α W M L S → ∀ {D}, Pf Γ (Order.describes edgeF D (α 9)) 0 →
    ∀ {d : Nat},
      (∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
        ∀ H U V X Y Z W, Scope Δ (f (α 5)) H U V (10*T) →
        Room Δ ((sourceSite α D S).map f) U X Y linkedHeight →
        Room Δ ((targetSite α).map f) V Z W linkedHeight →
        Pf Δ (.mem (f (α 3)) U) (11*T) → Pf Δ (.mem (f D) U) (11*T) →
        Pf Δ (.mem (f S) U) (11*T) → Pf Δ (.mem X U) (11*T) → Pf Δ (.mem Y U) (11*T) →
        Pf Δ (entry (f (α 5)) (f (α 3)) (f ((targetSite α).carrier))) (11*T) →
        Pf Δ (entry (f (α 5)) (f D) (f ((targetSite α).order))) (11*T) →
        Pf Δ (entry (f (α 5)) (f S) (f ((targetSite α).names))) (11*T) →
        Pf Δ (entry (f (α 5)) X Z) (11*T) → Pf Δ (entry (f (α 5)) Y W) (11*T) →
        Pf Δ .bot d) →
    Pf Γ .bot (max d (18*T)+4*T)

variable {L M S D : Fin n}

private theorem obtainRead (run : Run) (rooms : ReadyRooms Ω)
    (e : Force.extend α (expanded (target (site Ω))) Γ) (g : Domain Γ α W M L S)
    (desc : Pf Γ (Order.describes edgeF D (α 9)) 0) (sa : depth a ≤ 100)
    (vp : Pf Γ (Force.valid (sourceSite α D S) p) (T+709))
    (vq : Pf Γ (Force.valid (targetSite α) q) (T+709))
    (xy : Pf Γ (entry (α 5) p q) (T+709))
    (ns : ∀ i, Pf Γ (.mem (σ i) S) T)
    (nt : ∀ i, Pf Γ (named (targetSite α) (τ i)) (T+709))
    (rel : ∀ i, Pf Γ (entry (α 5) (σ i) (τ i)) T) :
    Pf Γ (evaluated (sourceSite α D S) (targetSite α) (α 5) p q σ τ a) (220*T) := by
  let P := evaluated (sourceSite α D S) (targetSite α) (α 5) p q σ τ a
  let Q := P.imp .bot
  have i := Force.addContext Γ Q
  have no : Pf (Q :: Γ) Q 0 := get List.mem_cons_self
  have bad : Pf (Q :: Γ) .bot (max (15*T+1) (18*T)+4*T) := by
    refine rooms (comp e i) (g.map i) (D:=D) (Order.extra Q desc) (d:=15*T+1) ?_
    intro m Δ f j H U V X Y Z W scope old new hc ho hn hx hy jc jo jn jx jy
    have z := comp i j
    have sol := run.evaluate (E:=(sourceSite α D S).map f) (F:=(targetSite α).map f)
      (p:=f p) (q:=f q) (σ:=f ∘ σ) (τ:=f ∘ τ) scope sa (carryValid z vp) (carryValid z vq)
      (carry z xy) (fun k => pad (carry z (ns k)) (by decide)) (fun k => carry z (nt k))
      (fun k => carry z (rel k)) old new hc ho hn hx hy jc jo jn jx jy
    have dne := carry j no
    unfold Q P at dne
    rw [rename,evaluationMap] at dne
    exact ap dne sol
  apply bad.impI.classical.enlarge _ (by decide)
  have sm : depth P ≤ 520 := evaluationDepth _ _ _ _ _ _ _ sa
  simp only [Q,price,Force.K,depth]
  omega

theorem Run.images (run : Run) (rooms : ReadyRooms Ω) : Images Ω := by
  intro n Γ α e W M A S g D desc σ τ a kind live link
  have sa : depth a ≤ 100 := by
    rcases kind with rfl|rfl|rfl <;> decide +kernel
  let Ξ := linked Γ (sourceSite α D S) (α 5)
  have i : Force.extend twoMore Γ Ξ := by
    intro v hv
    rw [twoMore,← Line.rename_comp]
    exact .tail _ (.tail _ (List.mem_map_of_mem (List.mem_map_of_mem hv)))
  have j := comp e i
  have dy : Pf Ξ (entry (twoMore (α 5)) 1 0) (T+635) := get List.mem_cons_self
  have vd : Pf Ξ (.mem 1 (twoMore (α 3))) (T+635) := get (.tail _ List.mem_cons_self)
  have vy := ((Measure.Pinned.registryAt _).map j).member dy (Measure.Pinned.carrierImage j) vd
  have dt := carry i desc
  rw [Order.describes,Line.rename_comp,SetArithmetic.two_map] at dt
  exact obtainRead (p:=1) (q:=0) (σ:=twoMore ∘ σ) (τ:=twoMore ∘ τ) run rooms j
    (g.map i) dt sa (pad vd (by decide)) vy (pad dy (by decide))
    (fun k => carry i (live k))
    (fun k => carry i (Measure.Pinned.namedAt e (pad g.namesAt (by decide)) (link k) (live k)))
    (fun k => carry i (link k))

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross
end
