import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSupportBridge
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureResidueFinish

/-! # The two graph images and the seed at one condition -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf T get pad comp carry named tr Bundle edge carryValid carryEdge carryTr)
open Measure.Pinned (targetSite)
open Atoms.EqLogic (memAt eqAt carryEq)
open Superhuge (subset mapOn both)
open Measure.Seed (indexed inAll atEach hasHit traced sliced hit defines)
open private Listing.basis from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof
open private Listing.atomicAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankTrans
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {ps : List (HF.Formula 5)} {f : Fin n → Fin m} {α : Fin 19 → Fin n}
  {W M L H q p k j S u x y z a b i g δ C D J s : Fin n}
  {t : Fin 6 → Fin n} {ρ : Fin 7 → Fin n}
attribute [local irreducible] tr memAt eqAt
namespace SupportedIndex
open Collection.Cross (Run ReadyRooms Down Up)
variable {h l r : Nat} {G X Y Z : Fin n} {P : HF.Formula 3}
open private Line.Ground.depth_bound from Q5Bounds.Q5.Lower.Frontend.CodeLineGround
open private Union.botAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionIntro
open Measure.Seed.Support.Pick (args argsMap)
open private closedAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureTestReflect

def slots (D δ g J s : Fin n) : Fin 5 → Fin n :=
  Fin.cases D (Fin.cases δ (three g J s))

theorem slotsMap (f : Fin n → Fin m) (D δ g J s : Fin n) :
    f ∘ slots D δ g J s = slots (f D) (f δ) (f g) (f J) (f s) :=
  funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl))))

def denial : HF.Formula 5 := .all (.imp (traced 0 1 2 3 4 5) .bot)

theorem combine (derive : Measure.Pr receipt (goal 5 2 3 0 1) 10000)
    (tfr : Tools ps) (c : TraceFrame ps Γ α W M L H t ρ j S u)
    (giv : Given Γ α ρ q δ g)
    (nd : Pf Γ (named (targetSite α) (ρ 4)) 512)
    (nc : Pf Γ (named (targetSite α) C) 512)
    (fr : Pf Γ (Select.frozen (targetSite α) C (args (ρ 4) δ g (ρ 4)) test) 0)
    (idx : Link Γ α S q δ δ (3*T))
    (left : RowAt Γ α S (ρ 5) q C x X)
    (middle : RowAt Γ α S (ρ 5) q (ρ 4) y Y)
    (right : RowAt Γ α S (ρ 5) q g z G) :
    Pf Γ (tr (targetSite α) q (slots (ρ 4) δ g (ρ 5) (ρ 6)) (denial.imp .bot)) (316*T) := by
  have A := Listing.basis c.frame.head.origin
  have v := pad giv.live (show 512 ≤ T by decide)
  have lc := Link.ofRow A giv.live nc left
  have ld := Link.ofRow A giv.live nd middle
  have lg := Link.ofRow A giv.live giv.graph right
  have vals := transferValues tfr c giv lg
  have src := (split A giv.live nc nd giv.index giv.graph fr).2
  have all := tfr.send c giv.live giv.pin lc ld lg (by decide) (by decide +kernel) downAccept
    (by decide) (pad src (by decide))
  obtain ⟨_,ind,fn⟩ := giv.outputs c.frame
  have funG := tfr.send c giv.live giv.pin lg lg lg (by decide) (by decide +kernel) downFunctional
    (by decide) (pad fn (by decide))
  have lg' := lg.grow (show 2*T ≤ 3*T by decide)
  have onIndex := tfr.send c giv.live giv.pin lg' idx lg' (by decide) (by decide +kernel)
    downIndexed (by decide) (pad ind (by decide))
  let σ : Fin 9 → Fin n := Fin.cases (ρ 5) (Fin.cases (ρ 6) (Fin.cases δ (Fin.cases g
    (Fin.cases C (Fin.cases (ρ 4) (three X Y G))))))
  have env : Bundle.Ready Γ (targetSite α) q σ receipt (315*T) := by
    refine ⟨⟨fun P hp => ?_⟩,v,?_⟩
    · simp only [receipt,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact pad (closedAt (ForcedUnique.refl A v)) (by decide)
      · exact pad (closedAt (ForcedUnique.symm A q)) (by decide)
      · exact pad (closedAt (ForcedUnique.trans A q)) (by decide)
      · exact pad (closedAt (ForcedUnique.mem A q)) (by decide)
      · rw [show functional (0 : Fin 9) = rename (fun _ => 0) (functional (0 : Fin 1))
          from rfl,Force.trRename]
        exact pad (Force.down A.order (by decide +kernel) c.frame.ready.live v giv.pin
          c.graph.fn) (by decide +kernel)
      · rw [show functional (8 : Fin 9) = rename (three 8 8 8) (functional 0)
          from rfl,Force.trRename,SetArithmetic.three_map]
        exact pad funG (by decide)
      · rw [show entry (0 : Fin 9) 4 6 = rename (three 0 4 6) (entry 0 1 2) from rfl,
          Force.trRename,SetArithmetic.three_map]
        exact pad left.row (by decide)
      · rw [show entry (0 : Fin 9) 5 7 = rename (three 0 5 7) (entry 0 1 2) from rfl,
          Force.trRename,SetArithmetic.three_map]
        exact pad middle.row (by decide)
      · rw [show indexed (8 : Fin 9) 2 = rename (three 8 2 8) (indexed 0 1) from rfl,
          Force.trRename,SetArithmetic.three_map]
        exact pad onIndex (by decide)
      · rw [show bridge (3 : Fin 9) 8 0 = rename (three 3 8 0) (bridge 0 1 2) from rfl,
          Force.trRename,SetArithmetic.three_map]
        exact pad vals (by decide)
      · rw [show accept (6 : Fin 9) 7 8 = rename (three 6 7 8) (accept 0 1 2) from rfl,
          Force.trRename,SetArithmetic.three_map]
        exact pad all (by decide)
      · rw [show sliced (4 : Fin 9) 5 2 3 = rename (four 4 5 2 3) (sliced 0 1 2 3) from rfl,
          Force.trRename,fourMap]
        exact pad (selected giv.live fr) (by decide)
    · exact Fin.cases (c.frame.ready.names 5) (Fin.cases (c.frame.ready.names 6)
        (Fin.cases (pad giv.index (by decide)) (Fin.cases (pad giv.graph (by decide))
          (Fin.cases (pad nc (by decide)) (Fin.cases (pad nd (by decide))
            (Fin.cases left.image (Fin.cases middle.image fun _ => right.image)))))))
  have out := env.force derive le_rfl receiptSize A.order (by decide)
  rw [show goal (5 : Fin 9) 2 3 0 1 = rename (slots 5 2 3 0 1) (denial.imp .bot) from rfl,
    Force.trRename,slotsMap] at out
  exact pad out (by decide)

end SupportedIndex
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
