import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionLevelsClosed

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two)
open GraphKit (depth closedF)
open Order.Compose (Hit Goal done level)
open Force (Pf T get ap pad carry comp)
open Measure.Pinned
open Prepared.Bearing.HeadSite (expanded graphSlots)
open Q5Bounds.DoughertyJech.Embeddings
open private Line.rename_and Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Union.opening from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionStageCutoff
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {U V W M H L S x y z t e : Fin n}

open Decide
open GraphKit.Orders (regularF)
open Source.Forcing.Realize (tests)
open Order.Compose (renLevel renReg)
open private Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

/-- The bound test first fixes a regular index over the old one. Its
    level comes with the assertion that the box contains every subset. -/
def full (U H : Fin n) := HF.Formula.all (.imp (Relations.subF U.succ 0) (.mem 0 H.succ))

def cabin (U t H : Fin n) := andF (level t U) (full U H)

def stage (t x H : Fin n) :=
  andF (.mem x t) (andF (regularF t) (ex (cabin 0 t.succ H.succ)))

theorem boundShape (H x : Fin n) :
    binary Source.Forcing.Realize.bound H x = andF (closedF H) (ex (stage 0 x.succ H.succ)) := by
  simp only [binary,Source.Forcing.Realize.bound,Line.rename_and,Line.rename_ex,rename,Line.rename_comp,
    SetArithmetic.two_map]
  rfl

theorem boundSize : depth Source.Forcing.Realize.bound ≤ 380 := by
  simp only [Source.Forcing.Realize.bound,GraphKit.depth_ex,GraphKit.depth_and,GraphKit.depth_rename,depth]
  decide +kernel

private theorem allSubsets (a : CheckRank.Frame Γ x U) (b : CheckRank.Frame Γ t H)
    (lt : Pf Γ (.mem x t) 0) : Pf Γ (full U H) (2^121) := by
  let P := Relations.subF U.succ (0 : Fin (n+1))
  have i := Order.added P Γ
  have h := CheckRank.subsetIn (U:=0) (a.map i) (b.map i) (carry i lt)
    (get (u:=P) (d:=0) List.mem_cons_self)
  exact (done h).imp.all.raise (by decide) (of_decide_eq_true rfl)

private theorem atStage (a : CheckRank.Frame Γ y U) (b : CheckRank.Frame Γ t H)
    (xy : Pf Γ (.mem x y) 0) (yt : Pf Γ (.mem y t) 0) :
    Goal Γ (ex (stage 0 x.succ H.succ)) (2^122) := by
  refine Goal.raise (d:=2^121+96) ?_ (by decide)
  refine Goal.witness y ?_
  simp only [stage,Line.rename_and,Line.rename_ex,rename,renReg,cabin,renLevel]
  exact ((done xy).leftRight ((done a.reg).leftRight (Goal.witness U
    (by rw [Line.rename_and,renLevel]
        exact (done a.lev).leftRight (done (allSubsets a b yt)))))).raise (by decide)

theorem offer (e : Force.extend α (expanded (target (site Ω))) Γ)
    (b : CheckRank.Frame Γ t H)
    (reg : Pf Γ (regularF y) 0) (xy : Pf Γ (.mem x y) 0) (yt : Pf Γ (.mem y t) 0) :
    Pf Γ (binary Source.Forcing.Realize.bound H x) (2^223) := by
  have a := (b.below (pad yt (by decide))).existsLevel
  have i := Union.opening a
  have r := carry i reg
  rw [renReg] at r
  have k : CheckRank.Frame _ y.succ 0 :=
    ⟨b.ground.map i,pad r (by decide),pad a.opened.pf (by decide)⟩
  rw [boundShape]
  have h := atStage (x:=x.succ) k (b.map i) (carry i xy) (carry i yt)
  have sm : depth (andF (closedF H) (ex (stage 0 x.succ H.succ))) ≤ 430 := by
    rw [← boundShape,binary,GraphKit.depth_rename]
    exact boundSize.trans (by decide)
  refine pad (a.elim (e:=2^222+24) ?_ sm) (by decide)
  simp only [Line.rename_and,Line.rename_ex,stage,cabin,renReg,rename,renLevel]
  exact (done (levelClosed (comp e i) (b.map i))).leftRight h

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross
end

