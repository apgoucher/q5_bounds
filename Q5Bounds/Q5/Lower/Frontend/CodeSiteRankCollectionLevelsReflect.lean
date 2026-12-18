import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionLevelsOffer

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

open private Order.Given Order.Given.mk Order.Given.pf Order.Given.left Order.Given.right Order.Given.split
  from Q5Bounds.Q5.Lower.Frontend.CodeOrderRegular
open private Prepared.Bearing.anchorDepth from Q5Bounds.Q5.Lower.Frontend.ForcingBearing
open private Prepared.Bearing.Pin.reg from Q5Bounds.Q5.Lower.Frontend.ForcingBearingStep
open Prepared.Bearing (anchor)

private theorem middle {j : Fin 8 → Fin n} (p : Pf Γ (rename j anchor) 0) :
    Pf Γ (regularF (j 5)) 512 ∧ Pf Γ (.mem (j 4) (j 5)) 512 ∧ Pf Γ (.mem (j 5) (j 6)) 512 := by
  have a := Order.Given.mk p ((GraphKit.depth_rename j anchor).le.trans
    (Prepared.Bearing.anchorDepth.trans (by decide)))
  have u := Order.Given.left (Order.Given.split a)
  have k₁ := Order.Given.left (Order.Given.split u)
  have k₂ := Order.Given.right (Order.Given.split k₁)
  have k₃ := Order.Given.right (Order.Given.split k₂)
  have k₄ := Order.Given.right (Order.Given.split k₃)
  have k₅ := Order.Given.right (Order.Given.split k₄)
  have c₁ := Order.Given.left (Order.Given.split (Order.Given.right (Order.Given.split u)))
  have c₂ := Order.Given.right (Order.Given.split c₁)
  have c₃ := Order.Given.right (Order.Given.split c₂)
  have c₄ := Order.Given.right (Order.Given.split c₃)
  exact ⟨Prepared.Bearing.Pin.reg (Order.Given.left (Order.Given.split k₅)) (by decide),
    pad (Order.Given.pf (Order.Given.left (Order.Given.split c₄))) (by decide),
    pad (Order.Given.pf (Order.Given.right (Order.Given.split c₄))) (by decide)⟩

/-- Use the final level as a preliminary enclosure of the level at the
    fifth index. Only this preliminary test uses the fifth index. -/
private theorem offerAt (e : Force.extend α (expanded (target (site Ω))) Γ)
    (a : Domain Γ α W M L S) :
    Pf Γ (binary Source.Forcing.Realize.bound M (α 9)) (2^224) := by
  have p := carry e (Prepared.Bearing.HeadSite.asAnchor (Prepared.Bearing.HeadSite.full _))
  rw [Line.rename_comp] at p
  let P := rename (α ∘ graphSlots) anchor
  have r := middle (j:=α ∘ graphSlots) (get (Γ:=P :: Γ) List.mem_cons_self)
  let R := regularF (α 10)
  let A := HF.Formula.mem (α 9) (α 10)
  let B := HF.Formula.mem (α 10) (α 11)
  let Δ := B :: A :: R :: P :: Γ
  have i : Force.extend id Γ Δ := Atoms.EqLogic.keep fun _ h =>
    .tail _ (.tail _ (.tail _ (.tail _ h)))
  have w := offer (x:=α 9) (y:=α 10) (comp e i) (a.data.high.map i)
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)
  exact pad ((((w.inlineProof (Order.extra A (Order.extra R r.2.2))).inlineProof
    (Order.extra R r.2.1)).inlineProof r.1).inlineProof p) (by decide)

theorem reflectAt (e : Force.extend α (expanded (target (site Ω))) Γ)
    (a : Domain Γ α W M L S) :
    Hit Γ (ex (ready Source.Forcing.Realize.bound (α 5).succ 0 (α 9).succ)) (2^225) := by
  have g := (registryAt _).map e
  have j : Pf Γ (entry (α 5) (α 9) (α 11)) (2^224) :=
    pad (carry e (lastArrow _)) (by decide)
  have r : GraphKit.Clause.reflect Source.Forcing.Realize.bound ∈ tests.clauses :=
    List.mem_append_right _ (.tail _ (.tail _ List.mem_cons_self))
  refine ⟨pad (g.obtainSource r (boundSize.trans (by decide)) j (offerAt e a)) (by decide),?_⟩
  have im : depth (image (α 5).succ 0) = 27 := rfl
  simp only [GraphKit.depth_ex,ready,GraphKit.depth_and,im,binary,GraphKit.depth_rename]
  have s := boundSize
  omega

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross
end

