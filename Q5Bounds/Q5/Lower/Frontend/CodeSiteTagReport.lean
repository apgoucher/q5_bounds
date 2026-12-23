import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagScan
import Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedTag
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReport
import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderHeader

/-! # The two operands of the theory test

Convert the active-line header to the actual input of the selector.
A failed fixed-axiom check and a missing schema at this same search
limit yield the tested disjunct of the theory report. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row.Rejection
open Row.MP.Witness.Reach (Base)
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open Source.Forcing.Arithmetic.Test.Definable (pairAt head)
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and)
open Strong (Pf pad carry ap get extra)
open MatrixEval.RejectPath
open MatrixEval (P)
open Row.MP.Witness.Mismatch (index indexMap short)
open Probe.Logic (stage)
open Trail (Stage Fits)
open Trail.Loaded (loaded)
open private Row.Input.liftClosed from Q5Bounds.Q5.Lower.Frontend.CodeRowInputStep
open private Row.Rejection.headerFromFields from Q5Bounds.Q5.Lower.Frontend.CodeRowBinderHeader
open private Row.Rejection.Probe.Logic.replayHeader from Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReport
open private Line.rename_comp Line.rename_number Line.rename_and Line.rename_num
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin 17 → Fin n} {L Z l D M c : Fin n}

private def data : List (HF.Formula 17) :=
  Row.Recognize.shape 11 6 5 4 :: pairAt head 11 10 ::
    (NumberSetup.seed :: Row.MP.laws).map (Order.closed 17)

private theorem dataBase : Base data := by
  have cl : ∀ p ∈ NumberSetup.seed :: Row.MP.laws, Order.closed 17 p ∈ data :=
    fun _ i => .tail _ (.tail _ (List.mem_map_of_mem i))
  refine ⟨?_,cl⟩
  have v := DecoderArithmetic.Commutative.rowFacts
    (Ξ:=DecoderArithmetic.Commutative.rowTheory 5) (fun _ i => i)
  apply v.map (f:=fun _ => 0)
  intro p hp
  change p ∈ (NumberSetup.seed :: arithmeticLaws).map (Order.closed 5) at hp
  obtain ⟨u,j,rfl⟩ := List.mem_map.mp hp
  rw [Row.Input.liftClosed]
  rcases List.mem_cons.mp j with rfl|j
  · exact cl _ List.mem_cons_self
  exact cl _ (.tail _ (.tail _ (.tail _ j)))

theorem readHeader (A : Base Γ) (a : LineAt Γ f)
    (line : Pf Γ (pairAt head (f 11) (f 10)) 0) :
    Pf Γ (Row.MP.Witness.Mismatch.index (f 6) (f 10)) (2^228) := by
  have h := Row.Rejection.headerFromFields dataBase (AddSeed.get List.mem_cons_self)
    (AddSeed.get (.tail _ List.mem_cons_self))
  have t := h.subst f
  rw [indexMap] at t
  refine pad (t.supplyAll (e:=0) (by decide) ?_) (by decide)
  intro u hu
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hu
  rcases List.mem_cons.mp hp with rfl|hp
  · rw [renameShape]
    exact a.fields.enlarge (by decide) le_rfl
  rcases List.mem_cons.mp hp with rfl|hp
  · rw [Children.renamePairAt]
    exact line
  obtain ⟨w,i,rfl⟩ := List.mem_map.mp hp
  rw [Row.Input.liftClosed]
  exact get (A.closed _ i)

def failed : P := .both (.neg TheoryCode.fixed) TheoryCode.missing
private def rest : P := .both Probe.Logic.header failed
private def annotated : P := .neg (.eq (.var 8) (.lit 0))

theorem report (A : Base Γ)
    (b : Probe.Bounded Γ L (f 12) (f 11) (f 6) (f 5) (f 4))
    (r : LineAt Γ f) (a : Probe.Parts Γ c (f 10) (f 6))
    (tag : Pf Γ (numeralF (f 5) 27) 0)
    (miss : Fits Γ (stage.view (Probe.Logic.slots f L Z l D M c) failed) d) :
    Pf Γ (Probe.bad TheoryCode.bad L Z (f 12) l D M (f 11) (f 6) (f 5) (f 4))
      (max (2^230) d+800) := by
  let τ := Probe.Logic.slots f L Z l D M c
  let σ := Probe.pack (f 4) (f 5) (f 6) (f 11) M D l L Z (f 12)
  have lim : loaded.Limit σ L :=
    ((((Trail.onPath L Z (f 12) l D M).push (f 11) 5).push (f 6) 6).push (f 5) 7).push (f 4) 8
  have sizes := a.below A b.nl (AddSeed.pad r.head (by decide)) b.head
  have left := Probe.smallOf A b.nl a.left sizes.1 (by decide)
  have right := Probe.smallOf A b.nl a.right sizes.2 (by decide)
  have equality : Fits Γ (stage.view τ Probe.Logic.header) (2^230) :=
    Row.Rejection.Probe.Logic.replayHeader A r.head a
  have test := Stage.both equality miss
  have u := Stage.pick (j:=10) (p:=rest) (lim.push c 9) right test
  have v := Stage.pick (j:=9) (p:=.ex 10 rest) lim left u
  have w := Stage.right annotated v
  let N := Trail.Native.tag (f 5) 27
  have t : Pf Γ N 64 := by
    refine pad (Deriv.exI (p:=andF (.eq 0 (f 5).succ) (numeralF 0 27)) (d:=32)
      (f 5) ?_ (by
        rw [price, GraphKit.depth_ex,depth_and,depth, Strong.K]
        have := Probe.literalSizeAll (0 : Fin (n+1)) 27
        omega)) (by decide)
    rw [Line.rename_and,Line.rename_num]
    exact pad ((Order.AtRank.refl (k:=Strong.K) (by decide) A.eq (f 5)).andI tag
      (by rw [price, depth_and, depth, Strong.K]; have := Probe.literalSizeAll (atSlot (f 5) 0) 27; omega)) (by decide)
  have e := Force.addContext Γ N
  have label : Pf (N :: Γ) (loaded.view σ (Trail.Loaded.tag 27)) (2^220) :=
    (Trail.Loaded.atTag (f 4) (f 5) (f 6) (f 11) M D l L Z (f 12)).view (A.map e)
      (by decide) (get List.mem_cons_self)
  have out := Stage.both (Trail.done (label.inlineProof t)) w
  have ready : Trail.Prepared loaded :=
    (((((((Trail.Prepared.start.push 2).push 3).push 4).push 5).push 6).push 7).push 8)
  have s := fits
  unfold Trail.Local at s
  have final : Fits Γ (loaded.view σ TheoryCode.bad) (max (2^230) d+800) :=
    out.pad (by omega)
  exact final ((ready.bound σ TheoryCode.bad).trans (by omega))

end Q5Bounds.Frontend.SetProof.Prepared.Tag
end
