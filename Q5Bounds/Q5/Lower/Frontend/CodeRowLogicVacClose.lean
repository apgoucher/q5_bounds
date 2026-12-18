import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicStable
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicChecked
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicVacCase
import Q5Bounds.Q5.Lower.Frontend.CodeRowGateUnarySome

/-! # The two vacuity matrices from invariance at the original line

The forward test in tag 22 reads the antecedent before the stack grows.
The reverse test in tag 24 reads the final consequent after it grows.
The same two addresses are used below the quantifiers.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Vac
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open MatrixEval.RejectPath (Pattern)
open MP.Witness.Reach (Base)
open Strong (Pf pad fit get extra carry)
open SetArithmetic (rename)
open GraphKit (depth depth_and)
open HistoryAgreement.Graph (Ground)
open MP (sat satDepth)
open Recognize (site)
open Propositional (law)
variable {n m d k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {U D x y t z a b c σ : Fin n}
    {ps : List (HF.Formula 5)} {f : Fin 17 → Fin n} {g : Fin n → Fin m}

open Quantified (ambient atLine atExtension allBelow someBelow)
open Distribution (witnesses inherited impLaw allLaw lineAt allAt underImp)
open private Line.rename_and Line.rename_comp Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open DecoderArithmetic (Build done)
open Children (up bindSlots)

private theorem someAt (ρ : Fin 18 → Fin n) (i : Fin 18) :
    rename ρ (someBelow (atExtension i)) =
      Gate.atSomeStack (ρ (ambient 2)) (ρ (ambient 3)) (ρ i) (ρ 10) := by
  simp only [someBelow,Quantified.someE,Quantified.existsIn,Children.member,Children.more,
    atExtension,Children.answer,Line.rename_ex,Line.rename_and,rename,MP.satMap,MP.satAt,
    Order.renameOrdered]
  rfl

private theorem vacLine (f : Fin 17 → Fin n) (x b : Fin n) :
    let U := f (site 2)
    let D := f (site 3)
    let σ := f 9
    rename (witnesses f x x x b x x x) (Quantified.matrix 2) =
      Quantified.single (sat U D (f 10) σ) (sat U D x σ) (sat U D b σ)
        ((onStacks U D x σ).imp (sat U D b σ)) (each 2 U D σ x) := by
  dsimp only
  rw [Quantified.matrix,Quantified.single]
  simp only [Line.rename_and,rename,lineAt,allAt]
  simp only [allBelow,Quantified.allE,Quantified.every,Children.member,Children.more,
    Quantified.old,atLine,atExtension,Children.answer,rename,MP.satMap,MP.satAt,Order.renameOrdered]
  rfl

private theorem elimLine (f : Fin 17 → Fin n) (x y i l r b : Fin n) :
    let U := f (site 2)
    let D := f (site 3)
    let σ := f 9
    rename (witnesses f x y i l r b y) (Quantified.matrix 4) =
      Quantified.double (sat U D (f 10) σ) (sat U D l σ) (sat U D r σ) (sat U D b σ) (sat U D y σ)
        ((sat U D l σ).imp (onStacks U D i σ))
        ((sat U D b σ).imp (Gate.atSomeStack U D x σ))
        (Gate.allImp U D i x y σ) (each 4 U D σ y) := by
  dsimp only
  rw [Quantified.matrix,Quantified.double]
  simp only [Line.rename_and,rename,lineAt,allAt,someAt,underImp]
  simp only [allBelow,Quantified.allE,Quantified.every,Children.member,Children.more,
    Quantified.old,atLine,atExtension,Children.answer,rename,MP.satMap,MP.satAt,Order.renameOrdered]
  rfl

private theorem someOut (A : Base Γ) (G : Ground Γ U) (live : Pf Γ (.mem σ U) 8192)
    (na : Pf Γ (number a) 512) (h : UnaryAt Γ 10 a x) :
    Pf Γ ((sat U D a σ).imp (Gate.atSomeStack U D x σ)) (2^233+24) := by
  obtain ⟨_,nt,nx,tag,outer⟩ := h
  have w := Gate.existential (D:=D) A G live na (pad nt (by decide)) (pad nx (by decide)) tag outer
  apply w.left
  apply fit
  have s := Gate.atSomeStackSize U D x σ
  simp only [depth_and,depth,satDepth]
  omega

private theorem finishMatrix (hk : k < 7) {i l r : Fin n}
    (h : Build Γ (rename (witnesses f x y i l r b c) (Quantified.matrix k))
      Strong.K (2^234+8700)) :
    Pf Γ (rename (f ∘ up 7) (bindSlots 8 (Quantified.matrix k))) (2^235) := by
  have bound := (Quantified.checkedMatrix k hk).bound
  have cost : price (rename (witnesses f x y i l r b c) (Quantified.matrix k)) ≤ Strong.K := by
    rw [price,GraphKit.depth_rename]
    unfold Strong.K
    omega
  have last := Quantified.introMatrix k hk _ (h cost)
  rw [inherited] at last
  exact pad last (by decide)

theorem matrix22 (s : Stable ps 2) :
    Tagged ps (bindSlots 8 (Quantified.matrix 2)) 22 (pattern 22) := by
  intro n Γ f e paid test tag X Y Z W h
  change Read Γ X Y Z W (.node (.lit 7) (.node .x (.node (.lit 9) .x))) (f 10) at h
  obtain ⟨x,b,root,left,right⟩ := h.impOut
  obtain ⟨u,allX,hx⟩ := right.unaryOut
  rw [left.xEq] at root
  rw [hx.xEq] at allX
  have A := lookupBase.map e
  have G := decoderGround.map e
  have live := carry e liveAssignment
  let D := f (site 3)
  have node := impLaw (D:=D) A G live (MP.numMap e rootNum) root
  have give := (allLaw (D:=D) A G live root.right allX).2
  have hold := s.every (x:=X) e paid test tag ⟨b,root⟩
  refine finishMatrix (f:=f) (x:=X) (y:=X) (i:=X) (l:=b) (r:=X) (b:=X) (c:=X)
    (k:=2) (by decide) ?_
  rw [vacLine]
  intro cost
  exact pad (((done node).and ((done give).and (done hold))) cost) (by decide)

theorem matrix24 (s : Stable ps 4) :
    Tagged ps (bindSlots 8 (Quantified.matrix 4)) 24 (pattern 24) := by
  intro n Γ f e paid test tag X Y Z W h
  change Read Γ X Y Z W (.node (.lit 7) (.node
    (.node (.lit 9) (.node (.lit 7) (.node .x .y)))
    (.node (.lit 7) (.node (.node (.lit 10) .x) .y)))) (f 10) at h
  obtain ⟨l,r,root,left,right⟩ := h.impOut
  obtain ⟨i,first,inner⟩ := left.unaryOut
  obtain ⟨b,c,second,someX,hc⟩ := right.impOut
  obtain ⟨x,y,m,hx,hy⟩ := inner.impOut
  obtain ⟨u,someB,hu⟩ := someX.unaryOut
  rw [hu.xEq] at someB
  rw [hc.yEq] at second
  rw [hx.xEq,hy.yEq] at m
  have A := lookupBase.map e
  have G := decoderGround.map e
  have live := carry e liveAssignment
  let D := f (site 3)
  have node := impLaw (D:=D) A G live (MP.numMap e rootNum) root
  have branch := impLaw (D:=D) A G live root.right second
  have intro := (allLaw (D:=D) A G live root.left first).1
  have take := someOut (D:=D) A G live second.left someB
  have fire : Pf Γ (Gate.allImp (f (site 2)) D i X Y (f 9)) (2^234) := by
    obtain ⟨_,_,nx,ny,tag,outer,body⟩ := m
    exact Gate.stackImp A G live first.child (pad nx (by decide)) (pad ny (by decide))
      tag outer body
  have hold := s.every (x:=Y) e paid test tag ⟨l,r,b,root,second⟩
  refine finishMatrix (f:=f) (x:=X) (y:=Y) (i:=i) (l:=l) (r:=r) (b:=b) (c:=Y)
    (k:=4) (by decide) ?_
  rw [elimLine]
  intro cost
  exact pad (((done node).and ((done branch).and ((done intro).and
    ((done take).and ((done fire).and (done hold)))))) cost) (by decide)

theorem close22 (scan : Shared) (s : Stable ps 2) :
    Pf (numeralF 5 22 :: tableOf (laws ps))
      (Recognize.move (bindSlots 8 (Quantified.matrix 2))) Recognize.budget := by
  have sm := matrixDepth (i:=2) (by decide)
  exact pad (fromVacPattern scan sm (Or.inl rfl)
    (Tagged.finish sm (by decide +kernel) (matrix22 s))) (by decide)

theorem close24 (scan : Shared) (s : Stable ps 4) :
    Pf (numeralF 5 24 :: tableOf (laws ps))
      (Recognize.move (bindSlots 8 (Quantified.matrix 4))) Recognize.budget := by
  have sm := matrixDepth (i:=4) (by decide)
  exact pad (fromVacPattern scan sm (Or.inr rfl)
    (Tagged.finish sm (by decide +kernel) (matrix24 s))) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Vac
end
