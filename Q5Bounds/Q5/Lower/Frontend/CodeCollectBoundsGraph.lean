import Q5Bounds.Q5.Lower.Frontend.CodeCollectBoundsBase

/-! # Separate the partial graph of least witnesses -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.CollectBounds
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf get carry pad ap)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose Decide
open GraphKit.Orders (regularF inLevelF dep_in)
variable {n m d k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {θ x i j s V g w u y α β : Fin n} {R : HF.Formula (k+2)}
  {σ : Fin k → Fin n} {f : Fin n → Fin m} {Q : HF.Formula n}
  {count : k ≤ 8} {size : depth R ≤ 300}

def chosen (R : HF.Formula (k+2)) (σ : Fin k → Fin n) (θ w : Fin n) :=
  ex (ex (andF (ordered 1 0 w.succ.succ)
    (least R (fun a => (σ a).succ.succ) θ.succ.succ 1 0)))

def spec (R : HF.Formula (k+2)) (σ : Fin k → Fin n) (θ g V : Fin n) :=
  HF.Formula.all (iffF (.mem 0 g.succ)
    (andF (.mem 0 V.succ) (chosen R (Fin.succ ∘ σ) θ.succ 0)))

def test (R : HF.Formula (k+2)) : HF.Formula (k+2) :=
  chosen R (fun a => a.succ.succ) 1 0

theorem renChosen (f : Fin n → Fin m) :
    rename f (chosen R σ θ w) = chosen R (f ∘ σ) (f θ) (f w) := by
  simp only [chosen,Line.rename_ex,Line.rename_and,renameOrdered,renLeast]
  rfl

theorem renSpec (f : Fin n → Fin m) :
    rename f (spec R σ θ g V) = spec R (f ∘ σ) (f θ) (f g) (f V) := by
  simp only [spec,iffF,Line.rename_and,rename,renChosen]
  rfl

theorem chosenSize (size : depth R ≤ 300) (σ : Fin k → Fin n) (θ w : Fin n) :
    depth (chosen R σ θ w) ≤ 350 := by
  have a := leastSize size (fun a => (σ a).succ.succ) θ.succ.succ 1 0
  have b := Graph.ordDepth 1 0 w.succ.succ
  simp only [chosen,depth_ex,depth_and]
  omega

theorem specSize (size : depth R ≤ 300) (σ : Fin k → Fin n) (θ g V : Fin n) :
    depth (spec R σ θ g V) ≤ 380 := by
  have a := chosenSize size (Fin.succ ∘ σ) θ.succ 0
  simp only [spec,iffF,depth_and,depth]
  omega

def graphRule (R : HF.Formula (k+2)) (count : k ≤ 8) (size : depth R ≤ 300) :=
  GroundRules.Rule.separate (test R) (Nat.succ_le_succ count) ((chosenSize size _ _ _).trans (by decide))

theorem separate (paid : Order.closed n (graphRule R count size).sentence ∈ Γ)
    (σ : Fin k → Fin n) (θ V : Fin n) :
    Hit Γ (ex (spec R (Fin.succ ∘ σ) θ.succ 0 V.succ)) 20 := by
  have h := PathSeparate.reopen (test R) (by omega)
    ((chosenSize size _ _ _).trans (by decide)) V (Fin.cases θ σ) paid
  simp only [PathSeparate.schema,Line.rename_ex,Line.rename_and,rename,test,renChosen] at h
  refine ⟨pad h (by omega),?_⟩
  have r := specSize size (Fin.succ ∘ σ) θ.succ 0 V.succ
  rw [depth_ex]; omega

theorem row (size : depth R ≤ 300) (h : Pf Γ (spec R σ θ g V) 0) (w : Fin n) :
    Hit Γ (iffF (.mem w g) (andF (.mem w V) (chosen R σ θ w))) 2 := by
  have z := (Hit.mk h (Order.Compose.small (specSize size ..))).atSlot w
  simp only [iffF,Line.rename_and,rename,renChosen] at z
  exact z

theorem write (size : depth R ≤ 300) (h : Pf Γ (spec R σ θ g V) 0)
    (m : Pf Γ (.mem w V) (2^220)) (o : Pf Γ (ordered x i w) 0)
    (r : Pf Γ (least R σ θ x i) 0) : Pf Γ (entry g x i) (2^221) := by
  have a : Goal Γ (chosen R σ θ w) 48 := by
    unfold chosen
    refine Goal.witness x ?_
    rw [Line.rename_ex]
    refine Goal.witness i ?_
    simp only [Line.rename_and,renameOrdered,renLeast]
    exact (done o).leftRight (done r)
  have p := (row size h w).right
  have z := ap p.pf (((done m).leftRight a) p.assume.size)
  exact pad (Graph.entryIntro o z) (by decide)

end Q5Bounds.Frontend.SetProof.CollectBounds
end
