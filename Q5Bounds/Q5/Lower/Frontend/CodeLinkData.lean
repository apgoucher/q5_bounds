import Q5Bounds.Q5.Lower.Frontend.CodeForcedFinish

noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link
open Q5Bounds.Q5.Lower Q5Bounds.Theory
open LaverWA0 VonNeumannArithmetic
open GraphKit
open Source.Forcing Source.Forcing.Realize

open SetArithmetic (rename two three)

variable {V : Type}

def lastHeight : HF.Formula 1 :=
  ex (ex (ex (ex (ex (ex (ex (ex (andF (.eq 6 8)
    (rename Fin.castSucc (Premise.data Orders.both (Clause.laws tests.clauses)))))))))))

/-- Carrier, order relation and the set of names at the last height. -/
def orderF : HF.Formula 3 := ex <|
  andF (Premise.atIndex lastHeight 0) <| andF (Premise.atIndex cofinalHeads 0) <|
  andF (rename (two 1 0) (Orders.setF Orders.carrierF)) <|
  andF (rename (two 2 0) (Orders.setF Orders.edgeF))
    (rename (two 3 0) NameTests.nameSet)

/-- The eleven fields in verifier order, followed by the original input.
The membership of the last three names is already in the certificate. -/
def dataF : HF.Formula 12 :=
  andF (rename (three 1 2 3) orderF) <|
  andF (rename (three 4 11 11) Checks.formula) <|
  andF (.mem 4 3) <| andF (.mem 5 3) <| andF (.mem 6 3) (.mem 7 3)

open YesMetaZFC.Logic FirstOrder
open CutoffCompactness ScopeCalculus MoveLive

def args (f : Fin 11 → V) (u : V) : Fin 12 → V := Fin.snoc f u

def data : Form Env := Line.read dataF (args field (name z))

private theorem upper {x y a b : Nat} (p : x ≤ a) (q : y ≤ b) :
    max x (y+1) + 2 ≤ max a b + 3 := by omega

private theorem part {n k : Nat} {P Q : HF.Formula n} (h : depth (andF P Q) ≤ k) :
    depth P ≤ k ∧ depth Q ≤ k := by
  rw [depth_and] at h
  omega

private theorem top_depth : depth cofinalHeads ≤ 580 :=
  (part (part Critical.stageDepth).2).2

private theorem andBound {n a b} {P Q : HF.Formula n}
    (x : depth P ≤ a) (y : depth Q ≤ b) : depth (andF P Q) ≤ max a b + 3 := by
  rw [depth_and];exact upper x y

private theorem exBound {n a} {P : HF.Formula (n+1)} (x : depth P ≤ a) :
    depth (ex P) ≤ a+3 := by
  rw [depth_ex];omega

private theorem indexBound {n a} {P : HF.Formula 1} (x : depth P ≤ a) (i : Fin n) :
    depth (Premise.atIndex P i) ≤ a := by rw [Premise.atIndex,depth_rename];exact x

private theorem bridgeRest : depth (andF (andF (.mem (4 : Fin 11) 1) (andF (.mem 1 2)
    (andF (.mem 2 0) (andF (.mem 0 6) (.mem 2 5))))) (andF (entry 3 4 2)
    (andF (entry 3 2 6) (entry 3 1 0)))) ≤ 130 := by decide +kernel

private theorem bridgeBodyFit : depth Premise.bridgeBody ≤ 590 := by
  have t := Critical.stageTight
  let u := indexBound (n:=11) t
  exact (andBound (andBound (u 2) (andBound (u 1) (u 0))) bridgeRest).trans (by decide)

private theorem bridgeFit : depth Premise.bridge ≤ 600 :=
  (exBound (exBound (exBound bridgeBodyFit))).trans (by decide)

private theorem arrowsFit : depth Premise.arrows ≤ 610 := by
  have k : depth (twoStep (0 : Fin 8) 1 3) ≤ 70 := by decide +kernel
  have j : depth (andF (entry (0 : Fin 8) 2 5) (entry 0 4 6)) ≤ 70 := by decide +kernel
  exact (andBound (andBound k bridgeFit) j).trans (by decide)

private theorem graph_bound (P Q : HF.Formula 1) (b : depth P ≤ 580) (d : depth Q ≤ 580) :
    depth (Premise.data P Q) ≤ 680 := by
  have a : depth (Premise.stages P) ≤ 610 := by
    simp only [Premise.stages,Premise.atIndex,depth_and,depth_rename]
    exact (upper b (upper b (upper b (upper b (upper b b))))).trans (by decide)
  have c : depth Premise.chain ≤ 420 := by decide +kernel
  have e := arrowsFit
  have f : depth Premise.fixed ≤ 420 := by
    simp only [Premise.fixed,depth_and,depth_rename]
    decide +kernel
  have g : depth Premise.aboveOmega ≤ 420 := by decide +kernel
  have h : depth (functional 0 : HF.Formula 8) ≤ 420 := by decide +kernel
  have i : depth Premise.downward ≤ 420 := by decide +kernel
  simp only [Premise.data,Premise.atIndex,depth_and,depth_rename]
  exact (upper a (upper c (upper e (upper f (upper g (upper h (upper i d))))))).trans (by decide)

private theorem last_bound (P : HF.Formula 8) (h : depth P ≤ 680) :
    depth (ex (ex (ex (ex (ex (ex (ex (ex (andF (.eq 6 8)
      (rename Fin.castSucc P))))))))) : HF.Formula 1) ≤ 710 := by
  simp only [depth_ex,depth_and,depth_rename,depth]
  omega

private theorem height_depth : depth lastHeight ≤ 710 := by
  have d := Clause.depth_laws (cs := tests.clauses) (D := 470) (K := 4)
    (fun c hc => ⟨(fits.clauses c hc).1,(tests.cost c hc).2⟩)
  rw [tests.count] at d
  exact last_bound _ (graph_bound _ _ (part Critical.stageDepth).1 (d.trans (by decide)))

private theorem order_bound (H G : HF.Formula 1) (P Q R : HF.Formula 2)
    (h : depth H ≤ 710) (l : depth G ≤ 580) (a : depth P ≤ 430)
    (b : depth Q ≤ 430) (g : depth R ≤ 460) :
    depth (ex (andF (Premise.atIndex H 0) (andF (Premise.atIndex G 0)
      (andF (rename (two 1 0) P) (andF (rename (two 2 0) Q)
        (rename (two 3 0) R))))) : HF.Formula 3) ≤ 740 := by
  simp only [Premise.atIndex,depth_ex,depth_and,depth_rename]
  omega

private theorem data_bound (P Q : HF.Formula 3) (f : depth P ≤ 740) (k : depth Q ≤ 430) :
    depth (andF (rename (three 1 2 3) P) (andF (rename (three 4 11 11) Q)
      (andF (.mem 4 3) (andF (.mem 5 3) (andF (.mem 6 3) (.mem 7 3))))) : HF.Formula 12) ≤ 760 := by
  simp only [depth_and,depth,depth_rename]
  omega

theorem data_depth : depth dataF ≤ 760 := by
  have a : depth (Orders.setF Orders.carrierF) ≤ 430 :=
    Orders.dep_set _ ((Orders.dep_relation (1 : Fin 2) 0 0).trans (by decide))
  have b : depth (Orders.setF Orders.edgeF) ≤ 430 := Orders.dep_set _ Orders.dep_edge
  exact data_bound orderF _ (order_bound _ _ _ _ _ height_depth top_depth a b
    NameTests.names_depth) Checks.small

theorem data_rank : formulaRank data ≤ 3058 :=
  (Line.read_rank dataF _).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 data_depth) 18)

end Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link
end
