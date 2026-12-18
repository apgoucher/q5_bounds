import Q5Bounds.Q5.Lower.Frontend.CodeUniversalBlock
import Q5Bounds.Q5.Lower.Frontend.CodeArithmeticSeparate
import Q5Bounds.Q5.Lower.Frontend.CodeLowSeed

/-! # Comparing two iteration graphs at a number

The graphs may contain unrelated entries outside the requested initial segment.
The induction predicate only compares their outputs at indices contained in y.
It is shared by addition and multiplication. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Iteration
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename depth_ex)
open CodeInduction.ForcedFinish
open GroundMatrix.Terms.Addition (cap Fact)
open AddSeed
open AddAdvance (induct)
variable {n d : Nat} {Γ : List (HF.Formula n)} {X D i j y g h u v : Fin n}

/-- Reuse a five-argument ground law at the caller's rank, including
    when several arguments denote the same set. -/
theorem applyFive {p : HF.Formula 5} {k : Nat}
    (t : rename (Fin.elim0 : Fin 0 → Fin n) (Atoms.Equation.closeFive p) ∈ Γ)
    (room : price p + 20 ≤ k) (σ : Fin 5 → Fin n) :
    Deriv Γ (rename σ p) k 10 :=
  Deriv.specialiseBlock (n:=0) (m:=5) (p:=p) (ρ:=Fin.elim0) (d:=0)
    ((Deriv.hyp t).enlarge (Nat.zero_le k) le_rfl) σ (fun i => i.elim0) room

def inside (i y : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 i.succ) (.mem 0 y.succ))

def compareAt (g h i : Fin n) : HF.Formula n :=
  .all (.all (.imp (entry g.succ.succ i.succ.succ 1)
    (.imp (entry h.succ.succ i.succ.succ 0) (.eq 1 0))))

def test (y g h i : Fin n) := (inside i y).imp (compareAt g h i)

def P : HF.Formula 5 := test 1 2 3 0

theorem testDepth (y g h i : Fin n) : GraphKit.depth (test y g h i) = 29 := rfl

theorem separation : Fact start (RawSeparate.sepF P) 16323 :=
  RawSeparate.arithmetic (by unfold P; rw [testDepth]; exact of_decide_eq_true rfl)

def part (X y g h i : Fin n) := andF (.mem i X) (test y g h i)
def point (X y g h D i : Fin n) :=
  andF ((HF.Formula.mem i D).imp (part X y g h i)) ((part X y g h i).imp (.mem i D))
def subsetLaw (X y g h D : Fin n) : HF.Formula n :=
  .all (point X.succ y.succ g.succ h.succ D.succ 0)
def separated (X y g h : Fin n) := ex (subsetLaw X.succ y.succ g.succ h.succ 0)

theorem partDepth (X y g h i : Fin n) : depth (part X y g h i) = 32 := by
  rw [part,depth_and,testDepth]
  rfl

theorem pointDepth (X y g h D i : Fin n) : depth (point X y g h D i) = 36 := by
  simp only [point,depth_and,depth,partDepth]
  rfl

theorem sepDepth (X y g h : Fin n) : depth (separated X y g h) = 40 := by
  rw [separated,depth_ex,subsetLaw,depth,pointDepth]

theorem separate (s : Order.closed n (RawSeparate.sepF P) ∈ Γ) (X y g h : Fin n) :
    Pf Γ (separated X y g h) 10 := by
  have law : Order.closed n (Atoms.Equation.closeFive (separated 0 1 2 3)) ∈ Γ := s
  exact applyFive (k:=cap) (p:=separated 0 1 2 3) law (by rw [price,sepDepth]; exact of_decide_eq_true rfl)
    (Fin.cases X (Fin.cases y (Fin.cases g (Fin.cases h (Fin.cases X Fin.elim0)))))

def first (y g h : Fin n) : HF.Formula n :=
  .all (.imp (empty 0) (test y.succ g.succ h.succ 0))
def advance (y g h : Fin n) : HF.Formula n :=
  .all (.all (.imp (successor 1 0) (.imp (test y.succ.succ g.succ.succ h.succ.succ 1)
    (test y.succ.succ g.succ.succ h.succ.succ 0))))

structure Chain (Γ : List (HF.Formula n)) (X y g h D : Fin n) (d : Nat) : Prop where
  law : Pf Γ (subsetLaw X y g h D) 0
  base : Pf Γ (first y g h) d
  step : Pf Γ (advance y g h) d
  domain : Pf Γ (induct X) 0

theorem Chain.next (s : Chain Γ X y g h D d) (p : HF.Formula (n+1)) :
    Chain (p :: Γ.map (rename Fin.succ)) X.succ y.succ g.succ h.succ D.succ d :=
  ⟨AddSeed.raise p s.law,AddSeed.raise p s.base,AddSeed.raise p s.step,AddSeed.raise p s.domain⟩

theorem Chain.atPoint (s : Chain Γ X y g h D d) (i : Fin n) :
    Pf Γ (point X y g h D i) 2 :=
  (s.law.allE i).enlarge (by rw [price,depth,pointDepth]; exact of_decide_eq_true rfl) le_rfl

theorem Chain.write (s : Chain Γ X y g h D d) (a : Pf Γ (.mem i X) 24)
    (b : Pf Γ (test y g h i) (d+80)) : Pf Γ (.mem i D) (d+105) := by
  have t := a.andI b (by rw [price,depth_and,testDepth]; exact of_decide_eq_true rfl)
  exact pad (ap ((s.atPoint i).right (by simp only [price,depth_and,depth,partDepth]; exact of_decide_eq_true rfl)) t) (by omega)

theorem Chain.read (s : Chain Γ X y g h D d) (a : Pf Γ (.mem i D) 0) :
    Pf Γ (part X y g h i) 27 :=
  ap ((s.atPoint i).left (by simp only [price,depth_and,depth,partDepth]; exact of_decide_eq_true rfl)) a

def zeroMem (X i : Fin n) := andF (empty i) (.mem i X)
def stepMem (X i j : Fin n) := andF (successor i j) (.mem j X)
def existsNext (X i : Fin n) := ex (stepMem X.succ i.succ 0)
def closed (X : Fin n) : HF.Formula n := .all (.imp (.mem 0 X.succ) (existsNext X.succ 0))

theorem Chain.zero (s : Chain Γ X y g h D d) (a : Pf Γ (zeroMem X i) 0) :
    Pf Γ (ex (zeroMem D.succ 0)) (d+141) := by
  have e := a.left (of_decide_eq_true rfl)
  have b : Pf Γ ((empty i).imp (test y g h i)) (d+2) :=
    (s.base.allE i).enlarge (by simp only [price,depth,testDepth]; exact of_decide_eq_true rfl) le_rfl
  have v := s.write (a.right (of_decide_eq_true rfl)) (pad (ap b e) (by omega))
  exact pad (Deriv.exI (p:=zeroMem D.succ 0) i
    (e.andI v (of_decide_eq_true rfl)) (of_decide_eq_true rfl)) (by omega)

theorem Chain.succ (s : Chain Γ X y g h D d) (m : Pf Γ (.mem i D) 0)
    (a : Pf Γ (stepMem X i j) 0) : Pf Γ (existsNext D i) (d+141) := by
  have t := a.left (of_decide_eq_true rfl)
  have u := (s.read m).right (by rw [price,depth_and,testDepth]; exact of_decide_eq_true rfl)
  have b : Pf Γ ((successor i j).imp ((test y g h i).imp (test y g h j))) (d+4) :=
    ((s.step.allE i).allE j).enlarge
      (by simp only [price,depth,depth_rename,testDepth]; exact of_decide_eq_true rfl) le_rfl
  have v := s.write (a.right (of_decide_eq_true rfl)) (pad (ap (ap b t) u) (by omega))
  exact pad (Deriv.exI (p:=stepMem D.succ i.succ 0) j
    (t.andI v (of_decide_eq_true rfl)) (of_decide_eq_true rfl)) (by omega)

def starts (X : Fin n) := ex (zeroMem X.succ 0)

theorem Chain.begins (s : Chain Γ X y g h D d) : Pf Γ (starts D) (d+189) := by
  let b := zeroMem X.succ 0
  have x : Pf Γ (starts X) 24 := s.domain.left (of_decide_eq_true rfl)
  have a : Pf (b :: Γ.map (rename Fin.succ)) b 0 := get List.mem_cons_self
  have q := (s.next b).zero (i:=0) a
  exact pad (Deriv.exE (p:=b) (q:=starts D) x q
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by omega)

theorem Chain.advanceAt (s : Chain Γ X y g h D d) (m : Pf Γ (.mem i D) 0) :
    Pf Γ (existsNext D i) (d+189) := by
  have x : Pf Γ (closed X) 24 := s.domain.right (of_decide_eq_true rfl)
  have z : Pf Γ ((HF.Formula.mem i X).imp (existsNext X i)) 26 :=
    (x.allE i).enlarge (of_decide_eq_true rfl) le_rfl
  have t := ap z ((s.read m).left (by rw [price,depth_and,testDepth]; exact of_decide_eq_true rfl))
  let b := stepMem X.succ i.succ 0
  have a : Pf (b :: Γ.map (rename Fin.succ)) b 0 := get List.mem_cons_self
  have q := (s.next b).succ (j:=0) (AddSeed.raise b m) a
  exact pad (Deriv.exE (p:=b) (q:=existsNext D i) t q
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by omega)

theorem Chain.inductiveProof (s : Chain Γ X y g h D d) : Pf Γ (induct D) (d+219) := by
  let m := HF.Formula.mem 0 D.succ
  have t := (s.next m).advanceAt (i:=0) (get List.mem_cons_self)
  have b : Pf Γ (closed D) (d+195) :=
    t.impI.allI.enlarge (of_decide_eq_true rfl) (by omega)
  exact pad (s.begins.andI b (of_decide_eq_true rfl)) (by omega)

theorem Chain.result (s : Chain Γ X y g h D d) (num : Pf Γ (number y) d) :
    Pf Γ (test y g h y) (d+245) := by
  have r : Pf Γ ((induct D).imp (.mem y D)) (d+2) :=
    (num.allE D).enlarge (of_decide_eq_true rfl) le_rfl
  have hit := ap r s.inductiveProof
  have m := ap ((s.atPoint y).left (by simp only [price,depth_and,depth,partDepth]; exact of_decide_eq_true rfl)) hit
  exact pad (m.right (by rw [price,depth_and,testDepth]; exact of_decide_eq_true rfl)) (by omega)

/-- Use the same separation law for two unrelated graphs. -/
theorem agreement (seed : Order.closed n NumberSetup.seed ∈ Γ)
    (sep : Order.closed n (RawSeparate.sepF P) ∈ Γ)
    (num : Pf Γ (number y) d) (base : Pf Γ (first y g h) d)
    (step : Pf Γ (advance y g h) d) : Pf Γ (test y g h y) (d+341) := by
  let a := induct (0 : Fin (n+1))
  let b := subsetLaw 1 y.succ.succ g.succ.succ h.succ.succ 0
  let Δ := a :: Γ.map (rename Fin.succ)
  let Θ := b :: Δ.map (rename Fin.succ)
  have x : Pf Δ a 0 := get List.mem_cons_self
  have v : Order.closed (n+1) (RawSeparate.sepF P) ∈ Δ :=
    .tail _ (List.mem_map_of_mem (f:=rename Fin.succ) sep)
  have r := separate v 0 y.succ g.succ h.succ
  have s : Chain Θ 1 y.succ.succ g.succ.succ h.succ.succ 0 d :=
    ⟨get List.mem_cons_self,AddSeed.raise b (AddSeed.raise a base),
      AddSeed.raise b (AddSeed.raise a step),AddSeed.raise b x⟩
  have z := s.result (AddSeed.raise b (AddSeed.raise a num))
  have t := Deriv.exE (p:=b) (q:=test y.succ g.succ h.succ y.succ) r z
    (by change price (separated 0 y.succ g.succ h.succ) + 64 ≤ K; rw [price,sepDepth]; exact of_decide_eq_true rfl)
    (by rw [price,testDepth]; exact of_decide_eq_true rfl)
  have start' : Pf Γ (ex a) 0 := get seed
  exact pad (Deriv.exE (p:=a) (q:=test y g h y) start' t
    (of_decide_eq_true rfl) (by rw [price,testDepth]; exact of_decide_eq_true rfl)) (by omega)

theorem compareOutputs (seed : Order.closed n NumberSetup.seed ∈ Γ)
    (sep : Order.closed n (RawSeparate.sepF P) ∈ Γ)
    (num : Pf Γ (number y) d) (base : Pf Γ (first y g h) d)
    (step : Pf Γ (advance y g h) d) (l : Pf Γ (entry g y u) d)
    (r : Pf Γ (entry h y v) d) : Pf Γ (.eq u v) (d+348) := by
  have t := agreement seed sep num base step
  have m : Pf (.mem (0 : Fin (n+1)) y.succ :: Γ.map (rename Fin.succ)) (.mem 0 y.succ) 0 :=
    get List.mem_cons_self
  have self : Pf Γ (inside y y) 6 :=
    m.impI.allI.enlarge (of_decide_eq_true rfl) le_rfl
  have both := ap t self
  have p : Pf Γ ((entry g y u).imp ((entry h y v).imp (.eq u v))) (d+346) :=
    ((both.allE u).allE v).enlarge
      (by simp only [price,depth_rename,depth,entryDepth]; exact of_decide_eq_true rfl) (by omega)
  exact pad (ap (ap p l) r) (by omega)

end Q5Bounds.Frontend.SetProof.Iteration
end
