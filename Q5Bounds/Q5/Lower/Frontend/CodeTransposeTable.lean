import Q5Bounds.Q5.Lower.Frontend.CodeTranspose

/-! # The oriented index table on the upper level

The witnesses for an offset are local to a single coordinate. No
choice of a simultaneous family of graphs occurs in the predicate. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K N get ap pad carry comp)
open SetArithmetic (rename two three)
open Q5Bounds.Frontend.SetProof.Order (extra)
open Order.Compose (Hit iffF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {S τ i j k : Fin n} {A B X : HF.Formula n}

open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open GraphKit.Orders (coordinateF dep_coord)
open Q5Bounds.Choice.SetForcing.Term (hasF rowF)
namespace Table
variable {M b c q t z : Fin n}

def used (q t τ i : Fin n) :=
  ex (ex (orF (hasF q.succ.succ τ.succ.succ i.succ.succ 1 0)
    (hasF t.succ.succ τ.succ.succ i.succ.succ 1 0)))

def under (q t τ x : Fin n) :=
  ex (andF (.mem 0 τ.succ) (andF (used q.succ t.succ τ.succ 0)
    (orF (.mem x.succ 0) (.eq x.succ 0))))

def segment (q t τ β : Fin n) :=
  HF.Formula.all (iffF (.mem 0 β.succ)
    (andF (.mem 0 τ.succ) (under q.succ t.succ τ.succ 0)))

/-- A previous output v contributes its whole successor. -/
def earlier (G i x : Fin n) :=
  ex (ex (andF (.mem 1 i.succ.succ) (andF (entry G.succ.succ 1 0)
    (orF (.mem x.succ.succ 0) (.eq x.succ.succ 0)))))

def value (G β i j : Fin n) :=
  HF.Formula.all (iffF (.mem 0 j.succ)
    (orF (.mem 0 β.succ) (earlier G.succ i.succ 0)))

def initial (G i : Fin n) :=
  HF.Formula.all (.imp (.mem 0 i.succ) (ex (entry G.succ.succ 1 0)))

def admissible (G τ β : Fin n) :=
  HF.Formula.all (.all ((entry G.succ.succ 1 0).imp
    (andF (.mem 1 τ.succ.succ) (andF (.mem 0 τ.succ.succ)
      (andF (initial G.succ.succ 1) (value G.succ.succ β.succ.succ 1 0))))))

def offset (q t τ i j : Fin n) :=
  ex (ex (andF (segment q.succ.succ t.succ.succ τ.succ.succ 1)
    (andF (.mem i.succ.succ 1)
      (andF (admissible 0 τ.succ.succ 1) (entry 0 i.succ.succ j.succ.succ)))))

def arrow (b c q t τ i j : Fin n) :=
  andF (.mem τ b) (andF (N (.mem τ c)) (andF (coordinateF τ) (offset q t τ i j)))

def row (z b c q t τ i j v : Fin n) :=
  andF (VonNeumannArithmetic.ordered i j v)
    (andF (VonNeumannArithmetic.ordered τ v z) (arrow b c q t τ i j))

def test (z b c q t : Fin n) :=
  ex (ex (ex (ex (row (up4 z) (up4 b) (up4 c) (up4 q) (up4 t) 3 2 1 0))))

def predicate : HF.Formula 5 := test 0 1 2 3 4

def defines (S M b c q t : Fin n) : HF.Formula n :=
  .all (iffF (.mem 0 S.succ)
    (andF (.mem 0 M.succ) (test 0 b.succ c.succ q.succ t.succ)))

def law := PathSeparate.sepF predicate

theorem ordDepth (x y z : Fin n) : depth (VonNeumannArithmetic.ordered x y z) = 19 := rfl

theorem depHas (q τ i y a : Fin n) : depth (hasF q τ i y a) = 37 := by
  simp only [hasF,rowF,depth_ex,depth_and,ordDepth,depth]
  rfl
theorem depEntry (G i j : Fin n) : depth (entry G i j) = 24 := rfl

theorem depSegment (q t τ β : Fin n) : depth (segment q t τ β) = 61 := by
  simp only [segment,iffF,under,used,depth_ex,depth_and,Switch.orDepth,depHas,depth]
  rfl

theorem depGraph (G τ β : Fin n) : depth (admissible G τ β) = 53 := by
  simp only [admissible,initial,value,iffF,earlier,depth,depth_and,depth_ex,Switch.orDepth,depEntry]
  rfl

theorem depOffset (q t τ i j : Fin n) :
    depth (offset q t τ i j) ≤ 100 := by
  simp only [offset,depth_and,depth_ex,depSegment,depGraph,depEntry,depth]
  decide

theorem depArrow (b c q t τ i j : Fin n) :
    depth (arrow b c q t τ i j) ≤ 210 := by
  have x := dep_coord τ
  have y := depOffset q t τ i j
  simp only [arrow,depth_and,depth]
  omega

theorem depRow (z b c q t τ i j v : Fin n) :
    depth (row z b c q t τ i j v) ≤ 216 := by
  have x := depArrow b c q t τ i j
  have u : depth (VonNeumannArithmetic.ordered i j v) = 19 := rfl
  have w : depth (VonNeumannArithmetic.ordered τ v z) = 19 := rfl
  simp only [row,depth_and,u,w]
  omega

theorem depTest (z b c q t : Fin n) : depth (test z b c q t) ≤ 228 := by
  have x := depRow (up4 z) (up4 b) (up4 c) (up4 q) (up4 t) 3 2 1 0
  simp only [test,depth_ex]
  omega

theorem small : depth predicate ≤ 1000 := (depTest 0 (1 : Fin 5) 2 3 4).trans (by decide)

theorem insert {Ω : List (HF.Formula 1)} (h : Background Ω) :
    Background (closedAtInput law :: Ω) :=
  h.consClosed (PathSeparate.sepAtSetup predicate (by decide) small) (by decide) (by decide)

theorem depDefines (S M b c q t : Fin n) :
    depth (defines S M b c q t) ≤ 236 := by
  have u := depTest 0 b.succ c.succ q.succ t.succ
  simp only [defines,iffF,depth_and,depth]
  omega

theorem renUsed (f : Fin n → Fin m) :
    rename f (used q t τ i) = used (f q) (f t) (f τ) (f i) := by
  simp only [used,Line.rename_ex]
  rfl

theorem renSeg (f : Fin n → Fin m) (β : Fin n) :
    rename f (segment q t τ β) = segment (f q) (f t) (f τ) (f β) := by
  simp only [segment,iffF,under,Line.rename_ex,Line.rename_and,rename,renUsed]
  rfl

theorem renAdm (f : Fin n → Fin m) (G β : Fin n) :
    rename f (admissible G τ β) = admissible (f G) (f τ) (f β) := by
  simp only [admissible,Line.rename_and,rename]
  rfl

theorem renOffset (f : Fin n → Fin m) :
    rename f (offset q t τ i j) = offset (f q) (f t) (f τ) (f i) (f j) := by
  simp only [offset,Line.rename_ex,Line.rename_and,renSeg,renAdm]
  rfl

theorem renArrow (f : Fin n → Fin m) :
    rename f (arrow b c q t τ i j) = arrow (f b) (f c) (f q) (f t) (f τ) (f i) (f j) := by
  simp only [arrow,Line.rename_and,coordinateF,Line.rename_comp,renOffset]
  rfl

theorem renRow (f : Fin n → Fin m) (v : Fin n) :
    rename f (row z b c q t τ i j v) =
      row (f z) (f b) (f c) (f q) (f t) (f τ) (f i) (f j) (f v) := by
  simp only [row,Line.rename_and,renArrow]
  rfl

theorem renTest (f : Fin n → Fin m) :
    rename f (test z b c q t) = test (f z) (f b) (f c) (f q) (f t) := by
  simp only [test,Line.rename_ex,renRow]
  rfl

theorem renDefines (f : Fin n → Fin m) :
    rename f (defines S M b c q t) =
      defines (f S) (f M) (f b) (f c) (f q) (f t) := by
  simp only [defines,iffF,Line.rename_and,rename,renTest]
  rfl

theorem schemaAt (M b c q t : Fin n) :
    rename (Fin.cases M (Fin.cases b (three c q t))) (PathSeparate.schema predicate) =
      ex (defines 0 M.succ b.succ c.succ q.succ t.succ) := by
  simp only [PathSeparate.schema,defines,iffF,Line.rename_ex,rename,
    Line.rename_and,Line.rename_comp]
  rw [predicate,renTest]
  rfl

attribute [local irreducible] predicate

theorem construct (h : Order.closed n law ∈ Γ) (M b c q t : Fin n) :
    Pf Γ (ex (defines 0 M.succ b.succ c.succ q.succ t.succ)) 10 := by
  unfold law at h
  have a := PathSeparate.reopen (n:=4) predicate (by decide) small M (Fin.cases b (three c q t)) h
  rw [schemaAt] at a
  exact a

theorem atCode (h : Pf Γ (defines S M b c q t) d) (z : Fin n) :
    Pf Γ (iffF (.mem z S) (andF (.mem z M) (test z b c q t))) (d+2) := by
  have r : price (defines S M b c q t) ≤ K :=
    Order.fits ((depDefines S M b c q t).trans (by decide))
  have x := (h.allE z).enlarge (max_le le_rfl r) le_rfl
  simp only [iffF,Line.rename_and,rename,renTest] at x
  exact x

end Table

end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
