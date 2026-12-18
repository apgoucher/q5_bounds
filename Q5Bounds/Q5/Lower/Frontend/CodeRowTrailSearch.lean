import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailLimit

/-! # Apply local row and path witnesses to the actual search predicate. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
open Q5Bounds.Q5.Lower Q5Bounds.Theory
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction
open MatrixEval (P Arg shift)
open MatrixEval.RejectPath
open MatrixEval.Limited (assign top)
open Item1IntrinsicQuantified (N)
open Item1SchemaChallenge (sig)
open SetArithmetic (rename Slots)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number Line.rename_or
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Strong (Pf K get pad ap extra)
variable {n m d e : Nat} {Γ : List (HF.Formula n)}
  {a b : HF.Formula n} {B : SortContext sig} {f : Fin m → Fin n}

open SetArithmetic (three)

variable {x L Z X l D M i h k v r b₀ : Fin n} {p : P}

def path := ((initial.push 2).push 3).push 4
def point := path.push 5
def root := point.push 6

def table (L Z X l D M : Fin n) : Fin 6 → Fin n :=
  Fin.cases M (Fin.cases D (Fin.cases l (three L Z X)))

def mark (L Z X l D M i : Fin n) :=
  point.view (Fin.cases i (table L Z X l D M)) (flag 5)

def turn (p : P) (L Z X l D M i : Fin n) :=
  point.view (Fin.cases i (table L Z X l D M)) (MatrixEval.RejectPath.step p)

def pairTest : P := .eq (.var 1) (MatrixEval.Coding.pair (.var 6) (.var 5))
def treeTest : P := .eq (.var 5)
    (MatrixEval.Coding.pair (.var 6) (MatrixEval.Coding.pair (.var 7) (.var 8)))

def origin (p : P) (L Z X l D M r b : Fin n) :=
  root.view (Fin.cases b (Fin.cases r (table L Z X l D M))) p

theorem start (L Z X : Fin n) : initial.Limit (three L Z X) L :=
  ⟨.here,rfl,rfl⟩

theorem onPath (L Z X l D M : Fin n) : path.Limit (table L Z X l D M) L :=
  (((start L Z X).push l 2).push D 3).push M 4

/-- Supply all three fields of a marked row. The local test and the
child test use the very same ten-slot assignment. -/
theorem fields (sh : Small Γ L h d) (sk : Small Γ L k d) (sv : Small Γ L v d)
    (pair : Pf Γ (Probe.bad treeTest L Z X l D M i h k v) d)
    (why : Fits Γ (Probe.bad (.either p child) L Z X l D M i h k v) e) :
    Fits Γ (turn p L Z X l D M i) (max d e + 204) := by
  have lim := (onPath L Z X l D M).push i 5
  let u := (point.push 6).push 7
  have t : Fits Γ ((u.push 8).view (Probe.pack v k h i M D l L Z X)
      (.both treeTest (.either p child))) (max d e+24) :=
    Stage.both (u:=u.push 8) (f:=Probe.pack v k h i M D l L Z X)
      (p:=treeTest) (q:=.either p child) (done pair) why
  let w := (.both treeTest (.either p child) : P)
  have a := Stage.pick (j:=8) (p:=w) ((lim.push h 6).push k 7) sv t
  have b := Stage.pick (j:=7) (p:=.ex 8 w) (lim.push h 6) sk a
  exact (Stage.pick (j:=6) (p:=.ex 7 (.ex 8 w)) lim sh b).pad (by omega)

theorem terminal (sh : Small Γ L h d) (sk : Small Γ L k d) (sv : Small Γ L v d)
    (pair : Pf Γ (Probe.bad treeTest L Z X l D M i h k v) d)
    (hit : Pf Γ (Probe.bad p L Z X l D M i h k v) d) :
    Fits Γ (turn p L Z X l D M i) (d + 217) := by
  refine (fields (p:=p) sh sk sv pair (e:=d+13) ?_).pad (by omega)
  exact Stage.left (u:=((point.push 6).push 7).push 8)
    (f:=Probe.pack v k h i M D l L Z X) (p:=p) child (done hit)

theorem descend (p : P) (sh : Small Γ L h d) (sk : Small Γ L k d) (sv : Small Γ L v d)
    (pair : Pf Γ (Probe.bad treeTest L Z X l D M i h k v) d)
    (hit : Pf Γ (Probe.bad child L Z X l D M i h k v) d) :
    Fits Γ (turn p L Z X l D M i) (d + 206) := by
  refine (fields (p:=p) sh sk sv pair (e:=d+2) ?_).pad (by omega)
  exact Stage.right (u:=((point.push 6).push 7).push 8)
    (f:=Probe.pack v k h i M D l L Z X) (q:=child) p (done hit)

def initialTest : P := .ex 5 (.ex 6 (.both pairTest (flag 5)))

private theorem matchAt {p q : P} (sr : Small Γ L r d) (sb : Small Γ L b₀ d)
    (pair : Pf Γ (origin p L Z X l D M r b₀) d)
    (hit : Pf Γ (origin q L Z X l D M r b₀) d) :
    Fits Γ (path.view (table L Z X l D M) (.ex 5 (.ex 6 (.both p q)))) (d+144) := by
  unfold origin at pair hit
  have lim := onPath L Z X l D M
  have t := Stage.both (u:=root) (f:=Fin.cases b₀ (Fin.cases r (table L Z X l D M)))
    (p:=p) (q:=q) (done pair) (done hit)
  unfold root point at t
  have a := Stage.pick (j:=6) (p:=.both p q) (lim.push r 5) sb t
  have b := Stage.pick (j:=5) (p:=.ex 6 (.both p q)) lim sr a
  exact Fits.pad b (by omega)

theorem matchRoot (sr : Small Γ L r d) (sb : Small Γ L b₀ d)
    (pair : Pf Γ (origin pairTest L Z X l D M r b₀) d)
    (hit : Pf Γ (origin (flag 5) L Z X l D M r b₀) d) :
    Fits Γ (path.view (table L Z X l D M) initialTest) (d+144) :=
  matchAt (p:=pairTest) (q:=flag 5) sr sb pair hit

private theorem bindWitness {U : HF.Formula (m+1)}
    (x : Fin n) (nx : Pf Γ (number x) e)
    (h : Fits Γ (rename (Fin.cases x f) U) d) :
    Fits Γ (rename f (ex (andF (number 0) U))) (max e d+36) := by
  rw [Line.rename_ex]
  apply Fits.some (d:=max e d+24) x
  have k : atSlot x ∘ Fin.cases 0 (Fin.succ ∘ f) = Fin.cases x f :=
    funext (Fin.cases rfl fun _ => rfl)
  rw [Line.rename_comp,k,Line.rename_and,Line.rename_number]
  exact (done nx).and h

theorem search (nz : Pf Γ (number Z) e) (nl : Pf Γ (number L) e)
    (h : Fits Γ (initial.view (three L Z X) p) d) :
    Fits Γ (rename (fun _ => X) (Line.searchF p)) (max d e+72) := by
  unfold Line.searchF
  refine Fits.pad (bindWitness (d:=max e d+36) Z nz ?_) (by omega)
  exact bindWitness (d:=d) L nl h

end Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
end

