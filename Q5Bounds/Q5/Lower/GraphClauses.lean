import Q5Bounds.Q5.Lower.GraphWitness

namespace Q5Bounds.Q5.Lower.GraphKit
open LaverWA0
open SetArithmetic (rename)
open VonNeumannArithmetic (entry andF ex)

inductive Clause where
  | move {n : Nat} (P : HF.Formula n)
  | reflect {n : Nat} (P : HF.Formula (n+1))

namespace Clause
variable {k n : Nat} {V : Type*}

/- Quantifying a whole tuple leaves the previous k parameters in place.
The fresh variables are addressed by slot, the old ones by keep. -/
private def block {k : Nat} : (n : Nat) → HF.Formula (k+n) → HF.Formula k
  | 0, P => P
  | n+1, P => block n (.all P)

private def keep {k : Nat} : (n : Nat) → Fin k → Fin (k+n)
  | 0 => id
  | n+1 => Fin.succ ∘ keep n

private def slot {k : Nat} : (n : Nat) → Fin n → Fin (k+n)
  | 0 => Fin.elim0
  | n+1 => Fin.cases 0 (Fin.succ ∘ slot n)

private def extend (ρ : Fin k → V) : (n : Nat) → (Fin n → V) → Fin (k+n) → V
  | 0, _ => ρ
  | n+1, x => Fin.cases (x 0) (extend ρ n (x ∘ Fin.succ))

private theorem at_keep (ρ : Fin k → V) (x : Fin n → V) (i : Fin k) :
    extend ρ n x (keep n i) = ρ i := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih (x ∘ Fin.succ)

private theorem at_slot (ρ : Fin k → V) (x : Fin n → V) (i : Fin n) :
    extend ρ n x (slot n i) = x i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih => exact Fin.cases rfl (fun j => ih (x ∘ Fin.succ) j) i

private def each {k : Nat} : {n : Nat} → (Fin n → HF.Formula k) → HF.Formula k
  | 0, _ => .imp .bot .bot
  | _+1, f => andF (f 0) (each (f ∘ Fin.succ))

private def dom (e x : Fin k) : HF.Formula k := ex (entry e.succ x.succ 0)

private def moveLaw (P : HF.Formula n) : HF.Formula 1 :=
  let e := keep (k := 1+n) n (keep (k := 1) n 0)
  let x := keep (k := 1+n) n ∘ slot (k := 1) n
  let y := slot (k := 1+n) n
  let left := rename x P
  let right := rename y P
  block n (block n (.imp (each (fun i => entry e (x i) (y i)))
    (andF (.imp left right) (.imp right left))))

private def reflectLaw (P : HF.Formula (n+1)) : HF.Formula 1 :=
  let e := keep (k := 1) n 0
  let x := slot (k := 1) n
  let body := rename (Fin.cases 0 (Fin.succ ∘ x)) P
  block n (.imp (each (fun i => dom e (x i)))
    (.imp (ex body) (ex (andF (dom e.succ 0) body))))

def law : Clause → HF.Formula 1
  | .move P => moveLaw P
  | .reflect P => reflectLaw P

def laws : List Clause → HF.Formula 1
  | [] => .imp .bot .bot
  | c :: cs => andF (law c) (laws cs)

def test : Clause → Test
  | .move P => ambientTest P
  | .reflect P => failureTest (.imp P .bot)

def tests (cs : List Clause) : List Test := cs.map test

/-- Number of input parameters, excluding the reflected witness. -/
def arity : Clause → Nat
  | @move n _ | @reflect n _ => n

def complexity : Clause → Nat
  | .move P => depth P
  | .reflect P => depth P

theorem test_bound (c : Clause) : c.test.size ≤ 8*c.complexity + 12*c.arity + 60 := by
  cases c with
  | move P =>
    rw [test,complexity,arity]
    have := ambientTest_bound P
    omega
  | reflect P =>
    rw [test,complexity,arity]
    have t := failureTest_bound (.imp P .bot)
    rw [depth,depth] at t
    omega

theorem size_tests {cs : List Clause} {D K : Nat}
    (bound : ∀ c ∈ cs, c.complexity ≤ D ∧ c.arity ≤ K) :
    size (tests cs) ≤ 8*D + 12*K + 60 + 6*cs.length := by
  induction cs with
  | nil => change 24 ≤ _; omega
  | cons c cs ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp bound
    specialize ih b
    rw [show tests (c :: cs) = c.test :: tests cs from rfl,size,List.length_cons]
    have := test_bound c
    omega

private theorem depth_block (P : HF.Formula (k+n)) :
    depth (block (k := k) n P) = depth P + n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [block,ih,depth]; omega

private theorem depth_each {D : Nat} (f : Fin n → HF.Formula k)
    (bound : ∀ i, depth (f i) ≤ D) : depth (each f) ≤ D + 3*n + 1 := by
  induction n with
  | zero => change 1 ≤ _; omega
  | succ n ih =>
    have prev := ih (f ∘ Fin.succ) (fun i => bound i.succ)
    rw [each,depth_and]
    have := bound 0
    omega

private theorem depth_move (P : HF.Formula n) :
    depth (moveLaw P) ≤ depth P + 5*n + 40 := by
  let e := keep (k := 1+n) n (keep (k := 1) n 0)
  let x := keep (k := 1+n) n ∘ slot (k := 1) n
  let y := slot (k := 1+n) n
  have g := depth_each (D := 24) (fun i => entry e (x i) (y i)) (fun _ => le_rfl)
  dsimp only [e,x,y] at g
  simp only [moveLaw,depth_block,depth,depth_and,depth_rename]
  omega

private theorem depth_reflect (P : HF.Formula (n+1)) :
    depth (reflectLaw P) ≤ depth P + 5*n + 40 := by
  have d (e x : Fin (1+n+1)) : depth (dom e x) = 27 := rfl
  have g := depth_each (D := 27) (fun i => dom (keep (k := 1) n 0) (slot (k := 1) n i))
    (fun _ => le_rfl)
  simp only [reflectLaw,depth_block,depth,depth_ex,depth_and,depth_rename,d]
  omega

theorem depth_law (c : Clause) : depth c.law ≤ c.complexity + 5*c.arity + 40 := by
  cases c with
  | move P => exact depth_move P
  | reflect P => exact depth_reflect P

/-- Logical depth of the pure formula before the hereditary interpretation. -/
theorem depth_laws {cs : List Clause} {D K : Nat}
    (bound : ∀ c ∈ cs, c.complexity ≤ D ∧ c.arity ≤ K) :
    depth (laws cs) ≤ D + 5*K + 40 + 3*cs.length := by
  induction cs with
  | nil => change 1 ≤ _; omega
  | cons c cs ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp bound
    specialize ih b
    rw [laws,depth_and,List.length_cons]
    have := depth_law c
    omega

end Clause
end Q5Bounds.Q5.Lower.GraphKit
