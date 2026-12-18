import Q5Bounds.Q5.Lower.Frontend.CodeRowReportProbe
import Q5Bounds.Q5.Lower.Frontend.CodeStrongBase

/-! # Introducing the bounded tests inside a decoder report

Carry the register assignment and the syntax of the search limit alongside
the slots. A binder installs the new witness in both representations.
The depth bound on the final search suffices for all its subformulas.
-/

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

def Fits (Γ : List (HF.Formula n)) (a : HF.Formula n) (d : Nat) :=
  depth a ≤ 2^245 → Pf Γ a d

theorem done (h : Pf Γ a d) : Fits Γ a d := fun _ => h

theorem Fits.pad (h : Fits Γ a d) (l : d ≤ e) : Fits Γ a e := fun i => Strong.pad (h i) l

private theorem room (i : depth a ≤ 2^245) : price a ≤ K := by
  unfold price K; omega

theorem Fits.and (h : Fits Γ a d) (t : Fits Γ b e) :
    Fits Γ (andF a b) (max d e+24) := by
  intro i
  have k := room i
  rw [depth_and] at i
  exact (h (by omega)).andI (t (by omega)) k

theorem Fits.some {a : HF.Formula (n+1)} (x : Fin n)
    (h : Fits Γ (rename (atSlot x) a) d) : Fits Γ (ex a) (d+12) := by
  intro i
  refine Deriv.exI x (h ?_) (room i)
  rw [depth_ex] at i
  rw [depth_rename]; omega

theorem Fits.imp (h : Fits (a :: Γ) b d) : Fits Γ (.imp a b) (d+2) := by
  intro i
  exact (h (by rw [depth] at i; omega)).impI.enlarge (max_le le_rfl (room i)) le_rfl

theorem Fits.all {a : HF.Formula (n+1)} (h : Fits (Γ.map (rename Fin.succ)) a d) :
    Fits Γ (.all a) (d+4) := by
  intro i
  exact (h (by rw [depth] at i; omega)).allI.enlarge (max_le le_rfl (room i)) le_rfl

theorem Fits.left (b : HF.Formula n) (h : Fits Γ a d) : Fits Γ (orF a b) (d+13) := by
  let u := a.imp .bot
  intro i
  have c := room i
  change depth (.imp (.imp a .bot) b) ≤ _ at i
  simp only [depth] at i
  have v : Pf (u :: Γ) u 0 := get List.mem_cons_self
  have t := extra (b.imp .bot) (ap v (extra u (h (by omega))))
  apply t.impI.classical.impI.enlarge _ (by omega)
  simp only [u,price,depth,Strong.K]; omega

theorem Fits.right (a : HF.Formula n) (h : Fits Γ b d) : Fits Γ (orF a b) (d+2) := by
  intro i
  have t := room i
  change depth (.imp (.imp a .bot) b) ≤ _ at i
  rw [depth] at i
  exact (extra _ (h (by omega))).impI.enlarge (max_le le_rfl t) le_rfl

structure Stage (B : SortContext sig) (m : Nat) where
  slots : Slots B [] m
  lim : Arg B
  reg : Nat → Arg B

namespace Stage

def push (u : Stage B m) (j : Nat) : Stage (N::B) (m+1) :=
  ⟨u.slots.bind, shift u.lim, assign u.reg j⟩

def view (u : Stage B m) (f : Fin m → Fin n) (p : P) :=
  rename f (compiled u.slots u.lim u.reg p)

def below (u : Stage B m) (f : Fin m → Fin n) (x : Fin n) :=
  rename (Fin.cases x f) (SetArithmetic.formula ArithmeticPath.canonical u.slots.bind
    (RawEndpoint.lt top (shift u.lim)))

variable {u : Stage B m} {p q : P} {j : Nat}

theorem both (h : Fits Γ (u.view f p) d) (g : Fits Γ (u.view f q) e) :
    Fits Γ (u.view f (.both p q)) (max d e+24) := h.and g

theorem left (q : P) (h : Fits Γ (u.view f p) d) :
    Fits Γ (u.view f (.either p q)) (d+13) := h.left (u.view f q)

theorem right (p : P) (h : Fits Γ (u.view f q) d) :
    Fits Γ (u.view f (.either p q)) (d+2) := h.right (u.view f p)

theorem arrow (h : Fits (u.view f p :: Γ) (u.view f q) d) :
    Fits Γ (u.view f (.imp p q)) (d+2) := h.imp

private theorem extend (f : Fin m → Fin n) (x : Fin n) :
    atSlot x ∘ Fin.cases 0 (Fin.succ ∘ f) = Fin.cases x f :=
  funext (Fin.cases rfl fun _ => rfl)

theorem some (x : Fin n) (nx : Pf Γ (number x) e) (lt : Pf Γ (u.below f x) e)
    (h : Fits Γ ((u.push j).view (Fin.cases x f) p) d) :
    Fits Γ (u.view f (.ex j p)) (max e (max e d + 24) + 36) := by
  let g := SetArithmetic.formula ArithmeticPath.canonical u.slots.bind
    (RawEndpoint.lt top (shift u.lim))
  let t := compiled u.slots.bind (shift u.lim) (assign u.reg j) p
  change Fits Γ (rename f (ex (andF (number 0) (andF g t)))) _
  rw [Line.rename_ex]
  apply Fits.some (d:=max e (max e d+24)+24) x
  rw [Line.rename_comp,extend,Line.rename_and,Line.rename_number,Line.rename_and]
  exact (done nx).and ((done lt).and h)

theorem every
    (h : Fits (u.below (Fin.succ ∘ f) 0 :: number 0 :: Γ.map (rename Fin.succ))
      ((u.push j).view (Fin.cases 0 (Fin.succ ∘ f)) p) d) :
    Fits Γ (u.view f (.all j p)) (d+8) := by
  let g := SetArithmetic.formula ArithmeticPath.canonical u.slots.bind
    (RawEndpoint.lt top (shift u.lim))
  let t := compiled u.slots.bind (shift u.lim) (assign u.reg j) p
  change Fits Γ (rename f (.all (.imp (number 0) (.imp g t)))) _
  rw [rename,rename,Line.rename_number,rename]
  exact h.imp.imp.all

end Stage
end Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
end
