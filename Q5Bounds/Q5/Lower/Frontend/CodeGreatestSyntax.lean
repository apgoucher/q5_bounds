import Q5Bounds.Q5.Lower.Frontend.CodeComposeLogic
import Q5Bounds.Q5.Lower.Frontend.CodePathSeparate

/-! # Monotone operators on subsets of a set of codes

The first two slots of P are z and G. All further slots are parameters.
The bound M for the code z is independent of those parameters.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad carry)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (iffF)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m k d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {P : HF.Formula (k+2)} {σ : Fin k → Fin n} {M G H J D x : Fin n}
    {f : Fin n → Fin m}

abbrev lift (σ : Fin k → Fin n) := Fin.succ ∘ σ

def step (P : HF.Formula (k+2)) (σ : Fin k → Fin n) (M G x : Fin n) :=
  andF (.mem x M) (rename (Fin.cases x (Fin.cases G σ)) P)

def sub (G H : Fin n) : HF.Formula n :=
  .all ((HF.Formula.mem 0 G.succ).imp (.mem 0 H.succ))

def post (P : HF.Formula (k+2)) (σ : Fin k → Fin n) (M G : Fin n) :=
  HF.Formula.all ((HF.Formula.mem 0 G.succ).imp (step P (lift σ) M.succ G.succ 0))

def defines (P : HF.Formula (k+2)) (σ : Fin k → Fin n) (M G D : Fin n) :=
  HF.Formula.all (iffF (.mem 0 D.succ) (step P (lift σ) M.succ G.succ 0))

def largest (P : HF.Formula (k+2)) (σ : Fin k → Fin n) (M J : Fin n) :=
  HF.Formula.all ((post P (lift σ) M.succ 0).imp (sub 0 J.succ))

def promote (P : HF.Formula (k+2)) (σ : Fin k → Fin n) (M G H : Fin n) :=
  HF.Formula.all ((step P (lift σ) M.succ G.succ 0).imp
    (step P (lift σ) M.succ H.succ 0))

def monotone (P : HF.Formula (k+2)) (σ : Fin k → Fin n) (M : Fin n) :=
  HF.Formula.all (.all ((sub 1 0).imp
    (promote P (lift (lift σ)) M.succ.succ 1 0)))

def somePost (P : HF.Formula (k+2)) (σ : Fin k → Fin n) (M x : Fin n) :=
  ex (andF (post P (lift σ) M.succ 0) (.mem x.succ 0))

def envelope (P : HF.Formula (k+2)) : HF.Formula (k+2) :=
  somePost P (fun i => i.succ.succ) 1 0

def packet (P : HF.Formula (k+2)) (σ : Fin k → Fin n) (M J : Fin n) :=
  andF (defines P σ M J J) (largest P σ M J)

def existsGreatest (P : HF.Formula (k+2)) (σ : Fin k → Fin n) (M : Fin n) :=
  ex (packet P (lift σ) M.succ 0)

theorem renStep (f : Fin n → Fin m) :
    rename f (step P σ M G x) = step P (f ∘ σ) (f M) (f G) (f x) := by
  rw [step,step,Line.rename_and,Line.rename_comp]
  have e : f ∘ Fin.cases x (Fin.cases G σ) =
      Fin.cases (f x) (Fin.cases (f G) (f ∘ σ)) :=
    funext (Fin.cases rfl (Fin.cases rfl fun _ => rfl))
  rw [e]; rfl

theorem renSub (f : Fin n → Fin m) :
    rename f (sub G H) =
      sub (f G) (f H) := by
  simp only [sub,rename]
  rfl

theorem renPost (f : Fin n → Fin m) :
    rename f (post P σ M G) =
      post P (f ∘ σ) (f M) (f G) := by
  simp only [post,rename,renStep]
  rfl

theorem renDefines (f : Fin n → Fin m) :
    rename f (defines P σ M G H) =
      defines P (f ∘ σ) (f M) (f G) (f H) := by
  simp only [defines,rename,iffF,Line.rename_and,renStep]
  rfl

theorem renLargest (f : Fin n → Fin m) :
    rename f (largest P σ M G) =
      largest P (f ∘ σ) (f M) (f G) := by
  simp only [largest,rename,renPost,renSub]
  rfl

theorem renPromote (f : Fin n → Fin m) :
    rename f (promote P σ M G H) =
      promote P (f ∘ σ) (f M) (f G) (f H) := by
  simp only [promote,rename,renStep]
  rfl

theorem renMonotone (f : Fin n → Fin m) :
    rename f (monotone P σ M) =
      monotone P (f ∘ σ) (f M) := by
  simp only [monotone,rename,renSub,renPromote]
  rfl

theorem renSome (f : Fin n → Fin m) :
    rename f (somePost P σ M x) =
      somePost P (f ∘ σ) (f M) (f x) := by
  simp only [somePost,rename,Line.rename_ex,Line.rename_and,renPost]
  rfl

theorem renPacket (f : Fin n → Fin m) :
    rename f (packet P σ M G) =
      packet P (f ∘ σ) (f M) (f G) := by
  simp only [packet,Line.rename_and,renDefines,renLargest]

theorem stepEnvelope :
    step (envelope P) σ M M x = andF (.mem x M) (somePost P σ M x) := by
  rw [step,envelope,renSome]; rfl

theorem depStep (P : HF.Formula (k+2)) (σ : Fin k → Fin n) (M G x : Fin n) :
    depth (step P σ M G x) = depth P + 3 := by
  rw [step,depth_and,depth_rename,depth]; omega

theorem depPost (P : HF.Formula (k+2)) (σ : Fin k → Fin n) (M G : Fin n) :
    depth (post P σ M G) = depth P + 5 := by
  simp only [post,depth,depStep]; omega

theorem depDefines (P : HF.Formula (k+2)) (σ : Fin k → Fin n) (M G D : Fin n) :
    depth (defines P σ M G D) = depth P + 8 := by
  simp only [defines,iffF,depth_and,depth,depStep]; omega

theorem depEnvelope (P : HF.Formula (k+2)) : depth (envelope P) = depth P + 10 := by
  simp only [envelope,somePost,depth_ex,depth_and,depPost,depth]; omega

theorem depMono (P : HF.Formula (k+2)) (σ : Fin k → Fin n) (M : Fin n) :
    depth (monotone P σ M) = depth P + 8 := by
  simp only [monotone,promote,sub,depth,depStep]; omega

theorem depLargest (P : HF.Formula (k+2)) (σ : Fin k → Fin n) (M J : Fin n) :
    depth (largest P σ M J) = depth P + 7 := by
  simp only [largest,sub,depth,depPost]; omega

theorem depPacket (P : HF.Formula (k+2)) (σ : Fin k → Fin n) (M J : Fin n) :
    depth (packet P σ M J) = depth P + 10 := by
  simp only [packet,depth_and,depDefines,depLargest]; omega

end Q5Bounds.Frontend.SetProof.Greatest
end
