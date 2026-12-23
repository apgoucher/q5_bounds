import Q5Bounds.Q5.Lower.Frontend.CodeForceMP
import Q5Bounds.Q5.Lower.Frontend.CodeSafeRow

noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.Line.Ground
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Source.Forcing Source.Forcing.Arithmetic.Test
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename)

open private book_depth from Q5Bounds.Q5.Lower.Frontend.CodeLineDepth

variable {r n j : Nat}

def beforeF (φ : HF.Formula (r+1)) : HF.Formula (r+1) :=
  .all (.imp (.mem 0 1) (rename (Fin.cases 0 (fun i => i.succ.succ)) φ))

def progressiveF (φ : HF.Formula (r+1)) : HF.Formula r :=
  .all (.imp (beforeF φ) φ)

def inductionF (φ : HF.Formula (r+1)) : HF.Formula r :=
  .imp (progressiveF φ) (.all φ)

open private rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

theorem rename_induction (φ : HF.Formula (r+1)) (ρ : Fin r → Fin n) :
    rename ρ (inductionF φ) = inductionF (rename (Fin.cases 0 (Fin.succ ∘ ρ)) φ) := by
  simp only [inductionF, progressiveF, beforeF, rename, rename_comp]
  congr 6
  exact funext (Fin.cases rfl fun _ => rfl)

/-- The new arguments are assignment, formula and current line. The
remaining five arguments stay fixed throughout the induction. -/
def rotate : Fin 8 → Fin 8 :=
  Fin.cases 2 (Fin.cases 3 (Fin.cases 4 (Fin.cases 5
    (Fin.cases 6 (Fin.cases 7 (Fin.cases 1 (fun _ => 0)))))))

def lineF (B : HF.Formula 1) : HF.Formula 8 :=
  rename rotate (.imp (premise B) response)

def invariantF (B : HF.Formula 1) : HF.Formula 6 := .all (.all (lineF B))

theorem depth_line {B : HF.Formula 1} {b : Nat} (h : depth B ≤ b) :
    depth (lineF B) ≤ b+970 := by
  have r : depth replay.line ≤ 800 := replayDepth
  have a : depth satF ≤ 800 := satDepth
  have u := book_depth
  rw [lineF,depth_rename,depth]
  simp only [response,premise,depth_and,depth_rename]
  omega

theorem depth_induction (φ : HF.Formula (r+1)) :
    depth (inductionF φ) = depth φ + 5 := by
  simp only [inductionF,progressiveF,beforeF,depth,depth_rename]
  omega

theorem translateRename (φ : HF.Formula r) (f : Fin r → Fin j)
    (p c d b : Fin n) (σ : Fin j → Fin n) :
    Restricted.translate atomic (rename f φ) p c d b σ =
      Restricted.translate atomic φ p c d b (σ ∘ f) := by
  induction φ generalizing n j with
  | bot => rfl
  | eq | mem => rfl
  | imp φ ψ ih jh =>
    rw [rename,Restricted.translate,Restricted.translate,ih,jh]
    rfl
  | all φ ih =>
    rw [rename,Restricted.translate,Restricted.translate,ih]
    congr 2
    apply congrArg (Restricted.translate atomic φ p.succ c.succ d.succ b.succ)
    exact funext (Fin.cases rfl fun _ => rfl)

def onNames (f : Fin r → Fin j) : Fin (r+4) → Fin (j+4) :=
  Fin.cases 0 (Fin.cases 1 (Fin.cases 2 (Fin.cases 3 (Restricted.slots ∘ f))))

theorem renamedTest (φ : HF.Formula r) (f : Fin r → Fin j) :
    Restricted.test atomic (rename f φ) = rename (onNames f) (Restricted.test atomic φ) := by
  rw [Restricted.test,Restricted.test,translateRename,renameTranslate]
  rfl

end Q5Bounds.Frontend.CodeInduction.Line.Ground
end
