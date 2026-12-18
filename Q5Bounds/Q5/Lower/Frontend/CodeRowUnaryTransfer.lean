import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryChild
import Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachCancel

/-! # Supplying the change of assignment for unary inferences

The sequent used to establish truth can take truth of the premise at
every live assignment as a hypothesis. To see this, suppose that no live
assignment witnesses the implication requested by the decoder. A live
assignment falsifying the premise would already be such a witness. Thus
the sequent supplies truth of the conclusion, and the original assignment
witnesses the implication. All this reasoning is in the object language.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Strong (Pf ap get extra pad carry raise room fit bind)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number Line.rename_pair
  Line.rename_num from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open DecoderArithmetic (components unpair Closed)
open Prepared (telescope shiftSlots)
open Definable (pairAt reach head follows)
open Recognize (site shape child oneChild)
open Children (answer)
open MP (numMap)
open MP.Witness (link fork into parts pairMap headAt)
open MP.Witness.Reach (Base Pull)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {p q : HF.Formula n} {a b c i j x y z t h k v l r : Fin n}
  {ρ : Fin 17 → Fin n} {tag : Fin 17}

def atAll (ρ : Fin 17 → Fin n) (b : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 (ρ 8).succ) (answer ((Fin.succ ∘ ρ) ∘ site) b.succ 0))

def conclusion (ρ : Fin 17 → Fin n) := answer (ρ ∘ site) (ρ 10) (ρ 9)

theorem atAllSize (ρ : Fin 17 → Fin n) (b : Fin n) : depth (atAll ρ b) ≤ 950 := by
  have t := Children.answerDepth ((Fin.succ ∘ ρ) ∘ site) b.succ 0
  simp only [atAll,depth]
  omega

theorem assignmentSize (ρ : Fin 17 → Fin n) (b : Fin n) : depth (assignment ρ b) ≤ 1000 := by
  rw [assignment,depth_ex]
  have t := transferSize (Fin.succ ∘ ρ) b.succ 0
  omega

private theorem vacuous (x : Pf Γ (.imp p .bot) 0) (hp : depth p ≤ 800)
    (hq : depth q ≤ 800) : Pf Γ (.imp p q) 13 := by
  have a := ap (extra p x) (get (d:=0) List.mem_cons_self)
  apply (extra (q.imp .bot) a).impI.classical.impI.enlarge _ le_rfl
  simp only [price,depth,Strong.K]
  omega

theorem allOnDenial (ρ : Fin 17 → Fin n) (b : Fin n) :
    Pf ((assignment ρ b).imp .bot :: Γ) (atAll ρ b) 66 := by
  let S := (assignment ρ b).imp .bot
  let D := (S :: Γ).map (rename Fin.succ)
  let L := HF.Formula.mem (0 : Fin (n+1)) (ρ 8).succ
  let P := answer ((Fin.succ ∘ ρ) ∘ site) b.succ 0
  let X := P.imp .bot
  have r : depth P ≤ 800 := Children.answerDepth ..
  have neg : Pf D (rename Fin.succ S) 0 := get (List.mem_map_of_mem List.mem_cons_self)
  have x : Pf (X :: L :: D) X 0 := get List.mem_cons_self
  have t : Pf (X :: L :: D) L 0 := get (.tail _ List.mem_cons_self)
  have s := fit ((transferSize (Fin.succ ∘ ρ) b.succ 0).trans (by decide))
  have a : Pf (X :: L :: D) (transfer (Fin.succ ∘ ρ) b.succ 0) 37 :=
    t.andI (vacuous x r (Children.answerDepth ..)) s
  have z : Pf (X :: L :: D) (rename Fin.succ (assignment ρ b)) 49 :=
    a.exFresh (fit ((assignmentSize ρ b).trans (by decide)))
  have no : Pf (X :: L :: D) .bot 50 := ap (extra X (extra L neg)) z
  have h : Pf (L :: D) P 60 := by
    apply no.impI.classical.enlarge _ le_rfl
    simp only [X,price,depth,Strong.K]
    omega
  apply h.impI.allI.enlarge _ le_rfl
  simp only [L,price,depth,Strong.K]
  omega

theorem chooseOriginal (h : Pf Γ (conclusion ρ) d) (live : Pf Γ (.mem (ρ 9) (ρ 8)) 96)
    (b : Fin n) : Pf Γ (assignment ρ b) (max 96 (d+2)+36) := by
  let P := answer (ρ ∘ site) b (ρ 9)
  have s := Children.answerDepth (ρ ∘ site) b (ρ 9)
  have r := Children.answerDepth (ρ ∘ site) (ρ 10) (ρ 9)
  have a : Pf Γ (P.imp (conclusion ρ)) (d+2) := by
    apply (extra P h).impI.enlarge _ le_rfl
    simp only [P,conclusion,price,depth,Strong.K]
    omega
  have u := live.andI a (fit ((transferSize ρ b (ρ 9)).trans (by decide)))
  refine Deriv.exI (p:=transfer (Fin.succ ∘ ρ) b.succ 0) (ρ 9) ?_
    (fit ((assignmentSize ρ b).trans (by decide)))
  simp only [transfer,Line.rename_and,rename,renameAnswer]
  exact u

def FromAll (Γ : List (HF.Formula n)) (ρ : Fin 17 → Fin n) (b : Fin n) :=
  Pf (atAll ρ b :: Γ) (conclusion ρ) (2^243)

theorem FromAll.select (a : FromAll Γ ρ b) (live : Pf Γ (.mem (ρ 9) (ρ 8)) 96) :
    Pf Γ (assignment ρ b) (2^244) := by
  let S := (assignment ρ b).imp .bot
  have f : Pf Γ ((atAll ρ b).imp (conclusion ρ)) (2^243+2) := by
    apply a.impI.enlarge _ le_rfl
    have r := Children.answerDepth (ρ ∘ site) (ρ 10) (ρ 9)
    have s := atAllSize ρ b
    simp only [price,depth,conclusion,Strong.K]
    omega
  have k := ap (extra S f) (allOnDenial ρ b)
  have x := chooseOriginal k (extra S live) b
  have bot := ap (get (d:=0) (p:=S) List.mem_cons_self) x
  apply bot.impI.classical.enlarge _ (by decide)
  have t := assignmentSize ρ b
  simp only [price,S,depth,Strong.K]
  omega

theorem openLive (h : Pf Γ (.mem (ρ 9) (ρ 8)) 96) (y : Fin n) :
    Pf (opened Γ y) (.mem (shifted ρ 9) (shifted ρ 8)) 96 :=
  carry (Force.comp (into Γ y) (into (fork Γ y) 1)) h

end Q5Bounds.Frontend.SetProof.Row.Unary
end
