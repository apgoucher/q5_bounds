import Q5Bounds.Q5.Lower.Frontend.CodeDecidePack
import Q5Bounds.Q5.Lower.Frontend.CodeFoundationWitness

/-! # Reading the check attached to an active child of the family -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Atoms.EqLogic (memAt eqAt carryActive carryEq)
open Force

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p x t y a U z q : Fin n} {f : Fin n → Fin m}

open private Line.rename_number from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

/-- No forced formula is involved in a label. -/
def label (w : Site n) (y : Fin n) :=
  ex (andF (number 0) (andF (checkAt y.succ 0) (named (w.map Fin.succ) y.succ)))

def Decoder (Γ : List (HF.Formula n)) (w : Site n) (U : Fin n) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ t y, Pf Δ (valid (w.map f) t) 512 → Pf Δ (Atoms.EqLogic.active (w.map f) t y (f U)) 512 →
    Pf Δ (label (w.map f) y) (2^246)

theorem Decoder.map (r : Decoder Γ w U) (i : Force.extend f Γ Δ) :
    Decoder Δ (w.map f) (f U) :=
  fun j => r (comp i j)

theorem deny (i : Force.extend f Γ Δ) (h : Pf Γ (N (decision w p x)) d) :
    Pf Δ (N (decision (w.map f) (f p) (f x))) d := by
  have a := carry i h
  rw [N,rename,renameDecision] at a
  exact a

private theorem small (w : Site n) (y : Fin n) : depth (label w y) ≤ 1100 := by
  have d : depth (number (0 : Fin (n+1))) ≤ 1000 := by
    have s := depth_rename (fun _ : Fin 1 => (0 : Fin (n+1))) (number 0)
    rw [Line.rename_number] at s
    exact s.le.trans (by decide +kernel)
  have l : depth (checkAt y.succ 0) ≤ 430 := (depth_rename _ _).le.trans GraphKit.Checks.small
  rw [label,depth_ex,depth_and,depth_and,named,depth]
  omega

theorem read (v : Pf Γ (valid w t) 512) (l : Pf Γ (edge w t p) 512)
    (h : Pf Γ (label w y) (2^246)) (eq : Pf Γ (eqAt w t x y) 512)
    (no : Pf Γ (N (decision w p x)) 512) :
    Pf Γ .bot (2^246+48) := by
  let c := andF (checkAt y.succ 0) (named (w.map Fin.succ) y.succ)
  let b := andF (number 0) c
  have room : price (label w y)+64 ≤ K := by
    have := small w y
    unfold K price
    omega
  have cap : price b ≤ K ∧ price c ≤ K := by
    simp only [label,b,c,price,depth_ex,depth_and] at room ⊢
    omega
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=b)
  have a : Pf (b :: Γ.map (rename Fin.succ)) b 0 := get List.mem_cons_self
  have g := a.right cap.1
  have sel := pack (carryValid i v) (carryEdge i l) (pad (a.left cap.1) (by decide))
    (pad (g.left cap.2) (by decide)) (pad (g.right cap.2) (by decide)) (carryEq i eq)
  exact pad (h.exE (q:=.bot) (ap (deny i no) sel) room (by change 24+64 ≤ K; decide)) (by decide)

theorem fromMember (L : Laws Γ w) (r : Decoder Γ w U) (v : Pf Γ (valid w p) 512)
    (h : Pf Γ (memAt w p x U) (2^247+16)) : Pf Γ (decision w p x) (2^247+200) := by
  have i := addContext Γ (N (decision w p x))
  have no : Pf (N (decision w p x) :: Γ) (N (decision w p x)) 512 := get List.mem_cons_self
  have s := self L (pad v (by decide))
  have bad := Foundation.witness (k:=2^246+48) (Foundation.carryMem i h)
    (pad (carryValid i v) (by decide)) (carryEdge i s) (by
      intro m Δ f j t y vt tp act eq
      exact read vt tp (r (comp i j) t y vt act) eq (deny j no))
  apply bad.impI.classical.enlarge _ (by decide)
  have := decisionDepth w p x
  simp only [price,depth,K]
  omega

end Q5Bounds.Frontend.SetProof.Decide
end
