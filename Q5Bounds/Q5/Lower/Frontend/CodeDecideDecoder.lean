import Q5Bounds.Q5.Lower.Frontend.CodeDecideChecks

/-! # Decoding a child of the check of the numbers -/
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

open private Line.rename_number Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private small from Q5Bounds.Q5.Lower.Frontend.CodeDecideRead

variable {Ω : List (HF.Formula 1)}

theorem numbersDepth (a : Fin n) : depth (numbers a) ≤ 1010 := by
  have d : depth (number (0 : Fin (n+1))) ≤ 1000 := by
    have l := depth_rename (fun _ : Fin 1 => (0 : Fin (n+1))) (number 0)
    rw [Line.rename_number] at l
    exact l.le.trans (by decide +kernel)
  simp only [numbers,depth,depth_and]
  omega

theorem familyFields (Ω : List (HF.Formula 1)) :
    Pf (scope Ω) (numbers 1) 48 ∧ Pf (scope Ω) (checkAt 0 1) 48 := by
  have b : Pf (scope Ω) checked 0 := get List.mem_cons_self
  have a : price checked ≤ K ∧ price (andF (numbers (1 : Fin 18)) (checkAt 0 1)) ≤ K := by
    have l := familyDepth
    rw [family,Prepared.telescopeDepth] at l
    simp only [checked,price,K,depth_and] at l ⊢
    omega
  have c := b.right a.1
  exact ⟨c.left a.2,c.right a.2⟩

theorem carryNumbers (i : Force.extend f Γ Δ) (h : Pf Γ (numbers a) d) :
    Pf Δ (numbers (f a)) d := by
  have b := carry i h
  simp only [numbers,rename,Line.rename_and,Line.rename_number] at b
  exact b

theorem testNumber (h : Pf Γ (numbers a) 48) (y : Fin n) :
    Pf Γ ((HF.Formula.mem y a).imp (number y)) 74 ∧
    Pf Γ ((number y).imp (.mem y a)) 74 := by
  have r : price (numbers a) ≤ K := by
    have := numbersDepth a
    unfold price K; omega
  have t := (h.allE y).enlarge (max_le le_rfl r) le_rfl
  have c : price (rename (atSlot y) (andF (.imp (.mem 0 a.succ) (number 0))
      (.imp (number 0) (.mem 0 a.succ)))) ≤ K := by
    rw [price,depth_rename]
    rw [price,numbers,depth] at r
    omega
  simp only [Line.rename_and,rename,Line.rename_number] at c t
  exact ⟨t.left c, t.right c⟩

theorem openLabel (l : Live Γ w) (h : Pf Γ (numbers a) 48)
    (a' : Pf Γ (childAt y a) J) : Pf Γ (label w y) H := by
  let pair := andF (HF.Formula.mem 0 a.succ) (checkAt y.succ 0)
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=pair)
  have g : Pf (pair :: Γ.map (rename Fin.succ)) pair 0 := get List.mem_cons_self
  have r : price pair ≤ K := by
    have t := childPrice y a
    rw [price,childAt,depth_ex] at t
    unfold pair price; omega
  have num := ap (testNumber (carryNumbers i h) 0).1 (g.left r)
  have chk := g.right r
  have nm := l i 0 y.succ (pad num (by decide)) (pad chk (by decide))
  have c : price (label w y)+64 ≤ K := by
    have b := small w y
    unfold K price; omega
  have cp : price (andF (number (0 : Fin (n+1)))
      (andF (checkAt y.succ 0) (named (w.map Fin.succ) y.succ))) ≤ K ∧
      price (andF (checkAt y.succ 0) (named (w.map Fin.succ) y.succ)) ≤ K := by
    simp only [label,price,depth_ex,depth_and] at c ⊢
    omega
  have b := num.andI (chk.andI nm cp.2) cp.1
  have u := b.exFresh ((Nat.le_add_right _ 64).trans c)
  exact pad (a'.exE (q:=label w y) u (childPrice y a) c) (by decide)

theorem decoderOf (c : Children (scope Ω) site) (l : Live (scope Ω) site) :
    Decoder (scope Ω) site 0 := by
  intro m Δ f i t y v act
  obtain ⟨nums,chk⟩ := familyFields Ω
  have a := c i t (f 0) (f 1) y v (pad (carryCheck i chk) (by decide)) act
  exact openLabel (fun j => l (comp i j)) (carryNumbers i nums) a

end Q5Bounds.Frontend.SetProof.Decide
end
