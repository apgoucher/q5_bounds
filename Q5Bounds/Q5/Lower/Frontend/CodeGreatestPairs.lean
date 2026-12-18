import Q5Bounds.Q5.Lower.Frontend.CodeGreatestPositive

/-! # Fixed point equations for the raw condition and name actions

The oriented table S or the previously obtained condition permutation
F is a parameter T. Neither transfer requires the input to be a clean
name or a valid condition. Totality, functionality and preservation of
levels are separate statements about these equations.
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

namespace Permutation
open Q5Bounds.Choice.SetForcing.Term (rowF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open SetArithmetic (two)
variable {T z : Fin n}

inductive Target where
  | condition
  | name

def incident (S τ i j : Fin n) :=
  orF (tripleF S τ i j) (tripleF S τ j i)

def swap (S τ i j : Fin n) :=
  orF (incident S τ i j)
    (andF (.eq i j) ((ex (incident S.succ τ.succ i.succ 0)).imp .bot))

abbrev up4 (x : Fin n) := x.succ.succ.succ.succ
abbrev up6 (x : Fin n) := (up4 x).succ.succ

def isRow (v : Fin n) := ex (ex (ex (ex (rowF (up4 v) 3 2 1 0))))

def rowMatch (G S v w τ i y a j b : Fin n) :=
  andF (rowF v τ i y a) (andF (rowF w τ j y b) (andF (swap S τ i j) (entry G a b)))

def conditionMember (G S v w : Fin n) :=
  orF (ex (ex (ex (ex (ex (ex
    (rowMatch (up6 G) (up6 S) (up6 v) (up6 w) 5 4 3 2 1 0)))))))
    (andF (.eq v w) ((isRow v).imp .bot))

def label (F d b : Fin n) :=
  orF (ex (ex (andF (doubleton 1 1 d.succ.succ)
    (andF (doubleton 0 0 b.succ.succ) (entry F.succ.succ 1 0)))))
    (andF (.eq d b) ((ex (doubleton 0 0 d.succ)).imp .bot))

def nameMatch (G F v w u d a b : Fin n) :=
  andF (ordered u d v) (andF (ordered a b w) (andF (entry G u a) (label F d b)))

def nameMember (G F v w : Fin n) :=
  orF (ex (ex (ex (ex (nameMatch (up4 G) (up4 F) (up4 v) (up4 w) 3 2 1 0)))))
    (andF (.eq v w) ((ex (ex (ordered 1 0 v.succ.succ))).imp .bot))

def member (t : Target) (G T v w : Fin n) :=
  match t with
  | .condition => conditionMember G T v w
  | .name => nameMember G T v w

def covers (t : Target) (G T x y : Fin n) :=
  andF (.all ((HF.Formula.mem 0 x.succ).imp (ex (andF (.mem 0 y.succ.succ)
    (member t G.succ.succ T.succ.succ 1 0)))))
    (.all ((HF.Formula.mem 0 y.succ).imp (ex (andF (.mem 0 x.succ.succ)
      (member t G.succ.succ T.succ.succ 0 1)))))

def ends (t : Target) (G M T z x y : Fin n) :=
  andF (ordered x y z) (andF (.mem x M) (andF (.mem y M) (covers t G T x y)))

def admits (t : Target) (G M T z : Fin n) :=
  ex (ex (ends t G.succ.succ M.succ.succ T.succ.succ z.succ.succ 1 0))

def operator (t : Target) : HF.Formula 4 := admits t 1 2 3 0

theorem small (t : Target) : depth (operator t) ≤ 990 := by
  cases t <;> exact of_decide_eq_true rfl

theorem positive (t : Target) : check true 1 (operator t) = true := by
  cases t <;> rfl

theorem construct (t : Target)
    (lo : Order.closed n (PathSeparate.sepF (operator t)) ∈ Γ)
    (hi : Order.closed n (PathSeparate.sepF (envelope (operator t))) ∈ Γ)
    (M T : Fin n) :
    Pf Γ (existsGreatest (operator t) (two M T) M) 8346 :=
  pad (ofPositive (by decide) (small t) (positive t) lo hi (two M T) M)
    (by have := small t; omega)

/-- Keep the exact code delivered by a graph-entry elimination. -/
theorem atSlots (t : Target) (G M T z : Fin n) :
    step (operator t) (two M T) M G z = andF (.mem z M) (admits t G M T z) := by
  cases t <;> rfl

def graph (t : Target) (G M T : Fin n) :=
  packet (operator t) (two M T) M G

theorem graphAt {t : Target} (h : Pf Γ (graph t G M T) d) (z : Fin n) :
    Pf Γ (iffF (.mem z G) (andF (.mem z M) (admits t G M T z))) (d+26) := by
  rw [← atSlots]
  exact atCode (small t) h z

theorem carryGraph {t : Target} (i : Force.extend f Γ Δ)
    (h : Pf Γ (graph t G M T) d) : Pf Δ (graph t (f G) (f M) (f T)) d := by
  have z := carry i h
  rw [graph,renPacket,SetArithmetic.two_map] at z
  exact z

theorem useGraph {t : Target} {Q : HF.Formula n} (cap : price Q + 64 ≤ K)
    (lo : Order.closed n (PathSeparate.sepF (operator t)) ∈ Γ)
    (hi : Order.closed n (PathSeparate.sepF (envelope (operator t))) ∈ Γ)
    (body : Pf (graph t 0 M.succ T.succ :: Γ.map (rename Fin.succ))
      (rename Fin.succ Q) d) : Pf Γ Q (max 8346 d + 48) := by
  apply openWith (small t) cap (construct t lo hi M T)
  rw [lift,SetArithmetic.two_map]
  exact body

end Permutation
end Q5Bounds.Frontend.SetProof.Greatest
end
