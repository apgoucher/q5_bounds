import Q5Bounds.Q5.Lower.Frontend.CodeSetPrice

/-! # Closing a local verifier row in pure set deduction

The eight slots are assignment, formula, current line, input, universe,
decoder, term table and root. The last five are the free parameters of
the progress formula.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename)
open Line.Ground (rotate premise lineF invariantF beforeF progressiveF)
open private Line.rename_and Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

abbrev K := 4*2^246
abbrev H := 2^246

def active : HF.Formula 8 := rename rotate (rename (Decoder.four 3 0 6 7) replay.line)
def book : HF.Formula 8 := rename rotate (rename (Atomic.five 1 2 3 4 5) Line.bookF)
def acceptable : HF.Formula 8 := rename rotate (rename (fun _ => 1) Line.acceptable)
def earlier : HF.Formula 8 :=
  rename (Fin.succ ∘ Fin.succ) (beforeF (invariantF Line.acceptable))
def response : HF.Formula 8 := rename rotate Line.Ground.response

def lifted (Ξ : List (HF.Formula 5)) : List (HF.Formula 8) :=
  Ξ.map (rename (Fin.succ ∘ Fin.succ ∘ Fin.succ))

def context (Ξ : List (HF.Formula 5)) : List (HF.Formula 8) :=
  [active, book, acceptable, earlier] ++ lifted Ξ

theorem lineEq :
    lineF Line.acceptable = .imp (andF acceptable (andF book active)) response := by
  rw [lineF,rename,premise,Line.rename_and,Line.rename_and]
  rfl

private theorem costs {u : HF.Formula 8} (h : depth u ≤ 2^245+970) :
    price u + 8 ≤ K ∧
    price (rename (Fin.succ ∘ Fin.succ) (beforeF (.all (.all u)))) ≤ K ∧
    price (progressiveF (.all (.all u))) ≤ K := by
  simp only [K,price,progressiveF,beforeF,depth,depth_rename]
  omega

theorem lineDepth : depth (lineF Line.acceptable) ≤ 2^245+970 :=
  Line.Ground.depth_line Line.acceptable_depth245

theorem lineRoom : price (lineF Line.acceptable) + 8 ≤ K :=
  (costs lineDepth).1

theorem priceLine : price (lineF Line.acceptable) ≤ K :=
  (Nat.le_add_right _ _).trans lineRoom

theorem priceEarlier : price earlier ≤ K :=
  (costs lineDepth).2.1

theorem priceProgress : price (progressiveF (invariantF Line.acceptable)) ≤ K :=
  (costs lineDepth).2.2

variable {Ξ : List (HF.Formula 5)} {k d : Nat}

/-- Recombine the three hypotheses inside the implication. Its
temporary curried form needs at most two extra levels of depth. -/
private theorem pack {Γ : List (HF.Formula 8)} {x y z r : HF.Formula 8}
    (a : Deriv (z :: y :: x :: Γ) r k d) (rank : k ≤ K)
    (room : price (.imp (andF x (andF y z)) r) + 8 ≤ K) :
    Deriv Γ (.imp (andF x (andF y z)) r) K (d+64) := by
  have bounds : price (andF x (andF y z)) ≤ K ∧ price (andF y z) ≤ K := by
    simp only [price,depth,depth_and] at room ⊢
    omega
  have hyp : Deriv (andF x (andF y z) :: Γ) (andF x (andF y z)) K 0 :=
    (Deriv.hyp List.mem_cons_self).enlarge (Nat.zero_le _) le_rfl
  have pair := hyp.right bounds.1
  have fn := a.impI.impI.impI.weaken (Θ := andF x (andF y z) :: Γ) (fun _ i => .tail _ i)
  have t := ((fn.mp (hyp.left bounds.1)).mp (pair.left bounds.2)).mp (pair.right bounds.2)
  apply t.impI.enlarge
  · simp only [price,depth,depth_and] at room ⊢
    omega
  · omega

theorem line (a : Deriv (context Ξ) response k d) (rank : k ≤ K) :
    Deriv (earlier :: lifted Ξ) (lineF Line.acceptable) K (d+64) := by
  have room := lineRoom
  rw [lineEq] at room ⊢
  exact pack a rank room

private theorem binders (u : HF.Formula 6) (Ξ : List (HF.Formula 5)) :
    ((u :: Ξ.map (rename Fin.succ)).map (rename Fin.succ)).map (rename Fin.succ) =
      rename (Fin.succ ∘ Fin.succ) u :: lifted Ξ := by
  simp only [List.map_cons,List.map_map,Function.comp_def,Line.rename_comp,lifted]

private theorem finish {u : HF.Formula 8}
    (a : Deriv (rename (Fin.succ ∘ Fin.succ) (beforeF (.all (.all u))) :: lifted Ξ) u K d)
    (room : price (progressiveF (.all (.all u))) ≤ K) :
    Deriv Ξ (progressiveF (.all (.all u))) K (d+14) := by
  rw [← binders] at a
  apply a.allI.allI.impI.allI.enlarge _ le_rfl
  simp only [progressiveF,price,depth] at room ⊢
  omega

theorem close (a : Deriv (context Ξ) response k d) (rank : k ≤ K) (height : d+128 ≤ 2^247) :
    Deriv Ξ (progressiveF (invariantF Line.acceptable)) K (2^247) :=
  (finish (line a rank) priceProgress).enlarge le_rfl (by omega)

theorem progress (a : Deriv (context Ξ) response K H) :
    Deriv Ξ (progressiveF (invariantF Line.acceptable)) (4*2^246) (2^247) :=
  close a le_rfl (by decide)

end Q5Bounds.Frontend.SetProof.Row
end
