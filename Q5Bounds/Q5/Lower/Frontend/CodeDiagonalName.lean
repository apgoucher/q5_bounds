import Q5Bounds.Q5.Lower.Frontend.CodeDiagonalNameLabel
import Q5Bounds.Q5.Lower.Frontend.CodeDiagonalEntry
import Q5Bounds.Q5.Lower.Frontend.CodePermutationName

/-! # The low diagonal as a witness for the name operator -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (iffF)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {G T M x y z v w u a b p q : Fin n} {t : Target}
    {P Q R : HF.Formula n}
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)

namespace Diagonal
open Order.Compose (Hit Goal done)
open Decide
open Search.Reflection.Operation.Forward.Joint.Symmetry.Image (fixes)
variable {c L D F : Fin n}

open private success depSuccess isPair from Q5Bounds.Q5.Lower.Frontend.CodePermutationName

private theorem selfOfLow (h : Pf Γ (law D M L) 0) (low : Pf Γ (sub L M) 0)
    (pair : Pf Γ (Reverse.pairClosure M) 0) (pairs : Order.pairLaw n ∈ Γ)
    (l : Pf Γ (.mem x L) d) : Pf Γ (entry D x x) (max d 13400+3) :=
  cite l (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (selfEntry (extra _ h) (extra _ low) (extra _ pair) (.tail _ pairs)
      (get List.mem_cons_self))

/-- The four witnesses are u,p,u,p. The recursive entry lies in D
and the singleton branch of the label test uses the condition graph F. -/
private theorem matchPair (o : Pf Γ (ordered u p v) 0) (g : Pf Γ (entry D u u) d)
    (t : Pf Γ (label F p p) e) : Pf Γ (success D F v v) (max d e+120) := by
  have z : Goal Γ (success D F v v) (max d e+120) := by
    unfold success
    apply Goal.witness u (d:=max d e+108)
    rw [Line.rename_ex]
    apply Goal.witness p (d:=max d e+96)
    rw [Line.rename_ex,Line.rename_ex]
    apply Goal.witness u (d:=max d e+84)
    rw [Line.rename_ex,Line.rename_ex,Line.rename_ex]
    apply Goal.witness p (d:=max d e+72)
    exact ((done o).leftRight ((done o).leftRight ((done g).leftRight (done t)))).raise
      (by omega)
  exact z ((depSuccess ..).le.trans (by decide))

private theorem matchOfPair (a : CheckRank.Frame Γ c L) (low : Pf Γ (sub L M) 0)
    (pair : Pf Γ (Reverse.pairClosure M) 0) (pairs : Order.pairLaw n ∈ Γ)
    (h : Pf Γ (law D M L) 0) (k : Pf Γ (fixes F L) 0)
    (l : Pf Γ (.mem v L) (2^100+1600)) (o : Pf Γ (ordered u p v) 0) :
    Pf Γ (success D F v v) (2^100+7200) := by
  obtain ⟨lu,lp⟩ := components a l o
  exact pad (matchPair o (selfOfLow h low pair pairs lu) (selfLabel a lp k)) (by decide)

/-- Every member of an arbitrary set in L is its own name match.
The nonpair and nonsingleton cases require no cleanliness hypothesis. -/
theorem nameSelf (a : CheckRank.Frame Γ c L) (low : Pf Γ (sub L M) 0)
    (pair : Pf Γ (Reverse.pairClosure M) 0) (pairs : Order.pairLaw n ∈ Γ)
    (h : Pf Γ (law D M L) 0) (k : Pf Γ (fixes F L) 0)
    (l : Pf Γ (.mem x L) 24) (m : Pf Γ (.mem v x) 0) :
    Pf Γ (member .name D F v v) (2^100+7400) := by
  have z := down a l m
  refine shapeCases (x:=v) (A:=isPair v) (P:=success D F v v) (d:=2^100+7300)
    a.ground.equality (of_decide_eq_true rfl) ((depMember .name ..).trans (by decide)) ?_
  have r : Pf (isPair v :: Γ) (isPair v) 0 := get List.mem_cons_self
  refine pad (openPair (Q:=success D F v v) (e:=2^100+7200) r
    (of_decide_eq_true rfl) ((depSuccess ..).le.trans (by decide)) ?_) (by decide)
  intro Θ j o
  have i := comp (plusHyp Γ (isPair v)) j
  have lo := carry i low
  rw [renSub] at lo
  exact matchOfPair (F:=F.succ.succ) (u:=1) (p:=0) (v:=v.succ.succ) (a.map i)
    lo (carry i pair) (Graph.carryPair i pairs) (mapLaw i h) (carry i k) (carry i z) o

/-- The tag premise of `Diagonal.joint`, under arbitrary extensions
both before and after the defining law and fixedness are introduced. -/
theorem tags (F : Fin n) (a : CheckRank.Frame Γ c L) (low : Pf Γ (sub L M) 0)
    (pair : Pf Γ (Reverse.pairClosure M) 0) (pairs : Order.pairLaw n ∈ Γ) :
    ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ D, Pf Δ (law D (f M) (f L)) 0 →
      Pf Δ (fixes (f F) (f L)) 0 → SelfMatch Δ .name D (f F) (f L) := by
  intro m Δ f i D h k t Θ g j x v l b
  have w := comp i j
  have lo := carry w low
  rw [renSub] at lo
  exact pad (nameSelf (F:=g (f F)) (a.map w) lo (carry w pair) (Graph.carryPair w pairs)
    (mapLaw j h) (carry j k) l b) (by decide)

end Diagonal
end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
