import Q5Bounds.Q5.Lower.Frontend.CodeDecoderArithmetic
import Q5Bounds.Q5.Lower.Frontend.CodePreparedInside

/-! # A decoder certificate built from three numerical splits

Write z = J(v,r), r = J(h,u), h = J(j,a). The inner trace for the
head uses h at the pair node and r at the output. The request uses
v as its sole hidden component. Both equality tests can therefore
use their literal output as the common witness. The empty numeral
and reach at r are supplied separately. Keep only r,a,e while
closing the final three witnesses. -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open Source.Forcing.Arithmetic.Test.Definable (Term Formula lift up)
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_prod Line.rename_pair Line.rename_comp
  Line.rename_number from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m k d e : Nat} {Γ : List (HF.Formula n)}
    {ρ : Fin m → Fin n} {x y z : Fin n} {s t : Term m}
    {p q : HF.Formula n}

open Source.Forcing.Arithmetic.Test.Definable (pairAt head reach)
abbrev cap := 4*2^246
abbrev D (Γ : List (HF.Formula n)) (u : HF.Formula n) (d : Nat) := Deriv Γ u cap d

open Prepared (parsed)
variable {j a v r e₀ h u : Fin n}

theorem request (refl : ∀ i, Deriv Γ (.eq i i) k d)
    (hv : Deriv Γ (number v) k d) (p : Deriv Γ (pairF v r z) k d) :
    Build Γ (pairAt Line.requestRoot z r) k (d+144) := by
  let σ := two z r
  let τ : Fin 3 → Fin n := Fin.cases v σ
  have x : Trace Γ τ k d (.var 1) z := .var 1 (refl z)
  have y : Trace Γ τ k d (.pair (.var 0) (.var 2)) z :=
    .pair (.var 0 (refl v)) (.var 2 (refl r)) p
  have t := choose σ hv (x.equal y)
  exact fun b => (t b).enlarge le_rfl (by simp only [cost]; omega)

theorem header (refl : ∀ i, Deriv Γ (.eq i i) k d)
    (hj : Deriv Γ (number j) k d) (hu : Deriv Γ (number u) k d)
    (l : Deriv Γ (pairF j a h) k d) (p : Deriv Γ (pairF h u r) k d) :
    Build Γ (pairAt head r a) k (d+252) := by
  let σ := two r a
  let η : Fin 3 → Fin n := Fin.cases j σ
  let τ : Fin 4 → Fin n := Fin.cases u η
  have x : Trace Γ τ k d (.var 2) r := .var 2 (refl r)
  have y : Trace Γ τ k d (.pair (.pair (.var 1) (.var 3)) (.var 0)) r :=
    .pair (.pair (.var 1 (refl j)) (.var 3 (refl a)) l) (.var 0 (refl u)) p
  have t := choose σ hj (choose η hu (x.equal y))
  exact fun b => (t b).enlarge le_rfl (by simp only [cost]; omega)

def slots (r a e z : Fin n) : Fin 4 → Fin n :=
  Fin.cases r (Fin.cases a (two e z))

theorem parsedAt (refl : ∀ i, Deriv Γ (.eq i i) k d)
    (hv : Deriv Γ (number v) k d) (hr : Deriv Γ (number r) k d)
    (hj : Deriv Γ (number j) k d) (hu : Deriv Γ (number u) k d)
    (ha : Deriv Γ (number a) k d) (he : Deriv Γ (number e₀) k d)
    (outer : Deriv Γ (pairF v r z) k d) (top : Deriv Γ (pairF h u r) k d)
    (low : Deriv Γ (pairF j a h) k d) (path : Deriv Γ (pairAt reach r r) k d)
    (zero : Deriv Γ (empty e₀) k d) :
    Build Γ (rename (slots r a e₀ z) parsed) k (d+372) := by
  have x := (request refl hv outer).and (done zero)
  have y := (header refl hj hu low top).and x
  have p := (done hr).and ((done ha).and ((done he).and ((done path).and y)))
  simp only [parsed,Line.rename_and,Line.rename_number,Children.renamePairAt]
  exact fun sm => (p sm).enlarge le_rfl (by omega)

open private Prepared.parsedSize from Q5Bounds.Q5.Lower.Frontend.CodePreparedInside

private theorem blockRoom {u : HF.Formula 4} (b : depth u ≤ 2000) :
    price (Prepared.telescope 1 3 u) ≤ cap := by
  unfold price cap
  rw [Prepared.telescopeDepth]
  omega

theorem closeParsed (pf : Build Γ (rename (slots r a e₀ z) parsed) cap d) :
    D Γ (rename (fun _ => z) (Prepared.telescope 1 3 parsed)) (d+36) := by
  have b := Prepared.parsedSize
  have p := pf (by rw [price,depth_rename]; unfold cap; omega)
  have t := Prepared.closeBlock (r:=1) (m:=3) (u:=parsed) (f:=slots r a e₀ z)
    p (blockRoom b)
  have eq : slots r a e₀ z ∘ Prepared.shiftSlots 1 3 = (fun _ => z) :=
    funext (Fin.cases rfl fun i => i.elim0)
  rw [eq] at t
  exact t

end Q5Bounds.Frontend.SetProof.DecoderArithmetic
end
