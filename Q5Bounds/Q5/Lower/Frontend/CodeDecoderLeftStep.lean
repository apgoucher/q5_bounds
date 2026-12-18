import Q5Bounds.Q5.Lower.Frontend.CodeDecoderLeftRows

/-! # The numerical induction for a successor on the left of a product

Only the additive interchange of two successor summands is used beyond
the set laws and Separation for this predicate. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair.LeftProof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_plus
  Line.rename_prod Line.rename_pair Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open AddSeed
open Values (Data carry closedMap bind room fit num succMap)
open AddAdvance (successorTest sameSucc congrFull)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q : HF.Formula n}
    {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    {x y z w a b i j t u v r s : Fin n}
open private Unpair.plusDepth Unpair.prodDepth from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro
open private Unpair.twoOpen Unpair.underTwo from Q5Bounds.Q5.Lower.Frontend.CodeDecoderNext
open GroundMatrix.Terms

def Exchange (Γ : List (HF.Formula n)) :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ {x b i j t u v w : Fin m}, Pf Δ (successor x b) 24 → Pf Δ (successor i j) 24 →
      Pf Δ (plus t i u) 48 → Pf Δ (plus t x v) 24 → Pf Δ (plus v j w) 24 →
      Pf Δ (plus u b w) (2^210)

theorem move (A : Data Γ) (h : Pf Γ (prodF x i t) 48)
    (s : Pf Γ (successor i j) 24) (a : Pf Γ (plus t x v) d) :
    Pf Γ (prodF x j v) (48+(d+1648)) := by
  let p := MulAdvance.product x i t
  let q := AddAdvance.graph t x v
  have l := MulAdvance.nextProduct (x:=x) (y:=i) (c:=t) (v:=j) (w:=v)
    ((A.basis.push p).push q) (get (.tail _ List.mem_cons_self))
    (extra _ (extra _ s)) (get List.mem_cons_self)
  exact (l.inlineProof (extra p a)).inlineProof h

private theorem advance (A : Data Γ) (X : Exchange Γ)
    (nx : Pf Γ (number x) 512) (sx : Pf Γ (successor x b) 24)
    (si : Pf Γ (successor i j) 24) (m : Pf Γ (prodF x i t) 48)
    (h : Pf Γ (plus t i u) 48) (r : Pf Γ (prodF b i u) 48) :
    Pf Γ (pair x b j) (2^210+1864) := by
  have hh : Pf Γ (AddAdvance.graph t i u) 48 := h
  have a := hh.left (show price (plus t i u) ≤ K by rw [price,Unpair.plusDepth];decide)
  have ni := (hh.right (show price (plus t i u) ≤ K by rw [price,Unpair.plusDepth];decide)).left
    (by simp only [price,depth_and,AddAdvance.numDepth,AddAdvance.runDepth];decide)
  have nj := AddAdvance.isSuccNumber A.basis.env (pad ni (by decide)) si
  have f := A.sum (pad a (by decide)) nx
  refine pad (Values.pick (p:=pair x b j) (e:=2^210+1816) Values.addSize f
    ((pairSize ..).trans (by decide)) ?_) (by decide)
  intro k Δ g p v nv l
  rw [pairMap]
  have l' : Pf Δ (plus (g t) (g x) v) 24 := l
  let q := number (g j)
  have s := ((A.map p).map (Force.addContext Δ q)).sum (x:=v) (y:=g j)
    (extra q (pad nv (by decide))) (get List.mem_cons_self)
  have f' := s.inlineProof (num p nj)
  refine pad (Values.pick (p:=pair (g x) (g b) (g j)) (e:=2^210+1768) Values.addSize f'
    ((pairSize ..).trans (by decide)) ?_) (by decide)
  intro k' Θ f e w nw z
  rw [pairMap]
  have c := Force.comp p e
  have z' : Pf Θ (plus (f v) (f (g j)) w) 24 := z
  have sum := plusMap e l'
  have add := X c (succMap c sx) (succMap c si) (plusMap c h) sum z'
  have m₁ := move (A.map c) (prodMap c m) (succMap c si) sum
  have m₂ := move (A.map c) (prodMap c r) (succMap c si) add
  exact emit (d:=2^210+1696) (pad m₁ (by decide)) (pad z' (by decide)) m₂

private theorem initial (E : Env Γ) (nx : Pf Γ (number x) 600) (e : Pf Γ (empty i) 24) :
    Pf Γ (prodF x i i) 826 := by
  have t := seedLaw E AddSeed.multiply.initial
  have a := Deriv.specialiseBlock (n:=0) (m:=2) (ρ:=Fin.elim0)
    (p:=.imp (number 1) (.imp (empty 0) (prodF 1 0 0)))
    t (two i x) (fun j => j.elim0) (by decide +kernel)
  rw [rename,Line.rename_number,rename,Line.rename_prod] at a
  exact ap (ap a nx) e

theorem start (E : Env Γ) (nx : Pf Γ (number x) 512) (e : Pf Γ (empty i) 24)
    (s : Pf Γ (successor x b) 24) : Pf Γ (pair x b i) 4170 := by
  have nb := AddAdvance.isSuccNumber E nx s
  have ni := ((E.push (empty i)).zero (get List.mem_cons_self)).inlineProof e
  exact emit (d:=4098) (pad (initial E (pad nx (by decide)) e) (by decide))
    (sumZero E (pad ni (by decide)) e) (pad (initial E nb e) (by decide))

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair.LeftProof
end
