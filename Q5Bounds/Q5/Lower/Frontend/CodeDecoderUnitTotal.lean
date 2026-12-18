import Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnitGraph

/-! # Totality of addition and multiplication in the inner list

Apply the two inductive subset constructions to the graph outputs.
The update proofs are used inside their own calculus, so neither
recursion equation is a background assumption. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Values
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_num
  Line.rename_plus Line.rename_prod Line.rename_pair Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open AddSeed
open AddAdvance (induct)
open Iteration (starts closed existsNext zeroMem stepMem)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q : HF.Formula n}
    {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    {x y z i j X B u v w : Fin n} {P : HF.Formula 2}

theorem num (h : Force.extend f Γ Δ) (t : Pf Γ (number x) d) : Pf Δ (number (f x)) d :=
  carry h t

theorem succMap (h : Force.extend f Γ Δ) (t : Pf Γ (successor x y) d) :
    Pf Δ (successor (f x) (f y)) d := carry h t

theorem relMap {F : HF.Formula 3} (h : Force.extend f Γ Δ) (t : Pf Γ (rel F x y z) d) :
    Pf Δ (rel F (f x) (f y) (f z)) d := by
  have a := carry h t
  rw [renRel] at a
  exact a

theorem valueRoom {F : HF.Formula 3} (h : depth F ≤ 200) (x y : Fin n) :
    depth (value F x y) ≤ 4000 :=
  (valueSize h x y).trans (by decide)

private theorem addZero (E : Env Γ) (nx : Pf Γ (number x) 512)
    (b : Pf Γ (empty i) 24) : Pf Γ (value symbols.add x i) 862 := by
  have t := Unpair.seedLaw E AddSeed.add.initial
  have a := Deriv.specialiseBlock (n:=0) (m:=2) (ρ:=Fin.elim0)
    (p:=.imp (number 1) (.imp (empty 0) (plus 1 0 1)))
    t (two i x) (fun j => j.elim0) (by decide +kernel)
  rw [rename,Line.rename_number,rename,Line.rename_plus] at a
  have g : Pf Γ (rel symbols.add x i x) 826 := ap (ap a nx) b
  exact emit addSize nx g

private theorem mulZero (E : Env Γ) (nx : Pf Γ (number x) 512)
    (b : Pf Γ (empty i) 24) : Pf Γ (value symbols.mul x i) 862 := by
  have t := Unpair.seedLaw E AddSeed.multiply.initial
  have a := Deriv.specialiseBlock (n:=0) (m:=2) (ρ:=Fin.elim0)
    (p:=.imp (number 1) (.imp (empty 0) (prodF 1 0 0)))
    t (two i x) (fun j => j.elim0) (by decide +kernel)
  rw [rename,Line.rename_number,rename,Line.rename_prod] at a
  have g : Pf Γ (rel symbols.mul x i i) 826 := ap (ap a nx) b
  have nz : Pf Γ (number i) 184 :=
    ((E.push (empty i)).zero (get List.mem_cons_self)).inlineProof b
  exact emit mulSize nz g

private theorem stepAdd (a : Data Γ)
    (g : Pf Γ (rel symbols.add x i z) 24)
    (s : Pf Γ (successor i j) 24) (w : Pf Γ (successor z v) 24) :
    Pf Γ (rel symbols.add x j v) 1248 := by
  let t := AddAdvance.graph x i z
  have b := (a.basis.push t).sum (x:=x) (y:=i) (c:=z) (v:=j) (w:=v)
    (get List.mem_cons_self) (extra _ s) (extra _ w)
  exact b.inlineProof g

private theorem stepMul (a : Data Γ)
    (g : Pf Γ (rel symbols.mul x i z) 24)
    (s : Pf Γ (successor i j) 24) (w : Pf Γ (rel symbols.add z x v) 24) :
    Pf Γ (rel symbols.mul x j v) 1696 := by
  let p := MulAdvance.product x i z
  let q := AddAdvance.graph z x v
  have b := MulAdvance.nextProduct (x:=x) (y:=i) (c:=z) (v:=j) (w:=v)
    ((a.basis.push p).push q) (get (.tail _ List.mem_cons_self))
    (extra _ (extra _ s)) (get List.mem_cons_self)
  exact (b.inlineProof (extra _ w)).inlineProof g

private theorem addNext (a : Data Γ) (s : Pf Γ (successor i j) 24)
    (h : Pf Γ (value symbols.add x i) 51) : Pf Γ (value symbols.add x j) 1380 := by
  apply pick (e:=1332) addSize h (valueRoom addSize x j)
  intro m Δ f g z nz old
  rw [renValue]
  apply pickSucc (e:=1284) (a.map g) (pad nz (by decide)) (valueRoom addSize _ _)
  intro k Θ t l v nv sv
  rw [renValue]
  exact emit addSize nv (stepAdd ((a.map g).map l) (relMap l old)
    (succMap l (succMap g s)) sv)

theorem Data.sum (a : Data Γ) (nx : Pf Γ (number x) 512) (ny : Pf Γ (number y) 512) :
    Pf Γ (value symbols.add x y) 2076 := by
  have cases : Cases Γ (pred symbols.add) x 1380 := by
    refine ⟨(valueSize addSize _ _).trans (by decide),?_,?_⟩
    · intro m Δ f h i e
      rw [testValue]
      exact pad (addZero (a.map h).basis.env (num h nx) e) (by decide)
    · intro m Δ f h i j s t
      rw [testValue] at t ⊢
      exact addNext (a.map h) s t
  rw [← testValue]
  exact cases.induct a.seed a.add ny

private theorem mulNext (a : Data Γ) (nx : Pf Γ (number x) 512)
    (s : Pf Γ (successor i j) 24) (h : Pf Γ (value symbols.mul x i) 51) :
    Pf Γ (value symbols.mul x j) 2172 := by
  apply pick (e:=2124) mulSize h (valueRoom mulSize x j)
  intro m Δ f g z nz old
  rw [renValue]
  have t := (a.map g).sum (pad nz (by decide)) (num g nx)
  apply pick (e:=1732) addSize t (valueRoom mulSize _ _)
  intro k Θ u l v nv sv
  rw [renValue]
  exact emit mulSize nv (stepMul ((a.map g).map l) (relMap l old)
    (succMap l (succMap g s)) sv)

theorem Data.mulAt (a : Data Γ) (nx : Pf Γ (number x) 512) (ny : Pf Γ (number y) 512) :
    Pf Γ (value symbols.mul x y) 2868 := by
  have cases : Cases Γ (pred symbols.mul) x 2172 := by
    refine ⟨(valueSize mulSize _ _).trans (by decide),?_,?_⟩
    · intro m Δ f h i e
      rw [testValue]
      exact pad (mulZero (a.map h).basis.env (num h nx) e) (by decide)
    · intro m Δ f h i j s t
      rw [testValue] at t ⊢
      exact mulNext (a.map h) (num h nx) s t
  rw [← testValue]
  exact cases.induct a.seed a.mul ny

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Values
end
