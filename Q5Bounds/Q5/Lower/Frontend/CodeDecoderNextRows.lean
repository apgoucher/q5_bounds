import Q5Bounds.Q5.Lower.Frontend.CodeDecoderNextOrder

/-! # Specializations of the arithmetic graph rules for an adjacent index

Only the left successor equation for multiplication remains a separate
arithmetic input. It is quantified over arbitrary internal numbers
through the number guards already contained in the graphs. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair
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
    {x y z w a b i j t u : Fin n}

open private plusDepth prodDepth from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro

theorem plusMap (k : Force.extend f Γ Δ) (h : Pf Γ (plus x y z) d) :
    Pf Δ (plus (f x) (f y) (f z)) d := by
  have v := carry k h
  rw [Line.rename_plus] at v
  exact v

theorem prodMap (k : Force.extend f Γ Δ) (h : Pf Γ (prodF x y z) d) :
    Pf Δ (prodF (f x) (f y) (f z)) d := by
  have v := carry k h
  rw [Line.rename_prod] at v
  exact v

theorem plusNumber (h : Pf Γ (plus x y z) d) : Pf Γ (number z) (d+72) := by
  change Pf Γ (AddAdvance.graph x y z) d at h
  have r := h.right (show price (AddAdvance.graph x y z) ≤ K by rw [price,AddAdvance.graphDepth]; decide)
  have t := r.right (by simp only [price,depth_and,AddAdvance.numDepth,AddAdvance.runDepth]; decide)
  exact t.left (by rw [price,depth_and,AddAdvance.numDepth,AddAdvance.runDepth]; decide)

theorem sumZero (E : Env Γ) (nx : Pf Γ (number x) 4096) (b : Pf Γ (empty i) 24) :
    Pf Γ (plus x i x) 4098 := by
  have t := seedLaw E AddSeed.add.initial
  have a := Deriv.specialiseBlock (n:=0) (m:=2) (ρ:=Fin.elim0)
    (p:=.imp (number 1) (.imp (empty 0) (plus 1 0 1)))
    t (two i x) (fun j => j.elim0) (by decide +kernel)
  rw [rename,Line.rename_number,rename,Line.rename_plus] at a
  exact ap (ap a nx) b

theorem advanceSum {v : Fin n} (A : Data Γ) (g : Pf Γ (plus x i z) 96)
    (s : Pf Γ (successor i j) 24) (w : Pf Γ (successor z v) 24) :
    Pf Γ (plus x j v) 1320 := by
  let t := AddAdvance.graph x i z
  have b := (A.basis.push t).sum (x:=x) (y:=i) (c:=z) (v:=j) (w:=v)
    (get List.mem_cons_self) (extra _ s) (extra _ w)
  exact b.inlineProof g

theorem shiftPlus (E : Env Γ) (e : Pf Γ (.eq a b) 512) (s : Pf Γ (plus x a z) 1320) :
    Pf Γ (plus x b z) 1510 := by
  have h : AddAdvance.Agree Γ (three x a z) (three x b z) 520 := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))
    · exact ⟨pad (E.refl x) (by decide),pad (E.refl x) (by decide)⟩
    · exact ⟨pad e (by decide),pad (E.symm e) (by decide)⟩
    exact ⟨pad (E.refl z) (by decide),pad (E.refl z) (by decide)⟩
  have t := congrFull E (plus 0 1 2) (by rw [plusDepth]; decide) _ _ h (by decide)
  rw [Line.rename_plus,Line.rename_plus,plusDepth] at t
  exact pad (ap t s) (by decide)

def mulLeftAt : HF.Formula 5 :=
  .imp (successor 4 3) (.imp (prodF 4 2 1) (.imp (plus 1 2 0) (prodF 3 2 0)))

def mulLeft : HF.Formula 0 := Atoms.Equation.closeFive mulLeftAt

def Left (Γ : List (HF.Formula n)) := Pf Γ (Order.closed n mulLeft) (2^218)

theorem Left.map (a : Left Γ) (k : Force.extend f Γ Δ) : Left Δ := by
  have g := carry k a
  rw [Order.closed,Line.rename_comp,show f ∘ Fin.elim0 = Fin.elim0 from
    funext fun j => j.elim0] at g
  exact g

theorem Left.atRow (a : Left Γ) (s : Pf Γ (successor x b) 1100)
    (m : Pf Γ (prodF x y t) 96) (h : Pf Γ (plus t y u) 96) :
    Pf Γ (prodF b y u) (2^218+13) := by
  let σ : Fin 5 → Fin n := Fin.cases u (Fin.cases t (three y b x))
  have l := Deriv.specialiseBlock (n:=0) (m:=5) (ρ:=Fin.elim0)
    (p:=mulLeftAt) (d:=2^218)
    a σ (fun j => j.elim0) (by
      simp only [mulLeftAt,price,depth,plusDepth,prodDepth,AddAdvance.succDepth]
      decide)
  simp only [mulLeftAt,rename,Line.rename_plus,Line.rename_prod] at l
  exact ap (ap (ap l s) m) h

theorem advanceProduct (A : Data Γ)
    (g : Pf Γ (prodF b x u) (2^218+13))
    (s : Pf Γ (successor x b) 1100) (h : Pf Γ (plus u b w) 1320) :
    Pf Γ (prodF b b w) (2^218+4081) := by
  let p := MulAdvance.product b x u
  let q := AddAdvance.graph u b w
  let r := successor x b
  have a := MulAdvance.nextProduct (x:=b) (y:=x) (c:=u) (v:=b) (w:=w)
    (((A.basis.push p).push q).push r) (get (.tail _ (.tail _ List.mem_cons_self)))
    (get List.mem_cons_self) (get (.tail _ List.mem_cons_self))
  exact ((a.inlineProof (extra _ (extra _ s))).inlineProof (extra _ h)).inlineProof g

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair
end
