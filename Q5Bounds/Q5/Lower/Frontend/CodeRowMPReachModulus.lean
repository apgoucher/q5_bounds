import Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachDiv

/-! Extract divisibility from the guarded multiple test at a predecessor. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach.Pure
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open AddSeed (Pf ap get extra pad raise)
open DecoderArithmetic
open Values (carry room fit bind closedMap)
open DecoderLookup (mpTest mpAssoc mpDist)
open Source.Forcing.Arithmetic (prodF)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number Line.rename_num
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open DecoderArithmetic (Build done)

open Definable (pairAt reach)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {p q : HF.Formula n} {a b i j x y z t l r M u v w X B D s O : Fin n}

open private Line.rename_prod from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Unpair.prodDepth from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro

/-- Change all three slots of a multiplication graph at once. -/
theorem rewriteMul (A : Base Γ) (xu : Pf Γ (.eq x u) 1488) (yv : Pf Γ (.eq y v) 1488)
    (zw : Pf Γ (.eq z w) 1488) (p : Pf Γ (prodF x y z) 48) :
    Pf Γ (prodF u v w) 3400 := by
  have g : Order.AtRank.Agree AddSeed.K Γ (three x y z) (three u v w) 1493 := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))
    · exact ⟨pad xu (by decide),Order.AtRank.symm (by decide) A.eq xu⟩
    · exact ⟨pad yv (by decide),Order.AtRank.symm (by decide) A.eq yv⟩
    · exact ⟨pad zw (by decide),Order.AtRank.symm (by decide) A.eq zw⟩
  have s := Order.AtRank.congr A.eq (prodF 0 1 2)
    (by rw [Unpair.prodDepth]; decide) _ _ g (by decide)
  rw [Line.rename_prod,Line.rename_prod,Unpair.prodDepth] at s
  exact pad (ap s p) (by decide)

theorem useSlot {U : HF.Formula (n+1)} (h : Pf Γ (ex U) d)
    (small : depth (ex U) ≤ 4000) (goal : depth p ≤ 4000)
    (body : ∀ {Δ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Δ →
       Pf Δ U 0 → Pf Δ (rename Fin.succ p) e) :
    Pf Γ p (max d e + 48) :=
  h.exE (body (bind Γ U) (get List.mem_cons_self)) (room small) (room goal)

namespace Multiple

def less (i l : Fin n) :=
  ex (ex (andF (.eq 1 i.succ.succ) (andF (.eq 0 l.succ.succ) (.mem 1 0))))

def inc (i u : Fin n) := ex (andF (.eq 0 i.succ) (successor 0 u.succ))

def mul (i x z : Fin n) := ex (ex (andF (inc i.succ.succ 1)
  (andF (.eq 0 x.succ.succ) (prodF 1 0 z.succ.succ))))

def eqn (i x M : Fin n) := ex (andF (mul i.succ x.succ 0) (.eq 0 M.succ))

def row (i M : Fin n) := ex (andF (number 0) (eqn i.succ 0 M.succ))

def positive (M : Fin n) :=
  ex (ex (andF (numeralF 1 0) (andF (.eq 0 M.succ.succ) (.mem 1 0))))

def check (l M : Fin n) := HF.Formula.all
  (.imp (number 0) (.imp (less 0 l.succ) (row 0 M.succ)))

theorem checkPrice (l M : Fin n) : price (check l M) ≤ AddSeed.K := by
  simp only [price, check, less, row, eqn, mul, inc, depth_ex, depth_and, depth,
    Unpair.prodDepth, AddAdvance.succDepth, AddAdvance.numDepth]
  decide

theorem atRow (b : Pf Γ (check l M) 24) (i : Fin n) :
    Pf Γ (.imp (number i) (.imp (less i l) (row i M))) 26 := by
  have a := b.allE i
  rw [rename,Line.rename_number,rename,less,row,eqn,mul,inc] at a
  simp only [Line.rename_and,Line.rename_ex,Line.rename_number,Line.rename_prod,rename] at a
  exact a.enlarge (max_le le_rfl (checkPrice l M)) le_rfl

theorem pick (A : Base Γ) (multi : Pf Γ (DecoderArithmetic.Path.multiple l M) 0)
    (nd : Pf Γ (number i) 512) (dd : Pf Γ (.mem i l) 0) : Pf Γ (row i M) 514 := by
  have c : Pf Γ (andF (positive M) (check l M)) 0 := multi
  have b : Pf Γ (check l M) 24 := c.right (by
    simp only [price, depth_and, positive, numeralF, empty, check, less, row, eqn, mul, inc,
      depth_ex, depth, Unpair.prodDepth, AddAdvance.succDepth, AddAdvance.numDepth]
    exact of_decide_eq_true rfl)
  have h := atRow b i
  have E := A.facts.data.basis.env
  have s : Build Γ (less i l) AddSeed.K 74 := by
    apply Build.two (d:=50) i l
    rw [Line.rename_and,Line.rename_and,rename,rename,rename]
    exact (done (E.refl i)).and ((done (E.refl l)).and (done dd))
  exact ap (ap h nd) (s (of_decide_eq_true rfl))

theorem align (A : Base Γ) (h : Pf Γ (inc i u) 24) (step : Pf Γ (successor i t) 24) :
    Pf Γ (.eq u t) 1488 := by
  refine useSlot (e:=1440) h (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_
  intro Δ k g
  have E := (A.map k).facts.data.basis.env
  have c := Unpair.shiftSucc E (pad (g.left (of_decide_eq_true rfl)) (by decide))
    (g.right (of_decide_eq_true rfl))
  let p := successor i.succ u.succ
  have a : Pf (p :: Δ) p 24 := pad (get (d:=0) List.mem_cons_self) (by decide)
  exact (AddAdvance.sameSucc (E.push p) a (extra p (Values.succMap k step))).inlineProof c

end Multiple

open Multiple

local macro "multiPrice" : tactic =>
  `(tactic| (simp only [price, Multiple.eqn, Multiple.mul, Multiple.inc, depth_ex, depth_and, depth,
    Unpair.prodDepth, AddAdvance.succDepth, AddAdvance.numDepth]; decide))

theorem common (A : Base Γ) (multi : Pf Γ (DecoderArithmetic.Path.multiple l M) 0)
    (nd : Pf Γ (number i) 512) (dd : Pf Γ (.mem i l) 0) (step : Pf Γ (successor i t) 24) :
    Pf Γ (Div t M) (2^227) := by
  have h := Multiple.pick A multi nd dd
  refine pad (useSlot (p:=Div t M) (e:=3580) h (by multiPrice)
    ((divSizeSmall ..).trans (by decide)) ?_) (by decide)
  intro Δ k hx
  rw [divRename]
  have nx := hx.left (by multiPrice)
  have he := hx.right (by multiPrice)
  refine useSlot (e:=3532) he (by multiPrice)
    ((divSizeSmall ..).trans (by decide)) ?_
  intro Θ j hz
  rw [divRename]
  have zm := hz.right (by multiPrice)
  have mul := hz.left (by multiPrice)
  refine useSlot (e:=3484) mul (by multiPrice)
    ((divSizeSmall ..).trans (by decide)) ?_
  intro Ξ h pair
  rw [divRename]
  refine useSlot (e:=3436) pair (by multiPrice)
    ((divSizeSmall ..).trans (by decide)) ?_
  intro Ω o result
  rw [divRename]
  have g := Force.comp h o
  have f := Force.comp (Force.comp k j) g
  have r := result.right (by multiPrice)
  have succ := Values.succMap f step
  have c := Multiple.align (A.map f) (result.left (by multiPrice)) succ
  have z' : Pf Ω (.eq 2 M.succ.succ.succ.succ) 24 := carry g zm
  have p := rewriteMul (A.map f) (pad c (by decide))
    (pad (r.left (by multiPrice)) (by decide))
    (pad z' (by decide)) (r.right (by multiPrice))
  have n₁ := Values.num (Force.comp j g) nx
  exact divIntro (pad n₁ (by decide)) p

end Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach.Pure

