import Q5Bounds.Q5.Lower.Frontend.CodeDecoderArithmeticBaseInput
import Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnitInduction

/-! # Basic numerical choices at the parser's arithmetic rank

An operation output includes its own number guard, so opening the
existential gives that guard and the graph at equal low heights.
All subsequent choices may use both in a larger context. -/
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

variable {F : HF.Formula 3}

def rel (F : HF.Formula 3) (x y z : Fin n) := rename (three x y z) F
def value (F : HF.Formula 3) (x y : Fin n) := ex (andF (number 0) (rel F x.succ y.succ 0))
def pred (F : HF.Formula 3) : HF.Formula 2 := value F 1 0
def succAt (x : Fin n) := ex (andF (number 0) (successor x.succ 0))

theorem renRel (f : Fin n → Fin m) (F : HF.Formula 3) (x y z : Fin n) :
    rename f (rel F x y z) = rel F (f x) (f y) (f z) := by
  rw [rel,Line.rename_comp,SetArithmetic.three_map,rel]

theorem renValue (f : Fin n → Fin m) (F : HF.Formula 3) (x y : Fin n) :
    rename f (value F x y) = value F (f x) (f y) := by
  rw [value,Line.rename_ex,Line.rename_and,Line.rename_number,renRel,value]
  rfl

theorem testValue (F : HF.Formula 3) (x y : Fin n) :
    test (pred F) x y = value F x y := by
  rw [test,pred,renValue]
  rfl

theorem valueSize (a : depth F ≤ 200) (x y : Fin n) : depth (value F x y) ≤ 220 := by
  rw [value,depth_ex,depth_and,AddAdvance.numDepth,rel,depth_rename]
  omega

theorem addSize : depth symbols.add ≤ 200 := by decide +kernel
theorem mulSize : depth symbols.mul ≤ 200 := by decide +kernel

structure Data (Γ : List (HF.Formula n)) : Prop where
  basis : AddAdvance.Basis Γ
  seed : Order.closed n NumberSetup.seed ∈ Γ
  add : Order.closed n (sep (pred symbols.add)) ∈ Γ
  mul : Order.closed n (sep (pred symbols.mul)) ∈ Γ

theorem Data.map (a : Data Γ) (j : Force.extend f Γ Δ) : Data Δ := by
  have b := a.basis
  have e := b.env
  have g : Env Δ := ⟨e.toEqEnv.map j,closedMap j e.ext,closedMap j e.pair⟩
  exact ⟨⟨g,closedMap j b.reg,closedMap j b.update⟩,closedMap j a.seed,
    closedMap j a.add,closedMap j a.mul⟩

theorem emit (s : depth F ≤ 200) (nz : Pf Γ (number z) d)
    (h : Pf Γ (rel F x y z) e) : Pf Γ (value F x y) (max d e+36) := by
  have u : Build Γ (value F x y) K (max d e+36) := by
    apply Build.one (d:=max d e+24) z
    rw [Line.rename_and,Line.rename_number,renRel]
    exact (done nz).and (done h)
  exact u (fit ((valueSize s x y).trans (by decide)))

theorem pick (s : depth F ≤ 200) (a : Pf Γ (value F x y) d)
    (small : depth p ≤ 4000)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ {z : Fin m}, Pf Δ (number z) 24 →
      Pf Δ (rel F (f x) (f y) z) 24 → Pf Δ (rename f p) e) :
    Pf Γ p (max d e + 48) := by
  let w := andF (number 0) (rel F x.succ y.succ 0)
  have sm := valueSize s x y
  have r : price w ≤ K := by
    change depth (ex w) ≤ 220 at sm
    rw [depth_ex] at sm
    exact fit (by omega)
  have t : Pf (w :: Γ.map (rename Fin.succ)) w 0 := get List.mem_cons_self
  exact a.exE (use (bind Γ w) (t.left r) (t.right r))
    (room (sm.trans (by decide))) (room small)

open private AddAdvance.nextMember from Q5Bounds.Q5.Lower.Frontend.CodeAddAdvanceNumbers
open private DecoderArithmetic.fromSeed from Q5Bounds.Q5.Lower.Frontend.CodeDecoderArithmeticBaseInput

theorem zero (a : Data Γ) : Pf Γ (ex (andF (number 0) (empty 0))) 376 := by
  have e : Pf Γ (ex (empty 0)) 132 := DecoderArithmetic.fromSeed (get a.seed)
  exact (originProof (a.basis.env.push _) (get List.mem_cons_self)).inlineProof e

private theorem succIn (E : Env Γ) (nx : Pf Γ (number x) 512) (h : Pf Γ (induct X) 0) :
    Pf Γ (succAt x) 684 := by
  let p := andF (successor x.succ 0) (.mem 0 X.succ)
  have u : Pf (p :: Γ.map (rename Fin.succ)) p 0 := get List.mem_cons_self
  have s := u.left (of_decide_eq_true rfl)
  have n := AddAdvance.isSuccNumber (E.next p) (x:=x.succ) (AddSeed.raise p nx) s
  have b := (n.andI s (of_decide_eq_true rfl)).exFresh (of_decide_eq_true rfl)
  exact (AddAdvance.nextMember nx h).exE b (of_decide_eq_true rfl) (of_decide_eq_true rfl)

theorem successorAt (a : Data Γ) (nx : Pf Γ (number x) 512) : Pf Γ (succAt x) 732 := by
  let p := induct (0 : Fin (n+1))
  have h : Pf Γ (ex p) 0 := get a.seed
  have b := succIn (a.basis.env.next p) (x:=x.succ) (X:=0)
    (AddSeed.raise p nx) (get List.mem_cons_self)
  exact h.exE b (of_decide_eq_true rfl) (of_decide_eq_true rfl)

theorem pickSucc (a : Data Γ) (nx : Pf Γ (number x) 512) (small : depth p ≤ 4000)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ {z : Fin m}, Pf Δ (number z) 24 →
      Pf Δ (successor (f x) z) 24 → Pf Δ (rename f p) e) :
    Pf Γ p (max 732 e + 48) := by
  let w := andF (number 0) (successor x.succ 0)
  have t : Pf (w :: Γ.map (rename Fin.succ)) w 0 := get List.mem_cons_self
  exact (successorAt a nx).exE (use (bind Γ w) (t.left (of_decide_eq_true rfl))
    (t.right (of_decide_eq_true rfl))) (of_decide_eq_true rfl) (room small)

theorem pickZero (a : Data Γ) (small : depth p ≤ 4000)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ {z : Fin m}, Pf Δ (number z) 24 →
      Pf Δ (empty z) 24 → Pf Δ (rename f p) e) :
    Pf Γ p (max 376 e + 48) := by
  let w := andF (number (0 : Fin (n+1))) (empty 0)
  have t : Pf (w :: Γ.map (rename Fin.succ)) w 0 := get List.mem_cons_self
  exact (zero a).exE (use (bind Γ w) (t.left (of_decide_eq_true rfl))
    (t.right (of_decide_eq_true rfl))) (of_decide_eq_true rfl) (room small)

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Values
end
