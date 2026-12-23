import Q5Bounds.Q5.Lower.Frontend.CodeInitialImage
import Q5Bounds.Q5.Lower.Frontend.CodeInitialCertificate
import Q5Bounds.Q5.Lower.Frontend.CodeInitialSubset
import Q5Bounds.Q5.Lower.Frontend.CodeInitialTransitive
import Q5Bounds.Q5.Lower.Frontend.CodeInitialWitness

/-! # Using a single graph to certify both level witnesses -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Initial
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit
open Force (Pf K get ap pad extend carry comp)
open Measure.Pinned (registered binary image ready emptyTail emptyProof renBinary bothWays)
open GraphKit.Premise (atIndex)
open Q5Bounds.Theory (ordinalFormula transitiveFormula)
open Q5Bounds.DoughertyJech.Embeddings.Relations (Basic resultF subF certificateFormula)
open Order.Compose (Hit done small sub level renLevel)
open Order.Compose
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d h k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {E x y z u v w κ l W R U L Y i a b r t : Fin n}
  {p q : HF.Formula n}

structure Context (Γ : List (HF.Formula n)) (E W R L Y κ l : Fin n) : Prop
    extends Core Γ E W R L Y κ l where
  levels : FunctionAt Γ E levelFormula
  singles : FunctionAt Γ E singleFormula
  down : Pf Γ (atIndex Premise.downward E) 0
  fn : Pf Γ (functional E) 0
  subsets : Pf Γ (registered E (.move (subF 0 1 : HF.Formula 2))) 0
  operations : ∀ op : Basic, Pf Γ (registered E (.move (resultF op 0 1 2 3 : HF.Formula 4))) 0

theorem Context.map (c : Context Γ E W R L Y κ l) (j : Force.extend f Γ Δ) :
    Context Δ (f E) (f W) (f R) (f L) (f Y) (f κ) (f l) := by
  have h := carry j c.down
  rw [renIndex] at h
  exact ⟨c.toCore.map j,c.levels.map j,c.singles.map j,h,carry j c.fn,renLaw _ j c.subsets,
    fun op => renLaw _ j (c.operations op)⟩

variable (c : Context Γ E W R L Y κ l)
include c

theorem Context.fixedHead : Pf Γ (fixedOn E κ) 1000 := by
  let j := Order.added (HF.Formula.mem 0 κ.succ) Γ
  have q := (c.toCore.map j).fixed (x:=0) (get List.mem_cons_self)
  exact pad ((done q).imp.all (of_decide_eq_true rfl)) (by decide)

theorem Context.levelPair (ox : Pf Γ (ordinalFormula x) 0)
    (xy : Pf Γ (entry E x y) 0) (xu : Pf Γ (level x u) 0) (yv : Pf Γ (level y v) 0) :
    Pf Γ (rename (three u v E) certificateFormula) (2^231) := by
  have edge := c.levels.arrow (u:=u) (v:=v) xy xu yv
  have dom : Pf Γ (image E x) 12 :=
    Deriv.exI (p:=entry E.succ x.succ 0) y xy (of_decide_eq_true rfl)
  refine certificate (levelTransitive c.upper ox xu) c.fn edge c.part.test c.subsets
    c.operations ?_
  intro m Δ f j A sub
  let h := Force.addContext Δ (image (f E) (f x))
  have r := carry (comp j h) xu
  rw [renLevel] at r
  have t := c.map (comp j h)
  have b := subsetImage (γ:=f x) (U:=f u) (A:=A) t.upper t.levels t.singles t.down
    (get List.mem_cons_self) r (Order.extra _ sub)
  exact pad (b.inlineProof (carry j dom)) (by decide)

omit c in
theorem sizeCase (x κ : Fin n) : depth (binary stageCase x κ) ≤ 500 := by
  rw [binary,depth_rename]
  exact Source.Forcing.Realize.Critical.caseDepth

private theorem Context.casesAtImage (mx : Pf Γ (.mem x W) 0)
    (ox : Pf Γ (ordinalFormula x) 0) (xy : Pf Γ (entry E x y) 0) :
    Pf Γ (binary stageCase x κ) (2^233) := by
  have l₀ := c.upper.total x
  let j := Order.added (level x.succ 0) Γ
  have l₁ := (c.upper.map j).total y.succ
  let i := Order.added (level y.succ.succ 0)
    (level x.succ 0 :: Γ.map (rename Fin.succ))
  let f := comp j i
  have b := c.map f
  have r := carry i l₀.opened.pf
  rw [renLevel] at r
  have t := carry f ox
  rw [renOrd] at t
  have u := carry f mx
  have v := carry f xy
  have cert := b.levelPair (x:=x.succ.succ) (y:=y.succ.succ)
    (u:=1) (v:=0) t v r l₁.opened.pf
  have k := stageWitness (γ:=x.succ.succ) (U:=1) (V:=0) (β:=y.succ.succ)
    (b.imageOrd u t v) r l₁.opened.pf cert b.ranks.1
    (b.insideImage u (pad t (by decide))) b.fixedHead

  refine pad (l₀.pf.exE (q:=binary stageCase x κ) (e:=2^232+48) ?_
    (fitsGap (l₀.size.trans (by decide))) (fitsGap ((sizeCase ..).trans (by decide)))) (by decide)
  rw [renBinary]
  refine l₁.pf.exE (q:=binary stageCase x.succ κ.succ) (e:=2^232) ?_
    (fitsGap (l₁.size.trans (by decide))) (fitsGap ((sizeCase ..).trans (by decide)))
  rw [renBinary]
  exact k

theorem Context.casesIn (mx : Pf Γ (.mem x W) 0) :
    Pf Γ (binary stageCase x κ) (2^237) := by
  obtain ⟨T,_,_,wt,_⟩ := c.part.stairs
  have a := c.down
  rw [atIndex,Premise.downward] at a
  have b := a.specialise W (of_decide_eq_true rfl)
  have g := b.specialise T (of_decide_eq_true rfl)
  have t : Pf Γ ((entry E W T).imp (.all (.imp (.mem 0 W.succ) (image E.succ 0)))) 4 := g
  have h : Pf Γ ((HF.Formula.mem x W).imp (image E x)) 7 :=
    ((ap t wt).allE x).enlarge (of_decide_eq_true rfl) le_rfl
  refine pad (openImage (h:=2^234) (ap h mx) ((sizeCase ..).trans (by decide)) ?_) (by decide)
  intro m Δ f i y xy
  rw [renBinary]
  let o := ordinalFormula (f x)
  let j := Force.addContext Δ o
  have one : Pf (o::Δ) o 0 := get List.mem_cons_self
  have hit := (c.map (comp i j)).casesAtImage (x:=f x) (y:=y)
    (carry (comp i j) mx) one (Order.extra o xy)
  have sm := sizeCase (f x) (f κ)
  rw [binary,stageCase,rename,renOrd] at hit ⊢
  exact (ap hit one).impI.enlarge (max_le le_rfl (capGap (sm.trans (by decide)))) (by decide)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Initial
end
