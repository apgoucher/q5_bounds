import Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpair
import Q5Bounds.Q5.Lower.Frontend.CodeMulAdvance
import Q5Bounds.Q5.Lower.Frontend.CodePathSeparate

/-! # Induction on numerical graph outputs with one fixed parameter

Separate the successful indices inside one inductive set. The
continuations below handle an arbitrary empty member and any
successor supplied by this set, even if the source set contains
other elements. Only the selected output must be numerical. -/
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

def test (P : HF.Formula 2) (x i : Fin n) := rename (two i x) P
def sep (P : HF.Formula 2) := RawSeparate.sepF (test P (1 : Fin 5) 0)
def part (P : HF.Formula 2) (X x i : Fin n) := andF (.mem i X) (test P x i)
def row (P : HF.Formula 2) (X B x i : Fin n) :=
  andF ((HF.Formula.mem i B).imp (part P X x i)) ((part P X x i).imp (.mem i B))
def law (P : HF.Formula 2) (X B x : Fin n) : HF.Formula n :=
  .all (row P X.succ B.succ x.succ 0)
def subset (P : HF.Formula 2) (X x : Fin n) := ex (law P X.succ 0 x.succ)

theorem renameTest (f : Fin n → Fin m) (P : HF.Formula 2) (x i : Fin n) :
    rename f (test P x i) = test P (f x) (f i) := by
  rw [test,Line.rename_comp,SetArithmetic.two_map,test]

theorem renameRow (f : Fin n → Fin m) (P : HF.Formula 2) (X B x i : Fin n) :
    rename f (row P X B x i) = row P (f X) (f B) (f x) (f i) := by
  simp only [row,part,Line.rename_and,rename,renameTest]

theorem renameLaw (f : Fin n → Fin m) (P : HF.Formula 2) (X B x : Fin n) :
    rename f (law P X B x) = law P (f X) (f B) (f x) := by
  rw [law,rename,renameRow]
  rfl

theorem closedMap {u : HF.Formula 0} (i : Force.extend f Γ Δ)
    (h : Order.closed n u ∈ Γ) : Order.closed m u ∈ Δ := by
  have a := i _ h
  rw [Order.closed,Line.rename_comp,show f ∘ Fin.elim0 = Fin.elim0 from
    funext fun j => j.elim0] at a
  exact a

theorem carry (i : Force.extend f Γ Δ) (h : Pf Γ p d) : Pf Δ (rename f p) d := by
  apply (h.subst f).weaken
  intro u hu
  obtain ⟨v,a,rfl⟩ := List.mem_map.mp hu
  exact i v a

theorem bind (Γ : List (HF.Formula n)) (t : HF.Formula (n+1)) :
    Force.extend Fin.succ Γ (t :: Γ.map (rename Fin.succ)) :=
  fun _ h => .tail _ (List.mem_map_of_mem h)

theorem room (h : depth p ≤ 4000) : price p + 64 ≤ K := by
  unfold price K GroundMatrix.Terms.Addition.cap
  omega

theorem fit (h : depth p ≤ 4000) : price p ≤ K :=
  (Nat.le_add_right ..).trans (room h)

theorem partSize (h : depth P ≤ 1000) (X x i : Fin n) : depth (part P X x i) ≤ 1010 := by
  rw [part,depth_and,depth,test,depth_rename]
  omega

theorem rowSize (h : depth P ≤ 1000) (X B x i : Fin n) : depth (row P X B x i) ≤ 1020 := by
  have t := partSize h X x i
  simp only [row,depth_and,depth]
  omega

theorem subsetSize (h : depth P ≤ 1000) (X x : Fin n) : depth (subset P X x) ≤ 1030 := by
  have t := rowSize h X.succ.succ (0 : Fin (n+1)).succ x.succ.succ 0
  rw [subset,depth_ex,law,depth]
  omega

theorem sepShape (P : HF.Formula 2) :
    sep P = Atoms.Equation.closeFive (subset P 0 1) := by
  unfold sep RawSeparate.sepF
  rw [renameTest]
  rfl

theorem separate (a : Order.closed n (sep P) ∈ Γ) (h : depth P ≤ 1000) (X x : Fin n) :
    Pf Γ (subset P X x) 10 := by
  rw [sepShape] at a
  let σ : Fin 5 → Fin n := Fin.cases X (fun _ => x)
  have t := Iteration.applyFive (p:=subset P 0 1) (k:=K) a
    ((Nat.add_le_add_left (by decide : 20 ≤ 64) _).trans
      (room ((subsetSize h _ _).trans (by decide)))) σ
  rw [subset,Line.rename_ex,renameLaw] at t
  exact t

structure Cases (Γ : List (HF.Formula n)) (P : HF.Formula 2) (x : Fin n) (d : Nat) : Prop where
  small : depth P ≤ 1000
  zero : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ {i : Fin m}, Pf Δ (empty i) 24 → Pf Δ (test P (f x) i) d
  step : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ {i j : Fin m}, Pf Δ (successor i j) 24 → Pf Δ (test P (f x) i) 51 →
      Pf Δ (test P (f x) j) d

theorem Cases.map (a : Cases Γ P x d) (u : Force.extend f Γ Δ) : Cases Δ P (f x) d :=
  ⟨a.small,fun v => a.zero (Force.comp u v),fun v => a.step (Force.comp u v)⟩

private structure Cut (Γ : List (HF.Formula n)) (P : HF.Formula 2)
    (X B x : Fin n) (d : Nat) : Prop where
  evidence : Pf Γ (law P X B x) 0
  domain : Pf Γ (induct X) 0
  cases : Cases Γ P x d

private theorem Cut.next (a : Cut Γ P X B x d) (p : HF.Formula (n+1)) :
    Cut (p :: Γ.map (rename Fin.succ)) P X.succ B.succ x.succ d := by
  have t := AddSeed.raise p a.evidence
  rw [renameLaw] at t
  exact ⟨t,AddSeed.raise p a.domain,a.cases.map (bind _ _)⟩

private theorem Cut.split (a : Cut Γ P X B x d) (i : Fin n) :
    Pf Γ ((HF.Formula.mem i B).imp (part P X x i)) 26 ∧
    Pf Γ ((part P X x i).imp (.mem i B)) 26 := by
  have b := rowSize a.cases.small X.succ B.succ x.succ 0
  have t := (a.evidence.allE i).enlarge
    (max_le le_rfl (fit (by rw [depth]; omega))) le_rfl
  rw [renameRow] at t
  have r := fit ((rowSize a.cases.small X B x i).trans (by decide))
  exact ⟨t.left r,t.right r⟩

private theorem Cut.read (a : Cut Γ P X B x d) (m : Pf Γ (.mem i B) 0) :
    Pf Γ (test P x i) 51 :=
  (ap (a.split i).1 m).right (fit ((partSize a.cases.small X x i).trans (by decide)))

private theorem Cut.write (a : Cut Γ P X B x d) (b : Pf Γ (.mem i X) 24)
    (t : Pf Γ (test P x i) d) : Pf Γ (.mem i B) (d+51) :=
  pad (ap (a.split i).2 (b.andI t (fit ((partSize a.cases.small X x i).trans (by decide))))) (by omega)

private theorem Cut.startsAt (a : Cut Γ P X B x d) (t : Pf Γ (zeroMem X i) 0) :
    Pf Γ (starts B) (d+87) := by
  have e := t.left (of_decide_eq_true rfl)
  have s := a.cases.zero (Force.sameContext Γ) e
  have hit := a.write (t.right (of_decide_eq_true rfl)) s
  exact pad (Deriv.exI (p:=zeroMem B.succ 0) i
    (e.andI hit (of_decide_eq_true rfl)) (of_decide_eq_true rfl)) (by omega)

private theorem Cut.movesAt (a : Cut Γ P X B x d) (m : Pf Γ (.mem i B) 0)
    (t : Pf Γ (stepMem X i j) 0) : Pf Γ (existsNext B i) (d+87) := by
  have e := t.left (of_decide_eq_true rfl)
  have s := a.cases.step (Force.sameContext Γ) e (a.read m)
  have hit := a.write (t.right (of_decide_eq_true rfl)) s
  exact pad (Deriv.exI (p:=stepMem B.succ i.succ 0) j
    (e.andI hit (of_decide_eq_true rfl)) (of_decide_eq_true rfl)) (by omega)

private theorem Cut.start (a : Cut Γ P X B x d) : Pf Γ (starts B) (d+135) := by
  let p := zeroMem X.succ 0
  have h := (a.next p).startsAt (i:=0) (get List.mem_cons_self)
  have t : Pf Γ (starts X) 24 := a.domain.left (of_decide_eq_true rfl)
  exact pad (Deriv.exE (p:=p) (q:=starts B) t h
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by omega)

private theorem Cut.move (a : Cut Γ P X B x d) (m : Pf Γ (.mem i B) 0) :
    Pf Γ (existsNext B i) (d+135) := by
  have f : Pf Γ (closed X) 24 := a.domain.right (of_decide_eq_true rfl)
  have g : Pf Γ ((HF.Formula.mem i X).imp (existsNext X i)) 26 :=
    (f.allE i).enlarge (of_decide_eq_true rfl) le_rfl
  have u := ap g ((ap (a.split i).1 m).left (fit ((partSize a.cases.small X x i).trans (by decide))))
  let p := stepMem X.succ i.succ 0
  have h := (a.next p).movesAt (i:=i.succ) (j:=0) (AddSeed.raise p m) (get List.mem_cons_self)
  exact pad (Deriv.exE (p:=p) (q:=existsNext B i) u h
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by omega)

private theorem Cut.finish (a : Cut Γ P X B x d) (t : Pf Γ (number y) 512) :
    Pf Γ (test P x y) (d+600) := by
  have b := (a.next (.mem 0 B.succ)).move (i:=0) (get List.mem_cons_self)
  have f : Pf Γ (closed B) (d+141) := b.impI.allI.enlarge (of_decide_eq_true rfl) le_rfl
  have m : Pf Γ (induct B) (d+165) := pad (a.start.andI f (of_decide_eq_true rfl)) (by omega)
  have g : Pf Γ ((induct B).imp (.mem y B)) 514 :=
    (t.allE B).enlarge (of_decide_eq_true rfl) le_rfl
  have z := ap (a.split y).1 (ap g m)
  exact pad (z.right (fit ((partSize a.cases.small X x y).trans (by decide)))) (by omega)

theorem Cases.induct (a : Cases Γ P x d)
    (seed : Order.closed n NumberSetup.seed ∈ Γ)
    (s : Order.closed n (sep P) ∈ Γ) (t : Pf Γ (number y) 512) :
    Pf Γ (test P x y) (d+696) := by
  let p := AddAdvance.induct (0 : Fin (n+1))
  let q := law P (1 : Fin (n+2)) 0 x.succ.succ
  let Θ := p :: Γ.map (rename Fin.succ)
  let Ξ := q :: Θ.map (rename Fin.succ)
  have j := Force.comp (bind Γ p) (bind Θ q)
  have l : Pf Θ p 0 := get List.mem_cons_self
  have v := separate (Γ:=Θ) (.tail _ (Unpair.freshLaw s)) a.small 0 x.succ
  have c : Cut Ξ P 1 0 x.succ.succ d :=
    ⟨get List.mem_cons_self,AddSeed.raise q l,a.map j⟩
  have g : Pf Ξ (rename Fin.succ (test P x.succ y.succ)) (d+600) := by
    rw [renameTest]
    exact c.finish (y:=y.succ.succ) (carry j t)
  have sm := a.small
  have f := Deriv.exE (p:=q) (q:=test P x.succ y.succ) v g
    (room ((subsetSize sm 0 x.succ).trans (by decide)))
    (room (by rw [test,depth_rename]; omega))
  have w : Pf Θ (rename Fin.succ (test P x y)) (max 10 (d+600)+48) := by
    rw [renameTest]
    exact f
  have r : Pf Γ (ex p) 0 := get seed
  exact pad (Deriv.exE (p:=p) (q:=test P x y) r w
    (of_decide_eq_true rfl) (room (by rw [test,depth_rename]; omega))) (by omega)

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Values
end
